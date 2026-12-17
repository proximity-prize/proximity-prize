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

section Prof_p_27_11_9_0_0
def p_27_11_9_0_0 : Profile := ⟨HS45, ML103, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_27_11_9_0_0_seedTab (i : ℕ) : Mass := ML101.getD i (fun _ => 0)
private theorem p_27_11_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_11_9_0_0.cutWeight 0) i k = p_27_11_9_0_0_seedTab i k := running_eq_table_fast 25 (p_27_11_9_0_0.cutWeight 0) p_27_11_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_11_9_0_0_seedLimit_eq : p_27_11_9_0_0.seedLimit = 1579622128 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_11_9_0_0.cutWeight 0) p_27_11_9_0_0.history p_27_11_9_0_0_seedTab p_27_11_9_0_0_seedRun]; decide +kernel
private def p_27_11_9_0_0_pointTab (i : ℕ) : Mass := ML102.getD i (fun _ => 0)
private theorem p_27_11_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_11_9_0_0.cutWeight 2) i k = p_27_11_9_0_0_pointTab i k := running_eq_table_fast 25 (p_27_11_9_0_0.cutWeight 2) p_27_11_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_11_9_0_0_pointLimit_eq : p_27_11_9_0_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_11_9_0_0.cutWeight 2) (fun _ => p_27_11_9_0_0.initialMass) p_27_11_9_0_0_pointTab p_27_11_9_0_0_pointRun]; decide +kernel
theorem p_27_11_9_0_0_valid : p_27_11_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_11_9_0_0 W22 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_11_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_11_9_0_0
section Prof_p_27_16_0_0_0
def p_27_16_0_0_0 : Profile := ⟨HS230, ML480, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def p_27_16_0_0_0_seedTab (i : ℕ) : Mass := ML109.getD i (fun _ => 0)
private theorem p_27_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_16_0_0_0.cutWeight 0) i k = p_27_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_16_0_0_0.cutWeight 0) p_27_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_16_0_0_0_seedLimit_eq : p_27_16_0_0_0.seedLimit = 1773779474 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_16_0_0_0.cutWeight 0) p_27_16_0_0_0.history p_27_16_0_0_0_seedTab p_27_16_0_0_0_seedRun]; decide +kernel
private def p_27_16_0_0_0_pointTab (i : ℕ) : Mass := ML110.getD i (fun _ => 0)
private theorem p_27_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_16_0_0_0.cutWeight 2) i k = p_27_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_16_0_0_0.cutWeight 2) p_27_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_16_0_0_0_pointLimit_eq : p_27_16_0_0_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_16_0_0_0.cutWeight 2) (fun _ => p_27_16_0_0_0.initialMass) p_27_16_0_0_0_pointTab p_27_16_0_0_0_pointRun]; decide +kernel
theorem p_27_16_0_0_0_valid : p_27_16_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_16_0_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_16_0_0_0
section Prof_p_27_16_16_0_0
def p_27_16_16_0_0 : Profile := ⟨HS46, ML104, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def p_27_16_16_0_0_seedTab (i : ℕ) : Mass := ML105.getD i (fun _ => 0)
private theorem p_27_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_16_16_0_0.cutWeight 0) i k = p_27_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_27_16_16_0_0.cutWeight 0) p_27_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_16_16_0_0_seedLimit_eq : p_27_16_16_0_0.seedLimit = 1769355007 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_16_16_0_0.cutWeight 0) p_27_16_16_0_0.history p_27_16_16_0_0_seedTab p_27_16_16_0_0_seedRun]; decide +kernel
private def p_27_16_16_0_0_pointTab (i : ℕ) : Mass := ML106.getD i (fun _ => 0)
private theorem p_27_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_16_16_0_0.cutWeight 2) i k = p_27_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_27_16_16_0_0.cutWeight 2) p_27_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_16_16_0_0_pointLimit_eq : p_27_16_16_0_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_16_16_0_0.cutWeight 2) (fun _ => p_27_16_16_0_0.initialMass) p_27_16_16_0_0_pointTab p_27_16_16_0_0_pointRun]; decide +kernel
theorem p_27_16_16_0_0_valid : p_27_16_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_16_16_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_16_16_0_0
section Prof_p_27_17_0_0_0
def p_27_17_0_0_0 : Profile := ⟨HS231, ML481, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def p_27_17_0_0_0_seedTab (i : ℕ) : Mass := ML109.getD i (fun _ => 0)
private theorem p_27_17_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_0_0_0.cutWeight 0) i k = p_27_17_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_17_0_0_0.cutWeight 0) p_27_17_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_17_0_0_0_seedLimit_eq : p_27_17_0_0_0.seedLimit = 1752501914 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_17_0_0_0.cutWeight 0) p_27_17_0_0_0.history p_27_17_0_0_0_seedTab p_27_17_0_0_0_seedRun]; decide +kernel
private def p_27_17_0_0_0_pointTab (i : ℕ) : Mass := ML110.getD i (fun _ => 0)
private theorem p_27_17_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_0_0_0.cutWeight 2) i k = p_27_17_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_17_0_0_0.cutWeight 2) p_27_17_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_17_0_0_0_pointLimit_eq : p_27_17_0_0_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_17_0_0_0.cutWeight 2) (fun _ => p_27_17_0_0_0.initialMass) p_27_17_0_0_0_pointTab p_27_17_0_0_0_pointRun]; decide +kernel
theorem p_27_17_0_0_0_valid : p_27_17_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_17_0_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_17_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_17_0_0_0
section Prof_p_27_17_16_0_0
def p_27_17_16_0_0 : Profile := ⟨HS47, ML107, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def p_27_17_16_0_0_seedTab (i : ℕ) : Mass := ML105.getD i (fun _ => 0)
private theorem p_27_17_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_16_0_0.cutWeight 0) i k = p_27_17_16_0_0_seedTab i k := running_eq_table_fast 25 (p_27_17_16_0_0.cutWeight 0) p_27_17_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_17_16_0_0_seedLimit_eq : p_27_17_16_0_0.seedLimit = 1748077447 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_17_16_0_0.cutWeight 0) p_27_17_16_0_0.history p_27_17_16_0_0_seedTab p_27_17_16_0_0_seedRun]; decide +kernel
private def p_27_17_16_0_0_pointTab (i : ℕ) : Mass := ML106.getD i (fun _ => 0)
private theorem p_27_17_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_16_0_0.cutWeight 2) i k = p_27_17_16_0_0_pointTab i k := running_eq_table_fast 25 (p_27_17_16_0_0.cutWeight 2) p_27_17_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_17_16_0_0_pointLimit_eq : p_27_17_16_0_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_17_16_0_0.cutWeight 2) (fun _ => p_27_17_16_0_0.initialMass) p_27_17_16_0_0_pointTab p_27_17_16_0_0_pointRun]; decide +kernel
theorem p_27_17_16_0_0_valid : p_27_17_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_17_16_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_17_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_17_16_0_0
section Prof_p_27_17_17_0_0
def p_27_17_17_0_0 : Profile := ⟨HS232, ML482, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def p_27_17_17_0_0_seedTab (i : ℕ) : Mass := ML105.getD i (fun _ => 0)
private theorem p_27_17_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_17_0_0.cutWeight 0) i k = p_27_17_17_0_0_seedTab i k := running_eq_table_fast 25 (p_27_17_17_0_0.cutWeight 0) p_27_17_17_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_17_17_0_0_seedLimit_eq : p_27_17_17_0_0.seedLimit = 1722112127 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_17_17_0_0.cutWeight 0) p_27_17_17_0_0.history p_27_17_17_0_0_seedTab p_27_17_17_0_0_seedRun]; decide +kernel
private def p_27_17_17_0_0_pointTab (i : ℕ) : Mass := ML106.getD i (fun _ => 0)
private theorem p_27_17_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_17_0_0.cutWeight 2) i k = p_27_17_17_0_0_pointTab i k := running_eq_table_fast 25 (p_27_17_17_0_0.cutWeight 2) p_27_17_17_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_17_17_0_0_pointLimit_eq : p_27_17_17_0_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_17_17_0_0.cutWeight 2) (fun _ => p_27_17_17_0_0.initialMass) p_27_17_17_0_0_pointTab p_27_17_17_0_0_pointRun]; decide +kernel
theorem p_27_17_17_0_0_valid : p_27_17_17_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_17_17_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_17_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_17_17_0_0
section Prof_p_27_17_1_0_0
def p_27_17_1_0_0 : Profile := ⟨HS48, ML108, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def p_27_17_1_0_0_seedTab (i : ℕ) : Mass := ML109.getD i (fun _ => 0)
private theorem p_27_17_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_1_0_0.cutWeight 0) i k = p_27_17_1_0_0_seedTab i k := running_eq_table_fast 25 (p_27_17_1_0_0.cutWeight 0) p_27_17_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_17_1_0_0_seedLimit_eq : p_27_17_1_0_0.seedLimit = 1726536594 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_17_1_0_0.cutWeight 0) p_27_17_1_0_0.history p_27_17_1_0_0_seedTab p_27_17_1_0_0_seedRun]; decide +kernel
private def p_27_17_1_0_0_pointTab (i : ℕ) : Mass := ML110.getD i (fun _ => 0)
private theorem p_27_17_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_1_0_0.cutWeight 2) i k = p_27_17_1_0_0_pointTab i k := running_eq_table_fast 25 (p_27_17_1_0_0.cutWeight 2) p_27_17_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_17_1_0_0_pointLimit_eq : p_27_17_1_0_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_17_1_0_0.cutWeight 2) (fun _ => p_27_17_1_0_0.initialMass) p_27_17_1_0_0_pointTab p_27_17_1_0_0_pointRun]; decide +kernel
theorem p_27_17_1_0_0_valid : p_27_17_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_17_1_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_17_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_17_1_0_0
section Prof_p_27_1_0_0_0
def p_27_1_0_0_0 : Profile := ⟨HS233, ML483, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_27_1_0_0_0_seedTab (i : ℕ) : Mass := ML98.getD i (fun _ => 0)
private theorem p_27_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_1_0_0_0.cutWeight 0) i k = p_27_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_1_0_0_0.cutWeight 0) p_27_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_1_0_0_0_seedLimit_eq : p_27_1_0_0_0.seedLimit = 1762968841 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_1_0_0_0.cutWeight 0) p_27_1_0_0_0.history p_27_1_0_0_0_seedTab p_27_1_0_0_0_seedRun]; decide +kernel
private def p_27_1_0_0_0_pointTab (i : ℕ) : Mass := ML99.getD i (fun _ => 0)
private theorem p_27_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_1_0_0_0.cutWeight 2) i k = p_27_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_1_0_0_0.cutWeight 2) p_27_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_1_0_0_0_pointLimit_eq : p_27_1_0_0_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_1_0_0_0.cutWeight 2) (fun _ => p_27_1_0_0_0.initialMass) p_27_1_0_0_0_pointTab p_27_1_0_0_0_pointRun]; decide +kernel
theorem p_27_1_0_0_0_valid : p_27_1_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_1_0_0_0 W5 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_1_0_0_0
section Prof_p_27_1_1_0_0
def p_27_1_1_0_0 : Profile := ⟨HS49, ML111, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_27_1_1_0_0_seedTab (i : ℕ) : Mass := ML98.getD i (fun _ => 0)
private theorem p_27_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_1_1_0_0.cutWeight 0) i k = p_27_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_27_1_1_0_0.cutWeight 0) p_27_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_1_1_0_0_seedLimit_eq : p_27_1_1_0_0.seedLimit = 1737003521 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_1_1_0_0.cutWeight 0) p_27_1_1_0_0.history p_27_1_1_0_0_seedTab p_27_1_1_0_0_seedRun]; decide +kernel
private def p_27_1_1_0_0_pointTab (i : ℕ) : Mass := ML99.getD i (fun _ => 0)
private theorem p_27_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_1_1_0_0.cutWeight 2) i k = p_27_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_27_1_1_0_0.cutWeight 2) p_27_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_1_1_0_0_pointLimit_eq : p_27_1_1_0_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_1_1_0_0.cutWeight 2) (fun _ => p_27_1_1_0_0.initialMass) p_27_1_1_0_0_pointTab p_27_1_1_0_0_pointRun]; decide +kernel
theorem p_27_1_1_0_0_valid : p_27_1_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_1_1_0_0 W5 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_1_1_0_0
section Prof_p_27_24_0_0_0
def p_27_24_0_0_0 : Profile := ⟨HS234, ML484, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def p_27_24_0_0_0_seedTab (i : ℕ) : Mass := ML114.getD i (fun _ => 0)
private theorem p_27_24_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_0_0_0.cutWeight 0) i k = p_27_24_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_24_0_0_0.cutWeight 0) p_27_24_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_24_0_0_0_seedLimit_eq : p_27_24_0_0_0.seedLimit = 1761905022 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_24_0_0_0.cutWeight 0) p_27_24_0_0_0.history p_27_24_0_0_0_seedTab p_27_24_0_0_0_seedRun]; decide +kernel
private def p_27_24_0_0_0_pointTab (i : ℕ) : Mass := ML115.getD i (fun _ => 0)
private theorem p_27_24_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_0_0_0.cutWeight 2) i k = p_27_24_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_24_0_0_0.cutWeight 2) p_27_24_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_24_0_0_0_pointLimit_eq : p_27_24_0_0_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_24_0_0_0.cutWeight 2) (fun _ => p_27_24_0_0_0.initialMass) p_27_24_0_0_0_pointTab p_27_24_0_0_0_pointRun]; decide +kernel
theorem p_27_24_0_0_0_valid : p_27_24_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_24_0_0_0 W25 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_24_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_24_0_0_0
section Prof_p_27_24_16_0_0
def p_27_24_16_0_0 : Profile := ⟨HS50, ML112, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def p_27_24_16_0_0_seedTab (i : ℕ) : Mass := ML95.getD i (fun _ => 0)
private theorem p_27_24_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_16_0_0.cutWeight 0) i k = p_27_24_16_0_0_seedTab i k := running_eq_table_fast 25 (p_27_24_16_0_0.cutWeight 0) p_27_24_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_24_16_0_0_seedLimit_eq : p_27_24_16_0_0.seedLimit = 1756688687 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_24_16_0_0.cutWeight 0) p_27_24_16_0_0.history p_27_24_16_0_0_seedTab p_27_24_16_0_0_seedRun]; decide +kernel
private def p_27_24_16_0_0_pointTab (i : ℕ) : Mass := ML96.getD i (fun _ => 0)
private theorem p_27_24_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_16_0_0.cutWeight 2) i k = p_27_24_16_0_0_pointTab i k := running_eq_table_fast 25 (p_27_24_16_0_0.cutWeight 2) p_27_24_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_24_16_0_0_pointLimit_eq : p_27_24_16_0_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_24_16_0_0.cutWeight 2) (fun _ => p_27_24_16_0_0.initialMass) p_27_24_16_0_0_pointTab p_27_24_16_0_0_pointRun]; decide +kernel
theorem p_27_24_16_0_0_valid : p_27_24_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_24_16_0_0 W23 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_24_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_24_16_0_0
section Prof_p_27_24_24_0_0
def p_27_24_24_0_0 : Profile := ⟨HS235, ML485, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def p_27_24_24_0_0_seedTab (i : ℕ) : Mass := ML95.getD i (fun _ => 0)
private theorem p_27_24_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_24_0_0.cutWeight 0) i k = p_27_24_24_0_0_seedTab i k := running_eq_table_fast 25 (p_27_24_24_0_0.cutWeight 0) p_27_24_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_24_24_0_0_seedLimit_eq : p_27_24_24_0_0.seedLimit = (36594375085 / 21 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_24_24_0_0.cutWeight 0) p_27_24_24_0_0.history p_27_24_24_0_0_seedTab p_27_24_24_0_0_seedRun]; decide +kernel
private def p_27_24_24_0_0_pointTab (i : ℕ) : Mass := ML96.getD i (fun _ => 0)
private theorem p_27_24_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_24_0_0.cutWeight 2) i k = p_27_24_24_0_0_pointTab i k := running_eq_table_fast 25 (p_27_24_24_0_0.cutWeight 2) p_27_24_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_24_24_0_0_pointLimit_eq : p_27_24_24_0_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_24_24_0_0.cutWeight 2) (fun _ => p_27_24_24_0_0.initialMass) p_27_24_24_0_0_pointTab p_27_24_24_0_0_pointRun]; decide +kernel
theorem p_27_24_24_0_0_valid : p_27_24_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_24_24_0_0 W21 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_24_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_24_24_0_0
section Prof_p_27_24_8_0_0
def p_27_24_8_0_0 : Profile := ⟨HS51, ML113, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def p_27_24_8_0_0_seedTab (i : ℕ) : Mass := ML114.getD i (fun _ => 0)
private theorem p_27_24_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_8_0_0.cutWeight 0) i k = p_27_24_8_0_0_seedTab i k := running_eq_table_fast 25 (p_27_24_8_0_0.cutWeight 0) p_27_24_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_24_8_0_0_seedLimit_eq : p_27_24_8_0_0.seedLimit = (36687276544 / 21 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_24_8_0_0.cutWeight 0) p_27_24_8_0_0.history p_27_24_8_0_0_seedTab p_27_24_8_0_0_seedRun]; decide +kernel
private def p_27_24_8_0_0_pointTab (i : ℕ) : Mass := ML115.getD i (fun _ => 0)
private theorem p_27_24_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_8_0_0.cutWeight 2) i k = p_27_24_8_0_0_pointTab i k := running_eq_table_fast 25 (p_27_24_8_0_0.cutWeight 2) p_27_24_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_24_8_0_0_pointLimit_eq : p_27_24_8_0_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_24_8_0_0.cutWeight 2) (fun _ => p_27_24_8_0_0.initialMass) p_27_24_8_0_0_pointTab p_27_24_8_0_0_pointRun]; decide +kernel
theorem p_27_24_8_0_0_valid : p_27_24_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_24_8_0_0 W24 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_24_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_24_8_0_0
section Prof_p_27_25_0_0_0
def p_27_25_0_0_0 : Profile := ⟨HS236, ML486, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def p_27_25_0_0_0_seedTab (i : ℕ) : Mass := ML114.getD i (fun _ => 0)
private theorem p_27_25_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_0_0_0.cutWeight 0) i k = p_27_25_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_0_0_0.cutWeight 0) p_27_25_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_0_0_0_seedLimit_eq : p_27_25_0_0_0.seedLimit = 1740627462 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_0_0_0.cutWeight 0) p_27_25_0_0_0.history p_27_25_0_0_0_seedTab p_27_25_0_0_0_seedRun]; decide +kernel
private def p_27_25_0_0_0_pointTab (i : ℕ) : Mass := ML115.getD i (fun _ => 0)
private theorem p_27_25_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_0_0_0.cutWeight 2) i k = p_27_25_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_0_0_0.cutWeight 2) p_27_25_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_0_0_0_pointLimit_eq : p_27_25_0_0_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_0_0_0.cutWeight 2) (fun _ => p_27_25_0_0_0.initialMass) p_27_25_0_0_0_pointTab p_27_25_0_0_0_pointRun]; decide +kernel
theorem p_27_25_0_0_0_valid : p_27_25_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_25_0_0_0 W25 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_25_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_25_0_0_0
section Prof_p_27_25_17_0_0
def p_27_25_17_0_0 : Profile := ⟨HS52, ML116, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def p_27_25_17_0_0_seedTab (i : ℕ) : Mass := ML95.getD i (fun _ => 0)
private theorem p_27_25_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_17_0_0.cutWeight 0) i k = p_27_25_17_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_17_0_0.cutWeight 0) p_27_25_17_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_17_0_0_seedLimit_eq : p_27_25_17_0_0.seedLimit = 1709445807 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_17_0_0.cutWeight 0) p_27_25_17_0_0.history p_27_25_17_0_0_seedTab p_27_25_17_0_0_seedRun]; decide +kernel
private def p_27_25_17_0_0_pointTab (i : ℕ) : Mass := ML96.getD i (fun _ => 0)
private theorem p_27_25_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_17_0_0.cutWeight 2) i k = p_27_25_17_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_17_0_0.cutWeight 2) p_27_25_17_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_17_0_0_pointLimit_eq : p_27_25_17_0_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_17_0_0.cutWeight 2) (fun _ => p_27_25_17_0_0.initialMass) p_27_25_17_0_0_pointTab p_27_25_17_0_0_pointRun]; decide +kernel
theorem p_27_25_17_0_0_valid : p_27_25_17_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_25_17_0_0 W23 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_25_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_25_17_0_0
section Prof_p_27_25_1_0_0
def p_27_25_1_0_0 : Profile := ⟨HS237, ML487, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def p_27_25_1_0_0_seedTab (i : ℕ) : Mass := ML114.getD i (fun _ => 0)
private theorem p_27_25_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_1_0_0.cutWeight 0) i k = p_27_25_1_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_1_0_0.cutWeight 0) p_27_25_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_1_0_0_seedLimit_eq : p_27_25_1_0_0.seedLimit = 1714662142 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_1_0_0.cutWeight 0) p_27_25_1_0_0.history p_27_25_1_0_0_seedTab p_27_25_1_0_0_seedRun]; decide +kernel
private def p_27_25_1_0_0_pointTab (i : ℕ) : Mass := ML115.getD i (fun _ => 0)
private theorem p_27_25_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_1_0_0.cutWeight 2) i k = p_27_25_1_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_1_0_0.cutWeight 2) p_27_25_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_1_0_0_pointLimit_eq : p_27_25_1_0_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_1_0_0.cutWeight 2) (fun _ => p_27_25_1_0_0.initialMass) p_27_25_1_0_0_pointTab p_27_25_1_0_0_pointRun]; decide +kernel
theorem p_27_25_1_0_0_valid : p_27_25_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_25_1_0_0 W25 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_25_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_25_1_0_0
section Prof_p_27_25_24_0_0
def p_27_25_24_0_0 : Profile := ⟨HS53, ML117, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def p_27_25_24_0_0_seedTab (i : ℕ) : Mass := ML95.getD i (fun _ => 0)
private theorem p_27_25_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_24_0_0.cutWeight 0) i k = p_27_25_24_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_24_0_0.cutWeight 0) p_27_25_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_24_0_0_seedLimit_eq : p_27_25_24_0_0.seedLimit = (36147546325 / 21 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_24_0_0.cutWeight 0) p_27_25_24_0_0.history p_27_25_24_0_0_seedTab p_27_25_24_0_0_seedRun]; decide +kernel
private def p_27_25_24_0_0_pointTab (i : ℕ) : Mass := ML96.getD i (fun _ => 0)
private theorem p_27_25_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_24_0_0.cutWeight 2) i k = p_27_25_24_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_24_0_0.cutWeight 2) p_27_25_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_24_0_0_pointLimit_eq : p_27_25_24_0_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_24_0_0.cutWeight 2) (fun _ => p_27_25_24_0_0.initialMass) p_27_25_24_0_0_pointTab p_27_25_24_0_0_pointRun]; decide +kernel
theorem p_27_25_24_0_0_valid : p_27_25_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_25_24_0_0 W21 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_25_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_25_24_0_0
section Prof_p_27_25_25_0_0
def p_27_25_25_0_0 : Profile := ⟨HS238, ML488, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def p_27_25_25_0_0_seedTab (i : ℕ) : Mass := ML95.getD i (fun _ => 0)
private theorem p_27_25_25_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_25_0_0.cutWeight 0) i k = p_27_25_25_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_25_0_0.cutWeight 0) p_27_25_25_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_25_0_0_seedLimit_eq : p_27_25_25_0_0.seedLimit = (35602274605 / 21 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_25_0_0.cutWeight 0) p_27_25_25_0_0.history p_27_25_25_0_0_seedTab p_27_25_25_0_0_seedRun]; decide +kernel
private def p_27_25_25_0_0_pointTab (i : ℕ) : Mass := ML96.getD i (fun _ => 0)
private theorem p_27_25_25_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_25_0_0.cutWeight 2) i k = p_27_25_25_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_25_0_0.cutWeight 2) p_27_25_25_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_25_0_0_pointLimit_eq : p_27_25_25_0_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_25_0_0.cutWeight 2) (fun _ => p_27_25_25_0_0.initialMass) p_27_25_25_0_0_pointTab p_27_25_25_0_0_pointRun]; decide +kernel
theorem p_27_25_25_0_0_valid : p_27_25_25_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_25_25_0_0 W21 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_25_25_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_25_25_0_0
section Prof_p_27_25_8_0_0
def p_27_25_8_0_0 : Profile := ⟨HS54, ML118, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def p_27_25_8_0_0_seedTab (i : ℕ) : Mass := ML114.getD i (fun _ => 0)
private theorem p_27_25_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_8_0_0.cutWeight 0) i k = p_27_25_8_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_8_0_0.cutWeight 0) p_27_25_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_8_0_0_seedLimit_eq : p_27_25_8_0_0.seedLimit = (36240447784 / 21 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_8_0_0.cutWeight 0) p_27_25_8_0_0.history p_27_25_8_0_0_seedTab p_27_25_8_0_0_seedRun]; decide +kernel
private def p_27_25_8_0_0_pointTab (i : ℕ) : Mass := ML115.getD i (fun _ => 0)
private theorem p_27_25_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_8_0_0.cutWeight 2) i k = p_27_25_8_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_8_0_0.cutWeight 2) p_27_25_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_8_0_0_pointLimit_eq : p_27_25_8_0_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_8_0_0.cutWeight 2) (fun _ => p_27_25_8_0_0.initialMass) p_27_25_8_0_0_pointTab p_27_25_8_0_0_pointRun]; decide +kernel
theorem p_27_25_8_0_0_valid : p_27_25_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_25_8_0_0 W24 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_25_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_25_8_0_0
section Prof_p_27_25_9_0_0
def p_27_25_9_0_0 : Profile := ⟨HS239, ML489, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def p_27_25_9_0_0_seedTab (i : ℕ) : Mass := ML114.getD i (fun _ => 0)
private theorem p_27_25_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_9_0_0.cutWeight 0) i k = p_27_25_9_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_9_0_0.cutWeight 0) p_27_25_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_9_0_0_seedLimit_eq : p_27_25_9_0_0.seedLimit = (35695176064 / 21 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_9_0_0.cutWeight 0) p_27_25_9_0_0.history p_27_25_9_0_0_seedTab p_27_25_9_0_0_seedRun]; decide +kernel
private def p_27_25_9_0_0_pointTab (i : ℕ) : Mass := ML115.getD i (fun _ => 0)
private theorem p_27_25_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_9_0_0.cutWeight 2) i k = p_27_25_9_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_9_0_0.cutWeight 2) p_27_25_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_9_0_0_pointLimit_eq : p_27_25_9_0_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_9_0_0.cutWeight 2) (fun _ => p_27_25_9_0_0.initialMass) p_27_25_9_0_0_pointTab p_27_25_9_0_0_pointRun]; decide +kernel
theorem p_27_25_9_0_0_valid : p_27_25_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_25_9_0_0 W24 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_25_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_25_9_0_0
section Prof_p_27_26_24_0_0
def p_27_26_24_0_0 : Profile := ⟨HS55, ML119, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def p_27_26_24_0_0_seedTab (i : ℕ) : Mass := ML120.getD i (fun _ => 0)
private theorem p_27_26_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_26_24_0_0.cutWeight 0) i k = p_27_26_24_0_0_seedTab i k := running_eq_table_fast 25 (p_27_26_24_0_0.cutWeight 0) p_27_26_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_26_24_0_0_seedLimit_eq : p_27_26_24_0_0.seedLimit = 1618933771 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_26_24_0_0.cutWeight 0) p_27_26_24_0_0.history p_27_26_24_0_0_seedTab p_27_26_24_0_0_seedRun]; decide +kernel
private def p_27_26_24_0_0_pointTab (i : ℕ) : Mass := ML121.getD i (fun _ => 0)
private theorem p_27_26_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_26_24_0_0.cutWeight 2) i k = p_27_26_24_0_0_pointTab i k := running_eq_table_fast 25 (p_27_26_24_0_0.cutWeight 2) p_27_26_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_26_24_0_0_pointLimit_eq : p_27_26_24_0_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_26_24_0_0.cutWeight 2) (fun _ => p_27_26_24_0_0.initialMass) p_27_26_24_0_0_pointTab p_27_26_24_0_0_pointRun]; decide +kernel
theorem p_27_26_24_0_0_valid : p_27_26_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_26_24_0_0 W5 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_26_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_26_24_0_0
section Prof_p_27_27_0_0_0
def p_27_27_0_0_0 : Profile := ⟨HS240, ML490, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def p_27_27_0_0_0_seedTab (i : ℕ) : Mass := ML241.getD i (fun _ => 0)
private theorem p_27_27_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_0_0_0.cutWeight 0) i k = p_27_27_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_27_0_0_0.cutWeight 0) p_27_27_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_27_0_0_0_seedLimit_eq : p_27_27_0_0_0.seedLimit = 1612879700 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_27_0_0_0.cutWeight 0) p_27_27_0_0_0.history p_27_27_0_0_0_seedTab p_27_27_0_0_0_seedRun]; decide +kernel
private def p_27_27_0_0_0_pointTab (i : ℕ) : Mass := ML242.getD i (fun _ => 0)
private theorem p_27_27_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_0_0_0.cutWeight 2) i k = p_27_27_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_27_0_0_0.cutWeight 2) p_27_27_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_27_0_0_0_pointLimit_eq : p_27_27_0_0_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_27_0_0_0.cutWeight 2) (fun _ => p_27_27_0_0_0.initialMass) p_27_27_0_0_0_pointTab p_27_27_0_0_0_pointRun]; decide +kernel
theorem p_27_27_0_0_0_valid : p_27_27_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_27_0_0_0 W5 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_27_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_27_0_0_0
section Prof_p_27_27_11_0_0
def p_27_27_11_0_0 : Profile := ⟨HS56, ML122, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def p_27_27_11_0_0_seedTab (i : ℕ) : Mass := ML123.getD i (fun _ => 0)
private theorem p_27_27_11_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_11_0_0.cutWeight 0) i k = p_27_27_11_0_0_seedTab i k := running_eq_table_fast 25 (p_27_27_11_0_0.cutWeight 0) p_27_27_11_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_27_11_0_0_seedLimit_eq : p_27_27_11_0_0.seedLimit = 1453790276 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_27_11_0_0.cutWeight 0) p_27_27_11_0_0.history p_27_27_11_0_0_seedTab p_27_27_11_0_0_seedRun]; decide +kernel
private def p_27_27_11_0_0_pointTab (i : ℕ) : Mass := ML124.getD i (fun _ => 0)
private theorem p_27_27_11_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_11_0_0.cutWeight 2) i k = p_27_27_11_0_0_pointTab i k := running_eq_table_fast 25 (p_27_27_11_0_0.cutWeight 2) p_27_27_11_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_27_11_0_0_pointLimit_eq : p_27_27_11_0_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_27_11_0_0.cutWeight 2) (fun _ => p_27_27_11_0_0.initialMass) p_27_27_11_0_0_pointTab p_27_27_11_0_0_pointRun]; decide +kernel
theorem p_27_27_11_0_0_valid : p_27_27_11_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_27_11_0_0 W22 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_27_11_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_27_11_0_0
section Prof_p_27_27_19_0_0
def p_27_27_19_0_0 : Profile := ⟨HS241, ML491, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def p_27_27_19_0_0_seedTab (i : ℕ) : Mass := ML492.getD i (fun _ => 0)
private theorem p_27_27_19_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_19_0_0.cutWeight 0) i k = p_27_27_19_0_0_seedTab i k := running_eq_table_fast 25 (p_27_27_19_0_0.cutWeight 0) p_27_27_19_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_27_19_0_0_seedLimit_eq : p_27_27_19_0_0.seedLimit = 1459373551 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_27_19_0_0.cutWeight 0) p_27_27_19_0_0.history p_27_27_19_0_0_seedTab p_27_27_19_0_0_seedRun]; decide +kernel
private def p_27_27_19_0_0_pointTab (i : ℕ) : Mass := ML493.getD i (fun _ => 0)
private theorem p_27_27_19_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_19_0_0.cutWeight 2) i k = p_27_27_19_0_0_pointTab i k := running_eq_table_fast 25 (p_27_27_19_0_0.cutWeight 2) p_27_27_19_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_27_19_0_0_pointLimit_eq : p_27_27_19_0_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_27_19_0_0.cutWeight 2) (fun _ => p_27_27_19_0_0.initialMass) p_27_27_19_0_0_pointTab p_27_27_19_0_0_pointRun]; decide +kernel
theorem p_27_27_19_0_0_valid : p_27_27_19_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_27_19_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_27_19_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_27_19_0_0
section Prof_p_27_27_3_0_0
def p_27_27_3_0_0 : Profile := ⟨HS57, ML125, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def p_27_27_3_0_0_seedTab (i : ℕ) : Mass := ML123.getD i (fun _ => 0)
private theorem p_27_27_3_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_3_0_0.cutWeight 0) i k = p_27_27_3_0_0_seedTab i k := running_eq_table_fast 25 (p_27_27_3_0_0.cutWeight 0) p_27_27_3_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_27_3_0_0_seedLimit_eq : p_27_27_3_0_0.seedLimit = 1464589886 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_27_3_0_0.cutWeight 0) p_27_27_3_0_0.history p_27_27_3_0_0_seedTab p_27_27_3_0_0_seedRun]; decide +kernel
private def p_27_27_3_0_0_pointTab (i : ℕ) : Mass := ML124.getD i (fun _ => 0)
private theorem p_27_27_3_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_3_0_0.cutWeight 2) i k = p_27_27_3_0_0_pointTab i k := running_eq_table_fast 25 (p_27_27_3_0_0.cutWeight 2) p_27_27_3_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_27_3_0_0_pointLimit_eq : p_27_27_3_0_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_27_3_0_0.cutWeight 2) (fun _ => p_27_27_3_0_0.initialMass) p_27_27_3_0_0_pointTab p_27_27_3_0_0_pointRun]; decide +kernel
theorem p_27_27_3_0_0_valid : p_27_27_3_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_27_3_0_0 W5 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_27_3_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_27_3_0_0
section Prof_p_27_2_0_0_0
def p_27_2_0_0_0 : Profile := ⟨HS242, ML494, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_27_2_0_0_0_seedTab (i : ℕ) : Mass := ML127.getD i (fun _ => 0)
private theorem p_27_2_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_2_0_0_0.cutWeight 0) i k = p_27_2_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_2_0_0_0.cutWeight 0) p_27_2_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_2_0_0_0_seedLimit_eq : p_27_2_0_0_0.seedLimit = 1656498639 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_2_0_0_0.cutWeight 0) p_27_2_0_0_0.history p_27_2_0_0_0_seedTab p_27_2_0_0_0_seedRun]; decide +kernel
private def p_27_2_0_0_0_pointTab (i : ℕ) : Mass := ML128.getD i (fun _ => 0)
private theorem p_27_2_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_2_0_0_0.cutWeight 2) i k = p_27_2_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_2_0_0_0.cutWeight 2) p_27_2_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_2_0_0_0_pointLimit_eq : p_27_2_0_0_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_2_0_0_0.cutWeight 2) (fun _ => p_27_2_0_0_0.initialMass) p_27_2_0_0_0_pointTab p_27_2_0_0_0_pointRun]; decide +kernel
theorem p_27_2_0_0_0_valid : p_27_2_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_2_0_0_0 W5 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_2_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_2_0_0_0
section Prof_p_27_3_0_0_0
def p_27_3_0_0_0 : Profile := ⟨HS58, ML126, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_27_3_0_0_0_seedTab (i : ℕ) : Mass := ML127.getD i (fun _ => 0)
private theorem p_27_3_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_3_0_0_0.cutWeight 0) i k = p_27_3_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_3_0_0_0.cutWeight 0) p_27_3_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_3_0_0_0_seedLimit_eq : p_27_3_0_0_0.seedLimit = 1635221079 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_3_0_0_0.cutWeight 0) p_27_3_0_0_0.history p_27_3_0_0_0_seedTab p_27_3_0_0_0_seedRun]; decide +kernel
private def p_27_3_0_0_0_pointTab (i : ℕ) : Mass := ML128.getD i (fun _ => 0)
private theorem p_27_3_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_3_0_0_0.cutWeight 2) i k = p_27_3_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_3_0_0_0.cutWeight 2) p_27_3_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_3_0_0_0_pointLimit_eq : p_27_3_0_0_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_3_0_0_0.cutWeight 2) (fun _ => p_27_3_0_0_0.initialMass) p_27_3_0_0_0_pointTab p_27_3_0_0_0_pointRun]; decide +kernel
theorem p_27_3_0_0_0_valid : p_27_3_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_3_0_0_0 W5 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_3_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_3_0_0_0
section Prof_p_27_3_1_0_0
def p_27_3_1_0_0 : Profile := ⟨HS243, ML495, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_27_3_1_0_0_seedTab (i : ℕ) : Mass := ML127.getD i (fun _ => 0)
private theorem p_27_3_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_3_1_0_0.cutWeight 0) i k = p_27_3_1_0_0_seedTab i k := running_eq_table_fast 25 (p_27_3_1_0_0.cutWeight 0) p_27_3_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_3_1_0_0_seedLimit_eq : p_27_3_1_0_0.seedLimit = 1609255759 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_3_1_0_0.cutWeight 0) p_27_3_1_0_0.history p_27_3_1_0_0_seedTab p_27_3_1_0_0_seedRun]; decide +kernel
private def p_27_3_1_0_0_pointTab (i : ℕ) : Mass := ML128.getD i (fun _ => 0)
private theorem p_27_3_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_3_1_0_0.cutWeight 2) i k = p_27_3_1_0_0_pointTab i k := running_eq_table_fast 25 (p_27_3_1_0_0.cutWeight 2) p_27_3_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_3_1_0_0_pointLimit_eq : p_27_3_1_0_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_3_1_0_0.cutWeight 2) (fun _ => p_27_3_1_0_0.initialMass) p_27_3_1_0_0_pointTab p_27_3_1_0_0_pointRun]; decide +kernel
theorem p_27_3_1_0_0_valid : p_27_3_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_3_1_0_0 W5 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_3_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_3_1_0_0
section Prof_p_27_8_0_0_0
def p_27_8_0_0_0 : Profile := ⟨HS59, ML129, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_27_8_0_0_0_seedTab (i : ℕ) : Mass := ML130.getD i (fun _ => 0)
private theorem p_27_8_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_8_0_0_0.cutWeight 0) i k = p_27_8_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_8_0_0_0.cutWeight 0) p_27_8_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_8_0_0_0_seedLimit_eq : p_27_8_0_0_0.seedLimit = 1772910553 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_8_0_0_0.cutWeight 0) p_27_8_0_0_0.history p_27_8_0_0_0_seedTab p_27_8_0_0_0_seedRun]; decide +kernel
private def p_27_8_0_0_0_pointTab (i : ℕ) : Mass := ML131.getD i (fun _ => 0)
private theorem p_27_8_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_8_0_0_0.cutWeight 2) i k = p_27_8_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_8_0_0_0.cutWeight 2) p_27_8_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_8_0_0_0_pointLimit_eq : p_27_8_0_0_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_8_0_0_0.cutWeight 2) (fun _ => p_27_8_0_0_0.initialMass) p_27_8_0_0_0_pointTab p_27_8_0_0_0_pointRun]; decide +kernel
theorem p_27_8_0_0_0_valid : p_27_8_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_8_0_0_0 W25 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_8_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_8_0_0_0
section Prof_p_27_8_8_0_0
def p_27_8_8_0_0 : Profile := ⟨HS244, ML496, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_27_8_8_0_0_seedTab (i : ℕ) : Mass := ML130.getD i (fun _ => 0)
private theorem p_27_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_8_8_0_0.cutWeight 0) i k = p_27_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_27_8_8_0_0.cutWeight 0) p_27_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_8_8_0_0_seedLimit_eq : p_27_8_8_0_0.seedLimit = (36760931062 / 21 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_8_8_0_0.cutWeight 0) p_27_8_8_0_0.history p_27_8_8_0_0_seedTab p_27_8_8_0_0_seedRun]; decide +kernel
private def p_27_8_8_0_0_pointTab (i : ℕ) : Mass := ML131.getD i (fun _ => 0)
private theorem p_27_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_8_8_0_0.cutWeight 2) i k = p_27_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_27_8_8_0_0.cutWeight 2) p_27_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_8_8_0_0_pointLimit_eq : p_27_8_8_0_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_8_8_0_0.cutWeight 2) (fun _ => p_27_8_8_0_0.initialMass) p_27_8_8_0_0_pointTab p_27_8_8_0_0_pointRun]; decide +kernel
theorem p_27_8_8_0_0_valid : p_27_8_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_8_8_0_0 W24 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_8_8_0_0
section Prof_p_27_9_0_0_0
def p_27_9_0_0_0 : Profile := ⟨HS60, ML132, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_27_9_0_0_0_seedTab (i : ℕ) : Mass := ML130.getD i (fun _ => 0)
private theorem p_27_9_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_0_0_0.cutWeight 0) i k = p_27_9_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_9_0_0_0.cutWeight 0) p_27_9_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_9_0_0_0_seedLimit_eq : p_27_9_0_0_0.seedLimit = 1751632993 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_9_0_0_0.cutWeight 0) p_27_9_0_0_0.history p_27_9_0_0_0_seedTab p_27_9_0_0_0_seedRun]; decide +kernel
private def p_27_9_0_0_0_pointTab (i : ℕ) : Mass := ML131.getD i (fun _ => 0)
private theorem p_27_9_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_0_0_0.cutWeight 2) i k = p_27_9_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_9_0_0_0.cutWeight 2) p_27_9_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_9_0_0_0_pointLimit_eq : p_27_9_0_0_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_9_0_0_0.cutWeight 2) (fun _ => p_27_9_0_0_0.initialMass) p_27_9_0_0_0_pointTab p_27_9_0_0_0_pointRun]; decide +kernel
theorem p_27_9_0_0_0_valid : p_27_9_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_9_0_0_0 W25 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_9_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_9_0_0_0
section Prof_p_27_9_1_0_0
def p_27_9_1_0_0 : Profile := ⟨HS245, ML497, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_27_9_1_0_0_seedTab (i : ℕ) : Mass := ML130.getD i (fun _ => 0)
private theorem p_27_9_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_1_0_0.cutWeight 0) i k = p_27_9_1_0_0_seedTab i k := running_eq_table_fast 25 (p_27_9_1_0_0.cutWeight 0) p_27_9_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_9_1_0_0_seedLimit_eq : p_27_9_1_0_0.seedLimit = 1725667673 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_9_1_0_0.cutWeight 0) p_27_9_1_0_0.history p_27_9_1_0_0_seedTab p_27_9_1_0_0_seedRun]; decide +kernel
private def p_27_9_1_0_0_pointTab (i : ℕ) : Mass := ML131.getD i (fun _ => 0)
private theorem p_27_9_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_1_0_0.cutWeight 2) i k = p_27_9_1_0_0_pointTab i k := running_eq_table_fast 25 (p_27_9_1_0_0.cutWeight 2) p_27_9_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_9_1_0_0_pointLimit_eq : p_27_9_1_0_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_9_1_0_0.cutWeight 2) (fun _ => p_27_9_1_0_0.initialMass) p_27_9_1_0_0_pointTab p_27_9_1_0_0_pointRun]; decide +kernel
theorem p_27_9_1_0_0_valid : p_27_9_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_9_1_0_0 W25 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_9_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_9_1_0_0
section Prof_p_27_9_8_0_0
def p_27_9_8_0_0 : Profile := ⟨HS61, ML133, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_27_9_8_0_0_seedTab (i : ℕ) : Mass := ML130.getD i (fun _ => 0)
private theorem p_27_9_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_8_0_0.cutWeight 0) i k = p_27_9_8_0_0_seedTab i k := running_eq_table_fast 25 (p_27_9_8_0_0.cutWeight 0) p_27_9_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_9_8_0_0_seedLimit_eq : p_27_9_8_0_0.seedLimit = (36314102302 / 21 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_9_8_0_0.cutWeight 0) p_27_9_8_0_0.history p_27_9_8_0_0_seedTab p_27_9_8_0_0_seedRun]; decide +kernel
private def p_27_9_8_0_0_pointTab (i : ℕ) : Mass := ML131.getD i (fun _ => 0)
private theorem p_27_9_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_8_0_0.cutWeight 2) i k = p_27_9_8_0_0_pointTab i k := running_eq_table_fast 25 (p_27_9_8_0_0.cutWeight 2) p_27_9_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_9_8_0_0_pointLimit_eq : p_27_9_8_0_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_9_8_0_0.cutWeight 2) (fun _ => p_27_9_8_0_0.initialMass) p_27_9_8_0_0_pointTab p_27_9_8_0_0_pointRun]; decide +kernel
theorem p_27_9_8_0_0_valid : p_27_9_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_9_8_0_0 W24 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_9_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_9_8_0_0
section Prof_p_27_9_9_0_0
def p_27_9_9_0_0 : Profile := ⟨HS246, ML498, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_27_9_9_0_0_seedTab (i : ℕ) : Mass := ML130.getD i (fun _ => 0)
private theorem p_27_9_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_9_0_0.cutWeight 0) i k = p_27_9_9_0_0_seedTab i k := running_eq_table_fast 25 (p_27_9_9_0_0.cutWeight 0) p_27_9_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_9_9_0_0_seedLimit_eq : p_27_9_9_0_0.seedLimit = (35768830582 / 21 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_9_9_0_0.cutWeight 0) p_27_9_9_0_0.history p_27_9_9_0_0_seedTab p_27_9_9_0_0_seedRun]; decide +kernel
private def p_27_9_9_0_0_pointTab (i : ℕ) : Mass := ML131.getD i (fun _ => 0)
private theorem p_27_9_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_9_0_0.cutWeight 2) i k = p_27_9_9_0_0_pointTab i k := running_eq_table_fast 25 (p_27_9_9_0_0.cutWeight 2) p_27_9_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_9_9_0_0_pointLimit_eq : p_27_9_9_0_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_9_9_0_0.cutWeight 2) (fun _ => p_27_9_9_0_0.initialMass) p_27_9_9_0_0_pointTab p_27_9_9_0_0_pointRun]; decide +kernel
theorem p_27_9_9_0_0_valid : p_27_9_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_9_9_0_0 W24 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_9_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_9_9_0_0
section Prof_p_30_16_16_0_0
def p_30_16_16_0_0 : Profile := ⟨HS62, ML134, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def p_30_16_16_0_0_seedTab (i : ℕ) : Mass := ML135.getD i (fun _ => 0)
private theorem p_30_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_16_16_0_0.cutWeight 0) i k = p_30_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_30_16_16_0_0.cutWeight 0) p_30_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_30_16_16_0_0_seedLimit_eq : p_30_16_16_0_0.seedLimit = 1769346799 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_30_16_16_0_0.cutWeight 0) p_30_16_16_0_0.history p_30_16_16_0_0_seedTab p_30_16_16_0_0_seedRun]; decide +kernel
private def p_30_16_16_0_0_pointTab (i : ℕ) : Mass := ML136.getD i (fun _ => 0)
private theorem p_30_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_16_16_0_0.cutWeight 2) i k = p_30_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_30_16_16_0_0.cutWeight 2) p_30_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_30_16_16_0_0_pointLimit_eq : p_30_16_16_0_0.pointLimit = 1177492498344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_30_16_16_0_0.cutWeight 2) (fun _ => p_30_16_16_0_0.initialMass) p_30_16_16_0_0_pointTab p_30_16_16_0_0_pointRun]; decide +kernel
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
def p_30_24_24_0_0 : Profile := ⟨HS247, ML499, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def p_30_24_24_0_0_seedTab (i : ℕ) : Mass := ML171.getD i (fun _ => 0)
private theorem p_30_24_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_24_24_0_0.cutWeight 0) i k = p_30_24_24_0_0_seedTab i k := running_eq_table_fast 25 (p_30_24_24_0_0.cutWeight 0) p_30_24_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_30_24_24_0_0_seedLimit_eq : p_30_24_24_0_0.seedLimit = 1740912581 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_30_24_24_0_0.cutWeight 0) p_30_24_24_0_0.history p_30_24_24_0_0_seedTab p_30_24_24_0_0_seedRun]; decide +kernel
private def p_30_24_24_0_0_pointTab (i : ℕ) : Mass := ML172.getD i (fun _ => 0)
private theorem p_30_24_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_24_24_0_0.cutWeight 2) i k = p_30_24_24_0_0_pointTab i k := running_eq_table_fast 25 (p_30_24_24_0_0.cutWeight 2) p_30_24_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_30_24_24_0_0_pointLimit_eq : p_30_24_24_0_0.pointLimit = 1177492498344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_30_24_24_0_0.cutWeight 2) (fun _ => p_30_24_24_0_0.initialMass) p_30_24_24_0_0_pointTab p_30_24_24_0_0_pointRun]; decide +kernel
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
def p_30_24_8_0_0 : Profile := ⟨HS63, ML137, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def p_30_24_8_0_0_seedTab (i : ℕ) : Mass := ML138.getD i (fun _ => 0)
private theorem p_30_24_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_24_8_0_0.cutWeight 0) i k = p_30_24_8_0_0_seedTab i k := running_eq_table_fast 25 (p_30_24_8_0_0.cutWeight 0) p_30_24_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_30_24_8_0_0_seedLimit_eq : p_30_24_8_0_0.seedLimit = 1745336460 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_30_24_8_0_0.cutWeight 0) p_30_24_8_0_0.history p_30_24_8_0_0_seedTab p_30_24_8_0_0_seedRun]; decide +kernel
private def p_30_24_8_0_0_pointTab (i : ℕ) : Mass := ML139.getD i (fun _ => 0)
private theorem p_30_24_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_24_8_0_0.cutWeight 2) i k = p_30_24_8_0_0_pointTab i k := running_eq_table_fast 25 (p_30_24_8_0_0.cutWeight 2) p_30_24_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_30_24_8_0_0_pointLimit_eq : p_30_24_8_0_0.pointLimit = 1177492498344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_30_24_8_0_0.cutWeight 2) (fun _ => p_30_24_8_0_0.initialMass) p_30_24_8_0_0_pointTab p_30_24_8_0_0_pointRun]; decide +kernel
theorem p_30_24_8_0_0_valid : p_30_24_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_30_24_8_0_0 W1 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_30_24_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_30_24_8_0_0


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

private def quote90 (z x y q t a b c d f n : Nat) (v w : List (Nat × Nat)) : Ticket :=
  ⟨z,x,y,q,t,a,b,c,d,f,n,v.map Prod.fst,v.map Prod.snd,w.map Prod.fst,w.map Prod.snd⟩
private def vx0:Vec:=![0,0,0,0]
private def vx1:Vec:=![5000000000000,1490000000000,0,0]
private def vx2:Vec:=![597245532740,84294032014,253951401,441017534]
private def vx3:Vec:=![694534653822,77586748652,1181109745,345725720]
private def vx4:Vec:=![1614577633188,113673907249,15954821700,562667710]
private def vx5:Vec:=![22909134300221,0,0,0]
private def vx6:Vec:=![22856032845581,0,0,0]
private def vx7:Vec:=![22461283544191,0,0,0]
private def vx8:Vec:=![0,85831654198,0,0]
private def vx9:Vec:=![23136688578751,0,0,0]
private def vx10:Vec:=![2029214453868,0,0,0]
private def vx11:Vec:=![1745856563832,115315383069,17489517322,518734106]
private def vx12:Vec:=![1116245228560,0,0,0]
private def vx13:Vec:=![3182819459376,0,0,0]
private def vx14:Vec:=![1614577633188,113673927485,15954821700,562667915]
private def vx15:Vec:=![649613274801,55817115410,11628541665,297596490]
private def vx16:Vec:=![0,45382573981,0,0]
private def vx17:Vec:=![339162329772,51041109131,8669967027,546762869]
private def vx18:Vec:=![1614577740874,113673959310,15386827296,562668055]
private def vx19:Vec:=![1614577740874,113673920819,15386827296,562667710]
private def vx20:Vec:=![1614577633188,113673911765,15954821699,562667807]
private def vx21:Vec:=![1614577598482,113673907249,15954821628,562667710]
private def vx22:Vec:=![1614577598482,113673907249,15954821594,562667710]
private def vx23:Vec:=![1614577598482,113674004167,15954821669,562668741]
private def vx24:Vec:=![480712447738,64517778514,694634682,393372705]
private def vx25:Vec:=![767455441456,58268899848,12751569893,270204070]
private def vx26:Vec:=![1614577633188,113674168228,15573434329,562667710]
private def vx27:Vec:=![1729939804392,114922081796,16700079504,523991158]
private def vx28:Vec:=![1843037428819,115879232727,17564033042,490636450]
private def vx29:Vec:=![767455441456,58268899848,12751569894,270204070]
private def vx30:Vec:=![1694712673541,114675914747,16891626005,535625950]
private def vx31:Vec:=![1846941960132,115434874841,17601241641,489557236]
private def vx32:Vec:=![0,0,8398783854,0]
private def vx33:Vec:=![0,0,6455502245,0]
private def vx34:Vec:=![595596400801,54817640343,11113764178,371990015]
private def vx35:Vec:=![253123918350,46203477226,253944537,441017534]
private def vx36:Vec:=![442130108072,67124425878,253948307,441017534]
private def rt0:Nat×Nat:=(170456489,1530393)
private def rt1:Nat×Nat:=(202924386,1261313)
private def rt2:Nat×Nat:=(146945252,1799051)
private def rt3:Nat×Nat:=(250671290,991514)
private def rt4:Nat×Nat:=(129133709,2067441)
private def rt5:Nat×Nat:=(86442744,3161050)
private def rt6:Nat×Nat:=(115173309,2335649)
private def rt7:Nat×Nat:=(105285504,2571554)
private def rt8:Nat×Nat:=(98618736,2757990)
private def rt9:Nat×Nat:=(103936890,2603729)
private def rt10:Nat×Nat:=(90499944,3017210)
private def rt11:Nat×Nat:=(94698056,2871715)
private def rt12:Nat×Nat:=(68189973,4047054)
private def rt13:Nat×Nat:=(327800896,720331)
private def rt14:Nat×Nat:=(50134267,5549324)
private def rt15:Nat×Nat:=(96525742,2818701)
private def rt16:Nat×Nat:=(100945409,2690502)
private def rt17:Nat×Nat:=(66755472,4136398)
private def rt18:Nat×Nat:=(133421246,2002835)
private def rt19:Nat×Nat:=(90120330,3030366)
private def rt20:Nat×Nat:=(80009040,3426238)
private def rt21:Nat×Nat:=(86967603,3139630)
private def rt22:Nat×Nat:=(73064618,3768002)
private def rt23:Nat×Nat:=(65062510,4245901)
private def rt24:Nat×Nat:=(100567546,2701462)
private def rt25:Nat×Nat:=(168123450,1557052)
private def rt26:Nat×Nat:=(94169884,2890020)
private def rt27:Nat×Nat:=(82504833,3321756)
private def rt28:Nat×Nat:=(89881416,3038646)
private def rt29:Nat×Nat:=(100522810,2702760)
private def rt30:Nat×Nat:=(101211730,2682777)
private def rt31:Nat×Nat:=(99953256,2719280)
private def rt32:Nat×Nat:=(88304980,3093281)
private def rt33:Nat×Nat:=(84976107,3220903)
private def rt34:Nat×Nat:=(103762544,2608786)
private def rt35:Nat×Nat:=(100714904,2697188)
private def rt36:Nat×Nat:=(137959021,1934458)
private def rt37:Nat×Nat:=(170505116,1529990)
private def rt38:Nat×Nat:=(134774364,1982446)
private def rt39:Nat×Nat:=(138753746,1922483)
private def rt40:Nat×Nat:=(135568431,1970480)
private def rt41:Nat×Nat:=(133454632,2002332)
private def rt42:Nat×Nat:=(129282877,2065193)
private def rt43:Nat×Nat:=(92624222,2943588)
private def rt44:Nat×Nat:=(55343022,5013976)
private def rt45:Nat×Nat:=(78273373,3508621)
private def rt46:Nat×Nat:=(69072218,3992105)
private def rt47:Nat×Nat:=(90551583,3015420)
private def rt48:Nat×Nat:=(46389480,6010830)
private def rt49:Nat×Nat:=(60157421,4605319)
private def rt50:Nat×Nat:=(142468393,1866510)
private def rt51:Nat×Nat:=(143213526,1855282)
private def rt52:Nat×Nat:=(90733078,3009130)
private def rt53:Nat×Nat:=(92285380,2955332)
private def rt54:Nat×Nat:=(89499546,3051881)
private def rt55:Nat×Nat:=(59863691,4628555)
private def rt56:Nat×Nat:=(98168369,2771054)
private def rt57:Nat×Nat:=(101153269,2684472)
private def rt58:Nat×Nat:=(95658998,2843842)
private def rt59:Nat×Nat:=(92591074,2944737)
private def rt60:Nat×Nat:=(106925859,2532418)
private def rt61:Nat×Nat:=(107575433,2516920)
private def rt62:Nat×Nat:=(109606504,2468463)
private def rt63:Nat×Nat:=(107988107,2507075)
private def rt64:Nat×Nat:=(79122848,3468301)
private def rt65:Nat×Nat:=(103790936,2607963)
private def rt66:Nat×Nat:=(101738036,2667510)
private def rt67:Nat×Nat:=(156319077,1691938)
private def rt68:Nat×Nat:=(101114708,2685591)
private def rt69:Nat×Nat:=(161159753,1636625)
private def rt70:Nat×Nat:=(98097403,2773112)
private def rt71:Nat×Nat:=(98600209,2758528)
private def rt72:Nat×Nat:=(91770228,2973185)
private def rt73:Nat×Nat:=(100066168,2716005)
private def rt74:Nat×Nat:=(97783591,2782215)
private def rt75:Nat×Nat:=(122356976,2197636)
private def rt76:Nat×Nat:=(109331436,2475025)
private def rt77:Nat×Nat:=(106236730,2548859)
private def rt78:Nat×Nat:=(115418930,2330930)
private def rt79:Nat×Nat:=(101965118,2660923)
private def rt80:Nat×Nat:=(98794785,2752884)
private def rt81:Nat×Nat:=(82644763,3316045)
private def rt82:Nat×Nat:=(91015104,2999356)
private def rt83:Nat×Nat:=(142133963,1871549)
private def rt84:Nat×Nat:=(142984731,1858729)
private def rt85:Nat×Nat:=(119354663,2255317)
private def rt86:Nat×Nat:=(82272379,3331242)
private def rt87:Nat×Nat:=(64632574,4276188)
private def rt88:Nat×Nat:=(56369256,4923386)
private def rt89:Nat×Nat:=(114165743,2359688)
private def rt90:Nat×Nat:=(120199333,2239089)
private def rt91:Nat×Nat:=(63392303,4363558)
private def rt92:Nat×Nat:=(99221362,2740510)
private def rt93:Nat×Nat:=(118409587,2273474)
private def rt94:Nat×Nat:=(90867084,3004486)
private def rt95:Nat×Nat:=(92619104,2943766)
private def rt96:Nat×Nat:=(98097275,2773116)
private def rt97:Nat×Nat:=(134677415,1983907)
private def rt98:Nat×Nat:=(93732162,2905190)
private def rt99:Nat×Nat:=(98674237,2756380)
private def rt100:Nat×Nat:=(134187230,1991293)
private def rt101:Nat×Nat:=(98096948,2773125)
private def rt102:Nat×Nat:=(136070215,1962919)
private def rt103:Nat×Nat:=(93471273,2914232)
private def rt104:Nat×Nat:=(98883274,2750317)
private def rt105:Nat×Nat:=(128993249,2070139)
private def rt106:Nat×Nat:=(135370286,1973466)
private def rt107:Nat×Nat:=(108509564,2494634)
private def rt108:Nat×Nat:=(115726221,2325027)
private def rt109:Nat×Nat:=(166976962,1570153)
private def rt110:Nat×Nat:=(100282157,2709740)
private def rt111:Nat×Nat:=(109822942,2463299)
private def rt112:Nat×Nat:=(95845846,2838422)
private def rt113:Nat×Nat:=(73117973,3765088)
private def rt114:Nat×Nat:=(121883527,2206732)
private def rt115:Nat×Nat:=(96040320,2832781)
private def rt116:Nat×Nat:=(90515723,3016663)
private def rt117:Nat×Nat:=(103412456,2618941)
private def rt118:Nat×Nat:=(167462783,1564601)
private def rt119:Nat×Nat:=(83063166,3298970)
private def rt120:Nat×Nat:=(52610033,5281656)
private def rt121:Nat×Nat:=(148704623,1778947)
private def rt122:Nat×Nat:=(112971090,2388190)
private def rt123:Nat×Nat:=(162472564,1621624)
private def rt124:Nat×Nat:=(158684399,1664910)
private def rt125:Nat×Nat:=(127263974,2103362)
private def rt126:Nat×Nat:=(106901460,2533000)
private def rt127:Nat×Nat:=(107495869,2518819)
private def rt128:Nat×Nat:=(111620753,2420407)
private def rt129:Nat×Nat:=(125388694,2139390)
private def rt130:Nat×Nat:=(121600529,2212169)
private def rt131:Nat×Nat:=(135997267,1964019)
private def rt132:Nat×Nat:=(136929307,1949974)
private def rt133:Nat×Nat:=(102780788,2637264)
private def rt134:Nat×Nat:=(93137313,2925806)
private def rt135:Nat×Nat:=(86172450,3172080)
private def rt136:Nat×Nat:=(93230347,2922582)
private def rt137:Nat×Nat:=(90435654,3019438)
private def rt138:Nat×Nat:=(97437971,2792240)
private def rt139:Nat×Nat:=(97912762,2778468)
private def rt140:Nat×Nat:=(131725357,2028389)
private def rt141:Nat×Nat:=(157307355,1680645)
private def rt142:Nat×Nat:=(117463680,2291646)
private def rt143:Nat×Nat:=(89290921,3059111)
private def rt144:Nat×Nat:=(85595598,3195622)
private def rt145:Nat×Nat:=(105938606,2555972)
private def rt146:Nat×Nat:=(90995050,3000051)
private def rt147:Nat×Nat:=(99290990,2738490)
private def rt148:Nat×Nat:=(97008413,2804700)
private def rt149:Nat×Nat:=(99817706,2723212)
private def rt150:Nat×Nat:=(108086733,2504722)
private def rt151:Nat×Nat:=(91488273,2982957)
private def rt152:Nat×Nat:=(108514016,2494528)
private def rt153:Nat×Nat:=(91057581,2997884)
private def rt154:Nat×Nat:=(84911832,3223526)
private def rt155:Nat×Nat:=(70398085,3913655)
private def rt156:Nat×Nat:=(120025119,2242436)
private def rt157:Nat×Nat:=(136775965,1952285)
private def rt158:Nat×Nat:=(78265570,3508992)
private def rt159:Nat×Nat:=(68051531,4055676)
private def rt160:Nat×Nat:=(122245414,2199779)
private def rt161:Nat×Nat:=(90140528,3029666)
private def rt162:Nat×Nat:=(132755461,2012867)
private def rt163:Nat×Nat:=(137372545,1943296)
private def rt164:Nat×Nat:=(90801275,3006766)
private def rt165:Nat×Nat:=(92404505,2951203)
private def rt166:Nat×Nat:=(141832325,1876094)
private def rt167:Nat×Nat:=(137023728,1948552)
private def rt168:Nat×Nat:=(159954079,1650402)
private def rt169:Nat×Nat:=(54632824,5083536)
private def rt170:Nat×Nat:=(150752924,1755542)
private def rt171:Nat×Nat:=(105647555,2562916)
private def rt172:Nat×Nat:=(67529557,4088186)
private def rt173:Nat×Nat:=(107943150,2508147)
private def rt174:Nat×Nat:=(132951027,2009920)
private def rt175:Nat×Nat:=(108245047,2500945)
private def rt176:Nat×Nat:=(103153521,2626452)
private def rt177:Nat×Nat:=(134132057,1992124)
private def rt178:Nat×Nat:=(80134167,3420299)
private def rt179:Nat×Nat:=(68342922,4037528)
private def rt180:Nat×Nat:=(97410592,2793034)
private def rt181:Nat×Nat:=(75789804,3626504)
private def rt182:Nat×Nat:=(89391685,3055619)
private def rt183:Nat×Nat:=(90926529,3002425)
private def rt184:Nat×Nat:=(105176274,2574160)
private def rt185:Nat×Nat:=(143934115,1844424)
private def rt186:Nat×Nat:=(227938742,1119967)
private def rt187:Nat×Nat:=(197053295,1309970)
private def rt188:Nat×Nat:=(131368837,2033761)
private def rt189:Nat×Nat:=(128538997,2078866)
private def rt190:Nat×Nat:=(135059517,1978149)
private def rt191:Nat×Nat:=(140449490,1896931)
private def rt192:Nat×Nat:=(185903117,1402378)
private def rt193:Nat×Nat:=(202524322,1264629)
private def rt194:Nat×Nat:=(70765994,3893559)
private def rt195:Nat×Nat:=(71698034,3842648)
private def rt196:Nat×Nat:=(66897888,4127528)
private def rt197:Nat×Nat:=(88430340,3088936)
private def rt198:Nat×Nat:=(85120408,3215014)
private def rt199:Nat×Nat:=(90201226,3027562)
private def rt200:Nat×Nat:=(91650320,2977341)
private def rt201:Nat×Nat:=(91454885,2984114)
private def rt202:Nat×Nat:=(91195997,2993086)
private def rt203:Nat×Nat:=(93280021,2920860)
private def rt204:Nat×Nat:=(92701956,2940894)
private def rt205:Nat×Nat:=(99845735,2722399)
private def rt206:Nat×Nat:=(112268988,2404941)
private def rt207:Nat×Nat:=(98574657,2759269)
private def rt208:Nat×Nat:=(100009917,2717637)
private def rt209:Nat×Nat:=(59981979,4619198)
private def rt210:Nat×Nat:=(139033799,1918263)
private def rt211:Nat×Nat:=(82727394,3312673)
private def rt212:Nat×Nat:=(83403941,3285063)
private def rt213:Nat×Nat:=(135210831,1975869)
private def rt214:Nat×Nat:=(178157778,1466568)
private def rt215:Nat×Nat:=(173161597,1507974)
private def rt216:Nat×Nat:=(174213553,1499256)
private def rt217:Nat×Nat:=(172713228,1511690)
private def rt218:Nat×Nat:=(129026095,2069508)
private def rt219:Nat×Nat:=(120110320,2240799)
private def rt220:Nat×Nat:=(243052032,1034567)
private def rt221:Nat×Nat:=(219745677,1166262)
private def rt222:Nat×Nat:=(163218787,1613097)
private def rt223:Nat×Nat:=(137641346,1939245)
private def rt224:Nat×Nat:=(140890843,1890281)
private def rt225:Nat×Nat:=(135629359,1969562)
private def rt226:Nat×Nat:=(107726089,2513326)
private def rt227:Nat×Nat:=(171180252,1524395)
private def rt228:Nat×Nat:=(125193180,2143147)
private def rt229:Nat×Nat:=(201353969,1274328)
private def rt230:Nat×Nat:=(162773832,1618181)
private def rt231:Nat×Nat:=(199466386,1289971)
private def rt232:Nat×Nat:=(174881860,1493717)
private def rt233:Nat×Nat:=(106443030,2543937)
private def rt234:Nat×Nat:=(153016304,1729678)
private def rt235:Nat×Nat:=(99295222,2738368)
private def rt236:Nat×Nat:=(108310822,2499375)
private def rt237:Nat×Nat:=(96323747,2824560)
private def rt238:Nat×Nat:=(92151540,2959970)
private def rt239:Nat×Nat:=(86669388,3151800)
private def rt240:Nat×Nat:=(202778945,1262518)
private def rt241:Nat×Nat:=(82759739,3311353)
private def rt242:Nat×Nat:=(68293373,4040614)
private def rt243:Nat×Nat:=(65995342,4183740)
private def rt244:Nat×Nat:=(73497255,3744370)
private def rt245:Nat×Nat:=(74763103,3675237)
private def rt246:Nat×Nat:=(83060767,3299068)
private def rt247:Nat×Nat:=(90404994,3020500)
private def rt248:Nat×Nat:=(74272433,3702028)
private def rt249:Nat×Nat:=(74448482,3692412)
private def rt250:Nat×Nat:=(78600962,3493072)
private def rt251:Nat×Nat:=(209766414,1222651)
private def rt252:Nat×Nat:=(162034662,1626627)
private def rt253:Nat×Nat:=(213585242,1201073)
private def rt254:Nat×Nat:=(140418714,1897395)
private def rt255:Nat×Nat:=(195232705,1325058)
private def rt256:Nat×Nat:=(46443320,6003833)
private def rt257:Nat×Nat:=(59295830,4673478)
private def rt258:Nat×Nat:=(175771494,1486344)
private def rt259:Nat×Nat:=(134030484,1993655)
private def rt260:Nat×Nat:=(138244832,1930152)
private def rt261:Nat×Nat:=(133679669,1998941)
private def rt262:Nat×Nat:=(138004828,1933768)
private def rt263:Nat×Nat:=(177849202,1469125)
private def rt264:Nat×Nat:=(128188182,2085606)
private def rt265:Nat×Nat:=(134819513,1981765)
private def rt266:Nat×Nat:=(72829536,3780843)
private def rt267:Nat×Nat:=(222211594,1152329)
private def rt268:Nat×Nat:=(72060251,3822863)
private def rt269:Nat×Nat:=(104964991,2579201)
private def rt270:Nat×Nat:=(72362148,3806373)
private def rt271:Nat×Nat:=(67270622,4104313)
private def rt272:Nat×Nat:=(133000380,2009177)
private def rt273:Nat×Nat:=(137648252,1939141)
private def rt274:Nat×Nat:=(132488758,2016886)
private def rt275:Nat×Nat:=(137298234,1944415)
private def rt276:Nat×Nat:=(133624603,1999771)
private def rt277:Nat×Nat:=(138075304,1932706)
private def rt278:Nat×Nat:=(133683100,1998889)
private def rt279:Nat×Nat:=(138115324,1932103)
private def rt280:Nat×Nat:=(97175204,2799862)
private def rt281:Nat×Nat:=(130837429,2041769)
private def rt282:Nat×Nat:=(97704616,2784506)
private def rt283:Nat×Nat:=(90908757,3003041)
private def rt284:Nat×Nat:=(88522918,3085728)
private def rt285:Nat×Nat:=(97175202,2799862)
private def rt286:Nat×Nat:=(128588155,2077922)
private def rt287:Nat×Nat:=(93066219,2928270)
private def rt288:Nat×Nat:=(97705948,2784467)
private def rt289:Nat×Nat:=(73040721,3769307)
private def rt290:Nat×Nat:=(81656912,3356360)
private def rt291:Nat×Nat:=(89088134,3066139)
private def rt292:Nat×Nat:=(90246791,3025983)
private def rt293:Nat×Nat:=(98097381,2773113)
private def rt294:Nat×Nat:=(134224847,1990726)
private def rt295:Nat×Nat:=(92622260,2943656)
private def rt296:Nat×Nat:=(48790017,5709005)
private def rt297:Nat×Nat:=(120107703,2240849)
private def rt298:Nat×Nat:=(226501928,1128085)
private def rt299:Nat×Nat:=(208833468,1227923)
private def rt300:Nat×Nat:=(180280916,1448972)
private def rt301:Nat×Nat:=(171801036,1519250)
private def rt302:Nat×Nat:=(58841279,4709437)
private def rt303:Nat×Nat:=(133294971,2004738)
private def rt304:Nat×Nat:=(137849792,1936104)
private def rt305:Nat×Nat:=(96491751,2819687)
private def rt306:Nat×Nat:=(115366711,2331934)
private def rt307:Nat×Nat:=(178478317,1463912)
private def rt308:Nat×Nat:=(237649808,1065093)
private def rt309:Nat×Nat:=(70846454,3889164)
private def rt310:Nat×Nat:=(71898410,3831703)
private def rt311:Nat×Nat:=(75187637,3655086)
private def rt312:Nat×Nat:=(97151243,2800557)
private def rt313:Nat×Nat:=(72566717,3795199)
private def rt314:Nat×Nat:=(75534059,3638643)
private def rt315:Nat×Nat:=(78589202,3493631)
private def rt316:Nat×Nat:=(76759325,3580486)
private def rt317:Nat×Nat:=(115561720,2328187)
private def rt318:Nat×Nat:=(141724513,1877719)
private def rt319:Nat×Nat:=(142704612,1862950)
private def rt320:Nat×Nat:=(141373698,1883005)
private def rt321:Nat×Nat:=(142464608,1866567)
private def rt322:Nat×Nat:=(75187440,3655096)
private def rt323:Nat×Nat:=(97987514,2776300)
private def rt324:Nat×Nat:=(72410073,3803755)
private def rt325:Nat×Nat:=(75659570,3632686)
private def rt326:Nat×Nat:=(122917953,2186858)
private def rt327:Nat×Nat:=(111777614,2416664)
private def rt328:Nat×Nat:=(114424254,2353520)
private def rt329:Nat×Nat:=(94167109,2890116)
private def rt330:Nat×Nat:=(103851265,2606213)
private def rt331:Nat×Nat:=(128833588,2073207)
private def rt332:Nat×Nat:=(135261057,1975112)
private def rt333:Nat×Nat:=(99717566,2726117)
private def rt334:Nat×Nat:=(134325075,1989216)
private def rt335:Nat×Nat:=(138446372,1927115)
private def rt336:Nat×Nat:=(129145214,2067267)
private def rt337:Nat×Nat:=(135474251,1971900)
private def rt338:Nat×Nat:=(49505743,5623985)
private def rt339:Nat×Nat:=(81182734,3375711)
private def rt340:Nat×Nat:=(101306339,2680032)
private def rt341:Nat×Nat:=(133744260,1997968)
private def rt342:Nat×Nat:=(138157166,1931473)
private def rt343:Nat×Nat:=(109289762,2476020)
private def rt344:Nat×Nat:=(115579143,2327852)
private def rt345:Nat×Nat:=(114861553,2343087)
private def rt346:Nat×Nat:=(173122084,1508302)
private def rt347:Nat×Nat:=(174084702,1500324)
private def rt348:Nat×Nat:=(169315678,1543429)
private def rt349:Nat×Nat:=(202624363,1263800)
private def rt350:Nat×Nat:=(143820476,1846136)
private def rt351:Nat×Nat:=(99505764,2732261)
private def rt352:Nat×Nat:=(190858577,1361309)
private def rt353:Nat×Nat:=(140734073,1892643)
private def rt354:Nat×Nat:=(102226031,2653355)
private def rt355:Nat×Nat:=(56954824,4871694)
private def rt356:Nat×Nat:=(93398221,2916764)
private def rt357:Nat×Nat:=(124190582,2162409)
private def rt358:Nat×Nat:=(98372371,2765136)
private def rt359:Nat×Nat:=(88025607,3102963)
private def rt360:Nat×Nat:=(155422436,1702184)
private def rt361:Nat×Nat:=(106086631,2552440)
private def rt362:Nat×Nat:=(116421754,2311664)
private def rt363:Nat×Nat:=(61326724,4512817)
private def rt364:Nat×Nat:=(108452248,2496001)
private def rt365:Nat×Nat:=(130580955,2045633)
private def rt366:Nat×Nat:=(106984013,2531031)
private def rt367:Nat×Nat:=(111344638,2426994)
private def rt368:Nat×Nat:=(129579233,2060727)
private def rt369:Nat×Nat:=(138060809,1932925)
private def rt370:Nat×Nat:=(109514761,2470652)
private def rt371:Nat×Nat:=(105584972,2564409)
private def rt372:Nat×Nat:=(108244197,2500965)
private def rt373:Nat×Nat:=(138129823,1931885)
private def rt374:Nat×Nat:=(150982333,1752920)
private def rt375:Nat×Nat:=(146456455,1806416)
private def rt376:Nat×Nat:=(157796391,1675057)
private def rt377:Nat×Nat:=(158565294,1666271)
private def rt378:Nat×Nat:=(111832397,2415357)
private def rt379:Nat×Nat:=(97368375,2794259)
private def rt380:Nat×Nat:=(88186354,3097392)
private def rt381:Nat×Nat:=(159307787,1657787)
private def rt382:Nat×Nat:=(91823879,2971326)
private def rt383:Nat×Nat:=(96351161,2823765)
private def rt384:Nat×Nat:=(100325469,2708484)
private def rt385:Nat×Nat:=(94104664,2892281)
private def rt386:Nat×Nat:=(97986309,2776335)
private def rt387:Nat×Nat:=(134978853,1979364)
private def rt388:Nat×Nat:=(138893644,1920375)
private def rt389:Nat×Nat:=(186563087,1396908)
private def rt390:Nat×Nat:=(129487366,2062112)
private def rt391:Nat×Nat:=(135708329,1968372)
private def rt392:Nat×Nat:=(181083492,1442321)
private def rt393:Nat×Nat:=(179074468,1458971)
private def rt394:Nat×Nat:=(112018210,2410924)
private def rt395:Nat×Nat:=(128653006,2076676)
private def rt396:Nat×Nat:=(175144679,1491539)
private def rt397:Nat×Nat:=(112002987,2411287)
private def rt398:Nat×Nat:=(128640240,2076921)
private def rt399:Nat×Nat:=(108336947,2498752)
private def rt400:Nat×Nat:=(111806025,2415986)
private def rt401:Nat×Nat:=(128663093,2076482)
private def rt402:Nat×Nat:=(108348818,2498469)
private def rt403:Nat×Nat:=(97622442,2786889)
private def rt404:Nat×Nat:=(66194494,4171337)
private def rt405:Nat×Nat:=(107226212,2525252)
private def rt406:Nat×Nat:=(74359301,3697283)
private def rt407:Nat×Nat:=(92681450,2941605)
private def rt408:Nat×Nat:=(104583794,2588295)
private def rt409:Nat×Nat:=(72112804,3819993)
private def rt410:Nat×Nat:=(116369989,2312658)
private def rt411:Nat×Nat:=(80650507,3397431)
private def rt412:Nat×Nat:=(117167515,2297336)
private def rt413:Nat×Nat:=(81203234,3374874)
private def rt414:Nat×Nat:=(115633979,2326799)
private def rt415:Nat×Nat:=(234652123,1082032)
private def rt416:Nat×Nat:=(134946213,1979856)
private def rt417:Nat×Nat:=(245897425,1018489)
private def rt418:Nat×Nat:=(53678570,5176999)
private def rt419:Nat×Nat:=(198622472,1296965)
private def rt420:Nat×Nat:=(115710622,2325326)
private def rt421:Nat×Nat:=(60952126,4542451)
private def rt422:Nat×Nat:=(69082092,3991490)
private def rt423:Nat×Nat:=(174818019,1494246)
private def rt424:Nat×Nat:=(134102679,1992567)
private def rt425:Nat×Nat:=(138402373,1927778)
private def rt426:Nat×Nat:=(134130637,1992146)
private def rt427:Nat×Nat:=(138421500,1927490)
private def rt428:Nat×Nat:=(133659121,1999251)
private def rt429:Nat×Nat:=(138098919,1932350)
private def rt430:Nat×Nat:=(106255779,2548405)
private def rt431:Nat×Nat:=(125295966,2141172)
private def rt432:Nat×Nat:=(102017711,2659398)
private def rt433:Nat×Nat:=(106220871,2549238)
private def rt434:Nat×Nat:=(125266957,2141729)
private def rt435:Nat×Nat:=(102002148,2659849)
private def rt436:Nat×Nat:=(99952175,2719312)
private def rt437:Nat×Nat:=(97937093,2777762)
private def rt438:Nat×Nat:=(93599173,2909799)
private def rt439:Nat×Nat:=(94157691,2890443)
private def rt440:Nat×Nat:=(96511051,2819127)
private def rt441:Nat×Nat:=(94934547,2864856)
private def rt442:Nat×Nat:=(73533394,3742396)
private def rt443:Nat×Nat:=(88555155,3084610)
private def rt444:Nat×Nat:=(88658038,3081045)
private def rt445:Nat×Nat:=(90992354,3000144)
private def rt446:Nat×Nat:=(97438498,2792225)
private def rt447:Nat×Nat:=(106164958,2550572)
private def rt448:Nat×Nat:=(92280261,2955509)
private def rt449:Nat×Nat:=(95380090,2851932)
private def rt450:Nat×Nat:=(95303174,2854163)
private def rt451:Nat×Nat:=(91309310,2989159)
private def rt452:Nat×Nat:=(91361503,2987351)
private def rt453:Nat×Nat:=(97438524,2792224)
private def rt454:Nat×Nat:=(106065514,2552944)
private def rt455:Nat×Nat:=(92442128,2949899)
private def rt456:Nat×Nat:=(95448236,2849955)
private def rt457:Nat×Nat:=(95289660,2854555)
private def rt458:Nat×Nat:=(91294159,2989684)
private def rt459:Nat×Nat:=(101883473,2663292)
private def rt460:Nat×Nat:=(100940712,2690638)
private def rt461:Nat×Nat:=(103333721,2621225)
private def rt462:Nat×Nat:=(116903875,2302401)
private def rt463:Nat×Nat:=(99215721,2740674)
private def rt464:Nat×Nat:=(101781534,2666249)
private def rt465:Nat×Nat:=(97298138,2796296)
private def rt466:Nat×Nat:=(106478273,2543097)
private def rt467:Nat×Nat:=(125477255,2137689)
private def rt468:Nat×Nat:=(70519449,3907026)
private def rt469:Nat×Nat:=(84519487,3239538)
private def rt470:Nat×Nat:=(85360625,3205211)
private def rt471:Nat×Nat:=(87384205,3125192)
private def rt472:Nat×Nat:=(85856232,3184985)
private def rt473:Nat×Nat:=(81573750,3359753)
private def rt474:Nat×Nat:=(198060713,1301621)
private def rt475:Nat×Nat:=(104901013,2580727)
private def rt476:Nat×Nat:=(115454789,2330241)
private def rt477:Nat×Nat:=(94681293,2872296)
private def rt478:Nat×Nat:=(98578513,2759157)
private def rt479:Nat×Nat:=(93351250,2918392)
private def rt480:Nat×Nat:=(88390976,3090300)
private def rt481:Nat×Nat:=(247665886,1008496)
private def rt482:Nat×Nat:=(174978732,1492915)
private def rt483:Nat×Nat:=(191653059,1354725)
private def rt484:Nat×Nat:=(108299534,2499645)
private def rt485:Nat×Nat:=(113396441,2378042)
private def rt486:Nat×Nat:=(106862414,2533932)
private def rt487:Nat×Nat:=(113391043,2378171)
private def rt488:Nat×Nat:=(106879676,2533520)
private def rt489:Nat×Nat:=(120054310,2241875)
private def rt490:Nat×Nat:=(113400707,2377940)
private def rt491:Nat×Nat:=(106848772,2534257)
private def rt492:Nat×Nat:=(170622423,1529018)
private def rt493:Nat×Nat:=(207005835,1238250)
private def rt494:Nat×Nat:=(174411415,1497616)
private def rt495:Nat×Nat:=(95816781,2839265)
private def rt496:Nat×Nat:=(106645981,2539095)
private def rt497:Nat×Nat:=(100450954,2704844)
private def rt498:Nat×Nat:=(107057951,2529267)
private def rt499:Nat×Nat:=(100008712,2717672)
private def rt500:Nat×Nat:=(232406343,1094722)
private def rt501:Nat×Nat:=(107180488,2526343)
private def rt502:Nat×Nat:=(115393767,2331414)
private def rt503:Nat×Nat:=(95490679,2848724)
private def rt504:Nat×Nat:=(100212157,2711771)
private def rt505:Nat×Nat:=(95829488,2838896)
private def rt506:Nat×Nat:=(106801004,2535397)
private def rt507:Nat×Nat:=(118158480,2278298)
private def rt508:Nat×Nat:=(95180697,2857716)
private def rt509:Nat×Nat:=(100713145,2697239)
private def rt510:Nat×Nat:=(93438429,2915370)
private def rt511:Nat×Nat:=(93034392,2929373)
private def rt512:Nat×Nat:=(96497580,2819517)
private def rt513:Nat×Nat:=(101430935,2676418)
private def rt514:Nat×Nat:=(94436893,2880766)
private def rt515:Nat×Nat:=(87642432,3116243)
private def rt516:Nat×Nat:=(96083250,2831536)
private def rt517:Nat×Nat:=(84387016,3244944)
private def rt518:Nat×Nat:=(80121078,3420920)
private def rt519:Nat×Nat:=(86789464,3146900)
private def rt520:Nat×Nat:=(93204865,2923465)
private def rt521:Nat×Nat:=(97264401,2797275)
private def rt522:Nat×Nat:=(87933768,3106146)
private def rt523:Nat×Nat:=(90278869,3024871)
private def rt524:Nat×Nat:=(92413001,2950909)
private def rt525:Nat×Nat:=(87749425,3112535)
private def rt526:Nat×Nat:=(90637430,3012445)
private def rt527:Nat×Nat:=(92728913,2939960)
private def rt528:Nat×Nat:=(92143164,2960260)
private def rt529:Nat×Nat:=(98835159,2751713)
private def rt530:Nat×Nat:=(101880086,2663390)
private def rt531:Nat×Nat:=(107138529,2527344)
private def rt532:Nat×Nat:=(99756628,2724984)
private def rt533:Nat×Nat:=(106574035,2540812)
private def rt534:Nat×Nat:=(120701263,2229446)
private def rt535:Nat×Nat:=(95202954,2857070)
private def rt536:Nat×Nat:=(100222077,2711483)
private def rt537:Nat×Nat:=(94150849,2890680)
private def rt538:Nat×Nat:=(92205909,2958086)
private def rt539:Nat×Nat:=(78830843,3482161)
private def rt540:Nat×Nat:=(75637108,3633752)
private def rt541:Nat×Nat:=(100049887,2716478)
private def rt542:Nat×Nat:=(87193699,3131794)
private def rt543:Nat×Nat:=(84090248,3257055)
private def rt544:Nat×Nat:=(89537317,3050572)
private def rt545:Nat×Nat:=(79108847,3468966)
private def rt546:Nat×Nat:=(78166708,3513684)
private def rt547:Nat×Nat:=(79050335,3471743)
private def rt548:Nat×Nat:=(77551828,3542870)
private def rt549:Nat×Nat:=(175975496,1484654)
private def rt550:Nat×Nat:=(202909654,1261435)
private def rt551:Nat×Nat:=(95124889,2859334)
private def rt552:Nat×Nat:=(54178960,5127989)
private def rt553:Nat×Nat:=(90008020,3034258)
private def rt554:Nat×Nat:=(155422405,1702184)
private def rt555:Nat×Nat:=(88242118,3095459)
private def rt556:Nat×Nat:=(90618109,3013114)
private def rt557:Nat×Nat:=(108042447,2505778)
private def rt558:Nat×Nat:=(150583677,1757476)
private def rt559:Nat×Nat:=(93164799,2924854)
private def rt560:Nat×Nat:=(89488500,3052263)
private def rt561:Nat×Nat:=(164151198,1602442)
private def rt562:Nat×Nat:=(116405733,2311972)
private def rt563:Nat×Nat:=(162818563,1617670)
private def rt564:Nat×Nat:=(115460712,2330128)
private def rt565:Nat×Nat:=(117219982,2296328)
private def rt566:Nat×Nat:=(180904345,1443806)
private def rt567:Nat×Nat:=(314537932,766963)
private def rt568:Nat×Nat:=(70806941,3891322)
private def rt569:Nat×Nat:=(71769559,3838741)
private def rt570:Nat×Nat:=(104602090,2587859)
private def rt571:Nat×Nat:=(149469192,1770211)
private def rt572:Nat×Nat:=(112052718,2410101)
private def rt573:Nat×Nat:=(93992372,2896172)
private def rt574:Nat×Nat:=(104561031,2588838)
private def rt575:Nat×Nat:=(149434761,1770604)
private def rt576:Nat×Nat:=(94673046,2872582)
private def rt577:Nat×Nat:=(112037796,2410457)
private def rt578:Nat×Nat:=(94040087,2894519)
private def rt579:Nat×Nat:=(142672882,1863428)
private def rt580:Nat×Nat:=(143353424,1853174)
private def rt581:Nat×Nat:=(104029787,2601513)
private def rt582:Nat×Nat:=(149496401,1769900)
private def rt583:Nat×Nat:=(94705065,2871512)
private def rt584:Nat×Nat:=(112064510,2409819)
private def rt585:Nat×Nat:=(93954666,2897479)
private def rt586:Nat×Nat:=(250105430,994711)
private def rt587:Nat×Nat:=(135012925,1978851)
private def rt588:Nat×Nat:=(138916954,1920024)
private def rt589:Nat×Nat:=(135099239,1977550)
private def rt590:Nat×Nat:=(138976004,1919134)
private def rt591:Nat×Nat:=(107285024,2523849)
private def rt592:Nat×Nat:=(229114045,1113325)
private def rt593:Nat×Nat:=(158888282,1662580)
private def rt594:Nat×Nat:=(224720581,1138151)
private def rt595:Nat×Nat:=(98675837,2756334)
private def rt596:Nat×Nat:=(128027375,2088696)
private def rt597:Nat×Nat:=(134709499,1983423)
private def rt598:Nat×Nat:=(96866641,2808812)
private def rt599:Nat×Nat:=(129221717,2066115)
private def rt600:Nat×Nat:=(135526589,1971111)
private def rt601:Nat×Nat:=(101090066,2686306)
private def rt602:Nat×Nat:=(117099815,2298637)
private def rt603:Nat×Nat:=(64013564,4319794)
private def rt604:Nat×Nat:=(104973600,2578995)
private def rt605:Nat×Nat:=(217481120,1179059)
private def rt606:Nat×Nat:=(110739388,2441434)
private def rt607:Nat×Nat:=(64192598,4307182)
private def rt608:Nat×Nat:=(105267192,2571991)
private def rt609:Nat×Nat:=(107187815,2526168)
private def rt610:Nat×Nat:=(61173168,4524964)
private def rt611:Nat×Nat:=(100315735,2708766)
private def rt612:Nat×Nat:=(75461739,3642076)
private def rt613:Nat×Nat:=(149258685,1772616)
private def rt614:Nat×Nat:=(107285908,2523828)
private def rt615:Nat×Nat:=(168422885,1553631)
private def rt616:Nat×Nat:=(215506546,1190216)
private def rt617:Nat×Nat:=(105907705,2556709)
private def rt618:Nat×Nat:=(108967430,2483710)
private def rt619:Nat×Nat:=(109125010,2479950)
private def rt620:Nat×Nat:=(93696334,2906432)
private def rt621:Nat×Nat:=(93143832,2925580)
private def rt622:Nat×Nat:=(141990599,1873709)
private def rt623:Nat×Nat:=(103650827,2612027)
private def rt624:Nat×Nat:=(146552922,1804963)
private def rt625:Nat×Nat:=(94101448,2892392)
private def rt626:Nat×Nat:=(111821389,2415620)
private def rt627:Nat×Nat:=(103572172,2614308)
private def rt628:Nat×Nat:=(146487557,1805948)
private def rt629:Nat×Nat:=(94066381,2893607)
private def rt630:Nat×Nat:=(112960093,2388452)
private def rt631:Nat×Nat:=(93475680,2914079)
private def rt632:Nat×Nat:=(73631862,3737018)
private def rt633:Nat×Nat:=(182395610,1431447)
private def rt634:Nat×Nat:=(89497696,3051945)
private def rt635:Nat×Nat:=(102929548,2632949)
private def rt636:Nat×Nat:=(137272587,1944802)
private def rt637:Nat×Nat:=(94042234,2894444)
private def rt638:Nat×Nat:=(111185344,2430795)
private def rt639:Nat×Nat:=(95944122,2835571)
private def rt640:Nat×Nat:=(69702073,3952877)
private def rt641:Nat×Nat:=(175850590,1485689)
private def rt642:Nat×Nat:=(93140982,2925679)
private def rt643:Nat×Nat:=(111449320,2424497)
private def rt644:Nat×Nat:=(94712652,2871292)
private def rt645:Nat×Nat:=(112570098,2397757)
private def rt646:Nat×Nat:=(92462456,2949195)
private def rt647:Nat×Nat:=(88489156,3086898)
private def rt648:Nat×Nat:=(89409480,3055002)
private def rt649:Nat×Nat:=(92489267,2948266)
private def rt650:Nat×Nat:=(117199297,2296726)
private def rt651:Nat×Nat:=(89311414,3058401)
private def rt652:Nat×Nat:=(90819743,3006126)
private def rt653:Nat×Nat:=(92917713,2933417)
private def rt654:Nat×Nat:=(46960184,5936659)
private def rt655:Nat×Nat:=(58353357,4748239)
private def rt656:Nat×Nat:=(53875352,5157726)
private def rt657:Nat×Nat:=(60749188,4558505)
private def rt658:Nat×Nat:=(62709666,4411646)
private def rt659:Nat×Nat:=(90807712,3006543)
private def rt660:Nat×Nat:=(62095014,4454945)
private def rt661:Nat×Nat:=(91086283,2996889)
private def rt662:Nat×Nat:=(64955581,4253434)
private def rt663:Nat×Nat:=(104507097,2590125)
private def rt664:Nat×Nat:=(115727837,2324996)
private def rt665:Nat×Nat:=(89937547,3036701)
private def rt666:Nat×Nat:=(96419514,2821782)
private def rt667:Nat×Nat:=(102318349,2650677)
private def rt668:Nat×Nat:=(89428016,3054360)
private def rt669:Nat×Nat:=(64914489,4256329)
private def rt670:Nat×Nat:=(119637369,2249885)
private def rt671:Nat×Nat:=(115159365,2335982)
private def rt672:Nat×Nat:=(122033201,2203856)
private def rt673:Nat×Nat:=(123993679,2166191)
private def rt674:Nat×Nat:=(123729275,2171271)
private def rt675:Nat×Nat:=(123379026,2178000)
private def rt676:Nat×Nat:=(89261046,3060146)
private def rt677:Nat×Nat:=(126239593,2123043)
private def rt678:Nat×Nat:=(100534645,2702416)
private def rt679:Nat×Nat:=(122430398,2196225)
private def rt680:Nat×Nat:=(89843896,3039946)
private def rt681:Nat×Nat:=(92620541,2943716)
private def rt682:Nat×Nat:=(99919620,2720256)
private def rt683:Nat×Nat:=(126198501,2123832)
private def rt684:Nat×Nat:=(90576094,3014571)
private def rt685:Nat×Nat:=(100155932,2713402)
private def rt686:Nat×Nat:=(122155533,2201506)
private def rt687:Nat×Nat:=(89957922,3035995)
private def rt688:Nat×Nat:=(92808900,2937188)
private def rt689:Nat×Nat:=(99869316,2721715)
private def rt690:Nat×Nat:=(141639737,1878996)
private def rt691:Nat×Nat:=(142646614,1863824)
private def rt692:Nat×Nat:=(118241810,2276697)
private def rt693:Nat×Nat:=(141220604,1885312)
private def rt694:Nat×Nat:=(142359871,1868145)
private def rt695:Nat×Nat:=(54769952,5070105)
private def rt696:Nat×Nat:=(117298044,2294829)
private def rt697:Nat×Nat:=(113504850,2375455)
private def rt698:Nat×Nat:=(142270774,1869488)
private def rt699:Nat×Nat:=(143078328,1857319)
private def rt700:Nat×Nat:=(66109888,4176606)
private def rt701:Nat×Nat:=(119662723,2249398)
private def rt702:Nat×Nat:=(142341981,1868415)
private def rt703:Nat×Nat:=(143127043,1856585)
private def rt704:Nat×Nat:=(66878790,4128717)
private def rt705:Nat×Nat:=(119823059,2246318)
private def rt706:Nat×Nat:=(181814553,1436262)
private def rt707:Nat×Nat:=(159637202,1654023)
private def rt708:Nat×Nat:=(161961541,1627463)
private def rt709:Nat×Nat:=(108450725,2496038)
private def rt710:Nat×Nat:=(95138570,2858938)
private def rt711:Nat×Nat:=(103433010,2618345)
private def rt712:Nat×Nat:=(88939649,3071285)
private def rt713:Nat×Nat:=(115653350,2326427)
private def rt714:Nat×Nat:=(142706954,1862915)
private def rt715:Nat×Nat:=(143376734,1852823)
private def rt716:Nat×Nat:=(120736502,2228769)
private def rt717:Nat×Nat:=(142793268,1861614)
private def rt718:Nat×Nat:=(143435784,1851933)
private def rt719:Nat×Nat:=(120930857,2225035)
private def rt720:Nat×Nat:=(114703379,2346861)
private def rt721:Nat×Nat:=(113551354,2374346)
private def rt722:Nat×Nat:=(116108946,2317674)
private def rt723:Nat×Nat:=(116240666,2315143)
private def rt724:Nat×Nat:=(104152161,2598593)
private def rt725:Nat×Nat:=(146961410,1798866)
private def rt726:Nat×Nat:=(94357578,2883515)
private def rt727:Nat×Nat:=(113182815,2383139)
private def rt728:Nat×Nat:=(92778909,2938227)
private def rt729:Nat×Nat:=(145068286,1827334)
private def rt730:Nat×Nat:=(94335557,2884278)
private def rt731:Nat×Nat:=(111212764,2430140)
private def rt732:Nat×Nat:=(94431616,2880949)
private def rt733:Nat×Nat:=(75516487,3639477)
private def rt734:Nat×Nat:=(176966768,1476439)
private def rt735:Nat×Nat:=(82017762,3341633)
private def rt736:Nat×Nat:=(90370711,3021688)
private def rt737:Nat×Nat:=(92639413,2943062)
private def rt738:Nat×Nat:=(98097379,2773113)
private def rt739:Nat×Nat:=(134233490,1990596)
private def rt740:Nat×Nat:=(93976156,2896734)
private def rt741:Nat×Nat:=(98564769,2759556)
private def rt742:Nat×Nat:=(81142838,3377339)
private def rt743:Nat×Nat:=(99236670,2740066)
private def rt744:Nat×Nat:=(94271945,2886483)
private def rt745:Nat×Nat:=(111912539,2413445)
private def rt746:Nat×Nat:=(112827763,2391610)
private def rt747:Nat×Nat:=(119028952,2261574)
private def rt748:Nat×Nat:=(147566075,1791957)
private def rt749:Nat×Nat:=(92734872,2939754)
private def rt750:Nat×Nat:=(97563078,2788611)
private def rt751:Nat×Nat:=(112727871,2393993)
private def rt752:Nat×Nat:=(124620577,2154147)
private def rt753:Nat×Nat:=(92759965,2938884)
private def rt754:Nat×Nat:=(98557303,2759772)
private def rt755:Nat×Nat:=(106237608,2548838)
private def rt756:Nat×Nat:=(115841378,2322814)
private def rt757:Nat×Nat:=(113198959,2382753)
private def rt758:Nat×Nat:=(165459424,1587493)
private def rt759:Nat×Nat:=(123782480,2170249)
private def rt760:Nat×Nat:=(102690082,2639895)
private def rt761:Nat×Nat:=(124534457,2155802)
private def rt762:Nat×Nat:=(103313924,2621799)
private def rt763:Nat×Nat:=(124249145,2161283)
private def rt764:Nat×Nat:=(133237521,2005603)
private def rt765:Nat×Nat:=(141646267,1878898)
private def rt766:Nat×Nat:=(118289620,2275778)
private def rt767:Nat×Nat:=(123168850,2182038)
private def rt768:Nat×Nat:=(122780909,2189491)
private def rt769:Nat×Nat:=(125687725,2133645)
private def rt770:Nat×Nat:=(103710250,2610303)
private def rt771:Nat×Nat:=(126567289,2116747)
private def rt772:Nat×Nat:=(105469974,2567153)
private def rt773:Nat×Nat:=(109820416,2463359)
private def rt774:Nat×Nat:=(122984712,2185576)
private def rt775:Nat×Nat:=(102424185,2647608)
private def rt776:Nat×Nat:=(106648995,2539023)
private def rt777:Nat×Nat:=(117519026,2290583)
private def rt778:Nat×Nat:=(208896693,1227566)
private def rt779:Nat×Nat:=(114981515,2340225)
private def rt780:Nat×Nat:=(115065095,2338231)
private def rt781:Nat×Nat:=(194955189,1327358)
private def rt782:Nat×Nat:=(125492755,2137391)
private def rt783:Nat×Nat:=(83272559,3290425)
private def rt784:Nat×Nat:=(133614439,1999924)
private def rt785:Nat×Nat:=(96793694,2810928)
private def rt786:Nat×Nat:=(120643683,2230552)
private def rt787:Nat×Nat:=(117776792,2285631)
private def rt788:Nat×Nat:=(81625495,3357642)
private def rt789:Nat×Nat:=(229240123,1112613)
private def rt790:Nat×Nat:=(118039673,2280580)
private def rt791:Nat×Nat:=(83552546,3278999)
private def rt792:Nat×Nat:=(104139912,2598886)
private def rt793:Nat×Nat:=(114369546,2354825)
private def rt794:Nat×Nat:=(80432325,3406335)
private def rt795:Nat×Nat:=(225889180,1131548)
private def rt796:Nat×Nat:=(100250869,2710648)
private def rt797:Nat×Nat:=(163776082,1606729)
private def rt798:Nat×Nat:=(101157122,2684361)
private def rt799:Nat×Nat:=(185443250,1406189)
private def rt800:Nat×Nat:=(146447337,1806554)
private def rt801:Nat×Nat:=(215812763,1188486)
private def rt802:Nat×Nat:=(197021484,1310234)
private def rt803:Nat×Nat:=(107119589,2527796)
private def rt804:Nat×Nat:=(74243355,3703616)
private def rt805:Nat×Nat:=(165270254,1589655)
private def rt806:Nat×Nat:=(92536935,2946613)
private def rt807:Nat×Nat:=(118524332,2271269)
private def rt808:Nat×Nat:=(117734399,2286445)
private def rt809:Nat×Nat:=(79772689,3437456)
private def rt810:Nat×Nat:=(128503157,2079555)
private def rt811:Nat×Nat:=(119623517,2250151)
private def rt812:Nat×Nat:=(108826297,2487077)
private def rt813:Nat×Nat:=(154116511,1717107)
private def rt814:Nat×Nat:=(188663738,1379499)
private def rt815:Nat×Nat:=(164228002,1601565)
private def rt816:Nat×Nat:=(189883539,1369390)
private def rt817:Nat×Nat:=(179669500,1454040)
private def rt818:Nat×Nat:=(106792195,2535607)
private def rt819:Nat×Nat:=(194626205,1330085)
private def rt820:Nat×Nat:=(247987475,1006679)
private def rt821:Nat×Nat:=(135020376,1978739)
private def rt822:Nat×Nat:=(138922051,1919947)
private def rt823:Nat×Nat:=(168687610,1550606)
private def rt824:Nat×Nat:=(135117796,1977271)
private def rt825:Nat×Nat:=(138988699,1918943)
private def rt826:Nat×Nat:=(117862402,2283986)
private def rt827:Nat×Nat:=(105264535,2572054)
private def rt828:Nat×Nat:=(135422405,1972681)
private def rt829:Nat×Nat:=(139197093,1915803)
private def rt830:Nat×Nat:=(120155272,2239935)
private def rt831:Nat×Nat:=(137456413,1942032)
private def rt832:Nat×Nat:=(140588628,1894835)
private def rt833:Nat×Nat:=(122586860,2193219)
private def rt834:Nat×Nat:=(135179686,1976338)
private def rt835:Nat×Nat:=(139031041,1918305)
private def rt836:Nat×Nat:=(135454486,1972197)
private def rt837:Nat×Nat:=(139219041,1915472)
private def rt838:Nat×Nat:=(118491930,2271892)
private def rt839:Nat×Nat:=(167753751,1561277)
private def rt840:Nat×Nat:=(118960438,2262891)
private def rt841:Nat×Nat:=(135737417,1967934)
private def rt842:Nat×Nat:=(139412604,1912555)
private def rt843:Nat×Nat:=(196480095,1314721)
private def rt844:Nat×Nat:=(121356921,2216849)
private def rt845:Nat×Nat:=(129528889,2061486)
private def rt846:Nat×Nat:=(135736736,1967944)
private def rt847:Nat×Nat:=(129626309,2060018)
private def rt848:Nat×Nat:=(135803384,1966940)
private def rt849:Nat×Nat:=(129930918,2055428)
private def rt850:Nat×Nat:=(136011778,1963800)
private def rt851:Nat×Nat:=(131964926,2024779)
private def rt852:Nat×Nat:=(137403313,1942832)
private def rt853:Nat×Nat:=(129688199,2059086)
private def rt854:Nat×Nat:=(135845726,1966302)
private def rt855:Nat×Nat:=(129962999,2054945)
private def rt856:Nat×Nat:=(136033726,1963469)
private def rt857:Nat×Nat:=(130245930,2050681)
private def rt858:Nat×Nat:=(136227289,1960553)
private def rt859:Nat×Nat:=(135567956,1970488)
private def rt860:Nat×Nat:=(139296670,1914302)
private def rt861:Nat×Nat:=(129741907,2058276)
private def rt862:Nat×Nat:=(135882469,1965748)
private def rt863:Nat×Nat:=(73146663,3763520)
private def rt864:Nat×Nat:=(129712538,2058719)
private def rt865:Nat×Nat:=(135862377,1966051)
private def rt866:Nat×Nat:=(135204025,1975971)
private def rt867:Nat×Nat:=(139047692,1918054)
private def rt868:Nat×Nat:=(143261985,1854552)
private def rt869:Nat×Nat:=(143756450,1847101)
private def rt870:Nat×Nat:=(180037718,1450988)
private def rt871:Nat×Nat:=(142898054,1860035)
private def rt872:Nat×Nat:=(143507472,1850853)
private def rt873:Nat×Nat:=(135422387,1972681)
private def rt874:Nat×Nat:=(139197081,1915803)
private def rt875:Nat×Nat:=(120155222,2239936)
private def rt876:Nat×Nat:=(137533859,1940865)
private def rt877:Nat×Nat:=(140641611,1894036)
private def rt878:Nat×Nat:=(135165180,1976557)
private def rt879:Nat×Nat:=(139021116,1918454)
private def rt880:Nat×Nat:=(135466110,1972022)
private def rt881:Nat×Nat:=(139226993,1915352)
private def rt882:Nat×Nat:=(129521438,2061598)
private def rt883:Nat×Nat:=(135731639,1968021)
private def rt884:Nat×Nat:=(129607752,2060298)
private def rt885:Nat×Nat:=(135790689,1967131)
private def rt886:Nat×Nat:=(129163220,2066996)
private def rt887:Nat×Nat:=(135486569,1971714)
private def rt888:Nat×Nat:=(100883207,2692306)
private def rt889:Nat×Nat:=(129641296,2059792)
private def rt890:Nat×Nat:=(135813638,1966786)
private def rt891:Nat×Nat:=(102573778,2643268)
private def rt892:Nat×Nat:=(110955691,2436274)
private def rt893:Nat×Nat:=(62247425,4444208)
private def rt894:Nat×Nat:=(129365495,2063948)
private def rt895:Nat×Nat:=(135624953,1969629)
private def rt896:Nat×Nat:=(102077371,2657667)
private def rt897:Nat×Nat:=(101598490,2671558)
private def rt898:Nat×Nat:=(129669254,2059371)
private def rt899:Nat×Nat:=(135832765,1966497)
private def rt900:Nat×Nat:=(129197738,2066476)
private def rt901:Nat×Nat:=(135510184,1971358)
private def rt902:Nat×Nat:=(247737481,1008092)
private def rt903:Nat×Nat:=(110255268,2452984)
private def rt904:Nat×Nat:=(136106357,1962375)
private def rt905:Nat×Nat:=(139773158,1907122)
private def rt906:Nat×Nat:=(115652750,2326438)
private def rt907:Nat×Nat:=(110330581,2451188)
private def rt908:Nat×Nat:=(109060415,2481491)
private def rt909:Nat×Nat:=(134417685,1987820)
private def rt910:Nat×Nat:=(138617879,1924530)
private def rt911:Nat×Nat:=(101389688,2677615)
private def rt912:Nat×Nat:=(134248223,1990374)
private def rt913:Nat×Nat:=(138501945,1926277)
private def rt914:Nat×Nat:=(134427379,1987674)
private def rt915:Nat×Nat:=(138624511,1924431)
private def rt916:Nat×Nat:=(75566421,3637107)
private def rt917:Nat×Nat:=(133884293,1995858)
private def rt918:Nat×Nat:=(138252967,1930029)
private def rt919:Nat×Nat:=(68768884,4010998)
private def rt920:Nat×Nat:=(69034100,3994479)
private def rt921:Nat×Nat:=(63256896,4373097)
private def rt922:Nat×Nat:=(239357409,1055444)
private def rt923:Nat×Nat:=(107829128,2510868)
private def rt924:Nat×Nat:=(62445263,4430272)
private def rt925:Nat×Nat:=(142631878,1864046)
private def rt926:Nat×Nat:=(143325372,1853597)
private def rt927:Nat×Nat:=(70009153,3934899)
private def rt928:Nat×Nat:=(120475823,2233777)
private def rt929:Nat×Nat:=(144495052,1835971)
private def rt930:Nat×Nat:=(144600033,1834390)
private def rt931:Nat×Nat:=(90128050,3030098)
private def rt932:Nat×Nat:=(142441248,1866919)
private def rt933:Nat×Nat:=(143194955,1855562)
private def rt934:Nat×Nat:=(67950699,4061956)
private def rt935:Nat×Nat:=(120046581,2242023)
private def rt936:Nat×Nat:=(142656501,1863675)
private def rt937:Nat×Nat:=(143342217,1853343)
private def rt938:Nat×Nat:=(70275038,3920376)
private def rt939:Nat×Nat:=(120531267,2232712)
private def rt940:Nat×Nat:=(234700317,1081760)
private def rt941:Nat×Nat:=(143116416,1856745)
private def rt942:Nat×Nat:=(143656861,1848602)
private def rt943:Nat×Nat:=(121658491,2211055)
private def rt944:Nat×Nat:=(145227888,1824929)
private def rt945:Nat×Nat:=(145101391,1826835)
private def rt946:Nat×Nat:=(142859209,1860621)
private def rt947:Nat×Nat:=(143480896,1851253)
private def rt948:Nat×Nat:=(121079336,2222182)
private def rt949:Nat×Nat:=(143160139,1856086)
private def rt950:Nat×Nat:=(143686773,1848151)
private def rt951:Nat×Nat:=(121756943,2209164)
private def rt952:Nat×Nat:=(120659783,2230243)
private def rt953:Nat×Nat:=(117185436,2296992)
private def rt954:Nat×Nat:=(136199124,1960977)
private def rt955:Nat×Nat:=(139836623,1906166)
private def rt956:Nat×Nat:=(121906021,2206300)
private def rt957:Nat×Nat:=(133826878,1996723)
private def rt958:Nat×Nat:=(138213688,1930621)
private def rt959:Nat×Nat:=(116564410,2308923)
private def rt960:Nat×Nat:=(117248389,2295783)
private def rt961:Nat×Nat:=(116186671,2316180)
private def rt962:Nat×Nat:=(128537669,2078892)
private def rt963:Nat×Nat:=(135058608,1978163)
private def rt964:Nat×Nat:=(81940271,3344796)
private def rt965:Nat×Nat:=(52976808,5245733)
private def rt966:Nat×Nat:=(102725322,2638873)
private def rt967:Nat×Nat:=(71070640,3876918)
private def rt968:Nat×Nat:=(125631775,2134720)
private def rt969:Nat×Nat:=(66067846,4179225)
private def rt970:Nat×Nat:=(119346527,2255473)
private def rt971:Nat×Nat:=(113800513,2368402)
private def rt972:Nat×Nat:=(84644836,3234422)
private def rt973:Nat×Nat:=(83746509,3271083)
private def rt974:Nat×Nat:=(141679189,1878402)
private def rt975:Nat×Nat:=(84661733,3233733)
private def rt976:Nat×Nat:=(142837846,1860943)
private def rt977:Nat×Nat:=(90862922,3004630)
private def rt978:Nat×Nat:=(119207442,2258145)
private def rt979:Nat×Nat:=(84470256,3241547)
private def rt980:Nat×Nat:=(96328477,2824423)

namespace p_27_11_9_0_0_v
private def lg : Ledger := ⟨vx1,vx24,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![624884060127,108455901454,29999878528,437015400],
vx0,
![1114570373840,0,0,0],
vx0,
vx0,
![0,40013374136,0,545017126],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,88819682736,6044374737,0],
![14123827930133,648935336584,160741666284,2104782158],
vx0,
![27564707872140,552734620171,0,0],
vx5] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1467543540539,104802302778,16762255160,538397562]
  | some i => match i.val with
    | 1 => ![339162323400,51041109132,8669967003,546762873]
    | 3 => ![738978220801,59395480719,13236652540,259662526]
    | 4 => ![579802654846,54741731620,11418553598,328538437]
    | 5 => ![1347123826539,103893618040,15386824228,562669147]
    | 7 => ![1347123826539,103893618040,15573434335,562669147]
    | 9 => ![1375165327539,111016034174,17905394516,557016367]
    | 10 => ![1347123826539,103893618040,15386824228,562669147]
    | 12 => ![1412192639588,108828649409,16591597504,549554447]
    | 13 => ![1347123826539,103893618040,16578821642,562669147]
    | 15 => ![1683733539584,117345091144,21611452376,494824832]
    | 16 => ![2346696225539,127769991648,26803910383,361206697]
    | 17 => ![1347123826539,103893618040,15954821685,562669147]
    | 18 => ![1451880364970,108817949476,16583350108,541554167]
    | 23 => ![1619752568940,112007302484,18500782348,507720432]
    | 24 => ![1394588899010,107968883203,15928968952,553102302]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(187291983,1390868),rt2,rt2,(141887851,1875258),(128282171,2083801),(94591874,2875395),rt2,rt549,rt1,rt2,rt550,rt2,rt4,rt2,rt0,rt2,rt2,rt1,rt1,rt295,rt296,rt3,rt814,rt140,rt157] [rt120,rt120,rt120,rt120,rt120,rt120,rt256,rt256,rt815,rt815,rt86,rt20,rt20,rt20,rt86,rt20,rt20,rt20,rt86,rt20,rt20,rt378,rt378,rt140,rt157],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt4,(224698128,1138278),rt2,(211080056,1215229),rt0,(140720011,1892855),rt13,rt1,rt0,rt2,rt1,rt1,rt2,rt2,rt1,rt3,rt0,rt0,rt0,(103367402,2620248),(56411946,4919617),rt1,(193185110,1342028),(132915604,2010454),(137590254,1940015)] [rt158,rt158,rt158,rt158,rt158,rt158,rt257,rt257,rt816,rt816,rt551,rt143,rt143,rt143,rt551,rt143,rt143,rt143,rt551,rt143,(92507973,2947617),(114512487,2351415),(114512487,2351415),(132915604,2010454),(137590254,1940015)],
quote90 11937 54740946090 8045946900 169532929 1540946 169532929 1540946 119793929 2246877 98005851 2775768 [(242263714,1039022),(195373951,1323888),rt1,rt0,(165934042,1582070),(122355375,2197667),rt4,rt1,rt0,rt1,(217077626,1181339),rt1,rt0,rt1,rt0,rt0,rt4,rt2,rt0,(99089522,2744334),(53377487,5206489),rt3,(191385052,1356946),(132441740,2017594),(137266067,1944900)] [rt159,rt159,rt159,rt159,rt159,rt159,rt552,rt552,rt817,rt817,rt553,rt144,rt144,rt144,rt553,rt144,rt144,rt144,rt553,rt144,(87531870,3120074),(113445484,2376872),(113445484,2376872),(132441740,2017594),(137266067,1944900)],
quote90 11937 103892825714 5473539320 130396745 2048409 0 0 0 0 0 0 [rt4,rt11,rt11,rt6,rt6,rt554,rt2,rt4,rt6,rt2,rt0,rt1,rt6,rt0,rt6,rt6,rt4,rt0,rt2,rt818,rt302,(315105021,764969),rt819,rt303,rt304] [rt5,rt5,rt5,rt5,rt5,rt5,rt91,rt91,rt6,rt9,rt92,rt21,rt21,rt21,rt92,rt21,rt21,rt21,rt92,rt21,rt305,rt306,rt306,rt303,rt304],
quote90 11937 103892825714 5701290649 131978186 2024579 0 0 0 0 0 0 [rt2,rt1,rt3,rt0,rt0,rt141,rt0,rt2,rt1,rt0,rt0,rt13,rt2,rt1,rt2,rt0,rt1,rt4,rt2,(107231278,2525131),rt302,rt3,rt819,rt303,rt304] [rt5,rt5,rt5,rt5,rt5,rt5,rt91,rt91,rt474,rt474,rt92,rt21,rt21,rt21,rt92,rt21,rt21,rt21,rt92,rt21,rt305,rt306,rt306,rt303,rt304],
quote90 11937 111015228709 5110008159 151740561 1744256 0 0 0 0 0 0 [rt1,rt2,rt0,rt2,rt2,(180862509,1444152),rt3,rt0,rt0,rt3,rt0,rt3,rt2,rt3,rt1,rt0,rt1,rt2,rt1,(112718243,2394222),(59375849,4667148),(315618431,763164),(194943315,1327457),(133378450,2003480),(137906903,1935244)] [rt555,rt555,rt555,rt555,rt555,rt555,(64293725,4300058),(64293725,4300058),(199860087,1286709),(199860087,1286709),(100122785,2714363),rt379,rt379,rt379,(100122785,2714363),rt379,rt379,rt379,(100122785,2714363),rt379,rt379,(115554682,2328322),(115554682,2328322),(133378450,2003480),(137906903,1935244)],
quote90 11937 103892825714 5796428687 130396745 2048409 0 0 0 0 0 0 [rt6,rt2,rt2,rt0,rt2,rt2,rt3,rt0,rt0,rt2,rt1,rt4,rt1,rt2,rt2,rt0,rt1,rt2,rt0,rt818,rt302,rt2,rt0,rt303,rt304] [rt5,rt5,rt5,rt5,rt5,rt5,rt91,rt91,rt0,rt474,rt92,rt21,rt21,rt21,rt92,rt21,rt21,rt21,rt92,rt21,rt305,rt306,rt306,rt303,rt304],
quote90 11937 108827861493 5015345585 140606687 1894562 0 0 0 0 0 0 [rt0,rt2,rt0,rt0,rt0,(167591832,1563127),rt0,rt0,rt1,rt2,(240162210,1050897),rt2,rt3,rt0,rt0,rt0,rt0,rt3,rt1,(109626956,2467975),(60081726,4611307),rt1,(195362045,1323986),(133488680,2001819),(137982315,1934107)] [rt556,rt556,rt556,rt556,rt556,rt556,(65484012,4216209),(65484012,4216209),rt2,rt0,(101313071,2679837),rt11,rt11,rt11,(101313071,2679837),rt11,rt11,rt11,(101313071,2679837),rt11,(98525917,2760683),(115802888,2323554),(115802888,2323554),(133488680,2001819),(137982315,1934107)],
quote90 11937 103892825714 5886154935 140498418 1896194 0 0 0 0 0 0 [rt0,rt21,rt2,rt2,rt4,rt118,rt4,rt6,rt6,rt0,rt6,rt6,rt0,rt6,rt0,rt11,rt11,rt0,rt2,(109596895,2468692),rt302,rt1,rt819,rt303,rt304] [rt5,rt5,rt5,rt5,rt5,rt5,rt91,rt91,rt0,rt0,rt92,rt21,rt21,rt21,rt92,rt21,rt21,rt21,rt92,rt21,rt305,rt306,rt306,rt303,rt304],
quote90 11937 117344296024 4626707995 183147831 1425213 0 0 0 0 0 0 [rt2,rt21,rt6,rt11,rt2,rt0,rt1,rt4,rt0,rt0,rt2,rt0,rt2,rt1,rt9,rt0,rt9,rt2,rt6,(121438379,2215284),(65258272,4232111),rt3,(198432802,1298537),(134297054,1989638),(138535351,1925774)] [rt557,rt557,rt557,rt557,rt557,rt557,(74212985,3705275),(74212985,3705275),rt9,rt11,(110042044,2458072),rt475,rt475,rt475,(110042044,2458072),rt475,rt475,rt475,(110042044,2458072),rt475,(107014753,2530297),(117623111,2288583),(117623111,2288583),(134297054,1989638),(138535351,1925774)],
quote90 11937 127769205296 1429441719 170456489 1530393 0 0 0 0 0 0 [rt1,rt1,rt3,rt2,rt0,rt0,rt1,rt3,rt2,rt0,rt3,rt2,rt0,rt2,rt2,rt0,rt1,rt2,rt0,(133655927,1999299),(77896721,3526499),rt1,(205930003,1244330),(136270685,1959899),(139885581,1905428)] [rt558,rt558,rt558,rt558,rt558,rt558,(95524626,2847739),(95524626,2847739),rt3,rt3,(131353685,2033990),rt476,rt476,rt476,(131353685,2033990),rt476,rt476,rt476,(131353685,2033990),rt476,(127740104,2094215),(122067155,2203204),(122067155,2203204),(136270685,1959899),(139885581,1905428)],
quote90 11937 103892825714 5750287353 135210282 1975877 0 0 0 0 0 0 [rt2,rt9,rt1,rt4,rt4,rt69,rt0,rt2,rt6,rt0,rt0,rt1,rt1,rt2,rt2,rt4,rt0,rt0,rt2,(108128660,2503721),rt302,rt0,rt819,rt303,rt304] [rt5,rt5,rt5,rt5,rt5,rt5,rt91,rt91,rt0,rt474,rt92,rt21,rt21,rt21,rt92,rt21,rt21,rt21,rt92,rt21,rt305,rt306,rt306,rt303,rt304],
quote90 11937 108817160207 5560915479 140536794 1895616 0 0 0 0 0 0 [rt2,rt1,rt1,rt1,rt2,(167508525,1564079),rt13,rt1,rt3,rt3,rt0,rt2,rt2,rt1,rt13,rt3,rt0,rt0,rt0,(109607550,2468438),(60838315,4551454),rt3,(195810858,1320267),(133606830,2000038),(138063145,1932889)] [rt559,rt559,rt559,rt559,rt559,rt559,(66759814,4136127),(66759814,4136127),(204782769,1250812),(204782769,1250812),(102588873,2642830),rt477,rt477,rt477,(102588873,2642830),rt477,rt477,rt477,(102588873,2642830),rt477,(99766620,2724694),(116068927,2318442),(116068927,2318442),(133606830,2000038),(138063145,1932889)],
quote90 11937 112006501671 2897948218 156786219 1686600 0 0 0 0 0 0 [rt3,rt0,rt1,rt0,rt3,rt2,rt0,rt3,rt2,rt0,rt2,rt0,rt0,rt0,rt1,rt0,rt2,rt1,rt0,(114119155,2360799),(64038563,4318033),rt3,(197709264,1304534),(134106583,1992508),(138405044,1927738)] [rt9,rt9,rt9,rt9,rt9,rt9,(72156247,3817620),(72156247,3817620),rt1,(215554859,1189943),(107985306,2507142),rt478,rt478,rt478,(107985306,2507142),rt478,rt478,rt478,(107985306,2507142),rt478,(105014596,2578017),(117194227,2296823),(117194227,2296823),(134106583,1992508),(138405044,1927738)],
quote90 11937 107968075204 1990350311 134991190 1979178 0 0 0 0 0 0 [rt1,rt1,rt3,(241347958,1044196),(218205008,1174968),(160898613,1639609),rt3,rt1,rt0,rt2,rt0,rt2,rt0,rt0,rt0,rt3,rt1,rt0,rt1,(108067830,2505173),(59746133,4637855),rt1,(195162970,1325636),(133436274,2002608),(137946462,1934648)] [rt560,rt560,rt560,rt560,rt560,rt560,(64918118,4256073),(64918118,4256073),(201106469,1276379),(201106469,1276379),(100747178,2696252),rt479,rt479,rt479,(100747178,2696252),rt479,rt479,rt479,(100747178,2696252),rt479,(97975591,2776646),(115684884,2325821),(115684884,2325821),(133436274,2002608),(137946462,1934648)],
quote90 11937 104801491330 3236502412 142052939 1872770 0 0 0 0 0 0 [rt0,rt1,rt0,rt0,rt0,(169315647,1543429),rt4,rt3,rt2,rt2,(241041889,1045926),rt4,rt0,rt0,rt0,rt0,rt1,rt2,rt2,(110028503,2458395),(61136912,4527833),rt3,(195987988,1318799),(133653459,1999336),(138095046,1932409)] [rt26,rt26,rt26,rt26,rt26,rt26,(67263325,4104767),(67263325,4104767),(205787853,1245133),rt1,(103092384,2628225),rt480,rt480,rt480,(103092384,2628225),rt480,rt480,rt480,(103092384,2628225),rt480,(100256280,2710491),(116173922,2316425),(116173922,2316425),(133653459,1999336),(138095046,1932409)]]
private theorem success : checkAll p_27_11_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨16965137697955362,35436133408892688,30792129368696200,43020800393832128,25624801410358600,39345487548932848,37552484078997040,45030845531769888⟩,⟨16965137490210170,32037953287033920,26367491826313944,37976455436079424,22764019440480192,35241047132151400,31301509855983772,40314685360596704⟩,⟨16343517858946038,23526351966992504,23049013659779848,30377625699056448,20753740198830296,28393853940143652,26471999551051556,32832002882553800⟩,⟨10278794942109062,22782861408355000,23049009438641888,29619045845782840,19216748511313120,27603030928238164,26471995329913596,32173682527102448⟩,⟨7873847927278898,21192320121944012,21888076391981408,28093231350137308,17473008986298630,25990976372837056,25378860933317356,30705058182818836⟩,⟨7009560706356577,21192319554752068,19085230131848960,26713048537306712,16382194662399890,25445673958952720,23262183176167948,29415742081321012⟩,⟨5574016729026923,18552922621229848,19085225540068504,25293517201909676,15347774370147400,23358503029114840,22940874504055264,28041564513028684⟩,⟨5574016572371707,18552922464574632,17396324282033092,24450942722669484,14533294410065478,22958037838469208,21608785784942524,27205745091866344⟩,⟨595681780175681,16941454958010240,15154804594291962,23193184407848136,10962713269482502,21825587999541740,19591346502269084,25915320585672728⟩,⟨595680236289945,15099676154650188,15154803050406226,22287449927223676,10962711725596766,20601600570578908,19591344958383348,25202758581685172⟩,⟨595679461171245,15099675379531488,15154802275287526,22287449152104976,10962710950478066,20601599795460208,19591344183264648,25202757806566472⟩,⟨260669307871191,13303938175180328,15154797898923826,21404355162421020,10888840935755348,19408209181146336,19591339806900948,24508006981603500⟩,⟨260667832912403,13303936700221540,12672441658789598,20054284189588784,10101567488360698,18956039483523400,17735849246408392,23391094390495944⟩,⟨260667583622424,7905437957480286,7707731879148743,13404707711252786,6165207376891401,12384006258324256,11892374527999098,16628544315571968⟩,⟨1972824148,4493058495475602,3924574824651145,8417631347302599,4590663282360384,9130922315412862,8515236134187381,13055495167239858⟩]
private theorem credit : claim92 p_27_11_9_0_0 mn introIndices startCap (flat92 46226892974925864) qs92 = true := by decide +kernel
private theorem amount : price p_27_11_9_0_0 lg 46226892974925864 ≤ 86368362044495709 := by decide +kernel
theorem cert : Cert p_27_11_9_0_0 vx1 86368362044495709 := approve _ lg mn tickets _ success 46226892974925864 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_27_11_9_0_0 86368362044495709 ≤ 89965646829761410 := by decide +kernel
end p_27_11_9_0_0_v
namespace p_27_16_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![506676120405,88854139232,13218554368,374072240],
![0,0,21942073816,0],
![2928503529397,110955457930,0,413182250],
![254315929979,0,0,0],
![0,0,1066456390,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,629355975654,131648879190,2286496648],
![9461365671195,0,0,0],
![0,9631303899,4769493779,0],
![30506618134902,462258762857,26193258049,0],
![22856032845581,137903275511,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1938076836324,114304913478,18469751739,464365728]
  | some i => match i.val with
    | 1 => ![339162330871,51041099034,8669967138,546762948]
    | 3 => vx25
    | 4 => ![649613274801,55817115410,11628541667,297596490]
    | 5 => vx26
    | 7 => vx26
    | 9 => ![1697215452192,114568034262,16380489179,534799318]
    | 10 => vx26
    | 12 => vx27
    | 13 => ![1614577633188,113674168228,16578821764,562667710]
    | 15 => ![1832261013582,117732538602,20398881564,493615458]
    | 16 => ![2515504795897,125417143563,23972598726,358643718]
    | 17 => ![1614577633188,113674168228,15954821699,562667710]
    | 18 => ![1750729390541,115147051864,17190218614,517124630]
    | 23 => vx28
    | 24 => ![1683267571446,114192390597,16041438189,539405958]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt307,rt185,rt0,rt213,rt160,rt161,rt1,rt258,rt2,rt2,(232737091,1092853),rt2,rt1,rt0,rt0,rt0,rt2,rt3,rt3,rt755,rt380,rt1,rt381,rt162,rt163] [rt14,rt14,rt14,rt14,rt14,rt14,rt48,rt48,rt1,rt481,rt121,rt72,rt72,rt72,rt121,rt72,rt72,rt72,rt121,rt72,rt382,rt122,rt122,rt162,rt163],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt0,rt251,rt0,rt187,rt214,rt188,rt13,rt186,rt4,rt2,rt2,rt2,rt0,rt0,rt1,rt3,rt2,rt2,rt4,rt756,rt383,rt3,rt561,rt259,rt260] [rt22,rt22,rt22,rt22,rt22,rt22,rt49,rt49,rt3,(270596237,921459),rt123,rt73,rt73,rt73,rt123,rt73,rt73,rt73,rt123,rt73,rt384,rt344,rt562,rt259,rt260],
quote90 11937 55816333041 8022729763 176189969 1482876 176189969 1482876 134217601 1990835 102907393 2633591 [rt308,rt0,rt4,rt0,rt230,rt156,rt1,rt0,rt1,rt4,rt820,rt0,rt3,rt0,rt0,rt2,rt0,rt1,rt3,rt757,rt385,rt3,rt563,rt261,rt262] [rt17,rt17,rt17,rt17,rt17,rt17,rt88,rt88,rt3,rt1,rt124,rt74,rt74,rt74,rt124,rt74,rt74,rt74,rt124,rt74,rt386,rt345,rt564,rt261,rt262],
quote90 11937 113673112260 5126234290 131978186 2024579 0 0 0 0 0 0 [rt9,rt11,rt9,rt6,rt6,rt141,rt0,rt9,rt6,rt3,rt4,rt1,rt11,rt0,rt6,rt4,rt6,rt2,rt9,rt114,rt68,(270340159,922359),rt109,rt38,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt2,rt0,rt0,rt7,rt7,rt7,rt0,rt7,rt7,rt7,rt4,rt7,rt7,rt565,rt93,rt38,rt39],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt4,rt1,rt2,rt0,rt0,rt2,rt1,rt0,rt1,rt4,rt1,rt3,rt1,rt3,rt1,rt0,rt0,rt0,rt0,rt114,rt68,rt1,rt109,rt38,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt3,rt1,rt37,rt7,rt7,rt7,rt37,rt7,rt7,rt7,rt37,rt7,rt7,rt565,rt93,rt38,rt39],
quote90 11937 114567228002 4980477779 138817633 1921520 0 0 0 0 0 0 [rt1,rt0,rt1,rt1,rt1,rt758,rt1,rt2,rt0,rt3,rt1,rt3,rt0,rt1,rt1,rt1,rt3,rt4,rt13,rt759,rt760,rt3,(167911482,1559474),rt821,rt822] [rt94,rt94,rt94,rt94,rt94,rt94,rt309,rt309,rt1,rt3,rt215,rt60,rt60,rt60,rt215,rt60,rt60,rt60,rt215,rt60,rt60,(117735672,2286421),(119072291,2260742),rt821,rt822],
quote90 11937 113673112260 5478213892 131978186 2024579 0 0 0 0 0 0 [rt4,rt0,rt1,rt2,rt0,rt4,rt4,rt2,rt0,rt21,rt0,rt6,rt2,rt2,rt1,rt1,rt0,rt0,rt0,rt114,rt68,rt0,rt109,rt38,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt2,rt2,rt37,rt7,rt7,rt7,rt37,rt7,rt7,rt7,rt37,rt7,rt7,rt565,rt93,rt38,rt39],
quote90 11937 114921294213 4783771862 141526027 1880710 0 0 0 0 0 0 [rt2,rt3,rt0,rt1,rt1,rt823,rt0,(272425793,915026),rt0,rt1,rt1,rt0,rt0,rt0,rt0,rt1,rt2,rt13,rt2,rt761,rt762,rt3,(168281549,1555246),rt824,rt825] [rt95,rt95,rt95,rt95,rt95,rt95,rt310,rt310,rt2,rt2,rt216,rt61,rt61,rt61,rt216,rt61,rt61,rt61,rt216,rt61,rt61,(117939883,2282498),(119334719,2255700),rt824,rt825],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt0,rt6,rt2,rt0,rt9,rt118,rt6,rt2,rt9,rt0,rt1,rt6,rt0,rt21,rt0,rt21,rt21,rt1,rt0,rt763,rt68,rt2,rt109,rt38,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt1,rt0,rt2,rt7,rt7,rt7,rt0,rt7,rt7,rt7,rt0,rt7,rt7,rt826,rt93,rt38,rt39],
quote90 11937 117731726221 4611777826 172871807 1510376 0 0 0 0 0 0 [rt9,rt9,rt11,rt4,rt1,rt0,rt0,rt4,rt2,rt2,rt4,rt1,rt4,rt0,rt4,rt0,rt9,rt2,rt11,rt764,rt827,(274325719,908346),(169438663,1542023),rt828,rt829] [rt96,rt96,rt96,rt96,rt96,rt96,rt311,rt311,rt0,rt2,rt4,rt62,rt62,rt62,rt2,rt62,rt62,rt62,rt2,rt62,rt62,rt830,rt830,rt828,rt829],
quote90 11937 125416255167 1569784220 202924386 1261313 0 0 0 0 0 0 [rt3,rt0,rt1,rt0,rt0,rt1,rt0,rt3,rt0,rt2,rt2,rt2,rt1,rt3,rt0,rt0,rt1,rt3,rt2,rt765,rt766,(286835219,864364),(177165218,1474794),rt831,rt832] [rt97,rt97,rt97,rt97,rt97,rt97,rt312,rt312,rt3,rt13,rt231,rt75,rt75,rt75,rt231,rt75,rt75,rt75,rt231,rt75,rt767,rt833,(125634460,2134669),rt831,rt832],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt0,rt6,rt2,rt4,rt4,rt2,rt0,rt2,rt11,rt0,rt2,rt0,rt4,rt0,rt1,rt4,rt0,rt0,rt2,rt768,rt68,rt1,rt109,rt38,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt0,rt0,rt0,rt7,rt7,rt7,rt0,rt7,rt7,rt7,rt37,rt7,rt7,rt142,rt93,rt38,rt39],
quote90 11937 115146232311 5350791342 145679745 1818120 0 0 0 0 0 0 [rt2,rt2,rt1,rt1,rt0,rt4,rt3,rt2,rt1,rt3,rt0,rt0,rt0,rt3,rt3,rt3,rt0,rt0,rt2,rt769,rt770,rt1,(168516652,1552559),rt834,rt835] [rt98,rt98,rt98,rt98,rt98,rt98,rt313,rt313,rt3,rt3,rt232,rt63,rt63,rt63,rt232,rt63,rt63,rt63,rt232,rt63,rt63,(118253071,2276481),(119501439,2252497),rt834,rt835],
quote90 11937 115878446600 2684538576 148847667 1777313 0 0 0 0 0 0 [rt3,rt1,rt3,rt2,rt1,rt2,rt2,rt3,rt2,rt0,rt0,rt0,rt2,rt0,rt1,rt0,rt4,rt1,rt4,rt771,rt772,rt3,(169560530,1540631),rt836,rt837] [rt99,rt99,rt99,rt99,rt99,rt99,rt314,rt314,rt3,(296205856,831417),rt263,rt76,rt76,rt76,rt263,rt76,rt76,rt76,rt263,rt76,rt773,rt838,(120241692,2238275),rt836,rt837],
quote90 11937 114191601395 1584880209 135944316 1964816 0 0 0 0 0 0 [rt3,rt3,rt3,rt1,rt1,rt252,rt2,rt1,rt2,rt0,rt1,rt0,rt1,rt2,rt4,rt1,rt1,rt2,rt2,rt774,rt775,rt1,rt839,rt387,rt388] [rt19,rt19,rt19,rt19,rt19,rt19,rt155,rt155,rt3,rt1,rt217,rt77,rt77,rt77,rt217,rt77,rt77,rt77,rt217,rt77,rt776,rt777,rt840,rt387,rt388],
quote90 11937 114304050354 4306502804 156523249 1689605 0 0 0 0 0 0 [rt3,rt1,rt1,rt1,rt4,rt389,rt0,rt1,rt0,rt0,rt3,rt0,rt1,rt0,rt0,rt2,rt0,rt13,rt3,(128698392,2075804),(107281766,2523927),rt1,(170635296,1528911),rt841,rt842] [rt34,rt34,rt34,rt34,rt34,rt34,rt315,rt315,rt1,rt3,rt566,rt233,rt233,rt233,rt566,rt233,rt233,rt233,rt566,rt233,(111706942,2418350),(119070664,2260773),(121003849,2223632),rt841,rt842]]
private theorem success : checkAll p_27_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23755119060600736,42226114771538080,37582110731341584,49810781756477504,32414782773003984,46135468911578240,44342465441642432,51820826894415280⟩,⟨23755118762327408,38827934559151168,33157473098431188,44766436708196672,29554000712597436,42031028404268656,38091491128101024,47104666632713952⟩,⟨21724775844153724,29349243558971568,29838994837877540,37167606877154088,27405254308009280,35183835118241340,33261980729149248,39621984060651496⟩,⟨14568000363148582,28560022978747332,29838973547432692,36409009954573600,24932323436756244,34378662480772472,33261959438704400,38963646635893256⟩,⟨12016768061832984,26762376133187004,28450680622092500,34773897925491448,22946210543122008,32524310161473620,32059826082628356,37471675735419960⟩,⟨10516552299384664,26762375896592924,25163897873446520,33171593330436480,21704228206381448,31869544694392420,29660602185327720,36105996809763864⟩,⟨9658108623663160,23739027635879180,25163875528805164,31681349633933764,20591095627238552,29497867319663828,29314679509003196,34658407076255900⟩,⟨9658108064161248,23739027076377268,23225654106160500,30688558824675028,19680012817438688,29017963453179864,27807682892770692,33736274028637920⟩,⟨4451795444849707,22353986616154268,21287407867072072,29510435533255716,15663713655878300,27677615350713456,25547832890534368,32300744136236088⟩,⟨4451795045217331,20336837915529828,21287407467439696,28583896805039268,15663713256245924,26323935886874300,25547832490901992,31539852328637324⟩,⟨4451794923729823,20336837794042320,21287407345952188,28583896683551760,15663713134758416,26323935765386792,25547832369414484,31539852207149816⟩,⟨3867584877787450,18370095278386420,21287384423763552,27680498890993652,15593387118506738,25004075755596544,25547809447225848,30797960162193948⟩,⟨3867584044736578,18370094445335548,18384083666383332,26128764122508248,14724808341698880,24512668961270848,23480986036449808,29557975053559416⟩,⟨3867583907792526,11709838064862988,12577483680780576,18747749719650392,10381918485969908,17276180974061180,17018102365275462,22165552342278608⟩,⟨6867274588,5116567371574075,6085699472758951,11202259977058438,6891656271221106,12060227596274000,12977348876705466,18145920201758360⟩]
private theorem credit : claim92 p_27_16_0_0_0 mn introIndices startCap (flat92 53016872771238192) qs92 = true := by decide +kernel
private theorem amount : price p_27_16_0_0_0 lg 53016872771238192 ≤ 99340000767701498 := by decide +kernel
theorem cert : Cert p_27_16_0_0_0 vx1 99340000767701498 := approve _ lg mn tickets _ success 53016872771238192 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_27_16_0_0_0 99340000767701498 ≤ 103268083999972511 := by decide +kernel
end p_27_16_0_0_0_v
namespace p_27_16_16_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![506676120405,88854139232,36227084572,374072240],
vx0,
![2810661293183,0,0,0],
![372158166193,110955457930,0,0],
vx0,
![0,0,0,413182250],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,547656419173,131648849484,0],
![6105446441949,0,0,2403678075],
![0,31126111283,22368604378,0],
![32017891965978,660366787463,0,0],
vx9] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1938076842738,114304863833,18469751741,464365241]
  | some i => match i.val with
    | 1 => ![339162344146,51041099034,8669967140,546762948]
    | 3 => ![767455441351,58268899848,12751569895,270204070]
    | 4 => ![649613274801,55817115410,11628541669,297596490]
    | 5 => ![1614577611162,113673939761,15573434266,562667710]
    | 7 => ![1614577611162,113673939761,15573434266,562667710]
    | 9 => ![1697215452192,115716562925,16380489141,534799318]
    | 10 => ![1614577599855,113673939761,15573434266,562667710]
    | 12 => ![1729939804392,124524854489,16700079504,523991158]
    | 13 => ![1614577595523,113673939761,16578821766,562667710]
    | 15 => ![1832261013582,133445066753,20398881776,493615458]
    | 16 => ![2515504801758,141964842629,23972598726,353136256]
    | 17 => ![1614577599855,113673939761,15954821594,562667710]
    | 18 => ![1750729390541,115147106621,17190218266,517124630]
    | 23 => ![1843037435358,126686717165,17564033042,490636450]
    | 24 => ![1683267581478,114304863833,16041437741,539405958]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt307,rt185,rt0,rt213,rt160,rt161,rt1,rt258,rt1,rt0,rt1,rt0,rt1,rt2,rt0,rt0,rt1,rt3,rt1,rt755,rt380,rt843,rt844,rt125,rt100] [rt14,rt14,rt14,rt14,rt14,rt14,rt48,rt48,rt1,rt1,rt121,rt72,rt72,rt72,rt121,rt72,rt72,rt72,rt121,rt72,rt382,rt122,rt122,rt125,rt100],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt2,rt251,rt1,rt187,rt214,rt188,rt3,rt186,rt1,rt4,rt1,rt4,rt0,rt0,rt0,rt3,rt0,rt2,rt0,rt756,rt383,(204321706,1253417),(126200331,2123797),rt189,rt190] [rt22,rt22,rt22,rt22,rt22,rt22,rt49,rt49,rt3,rt3,rt123,rt73,rt73,rt73,rt123,rt73,rt73,rt73,rt123,rt73,rt384,rt344,(117479818,2291336),rt189,rt190],
quote90 11937 55816333041 8022729763 176189969 1482876 176189969 1482876 134217601 1990835 102907393 2633591 [rt308,rt0,rt0,rt2,rt230,rt156,rt1,rt253,rt2,rt2,rt820,rt0,rt13,rt2,rt1,rt0,rt4,rt1,rt3,rt757,rt385,(202164134,1267614),(124867696,2149400),rt264,rt265] [rt17,rt17,rt17,rt17,rt17,rt17,rt88,rt88,rt1,(264287091,943641),rt124,rt74,rt74,rt74,rt124,rt74,rt74,rt74,rt124,rt74,rt386,rt345,(116239269,2315170),rt264,rt265],
quote90 11937 113673112260 5126234290 131978186 2024579 0 0 0 0 0 0 [rt11,rt4,rt6,rt4,rt9,rt141,rt0,rt9,rt4,rt1,rt9,rt0,rt11,rt1,rt6,rt6,rt4,rt11,rt4,rt114,rt68,rt778,rt218,rt42,rt40] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt1,rt4,rt2,rt7,rt7,rt7,rt37,rt7,rt7,rt7,rt0,rt7,rt7,rt779,rt219,rt42,rt40],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt0,rt0,rt2,rt2,rt0,rt141,rt2,rt0,rt0,rt2,rt3,rt13,rt1,rt3,rt1,rt0,rt2,rt2,rt2,rt114,rt68,rt778,rt218,rt42,rt40] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt3,rt3,rt37,rt7,rt7,rt7,rt37,rt7,rt7,rt7,rt37,rt7,rt7,rt779,rt219,rt42,rt40],
quote90 11937 115715732377 4938595393 138817633 1921520 0 0 0 0 0 0 [rt2,rt0,rt1,rt0,rt4,rt758,rt1,rt2,rt0,rt1,rt1,rt1,rt1,rt3,rt3,rt0,rt3,rt4,rt3,rt759,rt760,(210409707,1219016),(129960616,2054981),rt845,rt846] [rt94,rt94,rt94,rt94,rt94,rt94,rt309,rt309,rt3,rt0,rt215,rt60,rt60,rt60,rt215,rt60,rt60,rt60,rt215,rt60,rt60,(115551674,2328380),(120980265,2224085),rt845,rt846],
quote90 11937 113673112260 5478213892 131978186 2024579 0 0 0 0 0 0 [rt4,rt0,rt0,rt0,rt4,rt9,rt2,rt0,rt0,rt6,rt2,rt6,rt1,rt0,rt2,rt0,rt2,rt0,rt2,rt114,rt68,rt2,rt218,rt42,rt40] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt0,rt1,rt37,rt7,rt7,rt7,rt37,rt7,rt7,rt7,rt37,rt7,rt7,rt779,rt219,rt42,rt40],
quote90 11937 124524050155 4418830449 141526027 1880710 0 0 0 0 0 0 [rt1,rt2,rt0,rt2,rt0,rt823,rt0,rt3,rt2,rt1,rt3,rt2,rt1,rt0,rt2,rt0,rt4,rt3,rt2,rt761,rt762,(211008855,1215631),(130330682,2049404),rt847,rt848] [rt95,rt95,rt95,rt95,rt95,rt95,rt310,rt310,rt2,rt0,rt216,rt61,rt61,rt61,rt216,rt61,rt61,rt61,rt216,rt61,rt61,(117912517,2283023),(121324760,2217467),rt847,rt848],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt2,rt6,rt2,rt2,rt6,rt2,rt4,rt6,rt6,rt0,rt2,rt11,rt1,rt9,rt1,rt6,rt2,rt1,rt4,rt763,rt68,rt1,rt218,rt4,rt40] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt2,rt2,rt0,rt7,rt7,rt7,rt0,rt7,rt7,rt7,rt4,rt7,rt7,rt779,rt219,rt4,rt40],
quote90 11937 133444205393 4006275277 172871807 1510376 0 0 0 0 0 0 [rt11,rt4,rt6,rt4,rt2,rt2,rt0,rt6,rt0,rt0,rt2,rt1,rt4,rt3,rt9,rt2,rt4,rt6,rt11,rt764,rt11,(212882253,1205045),(131487796,2031969),rt849,rt850] [rt96,rt96,rt96,rt96,rt96,rt96,rt311,rt311,rt0,rt2,rt2,rt62,rt62,rt62,rt0,rt62,rt62,rt62,rt2,rt62,rt62,(120303335,2237091),(122401916,2196773),rt849,rt850],
quote90 11937 141964051397 582785356 203157545 1259996 0 0 0 0 0 0 [rt1,rt0,rt0,rt1,rt0,rt0,rt0,rt1,rt0,rt0,rt0,rt0,rt3,rt2,rt2,rt0,rt4,rt3,rt2,rt765,rt766,(225391753,1134359),(139214352,1915543),rt851,rt852] [rt97,rt97,rt97,rt97,rt97,rt97,rt312,rt312,rt1,rt3,rt231,rt75,rt75,rt75,rt231,rt75,rt75,rt75,rt231,rt75,rt767,rt833,(129594563,2060496),rt851,rt852],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt1,rt6,rt0,rt4,rt11,rt2,rt0,rt0,rt2,rt0,rt0,rt2,rt0,rt0,rt1,rt9,rt0,rt0,rt0,rt768,rt68,rt4,rt218,rt42,rt40] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt2,rt0,rt0,rt7,rt7,rt7,rt37,rt7,rt7,rt7,rt2,rt7,rt7,rt779,rt219,rt42,rt40],
quote90 11937 115146232311 5350791342 145679745 1818120 0 0 0 0 0 0 [rt4,rt0,rt1,rt3,rt1,rt0,rt1,rt2,rt13,rt3,rt1,rt2,rt1,rt1,rt3,rt3,rt0,rt1,rt0,rt769,rt770,(211389493,1213480),(130565785,2045862),rt853,rt854] [rt98,rt98,rt98,rt98,rt98,rt98,rt313,rt313,rt1,rt3,rt232,rt63,rt63,rt63,rt232,rt63,rt63,rt63,rt0,rt63,rt63,(115399034,2331313),(121543617,2213262),rt853,rt854],
quote90 11937 126685843778 2088868233 148847667 1777313 0 0 0 0 0 0 [rt1,rt4,rt1,rt0,rt1,rt0,rt0,rt3,rt0,rt0,rt2,rt0,rt0,rt0,rt0,rt0,rt4,rt3,rt0,rt771,rt772,rt1,(131609664,2030132),rt855,rt856] [rt99,rt99,rt99,rt99,rt99,rt99,rt314,rt314,rt1,rt3,rt263,rt76,rt76,rt76,rt0,rt76,rt76,rt76,rt263,rt76,rt773,rt838,(122515363,2194593),rt855,rt856],
quote90 11937 114304050354 1577554026 135944316 1964816 0 0 0 0 0 0 [(320828702,744845),rt3,rt567,rt220,rt221,rt2,rt2,rt2,rt1,rt2,rt0,rt0,rt0,rt0,rt1,rt2,rt2,rt1,rt1,rt774,rt775,(210154336,1220459),(129802885,2057357),rt390,rt391] [rt19,rt19,rt19,rt19,rt19,rt19,rt155,rt155,rt3,rt3,rt217,rt77,rt77,rt77,rt217,rt77,rt77,rt77,rt217,rt77,rt776,rt6,(120833433,2226906),rt390,rt391],
quote90 11937 114304050354 4306502804 156523249 1689605 0 0 0 0 0 0 [rt3,rt0,rt0,rt0,rt0,rt389,rt1,rt1,rt2,rt0,rt3,rt0,rt1,rt2,rt0,rt1,rt0,rt1,rt3,(128698392,2075804),(107281766,2523927),(214819634,1194098),(132684430,2013937),rt857,rt858] [rt34,rt34,rt34,rt34,rt34,rt34,rt315,rt315,rt3,rt3,rt566,rt233,rt233,rt233,rt566,rt233,rt233,rt233,rt566,rt233,(111706942,2418350),rt6,(123515862,2175371),rt857,rt858]]
private theorem success : checkAll p_27_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23755023468846028,42226019179783360,37582015139586880,49810686164722800,32414687181249272,46135373319823536,44342369849887712,51820731302660576⟩,⟨23755023170501800,38827838967325560,33157377506605576,44766341116371064,29553905120771828,42030932812443040,38091395536275408,47104571040888344⟩,⟨14567926061589990,30175465965486836,29838899245874092,37167511285150696,27405158716005832,35183739526237900,33261885137145808,39621888468648048⟩,⟨14567922149224254,28559944764823004,29838895333508356,36408931740649304,24932245222831916,34378584266848144,33261881224780072,38963568421968928⟩,⟨12016708330474894,26762316401828916,28450620890734404,34773838194133392,22946150811763920,32524250430115520,32059766351270268,37471616004061872⟩,⟨10516492150141756,26762315747350256,25163837724203800,33171533181193796,21704168057138736,31869484545149708,29660542036085008,36105936660521152⟩,⟨9658066781403636,23738985793619652,25163833686545628,31681307791674252,20591053784979024,29497825477404300,29314637666743668,34658365233996376⟩,⟨9658065378233340,23738984390449356,23225611420232588,30688516138747132,19679970131510780,29017920767251952,27807640206842764,33736231342709996⟩,⟨4451773518973860,22353964690278428,21287385941196236,29510413607379892,15663691730002452,27677593424837620,25547810964658520,32300722210360260⟩,⟨4451773119330036,20336815989642540,21287385541552412,28583874879151992,15663691330358628,26323913960987012,25547810565014696,31539830402750044⟩,⟨4451772993728096,20336815864040600,21287385415950472,28583874753550052,15663691204756688,26323913835385072,25547810439412756,31539830277148104⟩,⟨3867581757710610,18370092158309576,21287381303686708,27680495770916820,15593383998429898,25004072635519700,25547806327148992,30797957042117104⟩,⟨3867580295942118,18370090696541084,18384079917588864,26128760373713788,14724804592904422,24512665212476384,23480982287655332,29557971304764952⟩,⟨1224803527498595,12432468535006542,12577479919235058,18747745958104876,10381914724424392,17276177212515662,17018098603729928,22165548580733116⟩,⟨3114154620,5116563618454107,6085695719638983,11202256223938470,6891652518101138,12060223843154032,12977345123585498,18145916448638392⟩]
private theorem credit : claim92 p_27_16_16_0_0 mn introIndices startCap (flat92 53016777421443184) qs92 = true := by decide +kernel
private theorem amount : price p_27_16_16_0_0 lg 53016777421443184 ≤ 98771193057649771 := by decide +kernel
theorem cert : Cert p_27_16_16_0_0 vx1 98771193057649771 := approve _ lg mn tickets _ success 53016777421443184 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_27_16_16_0_0 98771193057649771 ≤ 102699276289920784 := by decide +kernel
end p_27_16_16_0_0_v
namespace p_27_17_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![506676120405,88854139232,3228433613,777440095],
![0,110955457930,32998650960,0],
vx13,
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
![0,2528274555,399441578,0],
![9461365671195,626007190121,131249437613,2290997780],
![0,9631303899,30962751827,0],
![30506618134902,600982549346,0,0],
vx6] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1881153229541,114029906683,17927271965,480100368]
  | some i => match i.val with
    | 1 => ![339162330871,51041099034,8669967139,546762948]
    | 3 => vx25
    | 4 => ![649613274801,55817115410,11628541668,297596287]
    | 5 => ![1614577633188,113673927485,15573434329,562667710]
    | 7 => ![1614577633188,113673927485,15573434329,562667710]
    | 9 => ![1697215452192,114568034262,16380489179,534799318]
    | 10 => ![1614577599855,113673927485,15573434329,562667710]
    | 12 => vx27
    | 13 => ![1614577633188,113673927485,16578821765,562667710]
    | 15 => ![1832261013582,118553049580,20398881565,493615458]
    | 16 => ![2515504795897,126237654541,23972598919,363956981]
    | 17 => ![1614577633188,113673927485,15954821699,562667710]
    | 18 => ![1750729390541,115147051864,17190218614,517124630]
    | 23 => vx28
    | 24 => ![1683267571446,114192390597,16041438189,539405958]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt307,rt185,rt482,rt213,rt160,rt161,rt2,rt258,rt1,rt2,(232737091,1092853),rt0,rt3,rt0,rt0,rt0,rt2,rt3,rt1,rt755,rt380,rt3,rt381,rt162,rt163] [rt14,rt14,rt14,rt14,rt14,rt14,rt48,rt48,rt481,rt1,rt121,rt72,rt72,rt72,rt121,rt72,rt72,rt72,rt121,rt72,rt382,rt122,rt122,rt162,rt163],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt4,rt251,rt2,rt187,rt214,rt188,rt1,rt186,rt1,rt0,rt2,rt0,rt0,rt1,rt2,rt13,rt4,rt0,rt1,rt756,rt383,rt3,rt561,rt259,rt260] [rt22,rt22,rt22,rt22,rt22,rt22,rt49,rt49,rt1,rt1,rt123,rt73,rt73,rt73,rt123,rt73,rt73,rt73,rt123,rt73,rt384,rt344,rt562,rt259,rt260],
quote90 11937 55816333041 8022729763 176189969 1482876 176189969 1482876 134217601 1990835 102907393 2633591 [rt1,rt483,rt4,rt0,rt230,rt156,rt0,rt253,rt2,rt4,rt820,rt2,rt3,rt1,rt1,rt4,rt0,rt3,rt1,rt757,rt385,(263607600,946030),rt563,rt261,rt262] [rt17,rt17,rt17,rt17,rt17,rt17,rt88,rt88,rt3,rt3,rt124,rt74,rt74,rt74,rt124,rt74,rt74,rt74,rt124,rt74,rt386,rt345,rt564,rt261,rt262],
quote90 11937 113673112260 5126234290 131978186 2024579 0 0 0 0 0 0 [rt4,rt9,rt6,rt6,rt4,rt141,rt2,rt9,rt6,rt0,rt2,rt2,rt4,rt0,rt11,rt9,rt4,rt11,rt2,rt114,rt68,rt3,rt109,rt162,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt0,rt1,rt4,rt7,rt7,rt7,rt2,rt7,rt7,rt7,rt2,rt7,rt7,rt565,rt93,rt162,rt39],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt0,rt1,rt2,rt0,rt0,rt2,rt0,rt1,rt2,rt0,rt1,rt3,rt0,rt3,rt0,rt4,rt0,rt4,rt1,rt114,rt68,rt1,rt109,rt38,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt1,rt3,rt37,rt7,rt7,rt7,rt37,rt7,rt7,rt7,rt0,rt7,rt7,rt565,rt93,rt38,rt39],
quote90 11937 114567228002 4980477779 138817633 1921520 0 0 0 0 0 0 [rt2,rt2,rt0,rt1,rt2,rt758,rt0,rt2,rt0,rt13,rt3,rt3,rt1,rt3,rt1,rt2,rt1,rt1,rt1,rt759,rt760,rt3,(167911482,1559474),rt821,rt822] [rt94,rt94,rt94,rt94,rt94,rt94,rt309,rt309,rt1,rt3,rt215,rt60,rt60,rt60,rt215,rt60,rt60,rt60,rt215,rt60,rt60,(117735672,2286421),(119072291,2260742),rt821,rt822],
quote90 11937 113673112260 5478213892 131978186 2024579 0 0 0 0 0 0 [rt2,rt0,rt4,rt1,rt1,rt9,rt0,rt2,rt2,rt11,rt1,rt4,rt0,rt0,rt0,rt4,rt0,rt4,rt1,rt114,rt68,rt0,rt4,rt38,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt0,rt0,rt37,rt7,rt7,rt7,rt37,rt7,rt7,rt7,rt37,rt7,rt7,rt565,rt93,rt38,rt39],
quote90 11937 114921294213 4783771862 141526027 1880710 0 0 0 0 0 0 [rt0,rt0,rt4,rt2,rt2,rt823,rt0,rt1,rt2,rt0,rt3,rt0,rt1,rt0,rt2,rt0,rt2,rt1,rt2,rt761,rt762,rt3,(168281549,1555246),rt824,rt825] [rt95,rt95,rt95,rt95,rt95,rt95,rt310,rt310,rt4,rt0,rt216,rt61,rt61,rt61,rt216,rt61,rt61,rt61,rt216,rt61,rt61,(117939883,2282498),(119334719,2255700),rt824,rt825],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt0,rt11,rt6,rt6,rt6,rt118,rt9,rt2,rt4,rt2,rt2,rt4,rt2,rt6,rt4,rt4,rt11,rt0,rt4,rt763,rt68,rt2,rt109,rt38,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt1,rt0,rt0,rt7,rt7,rt7,rt4,rt7,rt7,rt7,rt0,rt7,rt7,rt826,rt93,rt38,rt39],
quote90 11937 118552237199 4580158278 172871807 1510376 0 0 0 0 0 0 [rt2,rt2,rt6,rt9,rt0,rt0,rt0,rt6,rt2,rt4,rt0,rt2,rt2,rt2,rt2,rt1,rt11,rt9,rt6,rt764,rt827,rt1,(169438663,1542023),rt828,rt829] [rt96,rt96,rt96,rt96,rt96,rt96,rt311,rt311,rt0,rt1,rt0,rt62,rt62,rt62,rt2,rt62,rt62,rt62,(177502780,1471996),rt62,rt62,rt830,rt830,rt828,rt829],
quote90 11937 126236766145 1520844567 203157545 1259996 0 0 0 0 0 0 [rt3,rt0,rt2,rt2,rt0,rt0,rt0,rt3,rt1,rt1,rt0,rt3,rt1,rt2,rt0,rt0,rt4,rt3,rt4,rt765,rt766,rt3,(177165218,1474794),rt831,rt832] [rt97,rt97,rt97,rt97,rt97,rt97,rt312,rt312,rt1,rt1,rt231,rt75,rt75,rt75,rt231,rt75,rt75,rt75,rt231,rt75,rt767,rt833,(125634460,2134669),rt831,rt832],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt0,rt2,rt0,rt4,rt6,rt2,rt0,rt0,rt4,rt0,rt0,rt2,rt2,rt0,rt4,rt4,rt2,rt1,rt1,rt768,rt68,rt1,rt109,rt38,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt2,rt0,rt4,rt7,rt7,rt7,rt0,rt7,rt7,rt7,rt2,rt7,rt7,rt142,rt93,rt38,rt39],
quote90 11937 115146232311 5350791342 145679745 1818120 0 0 0 0 0 0 [rt0,rt0,rt4,rt1,rt0,rt0,rt3,rt0,rt3,rt1,rt0,rt0,rt1,rt1,rt3,rt3,rt0,rt0,rt0,rt769,rt770,rt1,(168516652,1552559),rt834,rt835] [rt98,rt98,rt98,rt98,rt98,rt98,rt313,rt313,rt3,rt3,rt232,rt63,rt63,rt63,rt232,rt63,rt63,rt63,rt232,rt63,rt63,(118253071,2276481),(119501439,2252497),rt834,rt835],
quote90 11937 115878446600 2684538576 148847667 1777313 0 0 0 0 0 0 [rt13,rt0,rt13,rt0,rt2,rt2,rt3,rt3,rt1,rt2,rt1,rt2,rt0,rt0,rt0,rt1,rt0,rt1,rt2,rt771,rt772,rt3,(169560530,1540631),rt836,rt837] [rt99,rt99,rt99,rt99,rt99,rt99,rt314,rt314,rt3,rt3,rt263,rt76,rt76,rt76,rt0,rt76,rt76,rt76,rt263,rt76,rt773,rt838,(120241692,2238275),rt836,rt837],
quote90 11937 114191601395 1584880209 135944316 1964816 0 0 0 0 0 0 [rt1,rt3,rt3,rt220,rt221,rt252,rt0,rt0,rt2,rt0,rt0,rt0,rt0,rt0,rt4,rt0,rt0,rt0,rt2,rt774,rt775,rt3,rt839,rt387,rt388] [rt19,rt19,rt19,rt19,rt19,rt19,rt155,rt155,rt3,rt3,rt217,rt77,rt77,rt77,rt217,rt77,rt77,rt77,rt217,rt77,rt776,rt777,rt840,rt387,rt388],
quote90 11937 114029101476 3706668520 151925961 1742138 0 0 0 0 0 0 [rt1,rt0,rt0,rt2,rt2,rt392,rt1,rt1,rt0,rt0,rt3,rt0,rt13,rt2,rt2,rt1,rt1,rt13,rt3,(127421969,2100327),(106196594,2549817),(275220883,905199),(169991566,1535706),rt859,rt860] [rt35,rt35,rt35,rt35,rt35,rt35,rt316,rt316,rt3,rt3,rt393,rt145,rt145,rt145,rt393,rt145,rt145,rt145,rt393,rt145,(110577008,2445308),(118724031,2267432),(120547355,2232403),rt859,rt860]]
private theorem success : checkAll p_27_17_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22093540101876264,40564535812813584,35920531772617104,48149202797753024,30753203814279500,44473889952853760,42680886482917952,50159247935690800⟩,⟨22093539803602924,37166355600426680,31495894139706696,43104857749472176,27892421753872948,40369449445544160,36429912169376528,45443087673989456⟩,⟨20063196885340328,27687664600158176,28177415879064140,35506027918340744,25743675349195872,33522256159427932,31600401770335840,37960405101838096⟩,⟨12906439546246180,26898462161844928,28177412730530284,34747449137671240,23270762619853832,32717101663870060,31600398621801984,37302085818990848⟩,⟨10355226535185676,25100834606539696,26789139095445192,33112356398844176,21284669016474700,30862768634826296,30398284555981040,35810134208772652⟩,⟨8855010772737281,25100834369945600,23502356346799192,31510051803789184,20042686679734124,30208003167745084,27999060658680396,34444455283116544⟩,⟨7996586351499680,22077505363715676,23502353256641668,30019827361770296,18929573355075060,27836345047500328,27653157236839704,32996884804092420⟩,⟨7996585791997772,22077504804213768,21564131833997012,29027036552511564,18018490545275204,27356441181016364,26146160620607200,32074751756474428⟩,⟨2790294782086599,20692485953391152,19625907204308968,27848934870492620,14002212993115192,26016114687950340,23886332227771264,30639243473472996⟩,⟨2790294382454171,18675337252766660,19625906804676540,26922396142276120,14002212593482764,24662435224111136,23886331828138836,29878351665874180⟩,⟨2790294240883471,18675337111195960,19625906663105840,26922396000705420,14002212451912064,24662435082540436,23886331686568136,29878351524303480⟩,⟨2206103721124358,16708614121723308,19625903267100448,26019017734330556,13931905961843646,23342594598933436,23886328290562744,29136479005530852⟩,⟨2206102888073502,16708613288672452,16722602509720246,24467282965845156,13063327185035804,22851187804607756,21819504879786720,27896493896896328⟩,⟨2548594472,10651587432330554,10916002524117496,17086268562987306,8720437329306831,15614699817398092,15356621208612378,20504071185615524⟩,⟨2419672996,4922482878518492,5373613699867263,10296094158712758,6137864108756826,11110827764901010,11511475388951094,16484439045095276⟩]
private theorem credit : claim92 p_27_17_0_0_0 mn introIndices startCap (flat92 51355293813520760) qs92 = true := by decide +kernel
private theorem amount : price p_27_17_0_0_0 lg 51355293813520760 ≤ 97671560838946234 := by decide +kernel
theorem cert : Cert p_27_17_0_0_0 vx1 97671560838946234 := approve _ lg mn tickets _ success 51355293813520760 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_27_17_0_0_0 97671560838946234 ≤ 101450656884067303 := by decide +kernel
end p_27_17_0_0_0_v
namespace p_27_17_16_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![506676120405,88854139232,7310036190,374072240],
![0,0,27663985016,0],
![2928503529397,0,0,0],
![254315929979,0,0,0],
![0,110955457930,1253063368,403367856],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,547931368051,131648849484,0],
![6105446441949,0,0,2397757037],
![0,28890311480,22368604378,0],
![32017891965978,662327638389,0,0],
vx9] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1881153229541,114029915619,17927271964,480100673]
  | some i => match i.val with
    | 1 => ![339162344146,51041099034,8669967138,546762948]
    | 3 => ![767455441351,58268899848,12751569893,270204070]
    | 4 => ![649613274801,55817115410,11628541667,297596490]
    | 5 => ![1614577599855,113673947315,15573434266,562667710]
    | 7 => ![1614577611162,113673947315,15573434266,562667710]
    | 9 => ![1697215452192,115716543683,16380489139,534799318]
    | 10 => ![1614577599855,113673947315,15573434266,562667710]
    | 12 => ![1729939804392,124352080307,16700079504,523991158]
    | 13 => ![1614577599855,113673947315,16578821764,562667710]
    | 15 => ![1832261013582,133170117875,20398881774,493615458]
    | 16 => ![2515504801758,141689893751,23972598726,353136256]
    | 17 => ![1614577595523,113673947315,15954821628,562667710]
    | 18 => ![1750729390541,115147087379,17190218264,517124630]
    | 23 => ![1843037435358,126411768287,17564033042,490636450]
    | 24 => ![1683267581478,122781809135,16041438189,539405958]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt307,rt185,rt4,rt213,rt160,rt161,rt1,rt258,rt0,rt0,(232737091,1092853),rt0,rt1,rt0,rt0,rt1,rt0,rt13,rt1,rt755,rt380,rt843,rt844,rt125,rt100] [rt14,rt14,rt14,rt14,rt14,rt14,rt48,rt48,rt1,rt1,rt121,rt72,rt72,rt72,rt121,rt72,rt72,rt72,rt121,rt72,rt382,rt122,rt122,rt125,rt100],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt2,rt1,rt4,rt187,rt0,rt188,rt3,rt186,rt0,rt0,rt2,rt2,rt0,rt2,rt0,rt13,rt1,rt4,rt0,rt756,rt383,rt1,(126200331,2123797),rt189,rt190] [rt22,rt22,rt22,rt22,rt22,rt22,rt49,rt49,rt3,rt1,rt123,rt73,rt73,rt73,rt123,rt73,rt73,rt73,rt123,rt73,rt384,rt344,(117479818,2291336),rt189,rt190],
quote90 11937 55816333041 8022729763 176189969 1482876 176189969 1482876 134217601 1990835 102907393 2633591 [rt1,rt2,rt0,rt2,rt230,rt156,rt2,rt1,rt3,rt0,rt820,rt4,rt3,rt0,rt0,rt2,rt1,rt1,rt3,rt757,rt385,(202164134,1267614),(124867696,2149400),rt264,rt265] [rt17,rt17,rt17,rt17,rt17,rt17,rt88,rt88,rt3,rt3,rt124,rt74,rt74,rt74,rt124,rt74,rt74,rt74,rt124,rt74,rt386,rt345,(116239269,2315170),rt264,rt265],
quote90 11937 113673112260 5126234290 131978186 2024579 0 0 0 0 0 0 [rt4,rt9,rt6,rt4,rt6,rt141,rt0,rt2,rt11,rt2,rt6,rt1,rt4,rt1,rt6,rt4,rt6,rt4,rt2,rt114,rt68,rt1,rt218,rt42,rt40] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt2,rt0,rt4,rt7,rt7,rt7,rt37,rt7,rt7,rt7,rt37,rt7,rt7,rt780,rt219,rt42,rt40],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt0,rt1,rt1,rt1,rt0,rt141,rt2,rt0,rt0,rt2,rt3,rt3,rt2,rt1,rt1,rt0,rt4,rt1,rt1,rt114,rt68,rt778,rt218,rt42,rt40] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt3,(283974363,874422),rt37,rt7,rt7,rt7,rt37,rt7,rt7,rt7,rt37,rt7,rt7,rt780,rt219,rt42,rt40],
quote90 11937 115715732377 4938595393 138817633 1921520 0 0 0 0 0 0 [rt0,rt1,rt2,rt0,rt1,rt758,rt2,rt0,rt4,rt3,rt3,rt1,rt2,rt3,rt3,rt0,rt3,rt0,rt3,rt759,rt760,(210409707,1219016),(129960616,2054981),rt845,rt846] [rt94,rt94,rt94,rt94,rt94,rt94,rt309,rt309,rt1,rt1,rt215,rt60,rt60,rt60,rt215,rt60,rt60,rt60,rt215,rt60,rt60,(115625367,2326964),(120980265,2224085),rt845,rt846],
quote90 11937 113673112260 5478213892 131978186 2024579 0 0 0 0 0 0 [rt0,rt0,rt1,rt1,rt1,rt4,rt1,rt0,rt1,rt11,rt0,rt21,rt0,rt0,rt1,rt2,rt1,rt2,rt2,rt114,rt68,rt4,rt218,rt42,rt40] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt2,rt0,rt37,rt7,rt7,rt7,rt37,rt7,rt7,rt7,rt37,rt7,rt7,rt780,rt219,rt42,rt40],
quote90 11937 124351204538 4425399243 141526027 1880710 0 0 0 0 0 0 [rt2,rt1,rt1,rt2,rt0,rt2,rt1,rt1,rt0,rt1,rt1,rt0,rt0,rt0,rt4,rt4,rt1,rt3,rt0,rt761,rt762,(211008855,1215631),(130330682,2049404),rt847,rt848] [rt95,rt95,rt95,rt95,rt95,rt95,rt310,rt310,rt0,rt2,rt216,rt61,rt61,rt61,rt216,rt61,rt61,rt61,rt216,rt61,rt61,(117939883,2282498),(121324760,2217467),rt847,rt848],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt2,rt11,rt4,rt2,rt4,rt118,rt4,rt6,rt6,rt0,rt1,rt4,rt0,rt4,rt0,rt9,rt2,rt4,rt0,rt763,rt68,rt0,rt218,rt42,rt40] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt2,rt4,rt37,rt7,rt7,rt7,rt37,rt7,rt7,rt7,rt0,rt7,rt7,rt780,rt219,rt42,rt40],
quote90 11937 133169256515 4016870820 172871807 1510376 0 0 0 0 0 0 [rt4,rt2,rt6,rt6,rt1,rt0,rt1,rt6,rt2,rt2,rt6,rt2,rt0,rt0,rt4,rt1,rt4,rt11,rt6,rt764,rt827,rt1,(131487796,2031969),rt849,rt850] [rt96,rt96,rt96,rt96,rt96,rt96,rt311,rt311,rt1,rt1,rt0,rt62,rt62,rt62,rt0,rt62,rt62,rt62,rt4,rt62,rt62,(120303335,2237091),(122401916,2196773),rt849,rt850],
quote90 11937 141689102519 599184774 203157545 1259996 0 0 0 0 0 0 [rt3,rt2,rt0,rt0,rt2,rt0,rt2,rt1,rt0,rt2,rt0,rt4,rt3,rt1,rt0,rt0,rt0,rt1,rt3,rt765,rt766,(225391753,1134359),(139214352,1915543),rt851,rt852] [rt97,rt97,rt97,rt97,rt97,rt97,rt312,rt312,rt3,rt3,rt231,rt75,rt75,rt75,rt0,rt75,rt75,rt75,rt231,rt75,rt767,rt833,(129594563,2060496),rt851,rt852],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt2,rt2,rt2,rt6,rt11,rt69,rt2,rt2,rt6,rt0,rt0,rt0,rt0,rt0,rt1,rt4,rt0,rt2,rt1,rt768,rt68,rt0,rt218,rt42,rt40] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt0,rt2,rt0,rt7,rt7,rt7,rt0,rt7,rt7,rt7,rt0,rt7,rt7,rt780,rt219,rt42,rt40],
quote90 11937 115146232311 5350791342 145679745 1818120 0 0 0 0 0 0 [rt1,rt0,rt2,(260457798,957105),rt2,rt2,rt3,rt2,rt3,rt3,rt0,rt2,rt0,rt13,rt3,rt0,rt2,rt4,rt2,rt769,rt770,(211389493,1213480),(130565785,2045862),rt853,rt854] [rt98,rt98,rt98,rt98,rt98,rt98,rt313,rt313,(277647980,896665),rt1,rt232,rt63,rt63,rt63,rt232,rt63,rt63,rt63,rt232,rt63,rt63,(115472727,2329897),(121543617,2213262),rt853,rt854],
quote90 11937 126410894900 2104022566 148847667 1777313 0 0 0 0 0 0 [rt3,rt1,rt1,rt2,rt1,rt2,rt1,rt1,rt0,rt1,rt0,rt1,rt2,rt4,rt1,rt1,rt2,rt1,rt0,rt771,rt772,(213079559,1203930),(131609664,2030132),rt855,rt856] [rt99,rt99,rt99,rt99,rt99,rt99,rt314,rt314,rt1,rt3,rt263,rt76,rt76,rt76,rt0,rt76,rt76,rt76,rt263,rt76,rt773,rt838,(122515363,2194593),rt855,rt856],
quote90 11937 122780983030 1025271822 135944316 1964816 0 0 0 0 0 0 [(320828702,744845),rt3,rt567,rt1,rt221,rt252,rt4,rt0,rt0,rt0,rt0,rt2,rt0,rt0,rt2,rt0,rt1,rt1,rt4,rt774,rt775,(210154336,1220459),(129802885,2057357),rt390,rt391] [rt19,rt19,rt19,rt19,rt19,rt19,rt155,rt155,rt3,rt3,rt217,rt77,rt77,rt77,rt217,rt77,rt77,rt77,rt217,rt77,rt776,rt777,(120833433,2226906),rt390,rt391],
quote90 11937 114029101476 3706668520 151925961 1742138 0 0 0 0 0 0 [rt1,rt2,rt0,rt1,rt1,rt392,rt2,rt3,rt0,rt2,rt1,rt2,rt13,rt2,rt1,rt2,rt0,rt3,rt0,(127421969,2100327),(106196594,2549817),(213777417,1199987),(132040699,2023637),(130076469,2053235),(136111355,1962299)] [rt35,rt35,rt35,rt35,rt35,rt35,rt316,rt316,rt3,rt3,rt393,rt145,rt145,rt145,rt393,rt145,rt145,rt145,rt393,rt145,(110577008,2445308),rt6,(122916613,2186884),(130076469,2053235),(136111355,1962299)]]
private theorem success : checkAll p_27_17_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22093548876903440,40564544587840768,35920540547644288,48149211572780208,30753212589306684,44473898727880944,42680895257945136,50159256710717984⟩,⟨22093548579229868,37166364376053624,31495902915333644,43104866525099128,27892430529499900,40369458221171112,36429920945003472,45443096449616408⟩,⟨12906451470495892,28513991374392736,28177424654780000,35506036694056604,25743684124911744,33522264935143812,31600410546051712,37960413877553952⟩,⟨12906447060788348,26898469676387096,28177420245072456,34747456652213412,23270770134396016,32717109178412244,31600406136344168,37302093333533016⟩,⟨10355232636752068,25100840708106088,26789145197011584,33112362500410572,21284675118041092,30862774736392704,30398290657547448,35810140310339048⟩,⟨8855016579239410,25100840176447532,23502362153301132,31510057610291116,20042692486236056,30208008974247032,27999066465182336,34444461089618508⟩,⟨7996590613236427,22077509625452412,23502357518378396,30019831623507016,18929577616811784,27836349309237064,27653161498576428,32996889065829160⟩,⟨7996590053734519,22077509065950504,21564136095733744,29027040814248284,18018494807011928,27356445442753100,26146164882343920,32074756018211156⟩,⟨2790297488134325,20692488659438884,19625909910356700,27848937576540352,14002215699162918,26016117393998072,23886334933818984,30639246179520708⟩,⟨2790297088490613,18675339958803108,19625909510712988,26922398848312564,14002215299519206,24662437930147584,23886334534175272,29878354371910604⟩,⟨2790296962888673,18675339833201168,19625909385111048,26922398722710624,14002215173917266,24662437804545644,23886334408573332,29878354246308664⟩,⟨2206105133240552,16708615533839524,19625904679216664,26019019146446772,13931907373959840,23342596011049652,23886329702678948,29136480417647052⟩,⟨2206103899018880,16708614299617852,16722603520665640,24467283976790556,13063328195981182,22851188815553156,21819505890732108,27896494907841712⟩,⟨3546788814,10770992138083306,10697665314205126,17086269561181642,8720438327501151,15614700815592426,15356622206806706,20504072183809880⟩,⟨3413653898,4922483872499394,5373614693848165,10296095152693660,6137865102737728,11110828758881912,11511476382931996,16484440039076178⟩]
private theorem credit : claim92 p_27_17_16_0_0 mn introIndices startCap (flat92 51355302827486528) qs92 = true := by decide +kernel
private theorem amount : price p_27_17_16_0_0 lg 51355302827486528 ≤ 97102337080312497 := by decide +kernel
theorem cert : Cert p_27_17_16_0_0 vx1 97102337080312497 := approve _ lg mn tickets _ success 51355302827486528 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_27_17_16_0_0 97102337080312497 ≤ 100881433125433566 := by decide +kernel
end p_27_17_16_0_0_v
namespace p_27_17_17_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![506676120405,88854139232,7048185925,374072240],
![0,110955457930,28797511320,328466653],
vx13,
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
![0,548287357267,132030236812,0],
![6105446441949,0,0,2390090791],
![0,50091452061,12039766940,0],
![32017891965978,500364632640,10328837439,0],
![23136688578751,140405875951,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1758905125659,113674126844,16762258208,562668122]
  | some i => match i.val with
    | 1 => ![339162344146,51041099034,8669967117,546762948]
    | 3 => ![767455441351,58268899848,12751569894,270204070]
    | 4 => ![649613274801,55817115410,11628541544,297596490]
    | 5 => ![1614577611162,113673927485,15954821594,562668122]
    | 7 => ![1614577611162,113673927485,15954821628,562668122]
    | 9 => ![1695986357502,116525037815,16749872115,543699346]
    | 10 => ![1614577599855,113673927485,15954821594,562668122]
    | 12 => ![1725931435541,124811948567,17042321420,536722294]
    | 13 => ![1614577595523,113673927485,16578821743,562668122]
    | 15 => ![1953757981032,130987560839,19632728200,483637954]
    | 16 => ![2791785614046,129566028710,27451632815,434599477]
    | 17 => ![1614577595523,113673927485,15954821628,562668122]
    | 18 => ![1768770328931,115316856335,17437724643,549429787]
    | 23 => ![2092920791292,131733025895,19945402718,467460010]
    | 24 => ![1755589570842,124068943895,16730661313,544157890]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt307,rt185,rt2,rt213,rt160,rt161,rt0,rt258,rt0,rt2,(230771177,1103962),rt0,rt3,rt0,rt1,rt4,rt0,rt3,rt13,(105340226,2570248),rt380,rt843,rt844,rt125,rt100] [rt14,rt14,rt14,rt14,rt14,rt14,rt48,rt48,rt1,rt481,rt121,rt146,rt146,rt146,rt121,rt146,rt146,rt146,rt121,rt146,rt382,rt122,rt122,rt125,rt100],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt1,rt0,rt0,rt187,rt214,rt188,rt3,rt1,rt4,rt0,rt2,rt0,rt1,rt1,rt4,rt3,rt0,rt2,rt2,(114943996,2341120),rt383,(204321706,1253417),(126200331,2123797),rt189,rt190] [rt22,rt22,rt22,rt22,rt22,rt22,rt49,rt49,rt3,rt3,rt123,rt147,rt147,rt147,rt123,rt147,rt147,rt147,rt123,rt147,rt384,rt344,(117479818,2291336),rt189,rt190],
quote90 11937 55816333041 8022729763 176189969 1482876 176189969 1482876 134217601 1990835 102907393 2633591 [rt1,rt483,rt0,rt2,rt2,rt156,rt0,rt253,rt4,rt0,(246021561,1017788),rt0,rt1,rt1,rt2,rt1,rt2,rt13,rt1,(112301577,2404163),rt385,(202164134,1267614),(124867696,2149400),rt264,rt265] [rt17,rt17,rt17,rt17,rt17,rt17,rt88,rt88,rt1,rt3,rt124,rt148,rt148,rt148,rt124,rt148,rt148,rt148,rt124,rt148,rt386,rt345,(116239269,2315170),rt264,rt265],
quote90 11937 113673112260 5126234290 135210282 1975877 0 0 0 0 0 0 [rt4,rt6,rt2,rt6,rt2,rt4,rt2,rt6,rt2,rt0,rt2,rt0,rt4,rt0,rt4,rt2,rt11,rt9,rt11,rt114,rt68,rt778,rt218,rt42,rt40] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt1,rt0,rt0,rt7,rt7,rt7,rt4,rt7,rt7,rt7,rt2,rt7,rt7,rt6,rt219,rt42,rt40],
quote90 11937 113673112260 5374504535 135210282 1975877 0 0 0 0 0 0 [rt1,rt0,rt1,rt2,rt0,rt69,rt2,rt1,rt0,rt2,rt1,rt3,rt0,rt0,rt1,rt1,rt0,rt1,rt0,rt114,rt68,rt778,rt218,rt42,rt40] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt3,(283974363,874422),rt37,rt7,rt7,rt7,rt37,rt7,rt7,rt7,rt37,rt7,rt7,rt6,rt219,rt42,rt40],
quote90 11937 116524207987 4909112799 141947998 1874351 0 0 0 0 0 0 [rt0,rt1,rt4,rt2,rt0,(169190566,1544858),rt0,rt0,rt2,rt1,rt3,rt3,rt0,rt3,rt3,rt0,rt3,rt0,rt13,(123754234,2170792),(102666649,2640574),(210387202,1219144),(129946716,2055190),(129525230,2061541),(135734233,1967982)] [rt164,rt164,rt164,rt164,rt164,rt164,rt568,rt568,rt3,rt3,rt346,rt126,rt126,rt126,rt346,rt126,rt126,rt126,rt346,rt126,rt126,(115937472,2320968),(120967325,2224334),(129525230,2061541),(135734233,1967982)],
quote90 11937 113673112260 5478213892 135210282 1975877 0 0 0 0 0 0 [rt2,rt1,rt0,rt1,rt0,rt4,rt4,rt0,rt4,rt4,rt0,rt4,rt2,rt1,rt0,rt2,rt2,rt1,rt4,rt114,rt68,rt2,rt218,rt42,rt40] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt0,rt2,rt37,rt7,rt7,rt7,rt37,rt7,rt7,rt7,rt37,rt7,rt7,rt6,rt219,rt42,rt40],
quote90 11937 124811129527 4407920336 144426380 1837006 0 0 0 0 0 0 [rt2,rt0,rt2,rt1,rt2,rt0,rt1,rt1,rt0,rt4,rt3,rt4,rt0,rt1,rt0,rt0,rt0,rt1,rt0,(124442350,2157572),(103237511,2624016),(210935467,1216046),(130285354,2050087),(129614376,2060198),(135795221,1967063)] [rt165,rt165,rt165,rt165,rt165,rt165,rt569,rt569,rt0,rt2,rt347,rt127,rt127,rt127,rt347,rt127,rt127,rt127,rt347,rt127,rt127,(118158568,2278296),(121282564,2218278),(129614376,2060198),(135795221,1967063)],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt1,rt4,rt6,rt4,rt6,rt2,rt4,rt2,rt4,rt0,rt0,rt6,rt2,rt2,rt4,rt6,rt4,rt1,rt0,(123351763,2178524),rt68,rt0,rt218,rt42,rt40] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt2,rt1,rt2,rt7,rt7,rt7,rt2,rt7,rt7,rt7,rt4,rt7,rt7,rt6,rt219,rt42,rt40],
quote90 11937 130986733915 4100977407 166378977 1576986 0 0 0 0 0 0 [rt6,rt2,rt4,rt2,rt0,rt2,rt2,rt6,rt2,rt3,rt6,rt0,rt2,rt0,rt11,rt0,rt11,rt2,rt11,(130537424,2046289),rt9,(215106738,1192475),(132861761,2011265),(130292613,2049978),(136259226,1960071)] [rt570,rt570,rt570,rt570,rt570,rt570,(79093286,3469704),(79093286,3469704),rt3,rt2,rt2,rt394,rt394,rt394,(181408429,1439628),rt394,rt394,rt394,rt0,rt394,rt394,(119813780,2246496),(123680939,2172200),(130292613,2049978),(136259226,1960071)],
quote90 11937 129565186721 1322319804 232640882 1093397 0 0 0 0 0 0 [rt3,rt2,rt0,rt2,rt4,rt0,rt2,rt3,rt4,rt0,rt1,rt0,rt3,rt0,rt0,rt3,rt2,rt3,rt0,(148934847,1776316),(123556526,2174590),(230450173,1105775),(142338711,1868464),(132787411,2012386),(137966003,1934353)] [rt571,rt571,rt571,rt571,rt571,rt571,(106032586,2553730),(106032586,2553730),rt1,rt1,(208347728,1230668),rt395,rt395,rt395,(208347728,1230668),rt395,rt395,rt395,(208347728,1230668),rt395,rt395,(119432770,2253816),(132503027,2016671),(132787411,2012386),(137966003,1934353)],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt0,rt11,rt0,rt9,rt9,rt69,rt0,rt0,rt4,rt0,rt0,rt1,rt0,rt0,rt2,rt2,rt0,rt2,rt0,rt114,rt68,rt0,rt218,rt42,rt40] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt0,rt1,rt2,rt7,rt7,rt7,rt0,rt7,rt7,rt7,rt2,rt7,rt7,rt6,rt219,rt42,rt40],
quote90 11937 115315983216 5345155640 147777256 1789544 0 0 0 0 0 0 [rt1,rt2,rt2,rt3,rt2,rt0,rt3,rt0,rt1,rt3,rt1,rt0,rt4,rt1,rt0,rt1,rt4,rt0,rt0,(125372711,2139697),(104054176,2600931),rt0,(130769804,2042788),rt861,rt862] [rt11,rt11,rt11,rt11,rt11,rt11,rt863,rt863,rt1,rt3,(175461806,1488911),rt484,rt484,rt484,(175461806,1488911),rt484,rt484,rt484,(175461806,1488911),rt484,(108346219,2498531),(115613638,2327190),(121733538,2209613),rt861,rt862],
quote90 11937 131732160609 1810730840 169028766 1546707 0 0 0 0 0 0 [rt1,rt1,rt1,rt1,rt2,rt0,rt1,rt3,rt1,rt2,rt4,rt1,rt1,rt2,rt2,rt0,rt2,rt1,rt1,(131273130,2035203),(110233648,2453500),(217654668,1178078),(134435503,1987552),(130706899,2043735),(136542653,1955801)] [rt572,rt572,rt572,rt572,rt572,rt572,(83566825,3278416),(83566825,3278416),rt3,rt3,(185881967,1402553),rt485,rt485,rt485,(185881967,1402553),rt485,rt485,rt485,(185881967,1402553),rt485,(114780583,2345019),(120013572,2242658),(125145935,2144054),(130706899,2043735),(136542653,1955801)],
quote90 11937 124068122743 941413145 141785193 1876804 0 0 0 0 0 0 [rt1,rt3,rt3,rt1,(229187095,1112913),(168996515,1547076),rt0,rt0,rt2,rt0,rt0,rt2,rt0,rt1,rt1,rt4,rt2,rt4,rt0,(123709032,2171660),(103802903,2607616),(211478478,1212977),(130620748,2045034),(129702668,2058868),(135855624,1966153)] [rt573,rt573,rt573,rt573,rt573,rt573,(72722953,3786665),(72722953,3786665),rt1,(291523991,847878),(175038096,1492423),rt486,rt486,rt486,(175038096,1492423),rt486,rt486,rt486,(175038096,1492423),rt486,(108084582,2504773),(117959424,2282122),(121594781,2212279),(129702668,2058868),(135855624,1966153)],
quote90 11937 113673112260 2742779795 142052965 1872770 0 0 0 0 0 0 [rt1,rt1,rt2,rt2,rt0,rt348,rt2,rt1,rt2,rt1,rt1,rt1,rt1,rt0,rt0,rt4,rt0,rt13,rt3,(123783378,2170232),(103866109,2605782),rt1,(130658242,2044469),rt864,rt865] [rt26,rt26,rt26,rt26,rt26,rt26,rt266,rt266,rt1,rt3,rt396,rt7,rt7,rt7,rt396,rt7,rt7,rt7,rt396,rt7,(108150396,2503203),rt6,(121629685,2211609),rt864,rt865]]
private theorem success : checkAll p_27_17_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨20226865419059948,38697861129997280,34053857089800792,46282528114936712,28886529131463188,42607215270037440,40814211800101632,48292573252874480⟩,⟨20226865121051044,35299680917874796,29629219457154820,41238183066920304,26025747071321072,38502774762992280,34563237486824648,43576412991437576⟩,⟨18125615444567404,25820952552674228,26310741207538336,33639353246814980,23877000677670076,31655581487902136,29733727098810044,36093730430312288⟩,⟨10911560202412328,25024413951268044,26310737499778296,32880773906919284,21404087389101848,30850426433118076,29733723391050004,35435410588238856⟩,⟨8352296661657218,23225308695478956,24910808357959612,31243613045353044,19410214803805636,28993772113737996,28531608737866544,33943247417660536⟩,⟨6990628025433857,23225307618947348,21599104942167528,29639951098846620,18153632120211708,28338263830586040,26126848882209660,32576828532446940⟩,⟨5989034676378621,20204051718032920,21599101073229848,28143556577432788,17052367676925994,25963001241368036,25778557017884124,31127804777682008⟩,⟨5989034347048509,20204051388702808,19647842444293332,27151118140677692,16130422930883600,25483088451760000,24267787972880836,30204613517509732⟩,⟨920155794814880,18371520447839860,17184669430960470,23405377835884104,12132074005843468,24142436915397748,22001064878651088,28767361260211676⟩,⟨920154565879208,16405168272084474,17184668202024798,22704451716252812,12132072776907796,22753115642418548,22001063649715416,28004960438987488⟩,⟨920153766341372,16405167472546638,17184667402486962,22704450916714976,12132071977369960,22753114842880712,22001062850177580,28004959639449656⟩,⟨332711416031543,14487971483153030,17184663586242578,22021045332042364,12058513656750832,21438124767096900,22001059033933196,27261616220723964⟩,⟨332700519580731,14487960586702218,14375993994756596,20765522127443328,11189924816543036,20923287701465060,19901885889690604,25881727023639600⟩,⟨332700227121643,8692509614588316,8171013302103174,14366715470752824,6847034805299024,13639954539073280,13353731225674354,18247911504295768⟩,⟨10712249092,4710711258883006,4448002355441339,9158702902075252,5109878800732185,9867781866479828,9557870443924432,14315773509672074⟩]
private theorem credit : claim92 p_27_17_17_0_0 mn introIndices startCap (flat92 49488619348495320) qs92 = true := by decide +kernel
private theorem amount : price p_27_17_17_0_0 lg 49488619348495320 ≤ 95171643953182826 := by decide +kernel
theorem cert : Cert p_27_17_17_0_0 vx1 95171643953182826 := approve _ lg mn tickets _ success 49488619348495320 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_27_17_17_0_0 95171643953182826 ≤ 98768928738448527 := by decide +kernel
end p_27_17_17_0_0_v
namespace p_27_17_1_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![506676120405,91068474391,35160628183,702538892],
vx0,
vx13,
![0,0,685069062,0],
vx0,
![0,108741122771,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,624908375617,132030266518,0],
![9461365671195,0,0,2321226413],
![0,16925559980,30962751827,0],
![30506618134902,597315382322,0,0],
vx6] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1758905138514,113673927485,16762258208,562667915]
  | some i => match i.val with
    | 1 => ![339162330871,51041099034,8669967117,546762948]
    | 3 => vx29
    | 4 => ![649613274801,55817115410,11628541544,297596287]
    | 5 => vx14
    | 7 => vx14
    | 9 => ![1695986357502,115279412849,16749872115,547393406]
    | 10 => vx14
    | 12 => ![1725931435541,115869991193,17042321420,541775056]
    | 13 => ![1614577633188,113673927485,16578821743,562667915]
    | 15 => ![1952991098502,122305948163,20229436730,483816551]
    | 16 => ![2791142678541,129556142321,27445351844,411567056]
    | 17 => vx14
    | 18 => ![1768303262541,115337218643,17456131549,546844091]
    | 23 => ![2092642150541,121726967897,19942746875,486051666]
    | 24 => ![1756480964541,115257825497,16739154378,547599986]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt307,rt185,rt482,rt4,rt160,rt161,rt2,rt258,rt0,rt1,(230771177,1103962),rt0,rt3,rt2,rt0,rt2,rt0,rt3,rt3,(105340226,2570248),rt380,rt3,rt381,rt162,rt163] [rt14,rt14,rt14,rt14,rt14,rt14,rt48,rt48,rt481,rt481,rt121,rt146,rt146,rt146,rt121,rt146,rt146,rt146,rt121,rt146,rt382,rt122,rt122,rt162,rt163],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt2,rt251,rt2,rt187,rt214,rt188,rt3,rt1,rt0,rt0,rt1,rt0,rt1,rt4,rt0,rt3,rt1,rt1,rt1,(114943996,2341120),rt383,rt1,rt561,rt259,rt260] [rt22,rt22,rt22,rt22,rt22,rt22,rt49,rt49,rt3,(270596237,921459),rt123,rt147,rt147,rt147,rt123,rt147,rt147,rt147,rt123,rt147,rt384,rt344,rt562,rt259,rt260],
quote90 11937 55816333041 8022729763 176189969 1482876 176189969 1482876 134217601 1990835 102907393 2633591 [rt308,rt483,rt0,rt0,rt230,rt156,rt4,rt253,rt2,rt0,(246021561,1017788),rt1,rt1,rt0,rt0,rt2,rt2,rt3,rt13,(112301577,2404163),rt385,rt1,rt563,rt261,rt262] [rt17,rt17,rt17,rt17,rt17,rt17,rt88,rt88,rt3,rt3,rt124,rt148,rt148,rt148,rt124,rt148,rt148,rt148,rt124,rt148,rt386,rt345,rt564,rt261,rt262],
quote90 11937 113673112260 5126234290 135210282 1975877 0 0 0 0 0 0 [rt6,rt4,rt6,rt9,rt9,rt69,rt0,rt2,rt6,rt1,rt6,rt4,rt9,rt0,rt11,rt2,rt4,rt2,rt4,rt114,rt11,rt3,rt109,rt38,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt0,rt0,rt0,rt7,rt7,rt7,rt37,rt7,rt7,rt7,rt0,rt7,rt7,rt142,rt93,rt38,rt39],
quote90 11937 113673112260 5374504535 135210282 1975877 0 0 0 0 0 0 [rt0,rt0,rt2,rt0,rt1,rt2,rt0,rt4,rt1,rt0,rt3,rt3,rt4,rt3,rt4,rt1,rt1,rt0,rt2,rt114,rt68,rt3,rt109,rt38,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt3,(283974363,874422),rt37,rt7,rt7,rt7,rt37,rt7,rt7,rt7,rt37,rt7,rt7,rt142,rt93,rt38,rt39],
quote90 11937 115278601942 4954536182 141947998 1874351 0 0 0 0 0 0 [rt1,rt2,rt0,rt0,rt2,(169190566,1544858),rt3,rt1,rt0,rt13,rt3,rt1,rt2,rt1,rt3,rt0,rt13,rt2,rt3,(123754234,2170792),(102666649,2640574),rt3,(167897582,1559633),(135016717,1978794),(138919548,1919985)] [rt164,rt164,rt164,rt164,rt164,rt164,rt568,rt568,rt1,rt1,rt346,rt126,rt126,rt126,rt346,rt126,rt126,rt126,rt346,rt126,rt126,(117971699,2281886),(119062434,2260931),(135016717,1978794),(138919548,1919985)],
quote90 11937 113673112260 5478213892 135210282 1975877 0 0 0 0 0 0 [rt2,rt1,rt2,rt0,rt2,rt9,rt4,rt1,rt0,rt4,rt0,rt6,rt4,rt0,rt4,rt1,rt0,rt4,rt0,rt114,rt68,rt3,rt109,rt38,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt2,rt1,rt37,rt7,rt7,rt7,rt37,rt7,rt7,rt7,rt37,rt7,rt7,rt142,rt93,rt38,rt39],
quote90 11937 115869160657 4747749316 144426380 1837006 0 0 0 0 0 0 [rt2,rt2,rt0,rt0,rt2,rt2,rt0,rt3,rt0,rt2,rt3,rt2,rt3,rt2,rt2,rt2,rt2,rt3,rt0,(124442350,2157572),(103237511,2624016),rt1,(168236221,1555764),(135105863,1977451),(138980536,1919066)] [rt165,rt165,rt165,rt165,rt165,rt165,rt569,rt569,rt0,rt0,rt347,rt127,rt127,rt127,rt347,rt127,rt127,rt127,rt347,rt127,rt127,(118158568,2278296),(119302575,2256317),(135105863,1977451),(138980536,1919066)],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt0,rt6,rt6,rt9,rt2,rt118,rt6,rt9,rt4,rt2,rt0,rt21,rt0,rt11,rt0,rt11,rt6,rt0,rt2,(123351763,2178524),rt68,rt2,rt109,rt38,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt4,rt0,rt4,rt7,rt7,rt7,rt0,rt7,rt7,rt7,rt37,rt7,rt7,rt142,rt93,rt38,rt39],
quote90 11937 122305080156 4435537181 171435834 1522277 0 0 0 0 0 0 [rt9,rt4,rt6,rt6,rt0,rt2,rt4,rt0,rt2,rt1,rt6,rt1,rt2,rt4,rt9,rt0,rt2,rt6,rt11,(131941445,2025133),(107566084,2517143),rt3,(170803955,1527513),(135781817,1967265),(139442979,1912098)] [rt574,rt574,rt574,rt574,rt574,rt574,(79068633,3470874),(79068633,3470874),rt0,rt0,rt0,rt397,rt397,rt397,rt0,rt397,rt397,rt397,rt0,rt397,rt397,(120195063,2239171),(121123451,2221335),(135781817,1967265),(139442979,1912098)],
quote90 11937 129555240712 1322913037 232587657 1093697 0 0 0 0 0 0 [rt1,rt0,rt0,rt0,rt0,rt1,rt1,rt3,rt3,rt2,rt2,rt0,rt1,rt4,rt1,rt4,rt0,rt3,rt0,(148920069,1776485),(123544266,2174826),rt3,(180282305,1448961),(138276984,1929667),(141150009,1886376)] [rt575,rt575,rt575,rt575,rt575,rt575,(106011913,2554223),(106011913,2554223),rt13,rt3,(208327055,1230785),rt398,rt398,rt398,(208327055,1230785),rt398,rt398,rt398,rt1,rt398,rt398,(122489206,2195096),(127844902,2092201),(138276984,1929667),(141150009,1886376)],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt0,rt6,rt2,rt6,rt4,rt69,rt0,rt0,rt9,rt2,rt0,rt4,rt0,rt2,rt1,rt4,rt0,rt1,rt1,rt114,rt68,rt2,rt109,rt38,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt0,rt1,rt0,rt7,rt7,rt7,rt37,rt7,rt7,rt7,rt37,rt7,rt7,rt142,rt93,rt38,rt39],
quote90 11937 115336375695 5344478613 147933247 1787761 0 0 0 0 0 0 [rt2,rt0,rt0,rt3,rt0,rt0,rt1,rt0,rt3,rt13,rt2,rt0,rt0,rt3,rt3,rt3,rt4,rt4,rt2,(125416021,2138865),(104045270,2601144),rt3,(168715388,1550288),(135232003,1975550),(139066833,1917765)] [rt576,rt576,rt576,rt576,rt576,rt576,(73131647,3764341),(73131647,3764341),rt3,rt3,(175446789,1489036),rt399,rt399,rt399,(175446789,1489036),rt399,rt399,rt399,(175446789,1489036),rt399,rt399,(117989981,2281535),(119642370,2249789),(135232003,1975550),(139066833,1917765)],
quote90 11937 121726150912 2362231181 169006257 1546964 0 0 0 0 0 0 [rt3,rt2,rt1,rt3,rt0,(201441824,1273600),rt2,(316603909,759699),rt2,rt0,rt0,rt0,rt1,rt0,rt2,rt2,rt0,rt3,rt1,(131266880,2035298),(110228334,2453627),rt3,(172383217,1514425),(136197556,1961001),(139727401,1907812)] [rt577,rt577,rt577,rt577,rt577,rt577,(83557865,3278782),(83557865,3278782),rt3,(309569415,784432),(185873008,1402628),rt487,rt487,rt487,(185873008,1402628),rt487,rt487,rt487,(185873008,1402628),rt487,(114775051,2345151),(120011875,2242690),(122243365,2199819),(136197556,1961001),(139727401,1907812)],
quote90 11937 115256958979 1515470900 141857170 1875720 0 0 0 0 0 0 [rt3,rt3,rt3,rt3,(229303441,1112255),rt2,rt0,rt0,rt0,rt0,rt0,rt4,rt0,rt0,rt0,rt2,rt2,rt0,rt0,(123729016,2171276),(103819893,2607123),(272938261,913224),(168581693,1551816),(135196808,1976080),(139042755,1918128)] [rt578,rt578,rt578,rt578,rt578,rt578,(72751603,3785100),(72751603,3785100),rt1,rt0,(175066745,1492185),rt488,rt488,rt488,(175066745,1492185),rt488,rt488,rt488,(175066745,1492185),rt488,(108102273,2504351),(117964851,2282018),(119547562,2251611),(135196808,1976080),(139042755,1918128)],
quote90 11937 113673112260 2742779795 142052965 1872770 0 0 0 0 0 0 [rt2,rt2,rt2,rt1,rt2,rt348,rt0,rt3,rt0,rt1,rt1,rt2,rt3,rt1,rt3,rt0,rt0,rt3,rt13,(123783378,2170232),(103866109,2605782),(272982649,913068),(168609109,1551503),rt866,rt867] [rt26,rt26,rt26,rt26,rt26,rt26,rt266,rt266,rt3,rt3,rt396,rt7,rt7,rt7,rt0,rt7,rt7,rt7,rt396,rt7,(108150396,2503203),rt142,(119567004,2251237),rt866,rt867]]
private theorem success : checkAll p_27_17_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨20226853225064164,38697848936001488,34053844895805000,46282515920940920,28886516937467396,42607203076041656,40814199606105840,48292561058878688⟩,⟨20226852926455492,35299668723279244,29629207262559264,41238170872324744,26025734876725512,38502762568396720,34563225292229092,43576400796842016⟩,⟨10911551715576808,26653873901188852,26310729012942784,33639341052219428,23876988483074516,31655569293306588,29733714904214484,36093718235716728⟩,⟨10911548194092616,25024401942948328,26310725491458592,32880761898599588,21404075380782140,30850414424798372,29733711382730292,35435398579919148⟩,⟨8352284851572052,23225296885393788,24910796547874452,31243601235267884,19410202993720472,28993760303652836,28531596927781380,33943235607575368⟩,⟨6990616819290741,23225296412804308,21599093736024496,29639939892703584,18153620914068668,28338252624443004,26126837676066624,32576817326303904⟩,⟨5989023614341495,20204040655995800,21599090011192728,28143545515395660,17052356614888868,25962990179330912,25778545955846996,31127793715644880⟩,⟨5989023285011379,20204040326665684,19647831382256208,27151107078640564,16130411868846470,25483077389722868,24267776910843704,30204602455472608⟩,⟨920144987434546,18374296958686308,17185763627133250,23406472032056880,12132063198463140,24142426108017408,22001054071270752,28767350452831364⟩,⟨920143481044362,16407630441450856,17185762120743066,22705545634971076,12132061692072956,22754117450226584,22001052564880568,28004949354152660⟩,⟨920141574785202,16407628535191696,17185760214483906,22705543728711916,12132059785813796,22754115543967420,22001050658621408,28004947447893504⟩,⟨332699286735879,14490126395633662,17185756460500010,22022138206299792,12058501527455168,21439000124688316,22001046904637512,27261604091428300⟩,⟨332692105664379,14490119214562162,14376906417134488,20766795723450604,11189916402626684,20924261556279436,19901945685870104,25881950531274248⟩,⟨332691639896895,8693780838267685,8152509776707364,14367899290756678,6847026218074276,13640805940999546,13353968194794734,18248578467991656⟩,⟨2056820314,4710702603454227,4447993700012561,9158694246646474,5109870145303407,9867773211051048,9557861788495654,14315764854243296⟩]
private theorem credit : claim92 p_27_17_1_0_0 mn introIndices startCap (flat92 49488606914553912) qs92 = true := by decide +kernel
private theorem amount : price p_27_17_1_0_0 lg 49488606914553912 ≤ 95743108623262619 := by decide +kernel
theorem cert : Cert p_27_17_1_0_0 vx1 95743108623262619 := approve _ lg mn tickets _ success 49488606914553912 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_27_17_1_0_0 95743108623262619 ≤ 99340393408528320 := by decide +kernel
end p_27_17_1_0_0_v
namespace p_27_1_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![506676120405,88854139232,36227084572,374072240],
vx0,
![3182819459376,0,0,403367856],
vx0,
![0,110955457930,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,2528274555,399441578,0],
![12613594104457,688487099830,135303798045,2213105535],
![0,2367796165,1517123900,0],
![29938890983030,545766147371,37432422881,0],
vx7] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1881153229541,114029958505,17927271966,480100955]
  | some i => match i.val with
    | 1 => ![339162330871,51041099034,8669967140,546762948]
    | 3 => ![767455472250,58268899848,12751569894,270204070]
    | 4 => ![649613274801,55817115410,11628541669,297596490]
    | 5 => ![1614577598482,113673927485,15573434330,562667710]
    | 7 => ![1614577599855,113673927485,15573434330,562667710]
    | 9 => ![1697215452192,114568034262,16380489180,534799318]
    | 10 => ![1614577599855,113673927485,15573434330,562667710]
    | 12 => vx27
    | 13 => ![1614577598482,113673927485,16578821766,562667710]
    | 15 => ![1832261013582,116029196087,20398881566,493615458]
    | 16 => ![2515504795897,124660647452,23972598920,363957610]
    | 17 => ![1614577598482,113673927485,15954821700,562667710]
    | 18 => ![1750729410722,115147051864,17190218615,517124630]
    | 23 => vx28
    | 24 => ![1683267547951,114192390597,16041438190,539405958]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt4,rt0,rt213,rt160,rt161,rt1,rt258,rt0,rt13,rt4,rt1,rt0,rt13,rt1,rt1,rt2,rt0,rt0,rt755,rt380,rt3,rt781,rt191,rt166] [rt14,rt14,rt14,rt14,rt14,rt14,rt48,rt48,rt481,rt1,rt121,rt72,rt72,rt72,rt121,rt72,rt72,rt72,rt121,rt72,rt382,rt317,rt317,rt191,rt166],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt2,rt1,rt3,rt187,rt214,rt188,rt3,rt1,rt1,rt1,rt1,rt1,rt1,rt0,rt0,rt3,rt4,rt2,rt1,rt756,rt383,rt3,(199798600,1287218),rt318,rt319] [rt22,rt22,rt22,rt22,rt22,rt22,rt49,rt49,rt3,rt1,rt123,rt73,rt73,rt73,rt123,rt73,rt73,rt73,rt123,rt73,rt384,(118169773,2278081),(118432702,2273029),rt318,rt319],
quote90 11937 55816333041 8022729763 176189969 1482876 176189969 1482876 134217601 1990835 102907393 2633591 [rt1,rt0,rt2,rt0,rt230,rt156,rt1,rt253,rt0,rt1,rt0,rt1,rt1,rt2,rt1,rt2,rt0,rt3,rt13,rt757,rt385,rt3,(198465965,1298263),rt320,rt321] [rt17,rt17,rt17,rt17,rt17,rt17,rt88,rt88,rt3,rt3,rt124,rt74,rt74,rt74,rt124,rt74,rt74,rt74,rt124,rt74,rt386,(117452183,2291867),(117642769,2288206),rt320,rt321],
quote90 11937 113673112260 5126234290 131978186 2024579 0 0 0 0 0 0 [rt9,rt9,rt11,rt9,rt11,rt141,rt2,rt6,rt9,rt0,rt4,rt0,rt11,rt0,rt6,rt6,rt2,rt21,rt2,rt114,rt68,rt3,rt349,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt2,rt2,rt2,rt7,rt7,rt7,rt0,rt7,rt7,rt7,rt0,rt7,rt7,(119810612,2246557),rt297,rt50,rt51],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt1,rt1,rt4,rt0,rt0,rt2,rt2,rt0,rt1,rt0,rt1,rt1,rt2,rt3,rt2,rt3,rt0,rt2,rt2,rt114,rt68,rt3,rt349,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt1,rt3,rt37,rt7,rt7,rt7,rt37,rt7,rt7,rt7,rt37,rt7,rt7,(119810612,2246557),rt297,rt50,rt51],
quote90 11937 114567228002 4980477779 138817633 1921520 0 0 0 0 0 0 [rt0,rt4,rt2,rt0,rt4,rt758,rt0,rt1,rt1,rt1,rt0,rt3,rt2,rt3,rt3,rt2,rt13,rt0,rt13,rt759,rt760,rt3,(203558884,1257728),(142714405,1862803),(143381831,1852746)] [rt94,rt94,rt94,rt94,rt94,rt94,rt309,rt309,rt3,rt0,rt215,rt60,rt60,rt60,rt215,rt60,rt60,rt60,rt215,rt60,rt60,(120326302,2236649),(120661650,2230207),(142714405,1862803),(143381831,1852746)],
quote90 11937 113673112260 5478213892 131978186 2024579 0 0 0 0 0 0 [rt6,rt0,rt4,rt0,rt4,rt4,rt1,rt0,rt2,rt6,rt1,rt6,rt1,rt1,rt1,rt0,rt1,rt2,rt0,rt114,rt68,rt1,rt349,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt0,rt0,rt37,rt7,rt7,rt7,rt37,rt7,rt7,rt7,rt37,rt7,rt7,(119810612,2246557),rt297,rt50,rt51],
quote90 11937 114921294213 4783771862 141526027 1880710 0 0 0 0 0 0 [rt0,rt2,rt2,rt2,rt1,rt823,rt1,rt1,rt1,rt2,rt3,rt0,rt3,rt2,rt0,rt1,rt4,rt1,rt0,rt761,rt762,rt3,rt1,(142811825,1861335),(143448479,1851741)] [rt95,rt95,rt95,rt95,rt95,rt95,rt310,rt310,rt0,rt2,rt216,rt61,rt61,rt61,rt216,rt61,rt61,rt61,rt216,rt61,rt61,(120530513,2232726),(120881011,2225992),(142811825,1861335),(143448479,1851741)],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt0,rt6,rt11,rt6,rt11,rt118,rt6,rt11,rt6,rt4,rt2,rt0,rt0,rt2,rt1,rt2,rt4,rt1,rt0,rt763,rt68,rt0,rt4,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt1,rt1,rt0,rt7,rt7,rt7,rt2,rt7,rt7,rt7,rt2,rt7,rt7,rt297,rt297,rt50,rt51],
quote90 11937 116028378852 4677418719 172871807 1510376 0 0 0 0 0 0 [rt6,rt9,rt6,rt9,rt2,rt2,rt2,rt2,rt0,rt1,rt4,rt2,rt2,rt1,rt9,rt0,rt9,rt2,rt9,rt764,rt827,rt1,(205086065,1249098),(143116434,1856745),(143656873,1848601)] [rt96,rt96,rt96,rt96,rt96,rt96,rt311,rt311,rt0,rt1,rt2,rt62,rt62,rt62,rt0,rt62,rt62,rt62,(177502780,1471996),rt62,rt62,(121566902,2212815),(121566902,2212815),(143116434,1856745),(143656873,1848601)],
quote90 11937 124659738736 1614906897 203157545 1259996 0 0 0 0 0 0 [rt3,rt4,rt0,rt2,rt0,rt4,rt0,rt3,rt2,rt3,rt2,rt2,rt1,rt0,rt1,rt0,rt0,rt3,rt2,rt765,rt766,(309483203,784735),(212812620,1205438),(145150442,1826096),(145048408,1827633)] [rt97,rt97,rt97,rt97,rt97,rt97,rt312,rt312,(315246650,764471),rt1,rt231,rt75,rt75,rt75,rt231,rt75,rt75,rt75,rt231,rt75,rt767,(125177490,2143448),(126146898,2124824),(145150442,1826096),(145048408,1827633)],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt2,rt2,rt1,rt11,rt9,rt69,rt1,rt0,rt11,rt2,rt1,rt0,rt1,rt0,rt0,rt2,rt0,rt1,rt0,rt768,rt68,rt2,rt349,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt0,rt2,rt0,rt7,rt7,rt7,rt2,rt7,rt7,rt7,rt0,rt7,rt7,rt489,rt297,rt50,rt51],
quote90 11937 115146232311 5350791342 145679745 1818120 0 0 0 0 0 0 [rt2,rt0,rt0,rt1,rt1,rt4,rt3,rt0,rt3,rt3,rt0,rt0,rt2,rt3,rt3,rt1,rt0,rt2,rt2,rt769,rt770,rt3,rt1,(142873715,1860402),(143490821,1851103)] [rt98,rt98,rt98,rt98,rt98,rt98,rt313,rt313,rt1,rt1,rt232,rt63,rt63,rt63,rt232,rt63,rt63,rt63,rt232,rt63,rt63,(120843701,2226709),(121020371,2223315),(142873715,1860402),(143490821,1851103)],
quote90 11937 115878446600 2684538576 148847667 1777313 0 0 0 0 0 0 [rt3,rt4,rt3,rt2,rt1,(177414413,1472729),rt0,rt3,rt1,rt0,rt2,rt2,rt1,rt2,rt0,rt4,rt0,rt1,rt2,rt771,rt772,rt3,(205207932,1248410),(143148515,1856261),(143678821,1848271)] [rt99,rt99,rt99,rt99,rt99,rt99,rt314,rt314,(296205856,831417),(296205856,831417),rt263,rt76,rt76,rt76,rt263,rt76,rt76,rt76,rt263,rt76,rt773,(121082560,2222120),(121639140,2211427),(143148515,1856261),(143678821,1848271)],
quote90 11937 114191601395 1584880209 135944316 1964816 0 0 0 0 0 0 [rt1,rt1,rt3,rt220,rt221,rt252,rt4,rt4,rt2,rt0,rt1,rt1,rt0,rt2,rt1,rt2,rt2,rt0,rt2,rt774,rt775,rt3,rt1,rt579,rt580] [rt19,rt19,rt19,rt19,rt19,rt19,rt155,rt155,rt1,rt1,rt217,rt77,rt77,rt77,rt217,rt77,rt77,rt77,rt217,rt77,rt776,(120109656,2240812),(120568153,2232003),rt579,rt580],
quote90 11937 114029101476 3706668520 151925961 1742138 0 0 0 0 0 0 [rt0,rt0,rt1,rt0,rt2,rt392,rt0,rt3,rt1,rt4,rt3,rt1,rt3,rt2,rt2,rt1,rt2,rt3,rt1,(127421969,2100327),(106196594,2549817),rt3,(205638967,1245974),rt868,rt869] [rt35,rt35,rt35,rt35,rt35,rt35,rt316,rt316,rt3,rt1,rt0,rt145,rt145,rt145,rt393,rt145,rt145,rt145,rt393,rt145,(110577008,2445308),(121314661,2217661),(121894641,2206518),rt868,rt869]]
private theorem success : checkAll p_27_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22093543059881596,40564538770818928,35920534730622436,48149205755758352,30753206772284832,44473892910859088,42680889440923280,50159250893696128⟩,⟨22093542585377600,37166358382201352,31495896921481372,43104860531246856,27892424535647624,40369452227318832,36429914951151200,45443090455764128⟩,⟨12906445476465774,28513985380362620,28177418660749888,35506030700026492,25743678130881628,33522258941113720,31600404552021600,37960407883523832⟩,⟨12906442548325918,26898465163924668,28177415732610032,34747452139750988,23270765621933592,32717104665949840,31600401623881744,37302088821070592⟩,⟨10355229769139174,25100837840493196,26789142329398696,33112359632797684,21284672250428200,30862771868779836,30398287789934560,35810137442726160⟩,⟨8855014006662862,25100837603871068,23502359580724668,31510055037714656,20042689913659592,30208006401670588,27999063892605876,34444458517042032⟩,⟨7996589585058287,22077508597274300,23502356490200268,30019830595328892,18929576588633664,27836348281058952,27653160470398304,32996888037651028⟩,⟨7996589025556379,22077508037772392,21564135067555612,29027039786070160,18018493778833804,27356444414574988,26146163854165800,32074754990033008⟩,⟨2790298248351858,20692489419656448,19625910670574252,27848938336757904,14002216459380450,26016118154215644,23886335694036544,30639246939738252⟩,⟨2790297848719378,18675340719031904,19625910270941772,26922399608541352,14002216059747970,24662438690376380,23886335294404064,29878355132139380⟩,⟨2790297707044618,18675340577357144,19625910129267012,26922399466866592,14002215918073210,24662438548701620,23886335152729304,29878354990464620⟩,⟨2206107438264196,16708617838863184,19625906984240316,26019021451470428,13931909678983484,23342598316073308,23886332007702608,29136482722670700⟩,⟨2206106488130504,16708616888729492,16722606109777272,24467286565902196,13063330785092806,22851191404664792,21819508479843740,27896497496953348⟩,⟨2206106351186444,10770994739945992,9594617814800180,17086272163044328,8720440929363825,15614703417455108,15356624808669386,20504074785672548⟩,⟨6029569702,4922486488415198,5373617309763969,10296097768609464,6137867718653532,11110831374797716,11511478998847800,16484442654991982⟩]
private theorem credit : claim92 p_27_1_0_0_0 mn introIndices startCap (flat92 51355296772533120) qs92 = true := by decide +kernel
private theorem amount : price p_27_1_0_0_0 lg 51355296772533120 ≤ 99147604199140676 := by decide +kernel
theorem cert : Cert p_27_1_0_0_0 vx1 99147604199140676 := approve _ lg mn tickets _ success 51355296772533120 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_27_1_0_0_0 99147604199140676 ≤ 102926700244261745 := by decide +kernel
end p_27_1_0_0_0_v
namespace p_27_1_1_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![506676120405,88854139232,7310036190,374072240],
![0,110955457930,27850591994,328466653],
vx13,
vx0,
vx0,
![0,0,685069062,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,687981091994,136084626950,0],
![12613594104457,0,0,2243334168],
![0,5479695887,38949546781,0],
![29938890983030,545688530039,0,0],
vx7] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1758905125659,113673975260,16762258208,562668435]
  | some i => match i.val with
    | 1 => ![339162330871,51041099034,8669967116,546762948]
    | 3 => ![767455472250,58268899848,12751569893,270204070]
    | 4 => ![649613274801,55817115410,11628541543,297596490]
    | 5 => ![1614577598482,113673975260,15954821699,562668435]
    | 7 => ![1614577599855,113673975260,15954821699,562668435]
    | 9 => ![1695986357502,115040532024,16749872324,547394035]
    | 10 => ![1614577599855,113673975260,15954821699,562668435]
    | 12 => ![1725931435541,115543219988,17042321419,541775685]
    | 13 => ![1614577599855,113673975260,16578821742,562668435]
    | 15 => ![1943068398047,119740836024,20315481032,494856985]
    | 16 => ![2792293809042,129573971520,27456595592,384947035]
    | 17 => ![1614577598482,113673975260,15954821699,562668435]
    | 18 => ![1768901333472,115343660913,17461972167,544004245]
    | 23 => ![2093141006541,120536568108,19947501792,485959960]
    | 24 => ![1754885278615,114995941680,16723949467,547891705]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt185,rt482,rt213,rt160,rt161,rt1,rt4,rt4,rt3,rt1,rt1,rt1,rt1,rt3,rt0,rt1,rt0,rt0,(105340226,2570248),rt380,rt1,rt781,rt191,rt166] [rt14,rt14,rt14,rt14,rt14,rt14,rt48,rt48,rt481,rt1,rt121,rt146,rt146,rt146,rt121,rt146,rt146,rt146,rt121,rt146,rt382,rt317,rt317,rt191,rt166],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt2,rt251,rt0,rt187,rt214,rt188,rt3,rt186,rt1,rt1,rt0,rt0,rt1,rt4,rt2,rt3,rt2,rt0,rt0,(114943996,2341120),rt383,rt3,(199798600,1287218),rt318,rt319] [rt22,rt22,rt22,rt22,rt22,rt22,rt49,rt49,rt1,rt3,rt123,rt147,rt147,rt147,rt123,rt147,rt147,rt147,rt123,rt147,rt384,(118169773,2278081),(118432702,2273029),rt318,rt319],
quote90 11937 55816333041 8022729763 176189969 1482876 176189969 1482876 134217601 1990835 102907393 2633591 [rt308,rt0,rt0,rt870,rt230,rt156,rt1,rt0,rt1,rt0,rt1,rt1,rt1,rt0,rt0,rt1,rt0,rt1,rt3,(112301577,2404163),rt385,rt1,(198465965,1298263),rt320,rt321] [rt17,rt17,rt17,rt17,rt17,rt17,rt88,rt88,rt1,rt3,rt124,rt148,rt148,rt148,rt124,rt148,rt148,rt148,rt124,rt148,rt386,(117452183,2291867),(117642769,2288206),rt320,rt321],
quote90 11937 113673112260 5126234290 135210282 1975877 0 0 0 0 0 0 [rt9,rt11,rt4,rt9,rt6,rt2,rt0,rt4,rt4,rt4,rt6,rt0,rt6,rt1,rt21,rt2,rt11,rt4,rt6,rt114,rt68,rt3,rt349,rt50,rt166] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt4,rt1,rt4,rt7,rt7,rt7,rt0,rt7,rt7,rt7,rt0,rt7,rt7,rt489,rt297,rt50,rt166],
quote90 11937 113673112260 5374504535 135210282 1975877 0 0 0 0 0 0 [rt0,rt0,rt2,rt2,rt0,rt69,rt0,rt2,rt2,rt2,rt3,rt1,rt3,rt3,rt2,rt2,rt3,rt0,rt1,rt114,rt68,rt3,rt349,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt3,rt1,rt37,rt7,rt7,rt7,rt37,rt7,rt7,rt7,rt37,rt7,rt7,rt489,rt297,rt50,rt51],
quote90 11937 115039654845 4963249840 141947998 1874351 0 0 0 0 0 0 [rt0,rt4,rt1,rt0,rt1,(169190566,1544858),rt2,rt4,rt1,rt1,rt3,rt3,rt2,rt13,rt1,rt1,rt1,rt2,rt3,(123754234,2170792),(102666649,2640574),(298072893,824853),(203544984,1257806),(142710746,1862858),(143379328,1852783)] [rt164,rt164,rt164,rt164,rt164,rt164,rt568,rt568,rt3,rt3,rt346,rt126,rt126,rt126,rt346,rt126,rt126,rt126,rt346,rt126,rt126,(120562329,2232115),(120653410,2230365),(142710746,1862858),(143379328,1852783)],
quote90 11937 113673112260 5478213892 135210282 1975877 0 0 0 0 0 0 [rt4,rt4,rt1,rt1,rt0,rt9,rt0,rt1,rt0,rt4,rt1,rt4,rt0,rt1,rt2,rt0,rt0,rt2,rt1,rt114,rt68,rt2,rt349,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt2,rt2,rt37,rt7,rt7,rt7,rt37,rt7,rt7,rt7,rt37,rt7,rt7,rt489,rt297,rt50,rt51],
quote90 11937 115542319946 4760170511 144426380 1837006 0 0 0 0 0 0 [rt2,rt1,rt0,rt1,rt2,(172144597,1516403),rt2,rt3,rt0,rt1,rt1,rt0,rt3,rt4,rt2,rt0,rt4,rt3,rt0,(124442350,2157572),(103237511,2624016),rt3,(203883622,1255893),(142799892,1861515),(143440316,1851865)] [rt165,rt165,rt165,rt165,rt165,rt165,rt569,rt569,rt1,rt0,rt347,rt127,rt127,rt127,rt347,rt127,rt127,rt127,rt347,rt127,rt127,(120749198,2228525),(120854142,2226509),(142799892,1861515),(143440316,1851865)],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt0,rt11,rt2,rt6,rt11,rt118,rt11,rt6,rt0,rt0,rt1,rt2,rt1,rt4,rt1,rt4,rt4,rt4,rt0,(123351763,2178524),rt68,rt0,rt349,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt0,rt0,rt4,rt7,rt7,rt7,rt0,rt7,rt7,rt7,rt37,rt7,rt7,rt489,rt297,rt50,rt51],
quote90 11937 119739922438 4534389152 172165023 1516233 0 0 0 0 0 0 [rt9,rt9,rt9,rt9,rt1,rt0,rt1,rt4,rt2,rt1,rt0,rt2,rt6,rt2,rt2,rt2,rt4,rt4,rt6,(132143902,2022082),rt21,rt3,rt0,(143446306,1851774),(143882550,1845201)] [rt581,rt581,rt581,rt581,rt581,rt581,(78749661,3486014),(78749661,3486014),rt0,rt4,rt0,rt400,rt400,rt400,rt2,rt400,rt400,rt400,rt2,rt400,rt400,(122309679,2198545),(122309679,2198545),(143446306,1851774),(143882550,1845201)],
quote90 11937 129573046491 1321851005 232682943 1093159 0 0 0 0 0 0 [rt1,rt0,rt4,rt0,rt0,rt2,rt3,rt1,rt2,rt4,rt0,rt1,rt3,rt0,rt0,rt2,rt2,rt3,rt1,(148946525,1776183),(123566214,2174404),rt3,(215942726,1187751),(145974440,1813680),(145612133,1819139)] [rt582,rt582,rt582,rt582,rt582,rt582,(106048923,2553340),(106048923,2553340),rt13,rt13,rt1,rt401,rt401,rt401,(208364065,1230576),rt401,rt401,rt401,(208364065,1230576),rt401,rt401,(125965195,2128315),(128002301,2089177),(145974440,1813680),(145612133,1819139)],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt4,rt9,rt0,rt2,rt6,rt4,rt0,rt1,rt4,rt1,rt0,rt0,rt1,rt0,rt1,rt6,rt2,rt2,rt2,rt114,rt68,rt0,rt349,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt0,rt0,rt2,rt7,rt7,rt7,rt0,rt7,rt7,rt7,rt0,rt7,rt7,rt489,rt297,rt50,rt51],
quote90 11937 115342846461 5344263785 147982744 1787196 0 0 0 0 0 0 [rt4,rt1,rt4,rt3,rt0,rt0,rt3,rt0,rt3,rt1,rt0,rt0,rt2,rt3,rt1,rt1,rt0,rt2,rt0,(125429764,2138601),(104056671,2600872),(299197853,820897),(204369553,1253147),(142927813,1859587),(143527831,1850546)] [rt583,rt583,rt583,rt583,rt583,rt583,(73150872,3763291),(73150872,3763291),rt3,(292236684,845372),(175466014,1488876),rt402,rt402,rt402,(175466014,1488876),rt402,rt402,rt402,(175466014,1488876),rt402,rt402,(120675043,2229949),(121142182,2220975),(142927813,1859587),(143527831,1850546)],
quote90 11937 120535779910 2427840753 169046554 1546504 0 0 0 0 0 0 [rt1,rt1,rt3,rt0,rt1,(201489855,1273202),rt0,rt1,rt2,rt1,rt2,rt0,rt4,rt0,rt2,rt2,rt0,rt3,rt0,(131278069,2035129),(110237846,2453400),rt3,(208036262,1232428),(143893070,1845042),(144188197,1840595)] [rt584,rt584,rt584,rt584,rt584,rt584,(83573905,3278127),(83573905,3278127),rt3,rt3,(185889048,1402495),rt490,rt490,rt490,(185889048,1402495),rt490,rt490,rt490,(185889048,1402495),rt490,(114784955,2344915),(122605543,2192860),(123315662,2179218),(143893070,1845042),(144188197,1840595)],
quote90 11937 114995098512 1532531420 141728314 1877661 0 0 0 0 0 0 [rt3,rt3,rt3,rt0,rt0,rt2,rt0,rt1,rt1,rt0,rt2,rt1,rt2,rt2,rt0,rt2,rt0,rt0,rt0,(123693240,2171964),(103789477,2608005),(298031940,824997),(204211051,1254043),(142886087,1860216),(143499285,1850976)] [rt585,rt585,rt585,rt585,rt585,rt585,(72700314,3787901),(72700314,3787901),(291486285,848011),rt3,(175015456,1492610),rt491,rt491,rt491,(175015456,1492610),rt491,rt491,rt491,(175015456,1492610),rt491,(108070602,2505107),(120545765,2232433),(121048229,2222780),(142886087,1860216),(143499285,1850976)],
quote90 11937 113673112260 2742779795 142052965 1872770 0 0 0 0 0 0 [rt0,rt2,rt2,rt0,rt0,rt348,rt4,rt3,rt1,rt1,rt1,rt2,rt3,rt2,rt1,rt2,rt0,rt3,rt3,(123783378,2170232),(103866109,2605782),rt0,(204256510,1253786),rt871,rt872] [rt26,rt26,rt26,rt26,rt26,rt26,rt266,rt266,rt1,rt3,rt396,rt7,rt7,rt7,rt396,rt7,rt7,rt7,rt396,rt7,(108150396,2503203),rt489,(121075175,2222262),rt871,rt872]]
private theorem success : checkAll p_27_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨20226877795008704,38697873505946032,34053869465749548,46282540490885472,28886541507411944,42607227645986192,40814224176050384,48292585628823232⟩,⟨20226877320840040,35299693117663792,29629231656943816,41238195266709296,26025759271110068,38502786962781280,34563249686613644,43576425191226576⟩,⟨10911576110050280,26653898295662332,26310753407416248,33639365446692892,23877012877547992,31655593687780048,29733739298687956,36093742630190200⟩,⟨10911568300048752,25024422048904468,26310745597414720,32880782004555708,21404095486738272,30850434530754500,29733731488686428,35435418685875280⟩,⟨8352300413912294,23225312447734032,24910812110214688,31243616797608120,19410218556060712,28993775865993072,28531612490121620,33943251169915612⟩,⟨6990632375763912,23225311969277496,21599109292497676,29639955449176768,18153636470541856,28338268180916192,26126853232539808,32576832882777088⟩,⟨5989034601602338,20204051643256644,21599100998453568,28143556502656508,17052367602149714,25963001166591756,25778556943107844,31127804702905728⟩,⟨5989034272307538,20204051313961844,19647842369552364,27151118065936724,16130422856142632,25483088377019032,24267787898139864,30204613442768764⟩,⟨920150635352099,18369312628175628,17183791049586552,23404499454510184,12132068846380692,24100913493828304,22001059719188308,28767356100748896⟩,⟨920146631239071,16403205864307838,17183787045473524,22703570559701536,12132064842267664,22752307275918360,22001055715075280,28004952504347352⟩,⟨920145061658251,16403204294727018,17183785475892704,22703568990120716,12132063272686844,22752305706337540,22001054145494460,28004950934766536⟩,⟨332698243252815,14486245819626132,17183777191552712,22020158937352492,12058500483972104,21437410263545560,22001045861154468,27261603047945236⟩,⟨332694495942643,14486242072315960,14375260286192558,20764503003754596,11189918792904948,20922505446315428,19901825963465408,25881537725495820⟩,⟨332694261847803,8378345704425240,8758233735997749,14365767213378574,6847028840025184,13639268972934912,13353531211086928,18247371689276080⟩,⟨4755235202,4710705301869120,4447996398427449,9158696945061366,5109872843718295,9867775909465940,9557864486910542,14315767552658186⟩]
private theorem credit : claim92 p_27_1_1_0_0 mn introIndices startCap (flat92 49488631483491416) qs92 = true := by decide +kernel
private theorem amount : price p_27_1_1_0_0 lg 49488631483491416 ≤ 97222391600483738 := by decide +kernel
theorem cert : Cert p_27_1_1_0_0 vx1 97222391600483738 := approve _ lg mn tickets _ success 49488631483491416 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_27_1_1_0_0 97222391600483738 ≤ 100819676385749439 := by decide +kernel
end p_27_1_1_0_0_v
namespace p_27_24_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![506676120405,88854139232,7048185925,374072240],
![0,0,25517453172,0],
vx10,
vx8,
![0,0,0,501385489],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,4036035006,135310324666,2198293409],
![10614970676703,650443744380,0,0],
![0,9789974122,4848068461,0],
![30506618134902,462108550702,26114683367,0],
![22856032845581,137894817443,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1938076839775,114304913478,18469751700,464365728]
  | some i => match i.val with
    | 1 => ![339162336711,51041099034,8669967065,546762948]
    | 3 => vx29
    | 4 => vx15
    | 5 => vx4
    | 7 => vx4
    | 9 => vx30
    | 10 => vx4
    | 12 => ![1723706384658,115038453449,17230575270,526049906]
    | 13 => ![1614577633188,113673907249,16578821691,562667710]
    | 15 => ![1832255030541,117732385500,20768801491,493617060]
    | 16 => ![2541519526722,125917787588,24220517369,353881423]
    | 17 => vx4
    | 18 => vx11
    | 23 => vx31
    | 24 => ![1683267571446,113766576424,16041438190,539405958]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt185,rt482,rt213,rt160,rt161,rt2,rt0,rt0,rt3,rt1,rt3,rt0,rt3,rt13,rt0,rt2,rt1,rt0,rt403,rt404,rt3,rt381,rt162,rt163] [rt14,rt14,rt14,rt14,rt14,rt14,rt48,rt48,rt192,rt192,rt128,rt27,rt27,rt27,rt128,rt27,rt27,rt27,rt128,rt27,rt27,rt122,rt122,rt162,rt163],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt0,rt251,rt1,rt187,rt214,rt188,rt3,rt186,rt0,rt0,rt2,rt1,rt0,rt1,rt1,rt13,rt2,rt0,rt4,rt405,rt406,rt1,rt561,rt259,rt260] [rt22,rt22,rt22,rt22,rt22,rt22,rt49,rt49,rt1,rt1,rt129,rt43,rt43,rt43,rt129,rt43,rt43,rt43,rt129,rt43,rt407,rt344,rt562,rt259,rt260],
quote90 11937 55816333041 8022729763 176189969 1482876 176189969 1482876 134217601 1990835 102907393 2633591 [rt308,rt0,rt0,rt0,rt230,rt156,rt1,rt253,rt1,rt0,rt1,rt2,rt3,rt2,rt1,rt0,rt0,rt3,rt1,rt408,rt409,rt1,rt563,rt261,rt262] [rt17,rt17,rt17,rt17,rt17,rt17,rt88,rt88,rt193,rt193,rt130,rt28,rt28,rt28,rt130,rt28,rt28,rt28,rt130,rt28,rt28,rt345,rt564,rt261,rt262],
quote90 11937 113673112260 5126234290 135210282 1975877 0 0 0 0 0 0 [rt9,rt6,rt6,rt4,rt9,rt69,rt0,rt6,rt9,rt0,rt9,rt0,rt11,rt0,rt2,rt4,rt9,rt4,rt9,rt89,rt64,(270340159,922359),rt109,rt38,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt4,rt0,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt142,rt93,rt38,rt39],
quote90 11937 113673112260 5374504535 135210282 1975877 0 0 0 0 0 0 [rt0,rt1,rt2,rt0,rt1,rt69,rt1,rt1,rt1,rt1,rt586,rt3,rt0,rt3,rt0,rt4,rt1,rt2,rt0,rt89,rt64,rt3,rt109,rt38,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt1,rt1,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt142,rt93,rt38,rt39],
quote90 11937 114675099434 4976544043 143149302 1856250 0 0 0 0 0 0 [rt2,rt0,rt2,rt0,rt1,rt492,rt0,rt1,rt0,rt3,rt3,rt3,rt2,rt3,rt1,rt2,rt3,rt2,rt3,rt410,rt411,rt1,(167883177,1559798),rt587,rt588] [rt52,rt52,rt52,rt52,rt52,rt52,rt194,rt194,rt1,rt298,rt131,rt29,rt29,rt29,rt131,rt29,rt29,rt29,rt131,rt29,rt29,(118062277,2280146),(119052219,2261127),rt587,rt588],
quote90 11937 113673112260 5478213892 135210282 1975877 0 0 0 0 0 0 [rt6,rt0,rt0,rt2,rt4,rt6,rt2,rt0,rt1,rt4,rt0,rt2,rt1,rt3,rt2,rt0,rt2,rt1,rt0,rt89,rt64,rt2,rt109,rt38,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt0,rt0,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt142,rt93,rt38,rt39],
quote90 11937 115037632142 4779350576 146021749 1812967 0 0 0 0 0 0 [rt2,rt4,rt0,rt0,rt0,(174046148,1500643),rt2,rt3,rt0,rt2,(256681477,970382),rt0,rt3,rt2,rt2,rt1,rt1,rt1,rt2,rt412,rt413,rt3,(168211059,1556051),rt589,rt590] [rt53,rt53,rt53,rt53,rt53,rt53,rt195,rt195,rt4,rt2,rt132,rt30,rt30,rt30,rt132,rt30,rt30,rt30,rt132,rt30,rt30,(118278858,2275985),(119284732,2256660),rt589,rt590],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt0,rt6,rt9,rt6,rt6,rt2,rt4,rt6,rt6,rt2,rt4,rt2,rt1,rt6,rt1,rt4,rt4,rt1,rt4,rt414,rt64,rt0,rt109,rt38,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt1,rt0,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt826,rt93,rt38,rt39],
quote90 11937 117731571261 4611783797 176006721 1484395 0 0 0 0 0 0 [rt6,rt4,rt6,rt6,rt0,rt0,rt0,rt2,rt2,rt1,rt6,rt0,rt6,rt1,rt6,rt0,rt11,rt9,rt4,rt782,rt783,rt1,(169438594,1542024),rt873,rt874] [rt101,rt101,rt101,rt101,rt101,rt101,rt322,rt322,rt2,rt1,rt254,rt65,rt65,rt65,rt254,rt65,rt65,rt65,rt254,rt65,rt65,rt875,rt875,rt873,rt874],
quote90 11937 125916890574 1539923653 202924386 1261313 0 0 0 0 0 0 [rt3,rt3,rt1,rt0,rt2,rt2,rt1,rt1,rt0,rt0,rt4,rt2,rt1,rt0,rt2,rt0,rt0,rt3,rt1,rt784,rt785,rt3,(177459409,1472356),rt876,rt877] [rt102,rt102,rt102,rt102,rt102,rt102,rt323,rt323,rt1,rt3,rt222,rt78,rt78,rt78,rt222,rt78,rt78,rt78,rt222,rt78,rt786,(122745274,2190176),(125843082,2130661),rt876,rt877],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt1,rt21,rt2,rt2,rt4,rt69,rt0,rt4,rt4,rt0,rt0,rt0,rt2,rt0,rt2,rt4,rt1,rt1,rt2,rt89,rt64,rt0,rt109,rt38,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt2,rt0,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt142,rt93,rt38,rt39],
quote90 11937 115314591940 5345201830 148216178 1784528 0 0 0 0 0 0 [rt0,rt0,rt2,(264992633,941161),rt6,rt2,rt3,rt0,rt3,rt1,rt2,rt0,rt4,rt3,rt3,rt3,rt0,rt1,rt0,rt787,rt788,rt1,(168461546,1553189),rt878,rt879] [rt103,rt103,rt103,rt103,rt103,rt103,rt324,rt324,rt789,rt789,rt223,rt66,rt66,rt66,rt223,rt66,rt66,rt66,rt223,rt66,rt66,(118444316,2272806),(119462362,2253248),rt878,rt879],
quote90 11937 115434090002 2709030138 149162994 1773709 0 0 0 0 0 0 [rt1,rt0,rt3,rt1,rt1,rt4,rt0,rt3,rt2,rt2,rt2,rt0,rt1,rt3,rt2,rt2,rt0,rt3,rt0,rt790,rt791,rt3,(169604684,1540126),rt880,rt881] [rt104,rt104,rt104,rt104,rt104,rt104,rt325,rt325,rt415,rt415,rt224,rt79,rt79,rt79,rt224,rt79,rt79,rt79,rt224,rt79,rt792,(118515705,2271435),(120273003,2237673),rt880,rt881],
quote90 11937 113765754995 1612624606 135944316 1964816 0 0 0 0 0 0 [rt3,rt3,rt1,rt220,rt221,rt252,rt4,rt1,rt0,rt1,rt0,rt2,rt4,rt1,rt0,rt2,rt0,rt1,rt4,rt793,rt794,rt3,rt839,rt387,rt388] [rt19,rt19,rt19,rt19,rt19,rt19,rt155,rt155,rt795,rt795,rt225,rt80,rt80,rt80,rt225,rt80,rt80,rt80,rt225,rt80,rt796,rt777,rt840,rt387,rt388],
quote90 11937 114304050354 4306502804 156523249 1689605 0 0 0 0 0 0 [rt1,rt0,rt0,rt0,rt0,rt389,rt4,rt1,rt2,rt1,rt1,rt1,rt1,rt2,rt0,rt4,rt0,rt3,rt13,(120083226,2241319),(85289907,3208097),rt3,(170635296,1528911),rt841,rt842] [rt34,rt34,rt34,rt34,rt34,rt34,rt315,rt315,(239531394,1054461),(239531394,1054461),rt350,rt149,rt149,rt149,rt350,rt149,rt149,rt149,rt350,rt149,(106305359,2547222),(119070664,2260773),(121003849,2223632),rt841,rt842]]
private theorem success : checkAll p_27_24_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23768355935466136,42239351646403472,37595347606206976,49824018631342912,32428019647869380,46148705786443632,44355702316507824,51834063769280672⟩,⟨23768355636857476,38841171433681232,33170709972961252,44779673582726736,29567237587127508,42044265278798720,38104728002631080,47117903507244016⟩,⟨14453054415219480,30195376600831524,29852231712585448,37180843751862056,27418491182717192,35197071992949252,33275217603857160,39635220935359400⟩,⟨14453052777175576,28565906526031288,29852230074541544,36422266481682504,24945579963865104,34391919007881324,33275215965813256,38976903163002112⟩,⟨11893791429891060,26766803463712796,28452303126193452,34785107813586852,22951709572039476,32535266881971836,32073103506100388,37484742185894368⟩,⟨10532123071103966,26766802664617392,25140599987837592,33181446144516660,21695127165881776,31879758876256108,29668343927879728,36118323578117008⟩,⟨9530531865134698,23745548906789004,25140598261985924,31685053766188840,20593864865682076,29504498430124120,29320054206640204,34669301966438084⟩,⟨9530531614876390,23745548656530696,23189339712121212,30692615408505552,19671920198711484,29024585719587880,27809285240708720,33746110785337584⟩,⟨4461655657994527,22360308044018232,21238079493014288,29513682910206700,15673573869023120,27683936778577420,25542564741830768,32308861123391340⟩,⟨4461654829281039,20343557650682356,21238078664300800,28581219724626464,15673573040309632,26330655622026828,25542563913117280,31546460702389336⟩,⟨4461654673955271,20343557495356588,21238078508975032,28581219569300696,15673572884983864,26330655466701060,25542563757791512,31546460547063568⟩,⟨3874214384823779,18377224914783700,21238076753908972,27672067016289548,15600016625543066,25011205391993824,25542562002725452,30803119189516204⟩,⟨3874213941637579,18377224471597500,18344099249208576,26122926222852380,14731438238599882,24519798987532800,23474998706739696,29562623961022656⟩,⟨3874213535080555,11737937157895962,12556144719623154,18738628649245408,10388548113257936,17283105967602234,17009002355605308,22163671733322256⟩,⟨6866343716,5116567370643203,6085699471828079,11202259976127566,6891656270290234,12060227595343128,12977348875774594,18145920200827488⟩]
private theorem credit : claim92 p_27_24_0_0_0 mn introIndices startCap (flat92 53030109678148112) qs92 = true := by decide +kernel
private theorem amount : price p_27_24_0_0_0 lg 53030109678148112 ≤ 97647158215964288 := by decide +kernel
theorem cert : Cert p_27_24_0_0_0 vx1 97647158215964288 := approve _ lg mn tickets _ success 53030109678148112 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_27_24_0_0_0 97647158215964288 ≤ 101575241448235301 := by decide +kernel
end p_27_24_0_0_0_v
namespace p_27_24_16_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![506676120405,88854139232,23378182667,374072240],
vx0,
![2029214453868,0,788672576,501385489],
vx32,
vx0,
vx8,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,566895958603,2570578195,2382261723],
![6718920665985,0,123841023475,0],
![0,26576514516,31267297669,0],
![32558022747450,530190803242,0,0],
![23136688578751,140609845291,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1938076843434,114304840931,18469751700,464364814]
  | some i => match i.val with
    | 1 => ![339162344842,51041099034,8669967065,546762948]
    | 3 => ![767455439773,58268899848,12751569894,270204070]
    | 4 => vx15
    | 5 => ![1614577609224,113673907249,15954821700,562667710]
    | 7 => ![1614577597137,113673907249,15954821700,562667710]
    | 9 => vx30
    | 10 => ![1614577596054,113673907249,15954821700,562667710]
    | 12 => ![1723706352375,115038453449,17230575270,526049906]
    | 13 => ![1614577596054,113673907249,16578821691,562667710]
    | 15 => ![1832254967202,119137545599,20768801491,493617060]
    | 16 => ![2541519526722,127225490075,24220517322,349400392]
    | 17 => ![1614577596054,113673907249,15954821700,562667710]
    | 18 => vx11
    | 23 => vx31
    | 24 => ![1683267582174,113766783181,16041438190,539405958]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt2,rt185,rt0,rt213,rt160,rt161,rt4,rt258,rt0,rt13,rt0,rt3,rt2,rt3,rt3,rt1,rt1,rt1,rt2,rt403,rt404,(186590850,1396678),(115248779,2334199),rt125,rt100] [rt14,rt14,rt14,rt14,rt14,rt14,rt48,rt48,rt192,rt192,rt128,rt27,rt27,rt27,rt128,rt27,rt27,rt27,rt128,rt27,rt27,rt591,rt591,rt125,rt100],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt2,rt251,rt1,rt187,rt214,rt188,rt3,(224590711,1138885),rt1,rt0,rt1,rt0,rt4,rt2,rt0,rt1,rt1,rt0,rt0,rt405,rt406,(194432461,1331690),(120092189,2241147),rt189,rt190] [rt22,rt22,rt22,rt22,rt22,rt22,rt49,rt49,rt299,rt299,rt129,rt43,rt43,rt43,rt129,rt43,rt43,rt43,rt129,rt43,rt407,(109893077,2461626),(111793752,2416279),rt189,rt190],
quote90 11937 55816333041 8022729763 176189969 1482876 176189969 1482876 134217601 1990835 102907393 2633591 [rt308,rt0,rt2,rt2,rt230,rt156,rt1,rt253,rt4,rt4,rt592,rt0,rt3,rt0,rt0,rt1,rt2,rt1,rt1,rt408,rt409,(192274889,1349572),(118759554,2266750),rt264,rt265] [rt17,rt17,rt17,rt17,rt17,rt17,rt88,rt88,rt193,rt193,rt130,rt28,rt28,rt28,rt130,rt28,rt28,rt28,rt130,rt28,rt28,(109175487,2478746),(110553203,2445876),rt264,rt265],
quote90 11937 113673112260 5126234290 135210282 1975877 0 0 0 0 0 0 [rt6,rt4,rt9,rt9,rt2,rt69,rt0,rt2,rt4,rt2,rt6,rt0,rt6,rt0,rt4,rt2,rt2,rt9,rt4,rt89,rt64,(199007448,1293775),rt326,rt4,rt100] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt1,rt1,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt327,rt328,rt4,rt100],
quote90 11937 113673112260 5374504535 135210282 1975877 0 0 0 0 0 0 [rt1,rt0,rt0,rt0,rt2,rt69,rt0,rt0,rt1,rt2,rt586,rt3,rt1,rt3,rt1,rt0,rt1,rt1,rt1,rt89,rt64,rt0,rt326,rt42,rt40] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt267,rt267,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt327,rt328,rt42,rt40],
quote90 11937 114675099434 4976544043 143149302 1856250 0 0 0 0 0 0 [rt0,rt2,rt3,rt0,rt1,rt492,rt0,rt2,rt2,rt3,rt3,rt3,rt2,rt13,rt3,rt0,rt3,rt0,rt3,rt410,rt411,rt0,(123824169,2169448),rt882,rt883] [rt52,rt52,rt52,rt52,rt52,rt52,rt194,rt194,rt298,rt298,rt131,rt29,rt29,rt29,rt131,rt29,rt29,rt29,rt131,rt29,rt29,(112376211,2402383),(115267850,2333833),rt882,rt883],
quote90 11937 113673112260 5478213892 135210282 1975877 0 0 0 0 0 0 [rt4,rt0,rt2,rt0,rt0,rt11,rt1,rt0,rt1,rt21,rt2,rt9,rt2,rt2,rt1,rt0,rt1,rt0,rt2,rt89,rt64,rt0,rt326,rt42,rt40] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt0,rt2,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt327,rt328,rt42,rt40],
quote90 11937 115037632142 4779350576 146021749 1812967 0 0 0 0 0 0 [rt2,rt0,rt1,rt0,rt0,rt2,rt1,rt3,rt2,rt1,rt3,rt0,rt1,rt2,rt0,rt0,rt1,rt3,rt1,rt412,rt413,(201005484,1277216),(124152050,2163149),rt884,rt885] [rt53,rt53,rt53,rt53,rt53,rt53,rt195,rt195,rt0,rt2,rt132,rt30,rt30,rt30,rt132,rt30,rt30,rt30,rt132,rt30,rt30,(112592792,2397216),(115573074,2327969),rt884,rt885],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt0,rt11,rt4,rt4,rt4,rt118,rt4,rt6,rt2,rt2,rt1,rt4,rt2,rt4,rt0,rt4,rt6,rt2,rt0,rt414,rt64,rt2,rt326,rt42,rt40] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt2,rt1,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt8,rt18,rt8,rt8,(112176336,2407151),rt328,rt42,rt40],
quote90 11937 119136707503 4557634890 176006721 1484395 0 0 0 0 0 0 [rt11,rt4,rt9,rt2,rt2,rt1,rt1,rt6,rt1,rt2,rt4,rt0,rt4,rt0,rt6,rt2,rt2,rt9,rt4,rt782,rt783,(202992896,1260926),(125379585,2139565),(129930900,2055428),rt100] [rt101,rt101,rt101,rt101,rt101,rt101,rt322,rt322,rt0,rt0,rt4,rt65,rt65,rt65,rt254,rt65,rt65,rt65,rt254,rt65,rt65,(114853639,2343276),(116715786,2306015),(129930900,2055428),rt100],
quote90 11937 127224615906 1461923936 205258549 1248124 0 0 0 0 0 0 [rt1,rt0,rt2,rt1,rt0,rt0,rt0,rt1,rt0,rt2,rt0,rt2,rt1,rt1,rt0,rt0,rt1,rt1,rt1,rt784,rt785,(215978811,1187548),(133400401,2003149),(132042372,2023612),(137456296,1942034)] [rt102,rt102,rt102,rt102,rt102,rt102,rt323,rt323,rt3,rt3,rt222,rt78,rt78,rt78,rt222,rt78,rt78,rt78,rt222,rt78,rt786,(117059208,2299417),(124182359,2162567),(132042372,2023612),(137456296,1942034)],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt2,rt4,rt1,rt21,rt4,rt69,rt0,rt0,rt11,rt0,rt0,rt0,rt3,rt0,rt0,rt2,rt0,rt1,rt0,rt89,rt64,rt0,rt326,rt42,rt40] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt1,rt2,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt327,rt328,rt42,rt40],
quote90 11937 115314591940 5345201830 148216178 1784528 0 0 0 0 0 0 [rt0,rt2,rt1,rt1,rt0,rt0,rt3,rt0,rt3,rt3,rt1,rt0,rt0,rt3,rt1,rt1,rt4,rt1,rt0,rt787,rt788,(201411030,1273855),(124402538,2158336),(129673693,2059304),(135835801,1966452)] [rt103,rt103,rt103,rt103,rt103,rt103,rt324,rt324,rt1,rt1,rt223,rt66,rt66,rt66,rt223,rt66,rt66,rt66,rt223,rt66,rt66,(112758250,2393268),(115806253,2323489),(129673693,2059304),(135835801,1966452)],
quote90 11937 115434090002 2709030138 149162994 1773709 0 0 0 0 0 0 [rt3,rt2,rt1,rt4,rt1,(177790258,1469614),rt0,rt3,rt1,rt0,rt0,rt0,rt0,rt4,rt1,rt0,rt1,rt3,rt1,rt790,rt791,(203261800,1259406),(125545675,2136374),(129974623,2054770),(136041678,1963349)] [rt104,rt104,rt104,rt104,rt104,rt104,rt325,rt325,rt415,rt415,rt224,rt79,rt79,rt79,rt224,rt79,rt79,rt79,rt224,rt79,rt792,(112829639,2391565),(116870399,2303045),(129974623,2054770),(136041678,1963349)],
quote90 11937 113765754995 1612624606 135944316 1964816 0 0 0 0 0 0 [rt3,rt1,rt1,rt220,rt221,rt252,rt3,rt2,rt1,rt1,rt0,rt1,rt0,rt0,rt4,rt0,rt1,rt1,rt0,rt793,rt794,(200265091,1283352),(123694743,2171935),rt390,rt391] [rt19,rt19,rt19,rt19,rt19,rt19,rt155,rt155,rt1,rt795,rt225,rt80,rt80,rt80,rt225,rt80,rt80,rt80,rt225,rt80,rt796,(111832960,2415344),(115147367,2336268),rt390,rt391],
quote90 11937 114304050354 4306502804 156523249 1689605 0 0 0 0 0 0 [rt3,rt1,rt0,rt2,rt2,rt389,rt0,rt3,rt0,rt2,rt3,rt2,rt13,rt1,rt0,rt0,rt0,rt3,rt3,(120083226,2241319),(85289907,3208097),rt1,(126576288,2116574),rt857,rt858] [rt34,rt34,rt34,rt34,rt34,rt34,rt315,rt315,rt1,(239531394,1054461),rt350,rt149,rt149,rt149,rt350,rt149,rt149,rt149,rt350,rt149,(106305359,2547222),(113384598,2378324),(117829796,2284613),rt857,rt858]]
private theorem success : checkAll p_27_24_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23768348511550340,42239344222487672,37595340182291184,49824011207427104,32428012223953580,46148698362527840,44355694892592024,51834056345364880⟩,⟨23768348222554972,38841164019378728,33170702558658744,44779666168424232,29567230172825000,42044257864496200,38104720588328576,47117896092941512⟩,⟨21667098535312036,29362435643418860,29852224298282940,37180836337559552,27418483768414684,35197064578646756,33275210189554652,39635213521056920⟩,⟨14453045515284136,28565899264139852,29852222812650076,36422259219791040,24945572701973636,34391911745989868,33275208703921788,38976895901110664⟩,⟨11893784419166930,26766796452988668,28452296115469300,34785100802862700,22951702561315348,32535259871247692,32073096495376236,37484735175170240⟩,⟨10532116060379576,26766795653893248,25140592977113400,33181439133792468,21695120155157604,31879751865531924,29668336917155540,36118316567392824⟩,⟨9530525099383512,23745542141037812,25140591496234724,31685047000437648,20593858099930876,29504491664372928,29320047440889012,34669295200686892⟩,⟨9530524945586808,23745541987241108,23189333042831616,30692608739215964,19671913529421892,29024579050298296,27809278571419124,33746104116048024⟩,⟨4461649238134046,22360301624157728,21238073073153776,29513676490346184,15673567449162640,27683930358716916,25542558321970256,32308854703530844⟩,⟨4461648616349070,20343551437750368,21238072451368800,28581213511694460,15673566827377664,26330649409094840,25542557700185280,31546454489457352⟩,⟨4461648465914030,20343551287315328,21238072300933760,28581213361259420,15673566676942624,26330649258659800,25542557549750240,31546454339022312⟩,⟨3874208445706950,18377218975666868,21238070814792128,27672061077172708,15600010686426238,25011199452876992,25542556063608608,30803113250399372⟩,⟨3874208002520750,18377218532480668,18344093310091732,26122920283735540,14731432299483054,24519793048415968,23474992767622852,29562618021905820⟩,⟨1308867683927973,12439391350976260,12556138780506290,18738622710128576,10388542174141084,17283100028485378,17008996416488448,22163665794205388⟩,⟨922721092,5116561427020579,6085693528205455,11202254032504942,6891650326667610,12060221651720504,12977342932151970,18145914257204864⟩]
private theorem credit : claim92 p_27_24_16_0_0 mn introIndices startCap (flat92 53030102401200144) qs92 = true := by decide +kernel
private theorem amount : price p_27_24_16_0_0 lg 53030102401200144 ≤ 97028651784902520 := by decide +kernel
theorem cert : Cert p_27_24_16_0_0 vx1 97028651784902520 := approve _ lg mn tickets _ success 53030102401200144 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_27_24_16_0_0 97028651784902520 ≤ 100956735017173533 := by decide +kernel
end p_27_24_16_0_0_v
namespace p_27_24_24_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![409386999323,95561422595,23057901220,465960022],
![0,0,0,537292140],
vx12,
vx33,
vx16,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,83275991613,9299734178,2674830004],
![6385792909613,482111158947,103047779926,0],
![0,10374616096,6603863395,0],
![33804119729130,581687165948,40852599128,0],
![23136688578751,140565985903,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1938076874104,114304891404,18469751700,464365710]
  | some i => match i.val with
    | 1 => vx17
    | 3 => ![767455443631,58268899848,12751569678,289861945]
    | 4 => vx34
    | 5 => vx18
    | 7 => ![1614577740874,113673959310,15573434423,562668055]
    | 9 => ![1671672699484,120658672043,19663630967,543235628]
    | 10 => vx18
    | 12 => ![1691322506968,121161874489,19965861782,536745570]
    | 13 => ![1614577740874,113673959310,16578821648,562668055]
    | 15 => ![1832263337757,121641656450,20254037623,493614746]
    | 16 => ![2536480199800,128004617156,23665302373,357766570]
    | 17 => ![1614577740874,113673959310,15954821773,562668055]
    | 18 => ![1739618968623,117294141069,17642785247,520794278]
    | 23 => ![1841654756728,117141092573,17550856793,491019225]
    | 24 => ![1683267640864,115008858605,16041437768,539405958]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt593,rt0,rt2,rt416,rt351,rt2,rt0,rt2,rt1,rt0,rt1,rt0,rt1,rt3,rt1,rt0,rt0,rt0,rt295,rt296,rt797,rt798,rt125,rt100] [rt44,rt44,rt44,rt44,rt44,rt44,rt48,rt48,rt167,rt167,rt86,rt20,rt20,rt20,rt86,rt20,rt20,rt20,rt86,rt20,rt20,rt329,rt329,rt125,rt100],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt0,rt594,rt0,rt1,rt352,rt353,rt3,rt186,rt0,rt0,rt2,rt0,rt0,rt1,rt2,rt3,rt0,rt0,rt0,rt354,rt355,rt0,(106000533,2554495),rt189,rt190] [rt45,rt45,rt45,rt45,rt45,rt45,rt49,rt49,rt168,rt168,rt115,rt32,rt32,rt32,rt115,rt32,rt32,rt32,rt115,rt32,rt356,rt595,rt595,rt189,rt190],
quote90 11937 54816855342 8044308052 168390311 1554003 168390311 1554003 123057078 2184186 98351840 2765732 [rt417,rt2,rt1,rt2,rt2,rt357,rt2,rt493,rt1,rt0,rt1,rt0,rt13,rt0,rt4,rt2,rt4,rt1,rt4,rt358,rt418,(168471127,1553079),(104057040,2600863),rt596,rt597] [rt46,rt46,rt46,rt46,rt46,rt46,rt169,rt169,rt170,rt170,rt116,rt33,rt33,rt33,rt116,rt33,rt33,rt33,rt116,rt33,rt359,rt598,rt598,rt596,rt597],
quote90 11937 113673112260 5126234290 130396771 2048409 0 0 0 0 0 0 [rt2,rt9,rt9,rt2,rt9,rt360,rt2,rt4,rt4,rt0,rt4,rt2,rt21,rt1,rt4,rt9,rt9,rt6,rt6,rt171,rt55,rt494,rt226,rt105,rt106] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt25,rt25,rt16,rt10,rt10,rt10,rt16,rt10,rt10,rt10,rt16,rt10,rt56,rt110,rt110,rt105,rt106],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt1,rt1,rt4,rt0,rt0,rt4,rt0,rt0,rt0,rt0,rt1,rt3,rt0,rt1,rt0,rt1,rt1,rt4,rt2,rt361,rt55,rt494,rt226,rt105,rt106] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt25,rt25,rt16,rt10,rt10,rt10,rt16,rt10,rt10,rt10,rt16,rt10,rt56,rt110,rt110,rt105,rt106],
quote90 11937 120657888722 4758370303 166640868 1573993 0 0 0 0 0 0 [rt2,rt0,rt1,rt1,rt2,rt419,rt0,rt0,rt2,rt1,rt1,rt13,rt2,rt13,rt1,rt0,rt3,rt4,rt3,rt420,rt421,(175456766,1488953),(108371755,2497922),rt886,rt887] [rt54,rt54,rt54,rt54,rt54,rt54,rt196,rt196,rt227,rt227,rt133,rt31,rt31,rt31,rt133,rt31,rt31,rt31,rt133,rt31,rt31,rt888,rt888,rt886,rt887],
quote90 11937 113673112260 5478213892 130396771 2048409 0 0 0 0 0 0 [rt9,rt1,rt0,rt1,rt2,rt11,rt2,rt1,rt0,rt4,rt0,rt9,rt2,rt0,rt1,rt0,rt0,rt4,rt1,rt171,rt55,rt0,rt226,rt105,rt106] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt2,rt2,rt16,rt10,rt10,rt10,rt16,rt10,rt10,rt10,rt16,rt10,rt56,rt110,rt110,rt105,rt106],
quote90 11937 121161079323 4546636189 169202148 1544726 0 0 0 0 0 0 [rt1,rt2,rt0,rt1,rt0,rt0,rt1,rt3,rt0,rt1,rt3,rt0,rt1,rt0,rt0,rt2,rt0,rt13,rt0,rt362,rt363,(175816536,1485971),(108593969,2492620),rt599,rt600] [rt47,rt47,rt47,rt47,rt47,rt47,rt172,rt172,rt0,rt0,rt117,rt24,rt24,rt24,rt117,rt24,rt24,rt24,rt117,rt24,rt24,rt601,rt601,rt599,rt600],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt1,rt6,rt21,rt6,rt6,rt4,rt6,rt9,rt9,rt2,rt0,rt6,rt0,rt4,rt2,rt4,rt6,rt0,rt0,rt364,rt55,rt0,rt226,rt105,rt106] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt25,rt25,rt16,rt10,rt10,rt10,rt16,rt10,rt10,rt10,rt16,rt10,rt56,rt110,rt110,rt105,rt106],
quote90 11937 121640868911 4461133498 171644316 1520549 0 0 0 0 0 0 [rt9,rt9,rt9,rt9,rt0,rt2,rt2,rt4,rt4,rt4,rt2,rt1,rt6,rt1,rt9,rt3,rt9,rt21,rt4,rt602,rt603,rt0,(110187818,2454594),rt889,rt890] [rt70,rt70,rt70,rt70,rt70,rt70,rt268,rt268,rt0,rt2,rt173,rt57,rt57,rt57,rt173,rt57,rt57,rt57,rt173,rt57,rt604,rt891,rt891,rt889,rt890],
quote90 11937 128003768127 1415451140 200553333 1280963 0 0 0 0 0 0 [rt3,rt1,rt1,rt2,rt2,(239043389,1057219),rt1,rt1,rt1,rt0,rt0,rt2,rt3,rt0,rt2,rt0,rt2,rt0,rt2,(125126319,2144431),(77438469,3548250),(191290513,1357730),(118151549,2278431),(131737741,2028202),(137247888,1945174)] [rt174,rt174,rt174,rt174,rt174,rt174,rt11,rt11,rt605,rt605,rt365,rt150,rt150,rt150,rt365,rt150,rt150,rt150,rt365,rt150,(126988632,2108652),(105767490,2560055),(109987212,2459380),(131737741,2028202),(137247888,1945174)],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt0,rt0,rt0,rt6,rt2,rt69,rt2,rt0,rt6,rt4,rt2,rt0,rt0,rt0,rt0,rt6,rt2,rt2,rt0,rt366,rt55,rt0,rt226,rt105,rt106] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt25,rt2,rt16,rt10,rt10,rt10,rt16,rt10,rt10,rt10,rt16,rt10,rt56,rt110,rt110,rt105,rt106],
quote90 11937 117293341802 5279507665 149515057 1769686 0 0 0 0 0 0 [rt4,rt0,rt0,rt3,(241681944,1042309),rt2,rt1,rt2,rt3,rt13,rt1,rt0,rt4,rt3,rt3,rt1,rt0,rt0,rt1,rt892,rt893,(176700792,1478643),(109140134,2479590),rt894,rt895] [rt134,rt134,rt134,rt134,rt134,rt134,rt422,rt422,rt423,rt423,rt269,rt112,rt112,rt112,rt269,rt112,rt112,rt112,rt269,rt112,rt896,rt897,rt897,rt894,rt895],
quote90 11937 117140287542 2614989801 148735999 1778589 0 0 0 0 0 0 [rt3,rt0,rt3,rt2,rt4,rt0,rt2,rt3,rt0,rt0,rt1,rt1,rt2,rt2,rt2,rt0,rt2,rt2,rt0,rt606,rt607,(178568967,1463160),(110294022,2452060),rt898,rt899] [rt71,rt71,rt71,rt71,rt71,rt71,rt270,rt270,rt300,rt0,rt175,rt58,rt58,rt58,rt175,rt58,rt58,rt58,rt175,rt58,rt608,(101860497,2663958),(102672644,2640401),rt898,rt899],
quote90 11937 115008066778 1531686522 135944316 1964816 0 0 0 0 0 0 [rt3,rt1,rt1,rt220,rt1,rt2,rt4,rt0,rt2,rt2,rt0,rt0,rt0,rt1,rt2,rt2,rt0,rt0,rt0,rt609,rt610,(175669058,1487193),(108502879,2494793),rt900,rt901] [rt19,rt19,rt19,rt19,rt19,rt19,rt271,rt271,rt301,rt301,rt176,rt59,rt59,rt59,rt176,rt59,rt59,rt59,rt176,rt59,rt611,(100896012,2691934),(101005270,2688765),rt900,rt901],
quote90 11937 114304050354 4306502804 156523249 1689605 0 0 0 0 0 0 [rt3,rt1,rt4,rt1,rt1,rt389,rt0,rt1,rt0,rt0,rt1,rt0,rt3,rt2,rt2,rt0,rt0,rt3,rt1,(112901495,2389850),(66030749,4181535),(180334357,1448529),(111384424,2426045),(129956302,2055046),(136029144,1963538)] [rt34,rt34,rt34,rt34,rt34,rt34,rt612,rt612,rt799,rt799,rt367,rt151,rt151,rt151,rt367,rt151,rt151,rt151,rt367,rt151,(108281512,2500075),(102447650,2646927),(103687699,2610957),(129956302,2055046),(136029144,1963538)]]
private theorem success : checkAll p_27_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23748278106298388,42219273817235728,37575269777039248,49803940802175168,32407941818701636,46128627957275888,44335624487340080,51813985940112928⟩,⟨23748277867696980,38821093664520736,33150632203800760,44759595813566256,29547159817967012,42024187509638224,38084650233470592,47097825738083520⟩,⟨21752628446846260,29342420853012160,29832153844434296,37160765883710904,27536880383484736,35176994124798096,33255139735706008,39615143067208240⟩,⟨14623902152499828,28556803945328620,29832147027915296,36402183435056256,24925496917238856,34386168517511576,33255132919187008,38956820116375856⟩,⟨12009956869645818,26755564940999840,28449572003438852,34768098346696344,22939399350934844,32529867413647644,32053014890441204,37465988947265632⟩,⟨10557999956039806,26755564351954004,25161648387634412,33165591076511208,21697416661742528,31873696089073652,29654309056464584,36102267122520608⟩,⟨9722856834318372,23741212220274284,25161641199588924,31676060921701652,20587260713527260,29499998161249268,29308712586201392,34654131098067960⟩,⟨9722856649779860,23741212035735772,23231792969391592,30684204649484720,19681893539054672,29020099148296176,27802969421896360,33732725992515244⟩,⟨4448264640387612,22356133923680460,21301936779447680,29507427940649056,15660182851416204,27679762658239656,25545109802976152,32297954124114248⟩,⟨4448264469248332,20338345664282832,21301936608308400,28582865385149060,15660182680276924,26325443635627304,25545109631836872,31537070085804476⟩,⟨4448264258187572,20338345453222072,21301936397247640,28582865174088300,15660182469216164,26325443424566544,25545109420776112,31537069874743716⟩,⟨3864818081799155,18370994681399352,21301929011476808,27681409463565764,15590620322518442,25004975158609476,25545102035005280,30795200718481660⟩,⟨3864815063312939,18370991662913136,18395740838044316,26129670648051812,14722039360275242,24513566178848436,23479331479766792,29556049776414400⟩,⟨3864814835818787,12431868407321800,11247812493176606,18750692944544084,10379149413996168,17275577084830920,17019196762948658,22165931468292608⟩,⟨5722708252,5116566227007739,6085698328192615,11202258832492102,6891655126654770,12060226451707664,12977347732139130,18145919057192024⟩]
private theorem credit : claim92 p_27_24_24_0_0 mn introIndices startCap (flat92 53010033500296368) qs92 = true := by decide +kernel
private theorem amount : price p_27_24_24_0_0 lg 53010033500296368 ≤ 94662644432380905 := by decide +kernel
theorem cert : Cert p_27_24_24_0_0 vx1 94662644432380905 := approve _ lg mn tickets _ success 53010033500296368 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_27_24_24_0_0 94662644432380905 ≤ 98590727664651918 := by decide +kernel
end p_27_24_24_0_0_v
namespace p_27_24_8_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![409386999323,95561422595,3939080811,465960022],
![0,45382573981,25574322654,0],
![1116245228560,0,0,537292140],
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
![0,83275991613,8610221853,2339626746],
![10390715964161,582125726448,158175819168,0],
vx0,
![31297819838112,632613200445,0,0],
vx5] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1938076874104,114304846618,18469751700,464364921]
  | some i => match i.val with
    | 1 => ![339162358798,51041109131,8669967027,546762869]
    | 3 => ![767455443631,58268899848,12751569678,278809628]
    | 4 => ![595596400801,54817640343,11113764178,364869780]
    | 5 => vx19
    | 7 => ![1614577740874,113673920819,15573434423,562667710]
    | 9 => ![1671672699484,120658672043,19663630967,544134363]
    | 10 => vx19
    | 12 => ![1691322519136,121161874489,19965861782,538249963]
    | 13 => ![1614577740874,113673920819,16578821648,562667710]
    | 15 => ![1832263341718,121641656450,20254037623,496048173]
    | 16 => ![2505318738623,128424952787,23875525098,354598882]
    | 17 => ![1614577740874,113673920819,15954821773,562667710]
    | 18 => ![1739740736623,117270330398,17628485373,523753368]
    | 23 => ![1841654745261,117141092573,17550856200,493237433]
    | 24 => ![1683267640864,115008858605,16041437623,540661628]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt593,rt0,rt613,rt416,rt351,rt4,rt0,rt1,rt13,rt0,rt3,rt2,rt3,rt3,rt0,rt2,rt2,rt0,rt295,rt296,(237102148,1068188),rt800,rt140,rt157] [rt44,rt44,rt44,rt44,rt44,rt44,rt48,rt48,rt167,rt167,rt86,rt20,rt20,rt20,rt86,rt20,rt20,rt20,rt86,rt20,rt20,rt330,rt330,rt140,rt157],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt2,rt1,rt0,rt1,rt352,rt353,rt1,rt186,rt0,rt0,rt0,rt0,rt0,rt2,rt0,rt3,rt2,rt0,rt2,rt354,rt355,rt1,(151290747,1749396),rt272,rt273] [rt45,rt45,rt45,rt45,rt45,rt45,rt49,rt49,rt168,rt168,rt115,rt32,rt32,rt32,rt115,rt32,rt32,rt32,rt115,rt32,rt356,rt614,rt614,rt272,rt273],
quote90 11937 54816855342 8044308052 168390311 1554003 168390311 1554003 123057078 2184186 98351840 2765732 [rt417,rt0,rt0,rt2,rt615,rt357,rt1,rt493,rt1,rt1,rt616,rt0,rt3,rt4,rt2,rt0,rt0,rt3,rt0,rt358,rt418,(241797192,1041658),(149347254,1771604),rt274,rt275] [rt46,rt46,rt46,rt46,rt46,rt46,rt169,rt169,rt170,rt170,rt116,rt33,rt33,rt33,rt116,rt33,rt33,rt33,rt116,rt33,rt359,rt617,rt617,rt274,rt275],
quote90 11937 113673112260 5126234290 130396771 2048409 0 0 0 0 0 0 [rt2,rt4,rt4,rt9,rt2,rt360,rt2,rt4,rt9,rt4,rt6,rt1,rt6,rt1,rt4,rt9,rt6,rt0,rt4,rt171,rt55,rt902,rt234,rt41,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt25,rt25,rt16,rt10,rt10,rt10,rt16,rt10,rt10,rt10,rt16,rt10,rt56,rt107,rt107,rt41,rt36],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt0,rt4,rt2,rt4,rt2,rt4,rt0,rt0,rt1,rt2,rt0,rt1,rt0,rt3,rt0,rt0,rt0,rt0,rt0,rt361,rt55,rt902,rt234,rt41,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt25,rt25,rt16,rt10,rt10,rt10,rt16,rt10,rt10,rt10,rt16,rt10,rt56,rt107,rt107,rt41,rt36],
quote90 11937 120657888722 4758370303 166640868 1573993 0 0 0 0 0 0 [rt1,rt1,rt2,rt2,rt0,rt419,rt2,rt1,rt1,rt13,rt3,rt13,rt0,rt3,rt1,rt2,rt1,rt1,rt1,rt420,rt421,(248782831,1002185),(153661970,1722300),rt276,rt277] [rt54,rt54,rt54,rt54,rt54,rt54,rt196,rt196,rt227,rt227,rt133,rt31,rt31,rt31,rt133,rt31,rt31,rt31,rt133,rt31,rt31,rt618,rt618,rt276,rt277],
quote90 11937 113673112260 5478213892 130396771 2048409 0 0 0 0 0 0 [rt9,rt0,rt1,rt1,rt4,rt9,rt4,rt0,rt4,rt2,rt1,rt4,rt0,rt0,rt0,rt1,rt2,rt2,rt0,rt171,rt55,rt2,rt2,rt41,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt4,rt25,rt16,rt10,rt10,rt10,rt16,rt10,rt10,rt10,rt16,rt10,rt56,rt107,rt107,rt41,rt36],
quote90 11937 121161079323 4546636189 169202148 1544726 0 0 0 0 0 0 [rt1,rt2,rt0,rt0,rt4,rt0,rt1,rt3,rt2,rt1,rt1,rt1,rt13,rt2,rt0,rt0,rt0,rt3,rt0,rt362,rt363,rt1,(153884184,1719761),rt278,rt279] [rt47,rt47,rt47,rt47,rt47,rt47,rt172,rt172,rt2,(172232289,1515676),rt117,rt24,rt24,rt24,rt117,rt24,rt24,rt24,rt117,rt24,rt24,rt619,rt619,rt278,rt279],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt0,rt2,rt6,rt4,rt11,rt118,rt11,rt6,rt6,rt2,rt1,rt9,rt2,rt6,rt0,rt4,rt6,rt0,rt0,rt364,rt55,rt0,rt234,rt41,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt25,rt2,rt16,rt10,rt10,rt10,rt16,rt10,rt10,rt10,rt16,rt10,rt56,rt107,rt107,rt41,rt36],
quote90 11937 121640868911 4461133498 171644316 1520549 0 0 0 0 0 0 [rt4,rt6,rt9,rt6,rt1,rt0,rt1,rt9,rt0,rt1,rt6,rt1,rt2,rt0,rt2,rt1,rt4,rt6,rt4,rt602,rt603,rt3,(155478032,1701549),rt424,rt425] [rt70,rt70,rt70,rt70,rt70,rt70,rt268,rt268,rt0,rt0,rt173,rt57,rt57,rt57,rt173,rt57,rt57,rt57,rt173,rt57,rt604,rt903,rt903,rt424,rt425],
quote90 11937 128424140426 1390377894 170456489 1530393 0 0 0 0 0 0 [rt3,rt2,rt1,rt0,rt0,rt0,rt0,rt3,rt0,rt0,rt1,rt0,rt1,rt0,rt2,rt2,rt2,rt0,rt2,(125620962,2134928),(76844417,3576447),rt1,(163089369,1614576),rt904,rt905] [rt177,rt177,rt177,rt177,rt177,rt177,rt620,rt620,rt801,rt801,rt368,rt152,rt152,rt152,rt368,rt152,rt152,rt152,rt368,rt152,(126014467,2127368),rt906,rt906,rt904,rt905],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt1,rt9,rt3,rt9,rt21,rt69,rt1,rt2,rt21,rt1,rt1,rt2,rt1,rt1,rt2,rt6,rt4,rt2,rt2,rt366,rt55,rt1,rt234,rt41,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt25,rt2,rt16,rt10,rt10,rt10,rt16,rt10,rt10,rt10,rt16,rt10,rt56,rt107,rt107,rt41,rt36],
quote90 11937 117269533975 5280298081 149393873 1771071 0 0 0 0 0 0 [rt0,rt2,rt0,rt1,rt0,rt2,rt1,rt0,rt1,rt1,rt4,rt0,rt0,rt13,rt3,rt3,rt0,rt1,rt3,(110922045,2437076),(62249746,4444045),rt1,(154431725,1713505),(133827240,1996717),(138213936,1930617)] [rt621,rt621,rt621,rt621,rt621,rt621,(69086006,3991247),(69086006,3991247),(174824538,1494192),(174824538,1494192),(104968905,2579107),rt495,rt495,rt495,(104968905,2579107),rt495,rt495,rt495,(104968905,2579107),rt495,(102081177,2657557),(109513293,2470687),(109513293,2470687),(133827240,1996717),(138213936,1930617)],
quote90 11937 117140287542 2614989801 148735999 1778589 0 0 0 0 0 0 [rt3,rt0,rt3,rt2,rt2,rt0,rt1,rt3,rt0,rt0,rt1,rt1,rt1,rt3,rt2,rt2,rt1,rt4,rt3,rt606,rt607,rt1,(155584236,1700335),rt426,rt427] [rt71,rt71,rt71,rt71,rt71,rt71,rt270,rt270,rt300,rt300,rt175,rt58,rt58,rt58,rt175,rt58,rt58,rt58,rt175,rt58,rt608,rt907,rt907,rt426,rt427],
quote90 11937 115008066778 1531686522 135944316 1964816 0 0 0 0 0 0 [rt3,rt3,rt1,rt220,rt221,rt252,rt2,rt0,rt0,rt2,rt2,rt4,rt4,rt0,rt2,rt0,rt1,rt0,rt0,rt609,rt610,rt0,(153793093,1720802),rt428,rt429] [rt19,rt19,rt19,rt19,rt19,rt19,rt271,rt271,rt301,rt301,rt176,rt59,rt59,rt59,rt176,rt59,rt59,rt59,rt176,rt59,rt611,rt908,rt908,rt428,rt429],
quote90 11937 114304050354 4306502804 156523249 1689605 0 0 0 0 0 0 [rt1,rt2,rt0,rt2,rt2,rt389,rt1,rt3,rt0,rt0,rt1,rt1,rt13,rt1,rt1,rt4,rt1,rt13,rt2,(112901495,2389850),(66030749,4181535),rt1,(156674638,1687875),rt909,rt910] [rt34,rt34,rt34,rt34,rt34,rt34,rt612,rt612,rt799,rt799,rt367,rt151,rt151,rt151,rt367,rt151,rt151,rt151,rt367,rt151,(108281512,2500075),(111103826,2432739),(111103826,2432739),rt909,rt910]]
private theorem success : checkAll p_27_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23748257456095916,42219253167033248,37575249126836768,49803920151972688,32407921168499164,46128607307073424,44335603837137616,51813965289910464⟩,⟨23748257217494508,38821073014318272,33150611553598288,44759575163363776,29547139167764540,42024166859435744,38084629583268128,47097805087881040⟩,⟨21752607796643772,29342400202809672,29832133194231824,37160745233508432,27536859733282264,35176973474595624,33255119085503536,39615122417005752⟩,⟨14623885006224318,28556786799053108,29832129881639800,36402166288780760,24925479770963360,34386151371236080,33255115772911512,38956802970100336⟩,⟨12009943436597712,26755551507951736,28449558570390776,34768084913648260,22939385917886740,32529853980599560,32053001457393120,37465975514217536⟩,⟨10557986522991914,26755550918905920,25161634954586344,33165577643463140,21697403228694444,31873682656025580,29654295623416516,36102253689472512⟩,⟨9722847116088370,23741202502044304,25161631481358952,31676051203471680,20587250995297288,29499988443019288,29308702867971416,34654121379837956⟩,⟨9722846895191874,23741202281147808,23231783214803628,30684194894896764,19681883784466716,29020089393708212,27802959667308404,33732716237927276⟩,⟨4448259186954939,22356128470247800,21301931326015008,29507422487216396,15660177397983532,27679757204806988,25545104349543492,32297948670681580⟩,⟨4448259002875063,20338340197909572,21301931141935132,28582859918775804,15660177213903656,26325438169254044,25545104165463616,31537064619431212⟩,⟨4448258781242515,20338339976277024,21301930920302584,28582859697143256,15660176992271108,26325437947621496,25545103943831068,31537064397798664⟩,⟨3864816328624280,18370992928224476,21301927258301928,27681407710390896,15590618569343568,25004973405434604,25545100281830412,30795198965306784⟩,⟨3864810799545952,18370987399146148,18395736574277324,26129666384284832,14722035096508254,24513561915081452,23479327215999812,29556045512647416⟩,⟨3864810665394552,12431864236897566,11247808322752370,18750688774119848,10379145243571934,17275572914406682,17019192592524422,22165927297868400⟩,⟨1556374772,5116562060674259,6085694161859135,11202254666158622,6891650960321290,12060222285374184,12977343565805650,18145914890858544⟩]
private theorem credit : claim92 p_27_24_8_0_0 mn introIndices startCap (flat92 53010013374738848) qs92 = true := by decide +kernel
private theorem amount : price p_27_24_8_0_0 lg 53010013374738848 ≤ 94986785927238239 := by decide +kernel
theorem cert : Cert p_27_24_8_0_0 vx1 94986785927238239 := approve _ lg mn tickets _ success 53010013374738848 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_27_24_8_0_0 94986785927238239 ≤ 98914869159509252 := by decide +kernel
end p_27_24_8_0_0_v
namespace p_27_25_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![506676120405,88854139232,24166855243,374072240],
![0,0,0,493106534],
vx10,
vx8,
vx32,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,3215524028,2570578195,0],
![10614970676703,650443744380,132739746471,2201259102],
![0,9789974122,4848068461,0],
![30506618134902,600823879123,26114683367,0],
vx6] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1881153229541,114029916799,17927271891,480100521]
  | some i => match i.val with
    | 1 => ![339162336711,51041099034,8669967065,546762948]
    | 3 => vx29
    | 4 => vx15
    | 5 => vx4
    | 7 => vx4
    | 9 => vx30
    | 10 => vx4
    | 12 => ![1723706384658,115038453449,17230575270,526049906]
    | 13 => ![1614577633188,113673907249,16578821691,562667710]
    | 15 => ![1832255030541,118552896478,20768801491,493617060]
    | 16 => ![2541519526722,126738298566,24220517369,359194685]
    | 17 => vx4
    | 18 => vx11
    | 23 => vx31
    | 24 => ![1683267571446,113766573736,16041438190,539405958]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt185,rt482,rt213,rt160,rt161,rt1,rt2,rt1,rt3,rt0,rt1,rt2,rt1,rt3,rt1,rt2,rt1,rt0,rt403,rt404,rt1,rt381,rt162,rt163] [rt14,rt14,rt14,rt14,rt14,rt14,rt48,rt48,rt192,rt192,rt128,rt27,rt27,rt27,rt128,rt27,rt27,rt27,rt128,rt27,rt27,rt122,rt122,rt162,rt163],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt0,rt251,rt2,rt187,rt214,rt188,rt1,rt1,rt2,rt0,rt1,rt2,rt4,rt0,rt0,rt3,rt0,rt2,rt0,rt405,rt406,(265765172,938445),rt561,rt259,rt260] [rt22,rt22,rt22,rt22,rt22,rt22,rt49,rt49,rt1,rt299,rt129,rt43,rt43,rt43,rt129,rt43,rt43,rt43,rt129,rt43,rt407,rt344,rt562,rt259,rt260],
quote90 11937 55816333041 8022729763 176189969 1482876 176189969 1482876 134217601 1990835 102907393 2633591 [rt1,rt0,rt0,rt0,rt4,rt156,rt1,rt253,rt2,rt0,rt592,rt0,rt3,rt0,rt0,rt0,rt1,rt3,rt13,rt408,rt409,rt3,rt563,rt261,rt262] [rt17,rt17,rt17,rt17,rt17,rt17,rt88,rt88,rt193,rt193,rt130,rt28,rt28,rt28,rt130,rt28,rt28,rt28,rt130,rt28,rt28,rt345,rt564,rt261,rt262],
quote90 11937 113673112260 5126234290 135210282 1975877 0 0 0 0 0 0 [rt9,rt9,rt6,rt4,rt4,rt69,rt4,rt11,rt6,rt0,rt4,rt0,rt4,rt1,rt9,rt9,rt9,rt6,rt4,rt89,rt64,rt0,rt109,rt38,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt2,rt0,rt4,rt8,rt8,rt8,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt142,rt93,rt38,rt39],
quote90 11937 113673112260 5374504535 135210282 1975877 0 0 0 0 0 0 [rt2,rt2,rt1,rt1,rt0,rt69,rt0,rt2,rt2,rt0,rt586,rt3,rt0,rt13,rt1,rt2,rt0,rt1,rt4,rt89,rt64,rt1,rt109,rt38,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt267,rt267,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt142,rt93,rt38,rt39],
quote90 11937 114675099434 4976544043 143149302 1856250 0 0 0 0 0 0 [rt0,rt0,rt2,rt0,rt0,rt492,rt1,rt2,rt0,rt3,rt3,rt3,rt1,rt3,rt13,rt1,rt3,rt2,rt13,rt410,rt411,rt3,(167883177,1559798),rt587,rt588] [rt52,rt52,rt52,rt52,rt52,rt52,rt194,rt194,rt298,rt298,rt131,rt29,rt29,rt29,rt131,rt29,rt29,rt29,rt131,rt29,rt29,(118062277,2280146),(119052219,2261127),rt587,rt588],
quote90 11937 113673112260 5478213892 135210282 1975877 0 0 0 0 0 0 [rt0,rt0,rt1,rt0,rt0,rt6,rt2,rt0,rt0,rt4,rt2,rt0,rt1,rt0,rt1,rt0,rt0,rt0,rt1,rt89,rt64,rt1,rt109,rt38,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt0,rt1,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt142,rt93,rt38,rt39],
quote90 11937 115037632142 4779350576 146021749 1812967 0 0 0 0 0 0 [rt2,rt0,rt0,rt4,rt1,rt0,rt1,rt0,rt2,rt2,rt1,rt2,rt3,rt0,rt1,rt0,rt2,rt1,rt1,rt412,rt413,rt1,(168211059,1556051),rt589,rt590] [rt53,rt53,rt53,rt53,rt53,rt53,rt195,rt195,rt1,rt0,rt132,rt30,rt30,rt30,rt132,rt30,rt30,rt30,rt132,rt30,rt30,(118278858,2275985),(119284732,2256660),rt589,rt590],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt1,rt4,rt6,rt9,rt2,rt118,rt9,rt4,rt6,rt0,rt2,rt9,rt0,rt6,rt1,rt6,rt2,rt2,rt3,rt414,rt64,rt0,rt109,rt38,rt163] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt4,rt1,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt826,rt93,rt38,rt163],
quote90 11937 118552082239 4580164250 176006721 1484395 0 0 0 0 0 0 [rt4,rt4,rt4,rt2,rt0,rt0,rt1,rt9,rt1,rt0,rt9,rt0,rt6,rt0,rt6,rt2,rt6,rt9,rt6,rt782,rt783,rt3,(169438594,1542024),rt873,rt874] [rt101,rt101,rt101,rt101,rt101,rt101,rt322,rt322,rt0,rt0,rt254,rt65,rt65,rt65,rt4,rt65,rt65,rt65,rt254,rt65,rt65,rt875,rt875,rt873,rt874],
quote90 11937 126737401553 1490984000 205258549 1248124 0 0 0 0 0 0 [rt1,rt1,rt2,rt1,rt1,rt2,rt1,rt1,rt0,rt0,rt1,rt0,rt3,rt2,rt1,rt2,rt1,rt13,rt2,rt784,rt785,rt3,(177459409,1472356),rt876,rt877] [rt102,rt102,rt102,rt102,rt102,rt102,rt323,rt323,rt1,rt1,rt222,rt78,rt78,rt78,rt222,rt78,rt78,rt78,rt222,rt78,rt786,(122745274,2190176),(125843082,2130661),rt876,rt877],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt2,rt2,rt0,rt6,rt4,rt2,rt0,rt2,rt4,rt2,rt2,rt1,rt0,rt0,rt1,rt9,rt1,rt2,rt2,rt89,rt64,rt1,rt109,rt38,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt0,rt0,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt142,rt93,rt38,rt39],
quote90 11937 115314591940 5345201830 148216178 1784528 0 0 0 0 0 0 [rt1,rt4,rt0,rt3,rt0,rt0,rt1,rt0,rt3,rt3,rt3,rt0,rt0,rt3,rt3,rt3,rt0,rt1,rt2,rt787,rt788,rt1,(168461546,1553189),rt878,rt879] [rt103,rt103,rt103,rt103,rt103,rt103,rt324,rt324,rt1,rt789,rt223,rt66,rt66,rt66,rt223,rt66,rt66,rt66,rt223,rt66,rt66,(118444316,2272806),(119462362,2253248),rt878,rt879],
quote90 11937 115434090002 2709030138 149162994 1773709 0 0 0 0 0 0 [rt3,rt2,rt3,rt0,rt1,rt0,rt0,rt3,rt1,rt0,rt0,rt0,rt4,rt2,rt4,rt1,rt0,rt3,rt2,rt790,rt791,rt1,(169604684,1540126),rt880,rt881] [rt104,rt104,rt104,rt104,rt104,rt104,rt325,rt325,rt1,rt415,rt224,rt79,rt79,rt79,rt224,rt79,rt79,rt79,rt224,rt79,rt792,(118515705,2271435),(120273003,2237673),rt880,rt881],
quote90 11937 113765754995 1612624606 135944316 1964816 0 0 0 0 0 0 [rt1,rt1,rt567,rt220,rt221,rt252,rt0,rt0,rt0,rt0,rt0,rt4,rt1,rt0,rt1,rt1,rt1,rt1,rt1,rt793,rt794,rt3,rt839,rt387,rt388] [rt19,rt19,rt19,rt19,rt19,rt19,rt155,rt155,rt795,rt1,rt225,rt80,rt80,rt80,rt225,rt80,rt80,rt80,rt225,rt80,rt796,rt777,rt840,rt387,rt388],
quote90 11937 114029101476 3706668520 151925961 1742138 0 0 0 0 0 0 [rt2,rt0,rt1,rt1,(245579022,1020288),rt392,rt1,rt3,rt0,rt1,rt3,rt0,rt1,rt0,rt1,rt1,rt0,rt3,rt3,(118806803,2265842),(84204734,3252383),rt3,(169991566,1535706),rt859,rt860] [rt35,rt35,rt35,rt35,rt35,rt35,rt316,rt316,rt1,(236483754,1071682),rt622,rt235,rt235,rt235,rt622,rt235,rt235,rt235,rt622,rt235,(104952800,2579492),(118724031,2267432),(120547355,2232403),rt859,rt860]]
private theorem success : checkAll p_27_25_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22106875535797000,40577871246734336,35933867206537840,48162538231673760,30766539248200240,44487225386774496,42694221916838688,50172583369611536⟩,⟨22106875237188336,37179691034012096,31509229573292112,43118193183057600,27905757187458360,40382784879129568,36443247602961936,45456423107574864⟩,⟨12791574015550334,28533896201162376,28190751312916304,35519363352192776,25757010783048044,33535591593280116,31613737204188016,37973740535690256⟩,⟨12791572377506430,26904426126362140,28190749674872400,34760786082013240,23284099564195960,32730438608212188,31613735566144112,37315422763332960⟩,⟨10232311030221914,25105323064043652,26790822726524304,33123627413917616,21290229172370332,30873786482302696,30411623106431248,35823261786225220⟩,⟨8870642671434776,25105322264948252,23479119588168452,31519965744847444,20033646766212632,30218278476586968,28006863528210588,34456843178447848⟩,⟨7869051465465537,22084068507119860,23479117862316780,30023573366519640,18932384466012932,27843018030454968,27658573806971064,33007821566768920⟩,⟨7869051215207221,22084068256861544,21527859312452060,29031135008836348,18010439799042330,27363105319918728,26147804841039560,32084630385668420⟩,⟨2800175258325364,20698827644349080,19576599093345132,27852202510537508,14012093469353956,26022456378908268,23881084342161612,30647380723722164⟩,⟨2800174429611858,18682077251013200,19576598264631640,26919739324957268,14012092640640464,24669175222357672,23881083513448120,29884980302720164⟩,⟨2800174274286094,18682077095687436,19576598109305876,26919739169631504,14012092485314700,24669175067031908,23881083358122356,29884980147394400⟩,⟨2212733985154610,16715744515114544,19576596354239816,26010586616620372,13938536225873898,23349724992324672,23881081603056296,29141638789847036⟩,⟨2212733541968414,16715744071928348,16682618849539420,24461445823183204,13069957838930718,22858318587863648,21813518307070540,27901143561353492⟩,⟨3304685702,10681500071315680,10894664319953952,17077148249576254,8727067713588730,15621625567933036,15347521955936108,20502191333653072⟩,⟨3175736016,4922483634581512,5373614455930283,10296094914775778,6137864864819846,11110828520964030,11511476145014114,16484439801158296⟩]
private theorem credit : claim92 p_27_25_0_0_0 mn introIndices startCap (flat92 51368629278478976) qs92 = true := by decide +kernel
private theorem amount : price p_27_25_0_0_0 lg 51368629278478976 ≤ 95979836465393157 := by decide +kernel
theorem cert : Cert p_27_25_0_0_0 vx1 95979836465393157 := approve _ lg mn tickets _ success 51368629278478976 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_27_25_0_0_0 95979836465393157 ≤ 99758932510514226 := by decide +kernel
end p_27_25_0_0_0_v
namespace p_27_25_17_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![506676120405,88854139232,24166855243,374072240],
vx0,
![2029214453868,0,0,420193336],
vx0,
![0,85831654198,8398783854,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,562240453817,1592081658,2425152556],
![6718920665985,0,124819520012,0],
![0,31828109308,31267297669,0],
![32558022747450,529798682575,0,0],
![23136688578751,140405875951,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1758905136183,113674126844,16762258265,562668149]
  | some i => match i.val with
    | 1 => ![339162344842,51041099034,8669967065,546762948]
    | 3 => ![767455439773,58268899848,12751569894,270204070]
    | 4 => vx15
    | 5 => ![1614577609224,113673928381,15954821700,562668149]
    | 7 => ![1614577609224,113673928381,15954821700,562668149]
    | 9 => ![1694712673541,115643152561,16891626005,540318384]
    | 10 => ![1614577596054,113673928381,15954821700,562668149]
    | 12 => ![1723706352375,116355652933,17230575270,532232029]
    | 13 => ![1614577596054,113673928381,16578821691,562668149]
    | 15 => ![1935990207918,126086446441,21789960195,464941616]
    | 16 => ![2737315497303,134319691357,29080018753,359524889]
    | 17 => ![1614577596054,113673928381,15954821700,562668149]
    | 18 => ![1757626958541,115462594921,17627117476,542366969]
    | 23 => ![2088599980962,121975666081,19904226133,468442629]
    | 24 => ![1768770328572,115568843209,16856272881,541161919]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt307,rt185,rt2,rt213,rt160,rt161,rt2,rt2,rt0,rt3,rt2,rt1,rt0,rt3,rt3,rt0,rt2,rt0,rt1,rt403,rt404,(186590850,1396678),(115248779,2334199),rt125,rt100] [rt14,rt14,rt14,rt14,rt14,rt14,rt48,rt48,rt192,rt192,rt128,rt27,rt27,rt27,rt128,rt27,rt27,rt27,rt128,rt27,rt27,rt591,rt591,rt125,rt100],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt0,rt251,rt0,rt187,rt214,rt188,rt3,rt1,rt0,rt0,rt0,rt0,rt0,rt0,rt0,rt3,rt1,rt1,rt0,rt405,rt406,(194432461,1331690),(120092189,2241147),rt189,rt190] [rt22,rt22,rt22,rt22,rt22,rt22,rt49,rt49,rt1,rt299,rt129,rt43,rt43,rt43,rt129,rt43,rt43,rt43,rt129,rt43,rt407,(109893077,2461626),(111793752,2416279),rt189,rt190],
quote90 11937 55816333041 8022729763 176189969 1482876 176189969 1482876 134217601 1990835 102907393 2633591 [rt1,rt0,rt0,rt0,rt2,rt156,rt2,rt253,rt2,rt0,rt592,rt1,rt1,rt1,rt2,rt2,rt2,rt13,rt3,rt408,rt409,(192274889,1349572),(118759554,2266750),rt264,rt265] [rt17,rt17,rt17,rt17,rt17,rt17,rt88,rt88,rt193,rt193,rt130,rt28,rt28,rt28,rt130,rt28,rt28,rt28,rt130,rt28,rt28,(109175487,2478746),(110553203,2445876),rt264,rt265],
quote90 11937 113673112260 5126234290 135210282 1975877 0 0 0 0 0 0 [rt2,rt4,rt2,rt4,rt4,rt69,rt1,rt6,rt6,rt0,rt4,rt4,rt2,rt2,rt4,rt6,rt6,rt4,rt6,rt89,rt64,(199007448,1293775),rt326,rt42,rt40] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt0,rt0,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt8,rt4,rt8,rt8,rt327,rt328,rt42,rt40],
quote90 11937 113673112260 5374504535 135210282 1975877 0 0 0 0 0 0 [rt1,rt0,rt0,rt1,rt0,rt69,rt0,rt0,rt2,rt0,rt1,rt1,rt0,rt1,rt0,rt0,rt0,rt2,rt0,rt89,rt64,(199007448,1293775),rt326,rt42,rt40] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt267,rt267,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt327,rt328,rt42,rt40],
quote90 11937 115642297416 4941273338 143149302 1856250 0 0 0 0 0 0 [rt4,rt0,rt2,rt0,rt1,rt492,rt0,rt1,rt1,rt13,rt1,rt3,rt2,rt13,rt3,rt2,rt3,rt2,rt3,rt410,rt411,(200474635,1281616),(123824169,2169448),rt882,rt883] [rt52,rt52,rt52,rt52,rt52,rt52,rt194,rt194,rt298,rt298,rt131,rt29,rt29,rt29,rt131,rt29,rt29,rt29,rt131,rt29,rt29,(112376211,2402383),(115267850,2333833),rt882,rt883],
quote90 11937 113673112260 5478213892 135210282 1975877 0 0 0 0 0 0 [rt6,rt1,rt2,rt0,rt0,rt9,rt1,rt0,rt1,rt9,rt2,rt0,rt1,rt2,rt2,rt0,rt1,rt1,rt2,rt89,rt64,rt0,rt326,rt42,rt40] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt2,rt1,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt327,rt328,rt42,rt40],
quote90 11937 116354775625 4729294092 146021749 1812967 0 0 0 0 0 0 [rt0,rt2,rt0,rt0,rt0,rt2,rt4,(255539639,974397),rt1,rt2,rt3,rt0,rt3,rt1,rt4,rt0,rt0,rt3,rt1,rt412,rt413,rt0,(124152050,2163149),rt884,rt885] [rt53,rt53,rt53,rt53,rt53,rt53,rt195,rt195,rt2,rt0,rt132,rt30,rt30,rt30,rt132,rt30,rt30,rt30,rt132,rt30,rt30,(112592792,2397216),(115573074,2327969),rt884,rt885],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt0,rt4,rt4,rt2,rt9,rt118,rt6,rt4,rt6,rt1,rt0,rt6,rt4,rt9,rt0,rt6,rt11,rt2,rt3,rt414,rt64,rt0,rt326,rt42,rt40] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt0,rt0,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt327,rt328,rt42,rt40],
quote90 11937 126085601734 4289849449 184660608 1412675 0 0 0 0 0 0 [rt6,rt6,rt4,rt11,rt0,rt0,rt4,rt11,rt2,rt0,rt9,rt0,rt6,rt1,rt2,rt1,rt4,rt4,rt6,(127895481,2091230),(85250128,3209720),(204892185,1250194),(126552691,2117028),(130239718,2050775),(136223039,1960617)] [rt623,rt623,rt623,rt623,rt623,rt623,(78522125,3496814),(78522125,3496814),rt0,rt0,(143753398,1847147),rt430,rt430,rt430,(143753398,1847147),rt430,rt430,rt430,(143753398,1847147),rt430,rt430,(115506137,2329255),(117807829,2285035),(130239718,2050775),(136223039,1960617)],
quote90 11937 134318815365 1038788027 246440766 1015419 0 0 0 0 0 0 [rt3,rt0,rt0,rt4,rt1,rt0,rt0,rt3,rt2,rt0,rt2,rt0,rt13,rt1,rt2,rt0,rt0,rt3,rt1,(145048560,1827631),(100526270,2702659),(219563636,1167291),(135614586,1969785),(132625254,2014829),(137855066,1936025)] [rt624,rt624,rt624,rt624,rt624,rt624,(104281586,2595505),(104281586,2595505),rt3,rt3,(169512859,1541176),rt431,rt431,rt431,(169512859,1541176),rt431,rt431,rt431,(169512859,1541176),rt431,rt431,(117712838,2286860),(126243543,2122967),(132625254,2014829),(137855066,1936025)],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt6,rt9,rt1,rt4,rt2,rt2,rt2,rt0,rt21,rt0,rt0,rt0,rt0,rt1,rt0,rt11,rt4,rt2,rt4,rt89,rt64,rt2,rt326,rt42,rt40] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt0,rt0,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt327,rt328,rt42,rt40],
quote90 11937 115461766284 5340315666 149382281 1771204 0 0 0 0 0 0 [rt1,rt4,rt0,rt3,rt2,rt2,rt1,rt0,rt3,rt13,rt2,rt2,rt0,rt3,rt3,rt3,rt0,rt1,rt2,(118100557,2279411),(81849882,3348484),(201626534,1272069),(124535645,2155779),(129708733,2058776),(135859774,1966090)] [rt625,rt625,rt625,rt625,rt625,rt625,(72788445,3783087),(72788445,3783087),(229870298,1109052),rt1,(138019719,1933544),rt432,rt432,rt432,(138019719,1933544),rt432,rt432,rt432,(138019719,1933544),rt432,rt432,(112321333,2403692),(115930163,2321108),(129708733,2058776),(135859774,1966090)],
quote90 11937 121974854379 2348523414 168679811 1550695 0 0 0 0 0 0 [rt3,rt0,rt1,rt1,rt0,(201052727,1276825),rt0,rt1,rt4,rt1,rt0,rt2,rt0,rt1,rt4,rt2,rt2,rt3,rt0,(123458460,2176474),(88159418,3098325),rt1,(128278499,2083871),(130694036,2043929),(136533853,1955933)] [rt626,rt626,rt626,rt626,rt626,rt626,(83427929,3284084),(83427929,3284084),rt1,(247590238,1008924),(148659202,1779466),rt496,rt496,rt496,(148659202,1779466),rt496,rt496,rt496,(148659202,1779466),rt496,(109881919,2461892),(114301195,2356456),(119414383,2254169),(130694036,2043929),(136533853,1955933)],
quote90 11937 115567984139 1495207243 142849699 1860764 0 0 0 0 0 0 [rt3,rt1,rt0,rt1,rt1,(170265320,1532577),rt0,rt1,rt2,rt2,rt0,rt4,rt1,rt0,rt1,rt2,rt1,rt0,rt0,(116286805,2314257),(82062316,3339815),(201830559,1270378),(124661662,2153358),rt861,rt862] [rt11,rt11,rt11,rt11,rt11,rt11,rt863,rt863,(230466906,1105681),rt1,(138377937,1928146),rt497,rt497,rt497,(138377937,1928146),rt497,rt497,rt497,(138377937,1928146),rt497,(102282489,2651718),(112353621,2402922),(116047472,2318855),rt861,rt862],
quote90 11937 113673112260 2742779795 142052965 1872770 0 0 0 0 0 0 [rt0,rt0,rt1,rt4,rt2,rt348,rt1,rt1,rt4,rt1,rt3,rt0,rt1,rt0,rt4,rt0,rt1,rt3,rt3,(116065594,2318507),(81874250,3347490),(201649938,1271875),(124550100,2155501),rt864,rt865] [rt26,rt26,rt26,rt26,rt26,rt26,rt266,rt266,(229938734,1108665),(229938734,1108665),rt369,rt8,rt8,rt8,rt369,rt8,rt8,rt8,rt369,rt8,(102048084,2658517),rt327,(115943619,2320850),rt864,rt865]]
private theorem success : checkAll p_27_25_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨20226860985068680,38697856696006016,34053852655809524,46282523680945440,28886524697471920,42607210836046176,40814207366110368,48292568818883216⟩,⟨20226860696073312,35299676492897068,29629215032177084,41238178641942576,26025742646343336,38502770338014544,34563233061846916,43576408566459840⟩,⟨10911559474435314,26653881660047356,26310736771801292,33639348811077892,23876996241933020,31655577052165096,29733722663072992,36093725994575232⟩,⟨10911555628631554,25024409377487264,26310732925997532,32880769333138480,21404082815321080,30850421859337312,29733718817269232,35435406014458088⟩,⟨8352291954633461,23225303988455196,24910803650935860,31243608338329260,19410210096781880,28993767406714252,28531604030842792,33943242710636776⟩,⟨6990623595846331,23225303189359808,21599100512580004,29639946669259068,18153627690624180,28338259400998528,26126844452622136,32576824102859412⟩,⟨5989030109582372,20204047151236688,21599096506433604,28143552010636520,17052363110129748,25962996674571800,25778552451087880,31127800210885760⟩,⟨5989029955785664,20204046997439980,19647838053030492,27151113749414832,16130418539620758,25483084060497168,24267783581617996,30204609126246888⟩,⟨920151274845299,18436802732869064,17053456301508434,23591749271013632,12132069485873900,24142432395428184,22001060358681524,28767356740242120⟩,⟨920150153097979,16463094404583854,17053455179761114,22855039082279808,12132068364126580,22783535311814176,22001059236934204,28004956026206284⟩,⟨920149083281259,16463093334767134,17053454109944394,22855038012463088,12132067294309860,22783534241997504,22001058167117484,28004954956389568⟩,⟨332706583277624,14538724842454476,17053450144006178,22136742706213036,12058508823996912,21464777225393200,22001054201179268,27261611387970044⟩,⟨332700534748247,14538718793925100,14266653502022044,20870400347057236,11189924831710552,20951730259609104,19893786607976472,25893609574175096⟩,⟨332700302234615,8722486448052826,7860238086294389,14389009879492986,6847034880411996,13662023870798986,13324573832013442,18262193298582400⟩,⟨10792738424,4710711339372338,4448002435930676,9158702982564588,5109878881221517,9867781946969160,9557870524413768,14315773590161408⟩]
private theorem credit : claim92 p_27_25_17_0_0 mn introIndices startCap (flat92 49488614874718480) qs92 = true := by decide +kernel
private theorem amount : price p_27_25_17_0_0 lg 49488614874718480 ≤ 93433942239264455 := by decide +kernel
theorem cert : Cert p_27_25_17_0_0 vx1 93433942239264455 := approve _ lg mn tickets _ success 49488614874718480 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_27_25_17_0_0 93433942239264455 ≤ 97031227024530156 := by decide +kernel
end p_27_25_17_0_0_v
namespace p_27_25_1_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![506676120405,174685793430,7048185925,794265575],
![0,0,16872377749,0],
![2029214453868,0,8645075424,0],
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
![0,650032179349,1638031016,0],
![10614970676703,0,133672293650,2229499729],
![0,10794099281,3544313095,0],
![30506618134902,603446843022,27418438733,0],
vx6] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1758905138514,113673911765,16762258208,562667807]
  | some i => match i.val with
    | 1 => ![339162336711,51041099034,8669967064,546762948]
    | 3 => vx25
    | 4 => ![649613274801,55817115410,11628541664,297596287]
    | 5 => vx20
    | 7 => vx20
    | 9 => ![1694712673541,115565689697,16891626004,544670307]
    | 10 => vx20
    | 12 => ![1723706384658,116250145355,17230575269,538158342]
    | 13 => ![1614577633188,113673911765,16578821690,562667807]
    | 15 => ![1934521087152,122361216053,20256840965,480017027]
    | 16 => ![2736094722402,134292487098,29065746324,366504447]
    | 17 => vx20
    | 18 => ![1756971964541,115454477927,17619460574,545729812]
    | 23 => ![2109868794432,122058525827,20106915684,482898192]
    | 24 => ![1745938861782,115054916267,16638690704,549529632]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt185,rt0,rt213,rt160,rt161,rt0,rt0,rt4,rt1,rt2,rt3,rt1,rt1,rt3,rt0,rt1,rt0,rt0,rt403,rt404,rt3,rt381,rt162,rt163] [rt14,rt14,rt14,rt14,rt14,rt14,rt48,rt48,rt192,rt192,rt128,rt27,rt27,rt27,rt128,rt27,rt27,rt27,rt128,rt27,rt27,rt122,rt122,rt162,rt163],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt2,rt251,rt0,rt187,rt214,rt188,rt3,rt186,rt2,rt4,rt0,rt0,rt0,rt0,rt2,rt3,rt1,rt2,rt1,rt405,rt406,rt3,rt561,rt259,rt260] [rt22,rt22,rt22,rt22,rt22,rt22,rt49,rt49,rt299,rt299,rt129,rt43,rt43,rt43,rt129,rt43,rt43,rt43,rt129,rt43,rt407,rt344,rt562,rt259,rt260],
quote90 11937 55816333041 8022729763 176189969 1482876 176189969 1482876 134217601 1990835 102907393 2633591 [rt308,rt4,rt1,rt870,rt230,rt156,rt0,rt253,rt0,rt0,rt592,rt0,rt3,rt1,rt1,rt1,rt0,rt1,rt3,rt408,rt409,rt3,rt563,rt261,rt262] [rt17,rt17,rt17,rt17,rt17,rt17,rt88,rt88,rt193,rt193,rt130,rt28,rt28,rt28,rt130,rt28,rt28,rt28,rt130,rt28,rt28,rt345,rt564,rt261,rt262],
quote90 11937 113673112260 5126234290 135210282 1975877 0 0 0 0 0 0 [rt4,rt4,rt4,rt11,rt11,rt69,rt0,rt4,rt4,rt0,rt4,rt2,rt9,rt2,rt6,rt4,rt6,rt4,rt21,rt89,rt64,rt3,rt109,rt38,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt0,rt1,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt142,rt93,rt38,rt39],
quote90 11937 113673112260 5374504535 135210282 1975877 0 0 0 0 0 0 [rt1,rt0,rt1,rt0,rt2,rt2,rt0,rt0,rt0,rt0,rt586,rt13,rt2,rt3,rt1,rt4,rt2,rt0,rt4,rt89,rt64,rt3,rt109,rt38,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt267,rt267,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt142,rt93,rt38,rt39],
quote90 11937 115564853480 4944097477 143149302 1856250 0 0 0 0 0 0 [rt0,rt0,rt0,rt1,rt2,rt492,rt0,rt1,rt0,rt3,rt3,rt13,rt1,rt3,rt1,rt1,rt0,rt2,rt3,rt410,rt411,rt3,(167883177,1559798),rt587,rt588] [rt52,rt52,rt52,rt52,rt52,rt52,rt194,rt194,rt298,rt1,rt131,rt29,rt29,rt29,rt131,rt29,rt29,rt29,rt131,rt29,rt29,(118062277,2280146),(119052219,2261127),rt587,rt588],
quote90 11937 113673112260 5478213892 135210282 1975877 0 0 0 0 0 0 [rt6,rt0,rt2,rt2,rt0,rt6,rt1,rt2,rt3,rt2,rt0,rt4,rt0,rt0,rt0,rt1,rt4,rt1,rt1,rt89,rt64,rt4,rt109,rt38,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt267,rt2,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt142,rt93,rt38,rt39],
quote90 11937 116249311410 4733302135 146021749 1812967 0 0 0 0 0 0 [rt4,rt1,rt0,rt1,rt4,rt2,rt2,rt1,rt2,rt1,rt3,rt1,rt3,rt2,rt2,rt1,rt0,rt3,rt2,rt412,rt413,rt3,(168211059,1556051),rt589,rt590] [rt53,rt53,rt53,rt53,rt53,rt53,rt195,rt195,rt2,rt2,rt132,rt30,rt30,rt30,rt132,rt30,rt30,rt30,rt132,rt30,rt30,(118278858,2275985),(119284732,2256660),rt589,rt590],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt2,rt2,rt6,rt9,rt4,rt118,rt6,rt9,rt9,rt0,rt0,rt4,rt0,rt2,rt2,rt0,rt4,rt0,rt0,rt414,rt64,rt0,rt109,rt38,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt2,rt1,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt142,rt93,rt38,rt39],
quote90 11937 122360419137 4433404615 171668073 1520352 0 0 0 0 0 0 [rt2,rt4,rt6,rt2,rt2,rt1,rt0,rt9,rt0,rt0,rt4,rt2,rt9,rt0,rt9,rt0,rt9,rt6,rt4,(124288142,2160534),(85222121,3210863),(276197998,901763),(170595085,1529244),(135726832,1968094),(139405362,1912664)] [rt627,rt627,rt627,rt627,rt627,rt627,(78474898,3499056),(78474898,3499056),rt1,rt0,(143706171,1847859),rt433,rt433,rt433,(143706171,1847859),rt433,rt433,rt433,(143706171,1847859),rt433,rt433,(120212574,2238834),(120975334,2224180),(135726832,1968094),(139405362,1912664)],
quote90 11937 134291591950 1040411777 202924386 1261313 0 0 0 0 0 0 [rt3,rt1,rt2,rt1,rt2,rt0,rt0,rt3,rt0,rt0,rt2,rt1,rt1,rt1,rt3,rt2,rt1,rt3,rt0,(145014978,1828137),(100502995,2703334),rt0,(179659788,1454120),(138113107,1932136),(141037895,1888065)] [rt628,rt628,rt628,rt628,rt628,rt628,(104242339,2596442),(104242339,2596442),rt3,rt1,(169473613,1541624),rt434,rt434,rt434,(169473613,1541624),rt434,rt434,rt434,(169473613,1541624),rt434,rt434,(123987913,2166302),(127403453,2100683),(138113107,1932136),(141037895,1888065)],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt0,rt4,rt2,rt4,rt9,rt69,rt2,rt2,rt2,rt0,rt0,rt1,rt2,rt1,rt2,rt9,rt0,rt0,rt1,rt89,rt64,rt0,rt109,rt38,rt39] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt0,rt2,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt142,rt93,rt38,rt39],
quote90 11937 115453576613 5340587562 149317392 1771945 0 0 0 0 0 0 [rt0,rt0,rt0,rt1,rt0,rt0,rt3,rt3,rt3,rt3,rt1,rt0,rt1,rt3,rt13,rt1,rt0,rt2,rt2,(118082541,2279757),(81837395,3348994),rt3,(168587247,1551752),(135198270,1976058),(139043755,1918113)] [rt629,rt629,rt629,rt629,rt629,rt629,(72767390,3784237),(72767390,3784237),(229835231,1109250),(229835231,1109250),(137998664,1933861),rt435,rt435,rt435,(137998664,1933861),rt435,rt435,rt435,(137998664,1933861),rt435,rt435,(118027066,2280823),(119551501,2251535),(135198270,1976058),(139043755,1918113)],
quote90 11937 122057666036 2343959091 170397517 1531067 0 0 0 0 0 0 [rt3,rt1,rt3,rt0,rt1,rt1,rt0,rt3,rt0,rt4,rt2,rt4,rt1,rt0,rt0,rt2,rt1,rt1,rt4,(123935376,2167312),(88564876,3084273),rt3,(172578027,1512811),(136248840,1960228),(139762485,1907283)] [rt630,rt630,rt630,rt630,rt630,rt630,(84111634,3256182),(84111634,3256182),(248728943,1002489),rt1,(149342908,1771654),rt498,rt498,rt498,(149342908,1771654),rt498,rt498,rt498,(149342908,1771654),rt498,(110387282,2449835),(120116775,2240675),(122381512,2197165),(136248840,1960228),(139762485,1907283)],
quote90 11937 115054085644 1528688338 141005777 1888549 0 0 0 0 0 0 [rt3,rt3,rt3,rt3,(227927217,1120032),(168067514,1557691),rt0,rt0,rt4,rt1,rt0,rt1,rt1,rt1,rt1,rt1,rt1,rt4,rt0,(115774845,2324092),(81627065,3357578),rt3,(168462477,1553178),(135165425,1976553),(139021284,1918452)] [rt631,rt631,rt631,rt631,rt631,rt631,(72412719,3803610),(72412719,3803610),(229244530,1112588),(229244530,1112588),(137643992,1939205),rt499,rt499,rt499,(137643992,1939205),rt499,rt499,rt499,(137643992,1939205),rt499,(101739992,2667454),(117900657,2283251),(119463022,2253235),(135165425,1976553),(139021284,1918452)],
quote90 11937 113673112260 2742779795 142052965 1872770 0 0 0 0 0 0 [rt1,rt3,rt2,rt1,rt1,rt348,rt1,rt3,rt0,rt4,rt3,rt1,rt3,rt0,rt0,rt1,rt4,rt3,rt3,(116065594,2318507),(81874250,3347490),rt1,(168609109,1551503),rt866,rt867] [rt26,rt26,rt26,rt26,rt26,rt26,rt266,rt266,rt1,(229938734,1108665),rt369,rt8,rt8,rt8,rt369,rt8,rt8,rt8,rt369,rt8,(102048084,2658517),rt142,(119567004,2251237),rt866,rt867]]
private theorem success : checkAll p_27_25_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨20226850191508484,38697845902445808,34053841862249324,46282512887385248,28886513903911720,42607200042485968,40814196572550160,48292558025323008⟩,⟨20226849893235144,35299665690058892,29629204229338916,41238167839104400,26025731843505168,38502759535176368,34563222259008740,43576397763621672⟩,⟨18125600206081088,25820937314187912,26310725969052032,33639338008328632,23876985439183772,31655566249415832,29733711860323740,36093715191825976⟩,⟨10911546524031854,25024400272887564,26310723821397828,32880760228538780,21404073710721380,30850412754737608,29733709712669536,35435396909858384⟩,⟨8352284638391490,23225296672213224,24910796334693888,31243601022087288,19410202780539904,28993760090472276,28531596714600820,33943235394394796⟩,⟨6990616279632351,23225295873145904,21599093196366092,29639939353045156,18153620374410264,28338252084784608,26126837136408224,32576816786645488⟩,⟨5989024528172634,20204041569826960,21599090925023884,28143546429226800,17052357528720030,25962991093162072,25778546869678160,31127794629476028⟩,⟨5989024277949638,20204041319603964,19647832375194484,27151108071578824,16130412861784750,25483078382661152,24267777903781984,30204603448410872⟩,⟨920147678226111,18442301565828496,17055794935276110,23276503340199744,12132065889254704,24142428798808992,22001056762062332,28767353143622920⟩,⟨920147064221795,16467973753221094,17055794321271794,22575577835499808,12132065275250388,22785537665370180,22001056148058016,28004952937330088⟩,⟨920145451814007,16467972140813306,17055792708864006,22575576223092020,12132063662842600,22785536052962384,22001054535650228,28004951324922304⟩,⟨332704627547352,14543000831974072,17055790418662782,21892172164462564,12058506868266640,21466532419222520,22001052245449004,27261609432239772⟩,⟨332691251430435,14542987455857156,14268596077359960,20667296899597564,11189915548392740,20953664851457572,19893921906781316,25878827443754124⟩,⟨332690799511505,8572565123130717,8694233695069218,14318524466603492,6847025377688886,13663713763081504,13325084824931860,18231149429362456⟩,⟨1244122430,4710701790756343,4447992887314677,9158693433948590,5109869332605523,9867772398353166,9557860975797768,14315764041545408⟩]
private theorem credit : claim92 p_27_25_1_0_0 mn introIndices startCap (flat92 49488603933183424) qs92 = true := by decide +kernel
private theorem amount : price p_27_25_1_0_0 lg 49488603933183424 ≤ 94052887849972098 := by decide +kernel
theorem cert : Cert p_27_25_1_0_0 vx1 94052887849972098 := approve _ lg mn tickets _ success 49488603933183424 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_27_25_1_0_0 94052887849972098 ≤ 97650172635237799 := by decide +kernel
end p_27_25_1_0_0_v
namespace p_27_25_24_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![409386999323,140943996575,23057901220,465960022],
vx0,
![1116245228560,0,0,528900558],
vx0,
vx33,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,83275991613,8610221853,0],
![6385792909613,481415323015,103737292251,2683221586],
![0,9570923488,47456462523,0],
![33804119729130,583186694489,0,0],
![23136688578751,140565985903,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1881153155623,114029912571,17927272158,480100587]
  | some i => match i.val with
    | 1 => ![339162329772,51041109132,8669967027,546762869]
    | 3 => ![767455443631,58268899848,12751569678,289861945]
    | 4 => vx34
    | 5 => vx18
    | 7 => ![1614577740874,113673959310,15573434423,562668055]
    | 9 => ![1671672699484,120658672044,19663630967,543235628]
    | 10 => vx18
    | 12 => ![1691322506968,121161874490,19965861782,536745570]
    | 13 => ![1614577740874,113673959310,16578821648,562668055]
    | 15 => ![1832263337757,121641656451,20254037623,493614746]
    | 16 => ![2505318738623,128424952788,23875525723,354598882]
    | 17 => ![1614577740874,113673959310,15954821773,562668055]
    | 18 => ![1739618968623,117294141070,17642785247,520794278]
    | 23 => ![1841654756728,117141092574,17550856793,491019225]
    | 24 => ![1683267640864,115008858606,16041437768,539405958]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt593,(193158307,1342250),rt613,rt416,rt351,rt2,rt0,rt0,rt3,rt0,rt3,rt2,rt1,rt3,rt4,rt0,rt2,rt1,rt295,rt296,rt797,rt798,rt125,rt100] [rt44,rt44,rt44,rt44,rt44,rt44,rt48,rt48,rt167,rt167,rt86,rt20,rt20,rt20,rt86,rt20,rt20,rt20,rt86,rt20,rt20,rt329,rt329,rt125,rt100],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt1,rt1,rt0,rt1,rt352,rt353,rt1,rt186,rt0,rt0,rt0,rt0,rt0,rt1,rt0,rt3,rt2,rt1,rt0,rt354,rt355,(171617693,1520769),(106000533,2554495),rt189,rt190] [rt45,rt45,rt45,rt45,rt45,rt45,rt49,rt49,rt168,rt168,rt115,rt32,rt32,rt32,rt115,rt32,rt32,rt32,rt115,rt32,rt356,rt595,rt595,rt189,rt190],
quote90 11937 54816855342 8044308052 168390311 1554003 168390311 1554003 123057078 2184186 98351840 2765732 [rt417,rt0,rt2,rt0,rt615,rt357,rt1,rt1,rt1,rt2,rt616,rt0,rt3,rt1,rt0,rt2,rt2,rt3,rt0,rt358,rt418,(168471127,1553079),(104057040,2600863),rt596,rt597] [rt46,rt46,rt46,rt46,rt46,rt46,rt169,rt169,rt170,rt170,rt116,rt33,rt33,rt33,rt116,rt33,rt33,rt33,rt116,rt33,rt359,rt598,rt598,rt596,rt597],
quote90 11937 113673112260 5126234290 130396771 2048409 0 0 0 0 0 0 [rt4,rt6,rt4,rt4,rt4,rt360,rt2,rt6,rt6,rt0,rt4,rt0,rt11,rt0,rt4,rt6,rt9,rt11,rt6,rt171,rt55,rt494,rt226,rt105,rt106] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt25,rt2,rt16,rt10,rt10,rt10,rt16,rt10,rt10,rt10,rt16,rt10,rt56,rt110,rt110,rt105,rt106],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt0,rt2,rt2,rt2,rt1,rt2,rt0,rt0,rt0,rt2,rt500,rt1,rt2,rt3,rt1,rt3,rt0,rt0,rt0,rt361,rt55,rt494,rt226,rt105,rt106] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt25,rt25,rt16,rt10,rt10,rt10,rt16,rt10,rt10,rt10,rt16,rt10,rt56,rt110,rt110,rt105,rt106],
quote90 11937 120657888722 4758370303 166640868 1573993 0 0 0 0 0 0 [rt0,rt0,rt1,rt2,rt2,rt419,rt0,rt0,rt2,rt1,rt3,rt13,rt0,rt1,rt3,rt0,rt1,rt0,rt3,rt420,rt421,(175456766,1488953),(108371755,2497922),rt886,rt887] [rt54,rt54,rt54,rt54,rt54,rt54,rt196,rt196,rt227,rt227,rt133,rt31,rt31,rt31,rt133,rt31,rt31,rt31,rt133,rt31,rt31,rt888,rt888,rt886,rt887],
quote90 11937 113673112260 5478213892 130396771 2048409 0 0 0 0 0 0 [rt9,rt0,rt0,rt0,rt0,rt6,rt3,rt2,rt2,rt6,rt2,rt4,rt2,rt1,rt0,rt0,rt2,rt2,rt1,rt171,rt55,rt2,rt226,rt105,rt106] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt25,rt2,rt16,rt10,rt10,rt10,rt16,rt10,rt10,rt10,rt16,rt10,rt56,rt110,rt110,rt105,rt106],
quote90 11937 121161079323 4546636189 169202148 1544726 0 0 0 0 0 0 [rt0,rt0,rt0,rt0,rt0,rt0,rt0,rt3,rt0,rt2,rt3,rt0,rt1,rt1,rt2,rt2,rt2,rt3,rt0,rt362,rt363,(175816536,1485971),(108593969,2492620),rt599,rt600] [rt47,rt47,rt47,rt47,rt47,rt47,rt172,rt172,rt0,rt0,rt117,rt24,rt24,rt24,rt117,rt24,rt24,rt24,rt117,rt24,rt24,rt601,rt601,rt599,rt600],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt0,rt2,rt2,rt4,rt6,rt118,rt4,rt2,rt4,rt0,rt1,rt11,rt2,rt6,rt1,rt2,rt6,rt1,rt0,rt364,rt55,rt494,rt226,rt105,rt106] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt25,rt25,rt16,rt10,rt10,rt10,rt16,rt10,rt10,rt10,rt16,rt10,rt56,rt110,rt110,rt105,rt106],
quote90 11937 121640868911 4461133498 171644316 1520549 0 0 0 0 0 0 [rt4,rt6,rt9,rt9,rt0,rt2,rt2,rt6,rt2,rt0,rt4,rt0,rt9,rt2,rt6,rt1,rt4,rt6,rt4,rt602,rt603,(178397019,1464585),(110187818,2454594),rt889,rt890] [rt70,rt70,rt70,rt70,rt70,rt70,rt268,rt268,(179778109,1453139),(179778109,1453139),rt173,rt57,rt57,rt57,rt173,rt57,rt57,rt57,rt173,rt57,rt604,rt891,rt891,rt889,rt890],
quote90 11937 128424140426 1390377894 202334887 1266199 0 0 0 0 0 0 [rt13,rt2,rt0,rt4,rt2,rt2,rt0,rt3,rt1,rt2,rt2,rt0,rt1,rt0,rt2,rt1,rt1,rt1,rt1,(125620962,2134928),(76844417,3576447),(190719976,1362458),(117799154,2285201),(131644974,2029600),(137184423,1946130)] [rt177,rt177,rt177,rt177,rt177,rt177,rt620,rt620,rt801,rt1,rt368,rt152,rt152,rt152,rt368,rt152,rt152,rt152,rt368,rt152,(126014467,2127368),(105901819,2556850),(109659167,2467206),(131644974,2029600),(137184423,1946130)],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt1,rt2,rt0,rt4,rt4,rt69,rt1,rt1,rt6,rt1,rt0,rt1,rt0,rt1,rt0,rt9,rt0,rt0,rt0,rt366,rt55,rt0,rt226,rt105,rt106] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt2,rt25,rt16,rt10,rt10,rt10,rt16,rt10,rt10,rt10,rt16,rt10,rt56,rt110,rt110,rt105,rt106],
quote90 11937 117293341802 5279507665 149515057 1769686 0 0 0 0 0 0 [rt3,rt2,rt2,(267314872,932996),rt4,(178209888,1466136),rt3,rt0,rt1,rt1,rt0,rt0,rt1,rt3,rt13,rt3,rt4,rt0,rt0,rt892,rt893,(176700792,1478643),(109140134,2479590),rt894,rt895] [rt134,rt134,rt134,rt134,rt134,rt134,rt422,rt422,rt423,rt423,rt269,rt112,rt112,rt112,rt269,rt112,rt112,rt112,rt269,rt112,rt896,rt897,rt897,rt894,rt895],
quote90 11937 117140287542 2614989801 148735999 1778589 0 0 0 0 0 0 [rt3,rt2,rt3,rt1,rt0,rt0,rt0,rt3,rt4,rt1,rt0,rt2,rt0,rt1,rt1,rt0,rt0,rt1,rt1,rt606,rt607,(178568967,1463160),(110294022,2452060),rt898,rt899] [rt71,rt71,rt71,rt71,rt71,rt71,rt270,rt270,rt300,rt300,rt175,rt58,rt58,rt58,rt175,rt58,rt58,rt58,rt175,rt58,rt608,(101860497,2663958),(102672644,2640401),rt898,rt899],
quote90 11937 115008066778 1531686522 135944316 1964816 0 0 0 0 0 0 [rt3,rt3,rt1,rt220,rt221,rt2,rt0,rt1,rt2,rt1,rt0,rt0,rt0,rt0,rt2,rt0,rt1,rt0,rt0,rt609,rt610,(175669058,1487193),(108502879,2494793),rt900,rt901] [rt19,rt19,rt19,rt19,rt19,rt19,rt271,rt271,rt301,rt301,rt176,rt59,rt59,rt59,rt176,rt59,rt59,rt59,rt176,rt59,rt611,(100896012,2691934),(101005270,2688765),rt900,rt901],
quote90 11937 114029101476 3706668520 151925961 1742138 0 0 0 0 0 0 [rt4,rt0,rt0,rt0,rt2,rt392,rt0,rt3,rt2,rt4,(244539526,1026162),rt2,rt3,rt1,rt2,rt1,rt2,rt3,rt4,(111625072,2420304),(64945577,4254139),(179292140,1457167),(110740693,2441403),(129786840,2057599),(135913210,1965285)] [rt35,rt35,rt35,rt35,rt35,rt35,rt632,rt632,rt633,rt633,rt370,rt153,rt153,rt153,rt370,rt153,rt153,rt153,rt370,rt153,(106501975,2542531),(102101018,2656981),(103088450,2628340),(129786840,2057599),(135913210,1965285)]]
private theorem success : checkAll p_27_25_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22086798690256156,40557794401193472,35913790360996992,48142461386132912,30746462402659388,44467148541233648,42674145071297840,50152506524070688⟩,⟨22086798451654732,37159614248478480,31489152787758500,43098116397523984,27885680401924752,40362708093595968,36423170817428336,45436346322041248⟩,⟨12962429552976574,28504022550848220,28170674428392036,35499286467668740,25875400967442476,33515514708755836,31593660319663736,37953663651165984⟩,⟨12962422736457574,26895324529286364,28170667611873036,34740704019014080,23264017501196584,32724689101469312,31593653503144736,37295340700333592⟩,⟨10348477453603558,25094085524957580,26788092587396596,33106618930654148,21277919934892584,30868387997605388,30391535474398932,35804509531223380⟩,⟨8896520539997669,25094084935911748,23500168971592156,31504111660469000,20035937245700272,30212216673031392,27992829640422324,34440787706478392⟩,⟨8061377418276159,22079732804232024,23500161783546668,30014581505659436,18925781297484996,27838518745207012,27647233170159128,32992651682025728⟩,⟨8061377233737651,22079732619693516,21570313553349348,29022725233442500,18020414123012420,27358619732253920,26141490005854096,32071246576472984⟩,⟨2786785224345353,20694654507638208,19640457363405436,27845948524606832,13998703435373946,26018283242197400,23883630386933892,30636474708071996⟩,⟨2786785053206069,18676866248240576,19640457192266152,26921385969106824,13998703264234662,24663964219585044,23883630215794608,29875590669762220⟩,⟨2786784766537245,18676865961571752,19640456905597328,26921385682438000,13998702977565838,24663963932916220,23883629929125784,29875590383093396⟩,⟨2203338590148837,16709515189749030,19640449519826500,26019929971915476,13929140830868124,23343495666959156,23883622543354956,29133721226831336⟩,⟨2203335571582625,16709512171182818,16734261346314012,24468191156321520,13060559868544928,22852086687118120,21817851988036476,27894570284684088⟩,⟨2203335344088461,10040005739625296,10921890808927294,17089213452813768,8717669922265843,15614097593100592,15357717271218332,20504451976562284⟩,⟨2940039418,4922483398884914,5373614220233685,10296094679079180,6137864629123248,11110828285267432,11511475909317516,16484439565461698⟩]
private theorem credit : claim92 p_27_25_24_0_0 mn introIndices startCap (flat92 51348554084477104) qs92 = true := by decide +kernel
private theorem amount : price p_27_25_24_0_0 lg 51348554084477104 ≤ 92996426463994425 := by decide +kernel
theorem cert : Cert p_27_25_24_0_0 vx1 92996426463994425 := approve _ lg mn tickets _ success 51348554084477104 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_27_25_24_0_0 92996426463994425 ≤ 96775522509115494 := by decide +kernel
end p_27_25_24_0_0_v
namespace p_27_25_25_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![409386999323,95561422595,6121027581,465960022],
![0,0,23392375884,0],
![1116245228561,0,0,0],
vx0,
vx0,
![0,45382573981,0,455841535],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,83275991613,8906384423,0],
![6385792909612,476677380054,102948449712,2756280609],
![0,15795683820,6930987486,0],
![33804119729130,581716792786,41018155005,0],
![23136688578751,140549070233,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1758905167384,113674059197,16762258208,562668055]
  | some i => match i.val with
    | 1 => vx17
    | 3 => ![767455443630,58268899848,12751569678,289861945]
    | 4 => vx34
    | 5 => ![1614577740874,113673920819,15386827296,568081390]
    | 7 => ![1614577740874,113673923685,15573434662,562668055]
    | 9 => ![1671638100754,120657807152,19663099115,543247020]
    | 10 => ![1614577740874,113673920819,15386827296,568081390]
    | 12 => ![1691322506968,121161874489,19965861782,536745570]
    | 13 => ![1614577740874,113673923685,16578821648,562668055]
    | 15 => ![1922518194724,127112977591,23219429111,468665732]
    | 16 => ![2744643483784,135226247193,27260363256,320231888]
    | 17 => ![1614577740874,113673923685,15954821773,562668055]
    | 18 => ![1756520886972,117003232329,17468043210,515211842]
    | 23 => ![2076720031594,121221463461,19791010323,440332005]
    | 24 => ![1792044511623,116366491869,17078072612,519023335]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt593,rt0,rt2,rt416,rt351,rt0,rt0,rt0,rt1,rt2,rt3,rt4,rt3,rt1,rt1,rt1,rt0,rt1,rt295,rt296,rt797,rt798,rt125,rt100] [rt44,rt44,rt44,rt44,rt44,rt44,rt48,rt48,rt167,rt167,rt86,rt20,rt20,rt20,rt86,rt20,rt20,rt20,rt86,rt20,rt20,rt329,rt329,rt125,rt100],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt4,rt594,rt2,rt1,rt352,rt353,rt3,rt186,rt0,rt0,rt1,rt0,rt0,rt2,rt1,rt3,rt2,rt0,rt2,rt354,rt355,(171617693,1520769),(106000533,2554495),rt189,rt190] [rt45,rt45,rt45,rt45,rt45,rt45,rt49,rt49,rt168,rt168,rt115,rt32,rt32,rt32,rt115,rt32,rt32,rt32,rt115,rt32,rt356,rt595,rt595,rt189,rt190],
quote90 11937 54816855342 8044308052 168390311 1554003 168390311 1554003 123057078 2184186 98351840 2765732 [rt1,(198304363,1299602),rt0,(186285913,1399206),rt2,rt357,rt2,rt493,rt0,rt0,rt616,rt0,rt1,rt2,rt0,rt0,rt1,rt1,rt0,rt358,rt418,(168471127,1553079),(104057040,2600863),rt596,rt597] [rt46,rt46,rt46,rt46,rt46,rt46,rt169,rt169,rt170,rt170,rt116,rt33,rt33,rt33,rt116,rt33,rt33,rt33,rt116,rt33,rt359,rt598,rt598,rt596,rt597],
quote90 11937 113673112260 5126234290 130396771 2048409 0 0 0 0 0 0 [rt4,rt4,rt4,rt9,rt6,rt360,rt0,rt4,rt6,rt4,rt4,rt0,rt6,rt2,rt11,rt4,rt4,rt6,rt4,rt171,rt55,rt494,rt226,rt105,rt106] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt25,rt25,rt16,rt10,rt10,rt10,rt16,rt10,rt10,rt10,rt16,rt10,rt56,(100162919,2713199),rt110,rt105,rt106],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt2,rt1,rt2,rt0,rt0,rt141,rt2,rt1,rt2,rt2,rt500,rt13,rt3,rt3,rt0,rt0,rt1,rt4,rt1,rt361,rt55,rt494,rt226,rt105,rt106] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt25,rt25,rt16,rt10,rt10,rt10,rt16,rt10,rt10,rt10,rt16,rt10,rt56,rt110,rt110,rt105,rt106],
quote90 11937 120657003487 4758402585 166636362 1574045 0 0 0 0 0 0 [rt2,rt2,rt0,rt0,rt0,(198617101,1297010),rt2,rt0,rt1,rt3,rt1,rt3,rt0,rt1,rt3,rt0,rt3,rt2,rt3,(115709371,2325350),(60951467,4542503),(175456133,1488958),(108371365,2497931),(129163117,2066998),(135486499,1971715)] [rt634,rt634,rt634,rt634,rt634,rt634,(66896777,4127597),(66896777,4127597),(171178402,1524410),(171178402,1524410),(102779676,2637296),rt436,rt436,rt436,(102779676,2637296),rt436,rt436,rt436,(102779676,2637296),rt436,rt436,(100882843,2692316),(100882843,2692316),(129163117,2066998),(135486499,1971715)],
quote90 11937 113673112260 5478213892 130396771 2048409 0 0 0 0 0 0 [rt6,rt0,rt0,(233133694,1090612),rt2,rt9,rt0,rt2,rt1,rt6,rt1,rt4,rt0,rt2,rt2,rt1,rt2,rt1,rt2,rt171,rt55,rt2,rt226,rt105,rt106] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt25,rt25,rt16,rt10,rt10,rt10,rt16,rt10,rt10,(90182501,3028211),rt16,rt10,rt56,(100162919,2713199),rt110,rt105,rt106],
quote90 11937 121161079323 4546636189 169202148 1544726 0 0 0 0 0 0 [rt0,rt0,rt0,rt0,rt0,rt0,rt2,rt3,rt0,rt2,rt3,rt2,rt1,rt2,rt0,rt0,rt2,rt3,rt0,rt362,rt363,(175816536,1485971),(108593969,2492620),rt599,rt600] [rt47,rt47,rt47,rt47,rt47,rt47,rt172,rt172,rt0,rt0,rt117,rt24,rt24,rt24,rt117,rt24,rt24,rt24,rt117,rt24,rt24,rt601,rt601,rt599,rt600],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt0,rt6,rt4,rt4,rt2,rt118,rt4,rt2,rt11,rt2,rt2,rt4,rt1,rt6,rt1,rt6,rt11,rt0,rt1,rt364,rt55,rt2,rt226,rt105,rt106] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt25,rt2,rt16,rt10,rt10,rt10,rt16,rt10,rt10,rt10,rt16,rt10,rt56,rt110,rt110,rt105,rt106],
quote90 11937 127112180614 4250288784 196774751 1312279 0 0 0 0 0 0 [rt11,rt6,rt9,rt9,rt0,rt2,rt0,rt4,rt0,rt2,rt9,rt0,rt4,rt0,rt6,rt0,rt2,rt4,rt9,(124077206,2164587),(65734145,4200008),(180049493,1450890),(111208477,2430243),(129909984,2055744),(135997456,1964016)] [rt635,rt635,rt635,rt635,rt635,rt635,(74961588,3665816),(74961588,3665816),(184610255,1413093),rt2,(110844488,2438927),rt501,rt501,rt501,(110844488,2438927),rt501,rt501,rt501,(110844488,2438927),rt501,(107795121,2511679),(103523909,2615708),(103523909,2615708),(129909984,2055744),(135997456,1964016)],
quote90 11937 135225380558 984715642 202924386 1261313 0 0 0 0 0 0 [rt0,rt2,rt2,rt0,rt1,rt1,rt2,rt1,rt0,rt2,rt0,rt2,rt3,rt1,rt1,rt1,rt1,rt0,rt1,(133585285,2000363),(81406810,3366566),(195101771,1326144),(120505592,2233205),(132357441,2018865),(137671846,1938786)] [rt2,rt2,rt2,rt2,rt2,rt2,rt911,rt911,(228625958,1116083),rt1,rt636,rt502,rt502,rt502,rt636,rt502,rt502,rt502,rt636,rt502,(133496175,2001706),(107376983,2521655),(112178589,2407098),(132357441,2018865),(137671846,1938786)],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt0,rt4,rt3,rt2,rt4,rt2,rt1,rt0,rt2,rt0,rt1,rt0,rt2,rt0,rt0,rt6,rt1,rt1,rt0,rt366,rt55,rt0,rt226,rt105,rt106] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt25,rt25,rt16,rt10,rt10,rt10,rt16,rt10,rt10,rt10,rt16,rt10,rt56,rt110,rt110,rt105,rt106],
quote90 11937 117002410693 5289166529 148034194 1786608 0 0 0 0 0 0 [rt1,rt4,rt3,rt3,rt0,rt2,rt1,rt0,rt3,rt3,rt0,rt1,rt0,rt1,rt3,rt1,rt0,rt0,rt0,(110544534,2446083),(62569640,4421510),(177010252,1476078),(109331274,2475029),(129415812,2063190),(135659376,1969110)] [rt637,rt637,rt637,rt637,rt637,rt637,(69625429,3957650),(69625429,3957650),(175722940,1486747),(175722940,1486747),(105508328,2566238),rt503,rt503,rt503,(105508328,2566238),rt503,rt503,rt503,(105508328,2566238),rt503,(102605761,2642341),(101470930,2675258),(101776422,2666397),(129415812,2063190),(135659376,1969110)],
quote90 11937 121220596402 2390095783 167720354 1561658 0 0 0 0 0 0 [rt3,rt0,rt3,rt0,rt1,rt4,rt1,rt3,rt2,rt0,rt1,rt1,rt0,rt0,rt1,rt1,rt0,rt0,rt2,(116010339,2319568),(68673785,4016921),(182872770,1427492),(112952288,2388639),(130369041,2048826),(136311513,1959283)] [rt638,rt638,rt638,rt638,rt638,rt638,(79918569,3430532),(79918569,3430532),(192866050,1344672),(192866050,1344672),(115801468,2323581),rt504,rt504,rt504,(115801468,2323581),rt504,rt504,rt504,(115801468,2323581),rt504,(112615733,2396668),(102977093,2631570),(105147222,2574853),(130369041,2048826),(136311513,1959283)],
quote90 11937 116365709516 1443234490 144729358 1832441 0 0 0 0 0 0 [rt13,(275452730,904384),rt1,rt3,(233946156,1086021),rt2,rt1,rt0,rt0,rt0,rt0,rt2,rt0,rt1,rt0,rt0,rt0,rt1,rt0,(109626956,2467975),(63246845,4373805),(177660650,1470688),(109732996,2465445),(129521565,2061596),(135731726,1968020)] [rt639,rt639,rt639,rt639,rt639,rt639,(70767368,3893484),(70767368,3893484),(177624828,1470985),(177624828,1470985),(106650267,2538993),rt11,rt11,rt11,(106650267,2538993),rt11,rt11,rt11,(106650267,2538993),rt11,(103716285,2610128),(101243587,2681852),(102150385,2655549),(129521565,2061596),(135731726,1968020)],
quote90 11937 113673112260 2742779795 142052965 1872770 0 0 0 0 0 0 [rt0,rt2,rt1,rt0,rt0,rt348,rt4,rt3,rt2,rt0,(238534301,1060095),rt2,rt13,rt2,rt1,rt4,rt1,rt1,rt2,(108883863,2485704),(62615092,4418308),(177053905,1475716),(109358237,2474386),(129422910,2063083),(135664232,1969037)] [rt26,rt26,rt26,rt26,rt26,rt26,rt640,rt640,rt641,rt641,rt371,rt10,rt10,rt10,rt371,rt10,rt10,rt10,rt371,rt10,(102680296,2640179),rt110,(101801522,2665669),(129422910,2063083),(135664232,1969037)]]
private theorem success : checkAll p_27_25_25_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨20216311529957856,38687307240895184,34043303200698696,46271974225834624,28875975242361096,42596661380935344,40803657910999536,48282019363772384⟩,⟨20216311291362152,35289127088185912,29618665627465928,41227629237231408,26015193241632176,38492220933303376,34552683657135756,43565859161748688⟩,⟨11082476684553210,26634627587647664,26300187268099456,33628799307376072,24004913807149900,31645027548463256,29723173159371164,36083176490873408⟩,⟨11082471853055174,25024838715303008,26300182436601420,32870218843742388,21393532325924972,30854203926197696,29723168327873128,35424855525061988⟩,⟨8477995047507053,23223603118861076,24916749662379100,31236027014524848,19407437528796080,28997782672084388,28521053068302420,33934015950633728⟩,⟨7025561733168970,23223602626972612,21628998247516224,29633541743503628,18165454936761132,28341625412784176,26122269102490360,32570265728088600⟩,⟨6180322271118536,20209163843974852,21628993083768916,28143901803597228,17055222783851214,25967949784949840,25776627719129656,31122112815740448⟩,⟨6180322086580028,20209163659436344,19697909047649112,27152059374105924,16148980889918318,25488050771996748,24270740011845324,30200693679165844⟩,⟨916235524845085,18491583917499972,17249184264729870,24079301009145920,12128153735873678,24147698432411852,22012582770424448,28765887862694280⟩,⟨916234854225865,16511262301229498,17249183594110650,22768967108338664,12128153065254458,22764140784646208,22012582099805228,28004951407030572⟩,⟨916233746884237,16511261193887870,17249182486769022,22768966000997036,12128151957912830,22764139677304580,22012580992463600,28004950299688944⟩,⟨332701396216881,14580443775579560,17249177990470686,22085559736270468,12058503636936166,21447298606224408,22012576496165264,27263033412972232⟩,⟨332697887272465,14580440266635144,14429761715817304,20834703567210900,11189922184234768,20938639183898888,19914760908593872,25889367643469184⟩,⟨332697469553979,7970517648733630,8790935766680881,14426284013785012,6847032047731360,13667239749548744,13371269307351398,18277436621516760⟩,⟨7889087342,4710708435721255,4447999532279591,9158700078913502,5109875977570435,9867779043318076,9557867620762684,14315770686510324⟩]
private theorem credit : claim92 p_27_25_25_0_0 mn introIndices startCap (flat92 49478066923955840) qs92 = true := by decide +kernel
private theorem amount : price p_27_25_25_0_0 lg 49478066923955840 ≤ 91084700957112126 := by decide +kernel
theorem cert : Cert p_27_25_25_0_0 vx1 91084700957112126 := approve _ lg mn tickets _ success 49478066923955840 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_27_25_25_0_0 91084700957112126 ≤ 94681985742377827 := by decide +kernel
end p_27_25_25_0_0_v
namespace p_27_25_8_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![409386999323,95561422595,12291396024,465960022],
![0,45382573981,10766505197,0],
vx12,
vx0,
vx33,
![0,0,0,528900558],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,664498486012,8610221853,2349327446],
![10390715964160,0,158175819168,0],
vx0,
![31297819838112,494997040249,0,0],
![22909134300221,138519392245,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1881153155624,114030140047,17927271847,480101610]
  | some i => match i.val with
    | 1 => ![339162358799,51041092155,8669967027,546762869]
    | 3 => ![767455443631,58268899848,12751569677,278809628]
    | 4 => ![595596400802,54817640343,11113764177,364869780]
    | 5 => ![1614577740875,113673920819,15386827296,562667710]
    | 7 => ![1614577740875,113673920819,15573434422,562667710]
    | 9 => ![1671672699485,120658672043,19663630966,543235628]
    | 10 => ![1614577740875,113673920819,15386827296,562667710]
    | 12 => ![1691322519137,121161874489,19965861782,536940845]
    | 13 => ![1614577740875,113673920819,16578821647,562667710]
    | 15 => ![1832263341719,121641656450,20254037622,494739055]
    | 16 => ![2505318738624,128424952787,23875525097,354598882]
    | 17 => ![1614577740875,113673920819,15954821772,562667710]
    | 18 => ![1739687420375,117280725955,17634737326,522459900]
    | 23 => ![1841654745261,117141092573,17550856200,491928315]
    | 24 => ![1683267640865,115008858605,16041437622,539405958]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt802,rt2,(193158307,1342250),rt613,rt4,rt351,rt0,rt258,rt0,rt1,rt2,rt3,rt0,rt13,rt3,rt0,rt1,rt0,rt1,rt295,rt296,rt1,rt800,rt140,rt157] [rt44,rt44,rt44,rt44,rt44,rt44,rt48,rt48,rt167,rt167,rt86,rt20,rt20,rt20,rt86,rt20,rt20,rt20,rt86,rt20,rt20,rt330,rt330,rt140,rt157],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt0,rt594,rt0,rt1,rt352,rt353,rt13,rt1,rt2,rt2,rt0,rt0,rt1,rt0,rt0,rt3,rt2,rt0,rt0,rt354,rt355,(244943759,1023878),(151290747,1749396),rt272,rt273] [rt45,rt45,rt45,rt45,rt45,rt45,rt49,rt49,rt168,rt168,rt115,rt32,rt32,rt32,rt115,rt32,rt32,rt32,rt115,rt32,rt356,rt614,rt614,rt272,rt273],
quote90 11937 54816855342 8044308052 168390311 1554003 168390311 1554003 123057078 2184186 98351840 2765732 [rt417,rt2,rt1,(186285913,1399206),rt615,rt357,rt1,rt493,rt2,rt2,rt616,rt2,rt3,rt4,rt0,rt2,rt2,rt3,rt0,rt358,rt418,(241797192,1041658),(149347254,1771604),rt274,rt275] [rt46,rt46,rt46,rt46,rt46,rt46,rt169,rt169,rt170,rt170,rt116,rt33,rt33,rt33,rt116,rt33,rt33,rt33,rt116,rt33,rt359,rt617,rt617,rt274,rt275],
quote90 11937 113673112260 5126234290 130396771 2048409 0 0 0 0 0 0 [rt4,rt4,rt6,rt6,rt11,rt4,rt2,rt6,rt4,rt1,rt4,rt2,rt2,rt2,rt9,rt6,rt9,rt6,rt4,rt171,rt55,rt902,rt234,rt41,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt25,rt25,rt16,rt10,rt10,rt10,rt16,rt10,rt10,rt10,rt16,rt10,rt56,rt107,rt107,rt41,rt36],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt1,rt0,rt2,rt2,rt0,rt141,rt1,rt4,rt0,rt0,rt500,rt1,rt2,rt3,rt2,rt1,rt2,rt0,rt1,rt361,rt55,rt1,rt234,rt41,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt25,rt25,rt16,rt10,rt10,rt10,rt16,rt10,rt10,rt10,rt16,rt10,rt56,rt107,rt107,rt41,rt36],
quote90 11937 120657888722 4758370303 166640868 1573993 0 0 0 0 0 0 [rt0,rt0,rt0,rt2,rt2,rt419,rt0,rt0,rt1,rt13,rt3,rt13,rt4,rt3,rt3,rt4,rt3,rt0,rt3,rt420,rt421,(248782831,1002185),(153661970,1722300),rt276,rt277] [rt54,rt54,rt54,rt54,rt54,rt54,rt196,rt196,rt227,rt227,rt133,rt31,rt31,rt31,rt133,rt31,rt31,rt31,rt133,rt31,rt31,rt618,rt618,rt276,rt277],
quote90 11937 113673112260 5478213892 130396771 2048409 0 0 0 0 0 0 [rt4,rt1,rt3,rt0,rt0,rt4,rt1,rt4,rt1,rt2,rt2,rt4,rt1,rt1,rt2,rt2,rt0,rt0,rt2,rt171,rt55,rt1,rt234,rt41,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt25,rt25,rt16,rt10,rt10,rt10,rt16,rt10,rt10,rt10,rt16,rt10,rt56,rt107,rt107,rt41,rt36],
quote90 11937 121161079323 4546636189 169202148 1544726 0 0 0 0 0 0 [rt2,rt0,rt0,rt2,rt0,rt0,rt0,rt1,rt1,rt0,rt1,rt1,rt3,rt1,rt2,rt2,rt2,rt3,rt0,rt362,rt363,rt1,(153884184,1719761),rt278,rt279] [rt47,rt47,rt47,rt47,rt47,rt47,rt172,rt172,rt2,(172232289,1515676),rt117,rt24,rt24,rt24,rt117,rt24,rt24,rt24,rt117,rt24,rt24,rt619,rt619,rt278,rt279],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt1,rt4,rt6,rt9,rt11,rt118,rt9,rt4,rt9,rt2,rt1,rt9,rt0,rt2,rt0,rt6,rt2,rt0,rt0,rt364,rt55,rt0,rt234,rt41,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt25,rt2,rt16,rt10,rt10,rt10,rt16,rt10,rt10,rt10,rt16,rt10,rt56,rt107,rt107,rt41,rt36],
quote90 11937 121640868911 4461133498 171644316 1520549 0 0 0 0 0 0 [rt4,rt6,rt9,rt9,rt0,rt0,rt2,rt6,rt0,rt2,rt2,rt0,rt21,rt2,rt6,rt4,rt6,rt9,rt9,rt602,rt603,rt3,(155478032,1701549),rt424,rt425] [rt70,rt70,rt70,rt70,rt70,rt70,rt268,rt268,rt0,(179778109,1453139),rt173,rt57,rt57,rt57,rt173,rt57,rt57,rt57,rt173,rt57,rt604,rt903,rt903,rt424,rt425],
quote90 11937 128424140426 1390377894 202334887 1266199 0 0 0 0 0 0 [rt1,rt1,rt1,rt0,rt1,rt0,rt4,rt3,rt1,rt1,rt2,rt2,rt1,rt2,rt0,rt2,rt2,rt0,rt4,(125620962,2134928),(76844417,3576447),rt3,(163089369,1614576),rt904,rt905] [rt177,rt177,rt177,rt177,rt177,rt177,rt620,rt620,rt801,rt801,rt368,rt152,rt152,rt152,rt368,rt152,rt152,rt152,rt368,rt152,(126014467,2127368),rt906,rt906,rt904,rt905],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt2,rt6,rt1,rt4,rt6,rt69,rt1,rt0,rt9,rt0,rt1,rt1,rt1,rt2,rt0,rt0,rt1,rt2,rt1,rt366,rt55,rt2,rt234,rt41,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt25,rt2,rt16,rt10,rt10,rt10,rt16,rt10,rt10,rt10,rt16,rt10,rt56,rt107,rt107,rt41,rt36],
quote90 11937 117279942931 5279952505 149446856 1770466 0 0 0 0 0 0 [rt0,rt2,rt1,rt3,rt1,(178128598,1466810),rt13,rt0,rt3,rt1,rt0,rt3,rt0,rt3,rt13,rt3,rt2,rt0,rt0,(110936755,2436725),(62248731,4444116),(250028112,995148),(154431123,1713512),(133827082,1996720),(138213827,1930619)] [rt642,rt642,rt642,rt642,rt642,rt642,(69084295,3991353),(69084295,3991353),rt0,(174821688,1494216),(104967194,2579148),rt505,rt505,rt505,(104967194,2579148),rt505,rt505,rt505,(104967194,2579148),rt505,(102079513,2657605),(109512866,2470697),(109512866,2470697),(133827082,1996720),(138213827,1930619)],
quote90 11937 117140287542 2614989801 148735999 1778589 0 0 0 0 0 0 [rt13,rt0,rt1,rt0,rt0,rt0,rt1,rt3,rt0,rt1,rt4,rt0,rt0,rt1,rt3,rt2,rt2,rt2,rt1,rt606,rt607,rt3,(155584236,1700335),rt426,rt427] [rt71,rt71,rt71,rt71,rt71,rt71,rt270,rt270,rt300,rt300,rt175,rt58,rt58,rt58,rt175,rt58,rt58,rt58,rt175,rt58,rt608,rt907,rt907,rt426,rt427],
quote90 11937 115008066778 1531686522 135944316 1964816 0 0 0 0 0 0 [rt3,(258732812,963170),rt3,rt1,rt221,rt2,rt0,rt0,rt0,rt0,rt0,rt0,rt1,rt2,rt4,rt0,rt2,rt1,rt0,rt609,rt610,(248995124,1000985),(153793093,1720802),rt428,rt429] [rt19,rt19,rt19,rt19,rt19,rt19,rt271,rt271,rt301,rt301,rt176,rt59,rt59,rt59,rt176,rt59,rt59,rt59,rt176,rt59,rt611,rt908,rt908,rt428,rt429],
quote90 11937 114029101476 3706668520 151925961 1742138 0 0 0 0 0 0 [rt1,rt1,rt0,rt0,rt1,rt392,rt0,rt3,rt2,rt1,(244539526,1026162),rt2,rt1,rt1,rt2,rt2,rt4,rt3,rt2,(111625072,2420304),(64945577,4254139),rt3,(156030908,1695231),rt912,rt913] [rt35,rt35,rt35,rt35,rt35,rt35,rt632,rt632,rt633,rt633,rt370,rt153,rt153,rt153,rt370,rt153,rt153,rt153,rt370,rt153,(106501975,2542531),(110647332,2443631),(110647332,2443631),rt912,rt913]]
private theorem success : checkAll p_27_25_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22086792890888392,40557788601825712,35913784561629228,48142455586765152,30746456603291624,44467142741865880,42674139271930072,50152500724702920⟩,⟨22086792652622296,37159608449446048,31489146988726064,43098110598491544,27885674602892316,40362702294563528,36423165018395896,45436340523008816⟩,⟨12962423754031336,28504016751902980,28170668629446804,35499280668723420,25875395168497244,33515508909810604,31593654520718504,37953657852220744⟩,⟨12962420441432952,26895322234261740,28170665316848420,34740701723989388,23264015206171968,32724686806444696,31593651208120120,37295338405308976⟩,⟨10348478872156642,25094086943510664,26788094005949676,33106620349207168,21277921353445668,30868389416158472,30391536892952016,35804510949776452⟩,⟨8896521958575626,25094086354489780,23500170390170200,31504113079046996,20035938664278316,30212218091609436,27992831059000368,34440789125056424⟩,⟨8061382551665678,22079737937621560,23500166916936204,30014586639048932,18925786430874532,27838523878596548,27647238303548664,32992656815415252⟩,⟨8061382330766198,22079737716722080,21570318650377908,29022730330471032,18020419220040980,27358624829282484,26141495102882668,32071251673501568⟩,⟨2786794622936037,20694663906228876,19640466761996100,27845957923197472,13998712833964630,26018292640788068,23883639785524560,30636484106662668⟩,⟨2786794438852957,18676875633887448,19640466577913020,26921395354753676,13998712649881550,24663973605231920,23883639601441480,29875600055409096⟩,⟨2786794217323741,18676875412358232,19640466356383804,26921395133224460,13998712428352334,24663973383702704,23883639379912264,29875599833879880⟩,⟨2203351765060407,16709528364660596,19640462694738060,26019943146827016,13929154005779694,23343508841870724,23883635718266520,29133734401742904⟩,⟨2203348405814219,16709525005414408,16734274180545598,24468203990553092,13060572702776522,22852099521349712,21817864822268064,27894583118915676⟩,⟨2203348271662839,10040018667199696,10921903736501666,17089226380388106,8717682849840220,15614110520674968,15357730198792716,20504464904136652⟩,⟨15871732322,4922496330577818,5373627151926589,10296107610772084,6137877560816152,11110841216960336,11511488841010420,16484452497154602⟩]
private theorem credit : claim92 p_27_25_8_0_0 mn introIndices startCap (flat92 51348545024410680) qs92 = true := by decide +kernel
private theorem amount : price p_27_25_8_0_0 lg 51348545024410680 ≤ 93321081467240999 := by decide +kernel
theorem cert : Cert p_27_25_8_0_0 vx1 93321081467240999 := approve _ lg mn tickets _ success 51348545024410680 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_27_25_8_0_0 93321081467240999 ≤ 97100177512362068 := by decide +kernel
end p_27_25_8_0_0_v
namespace p_27_25_9_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![409386999323,95561422595,2301275269,465960022],
![0,0,27212128196,0],
vx12,
vx0,
![0,0,0,455841535],
vx16,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,83275991613,7546145937,0],
![10390715964161,578554326172,118845190073,2419638992],
vx0,
![31297819838112,636184600721,40394705011,0],
vx5] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1758905167384,115291871519,16762258208,519452872]
  | some i => match i.val with
    | 1 => ![339162358798,51041109131,8669967027,546762869]
    | 3 => ![767455443631,58268899848,12751569678,278809628]
    | 4 => ![595596400801,54817640343,11113764178,364869916]
    | 5 => ![1614577626496,113673920819,15386827296,562668782]
    | 7 => ![1614577740874,113673920819,15573434423,562668782]
    | 9 => ![1671672699484,120658672043,19663630967,545572722]
    | 10 => ![1614577740874,113673920819,15386827296,562668782]
    | 12 => ![1691322519136,121161874489,19965861870,539688322]
    | 13 => ![1614577740874,113673920819,16578821648,562668782]
    | 15 => ![1941333262597,126739638395,23032722983,464828112]
    | 16 => ![2744643475594,138357066155,28620601223,320231888]
    | 17 => ![1614577740874,113673920819,15954821773,562668782]
    | 18 => ![1769043125623,116749302238,17315532024,516416772]
    | 23 => ![2102584429774,121281227753,20037496396,426801556]
    | 24 => ![1727013871984,115549796194,16458336083,529002502]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt802,rt4,rt2,rt613,rt416,rt351,rt4,rt2,rt1,rt3,rt550,rt3,rt0,rt3,rt3,rt1,rt0,rt2,rt2,rt295,rt296,(237102148,1068188),rt800,rt140,rt157] [rt44,rt44,rt44,rt44,rt44,rt44,rt48,rt48,rt167,rt167,rt86,rt20,rt20,rt20,rt86,rt20,rt20,rt20,rt86,rt20,rt20,rt330,rt330,rt140,rt157],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt2,rt594,rt2,(211101148,1215109),rt352,rt353,rt1,rt186,rt0,rt1,rt0,rt0,rt0,rt2,rt0,rt3,rt0,rt0,rt0,rt354,rt355,(244943759,1023878),(151290747,1749396),rt272,rt273] [rt45,rt45,rt45,rt45,rt45,rt45,rt49,rt49,rt168,rt168,rt115,rt32,rt32,rt32,rt115,rt32,rt32,rt32,rt115,rt32,rt356,rt614,rt614,rt272,rt273],
quote90 11937 54816855342 8044308052 168390311 1554003 168390311 1554003 123057078 2184186 98351840 2765732 [rt417,rt0,rt1,(186285913,1399206),rt615,rt357,rt2,rt493,rt2,rt0,rt1,rt0,rt1,rt2,rt0,rt0,rt0,rt3,rt0,rt358,(53287300,5215322),(241797192,1041658),(149347254,1771604),rt274,rt275] [rt46,rt46,rt46,rt46,rt46,rt46,rt169,rt169,rt170,rt170,rt116,rt33,rt33,rt33,rt116,rt33,rt33,rt33,rt116,rt33,rt359,rt617,rt617,rt274,rt275],
quote90 11937 113673112260 5126234290 130396771 2048409 0 0 0 0 0 0 [rt6,rt11,rt21,rt6,rt6,rt360,rt1,rt4,rt9,rt1,rt9,rt2,rt6,rt2,rt6,rt4,rt6,rt9,rt4,rt171,rt55,rt0,rt234,rt140,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt25,rt25,rt16,rt10,rt10,rt10,rt16,rt10,rt10,rt10,rt16,rt10,rt56,rt107,rt107,rt140,rt36],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt2,rt0,rt0,rt1,rt4,rt141,rt1,rt1,rt2,rt2,rt500,rt1,rt1,rt1,rt0,rt1,rt0,rt1,rt2,rt361,rt55,rt902,rt234,rt41,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt25,rt25,rt16,rt10,rt10,rt10,rt16,rt10,rt10,rt10,rt16,rt10,rt56,rt107,rt107,rt41,rt36],
quote90 11937 120657888722 4758370303 166640868 1573993 0 0 0 0 0 0 [rt2,rt2,rt0,rt0,rt0,rt419,rt1,rt1,rt1,rt1,rt3,rt3,rt4,rt3,rt3,rt0,rt3,rt2,rt3,rt420,rt421,(248782831,1002185),(153661970,1722300),rt276,rt277] [rt54,rt54,rt54,rt54,rt54,rt54,rt196,rt196,rt227,rt227,rt133,rt31,rt31,rt31,rt133,rt31,rt31,rt31,rt133,rt31,rt31,rt618,rt618,rt276,rt277],
quote90 11937 113673112260 5478213892 130396771 2048409 0 0 0 0 0 0 [rt6,rt0,rt0,rt1,rt4,rt2,rt1,rt2,rt0,rt2,rt1,rt9,rt2,rt0,rt0,rt2,rt2,rt2,rt1,rt171,rt55,rt2,rt234,rt41,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt25,rt25,rt16,rt10,rt10,rt10,rt16,rt10,rt10,rt10,rt16,rt10,rt56,rt107,rt107,rt41,rt36],
quote90 11937 121161079323 4546636189 169202148 1544726 0 0 0 0 0 0 [rt2,rt0,rt0,rt0,rt2,(201675311,1271665),rt0,rt1,rt1,rt0,rt3,rt2,rt1,rt2,rt1,rt0,rt0,rt3,rt2,rt362,rt363,(249142602,1000152),(153884184,1719761),rt278,rt279] [rt47,rt47,rt47,rt47,rt47,rt47,rt172,rt172,rt2,rt0,rt117,rt24,rt24,rt24,rt117,rt24,rt24,rt24,rt117,rt24,rt24,rt619,rt619,rt278,rt279],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt2,rt11,rt4,rt9,rt4,rt2,rt9,rt2,rt9,rt0,rt1,rt6,rt0,rt2,rt0,rt4,rt2,rt0,rt0,rt364,rt55,rt0,rt234,rt41,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt25,rt25,rt16,rt10,rt10,rt10,rt16,rt10,rt10,rt10,rt16,rt10,rt56,rt107,rt107,rt41,rt36],
quote90 11937 126738834516 4264676203 195192495 1325392 0 0 0 0 0 0 [rt9,rt6,rt6,rt6,rt0,rt0,rt2,rt2,rt0,rt4,rt6,rt0,rt11,rt2,rt9,rt2,rt11,rt6,rt6,(123637898,2173027),(66092829,4177669),rt1,(156711464,1687455),rt914,rt915] [rt9,rt9,rt9,rt9,rt9,rt9,rt916,rt916,rt0,(185617596,1404744),rt643,rt506,rt506,rt506,rt643,rt506,rt506,rt506,rt643,rt506,(108383314,2497646),(111129940,2432116),(111129940,2432116),rt914,rt915],
quote90 11937 138356262056 797973163 242547396 1037419 0 0 0 0 0 0 [rt3,rt1,rt0,rt4,rt0,rt1,rt1,rt1,rt2,rt2,rt2,rt0,rt1,rt2,rt0,rt4,rt4,rt1,rt1,(136785847,1952136),(81406810,3366566),rt1,(165795806,1583650),(136818824,1951639),(140260581,1899778)] [rt2,rt2,rt2,rt2,rt2,rt2,rt911,rt911,(228625958,1116083),rt1,rt636,rt507,rt507,rt507,rt636,rt507,rt507,rt507,rt636,rt507,(133496175,2001706),(117571986,2289566),(117571986,2289566),(136818824,1951639),(140260581,1899778)],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt0,rt6,rt0,rt2,rt4,rt2,rt0,rt1,rt0,rt1,rt2,rt0,rt3,rt1,rt2,rt4,rt0,rt0,rt2,rt366,rt55,rt2,rt234,rt41,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt25,rt2,rt16,rt10,rt10,rt10,rt16,rt10,rt10,rt10,rt16,rt10,rt56,rt107,rt107,rt41,rt36],
quote90 11937 116748491639 5297596599 146741726 1802118 0 0 0 0 0 0 [rt1,rt1,rt1,(262356493,950429),rt0,(174904302,1493531),rt1,rt0,rt13,rt3,rt0,rt1,rt0,rt1,rt3,rt3,rt4,rt2,rt0,(110185684,2454645),(62808356,4404694),(250565584,992111),(154763096,1709718),(133914473,1995403),(138273615,1929718)] [rt644,rt644,rt644,rt644,rt644,rt644,(70027964,3933872),(70027964,3933872),(176393358,1481191),(176393358,1481191),(105910863,2556634),rt508,rt508,rt508,(105910863,2556634),rt508,rt508,rt508,(105910863,2556634),rt508,(102997222,2630986),(109748280,2465080),(109748280,2465080),(133914473,1995403),(138273615,1929718)],
quote90 11937 121280345090 2386802620 169809221 1537789 0 0 0 0 0 0 [rt3,rt0,rt3,rt1,rt1,rt0,rt1,rt1,rt0,rt0,rt1,rt3,rt2,rt2,rt2,rt1,rt1,rt1,rt0,(116590306,2308426),(69166854,3986211),rt3,(158534994,1666617),(134907422,1980441),(138952925,1919482)] [rt645,rt645,rt645,rt645,rt645,rt645,(80750009,3393370),(80750009,3393370),(194250804,1333196),(194250804,1333196),(116632908,2307607),rt509,rt509,rt509,(116632908,2307607),rt509,rt509,rt509,(116632908,2307607),rt509,(113424300,2377377),(112423073,2401265),(112423073,2401265),(134907422,1980441),(138952925,1919482)],
quote90 11937 115549008464 1496443530 139477353 1911580 0 0 0 0 0 0 [rt1,rt3,rt1,(249368674,998874),(225456614,1133992),(166245756,1578508),rt0,rt0,rt0,rt1,rt2,rt4,rt0,rt2,rt1,rt0,rt0,rt1,rt1,(108168752,2502765),(62007129,4461136),rt1,(154287803,1715149),(133789353,1997288),(138188015,1931008)] [rt646,rt646,rt646,rt646,rt646,rt646,(68676891,4016727),(68676891,4016727),(174143162,1499839),(174143162,1499839),(104559790,2588868),rt510,rt510,rt510,(104559790,2588868),rt510,rt510,rt510,(104559790,2588868),rt510,(101683318,2669097),(109411232,2473122),(109411232,2473122),(133789353,1997288),(138188015,1931008)],
quote90 11937 115291076062 2652737025 142052965 1872770 0 0 0 0 0 0 [rt0,rt1,rt1,rt0,rt0,rt348,rt1,rt3,rt2,rt2,(238534301,1060095),rt2,rt1,rt4,rt0,rt2,rt2,rt3,rt0,(108883863,2485704),(62615092,4418308),rt1,(154648451,1711028),rt917,rt918] [rt26,rt26,rt26,rt26,rt26,rt26,rt640,rt640,rt641,rt641,rt371,rt511,rt511,rt511,rt371,rt511,rt511,rt511,rt371,rt511,(102680296,2640179),(109666981,2467020),(109666981,2467020),rt917,rt918]]
private theorem success : checkAll p_27_25_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨20216149063993444,38687144774930784,34043140734734288,46271811759870208,28875812776396688,42596498914970944,40803495445035136,48281856897807984⟩,⟨20216148825392032,35288964622215788,29618503161495808,41227466771261296,26015030775662056,38492058467333272,34552521191165640,43565696695778568⟩,⟨18220499404541320,25810291810707220,26300024802129340,33628636841405968,24004751341179780,31644865082493148,29723010693401044,36083014024903296⟩,⟨11091775466895220,25024677259724008,26300020342310672,32870056749451648,21393370231634224,30854041831906952,29723006233582376,35424693430771232⟩,⟨8477831942746746,23223440014100768,24917447076539780,31235973419797276,19407274424035772,28997742486748568,28520889963542120,33933864020366568⟩,⟨7025875029140655,23223439425054928,21629523460735296,29633466149612104,18165291734843416,28341571162174540,26122184129565468,32570142195621532⟩,⟨6190733535756621,20209088921712492,21629517901027132,28143937623139872,17055137414965466,25967874862687480,25776589287639596,31122007799506192⟩,⟨6190733311752321,20209088697708192,19699669631364016,27152081311457148,16149770201027096,25487975810268596,24270846083868780,30200602654487684⟩,⟨916142974512532,18388428921294316,17108045935005564,23891655396005816,12128061185541124,24113806657118424,22012988137101052,28765832458239164⟩,⟨916140973850772,16419718644938834,17108043934343804,22627827448571816,12128059184879364,22733159026478300,22012986136439292,28004946590406916⟩,⟨916140535044404,16419718206132466,17108043495537436,22627827009765448,12128058746072996,22733158587671932,22012985697632924,28004946151600552⟩,⟨332696212354328,14500222105258590,17108037963464940,21944419709264720,12058498453073616,21420140694258616,22012980165560428,27263078849036828⟩,⟨332691967924603,14500217860828866,14312143427183448,20703715864167308,11189916264886908,20907549887680740,19906358435084176,25875508192540848⟩,⟨332691641785989,8699744977088141,8720362517341294,14332023649784698,6847026219963370,13637269903030742,13340013751456512,18231140288097824⟩,⟨2095471270,4684279152312443,4482663467014130,9166940523855302,5109870183954363,9841349759909264,9592531555497222,14324011131452124⟩]
private theorem credit : claim92 p_27_25_9_0_0 mn introIndices startCap (flat92 49477904982636368) qs92 = true := by decide +kernel
private theorem amount : price p_27_25_9_0_0 lg 49477904982636368 ≤ 91411613072794388 := by decide +kernel
theorem cert : Cert p_27_25_9_0_0 vx1 91411613072794388 := approve _ lg mn tickets _ success 49477904982636368 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_27_25_9_0_0 91411613072794388 ≤ 95008897858060089 := by decide +kernel
end p_27_25_9_0_0_v
namespace p_27_26_24_0_0_v
private def lg : Ledger := ⟨vx1,vx24,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![624884060127,108455901454,29999878528,437015400],
vx0,
![1114570373841,38104536253,0,0],
vx0,
vx0,
![0,0,0,631813311],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,566261089628,5464971431,0],
![6385792909612,0,105512485481,2634883151],
![0,1892998858,3874168034,0],
![33804119729130,593601990065,44952351682,0],
![23136688578751,130642398825,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1617035555120,106233338215,18469748682,464366019]
  | some i => match i.val with
    | 1 => ![339162323400,51041100438,8669967003,546762873]
    | 3 => ![738978235258,59395480719,13236652540,259662526]
    | 4 => ![579802635718,54741731620,11418553598,328538437]
    | 5 => ![1347123826539,103893867596,15386824228,562668364]
    | 7 => ![1347123826539,103893867596,15573434335,562668364]
    | 9 => ![1379015258539,112211546096,17476963557,549468654]
    | 10 => ![1347123826539,103893867596,15386824228,562668364]
    | 12 => ![1393357452950,113390716367,18185203904,543791166]
    | 13 => ![1347123826539,103893867596,16578821642,562668364]
    | 15 => ![1514378557539,116252666469,19904173972,498376246]
    | 16 => ![2080504197332,122608577574,23289078733,363435692]
    | 17 => ![1347123826539,103893867596,15954821685,562668364]
    | 18 => ![1441352771054,110570758919,16463105452,524792158]
    | 23 => ![1522628830539,112069175329,17391437492,495644109]
    | 24 => ![1342911537539,109111824780,15338711935,564680954]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(187291983,1390868),(151041910,1752239),(183619580,1421303),(141887851,1875258),(128282171,2083801),(94591874,2875395),rt1,rt549,rt1,rt0,rt550,rt2,rt4,rt2,rt0,rt0,rt0,rt1,rt0,rt295,rt296,rt797,rt798,rt125,rt100] [rt120,rt120,rt120,rt120,rt120,rt120,rt256,rt256,rt815,rt815,rt86,rt20,rt20,rt20,rt86,rt20,rt20,rt20,rt86,rt20,rt20,rt329,rt329,rt125,rt100],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt0,rt1,rt0,(211080056,1215229),(190839507,1361467),(140720011,1892855),rt0,(224674142,1138414),rt4,rt4,rt0,rt2,rt0,rt2,rt1,rt3,rt2,rt3,rt1,(103367402,2620248),(56411946,4919617),(171096304,1525090),(105678494,2562178),(128454221,2080495),(135001519,1979023)] [rt158,rt158,rt158,rt158,rt158,rt158,rt257,rt257,rt816,rt816,rt551,rt143,rt143,rt143,rt551,rt143,rt143,rt143,rt551,rt143,(92507973,2947617),(98376052,2765030),(98376052,2765030),(128454221,2080495),(135001519,1979023)],
quote90 11937 54740946090 8045946900 169532929 1540946 169532929 1540946 119793929 2246877 98005851 2775768 [rt1,rt2,rt1,rt0,(165934042,1582070),(122355375,2197667),rt0,rt1,rt4,rt0,(217077626,1181339),rt2,rt0,rt2,rt1,rt0,rt2,rt0,rt4,(99089522,2744334),(53377487,5206489),(168181961,1556384),(103878436,2605425),(127980357,2089599),(134677332,1983908)] [rt159,rt159,rt159,rt159,rt159,rt159,rt552,rt552,rt817,rt817,rt553,rt144,rt144,rt144,rt553,rt144,rt144,rt144,rt553,rt144,(87531870,3120074),(96700378,2813635),(96700378,2813635),(127980357,2089599),(134677332,1983908)],
quote90 11937 103892825714 5473539320 130396745 2048409 0 0 0 0 0 0 [rt6,rt6,rt4,rt6,rt4,rt554,rt0,rt4,rt4,rt0,rt9,rt0,rt11,rt4,rt4,rt9,rt6,rt6,rt6,rt818,rt302,(173429474,1505754),rt803,rt331,rt332] [rt5,rt5,rt5,rt5,rt5,rt5,rt91,rt91,rt9,rt9,rt92,rt81,rt81,rt81,rt92,rt81,rt81,rt81,rt92,rt81,rt305,rt333,rt333,rt331,rt332],
quote90 11937 103892825714 5701290649 131978186 2024579 0 0 0 0 0 0 [rt0,rt0,rt1,rt1,rt1,rt141,rt0,rt1,rt0,rt0,rt0,rt3,rt0,rt13,rt0,rt1,rt0,rt1,rt2,(107231278,2525131),rt302,(173429474,1505754),rt803,rt331,rt332] [rt5,rt5,rt5,rt5,rt5,rt5,rt91,rt91,rt474,rt474,rt92,rt81,rt81,rt81,rt92,rt81,rt81,rt81,rt92,rt81,rt305,rt333,rt333,rt331,rt332],
quote90 11937 112210763256 5066410728 148109790 1785744 0 0 0 0 0 0 [rt2,rt0,rt2,rt0,rt1,(176534924,1480018),rt0,rt1,rt0,rt3,rt4,rt3,rt1,rt3,rt1,rt0,rt3,rt4,rt1,(111710170,2418273),(59449241,4661342),(174013371,1500915),(107480236,2519192),(128928528,2071383),(135326009,1974133)] [rt647,rt647,rt647,rt647,rt647,rt647,(64417483,4291340),(64417483,4291340),(200107125,1284661),(200107125,1284661),(100246542,2710773),rt512,rt512,rt512,(100246542,2710773),rt512,rt512,rt512,(100246542,2710773),rt512,(97488728,2790768),(100053292,2716379),(100053292,2716379),(128928528,2071383),(135326009,1974133)],
quote90 11937 103892825714 5796428687 130396745 2048409 0 0 0 0 0 0 [rt4,rt1,rt2,rt0,rt1,rt6,rt0,rt0,rt2,rt9,rt2,rt9,rt1,rt2,rt0,rt2,rt1,rt1,rt2,rt818,rt302,rt2,rt803,rt331,rt332] [rt5,rt5,rt5,rt5,rt5,rt5,rt91,rt91,rt474,rt0,rt92,rt81,rt81,rt81,rt92,rt81,rt81,rt81,rt92,rt81,rt305,rt333,rt333,rt331,rt332],
quote90 11937 113389927051 4841969665 154111827 1717160 0 0 0 0 0 0 [rt0,rt2,rt1,rt0,rt2,rt0,rt1,rt1,rt0,rt0,rt1,rt0,rt3,rt0,rt2,rt4,rt0,rt13,rt0,(113376618,2378515),(59722658,4639712),rt0,(107642428,2515322),(128971225,2070562),(135355219,1973693)] [rt648,rt648,rt648,rt648,rt648,rt648,(64878532,4258862),(64878532,4258862),rt4,rt2,(100707591,2697400),rt437,rt437,rt437,(100707591,2697400),rt437,rt437,rt437,(100707591,2697400),rt437,rt437,(100204276,2711999),(100204276,2711999),(128971225,2070562),(135355219,1973693)],
quote90 11937 103892825714 5886154935 140498418 1896194 0 0 0 0 0 0 [rt0,rt4,rt4,rt6,rt2,rt4,rt6,rt4,rt9,rt4,rt6,rt11,rt0,rt6,rt0,rt4,rt2,rt1,rt1,(109596895,2468692),rt302,rt2,rt803,rt331,rt332] [rt5,rt5,rt5,rt5,rt5,rt5,rt91,rt91,rt2,rt0,rt92,rt81,rt81,rt81,rt92,rt81,rt81,rt81,rt92,rt81,rt305,rt333,rt333,rt331,rt332],
quote90 11937 116251874632 4668805994 168679368 1550700 0 0 0 0 0 0 [rt11,rt2,rt9,rt2,rt0,rt4,rt1,rt9,rt0,rt0,rt0,rt1,rt4,rt0,rt6,rt1,rt6,rt2,rt2,(117421253,2292461),(62029754,4459542),rt0,(109011011,2482670),(129331503,2064460),(135601698,1969979)] [rt280,rt280,rt280,rt280,rt280,rt280,rt919,rt919,rt4,rt4,(104597943,2587958),rt513,rt513,rt513,(104597943,2587958),rt513,rt513,rt513,(104597943,2587958),rt513,(101720420,2668021),(101478289,2675045),(101478289,2675045),(129331503,2064460),(135601698,1969979)],
quote90 11937 122607791156 1737295999 197364999 1307387 0 0 0 0 0 0 [rt3,rt2,rt3,rt0,rt2,rt1,rt1,rt1,rt4,rt0,rt3,rt2,rt0,rt2,rt0,rt0,rt0,rt2,rt0,(125385734,2139447),(72822147,3781246),(186856924,1394473),(115413120,2331042),(131016852,2039065),(136754703,1952605)] [rt281,rt281,rt281,rt281,rt281,rt281,rt21,rt21,rt1,rt1,(122796662,2189189),rt236,rt236,rt236,(122796662,2189189),rt236,rt236,rt236,(122796662,2189189),rt236,(119418487,2254090),(104962503,2579260),(107438010,2520199),(131016852,2039065),(136754703,1952605)],
quote90 11937 103892825714 5750287353 135210282 1975877 0 0 0 0 0 0 [rt4,rt4,rt0,rt6,rt9,rt2,rt0,(240195833,1050707),rt0,rt0,rt0,rt2,rt1,rt1,rt2,rt4,rt2,rt4,rt2,(108128660,2503721),rt302,(173429474,1505754),rt803,rt331,rt332] [rt5,rt5,rt5,rt5,rt5,rt5,rt91,rt91,rt0,rt0,rt92,rt81,rt81,rt81,rt92,rt81,rt81,rt81,rt92,rt81,rt305,rt333,rt333,rt331,rt332],
quote90 11937 110569975868 5502722292 139517771 1910971 0 0 0 0 0 0 [rt2,rt0,rt0,rt1,rt2,rt2,rt3,rt1,rt13,rt3,rt0,rt0,rt2,rt13,rt13,rt3,rt0,rt2,rt2,(109324621,2475188),(60637623,4567331),(175154712,1491456),(108185190,2502373),(129114106,2067817),(135452969,1972220)] [rt649,rt649,rt649,rt649,rt649,rt649,(66421396,4157205),(66421396,4157205),(204107236,1254629),(204107236,1254629),(102250455,2652647),rt514,rt514,rt514,(102250455,2652647),rt514,rt514,rt514,(102250455,2652647),rt514,(99437513,2734240),(100600859,2700496),(100709533,2697344),(129114106,2067817),(135452969,1972220)],
quote90 11937 112068369187 2894538271 147384993 1794026 0 0 0 0 0 0 [rt3,rt4,rt1,rt0,(238238826,1061765),rt4,rt1,rt1,rt2,rt0,rt2,rt2,rt0,rt1,rt0,rt2,rt2,rt1,rt1,(111508932,2423074),(62187036,4448462),(176642793,1479124),(109104311,2480444),(129356064,2064090),(135618501,1969726)] [rt282,rt282,rt282,rt282,rt282,rt282,rt920,rt920,(209322586,1225159),(209322586,1225159),(104863159,2581630),rt237,rt237,rt237,(104863159,2581630),rt237,rt237,rt237,(104863159,2581630),rt237,(101978341,2660540),(101194042,2683290),(101565142,2672525),(129356064,2064090),(135618501,1969726)],
quote90 11937 109111032070 1915885317 129989013 2054553 0 0 0 0 0 0 [rt3,rt1,rt3,rt1,rt1,(154936422,1707738),rt3,(239682768,1053606),rt0,rt0,rt4,rt0,rt0,rt0,rt3,rt3,rt0,rt0,rt1,(106678990,2538308),(58760978,4715789),(173352352,1506393),(107071954,2528932),(128821048,2073448),(135252478,1975241)] [rt135,rt135,rt135,rt135,rt135,rt135,rt921,rt921,(197790419,1303861),(197790419,1303861),(99085955,2744438),rt238,rt238,rt238,(99085955,2744438),rt238,rt238,rt238,(99085955,2744438),rt238,(96360069,2823506),(99673222,2727403),(99673222,2727403),(128821048,2073448),(135252478,1975241)],
quote90 11937 106232466721 4647226379 156523223 1689606 0 0 0 0 0 0 [rt3,rt4,rt2,rt2,rt2,rt0,rt2,rt3,rt0,rt0,(249843402,996192),rt0,rt0,rt0,rt1,rt2,rt2,rt0,rt2,(114046135,2362541),(63986768,4321681),(178371284,1464799),(110171922,2454973),(129637112,2059855),(135810775,1966829)] [rt34,rt34,rt34,rt34,rt34,rt34,(72068906,3822390),(72068906,3822390),(215380513,1190928),(215380513,1190928),(107897965,2509225),rt515,rt515,rt515,(107897965,2509225),rt515,rt515,rt515,(107897965,2509225),rt515,(104929658,2580044),(101883059,2663304),(102558981,2643698),(129637112,2059855),(135810775,1966829)]]
private theorem success : checkAll p_27_26_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨20505531913014096,38976527623951424,34332523583754936,46561194608890864,29165195625417332,42885881763991584,41092878294055776,48571239746828624⟩,⟨20505531622690516,35578347419514268,29907885958794284,41516849568559768,26304413572960540,38781441264631752,34841903988464120,43855079493077048⟩,⟨19883912024250004,27066746132296500,26589407825083840,33918019864360444,24294134364134292,31934248105447644,30012393716355540,36372397047857784⟩,⟨13819171670651078,26323238136897024,26589386167183916,33159422574324872,22757125239855140,31143407656780196,30012372058455616,35714059255644472⟩,⟨11414206087000938,24732678281666056,25428434551703448,31633589509859360,21013367146020672,29531334532559104,28919219093039396,34245416342540876⟩,⟨10549918595515486,24732677443911164,22625588021008052,30253406426465804,19922552551558992,28986031848111820,26802541065327040,32956099970480104⟩,⟨9114356410778672,22093262302981612,22625565221820256,28833856883661432,18888114051899148,26898842710866600,26481214185807012,31581904194780444⟩,⟨9114355988175396,22093261880378336,20936663697836784,27991282138473180,18073633825869168,26498377254272908,25149125200746216,30746084507670036⟩,⟨4136000715335267,21105419136078936,19247736619904572,26974556324858352,14503032204642088,25365906934701328,23131665437428688,29455639520832308⟩,⟨4136000102005451,19193371376749832,19247736006574756,26103928139139380,14503031591312272,24141920436294416,23131664824098872,28743078447400672⟩,⟨4135999918203991,19193371192948372,19247735822773296,26103927955337920,14503031407510812,24141920252492956,23131664640297412,28743078263599212⟩,⟨3800970889835891,17329101974167332,19247712571341560,25255042820826756,14429142517720052,22948510763111052,23131641388865676,28048308563568208⟩,⟨3800970123379087,17329101207710528,16673254857967144,23934051913260048,13641869778827382,22532257493769528,21310263456038864,26956542268607416⟩,⟨3800969873642679,11651949796977048,11524340714395512,17292964260431948,9705509666911656,16051575120606406,15555479727008922,20323492942996156⟩,⟨8066282804,4949195922077631,5445254731813909,10394442587608734,6319561272348112,11320759940183642,11764807937879216,16766006605714744⟩]
private theorem credit : claim92 p_27_26_24_0_0 mn introIndices startCap (flat92 49767285251483424) qs92 = true := by decide +kernel
private theorem amount : price p_27_26_24_0_0 lg 49767285251483424 ≤ 89552279117209417 := by decide +kernel
theorem cert : Cert p_27_26_24_0_0 vx1 89552279117209417 := approve _ lg mn tickets _ success 49767285251483424 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_27_26_24_0_0 89552279117209417 ≤ 93480362349480430 := by decide +kernel
end p_27_26_24_0_0_v
namespace p_27_27_0_0_0_v
private def lg : Ledger := ⟨vx1,vx24,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![624884060127,108455901454,29096166578,437015400],
vx0,
![1922501669858,0,0,476002022],
vx0,
![0,72884742890,903722049,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,914864025,812720195,2163886958],
![10720008605993,653544748252,136622671661,0],
![0,3830369693,1896827742,0],
![30506618134902,599328288767,29065924086,0],
vx6] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1569541240220,105684826374,17927269075,480100529]
  | some i => match i.val with
    | 1 => ![339162333661,51041100438,8669967104,546762873]
    | 3 => ![738978220801,59395480719,13236652598,259662526]
    | 4 => ![579802651732,54741731620,11418553600,328538437]
    | 5 => ![1347123826539,103893640707,15386824920,562667969]
    | 7 => ![1347123826539,103893640707,15573434436,562667969]
    | 9 => ![1391829106979,104638913348,16050947067,544396188]
    | 10 => ![1347123826539,103893640707,15386824920,562667969]
    | 12 => ![1415335036520,104800027678,16325737986,535091238]
    | 13 => ![1347123826539,103893640707,16578821661,562667969]
    | 15 => ![1514378557539,105994979621,19904173811,498376246]
    | 16 => ![2080504212620,116512302072,23289078788,377089041]
    | 17 => ![1347123826539,103893640707,15954821786,562667969]
    | 18 => ![1448029727539,105080340628,16707951111,522149036]
    | 23 => ![1522628830539,105811375572,17391438115,495642878]
    | 24 => ![1342911537539,104221395203,15338712125,564631050]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(187291983,1390868),(151041910,1752239),rt2,rt4,(128282171,2083801),(94591874,2875395),rt0,rt549,rt1,rt0,(202909706,1261435),rt1,rt3,rt1,rt1,rt2,rt1,rt0,rt1,(92622284,2943656),(64192093,4307217),rt3,rt381,rt162,rt163] [rt120,rt120,rt120,rt120,rt120,rt120,rt256,rt256,(216071643,1187023),(216071643,1187023),rt372,rt20,rt20,rt20,rt372,rt20,rt20,rt20,rt372,rt20,rt20,rt122,rt122,rt162,rt163],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt1,(224698128,1138278),rt0,(211080056,1215229),(190839507,1361467),(140720011,1892855),rt3,(224674142,1138414),rt3,rt2,rt2,rt2,rt1,rt1,rt1,rt3,rt4,rt0,rt0,(103367426,2620247),(71814022,3836313),rt3,(163829159,1606122),(133945708,1994932),(138186834,1931026)] [rt158,rt158,rt158,rt158,rt158,rt158,rt257,rt257,(241727180,1042053),rt1,(121096707,2221848),rt143,rt143,rt143,(121096707,2221848),rt143,rt143,rt143,(121096707,2221848),rt143,(89509013,3051552),(115889100,2321897),(116177363,2316359),(133945708,1994932),(138186834,1931026)],
quote90 11937 54740946090 8045946900 169532929 1540946 169532929 1540946 119793929 2246877 98005851 2775768 [rt1,rt2,rt4,rt4,(165934042,1582070),(122355375,2197667),rt0,(205286129,1247968),rt0,rt0,(217077678,1181338),rt1,rt4,rt1,rt0,rt2,rt0,rt1,rt1,(99089546,2744334),(68779563,4010333),rt3,(162029101,1626691),(133471844,2002072),(137862647,1935911)] [rt159,rt159,rt159,rt159,rt159,rt159,rt552,rt552,rt1,(231513141,1099769),(115979837,2320154),rt144,rt144,rt144,(115979837,2320154),rt144,rt144,rt144,(115979837,2320154),rt144,(85726863,3190265),(114727375,2346288),(114900875,2342149),(133471844,2002072),(137862647,1935911)],
quote90 11937 103892825714 5473539320 130396745 2048409 0 0 0 0 0 0 [rt6,rt9,rt4,rt2,rt2,rt554,rt4,rt0,rt2,rt2,rt6,rt1,rt6,rt1,rt4,rt6,rt4,rt6,rt9,(106792219,2535606),rt804,rt3,rt805,rt334,rt335] [rt5,rt5,rt5,rt5,rt5,rt5,rt91,rt91,rt11,rt6,rt228,rt82,rt82,rt82,rt228,rt82,rt82,rt82,rt228,rt82,rt806,(116819156,2304029),rt650,rt334,rt335],
quote90 11937 103892825714 5701290649 131978186 2024579 0 0 0 0 0 0 [rt0,rt0,rt1,rt4,rt4,rt141,rt0,rt0,rt2,rt1,rt0,rt3,rt2,rt1,rt1,rt2,rt0,rt1,rt2,(107231302,2525131),rt804,rt3,rt805,rt334,rt335] [rt5,rt5,rt5,rt5,rt5,rt5,rt91,rt91,(249904354,995847),rt1,rt228,rt82,rt82,rt82,rt228,rt82,rt82,rt82,rt228,rt82,rt806,(116938395,2301738),rt650,rt334,rt335],
quote90 11937 104638127115 5342561244 136024903 1963602 0 0 0 0 0 0 [rt1,rt0,rt2,rt2,rt1,(162130715,1625530),rt0,rt0,rt2,rt3,rt2,rt3,rt0,rt1,rt3,rt1,rt3,rt2,rt1,(108354861,2498325),(75095599,3659455),rt3,(165775810,1583878),(134458162,1987210),(138537421,1925743)] [rt651,rt651,rt651,rt651,rt651,rt651,(64829405,4262322),(64829405,4262322),(252773024,984124),rt1,(126630281,2115537),rt438,rt438,rt438,(126630281,2115537),rt438,rt438,rt438,(126630281,2115537),rt438,rt438,(117243515,2295876),(117557806,2289838),(134458162,1987210),(138537421,1925743)],
quote90 11937 103892825714 5796428687 130396745 2048409 0 0 0 0 0 0 [rt6,rt0,rt0,rt0,rt1,rt6,rt2,rt0,rt0,rt6,rt2,rt11,rt1,rt0,rt1,rt1,rt4,rt0,rt0,(106792219,2535606),rt804,rt0,rt805,rt334,rt335] [rt5,rt5,rt5,rt5,rt5,rt5,rt91,rt91,rt2,rt2,rt228,rt82,rt82,rt82,rt228,rt82,rt82,rt82,rt228,rt82,rt806,(116819156,2304029),rt650,rt334,rt335],
quote90 11937 104799215884 5168449509 138353640 1928512 0 0 0 0 0 0 [rt2,rt2,rt0,rt2,rt4,(164906382,1593813),rt0,rt2,rt1,rt2,(238791852,1058640),rt4,rt1,rt0,rt2,rt0,rt4,rt3,rt0,(109001428,2482899),(75543705,3638186),rt3,(166041629,1580841),(134528139,1986156),(138585295,1925021)] [rt652,rt652,rt652,rt652,rt652,rt652,(65585024,4209296),(65585024,4209296),rt1,rt2,(127385900,2101020),rt439,rt439,rt439,(127385900,2101020),rt439,rt439,rt439,(127385900,2101020),rt439,rt439,(117419100,2292503),(117746308,2286216),(134528139,1986156),(138585295,1925021)],
quote90 11937 103892825714 5886154935 140498418 1896194 0 0 0 0 0 0 [rt0,rt2,rt6,rt6,rt6,rt2,rt2,rt6,rt4,rt0,rt2,rt2,rt1,rt2,rt1,rt6,rt6,rt2,rt0,(109596919,2468691),rt804,rt2,rt805,rt334,rt335] [rt5,rt5,rt5,rt5,rt5,rt5,rt91,rt91,rt2,rt0,rt228,rt82,rt82,rt82,rt228,rt82,rt82,rt82,rt228,rt82,rt806,rt650,rt650,rt334,rt335],
quote90 11937 105994130496 5064102634 168679368 1550700 0 0 0 0 0 0 [rt6,rt9,rt9,rt9,rt2,rt0,rt2,rt9,rt1,rt2,rt2,rt2,rt11,rt2,rt4,rt2,rt9,rt2,rt4,(117421277,2292461),(77431830,3548565),rt3,(167161676,1568042),(134822990,1981713),(138787013,1921982)] [rt280,rt280,rt280,rt280,rt280,rt280,rt919,rt919,rt2,rt9,(130569760,2045802),rt440,rt440,rt440,(130569760,2045802),rt440,rt440,rt440,(130569760,2045802),rt440,rt440,(118540575,2270957),(118540575,2270957),(134822990,1981713),(138787013,1921982)],
quote90 11937 116511404136 2100917050 197364999 1307387 0 0 0 0 0 0 [rt3,rt2,rt3,rt0,rt1,rt1,rt0,rt3,rt0,rt2,rt1,rt0,rt1,rt0,rt0,rt0,rt4,rt2,rt0,(125385758,2139447),(88224223,3096080),(281004402,884864),(173563785,1504641),(136508339,1956318),(139940018,1904608)] [rt281,rt281,rt281,rt281,rt281,rt281,rt21,rt21,rt1,rt3,(148768480,1778217),rt236,rt236,rt236,(148768480,1778217),rt236,rt236,rt236,(148768480,1778217),rt236,(109962692,2459965),(121868519,2207020),(123080550,2183735),(136508339,1956318),(139940018,1904608)],
quote90 11937 103892825714 5750287353 135210282 1975877 0 0 0 0 0 0 [rt2,rt2,rt2,rt2,rt4,rt69,rt0,rt0,rt4,rt4,rt2,rt0,rt1,rt1,rt1,rt4,rt1,rt0,rt0,(108128684,2503721),rt804,rt0,rt805,rt334,rt335] [rt5,rt5,rt5,rt5,rt5,rt5,rt91,rt91,rt0,rt0,rt228,rt82,rt82,rt82,rt228,rt82,rt82,rt82,rt228,rt82,rt806,(117182093,2297056),rt650,rt334,rt335],
quote90 11937 105079518300 5685004567 141592735 1879704 0 0 0 0 0 0 [rt2,rt0,rt4,rt3,rt4,rt4,rt3,rt2,rt3,rt1,rt1,rt0,rt2,rt13,rt3,rt3,rt0,rt0,rt0,(109900753,2461443),(76166984,3608601),rt3,(166411362,1576616),(134625470,1984689),(138651883,1924018)] [rt653,rt653,rt653,rt653,rt653,rt653,(66636032,4143837),(66636032,4143837),rt3,rt1,(128436909,2080828),rt441,rt441,rt441,(128436909,2080828),rt441,rt441,rt441,(128436909,2080828),rt441,rt441,(117663326,2287811),(118008499,2281179),(134625470,1984689),(138651883,1924018)],
quote90 11937 105810561662 3239449288 147384993 1794026 0 0 0 0 0 0 [rt3,rt0,rt1,rt2,(238238826,1061765),(175671024,1487177),rt0,rt3,rt1,rt0,rt2,rt1,rt0,rt0,rt1,rt2,rt2,rt2,rt0,(111508956,2423074),(77589112,3541100),rt1,(167254976,1566976),(134847551,1981343),(138803816,1921729)] [rt282,rt282,rt282,rt282,rt282,rt282,rt920,rt920,rt1,rt3,(130834977,2041806),rt237,rt237,rt237,(130834977,2041806),rt237,rt237,rt237,(130834977,2041806),rt237,(96707087,2813440),(118100059,2279420),(118606738,2269686),(134847551,1981343),(138803816,1921729)],
quote90 11937 104220598690 2234502844 129989013 2054553 0 0 0 0 0 0 [rt1,(247398526,1010007),rt3,(232404672,1094731),rt1,(154936422,1707738),rt1,rt1,rt2,rt3,rt0,rt0,rt0,rt0,rt0,rt1,rt1,rt4,rt0,(106679014,2538307),(74163054,3708003),rt1,(165222619,1590199),(134312535,1989405),(138437793,1927244)] [rt135,rt135,rt135,rt135,rt135,rt135,rt921,rt921,(249634060,997375),rt0,(125057772,2145748),rt238,rt238,rt238,(125057772,2145748),rt238,rt238,rt238,(125057772,2145748),rt238,(92436848,2950082),(116788413,2304620),(117165517,2297375),(134312535,1989405),(138437793,1927244)],
quote90 11937 105684004201 4101927049 151925935 1742138 0 0 0 0 0 0 [rt2,rt0,rt1,rt2,rt2,rt2,rt0,rt1,rt1,rt3,(247047165,1011992),rt0,rt1,rt1,rt1,rt1,rt2,rt2,rt0,(112769735,2392994),(78483429,3498651),rt3,(167785490,1560914),(134987209,1979238),(138899360,1920289)] [rt35,rt35,rt35,rt35,rt35,rt35,(70542147,3905786),(70542147,3905786),rt3,rt3,(132343024,2019082),rt516,rt516,rt516,(132343024,2019082),rt516,rt516,rt516,(132343024,2019082),rt516,(97821764,2781108),(118442443,2272842),(118982945,2262458),(134987209,1979238),(138899360,1920289)]]
private theorem success : checkAll p_27_27_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨18903282280267784,37374277991205112,32730273951008624,44958944976144544,27562945992671020,41283632131245280,39490628661309464,46968990114082312⟩,⟨18903282053073564,33976097849897316,28305636389177332,39914599998942816,24702164003343588,37179191695014800,33239654418847168,42252829923460096⟩,⟨18281662426975172,25464496535021692,24987158227809024,32315770267085632,22691884766859476,30331998508172832,28410144119080732,34770147450582980⟩,⟨12216939629420556,24721006095666496,24987154125953380,31557190533094336,21154893198624616,29541175615549664,28410140017225088,34111827214413944⟩,⟨9811992910032000,23130465104697116,23826221374734504,30031376332890412,19411153969051732,27929121355590160,27317005916070456,32643203165571936⟩,⟨8947706090927435,23130464939322940,21023375516419828,28651193921877580,18320340046970768,27383819343523592,25200328560738816,31353887465891884⟩,⟨7512162360319661,20491068252522592,21023371171361244,27231662833202420,17285920001440136,25296648660407584,24879020135348000,29979710144321432⟩,⟨7512161816369317,20491067708572248,19334469526030704,26389087966667100,16471439654063088,24896183082466828,23546931028940136,29143890335863960⟩,⟨2533827870618621,19503246291362280,17645563775187920,25372383480141708,12900859359925440,23763734089984676,21529492592712036,27853466676115656⟩,⟨2533827257297501,17591198532041872,17645563161866800,24501755294431428,12900858746604320,22539747591586460,21529491979390916,27140905602692720⟩,⟨2533827057040673,17591198331785044,17645562961609972,24501755094174600,12900858546347492,22539747391329632,21529491779134088,27140905402435892⟩,⟨2198817083673979,15726948168005420,17645558765179648,23652889014664848,12826988711558140,21346356956949136,21529487582703764,26446154757406296⟩,⟨2198816733153691,15726947817485132,15071101467741748,22331898523034656,12039716388601986,20930104103544128,19708110065813468,25354388878382028⟩,⟨2198816408844243,10049796332178694,9922187249597078,15690810795633456,8103356202113220,14449421655807970,13953326262210486,18721339478197720⟩,⟨3381639876,4749439613095637,4781364941631479,9530801173087240,5582572155522680,10382491575564426,10363933715514282,15163853135556030⟩]
private theorem credit : claim92 p_27_27_0_0_0 mn introIndices startCap (flat92 48165035905915120) qs92 = true := by decide +kernel
private theorem amount : price p_27_27_0_0_0 lg 48165035905915120 ≤ 90671632249032725 := by decide +kernel
theorem cert : Cert p_27_27_0_0_0 vx1 90671632249032725 := approve _ lg mn tickets _ success 48165035905915120 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_27_27_0_0_0 90671632249032725 ≤ 94450728294153794 := by decide +kernel
end p_27_27_0_0_0_v
namespace p_27_27_11_0_0_v
private def lg : Ledger := ⟨vx1,vx35,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![868551194827,125095086475,20904947178,985845194],
vx0,
![891348804280,35212683918,6349603663,0],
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
![0,667258931415,7825382593,2374434834],
![10597858928409,0,122760214599,0],
vx0,
![31297819838112,494424208355,39386461662,0],
![22909134300221,116968004920,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1150808835802,94560398452,17339097497,550522808]
  | some i => match i.val with
    | 1 => ![339162358798,51041093886,8669966985,546762948]
    | 3 => ![693581342801,59423138920,14009949181,259446018]
    | 4 => ![554279421712,53828834459,11911107571,328445965]
    | 5 => ![1021234642151,91976459540,15386820535,589322288]
    | 7 => ![1082221261151,91976462162,15573434266,571060303]
    | 9 => ![1072802471962,93068591819,16314617899,573880433]
    | 10 => ![1063100739151,91976459540,15386820535,576785073]
    | 12 => ![1076093581151,93134291200,16365236523,572896048]
    | 13 => ![1152087124151,92055141075,16578821797,558855005]
    | 15 => ![1234646933152,96648222686,18602275272,525420208]
    | 16 => ![1860170990151,100607542358,20599567685,413850098]
    | 17 => ![1114473580120,92716115950,16008895522,561402688]
    | 18 => ![1192660631297,94273666028,17162685522,537991853]
    | 23 => ![1208789037118,95980295278,18212678197,533162263]
    | 24 => ![1056502681151,92602715784,15918198840,578761668]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(178478180,1463913),(143934004,1844425),(174978597,1492916),(135210727,1975870),(122245320,2199781),(90140459,3029668),rt2,rt2,rt0,rt1,rt2,rt1,rt1,rt3,rt1,rt1,rt1,rt1,rt2,(85125747,3214796),(44841128,6223511),rt1,rt800,rt140,rt157] [rt14,rt14,rt14,rt14,rt14,rt14,rt654,rt654,(199101594,1292995),(199101594,1292995),(75613547,3634870),rt442,rt442,rt442,(75613547,3634870),rt442,rt442,rt442,(75613547,3634870),rt442,rt442,rt330,rt330,rt140,rt157],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt0,rt1,rt0,rt1,(195395761,1323707),(144079673,1842230),rt1,rt1,rt0,rt0,rt0,rt2,rt0,rt0,rt1,rt13,rt0,rt2,rt0,(97690411,2784918),(51597625,5391113),(243591196,1031521),(150455330,1758942),(132780458,2012490),(137497796,1941408)] [rt178,rt178,rt178,rt178,rt178,rt178,rt655,rt655,(229101494,1113396),(229101494,1113396),(87006719,3138275),rt517,rt517,rt517,(87006719,3138275),rt517,rt517,rt517,(87006719,3138275),rt517,(84613137,3235716),(106693482,2537962),(106693482,2537962),(132780458,2012490),(137497796,1941408)],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [(243300991,1033160),rt0,rt1,(184318917,1415507),(166644505,1573952),(122879252,2187602),rt0,(204135746,1254468),rt0,rt0,rt1,rt4,rt0,rt3,rt0,rt3,rt0,rt0,rt0,(92751960,2939161),(48942032,5690947),(241040722,1045932),(148880017,1776943),(132365758,2018739),(137214085,1945683)] [rt179,rt179,rt179,rt179,rt179,rt179,rt656,rt656,(217310248,1180024),(217310248,1180024),(82528715,3320781),rt518,rt518,rt518,(82528715,3320781),rt518,rt518,rt518,(82528715,3320781),rt518,(80258324,3414405),(105576369,2564614),(105576369,2564614),(132365758,2018739),(137214085,1945683)],
quote90 11937 91975669838 5896726121 124540803 2155680 0 0 0 0 0 0 [rt4,rt4,rt11,rt4,rt6,(155422367,1702185),rt2,rt6,rt6,rt0,rt0,rt4,rt2,rt0,rt9,rt6,rt21,rt6,rt6,(100332592,2708277),(53018426,5241657),rt1,(151298157,1749311),rt140,(137649587,1939121)] [rt5,rt5,rt5,rt5,rt5,rt5,rt657,rt657,rt0,rt2,(89402551,3055242),rt239,rt239,rt239,(89402551,3055242),rt239,rt239,rt239,(89402551,3055242),rt239,(86943059,3140632),(107291163,2523703),(107291163,2523703),rt140,(137649587,1939121)],
quote90 11937 91975669838 6099475411 131978186 2024579 0 0 0 0 0 0 [rt1,rt0,rt2,rt0,rt0,rt141,rt0,rt4,rt0,rt2,rt0,rt1,rt4,rt1,rt0,rt2,rt1,rt0,rt0,(100771683,2695541),(54181048,5127785),(246072357,1017501),(151987832,1741431),(133183887,2006411),(137773796,1937249)] [rt5,rt5,rt5,rt5,rt5,rt5,rt658,rt658,rt4,rt0,(91363029,2987298),rt519,rt519,rt519,(91363029,2987298),rt519,rt519,rt519,(91363029,2987298),rt519,(88849603,3074406),(107780237,2512034),(107780237,2512034),(133183887,2006411),(137773796,1937249)],
quote90 11937 93067806366 5764494900 130829550 2041887 0 0 0 0 0 0 [rt1,rt2,rt0,rt4,rt1,(164794057,1595096),rt4,rt2,rt4,rt3,rt2,rt3,rt0,rt3,rt3,rt4,rt1,rt0,rt3,(102515644,2644955),(54001492,5145371),(245899908,1018475),(151881318,1742648),(133155848,2006834),(137754613,1937538)] [rt659,rt659,rt659,rt659,rt659,rt659,(62406888,4432975),(62406888,4432975),rt0,rt4,(91060251,2997791),rt443,rt443,rt443,(91060251,2997791),rt443,rt443,rt443,(91060251,2997791),rt443,rt443,(107704704,2513836),(107704704,2513836),(133155848,2006834),(137754613,1937538)],
quote90 11937 91975669838 6184169404 129646404 2059715 0 0 0 0 0 0 [rt6,rt2,rt1,rt0,rt0,rt9,rt1,rt2,rt2,rt4,rt2,rt6,rt1,rt2,rt0,rt1,rt1,rt2,rt1,(100332592,2708277),(53816541,5163486),rt2,(151771604,1743901),(133126965,2007269),(137734854,1937836)] [rt5,rt5,rt5,rt5,rt5,rt5,rt660,rt660,rt0,rt6,(90748376,3008600),rt239,rt239,rt239,(90748376,3008600),rt239,rt239,rt239,(90748376,3008600),rt239,(88251860,3095122),(107626901,2515692),(107626901,2515692),(133126965,2007269),(137734854,1937836)],
quote90 11937 93133486210 5611791805 131230897 2035840 0 0 0 0 0 0 [rt2,rt0,rt0,rt2,rt2,(165305358,1589254),rt0,rt1,rt2,rt0,rt1,rt1,rt13,rt0,rt1,rt0,rt4,rt13,rt1,(102634747,2641500),(54064231,5139226),(245960164,1018135),(151918535,1742222),(133165645,2006686),(137761316,1937437)] [rt661,rt661,rt661,rt661,rt661,rt661,(62512682,4425522),(62512682,4425522),rt2,rt2,(91166045,2994125),rt444,rt444,rt444,(91166045,2994125),rt444,rt444,rt444,(91166045,2994125),rt444,rt444,(107731096,2513207),(107731096,2513207),(133165645,2006686),(137761316,1937437)],
quote90 11937 92054330911 6261551373 140498418 1896194 0 0 0 0 0 0 [rt0,rt11,rt6,rt9,rt6,rt2,rt9,rt11,rt4,rt0,rt2,rt6,rt0,rt4,rt1,rt6,rt2,rt0,rt4,(103137301,2626923),(55512944,4998977),rt0,(152777920,1732402),(133391877,2003277),(137916089,1935105)] [rt21,rt21,rt21,rt21,rt21,rt21,rt662,rt662,rt6,rt21,(93608943,2909461),rt21,rt21,rt21,(93608943,2909461),rt21,rt21,rt21,(93608943,2909461),rt21,(91033731,2998710),(108340517,2498667),(108340517,2498667),(133391877,2003277),(137916089,1935105)],
quote90 11937 96647437349 5424290638 150566689 1757670 0 0 0 0 0 0 [rt4,rt6,rt2,rt6,rt0,rt2,rt2,rt4,rt2,rt0,rt4,rt0,rt4,rt1,rt4,rt2,rt2,rt21,rt4,(107898368,2509216),(57086831,4860041),(248863117,1001731),(153711558,1721734),(133637657,1999574),(138084235,1932572)] [rt663,rt663,rt663,rt663,rt663,rt663,(67609554,4083204),(67609554,4083204),rt2,rt0,(96262917,2826324),rt520,rt520,rt520,(96262917,2826324),rt520,rt520,rt520,(96262917,2826324),rt520,(93614694,2909261),(109002596,2482871),(109002596,2482871),(133637657,1999574),(138084235,1932572)],
quote90 11937 100606703264 3049558276 174572531 1496281 0 0 0 0 0 0 [rt3,rt0,rt3,rt3,rt1,rt0,rt1,rt3,rt3,rt0,(246670673,1014120),rt4,rt2,rt1,rt0,rt3,rt0,rt1,rt0,(112597878,2397094),(69011567,3995883),rt3,(160785381,1640903),(135499834,1971514),(139358215,1913375)] [rt664,rt664,rt664,rt664,rt664,rt664,(87717692,3113634),(87717692,3113634),(268843291,927622),rt1,(116371055,2312638),rt521,rt521,rt521,(116371055,2312638),rt521,rt521,rt521,(116371055,2312638),rt521,(113169650,2383453),(114018907,2363191),(114018907,2363191),(135499834,1971514),(139358215,1913375)],
quote90 11937 92715325076 6118713300 135668535 1968972 0 0 0 0 0 0 [rt2,rt4,rt0,rt2,rt9,rt4,rt1,rt1,rt2,rt2,rt6,rt0,rt0,rt0,rt4,rt2,rt2,rt0,rt0,(101796298,2665820),(54795895,5067564),rt0,(152352562,1737263),(133279902,2004965),(137839483,1936260)] [rt665,rt665,rt665,rt665,rt665,rt665,(63746455,4338610),(63746455,4338610),rt6,rt4,(92399817,2951366),rt522,rt522,rt522,(92399817,2951366),rt522,rt522,rt522,(92399817,2951366),rt522,(89857869,3039462),(108038881,2505863),(108038881,2505863),(133279902,2004965),(137839483,1936260)],
quote90 11937 94272876941 6043783257 145446416 1821636 0 0 0 0 0 0 [rt2,rt1,rt1,(260040635,958572),rt0,rt0,rt3,rt0,rt3,rt3,rt0,rt13,rt4,rt1,rt13,rt1,rt1,rt2,rt0,(104511098,2590030),(56286422,4930698),(248094392,1006075),(153236751,1727159),(133512664,2001457),(137998723,1933860)] [rt666,rt666,rt666,rt666,rt666,rt666,(66259862,4167265),(66259862,4167265),(249534968,997935),(249534968,997935),(94913224,2865474),rt523,rt523,rt523,(94913224,2865474),rt523,rt523,rt523,(94913224,2865474),rt523,(92302132,2954751),(108665892,2490904),(108665892,2490904),(133512664,2001457),(137998723,1933860)],
quote90 11937 95979513038 3781306315 147413290 1793703 0 0 0 0 0 0 [rt3,rt1,rt1,rt3,(249488699,998196),rt0,rt3,rt1,rt3,rt2,(234367122,1083642),rt1,rt0,rt1,rt2,rt13,rt0,rt2,rt0,(106981669,2531086),(56593887,4903556),(248389686,1004406),(153419141,1725075),(133560678,2000734),(138031571,1933365)] [rt667,rt667,rt667,rt667,rt667,rt667,(66778326,4134974),(66778326,4134974),rt1,(251285676,989354),(95431688,2850435),rt524,rt524,rt524,(95431688,2850435),rt524,rt524,rt524,(95431688,2850435),rt524,(92806332,2937277),(108795232,2487818),(108795232,2487818),(133560678,2000734),(138031571,1933365)],
quote90 11937 92601923207 2991473313 128841779 2073049 0 0 0 0 0 0 [rt3,rt1,rt3,rt0,rt0,rt2,rt1,rt1,rt13,rt2,rt1,rt0,rt0,rt2,rt0,rt3,rt2,rt0,rt4,(101582894,2672010),(53690761,5175805),(245601477,1020161),(151696990,1744754),(133107323,2007565),(137721416,1938039)] [rt668,rt668,rt668,rt668,rt668,rt668,(61882916,4469886),(61882916,4469886),rt1,(238395343,1060880),(90536279,3015950),rt525,rt525,rt525,(90536279,3015950),rt525,rt525,rt525,(90536279,3015950),rt525,(88045597,3102270),(107573990,2516955),(107573990,2516955),(133107323,2007565),(137721416,1938039)],
quote90 11937 94559613227 3806482453 140342529 1898543 0 0 0 0 0 0 [rt0,rt0,rt3,rt0,rt1,rt0,rt4,rt1,rt0,rt0,(229864129,1109087),rt4,rt0,rt0,rt3,rt3,rt0,rt4,rt1,(104926185,2580127),(55488575,5001128),rt0,(152763464,1732568),(133388072,2003335),(137913485,1935144)] [rt180,rt180,rt180,rt180,rt180,rt180,rt669,rt669,(246377919,1015774),rt1,(93567851,2910885),rt526,rt526,rt526,(93567851,2910885),rt526,rt526,rt526,(93567851,2910885),rt526,(90993770,3000095),(108330266,2498911),(108330266,2498911),(133388072,2003335),(137913485,1935144)]]
private theorem success : checkAll p_27_27_11_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨13831632975164578,32302628686101904,27658624645905420,39887295671041344,22491296687567816,36211982826142064,34418979356206260,41897340808979104⟩,⟨13831631718522138,28904447515345892,23233986054625908,34842949664391396,19630513668792160,32107541360463372,28168004084295740,37181179588908672⟩,⟨13831631339356258,21621371574698520,19915507674482284,27244119713758884,17620234213532708,25260347954846092,23338493565753988,29698496897256232⟩,⟨10069388694316354,20815061410620980,19915503955817360,26485540362958312,17392372705676936,24469525445413640,23338489847089064,29040177044277916⟩,⟨7525517349961125,19326990818698108,19020399692806328,25086034349863888,15720348896082918,23136409208266104,22361255464618668,27598036482260228⟩,⟨7474343768244426,19326990232196088,16721422637735270,23934225057128716,14789117452067062,22703520168404088,20543113231832880,26390768920069540⟩,⟨5337512836255772,17121226259873314,16721420227089562,22591929819555524,13906200819642346,20914547920999424,20249134621641204,25094018280868296⟩,⟨5337512083856424,17121225507473966,15298431050835990,21908091122195900,13192142735294116,20598437030172900,19109780802895664,24349626015877880⟩,⟨121635286477418,15980983210883158,13875439081863412,21062292374811400,9872545833281716,19625350067003032,17324828725672730,23213412235521216⟩,⟨121635104566160,14194014248757168,13875438899952154,20252505906370788,9872545651370458,18526442365799232,17324828543761472,22549909686303084⟩,⟨121634631651732,14194013775842740,13875438427037726,20252505433456360,9872545178456030,18526441892884804,17324828070847044,22549909213388656⟩,⟨121633310486788,12451717893968434,13875437105872782,19462962482925300,9872543857291086,17455005740409630,17324826749682100,21902993084099512⟩,⟨121630965271484,12451715548753130,11583134128093146,18294419372883856,9150251841942132,17084389480643124,15749470357391120,20949271356265372⟩,⟨121630765267933,7403528544642961,6998532662960928,12289421111451996,5538803291270319,11263006827168728,10665282715909156,15011738772986466⟩,⟨648060666,4351630705739391,3342765990887059,7694396048565784,4094223814109902,8494680769976914,7436989156936294,11837446112803306⟩]
private theorem credit : claim92 p_27_27_11_0_0 mn introIndices startCap (flat92 43093385888656800) qs92 = true := by decide +kernel
private theorem amount : price p_27_27_11_0_0 lg 43093385888656800 ≤ 80943705790843484 := by decide +kernel
theorem cert : Cert p_27_27_11_0_0 vx1 80943705790843484 := approve _ lg mn tickets _ success 43093385888656800 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_27_27_11_0_0 80943705790843484 ≤ 84540990576109185 := by decide +kernel
end p_27_27_11_0_0_v
namespace p_27_27_19_0_0_v
private def lg : Ledger := ⟨vx1,vx35,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![868551194827,125095086475,5789813152,428267769],
![0,68578352387,24650765619,0],
![1151813960175,0,0,0],
![0,0,0,459339661],
![754609104372,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,5247513461,0,0],
![6823958595274,560935753646,128536668859,2320735723],
![0,12396790468,31267297669,0],
![32558022747450,666705418646,0,0],
vx9] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1150808835802,94560398452,17339098027,549457929]
  | some i => match i.val with
    | 1 => ![339162344842,51041096239,8669967105,546762948]
    | 3 => ![693581342801,59423138920,14009949305,259446018]
    | 4 => ![554279421712,53828834459,11911107630,328445965]
    | 5 => ![1021234607014,91976459540,15386820424,601955389]
    | 7 => ![1082221261151,91976459540,15573434442,582842038]
    | 9 => ![1073996113060,92932261430,16181771137,580578897]
    | 10 => ![1063100739151,91976459540,15386820424,587294463]
    | 12 => ![1054530041080,92565546548,18189658792,588466648]
    | 13 => ![1152087124151,92055132419,16578821667,558855283]
    | 15 => ![1325822564151,95464238896,17895178842,527450428]
    | 16 => ![1693084218568,103322288539,21792623222,436896398]
    | 17 => ![1108732868850,92695264948,15992226162,572851078]
    | 18 => ![1239192488151,93313243368,16486468812,561058803]
    | 23 => ![1235955325151,95286304856,17785704402,530062413]
    | 24 => ![1067869421662,92401275400,15757091396,583061037]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,(143934004,1844425),(174978597,1492916),(135210727,1975870),(122245320,2199781),(90140459,3029668),rt4,rt0,rt1,rt1,(202909706,1261435),rt3,rt2,rt3,(325326328,729031),rt0,rt1,rt0,rt4,(92622284,2943656),(64192093,4307217),(186590850,1396678),(115248779,2334199),rt125,rt100] [rt14,rt14,rt14,rt14,rt14,rt14,rt654,rt654,(221148754,1158334),(221148754,1158334),rt372,rt20,rt20,rt20,rt372,rt20,rt20,rt20,rt372,rt20,rt20,rt591,rt591,rt125,rt100],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt0,rt1,rt0,(216119549,1186752),(195395761,1323707),(144079673,1842230),rt3,(221103075,1158592),rt3,rt1,rt1,rt0,rt0,rt2,rt0,rt3,rt4,rt0,rt0,(105186948,2573905),(70948591,3883585),(193079898,1342900),(119256772,2257197),(128319075,2083092),(134909061,1980416)] [rt178,rt178,rt178,rt178,rt178,rt178,rt655,rt655,rt3,rt0,rt670,rt197,rt197,rt197,rt670,rt197,rt197,rt197,rt670,rt197,rt197,(110697153,2442442),(111016063,2434833),(128319075,2083092),(134909061,1980416)],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [(243300991,1033160),rt0,rt1,rt2,(166644505,1573952),(122879252,2187602),rt1,rt0,rt1,rt2,(219616616,1166992),rt0,rt2,rt1,rt1,rt13,rt1,rt4,rt2,(100248497,2710717),(68292998,4040637),(190529424,1364037),(117681459,2287462),(127904375,2091059),(134625350,1984691)] [rt179,rt179,rt179,rt179,rt179,rt179,rt656,rt656,rt922,rt922,rt671,rt198,rt198,rt198,rt671,rt198,rt198,rt198,rt671,rt198,rt198,(109356040,2474438),(109549605,2469820),(127904375,2091059),(134625350,1984691)],
quote90 11937 91975669838 5896726121 124540803 2155680 0 0 0 0 0 0 [rt6,rt0,rt2,rt11,rt9,(155422367,1702185),rt0,rt6,rt9,rt1,rt2,rt0,rt4,rt1,rt4,rt9,rt6,rt6,rt6,rt923,(72369391,3805977),(194444458,1331591),(120099599,2241005),(128540948,2078829),rt100] [rt5,rt5,rt5,rt5,rt5,rt5,rt657,rt657,rt2,rt1,rt672,rt199,rt199,rt199,rt672,rt199,rt199,rt199,rt672,rt199,rt199,(111414678,2425323),(111800650,2416115),(128540948,2078829),rt100],
quote90 11937 91975669838 6099475411 131978186 2024579 0 0 0 0 0 0 [rt4,rt0,rt1,rt0,rt1,rt141,rt3,rt0,rt1,rt0,rt2,rt1,rt1,rt3,rt0,rt2,rt4,rt0,rt4,(108268220,2500392),(73532014,3742472),(195561059,1322337),(120789274,2227755),(128722504,2075341),(135185061,1976257)] [rt5,rt5,rt5,rt5,rt5,rt5,rt658,rt658,rt1,rt0,rt673,rt200,rt200,rt200,rt673,rt200,rt200,rt200,rt673,rt200,rt200,(111533920,2422478),(112442668,2400797),(128722504,2075341),(135185061,1976257)],
quote90 11937 92931478621 5769466349 130975129 2039694 0 0 0 0 0 0 [rt4,rt1,rt0,rt2,rt2,(163452169,1610430),rt0,rt1,rt1,rt3,rt0,rt1,rt4,rt1,rt3,rt1,rt3,rt0,rt3,(109699600,2466242),(73375215,3751036),(195410467,1323585),(120696260,2229542),(128698018,2075811),(135168309,1976510)] [rt283,rt283,rt283,rt283,rt283,rt283,rt924,rt924,rt4,rt1,rt674,rt201,rt201,rt201,rt674,rt201,rt201,rt201,rt674,rt201,rt201,(111922634,2413204),(112356081,2402863),(128698018,2075811),(135168309,1976510)],
quote90 11937 91975669838 6184169404 129646404 2059715 0 0 0 0 0 0 [rt9,rt2,rt2,rt0,rt0,rt4,rt1,rt0,rt1,rt6,rt0,rt2,rt2,rt2,rt0,rt2,rt2,rt2,rt1,rt923,(73167507,3762382),(195210980,1325238),(120573046,2231909),(128665582,2076434),(135146119,1976844)] [rt5,rt5,rt5,rt5,rt5,rt5,rt660,rt660,rt2,rt1,rt675,rt202,rt202,rt202,rt675,rt202,rt202,rt202,rt675,rt202,rt202,(111414678,2425323),(112241381,2405600),(128665582,2076434),(135146119,1976844)],
quote90 11937 92564762210 5633405490 128601220 2077671 0 0 0 0 0 0 [rt2,rt0,rt0,rt0,rt0,rt0,rt0,rt0,rt0,rt1,rt3,rt1,rt13,rt4,rt0,rt2,rt0,rt13,rt0,(114424042,2353525),(73004122,3771306),(195054063,1326539),(120476125,2233771),(128640068,2076925),(135128663,1977107)] [rt676,rt676,rt676,rt676,rt676,rt676,(61819505,4474353),(61819505,4474353),rt2,rt0,(123103518,2183293),rt445,rt445,rt445,(123103518,2183293),rt445,rt445,rt445,(123103518,2183293),rt445,rt445,(111383299,2426072),(112151158,2407752),(128640068,2076925),(135128663,1977107)],
quote90 11937 92054330911 6261551373 140498418 1896194 0 0 0 0 0 0 [rt2,rt4,rt4,rt9,rt6,rt2,rt9,rt6,rt4,rt1,rt6,rt9,rt1,rt6,rt0,rt6,rt4,rt0,rt0,(110633837,2443953),(74863910,3670452),rt0,(121579362,2212576),(128930494,2071345),(135327354,1974113)] [rt21,rt21,rt21,rt21,rt21,rt21,rt662,rt662,rt9,rt2,rt677,rt527,rt527,rt527,rt677,rt527,rt527,rt527,rt677,rt527,(93310394,2919808),(112176340,2407151),(113178160,2383250),(128930494,2071345),(135327354,1974113)],
quote90 11937 95463456254 5469917020 151653987 1745245 0 0 0 0 0 0 [rt4,rt6,rt6,rt6,rt1,(180759320,1445008),rt2,rt9,rt2,rt0,rt0,rt2,rt4,rt0,rt6,rt2,rt6,rt6,rt6,(113731148,2370056),(78175930,3513247),(200021151,1285374),(123544072,2174829),(129447702,2062709),(135681194,1968781)] [rt678,rt678,rt678,rt678,rt678,rt678,(70540490,3905876),(70540490,3905876),rt0,rt0,(131824503,2026895),rt446,rt446,rt446,(131824503,2026895),rt446,rt446,rt446,(131824503,2026895),rt446,rt446,(113017463,2387084),(115007108,2339614),(129447702,2062709),(135681194,1968781)],
quote90 11937 103321431267 2887637412 184683175 1412488 0 0 0 0 0 0 [rt1,rt2,rt3,rt3,(298529038,823249),rt1,rt3,rt3,rt13,rt1,rt3,rt2,rt0,rt0,rt0,rt3,rt4,rt0,rt2,(122901605,2187172),(85177261,3212694),rt1,(127697301,2095037),(130541036,2046235),(136429181,1957510)] [rt679,rt679,rt679,rt679,rt679,rt679,(82346514,3328217),(82346514,3328217),rt1,rt3,(143630526,1848998),rt447,rt447,rt447,(143630526,1848998),rt447,rt447,rt447,(143630526,1848998),rt447,rt447,(115507843,2329222),(118873347,2264564),(130541036,2046235),(136429181,1957510)],
quote90 11937 92694481900 6119400320 135210282 1975877 0 0 0 0 0 0 [rt1,rt9,rt2,rt9,rt9,rt4,rt0,rt2,rt4,rt1,rt11,rt0,rt4,rt1,rt1,rt11,rt2,rt4,rt0,(109253611,2476882),(74037423,3714865),rt0,(121089085,2221995),(128801429,2073825),(135239056,1975444)] [rt680,rt680,rt680,rt680,rt680,rt680,(63561914,4351610),(63561914,4351610),rt6,rt9,(124845927,2149818),rt448,rt448,rt448,(124845927,2149818),rt448,rt448,rt448,(124845927,2149818),rt448,rt448,(111801519,2416094),(112721762,2394139),(128801429,2073825),(135239056,1975444)],
quote90 11937 93312455122 6075669101 139715762 1907987 0 0 0 0 0 0 [rt0,rt0,rt0,(249794921,996466),rt2,(166529921,1575261),(278453472,893833),rt1,rt3,rt3,rt2,rt3,rt0,rt3,rt1,rt3,rt2,rt2,rt0,(110416535,2449137),(76524449,3591634),(198435041,1298519),(122564403,2193651),(129189805,2066596),(135504758,1971440)] [rt681,rt681,rt681,rt681,rt681,rt681,(67755672,4074103),(67755672,4074103),rt0,(263635028,945934),(129039684,2069247),rt449,rt449,rt449,(129039684,2069247),rt449,rt449,rt449,(129039684,2069247),rt449,rt449,(112117329,2408559),(114095135,2361372),(129189805,2066596),(135504758,1971440)],
quote90 11937 95285518879 3819557129 150726238 1755847 0 0 0 0 0 0 [rt3,rt2,rt3,rt3,(243639743,1031246),rt0,rt3,(256334512,971602),rt3,rt2,(248589051,1003280),rt0,rt2,rt2,rt1,rt3,rt1,rt2,rt0,(113473561,2376202),(76462738,3594563),(198375773,1299010),(122527796,2194354),(129180169,2066741),(135498165,1971539)] [rt682,rt682,rt682,rt682,rt682,rt682,(67651611,4080584),(67651611,4080584),rt1,rt1,(128935624,2071246),rt450,rt450,rt450,(128935624,2071246),rt450,rt450,rt450,(128935624,2071246),rt450,rt450,(112947511,2388753),(114061057,2362185),(129180169,2066741),(135498165,1971539)],
quote90 11937 92400483578 3004597343 130227976 2050952 0 0 0 0 0 0 [rt1,(254146583,979295),rt1,rt1,(215850524,1188272),rt2,rt1,rt0,rt1,rt0,rt4,rt0,rt2,rt2,rt2,rt1,rt4,rt1,rt0,(108700354,2490082),(73258419,3757416),(195298294,1324515),(120626975,2230873),(128679779,2076162),(135155831,1976698)] [rt284,rt284,rt284,rt284,rt284,rt284,(62248315,4444145),(62248315,4444145),rt1,rt3,(123532327,2175055),rt451,rt451,rt451,(123532327,2175055),rt451,rt451,rt451,(123532327,2175055),rt451,rt451,(111651273,2419678),(112291584,2404402),(128679779,2076162),(135155831,1976698)],
quote90 11937 94559613227 3806482453 140342529 1898543 0 0 0 0 0 0 [rt1,rt4,rt3,rt1,rt1,rt0,rt0,(245963451,1018116),rt0,rt0,(246286953,1016288),rt1,rt0,rt0,rt2,rt1,rt0,rt2,rt0,(112422721,2401273),(74839541,3671609),(196816829,1311930),(121564906,2212853),(128926689,2071418),(135324750,1974152)] [rt180,rt180,rt180,rt180,rt180,rt180,rt669,rt669,rt3,rt3,rt683,rt203,rt203,rt203,rt683,rt203,rt203,rt203,rt683,rt203,rt203,(112662140,2395561),(113164703,2383571),(128926689,2071418),(135324750,1974152)]]
private theorem success : checkAll p_27_27_19_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨13831976873599074,32302972584536400,27658968544339916,39887639569475840,22491640586002312,36212326724576568,34419323254640756,41897684707413608⟩,⟨13831975575375958,28904791372199716,23234329911479732,34843293521245216,19630857525645984,32107885217317188,28168347941149556,37181523445762496⟩,⟨13831975181076586,21621715416418620,19915851516202408,27244463555479008,17620578055252906,25260691796566204,23338837407474112,29698840738976360⟩,⟨10047640535115912,20815407872591440,19915850417787824,26485886824928776,17392719167647400,24469871907384104,23338836309059528,29040523506248392⟩,⟨7504382934374353,19327337636036776,19018737908220372,25086125669893168,15720695713421588,23136756025604772,22361602281957336,27598357228444884⟩,⟨7472249875900002,19327337389047468,16715866666461862,23934367816132580,14787023559722366,22703867325255468,20542789578670076,26391074363074488⟩,⟨5317363431814462,17121118177627732,16715863292690658,22591011089395752,13905876203354050,20914439838753844,20248407519344396,25094120599405812⟩,⟨5317363240295262,17121117986108532,15291050618561932,21907274283905548,13190166614206550,20598329508807468,19108545888762696,24349628143730152⟩,⟨121637563301224,15980834657228164,13866234739805584,21061389931441008,9872548110105524,19625201513348036,17322476593576548,23213213268978456⟩,⟨121636923604500,14193882232300236,13866234100108860,20250667580010716,9872547470408800,18526310349342296,17322475953879824,22549467651771656⟩,⟨121636768705852,14193882077401588,13866233945210212,20250667425112068,9872547315510152,18526310194443648,17322475798981176,22549467496873008⟩,⟨121634534173284,12451601852268594,13866231710677644,19460211521639268,9872545080977582,17454889698709792,17322473564448608,21902313909268116⟩,⟨121631330341764,12451598648437074,11575462310762064,18292106706245968,9150252207012410,17084272580327072,15747085739104518,20948557290286932⟩,⟨121630904543007,7403459429360163,6993929492795186,12286689242860910,5538803430545393,11262937711885930,10662582937399426,15010126067959966⟩,⟨818393398,4350153005902107,3342766161219791,7692918348728499,4094223984442634,8493203070139630,7436989327269026,11835968412966022⟩]
private theorem credit : claim92 p_27_27_19_0_0 mn introIndices startCap (flat92 43093730180329088) qs92 = true := by decide +kernel
private theorem amount : price p_27_27_19_0_0 lg 43093730180329088 ≤ 82834539681627193 := by decide +kernel
theorem cert : Cert p_27_27_19_0_0 vx1 82834539681627193 := approve _ lg mn tickets _ success 43093730180329088 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_27_27_19_0_0 82834539681627193 ≤ 86431824466892894 := by decide +kernel
end p_27_27_19_0_0_v
namespace p_27_27_3_0_0_v
private def lg : Ledger := ⟨vx1,vx35,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![868551194827,125095086475,30440578771,438255546],
vx0,
![1906423064546,0,0,0],
![0,0,0,459339661],
vx0,
![0,68409409678,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,651934353626,0,2138525399],
![10720008605993,0,137435391856,0],
![0,1867553266,30962751827,0],
![30506618134902,591652512037,0,0],
vx6] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1150808835802,94560398452,17339097368,550720970]
  | some i => match i.val with
    | 1 => ![339162333661,51041093886,8669967105,546762948]
    | 3 => ![693581342801,59423138920,14009949305,259446018]
    | 4 => ![554279421712,53828834459,11911107630,328445965]
    | 5 => ![1021234642151,91976459540,15386820424,591967612]
    | 7 => ![1082221261151,91976459540,15573434442,567259890]
    | 9 => ![1073996110528,92932261430,16181770942,570591120]
    | 10 => ![1063100739151,91976459540,15386820424,575005344]
    | 12 => ![1070066065151,92858233834,16875198519,572183724]
    | 13 => ![1152087124151,92055184871,16578821667,558855840]
    | 15 => ![1325823656272,96735260249,17827767892,514330025]
    | 16 => ![1688899033882,104642951189,21743696866,439097345]
    | 17 => ![1115545339912,92720652266,16012522108,559223615]
    | 18 => ![1242060419151,93355262741,16519996194,546487645]
    | 23 => ![1235386446706,95271749354,17776750275,530329020]
    | 24 => ![1067231767517,92401275400,15757091412,573331560]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(178478180,1463913),(143934004,1844425),(174978597,1492916),(135210727,1975870),(122245320,2199781),(90140459,3029668),rt0,(177933913,1468423),rt2,rt0,(202909706,1261435),rt0,rt0,rt2,rt1,rt3,rt1,rt0,rt2,(92622284,2943656),(64192093,4307217),rt1,rt381,rt162,rt163] [rt14,rt14,rt14,rt14,rt14,rt14,rt654,rt654,(221148754,1158334),rt0,rt372,rt20,rt20,rt20,rt372,rt20,rt20,rt20,rt372,rt20,rt20,rt122,rt122,rt162,rt163],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt3,(230062749,1107965),rt2,(216119549,1186752),rt0,(144079673,1842230),rt3,rt1,rt1,rt1,rt2,rt0,rt1,rt0,rt1,rt3,rt4,rt0,rt1,(105186948,2573905),(70948591,3883585),rt3,(163315780,1611988),(133810562,1996969),(138094376,1932419)] [rt178,rt178,rt178,rt178,rt178,rt178,rt655,rt655,rt1,(251148654,989835),rt670,rt197,rt197,rt197,rt670,rt197,rt197,rt197,rt670,rt197,rt197,(115813307,2323353),(115813307,2323353),(133810562,1996969),(138094376,1932419)],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [(243300991,1033160),rt0,(238530372,1060117),rt2,(166644505,1573952),(122879252,2187602),rt3,(204135746,1254468),rt1,rt0,(219616616,1166992),rt2,rt0,rt0,rt4,rt3,rt0,rt0,rt0,(100248497,2710717),(68292998,4040637),rt1,(161740468,1629989),(133395862,2003217),(137810665,1936694)] [rt179,rt179,rt179,rt179,rt179,rt179,rt656,rt656,rt922,rt922,rt671,rt198,rt198,rt198,rt671,rt198,rt198,rt198,rt671,rt198,rt198,(114696194,2347032),(114696194,2347032),(133395862,2003217),(137810665,1936694)],
quote90 11937 91975669838 5896726121 124540803 2155680 0 0 0 0 0 0 [rt4,rt2,rt6,rt9,rt11,(155422367,1702185),rt2,rt9,rt4,rt0,rt2,rt0,rt4,rt4,rt6,rt21,rt11,rt6,rt9,rt923,(72369391,3805977),rt1,(164158608,1602358),(134032435,1993625),(138246167,1930132)] [rt5,rt5,rt5,rt5,rt5,rt5,rt657,rt657,rt2,rt0,rt672,rt199,rt199,rt199,rt672,rt199,rt199,rt199,rt672,rt199,rt199,(116410988,2311871),(116410988,2311871),(134032435,1993625),(138246167,1930132)],
quote90 11937 91975669838 6099475411 131978186 2024579 0 0 0 0 0 0 [rt0,rt2,rt0,rt4,rt2,rt141,rt0,rt2,rt2,rt1,rt0,rt3,rt1,rt1,rt0,rt2,rt2,rt1,rt1,(108268220,2500392),(73532014,3742472),rt1,(164848282,1594477),(134213991,1990890),(138370376,1928260)] [rt5,rt5,rt5,rt5,rt5,rt5,rt658,rt658,rt1,rt2,rt673,rt200,rt200,rt200,rt673,rt200,rt200,rt200,rt673,rt200,rt200,(116900062,2302475),(116900062,2302475),(134213991,1990890),(138370376,1928260)],
quote90 11937 92931478621 5769466349 130975129 2039694 0 0 0 0 0 0 [rt4,rt0,rt2,rt4,rt2,(163452169,1610430),rt2,rt0,rt1,rt3,rt0,rt13,rt1,rt3,rt3,rt0,rt3,rt0,rt3,(109699600,2466242),(73375215,3751036),rt3,(164755268,1595540),(134189505,1991259),(138353624,1928512)] [rt283,rt283,rt283,rt283,rt283,rt283,rt924,rt924,rt0,rt2,rt674,rt201,rt201,rt201,rt674,rt201,rt201,rt201,rt674,rt201,rt201,(116834102,2303742),(116834102,2303742),(134189505,1991259),(138353624,1928512)],
quote90 11937 91975669838 6184169404 129646404 2059715 0 0 0 0 0 0 [rt2,rt0,rt0,rt1,rt2,rt6,rt0,rt1,rt4,rt2,rt1,rt9,rt0,rt2,rt3,rt0,rt0,rt1,rt1,rt923,(73167507,3762382),rt1,(164632054,1596948),(134157069,1991747),(138331434,1928847)] [rt5,rt5,rt5,rt5,rt5,rt5,rt660,rt660,rt1,rt0,rt675,rt202,rt202,rt202,rt675,rt202,rt202,rt202,rt675,rt202,rt202,(116746726,2305421),(116746726,2305421),(134157069,1991747),(138331434,1928847)],
quote90 11937 92857440623 5622282592 130495850 2046916 0 0 0 0 0 0 [rt2,rt1,rt1,rt1,rt0,rt0,rt2,rt1,rt2,rt1,(243895722,1029800),rt1,rt3,rt0,rt2,rt4,rt0,rt3,rt1,(111331194,2427315),(73300293,3755129),rt1,(164710824,1596047),(134177805,1991435),(138345620,1928633)] [rt684,rt684,rt684,rt684,rt684,rt684,(62318926,4439171),(62318926,4439171),rt0,rt0,(123602938,2173698),rt452,rt452,rt452,(123602938,2173698),rt452,rt452,rt452,(123602938,2173698),rt452,rt452,(116802585,2304347),(116802585,2304347),(134177805,1991435),(138345620,1928633)],
quote90 11937 92054330911 6261551373 140498418 1896194 0 0 0 0 0 0 [rt0,rt4,rt9,rt11,rt4,rt118,rt9,rt4,rt11,rt0,rt9,rt4,rt0,rt9,rt2,rt4,rt4,rt0,rt2,(110633837,2443953),(74863910,3670452),rt1,(165638370,1585449),(134421981,1987755),(138512669,1926116)] [rt21,rt21,rt21,rt21,rt21,rt21,rt662,rt662,rt4,rt6,rt677,rt528,rt528,rt528,rt677,rt528,rt528,rt528,rt677,rt528,(93310394,2919808),(117179559,2297105),(117460342,2291710),(134421981,1987755),(138512669,1926116)],
quote90 11937 96734393624 5420939656 151082708 1751773 0 0 0 0 0 0 [rt11,rt6,rt21,rt4,rt0,rt2,rt1,rt4,rt2,rt1,rt1,rt2,rt6,rt1,rt2,rt0,rt2,rt2,rt4,(113572534,2373841),(78175952,3513246),rt3,(167603093,1562998),(134939193,1979962),(138866511,1920784)] [rt685,rt685,rt685,rt685,rt685,rt685,(70540526,3905874),(70540526,3905874),rt1,rt0,(131824538,2026895),rt453,rt453,rt453,(131824538,2026895),rt453,rt453,rt453,(131824538,2026895),rt453,rt453,(118660455,2268654),(118853600,2264943),(134939193,1979962),(138866511,1920784)],
quote90 11937 104642046585 2808868868 184268546 1415925 0 0 0 0 0 0 [rt3,rt0,rt3,rt3,rt1,rt0,rt1,rt3,rt3,rt0,rt1,rt0,rt0,rt0,rt2,rt3,rt0,rt0,rt2,(122786484,2189384),(85097476,3215950),(278001425,895423),(171708981,1520013),(136020064,1963675),(139605972,1909642)] [rt686,rt686,rt686,rt686,rt686,rt686,(82211977,3333707),(82211977,3333707),rt3,rt3,(143495990,1851026),rt454,rt454,rt454,(143495990,1851026),rt454,rt454,rt454,(143495990,1851026),rt454,rt454,(121162646,2220582),(121753589,2209228),(136020064,1963675),(139605972,1909642)],
quote90 11937 92719859597 6118563836 135699269 1968509 0 0 0 0 0 0 [rt4,rt6,rt0,rt9,rt9,rt2,rt0,rt4,rt11,rt0,rt9,rt0,rt1,rt0,rt0,rt2,rt2,rt4,rt0,(109301367,2475743),(74167290,3707771),rt1,(165225132,1590171),(134313197,1989395),(138438245,1927237)] [rt687,rt687,rt687,rt687,rt687,rt687,(63780903,4336183),(63780903,4336183),rt4,rt6,(125064916,2145611),rt455,rt455,rt455,(125064916,2145611),rt455,rt455,rt455,(125064916,2145611),rt455,rt455,(117167300,2297340),(117167300,2297340),(134313197,1989395),(138438245,1927237)],
quote90 11937 93354376493 6074277318 139999897 1903706 0 0 0 0 0 0 [rt1,rt0,rt0,(250302919,993595),rt1,(166868587,1571391),rt3,rt0,rt3,rt1,rt1,rt3,rt3,rt3,rt1,rt3,rt2,rt0,rt4,(110495424,2447255),(76579123,3589039),rt3,(166655845,1573822),(134689830,1983719),(138695914,1923355)] [rt688,rt688,rt688,rt688,rt688,rt688,(67847866,4068361),(67847866,4068361),rt3,rt1,(129131879,2067476),rt456,rt456,rt456,(129131879,2067476),rt456,rt456,rt456,(129131879,2067476),rt456,rt456,(117590928,2289202),(118181871,2277848),(134689830,1983719),(138695914,1923355)],
quote90 11937 95270964994 3820359294 150650355 1756714 0 0 0 0 0 0 [rt1,rt0,rt3,rt3,rt1,(179563072,1454922),rt3,rt3,rt0,rt1,(248542896,1003540),rt0,rt4,rt4,rt0,rt3,rt2,rt0,rt6,(113452492,2376705),(76451895,3595078),rt3,(166580373,1574685),(134669962,1984019),(138682321,1923559)] [rt689,rt689,rt689,rt689,rt689,rt689,(67633329,4081723),(67633329,4081723),rt3,rt1,(128917341,2071598),rt457,rt457,rt457,(128917341,2071598),rt457,rt457,rt457,(128917341,2071598),rt457,rt457,(118128351,2278877),(118128351,2278877),(134669962,1984019),(138682321,1923559)],
quote90 11937 92400483578 3004597343 130150214 2052124 0 0 0 0 0 0 [rt3,rt1,(308962517,786565),(238743756,1058912),(215850524,1188272),rt2,rt3,rt4,rt1,rt2,rt1,rt1,rt0,rt0,rt0,rt3,rt0,rt2,rt2,(108700354,2490082),(73246263,3758080),rt1,(164678773,1596414),(134169368,1991562),(138339847,1928720)] [rt284,rt284,rt284,rt284,rt284,rt284,(62227817,4445589),(62227817,4445589),rt1,rt3,(123511829,2175449),rt458,rt458,rt458,(123511829,2175449),rt458,rt458,rt458,(123511829,2175449),rt458,rt458,(116779856,2304784),(116779856,2304784),(134169368,1991562),(138339847,1928720)],
quote90 11937 94559613227 3806482453 140342529 1898543 0 0 0 0 0 0 [rt4,rt1,rt13,rt4,rt0,(175142336,1491559),rt4,rt1,rt4,rt0,rt0,rt0,rt0,rt0,rt4,rt1,rt2,rt0,rt4,(112422721,2401273),(74839541,3671609),rt3,(165623915,1585614),(134418176,1987813),(138510065,1926155)] [rt180,rt180,rt180,rt180,rt180,rt180,rt669,rt669,rt3,rt0,rt683,rt203,rt203,rt203,rt683,rt203,rt203,rt203,rt683,rt203,rt203,(117450091,2291907),(117450091,2291907),(134418176,1987813),(138510065,1926155)]]
private theorem success : checkAll p_27_27_3_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨13831595840077088,32302591551014416,27658587510817928,39887258535953848,22491259552480324,36211945691054584,34418942221118772,41897303673891616⟩,⟨13831594541853972,28904410338677728,23233948877957744,34842912487723228,19630476492123996,32107504183795200,28167966907627568,37181142412240496⟩,⟨10064727016621352,22056256634016460,19915470674956160,27244082714232764,17620197214006604,25260310955319960,23338456566227864,29698459897730104⟩,⟨10064725695304856,20815026808443276,19915469353639664,26485505760780620,17392338103499238,24469490843235940,23338455244911368,29040142442100220⟩,⟨7532411990402884,19326954936457492,19019943047217188,25085944945866616,15720313013842304,23136373326025488,22361219582378056,27597995138615868⟩,⟨7475095798296337,19326954702852192,16722436602249028,23934146710379492,14789869482118890,22703484639060192,20543196963154628,26390724652479664⟩,⟨5340932574250570,17121337492518562,16722434389848416,22592054948707964,13906284749209190,20914659153644672,20249290107607432,25094009214877388⟩,⟨5340932221808486,17121337140076478,15299746310456602,21908214914242204,13192505048853888,20598548662775416,19110025104123152,24349642172236300⟩,⟨121645517556100,15981094442855130,13877049113108778,21062441427964532,9872556064360412,19625461298975004,17325261821328318,23213463038396400⟩,⟨121644950091376,14194113714793330,13877048545644054,20252819191220288,9872555496895688,18526541831835396,17325261253863594,22550003178867664⟩,⟨121644828043524,14194113592745478,13877048423596202,20252819069172436,9872555374847836,18526541709787544,17325261131815742,22550003056819812⟩,⟨121643147079168,12451806255198976,13877046742631846,19463436260660544,9872553693883478,17455094101640176,17325259450851386,21903128566093048⟩,⟨121630924610306,12451794032730114,11584467254237540,18294819037281424,9150251801280962,17084467964620112,15749895354222416,20949409989998048⟩,⟨121630768584952,7403574923018026,6999332566361291,12289908794734854,5538803294587345,11263053205543796,10665755692756804,15012037108516162⟩,⟨684224814,4351905682537377,3342766027051207,7694671025363769,4094223850274050,8494955746774900,7436989193100442,11837721089601292⟩]
private theorem credit : claim92 p_27_27_3_0_0 mn introIndices startCap (flat92 43093348420062112) qs92 = true := by decide +kernel
private theorem amount : price p_27_27_3_0_0 lg 43093348420062112 ≤ 83442896359689198 := by decide +kernel
theorem cert : Cert p_27_27_3_0_0 vx1 83442896359689198 := approve _ lg mn tickets _ success 43093348420062112 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_27_27_3_0_0 83442896359689198 ≤ 87040181144954899 := by decide +kernel
end p_27_27_3_0_0_v
namespace p_27_2_0_0_0_v
private def lg : Ledger := ⟨vx1,vx36,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![663466399793,105849254090,30215046074,845976786],
![0,100888083666,0,0],
![2208598666625,0,2637710883,0],
![643585076357,0,0,0],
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
![0,0,188040234,0],
![12942554966131,691478906796,138889530098,2164835222],
![0,500971566,291463802,0],
![29938890983030,415757344827,38658082979,0],
![22461283544190,124484354137,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1617035541206,106233300180,18469748632,464365253]
  | some i => match i.val with
    | 1 => ![339162342115,51041100438,8669967148,546762948]
    | 3 => ![738978220802,59395480719,13236652567,259662526]
    | 4 => ![598187407802,55423529064,11628541599,303476355]
    | 5 => ![1347123775874,103893767629,15386824228,562667710]
    | 7 => ![1347123775874,103893767629,15573434281,562667710]
    | 9 => ![1393080057414,104154266048,15911735692,543900992]
    | 10 => ![1347123775874,103893767629,15386824228,562667710]
    | 12 => ![1416999081684,104289920109,16184937924,534432460]
    | 13 => ![1347123775874,103893767629,16578821642,562667710]
    | 15 => ![1514378506874,105047777704,19906446304,498376246]
    | 16 => ![2140237161294,115166488962,22888707839,369870926]
    | 17 => ![1347123775874,103893767629,15954821631,562667710]
    | 18 => ![1450343993854,104479043452,16565802959,521232870]
    | 23 => ![1522649515385,105143293496,17391674554,495635936]
    | 24 => ![1347123775874,103894683752,15338711881,564631050]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(178478255,1463912),(143934065,1844425),rt0,(135210784,1975870),(122245371,2199780),(90140497,3029667),rt2,rt549,rt2,rt3,(215343634,1191137),rt0,rt0,rt0,rt1,rt0,rt0,rt0,rt2,(98298006,2767293),(81915177,3345820),rt1,rt781,rt191,rt166] [rt14,rt14,rt14,rt14,rt14,rt14,rt256,rt256,rt1,rt0,rt373,rt154,rt154,rt154,rt373,rt154,rt154,rt154,rt373,rt154,(85294028,3207929),rt317,rt317,rt191,rt166],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt0,(217590283,1178442),rt1,(204402989,1252958),(184802707,1411498),(136268633,1959930),rt3,rt1,rt1,rt1,rt0,rt2,rt0,rt0,rt0,rt3,rt3,rt0,rt2,(109043148,2481903),(89537105,3050579),rt1,(199476561,1289887),rt690,rt691] [rt181,rt181,rt181,rt181,rt181,rt181,rt257,rt257,rt1,(260355854,957463),rt374,rt136,rt136,rt136,rt374,rt136,rt136,rt136,rt374,rt136,rt136,rt692,rt692,rt690,rt691],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [(237649746,1065093),(191653009,1354725),rt1,(180037671,1450988),(162773790,1618182),(120025088,2242436),rt0,rt1,rt1,rt0,rt1,rt1,rt0,rt2,rt0,rt0,rt2,rt0,rt0,(105259358,2572178),(86853122,3144302),rt3,(197884407,1303082),rt693,rt694] [rt17,rt17,rt17,rt17,rt17,rt17,rt695,rt695,rt1,rt3,rt375,rt137,rt137,rt137,rt375,rt137,rt137,rt137,rt375,rt137,rt137,rt696,rt696,rt693,rt694],
quote90 11937 103892825714 5473539320 130396745 2048409 0 0 0 0 0 0 [rt6,rt4,rt4,rt6,rt6,rt554,rt4,rt4,rt4,rt2,rt4,rt2,rt9,rt2,rt9,rt4,rt4,rt2,rt4,rt697,rt21,rt3,rt229,rt83,rt84] [rt5,rt5,rt5,rt5,rt5,rt5,rt87,rt87,rt6,rt2,rt67,rt15,rt15,rt15,rt67,rt15,rt15,rt15,rt67,rt15,rt15,rt85,rt85,rt83,rt84],
quote90 11937 103892825714 5701290649 131978186 2024579 0 0 0 0 0 0 [rt2,rt4,rt1,rt1,rt0,rt141,rt0,rt0,rt2,rt0,rt1,rt3,rt1,rt3,rt2,rt0,rt2,rt4,rt1,(113943933,2364980),rt204,rt3,rt229,rt83,rt84] [rt5,rt5,rt5,rt5,rt5,rt5,rt87,rt87,rt3,rt3,rt67,rt15,rt15,rt15,rt67,rt15,rt15,rt15,rt67,rt15,rt15,rt85,rt85,rt83,rt84],
quote90 11937 104153460210 5360235541 134845147 1981379 0 0 0 0 0 0 [rt2,rt0,rt0,rt0,rt0,(160724541,1641598),rt1,rt0,rt1,rt1,rt0,rt3,rt0,rt3,rt3,rt0,rt3,rt0,rt13,(114739936,2345989),(93578049,2910531),rt1,(201873672,1270021),rt698,rt699] [rt182,rt182,rt182,rt182,rt182,rt182,rt700,rt700,rt3,rt3,rt376,rt138,rt138,rt138,rt376,rt138,rt138,rt138,rt376,rt138,rt138,rt701,rt701,rt698,rt699],
quote90 11937 103892825714 5796428687 130396745 2048409 0 0 0 0 0 0 [rt9,rt2,rt4,rt0,rt4,rt6,rt0,rt1,rt0,rt11,rt1,rt2,rt4,rt2,rt0,rt1,rt1,rt0,rt0,rt697,rt204,rt2,rt229,rt83,rt84] [rt5,rt5,rt5,rt5,rt5,rt5,rt87,rt87,rt0,rt0,rt67,rt15,rt15,rt15,rt67,rt15,rt15,rt15,rt67,rt15,rt15,rt85,rt85,rt83,rt84],
quote90 11937 104289113464 5187835350 137160420 1946492 0 0 0 0 0 0 [rt3,rt0,rt0,rt0,rt2,(163484160,1610064),rt0,rt2,rt2,rt0,rt3,rt2,rt1,rt0,rt0,rt0,rt4,rt3,rt0,(115382765,2331625),(94034031,2894728),rt1,(202144163,1267779),rt702,rt703] [rt183,rt183,rt183,rt183,rt183,rt183,rt704,rt704,rt1,rt0,rt377,rt139,rt139,rt139,rt377,rt139,rt139,rt139,rt377,rt139,rt139,rt705,rt705,rt702,rt703],
quote90 11937 103892825714 5886154935 140498418 1896194 0 0 0 0 0 0 [rt0,rt2,rt4,rt2,rt4,rt2,rt2,rt4,rt6,rt0,rt6,rt6,rt2,rt2,rt2,rt6,rt6,rt0,rt3,(116309550,2313820),rt204,rt4,rt0,rt83,rt84] [rt5,rt5,rt5,rt5,rt5,rt5,rt87,rt87,rt2,rt0,rt2,rt15,rt15,rt15,rt4,rt15,rt15,rt15,rt67,rt15,rt15,rt85,rt85,rt83,rt84],
quote90 11937 105046988706 5100602079 168698627 1550480 0 0 0 0 0 0 [rt6,rt2,rt9,rt4,rt2,(201075153,1276639),rt0,rt11,rt1,rt0,rt0,rt1,rt4,rt1,rt6,rt1,rt6,rt4,rt4,(124139255,2163395),(95890431,2837129),rt3,(203245390,1259499),rt925,rt926] [rt285,rt285,rt285,rt285,rt285,rt285,rt927,rt927,rt6,rt2,rt2,rt205,rt205,rt205,rt4,rt205,rt205,rt205,(161695656,1630501),rt205,rt205,rt928,rt928,rt925,rt926],
quote90 11937 115165610318 2181187375 193972026 1335506 0 0 0 0 0 0 [rt3,rt1,rt13,rt0,rt2,rt2,rt2,rt13,rt0,rt0,rt3,rt1,rt2,rt0,rt1,rt4,rt1,rt1,rt1,(131156340,2036963),(107821547,2511049),rt3,(210322998,1219506),rt929,rt930] [rt286,rt286,rt286,rt286,rt286,rt286,rt931,rt931,rt3,rt1,rt706,rt206,rt206,rt206,rt706,rt206,rt206,rt206,rt706,rt206,rt206,(124484910,2156754),(124671149,2153176),rt929,rt930],
quote90 11937 103892825714 5750287353 135210282 1975877 0 0 0 0 0 0 [rt0,rt4,rt0,rt4,rt4,rt2,rt1,rt1,rt11,rt0,rt2,rt4,rt2,rt0,rt1,rt11,rt0,rt4,rt0,(114841315,2343570),rt204,rt0,rt229,rt83,rt84] [rt5,rt5,rt5,rt5,rt5,rt5,rt87,rt87,rt2,rt1,rt67,rt15,rt15,rt15,rt67,rt15,rt15,rt15,rt67,rt15,rt15,rt85,rt85,rt83,rt84],
quote90 11937 104478224415 5704967423 140388088 1897856 0 0 0 0 0 0 [rt1,rt2,rt0,rt1,rt4,rt2,rt3,rt2,rt13,rt3,rt2,rt4,rt0,rt3,rt1,rt1,rt0,rt2,rt1,(116278917,2314408),(94669705,2872698),(297782109,825875),(202521249,1264654),rt932,rt933] [rt287,rt287,rt287,rt287,rt287,rt287,rt934,rt934,rt3,rt1,rt707,rt207,rt207,rt207,rt707,rt207,rt207,rt207,rt707,rt207,rt207,rt935,rt935,rt932,rt933],
quote90 11937 105142503431 3276270594 147387002 1794003 0 0 0 0 0 0 [rt1,rt0,rt1,rt1,rt1,rt2,rt1,rt1,rt2,rt4,rt1,rt1,rt2,rt2,rt2,rt0,rt1,rt1,rt0,(118222145,2277075),(96048109,2832555),rt3,rt1,rt936,rt937] [rt288,rt288,rt288,rt288,rt288,rt288,rt938,rt938,rt1,rt3,rt708,rt208,rt208,rt208,rt708,rt208,rt208,rt208,rt708,rt208,rt208,rt939,rt939,rt936,rt937],
quote90 11937 103893902223 2255787506 129989013 2054553 0 0 0 0 0 0 [(306774187,794259),(247398526,1010007),rt3,rt1,rt1,(154936422,1707738),rt3,(244895265,1024152),rt1,rt0,rt0,rt0,rt4,rt1,rt1,rt13,rt2,rt0,rt2,(113391645,2378156),rt204,rt3,rt229,rt83,rt84] [rt135,rt135,rt135,rt135,rt135,rt135,rt87,rt87,(270738500,920959),rt1,rt67,rt15,rt15,rt15,rt67,rt15,rt15,rt15,rt67,rt15,rt15,rt85,rt85,rt83,rt84],
quote90 11937 106232466721 4647226379 156523223 1689606 0 0 0 0 0 0 [rt3,rt1,rt2,rt4,rt2,rt2,rt4,rt3,rt0,rt1,rt3,rt0,rt1,rt1,rt4,rt2,rt2,rt2,rt3,(120758790,2228340),(97847445,2780363),(300789922,815300),(204406303,1252939),(142937487,1859441),(143534449,1850446)] [rt34,rt34,rt34,rt34,rt34,rt34,(73309177,3754644),(73309177,3754644),rt3,rt3,(164995680,1592793),rt459,rt459,rt459,(164995680,1592793),rt459,rt459,rt459,(164995680,1592793),rt459,rt459,(121163966,2220556),(121163966,2220556),(142937487,1859441),(143534449,1850446)]]
private theorem success : checkAll p_27_2_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨20508962952845656,38979958663782976,34335954623586496,46564625648722416,29168626665248892,42889312803823152,41096309333887344,48574670786660192⟩,⟨20508962736040892,35581778532864648,29911317072144668,41520280681910152,26307844686310912,38784872377982120,34845335101814488,43858510606427424⟩,⟨13822624077785386,27764610190365168,26592838574318208,33921450613594808,24247345075539600,31937678854682012,30015824465589924,36375827797092160⟩,⟨13822611419117078,26321479670921056,26592825915649900,33162862322790856,22760564988321140,31141649190804228,30015811806921616,35717499004110464⟩,⟨11417655410301938,24731590611540212,25431883875004436,31636626379212452,21016816469321676,29530246862433264,28922668416340400,34248453211893988⟩,⟨10553368563757484,24731590418726104,22629037989249832,30255619032863896,19926002519800780,28984944822926756,26805991033568828,32958312576878208⟩,⟨9116578528313578,22093029117306512,22629024701198840,28836309272570828,18891573531277740,26898609525191504,26484673665185604,31584356583689844⟩,⟨9116578312402794,22093028901395728,20939968713677400,27993399037252004,18076990398453276,26498144275290304,25152571997631424,30748201406448872⟩,⟨4138128531656641,21105276183213340,19250897883057264,26976378618321492,14505160020963462,25365763981835736,23135097373484688,29457466927360912⟩,⟨4138127961143453,19193484328017708,19250897312544076,26105901345243324,14505159450450274,24142033387562292,23135096802971500,28745086688805336⟩,⟨4138127553436457,19193483920310712,19250896904837080,26105900937536328,14505159042743278,24142032979855296,23135096395264504,28745086281098340⟩,⟨3802988542813920,17329473801792496,19250883288884248,25257172536582636,14431160170698082,22948882590736212,23135082779311672,28050502488804176⟩,⟨3802988344447408,17329473603425984,16676233966172682,23935889215751100,13643887999895704,22532629889484980,21313451416793248,26958429115450392⟩,⟨3204382690934111,11791455987483138,11526935616991100,17294765770230876,9707528037224912,16052621499859822,15558149816522094,20325335769404720⟩,⟨4263762640,4949192119557467,5445250929293745,10394438785088570,6319557469827948,11320756137663478,11764804135359052,16766002803194580⟩]
private theorem credit : claim92 p_27_2_0_0_0 mn introIndices startCap (flat92 49770717189838640) qs92 = true := by decide +kernel
private theorem amount : price p_27_2_0_0_0 lg 49770717189838640 ≤ 95247186528163161 := by decide +kernel
theorem cert : Cert p_27_2_0_0_0 vx1 95247186528163161 := approve _ lg mn tickets _ success 49770717189838640 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_27_2_0_0_0 95247186528163161 ≤ 99175269760434174 := by decide +kernel
end p_27_2_0_0_0_v
namespace p_27_3_0_0_0_v
private def lg : Ledger := ⟨vx1,vx36,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![663466399793,105849254090,7310039284,403751803],
![0,0,25542717673,0],
![2212810928321,0,0,0],
![0,100888083666,0,439943873],
![639372814661,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,188040234,0],
![12942554966131,691170972991,138889530098,2160953301],
![0,541050604334,291463802,0],
![29938890983030,0,38658082979,0],
vx7] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1569541187244,105684904325,17927268731,480101389]
  | some i => match i.val with
    | 1 => ![339162342115,51041100438,8669967148,546762948]
    | 3 => ![738978220801,59395480719,13236652567,259662526]
    | 4 => ![598187407801,55423529064,11628541599,303476355]
    | 5 => ![1347123775873,103893654243,15386824228,562667713]
    | 7 => ![1347123775873,103893654243,15573434281,562667713]
    | 9 => ![1393080057414,104154266048,15911735692,543900992]
    | 10 => ![1347123775873,103893654243,15386824228,562667713]
    | 12 => ![1416999081684,104289920109,16184937924,534432460]
    | 13 => ![1347123775873,103893654243,16578821642,562667713]
    | 15 => ![1514378506873,105047777704,19906446304,498376246]
    | 16 => ![2140237161294,115474416489,22888707839,370678154]
    | 17 => ![1347123775873,103893654243,15954821631,562667713]
    | 18 => ![1450343993854,104479043452,16565802744,521232870]
    | 23 => ![1522649515385,105143293496,17391674562,495635936]
    | 24 => ![1347123775873,103894683752,15338711895,564631201]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(178478255,1463912),(143934065,1844425),(174978671,1492915),rt4,(122245371,2199780),(90140497,3029667),rt1,rt549,rt4,rt1,(215343634,1191137),rt0,rt2,rt0,rt4,rt0,rt1,rt0,rt1,(98298006,2767293),(81915177,3345820),rt1,rt781,rt191,rt166] [rt14,rt14,rt14,rt14,rt14,rt14,rt256,rt256,rt940,rt940,rt373,rt154,rt154,rt154,rt373,rt154,rt154,rt154,rt373,rt154,(85294028,3207929),rt317,rt317,rt191,rt166],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt2,(217590283,1178442),rt2,(204402989,1252958),(184802707,1411498),(136268633,1959930),rt3,rt1,rt1,rt2,rt0,rt0,rt4,rt2,rt0,rt1,rt2,rt2,rt2,(109043148,2481903),(89537105,3050579),rt3,(199476561,1289887),rt690,rt691] [rt181,rt181,rt181,rt181,rt181,rt181,rt257,rt257,rt3,rt1,rt374,rt136,rt136,rt136,rt374,rt136,rt136,rt136,rt374,rt136,rt136,rt692,rt692,rt690,rt691],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [(237649746,1065093),(191653009,1354725),rt0,rt2,(162773790,1618182),(120025088,2242436),rt0,rt1,rt0,rt0,(230594018,1104963),rt0,rt1,rt0,rt2,rt0,rt2,rt2,rt4,(105259358,2572178),(86853122,3144302),rt3,(197884407,1303082),rt693,rt694] [rt17,rt17,rt17,rt17,rt17,rt17,rt695,rt695,rt3,rt3,rt375,rt137,rt137,rt137,rt375,rt137,rt137,rt137,rt375,rt137,rt137,rt696,rt696,rt693,rt694],
quote90 11937 103892825714 5473539320 130396745 2048409 0 0 0 0 0 0 [rt9,rt11,rt4,rt4,rt2,rt554,rt1,rt6,rt2,rt0,rt4,rt0,rt6,rt0,rt6,rt6,rt9,rt4,rt11,rt697,rt204,rt1,rt229,rt83,rt84] [rt5,rt5,rt5,rt5,rt5,rt5,rt87,rt87,rt4,rt9,rt2,rt15,rt15,rt15,rt67,rt15,rt15,rt15,rt4,rt15,rt15,rt85,rt85,rt83,rt84],
quote90 11937 103892825714 5701290649 131978186 2024579 0 0 0 0 0 0 [rt2,rt0,rt0,rt0,rt2,rt2,rt2,rt0,rt0,rt1,rt0,rt1,rt0,rt1,rt0,rt0,rt2,rt0,rt4,(113943933,2364980),rt204,rt1,rt229,rt83,rt84] [rt5,rt5,rt5,rt5,rt5,rt5,rt87,rt87,rt3,rt3,rt67,rt15,rt15,rt15,rt67,rt15,rt15,rt15,rt67,rt15,rt15,rt85,rt85,rt83,rt84],
quote90 11937 104153460210 5360235541 134845147 1981379 0 0 0 0 0 0 [rt0,rt4,rt2,rt2,rt1,(160724541,1641598),rt4,rt0,rt0,rt1,rt0,rt1,rt2,rt3,rt1,rt1,rt3,rt0,rt1,(114739936,2345989),(93578049,2910531),rt3,(201873672,1270021),rt698,rt699] [rt182,rt182,rt182,rt182,rt182,rt182,rt700,rt700,rt3,rt3,rt376,rt138,rt138,rt138,rt376,rt138,rt138,rt138,rt376,rt138,rt138,rt701,rt701,rt698,rt699],
quote90 11937 103892825714 5796428687 130396745 2048409 0 0 0 0 0 0 [rt4,rt1,rt1,rt2,rt0,rt4,rt0,rt0,rt0,rt6,rt2,rt6,rt0,rt0,rt2,rt0,rt2,rt2,rt0,rt697,rt204,rt2,rt229,rt83,rt84] [rt5,rt5,rt5,rt5,rt5,rt5,rt87,rt87,rt1,rt1,rt67,rt15,rt15,rt15,rt67,rt15,rt15,rt15,rt67,rt15,rt15,rt85,rt85,rt83,rt84],
quote90 11937 104289113464 5187835350 137160420 1946492 0 0 0 0 0 0 [rt1,rt0,rt1,rt0,rt0,rt4,rt0,rt1,rt0,rt0,rt3,rt2,rt1,rt2,rt0,rt1,rt4,rt3,rt0,(115382765,2331625),(94034031,2894728),rt3,(202144163,1267779),rt702,rt703] [rt183,rt183,rt183,rt183,rt183,rt183,rt704,rt704,rt0,rt2,rt377,rt139,rt139,rt139,rt377,rt139,rt139,rt139,rt377,rt139,rt139,rt705,rt705,rt702,rt703],
quote90 11937 103892825714 5886154935 140498418 1896194 0 0 0 0 0 0 [rt4,rt21,rt4,rt0,rt21,rt118,rt6,rt9,rt6,rt2,rt4,rt6,rt1,rt11,rt0,rt4,rt6,rt0,rt2,(116309550,2313820),rt204,rt2,rt229,rt83,rt84] [rt5,rt5,rt5,rt5,rt5,rt5,rt87,rt87,rt0,rt2,rt2,rt15,rt15,rt15,rt67,rt15,rt15,rt15,rt4,rt15,rt15,rt85,rt85,rt83,rt84],
quote90 11937 105046988706 5100602079 168698627 1550480 0 0 0 0 0 0 [rt4,rt2,rt9,rt2,rt2,rt0,rt2,rt6,rt1,rt2,rt2,rt2,rt6,rt4,rt4,rt4,rt9,rt4,rt11,(124139255,2163395),(95890431,2837129),rt3,(203245390,1259499),rt925,rt926] [rt285,rt285,rt285,rt285,rt285,rt285,rt927,rt927,rt6,rt4,(161695656,1630501),rt205,rt205,rt205,(161695656,1630501),rt205,rt205,rt205,rt2,rt205,rt205,rt928,rt928,rt925,rt926],
quote90 11937 115473544122 2162820560 193972026 1335506 0 0 0 0 0 0 [rt13,rt1,rt3,rt0,rt2,rt0,rt0,rt3,rt2,rt1,(287327099,862634),rt0,rt0,rt2,rt2,rt2,rt4,rt0,rt0,(131156340,2036963),(107821547,2511049),rt3,rt1,rt929,rt930] [rt286,rt286,rt286,rt286,rt286,rt286,rt931,rt931,rt3,(313154206,771828),rt706,rt206,rt206,rt206,rt706,rt206,rt206,rt206,rt706,rt206,rt206,(124484910,2156754),(124671149,2153176),rt929,rt930],
quote90 11937 103892825714 5750287353 135210282 1975877 0 0 0 0 0 0 [rt0,rt2,rt0,rt4,rt4,rt69,rt1,rt2,rt2,rt0,rt0,rt4,rt4,rt1,rt0,rt9,rt1,rt0,rt0,(114841315,2343570),rt204,rt0,rt229,rt83,rt84] [rt5,rt5,rt5,rt5,rt5,rt5,rt87,rt87,rt2,rt4,rt2,rt15,rt15,rt15,rt67,rt15,rt15,rt15,rt67,rt15,rt15,rt85,rt85,rt83,rt84],
quote90 11937 104478224415 5704967423 140388088 1897856 0 0 0 0 0 0 [rt0,rt4,rt4,rt3,rt0,(167331279,1566104),rt3,rt1,rt1,rt3,rt1,rt2,rt0,rt1,rt13,rt3,rt1,rt1,rt0,(116278917,2314408),(94669705,2872698),rt1,(202521249,1264654),rt932,rt933] [rt287,rt287,rt287,rt287,rt287,rt287,rt934,rt934,rt1,rt1,rt707,rt207,rt207,rt207,rt707,rt207,rt207,rt207,rt707,rt207,rt207,rt935,rt935,rt932,rt933],
quote90 11937 105142503431 3276270594 147387002 1794003 0 0 0 0 0 0 [rt3,rt1,rt3,rt1,(238242074,1061746),(175673419,1487157),rt0,rt1,rt0,rt2,rt0,rt1,rt1,rt1,rt1,rt0,rt3,rt4,rt1,(118222145,2277075),(96048109,2832555),rt3,rt1,rt936,rt937] [rt288,rt288,rt288,rt288,rt288,rt288,rt938,rt938,rt3,rt3,rt708,rt208,rt208,rt208,rt708,rt208,rt208,rt208,rt708,rt208,rt208,rt939,rt939,rt936,rt937],
quote90 11937 103893902223 2255787506 129989013 2054553 0 0 0 0 0 0 [rt3,rt1,rt1,(232404672,1094731),(210119298,1220657),rt2,rt3,(244895265,1024152),rt2,rt0,rt2,rt0,rt2,rt2,rt1,rt1,rt0,rt2,rt2,(113391645,2378156),rt204,(295843576,832691),rt229,rt83,rt84] [rt135,rt135,rt135,rt135,rt135,rt135,(64509244,4284876),rt87,rt3,rt3,rt67,rt15,rt15,rt15,rt67,rt15,rt15,rt15,rt67,rt15,rt15,rt85,rt85,rt83,rt84],
quote90 11937 105684004201 4101927049 151925935 1742138 0 0 0 0 0 0 [rt1,rt0,rt1,rt2,rt0,rt0,rt1,rt3,rt0,rt1,rt3,rt2,rt2,rt4,rt1,rt2,rt0,rt1,rt0,(119482367,2252863),(96942031,2806625),rt3,(203869205,1255974),(142796097,1861572),(143437719,1851904)] [rt35,rt35,rt35,rt35,rt35,rt35,(71782418,3838039),(71782418,3838039),rt3,rt3,(163468921,1610238),rt460,rt460,rt460,(163468921,1610238),rt460,rt460,rt460,(163468921,1610238),rt460,rt460,(120845596,2226673),(120845596,2226673),(142796097,1861572),(143437719,1851904)]]
private theorem success : checkAll p_27_3_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨18906772480971480,37377768191908800,32733764151712312,44962435176848240,27566436193374708,41287122331948960,39494118862013152,46972480314786000⟩,⟨18906772264172420,33979588060996172,28309126600276188,39918090210041672,24705654214442436,37182681906113648,33243144629946016,42256320134558944⟩,⟨12220433605918608,26162419718498396,24990648102451440,32319260141728044,22645154603672840,30335488382815244,28413633993723148,34773637325225384⟩,⟨12220429486552576,24719297738356564,24990643983085408,31560680390226364,21158383055756640,29539467258239736,28413629874357116,34115317071545964⟩,⟨9815482557668064,23129417758906348,23829711022370572,30034453526578588,19414643616687800,27928074009799400,27320495563706528,32646280359260112⟩,⟨8951195711123620,23129417566092240,21026865136615964,28653446180230032,18323829667166904,27382771970292900,25203818180934960,31356139724244340⟩,⟨7514414634824757,20490865223817696,21026860807710020,27234145379082012,17289409637788920,25296445631702688,24882509771696784,29982192690201024⟩,⟨7514414418913973,20490865007906912,19337804820188580,26391235143763188,16474826504964458,24895980381801488,23550408104142608,29146037512960064⟩,⟨2535974808684783,19503122460241476,17648744160085396,25374224895349624,12903006297991602,23763610258863868,21532943650512820,27855313204389060⟩,⟨2535974238174859,17591330605049104,17648743589575472,24503747622274716,12903005727481678,22539879664593688,21532943080002896,27142932965836740⟩,⟨2535973830467863,17591330197342108,17648743181868476,24503747214567720,12903005319774682,22539879256886692,21532942672295900,27142932558129744⟩,⟨2200844011130838,15727329270109406,17648738757201156,23655028004899544,12829015639015000,21346738059053124,21532938247628580,26448357957121088⟩,⟨2200843824200178,15727329083178746,15074089445925444,22333744695503860,12041743479648474,20930485369237744,19711306896546012,25356284595203160⟩,⟨1602238169729403,10189311466278324,9924791095786286,15692621249026040,8105383516020105,14450476978655008,13956005295317280,18723191248199904⟩,⟨8527679064,4749444759134825,4781370087670667,9530806319126428,5582577301561868,10382496721603614,10363938861553470,15163858281595218⟩]
private theorem credit : claim92 p_27_3_0_0_0 mn introIndices startCap (flat92 48168526717964464) qs92 = true := by decide +kernel
private theorem amount : price p_27_3_0_0_0 lg 48168526717964464 ≤ 93642521117935435 := by decide +kernel
theorem cert : Cert p_27_3_0_0_0 vx1 93642521117935435 := approve _ lg mn tickets _ success 48168526717964464 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_27_3_0_0_0 93642521117935435 ≤ 97421617163056504 := by decide +kernel
end p_27_3_0_0_0_v
namespace p_27_3_1_0_0_v
private def lg : Ledger := ⟨vx1,vx36,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![663466399793,206737337756,32852756957,403751803],
vx0,
![2212810928321,0,0,0],
vx0,
![639372814661,0,0,0],
![0,0,0,420383284],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,688951630103,139077570331,0],
![12942554966131,0,0,2142774182],
![0,1655909618,38949546781,0],
![29938890983030,541614037604,0,0],
vx7] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1467543552774,104553509065,16762255134,555293112]
  | some i => match i.val with
    | 1 => ![339162342115,51041096714,8669966999,546762948]
    | 3 => ![738978220801,59395480719,13236652567,259662526]
    | 4 => ![598187407801,55423529064,11628541599,303476355]
    | 5 => ![1347123775873,103893735385,15386824228,562668957]
    | 7 => ![1347123775873,103893735385,15573434281,562668957]
    | 9 => ![1393080057414,104722320325,15911735692,553405722]
    | 10 => ![1347123775873,103893735385,15386824228,562668957]
    | 12 => ![1416999081684,105153672741,16184937924,548585522]
    | 13 => ![1347123775873,103893735385,16578821642,562668957]
    | 15 => ![1690096263054,110077982141,21962895788,493542907]
    | 16 => ![2373733322793,122404985529,26156270881,355757177]
    | 17 => ![1347123775873,103893735385,15954821631,562668957]
    | 18 => ![1482639590694,104681312177,16934681231,553864267]
    | 23 => ![1611900115834,108668074289,18411091706,509304022]
    | 24 => ![1386035569704,104595261153,15831273558,554825177]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(178478255,1463912),(143934065,1844425),rt0,(135210784,1975870),(122245371,2199780),(90140497,3029667),rt1,rt549,rt0,rt2,(215343634,1191137),rt4,rt0,rt1,rt0,rt1,rt1,rt4,rt2,(98298006,2767293),(81915177,3345820),rt1,rt781,rt191,rt166] [rt14,rt14,rt14,rt14,rt14,rt14,rt256,rt256,rt940,rt940,rt373,rt154,rt154,rt154,rt373,rt154,rt154,rt154,rt373,rt154,(85294028,3207929),rt317,rt317,rt191,rt166],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt1,(217590283,1178442),rt2,(204402989,1252958),(184802707,1411498),(136268633,1959930),rt1,(224674142,1138414),rt0,rt4,rt2,rt0,rt2,rt2,rt2,rt1,rt1,rt1,rt1,(109043148,2481903),(89537105,3050579),rt3,(199476561,1289887),rt690,rt691] [rt181,rt181,rt181,rt181,rt181,rt181,rt257,rt257,rt3,rt3,rt374,rt136,rt136,rt136,rt374,rt136,rt136,rt136,rt374,rt136,rt136,rt692,rt692,rt690,rt691],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [rt1,rt0,rt2,rt0,rt4,(120025088,2242436),rt1,(207525418,1235314),rt0,rt1,(230594018,1104963),rt2,rt0,rt2,rt2,rt4,rt1,rt2,rt1,(105259358,2572178),(86853122,3144302),rt3,(197884407,1303082),rt693,rt694] [rt17,rt17,rt17,rt17,rt17,rt17,rt695,rt695,rt1,rt3,rt375,rt137,rt137,rt137,rt375,rt137,rt137,rt137,rt375,rt137,rt137,rt696,rt696,rt693,rt694],
quote90 11937 103892825714 5473539320 130396745 2048409 0 0 0 0 0 0 [rt4,rt2,rt2,rt2,rt6,rt554,rt0,rt4,rt4,rt0,rt6,rt0,rt6,rt2,rt4,rt11,rt6,rt6,rt9,rt697,rt204,rt1,rt229,rt83,rt84] [rt5,rt5,rt5,rt5,rt5,rt5,rt87,rt87,rt9,rt9,rt67,rt15,rt15,rt15,rt4,rt15,rt15,rt15,rt67,rt15,rt15,rt85,rt85,rt83,rt84],
quote90 11937 103892825714 5701290649 131978186 2024579 0 0 0 0 0 0 [rt0,rt2,rt2,rt2,rt0,rt141,rt1,rt0,rt2,rt0,rt2,rt3,rt0,rt1,rt0,rt4,rt1,rt1,rt4,(113943933,2364980),rt204,rt3,rt229,rt83,rt84] [rt5,rt5,rt5,rt5,rt5,rt5,rt87,rt87,rt3,rt1,rt67,rt15,rt15,rt15,rt67,rt15,rt15,rt15,rt67,rt15,rt15,rt85,rt85,rt83,rt84],
quote90 11937 104721487199 5339521361 134845147 1981379 0 0 0 0 0 0 [rt2,rt1,rt0,rt4,rt0,(160724541,1641598),rt2,rt0,rt2,rt1,rt0,rt1,rt1,rt3,rt3,rt4,rt3,rt3,rt3,(114739936,2345989),(93578049,2910531),rt1,(201873672,1270021),rt698,rt699] [rt182,rt182,rt182,rt182,rt182,rt182,rt700,rt700,rt3,rt3,rt376,rt138,rt138,rt138,rt376,rt138,rt138,rt138,rt376,rt138,rt138,rt701,rt701,rt698,rt699],
quote90 11937 103892825714 5796428687 130396745 2048409 0 0 0 0 0 0 [rt9,rt0,rt1,rt0,rt0,rt6,rt2,rt2,rt0,rt6,rt0,rt9,rt0,rt2,rt2,rt0,rt2,rt0,rt2,rt697,rt204,rt0,rt229,rt83,rt84] [rt5,rt5,rt5,rt5,rt5,rt5,rt87,rt87,rt2,rt0,rt67,rt15,rt15,rt15,rt67,rt15,rt15,rt15,rt67,rt15,rt15,rt85,rt85,rt83,rt84],
quote90 11937 105152783243 5155012599 137160420 1946492 0 0 0 0 0 0 [rt0,rt0,rt4,rt0,rt1,(163484160,1610064),rt0,rt0,rt2,rt0,rt1,rt0,rt3,rt4,rt1,rt0,rt1,rt1,rt0,(115382765,2331625),(94034031,2894728),(297180426,827991),(202144163,1267779),rt702,rt703] [rt183,rt183,rt183,rt183,rt183,rt183,rt704,rt704,rt0,rt0,rt377,rt139,rt139,rt139,rt377,rt139,rt139,rt139,rt377,rt139,rt139,rt705,rt705,rt702,rt703],
quote90 11937 103892825714 5886154935 140498418 1896194 0 0 0 0 0 0 [rt3,rt21,rt2,rt6,rt9,rt118,rt6,rt4,rt6,rt1,rt11,rt4,rt0,rt6,rt0,rt9,rt6,rt1,rt2,(116309550,2313820),rt204,rt1,rt2,rt83,rt84] [rt5,rt5,rt5,rt5,rt5,rt5,rt87,rt87,rt1,rt2,rt67,rt15,rt15,rt15,rt67,rt15,rt15,rt15,rt2,rt15,rt15,rt85,rt85,rt83,rt84],
quote90 11937 110077136914 4906758222 186126165 1400529 0 0 0 0 0 0 [rt2,rt9,rt4,rt9,rt0,rt1,rt2,rt9,rt0,rt0,rt4,rt1,rt11,rt2,rt4,rt2,rt11,rt6,rt4,(128977960,2070433),(99240243,2739962),rt3,(205232518,1248271),(143154988,1856164),(143683249,1848204)] [rt709,rt709,rt709,rt709,rt709,rt709,(75657789,3632770),(75657789,3632770),rt4,rt6,(167344292,1565955),rt461,rt461,rt461,(167344292,1565955),rt461,rt461,rt461,(167344292,1565955),rt461,rt461,(121653714,2211147),(121653714,2211147),(143154988,1856164),(143683249,1848204)],
quote90 11937 122404150569 1749442210 202924386 1261313 0 0 0 0 0 0 [rt3,rt2,rt3,rt0,rt0,rt2,rt1,rt13,rt0,rt0,rt1,rt2,rt2,rt4,rt0,rt0,rt1,rt0,rt0,(138844725,1921112),(112272827,2404849),rt3,(212963522,1204586),(145190167,1825497),(145075585,1827224)] [rt2,rt2,rt2,rt2,rt2,rt2,(97634039,2786553),(97634039,2786553),rt3,rt3,(189320542,1374056),rt462,rt462,rt462,(189320542,1374056),rt462,rt462,rt462,(189320542,1374056),rt462,rt462,(126236347,2123105),(126236347,2123105),(145190167,1825497),(145075585,1827224)],
quote90 11937 103892825714 5750287353 135210282 1975877 0 0 0 0 0 0 [rt0,rt4,rt0,rt2,rt6,rt69,rt0,rt0,rt21,rt4,rt1,rt0,rt2,rt1,rt0,rt6,rt0,rt4,rt0,(114841315,2343570),rt204,rt2,rt229,rt83,rt84] [rt5,rt5,rt5,rt5,rt5,rt5,rt87,rt87,rt0,rt1,rt4,rt15,rt15,rt15,rt2,rt15,rt15,rt15,rt67,rt15,rt15,rt85,rt85,rt83,rt84],
quote90 11937 104680470237 5698252896 143514177 1850752 0 0 0 0 0 0 [rt0,rt0,rt0,(256586026,970718),rt1,rt2,rt3,rt1,rt1,rt3,rt4,rt1,rt1,rt13,rt13,rt3,rt2,rt0,rt2,(117146867,2297733),(95285374,2854679),rt3,(202886467,1261627),(142537392,1865470),(143260730,1854571)] [rt710,rt710,rt710,rt710,rt710,rt710,(68988873,3997296),(68988873,3997296),rt3,rt1,(160675376,1642160),rt463,rt463,rt463,(160675376,1642160),rt463,rt463,rt463,(160675376,1642160),rt463,rt463,(119647475,2249691),(120263068,2237864),(142537392,1865470),(143260730,1854571)],
quote90 11937 108667143405 3082003328 156026129 1695286 0 0 0 0 0 0 [rt13,rt0,rt13,rt0,rt1,rt0,rt2,rt3,rt0,rt1,rt1,rt1,rt0,rt3,rt4,rt1,rt4,rt1,rt0,(120620774,2230992),(97749545,2783202),(300697257,815626),(204348228,1253268),(142922199,1859672),(143523990,1850604)] [rt711,rt711,rt711,rt711,rt711,rt711,(73144092,3763661),(73144092,3763661),rt1,rt1,(164830595,1594679),rt464,rt464,rt464,(164830595,1594679),rt464,rt464,rt464,(164830595,1594679),rt464,rt464,(121129542,2221218),(121129542,2221218),(142922199,1859672),(143523990,1850604)],
quote90 11937 104594463924 2210145081 134163263 1991654 0 0 0 0 0 0 [rt3,rt3,rt1,(239867726,1052561),(216866715,1182530),rt2,rt3,rt1,rt0,rt2,rt2,rt1,rt2,rt0,rt2,rt1,rt0,rt1,rt1,(114550613,2350506),(93443755,2915186),(296621715,829955),(201794008,1270681),(142249803,1869804),(143063981,1857535)] [rt712,rt712,rt712,rt712,rt712,rt712,(65883435,4190710),(65883435,4190710),rt3,rt3,(157569938,1677645),rt465,rt465,rt465,(157569938,1677645),rt465,rt465,rt465,(157569938,1677645),rt465,rt465,(119615501,2250305),(119615501,2250305),(142249803,1869804),(143063981,1857535)],
quote90 11937 104552652951 3250350742 142052939 1872770 0 0 0 0 0 0 [rt2,rt0,rt0,rt1,rt1,(169315647,1543429),rt1,rt3,rt2,rt2,rt1,rt1,rt2,rt0,rt1,rt0,rt0,rt1,rt1,(116741158,2305528),(94997590,2863027),rt3,(202715752,1263042),(142492451,1866147),(143229985,1855034)] [rt26,rt26,rt26,rt26,rt26,rt26,(68503596,4027521),(68503596,4027521),(278735934,892840),rt1,(160190099,1647705),rt529,rt529,rt529,(160190099,1647705),rt529,rt529,rt529,(160190099,1647705),rt529,(98916066,2749366),(119599958,2250604),(120161875,2239808),(142492451,1866147),(143229985,1855034)]]
private theorem success : checkAll p_27_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨16966651930898188,35437647641835520,30793643601639036,43022314626774960,25626315643301432,39347001781875680,37553998311939872,45032359764712720⟩,⟨16966651714099144,32039467510922904,26369006050202920,37977969659968408,22765533664369172,35242561356040380,31303024079872752,40316199584485680⟩,⟨16339833537102420,23522667645148884,23050527552378176,30379139591654732,20705034053599576,28395367832741988,26473513443649888,32833516775152128⟩,⟨10280300646323038,22779168898127028,23050515142855864,29620551549996776,19218254215527100,27599338418010196,26473501034127576,32175188231316424⟩,⟨7875344947571837,21189280148810124,21889573412274344,28094315916482316,17474506006591574,25987936399703168,25380357953610300,30706142749163880⟩,⟨7011058101027372,21189279955996008,19086727526519724,26713308570133760,16383692057070668,25442634360196664,23263680570838720,29416002114148088⟩,⟨5574268187903193,18550718776896144,19086714360788464,25293998932160428,15349263190867370,23356299184781136,22942363324775232,28042046243279464⟩,⟨5574267971992409,18550718560985360,17397658373267022,24451088696841608,14534680058042902,22955833934879936,21610261657221048,27205891066038484⟩,⟨595818027393428,16915872862017460,15204656865798956,23281981401227984,10962849516700240,21823453477572536,19592786869221488,25915156423097700⟩,⟨595815872566280,15076991289204508,15204654710971808,22371858171986300,10962847361873092,20599721298985124,19592784714394328,25202774600228160⟩,⟨595815748053016,15076991164691244,15204654586458544,22371858047473036,10962847237359828,20599721174471860,19592784589881064,25202774475714896⟩,⟨260677177329977,13284070556101742,15204641410405204,21484476823865520,10888848805214130,19406571225252272,19592771413827724,24508191123320224⟩,⟨260670344901013,13284063723672778,12713973872463704,20117735613475928,10101570000349304,18953045824738084,17740026595457028,23395678849035192⟩,⟨260670097151165,7952021983889561,7732652213688779,13432699846177600,6165209890420138,12378251861148914,11903847111273964,16640907499378392⟩,⟨4506902234,4511347735162795,3919245249946672,8430588478207233,4590665816438470,9149211555100052,8509906559482908,13068452298144492⟩]
private theorem credit : claim92 p_27_3_1_0_0 mn introIndices startCap (flat92 46228405187502824) qs92 = true := by decide +kernel
private theorem amount : price p_27_3_1_0_0 lg 46228405187502824 ≤ 91685519673099977 := by decide +kernel
theorem cert : Cert p_27_3_1_0_0 vx1 91685519673099977 := approve _ lg mn tickets _ success 46228405187502824 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_27_3_1_0_0 91685519673099977 ≤ 95282804458365678 := by decide +kernel
end p_27_3_1_0_0_v
namespace p_27_8_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![506676120405,88854139232,32565639096,374072240],
![0,0,0,501385489],
vx10,
vx0,
vx0,
vx8,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,718697241782,140470443648,2099157238],
![13780868473365,0,0,0],
![0,545575879869,579760048,0],
![29925221619630,0,37264028183,0],
vx7] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1938076839775,114304899248,18469751700,464365409]
  | some i => match i.val with
    | 1 => ![339162338038,51041099034,8669967066,546762948]
    | 3 => ![767455439773,58268899848,12751569564,270204070]
    | 4 => ![649613274801,55817115410,11628541666,297596490]
    | 5 => vx21
    | 7 => vx22
    | 9 => ![1694712673541,114675914747,16891626058,535625950]
    | 10 => vx22
    | 12 => ![1723706352375,115038453449,17230574700,526049906]
    | 13 => ![1614577598482,113673907249,16578821692,562667710]
    | 15 => ![1832255030541,116395704327,20768801492,493617060]
    | 16 => ![2541519526722,125050599007,24220517192,353881104]
    | 17 => vx21
    | 18 => vx11
    | 23 => ![1846941960132,115434874841,17601241642,489557236]
    | 24 => ![1683267575370,113766573736,16041437748,539405958]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt307,rt185,rt0,rt213,rt160,rt161,rt0,rt0,rt0,rt1,rt1,rt3,rt1,rt3,rt3,rt0,rt4,rt2,rt1,rt403,rt404,rt3,(195109771,1326077),rt191,rt166] [rt14,rt14,rt14,rt14,rt14,rt14,rt48,rt48,rt192,rt192,rt128,rt27,rt27,rt27,rt128,rt27,rt27,rt27,rt128,rt27,rt27,rt713,rt713,rt191,rt166],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt1,rt251,rt1,rt187,rt214,rt188,rt3,rt186,rt0,rt0,rt0,rt0,rt3,rt2,rt1,rt1,rt2,rt0,rt0,rt405,rt406,rt3,(199953181,1285937),rt318,rt319] [rt22,rt22,rt22,rt22,rt22,rt22,rt49,rt49,rt299,rt299,rt129,rt43,rt43,rt43,rt129,rt43,rt43,rt43,rt129,rt43,rt407,rt807,rt807,rt318,rt319],
quote90 11937 55816333041 8022729763 176189969 1482876 176189969 1482876 134217601 1990835 102907393 2633591 [rt1,rt483,rt0,rt2,rt230,rt156,rt6,rt253,rt2,rt0,rt592,rt1,rt13,rt0,rt4,rt1,rt0,rt13,rt3,rt408,rt409,rt3,(198620546,1296981),rt320,rt321] [rt17,rt17,rt17,rt17,rt17,rt17,rt88,rt88,rt193,rt193,rt130,rt28,rt28,rt28,rt130,rt28,rt28,rt28,rt130,rt28,rt28,rt808,rt808,rt320,rt321],
quote90 11937 113673112260 5126234290 135210282 1975877 0 0 0 0 0 0 [rt4,rt6,rt4,rt4,rt9,rt69,rt1,rt9,rt2,rt0,rt4,rt0,rt4,rt2,rt4,rt6,rt6,rt11,rt2,rt89,rt64,rt1,rt240,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt1,rt2,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt90,rt90,rt50,rt51],
quote90 11937 113673112260 5374504535 135210282 1975877 0 0 0 0 0 0 [rt2,rt1,rt0,rt0,rt0,rt2,rt1,rt0,rt2,rt2,rt586,rt3,rt0,rt1,rt2,rt0,rt1,rt1,rt0,rt89,rt64,rt3,rt240,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt1,rt267,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt90,rt90,rt50,rt51],
quote90 11937 114675099434 4976544043 143149302 1856250 0 0 0 0 0 0 [rt0,rt1,rt1,rt2,rt1,rt492,rt2,rt2,rt1,rt3,rt3,rt3,rt1,rt1,rt1,rt1,(325376707,728854),rt0,rt13,rt410,rt411,rt1,(203685161,1257014),rt714,rt715] [rt52,rt52,rt52,rt52,rt52,rt52,rt194,rt194,rt298,rt0,rt131,rt29,rt29,rt29,rt131,rt29,rt29,rt29,rt131,rt29,rt29,rt716,rt716,rt714,rt715],
quote90 11937 113673112260 5478213892 135210282 1975877 0 0 0 0 0 0 [rt6,rt0,rt4,rt1,rt2,rt4,rt0,rt2,rt1,rt6,rt4,rt2,rt0,rt0,rt0,rt2,rt0,rt0,rt0,rt89,rt64,rt0,rt240,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt0,rt4,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt90,rt90,rt50,rt51],
quote90 11937 115037632142 4779350576 146021749 1812967 0 0 0 0 0 0 [rt0,rt4,rt2,rt0,rt2,rt0,rt0,rt3,rt2,rt0,rt1,rt0,rt1,rt3,rt0,rt1,rt0,rt3,rt2,rt412,rt413,rt3,(204013042,1255162),rt717,rt718] [rt53,rt53,rt53,rt53,rt53,rt53,rt195,rt195,rt2,rt0,rt132,rt30,rt30,rt30,rt132,rt30,rt30,rt30,rt132,rt30,rt30,rt719,rt719,rt717,rt718],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt3,rt9,rt6,rt6,rt2,rt118,rt9,rt6,rt9,rt0,rt2,rt4,rt0,rt6,rt0,rt6,rt11,rt1,rt0,rt414,rt64,rt2,rt2,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt1,rt1,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt90,rt90,rt50,rt51],
quote90 11937 116394896294 4663294453 176006721 1484395 0 0 0 0 0 0 [rt9,rt9,rt0,rt2,rt2,rt2,rt0,rt4,rt1,rt2,rt4,rt2,rt6,rt1,rt4,rt0,rt9,rt2,rt6,rt782,rt783,rt3,(205240577,1248225),rt941,rt942] [rt101,rt101,rt101,rt101,rt101,rt101,rt322,rt322,rt0,rt2,rt254,rt65,rt65,rt65,rt254,rt65,rt65,rt65,rt254,rt65,rt65,rt943,rt943,rt941,rt942],
quote90 11937 125049807800 1591641096 202924386 1261313 0 0 0 0 0 0 [rt1,rt1,rt0,rt0,rt1,rt4,rt0,rt3,rt0,rt1,rt0,rt0,rt0,rt0,rt1,rt0,rt1,rt3,rt0,rt784,rt785,(311621713,777216),(213261393,1202903),rt944,rt945] [rt102,rt102,rt102,rt102,rt102,rt102,rt323,rt323,rt3,rt3,rt222,rt78,rt78,rt78,rt222,rt78,rt78,rt78,rt222,rt78,rt786,(126042459,2126830),(126412913,2119713),rt944,rt945],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt1,rt6,rt0,rt11,rt9,rt69,rt0,rt2,rt9,rt3,rt0,rt4,rt0,rt2,rt1,rt9,rt1,rt1,rt2,rt89,rt64,rt0,rt240,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt0,rt0,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt90,rt90,rt50,rt51],
quote90 11937 115314591940 5345201830 148216178 1784528 0 0 0 0 0 0 [rt0,rt2,rt0,rt3,rt1,(176661729,1478967),rt13,rt1,rt3,rt3,rt4,rt2,rt0,rt1,rt13,rt3,rt0,rt0,rt2,rt787,rt788,rt3,rt1,rt946,rt947] [rt103,rt103,rt103,rt103,rt103,rt103,rt324,rt324,rt789,rt789,rt223,rt66,rt66,rt66,rt223,rt66,rt66,rt66,rt223,rt66,rt66,rt948,rt948,rt946,rt947],
quote90 11937 115434090002 2709030138 149162994 1773709 0 0 0 0 0 0 [rt3,rt2,rt3,rt1,rt1,rt2,rt0,rt3,rt0,rt1,rt0,rt2,rt0,rt1,rt4,rt0,rt0,rt3,rt0,rt790,rt791,rt3,(205406667,1247287),rt949,rt950] [rt104,rt104,rt104,rt104,rt104,rt104,rt325,rt325,rt415,rt415,rt224,rt79,rt79,rt79,rt224,rt79,rt79,rt79,rt224,rt79,rt792,rt951,rt951,rt949,rt950],
quote90 11937 113765754995 1612624606 135944316 1964816 0 0 0 0 0 0 [rt3,rt3,rt3,rt220,rt221,rt252,rt4,rt4,rt2,rt4,rt2,rt0,rt2,rt1,rt2,rt0,rt0,rt1,rt0,rt793,rt794,(298700577,822646),(203555735,1257746),rt579,rt580] [rt19,rt19,rt19,rt19,rt19,rt19,rt155,rt155,rt1,rt1,rt225,rt80,rt80,rt80,rt225,rt80,rt80,rt80,rt225,rt80,rt796,rt952,rt952,rt579,rt580],
quote90 11937 114304050354 4306502804 156523249 1689605 0 0 0 0 0 0 [rt13,rt2,rt2,rt0,rt1,rt389,rt0,rt3,rt1,rt2,rt1,rt1,rt1,rt2,rt4,rt1,rt1,rt3,rt3,(120083226,2241319),(85289907,3208097),rt3,(206437280,1241463),(143431446,1851998),(143872384,1845354)] [rt34,rt34,rt34,rt34,rt34,rt34,rt315,rt315,rt1,rt1,rt350,rt149,rt149,rt149,rt350,rt149,rt149,rt149,rt350,rt149,(106305359,2547222),(122367849,2197427),(122367849,2197427),(143431446,1851998),(143872384,1845354)]]
private theorem success : checkAll p_27_8_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23768352895633820,42239348606571152,37595344566374664,49824015591510584,32428016608037060,46148702746611320,44355699276675504,51834060729448360⟩,⟨23768352717296692,38841168514120448,33170707053400464,44779670663165952,29567234667566720,42044262359237928,38104725083070296,47117900587683232⟩,⟨21667103029964816,29362440138071636,29852228792935740,37180840832212344,27418488263067484,35197069073299544,33275214684207452,39635218015709696⟩,⟨14453050102458974,28565903851314684,29852227399824932,36422263806965880,24945577289148492,34391916333164720,33275213291096644,38976900488285496⟩,⟨11893789034840604,26766801068662340,28452300731142996,34785105418536392,22951707176989024,32535264486921392,32073101111049932,37484739790843912⟩,⟨10532120674565580,26766800268079132,25140597591299312,33181443747978372,21695124769343492,31879756479717836,29668341531341448,36118321181578736⟩,⟨9530529736441398,23745546778095688,25140596133292604,31685051637495516,20593862736988752,29504496301430800,29320052077946884,34669299837744772⟩,⟨9530529602774810,23745546644429100,23189337700019616,30692613396403948,19671918186609884,29024583707486288,27809283228607116,33746108773236040⟩,⟨4461653878599665,22360306264623324,21238077713619376,29513681130811776,15673572089628258,27683934999182508,25542562962435844,32308859343996456⟩,⟨4461653049886121,20343555871287396,21238076884905832,28581217945231484,15673571260914714,26330653842631868,25542562133722300,31546458922994396⟩,⟨4461652912978609,20343555734379884,21238076747998320,28581217808323972,15673571124007202,26330653705724356,25542561996814788,31546458786086884⟩,⟨3874212901262819,18377223431222720,21238075270347984,27672065532728556,15600015141982106,25011203908432848,25542560519164452,30803117705955240⟩,⟨3874212458076623,18377222988036524,18344097765647592,26122924739291388,14731436755038926,24519797503971828,23474997223178708,29562622477461688⟩,⟨1308872139364705,12439395806412506,12556143235942536,18738627165564736,10388546629577336,17283104483921626,17009000871924688,22163670249641616⟩,⟨5393484716,5116565897784203,6085697998969079,11202258503268566,6891654797431234,12060226122484128,12977347402915594,18145918727968488⟩]
private theorem credit : claim92 p_27_8_0_0_0 mn introIndices startCap (flat92 53030106663308352) qs92 = true := by decide +kernel
private theorem amount : price p_27_8_0_0_0 lg 53030106663308352 ≤ 99109314727471312 := by decide +kernel
theorem cert : Cert p_27_8_0_0_0 vx1 99109314727471312 := approve _ lg mn tickets _ success 53030106663308352 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_27_8_0_0_0 99109314727471312 ≤ 103037397959742325 := by decide +kernel
end p_27_8_0_0_0_v
namespace p_27_8_8_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![409386999323,140943996575,23057901220,465960022],
vx0,
![1116245228561,0,6455502245,0],
vx0,
![0,0,0,537292140],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,83275991613,9299734178,2105855478],
![14123827930133,657130637845,145214888252,0],
vx0,
![27564707872140,557608289048,12271418591,0],
vx5] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1938076874103,114304928995,18469751700,464365706]
  | some i => match i.val with
    | 1 => ![339162329772,51041109132,8669967027,546762869]
    | 3 => ![767455448361,58268899848,12751569678,278809628]
    | 4 => ![595596400800,54817640343,11113764253,364869780]
    | 5 => ![1614577740873,113673920820,15386827296,562667710]
    | 7 => ![1614577740873,113673920820,15573434423,562667710]
    | 9 => ![1671672699483,120658672044,19663630967,543235628]
    | 10 => ![1614577740873,113673920820,15386827296,562667710]
    | 12 => ![1691322545043,121161874490,19965861825,536745570]
    | 13 => ![1614577740873,113673920820,16578821648,562667710]
    | 15 => ![1832263340163,121641656451,20254037623,493614746]
    | 16 => ![2536480203943,128004575059,23665301823,357766570]
    | 17 => ![1614577740873,113673920820,15954821773,562667710]
    | 18 => ![1739618968622,117294141070,17642785247,520794278]
    | 23 => ![1841654747475,117141092574,17550856200,491018794]
    | 24 => ![1683267640863,115008858606,16041437623,539405958]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt802,rt2,rt4,rt613,rt416,rt351,rt0,rt258,rt2,rt2,rt550,rt1,rt3,rt0,rt0,rt0,rt2,rt3,rt4,rt295,rt296,(305451629,798909),rt814,rt140,rt157] [rt44,rt44,rt44,rt44,rt44,rt44,rt48,rt48,rt167,rt167,rt86,rt20,rt20,rt20,rt86,rt20,rt20,rt20,rt86,rt20,rt20,rt378,rt378,rt140,rt157],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt0,rt594,rt2,rt1,rt352,rt353,rt3,rt186,rt1,rt1,rt0,rt3,rt2,rt2,rt0,rt3,rt4,rt1,rt4,rt354,rt355,rt3,(193507149,1339359),rt272,rt273] [rt45,rt45,rt45,rt45,rt45,rt45,rt49,rt49,rt168,rt168,rt115,rt32,rt32,rt32,rt115,rt32,rt32,rt32,rt115,rt32,rt356,rt720,rt720,rt272,rt273],
quote90 11937 54816855342 8044308052 168390311 1554003 168390311 1554003 123057078 2184186 98351840 2765732 [rt417,rt0,rt2,rt0,rt2,rt357,rt0,rt1,rt0,rt4,rt616,rt1,rt3,rt0,rt0,rt2,rt3,rt1,rt1,rt358,rt418,(310146674,782402),(191563656,1355466),rt274,rt275] [rt46,rt46,rt46,rt46,rt46,rt46,rt169,rt169,rt170,rt170,rt116,rt33,rt33,rt33,rt116,rt33,rt33,rt33,rt116,rt33,rt359,rt721,rt721,rt274,rt275],
quote90 11937 113673112260 5126234290 130396771 2048409 0 0 0 0 0 0 [rt6,rt6,rt11,rt4,rt9,rt2,rt0,rt4,rt4,rt0,rt6,rt1,rt2,rt0,rt4,rt9,rt2,rt6,rt9,rt171,rt55,rt1,rt255,rt41,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt25,rt25,rt16,rt10,rt10,rt10,rt16,rt10,rt10,rt10,rt16,rt10,rt56,rt108,rt108,rt41,rt36],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt2,rt1,rt2,rt2,rt0,rt2,rt0,rt1,rt0,rt2,rt500,rt13,rt0,rt0,rt0,rt4,rt0,rt4,rt0,rt361,rt55,rt1,rt0,rt41,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt25,rt25,rt16,rt10,rt10,rt10,rt16,rt10,rt10,rt10,rt16,rt10,rt56,rt108,rt108,rt41,rt36],
quote90 11937 120657888722 4758370303 166640868 1573993 0 0 0 0 0 0 [rt2,rt2,rt1,rt2,rt1,rt419,rt0,rt1,rt0,rt3,rt1,rt0,rt1,rt3,rt1,rt2,rt3,rt2,rt1,rt420,rt421,(317132313,757841),(195878371,1319707),rt276,rt277] [rt54,rt54,rt54,rt54,rt54,rt54,rt196,rt196,rt227,rt227,rt133,rt31,rt31,rt31,rt133,rt31,rt31,rt31,rt133,rt31,rt31,rt722,rt722,rt276,rt277],
quote90 11937 113673112260 5478213892 130396771 2048409 0 0 0 0 0 0 [rt2,rt4,rt0,rt0,rt4,rt4,rt0,rt0,rt0,rt9,rt0,rt6,rt2,rt0,rt1,rt1,rt4,rt2,rt4,rt171,rt55,rt1,rt255,rt41,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt25,rt2,rt16,rt10,rt10,rt10,rt16,rt10,rt10,rt10,rt16,rt10,rt56,rt108,rt108,rt41,rt36],
quote90 11937 121161079323 4546636189 169202148 1544726 0 0 0 0 0 0 [rt0,rt1,rt1,rt2,rt2,rt0,rt0,rt1,rt2,rt2,(255047722,976126),rt2,rt13,rt2,rt0,rt0,rt4,rt3,rt1,rt362,rt363,rt3,(196100585,1317866),rt278,rt279] [rt47,rt47,rt47,rt47,rt47,rt47,rt172,rt172,rt2,rt2,rt117,rt24,rt24,rt24,rt117,rt24,rt24,rt24,rt117,rt24,rt24,rt723,rt723,rt278,rt279],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt1,rt4,rt4,rt9,rt11,rt2,rt2,rt4,rt4,rt0,rt2,rt11,rt0,rt2,rt0,rt4,rt11,rt1,rt4,rt364,rt55,rt2,rt255,rt41,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt2,rt25,rt16,rt10,rt10,rt10,rt16,rt10,rt10,rt10,rt16,rt10,rt56,rt108,rt108,rt41,rt36],
quote90 11937 121640868911 4461133498 171644316 1520549 0 0 0 0 0 0 [rt9,rt6,rt2,rt6,rt0,rt1,rt0,rt4,rt1,rt0,rt6,rt2,rt4,rt0,rt9,rt0,rt2,rt4,rt2,rt602,rt603,(320072566,747503),(197694434,1304657),rt424,rt425] [rt70,rt70,rt70,rt70,rt70,rt70,rt268,rt268,rt0,rt2,rt173,rt57,rt57,rt57,rt173,rt57,rt57,rt57,rt173,rt57,rt604,rt953,rt953,rt424,rt425],
quote90 11937 128003768127 1415451140 200553333 1280963 0 0 0 0 0 0 [rt3,rt4,rt2,rt0,rt4,rt2,rt2,rt1,rt2,rt0,rt0,rt0,rt3,rt2,rt1,rt0,rt0,rt0,rt0,(125126319,2144431),(77438469,3548250),rt3,(205658165,1245866),rt954,rt955] [rt174,rt174,rt174,rt174,rt174,rt174,rt11,rt11,rt605,rt605,rt365,rt150,rt150,rt150,rt365,rt150,rt150,rt150,rt365,rt150,(126988632,2108652),rt956,rt956,rt954,rt955],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt2,rt9,rt2,rt6,rt6,rt2,rt0,rt4,rt11,rt1,rt1,rt0,rt1,rt2,rt3,rt9,rt4,rt0,rt1,rt366,rt55,rt1,rt255,rt41,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt2,rt25,rt16,rt10,rt10,rt10,rt16,rt10,rt10,rt10,rt16,rt10,rt56,rt108,rt108,rt41,rt36],
quote90 11937 117293341802 5279507665 149515057 1769686 0 0 0 0 0 0 [rt1,rt1,rt2,rt1,(241681944,1042309),(178209888,1466136),rt1,rt1,rt3,rt3,rt2,rt0,rt0,rt1,rt3,rt1,rt0,rt2,rt2,rt892,rt893,rt1,rt0,rt957,rt958] [rt134,rt134,rt134,rt134,rt134,rt134,rt422,rt422,rt423,rt423,rt269,rt112,rt112,rt112,rt269,rt112,rt112,rt112,rt269,rt112,rt896,rt959,rt959,rt957,rt958],
quote90 11937 117140287542 2614989801 148735999 1778589 0 0 0 0 0 0 [rt13,rt0,rt3,rt1,rt0,rt2,rt0,rt3,rt4,rt2,rt0,rt0,rt0,rt0,rt0,rt2,rt2,rt0,rt1,rt606,rt607,rt3,(197800638,1303776),rt426,rt427] [rt71,rt71,rt71,rt71,rt71,rt71,rt270,rt270,rt300,rt300,rt175,rt58,rt58,rt58,rt175,rt58,rt58,rt58,rt175,rt58,rt608,rt960,rt960,rt426,rt427],
quote90 11937 115008066778 1531686522 135944316 1964816 0 0 0 0 0 0 [rt3,rt3,rt3,rt220,rt1,rt2,rt2,rt1,rt1,rt1,rt0,rt4,rt0,rt0,rt2,rt0,rt0,rt1,rt2,rt609,rt610,rt1,(196009495,1318621),rt428,rt429] [rt19,rt19,rt19,rt19,rt19,rt19,rt271,rt271,rt301,rt301,rt176,rt59,rt59,rt59,rt176,rt59,rt59,rt59,rt176,rt59,rt611,rt961,rt961,rt428,rt429],
quote90 11937 114304050354 4306502804 156523249 1689605 0 0 0 0 0 0 [rt3,rt1,rt2,rt4,rt0,rt389,rt1,rt3,rt0,rt1,(247335814,1010361),rt2,rt1,rt2,rt0,rt2,rt2,rt3,rt1,(112901495,2389850),(66030749,4181535),rt3,(198891040,1294740),rt909,rt910] [rt34,rt34,rt34,rt34,rt34,rt34,rt612,rt612,rt0,rt799,rt367,rt151,rt151,rt151,rt367,rt151,rt151,rt151,rt367,rt151,(108281512,2500075),(117894737,2283365),(117894737,2283365),rt909,rt910]]
private theorem success : checkAll p_27_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23748261202219368,42219256913156680,37575252872960200,49803923898096120,32407924914622592,46128611053196848,44335607583261040,51813969036033888⟩,⟨23748260936600176,38821076733423920,33150615272703940,44759578882469424,29547142886870192,42024170578541400,38084633302373768,47097808806986688⟩,⟨14623892031254728,30165485029126372,29832136906670188,37160748945946848,27536863445720632,35176977187033988,33255122797941896,39615126129444136⟩,⟨14623888718593704,28556790511422492,29832133594009164,36402170001150168,24925483483332716,34386155083605440,33255119485280872,38956806682469720⟩,⟨12009947148893934,26755555220247956,28449562282686972,34768088625944492,22939389630182960,32529857692895756,32053005169689312,37465979226513744⟩,⟨10557990235291162,26755554631205240,25161638666885648,33165581355762468,21697406940993764,31873686368324888,29654299335715816,36102257401771872⟩,⟨9722850828315258,23741206214271140,25161635193585784,31676054915698536,20587254707524116,29499992155246128,29308706580198244,34654125092064832⟩,⟨9722850528490062,23741205914445944,23231786848101772,30684198528194916,19681887417764844,29020093027006348,27802963300606532,33732719871225392⟩,⟨4448262820170007,22356132103462892,21301934959230108,29507426120431496,15660181031198600,27679760838022076,25545107982758568,32297952303896656⟩,⟨4448262641170319,20338343836204848,21301934780230420,28582863557071084,15660180852198912,26325441807549320,25545107803758880,31537068257726480⟩,⟨4448262484433059,20338343679467588,21301934623493160,28582863400333824,15660180695461652,26325441650812060,25545107647021620,31537068100989220⟩,⟨3864820031740971,18370996631341176,21301930961418640,27681411413507604,15590622272460258,25004977108551300,25545103984947100,30795202668423476⟩,⟨3864817013180559,18370993612780764,18395742787911952,26129672597919456,14722041310142862,24513568128716064,23479333429634416,29556051726282028⟩,⟨3864816874711887,11701487270248800,12583372339550724,18750694983437160,10379151452889268,17275579123724024,17019198801841760,22165933507185704⟩,⟨7765692508,5116568269991995,6085700371176871,11202260875476358,6891657169639026,12060228494691920,12977349775123386,18145921100176280⟩]
private theorem credit : claim92 p_27_8_8_0_0 mn introIndices startCap (flat92 53010016596440320) qs92 = true := by decide +kernel
private theorem amount : price p_27_8_8_0_0 lg 53010016596440320 ≤ 95036572712220189 := by decide +kernel
theorem cert : Cert p_27_8_8_0_0 vx1 95036572712220189 := approve _ lg mn tickets _ success 53010016596440320 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_27_8_8_0_0 95036572712220189 ≤ 98964655944491202 := by decide +kernel
end p_27_8_8_0_0_v
namespace p_27_9_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![506676120405,88854139232,32565639096,374072240],
vx0,
vx10,
![0,0,0,493106534],
vx8,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,4903117780,2570578195,2103173635],
![13780868473365,713042650232,137845175658,0],
![0,546327353639,37898478026,0],
![29925221619630,0,0,0],
vx7] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1881153229541,114029964230,17927271911,480100982]
  | some i => match i.val with
    | 1 => ![339162338038,51041099034,8669967066,546762948]
    | 3 => ![767455439773,58268899848,12751569564,270204070]
    | 4 => ![649613274801,55817115410,11628541666,297596490]
    | 5 => vx22
    | 7 => vx21
    | 9 => ![1694712673541,114675914747,16891626058,535625950]
    | 10 => vx22
    | 12 => ![1723706352375,115038453449,17230574951,526049906]
    | 13 => ![1614577598482,113673907249,16578821692,562667710]
    | 15 => ![1832255030541,116395704327,20768801492,493617060]
    | 16 => ![2541519526722,125050616210,24220517323,359193777]
    | 17 => vx21
    | 18 => vx11
    | 23 => ![1846941960132,115434874841,17601241642,489557236]
    | 24 => ![1683267575370,113766573736,16041437702,539405958]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt307,rt185,rt482,rt4,rt160,rt161,rt2,rt0,rt4,rt1,rt0,rt1,rt1,rt1,rt1,rt0,rt1,rt2,rt2,rt403,rt404,rt3,(195109771,1326077),rt191,rt166] [rt14,rt14,rt14,rt14,rt14,rt14,rt48,rt48,rt192,rt192,rt128,rt27,rt27,rt27,rt128,rt27,rt27,rt27,rt128,rt27,rt27,rt713,rt713,rt191,rt166],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt0,rt251,rt0,rt187,rt214,rt188,rt3,rt186,rt0,rt0,rt0,rt1,rt1,rt0,rt1,rt3,rt1,rt2,rt1,rt405,rt406,rt1,(199953181,1285937),rt318,rt319] [rt22,rt22,rt22,rt22,rt22,rt22,rt49,rt49,rt299,rt299,rt129,rt43,rt43,rt43,rt129,rt43,rt43,rt43,rt129,rt43,rt407,rt807,rt807,rt318,rt319],
quote90 11937 55816333041 8022729763 176189969 1482876 176189969 1482876 134217601 1990835 102907393 2633591 [rt1,rt483,rt0,rt870,rt230,rt156,rt0,rt253,rt0,rt0,rt592,rt1,rt1,rt2,rt0,rt0,rt2,rt1,rt1,rt408,rt409,rt1,(198620546,1296981),rt320,rt321] [rt17,rt17,rt17,rt17,rt17,rt17,rt88,rt88,rt193,rt193,rt130,rt28,rt28,rt28,rt130,rt28,rt28,rt28,rt130,rt28,rt28,rt808,rt808,rt320,rt321],
quote90 11937 113673112260 5126234290 135210282 1975877 0 0 0 0 0 0 [rt9,rt4,rt11,rt6,rt11,rt2,rt0,rt2,rt11,rt0,rt4,rt0,rt6,rt0,rt4,rt6,rt2,rt4,rt4,rt89,rt64,rt1,rt240,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt1,rt0,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt90,rt90,rt50,rt51],
quote90 11937 113673112260 5374504535 135210282 1975877 0 0 0 0 0 0 [rt0,rt0,rt0,rt1,rt1,rt69,rt0,rt2,rt0,rt1,rt1,rt3,rt0,rt3,rt2,rt0,rt0,rt0,rt2,rt89,rt64,rt3,rt240,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt267,rt267,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt90,rt90,rt50,rt51],
quote90 11937 114675099434 4976544043 143149302 1856250 0 0 0 0 0 0 [rt1,rt2,rt2,rt2,rt0,rt492,rt0,rt0,rt4,rt3,rt3,rt3,rt2,rt3,rt3,rt0,(325376707,728854),rt1,rt3,rt410,rt411,rt3,(203685161,1257014),rt714,rt715] [rt52,rt52,rt52,rt52,rt52,rt52,rt194,rt194,rt298,rt298,rt131,rt29,rt29,rt29,rt131,rt29,rt29,rt29,rt131,rt29,rt29,rt716,rt716,rt714,rt715],
quote90 11937 113673112260 5478213892 135210282 1975877 0 0 0 0 0 0 [rt2,rt1,rt2,rt0,rt1,rt11,rt2,rt0,rt4,rt6,rt2,rt4,rt2,rt0,rt1,rt0,rt0,rt1,rt0,rt89,rt64,rt0,rt240,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt4,rt1,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt90,rt90,rt50,rt51],
quote90 11937 115037632142 4779350576 146021749 1812967 0 0 0 0 0 0 [rt0,rt1,rt1,rt1,rt2,(174046148,1500643),rt4,rt1,rt0,rt2,rt3,rt0,rt3,rt2,rt4,rt0,rt2,rt3,rt1,rt412,rt413,(300492753,816345),(204013042,1255162),rt717,rt718] [rt53,rt53,rt53,rt53,rt53,rt53,rt195,rt195,rt0,rt0,rt132,rt30,rt30,rt30,rt132,rt30,rt30,rt30,rt132,rt30,rt30,rt719,rt719,rt717,rt718],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt0,rt4,rt6,rt6,rt4,rt118,rt21,rt2,rt2,rt1,rt2,rt11,rt0,rt6,rt0,rt2,rt11,rt0,rt0,rt414,rt64,rt0,rt240,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt2,rt0,rt18,rt8,rt8,rt8,rt4,rt8,rt8,rt8,rt4,rt8,rt8,rt90,rt90,rt50,rt51],
quote90 11937 116394896294 4663294453 176006721 1484395 0 0 0 0 0 0 [rt6,rt2,rt6,rt9,rt2,rt1,rt0,rt6,rt2,rt2,rt4,rt0,rt9,rt0,rt6,rt2,rt4,rt6,rt6,rt782,rt783,(306082368,796692),(205240577,1248225),rt941,rt942] [rt101,rt101,rt101,rt101,rt101,rt101,rt322,rt322,rt1,rt2,rt254,rt65,rt65,rt65,rt254,rt65,rt65,rt65,rt254,rt65,rt65,rt943,rt943,rt941,rt942],
quote90 11937 125049807800 1591641096 205258549 1248124 0 0 0 0 0 0 [rt3,rt1,rt0,rt1,rt2,(244651626,1025529),rt0,rt3,rt0,rt0,rt0,rt0,rt3,rt0,rt0,rt0,rt0,rt3,rt2,rt784,rt785,rt3,(213261393,1202903),rt944,rt945] [rt102,rt102,rt102,rt102,rt102,rt102,rt323,rt323,rt3,rt3,rt222,rt78,rt78,rt78,rt222,rt78,rt78,rt78,rt222,rt78,rt786,(126007514,2127501),(126412913,2119713),rt944,rt945],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt0,rt6,rt2,rt6,rt9,rt69,rt2,rt0,rt4,rt2,rt1,rt3,rt1,rt0,rt2,rt6,rt1,rt2,rt0,rt89,rt64,rt2,rt240,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt0,rt4,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt90,rt90,rt50,rt51],
quote90 11937 115314591940 5345201830 148216178 1784528 0 0 0 0 0 0 [rt2,rt1,rt2,rt3,(239582386,1054173),rt2,rt13,rt1,rt3,rt3,rt1,rt4,rt2,rt3,rt3,rt3,rt0,rt4,rt1,rt787,rt788,rt3,rt1,rt946,rt947] [rt103,rt103,rt103,rt103,rt103,rt103,rt324,rt324,rt0,rt1,rt223,rt66,rt66,rt66,rt223,rt66,rt66,rt66,rt223,rt66,rt66,rt948,rt948,rt946,rt947],
quote90 11937 115434090002 2709030138 149162994 1773709 0 0 0 0 0 0 [rt3,rt1,rt1,rt1,rt2,rt2,rt0,rt3,rt1,rt2,rt0,rt0,rt2,rt1,rt6,rt2,rt1,rt3,rt1,rt790,rt791,rt3,rt0,rt949,rt950] [rt104,rt104,rt104,rt104,rt104,rt104,rt325,rt325,rt415,rt1,rt224,rt79,rt79,rt79,rt224,rt79,rt79,rt79,rt224,rt79,rt792,rt951,rt951,rt949,rt950],
quote90 11937 113765754995 1612624606 135944316 1964816 0 0 0 0 0 0 [rt3,rt3,rt3,rt220,rt221,rt2,rt0,rt2,rt2,rt2,rt2,rt0,rt1,rt1,rt1,rt4,rt0,rt1,rt2,rt793,rt794,rt3,(203555735,1257746),rt579,rt580] [rt19,rt19,rt19,rt19,rt19,rt19,rt155,rt155,rt1,rt795,rt225,rt80,rt80,rt80,rt225,rt80,rt80,rt80,rt225,rt80,rt796,rt952,rt952,rt579,rt580],
quote90 11937 114029101476 3706668520 151925961 1742138 0 0 0 0 0 0 [rt2,rt4,rt1,rt0,rt0,rt392,rt1,rt1,rt4,rt2,rt1,rt0,rt1,rt0,rt0,rt0,rt4,rt13,rt3,(118806803,2265842),(84204734,3252383),rt1,rt0,rt868,rt869] [rt35,rt35,rt35,rt35,rt35,rt35,rt316,rt316,rt1,(236483754,1071682),rt622,rt235,rt235,rt235,rt622,rt235,rt235,rt235,rt622,rt235,(104952800,2579492),(121986271,2204758),(121986271,2204758),rt868,rt869]]
private theorem success : checkAll p_27_9_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22106877160429872,40577872871367200,35933868831170712,48162539856306640,30766540872833108,44487227011407360,42694223541471552,50172584994244400⟩,⟨22106876982092740,37179692778916496,31509231318196512,43118194927961992,27905758932362764,40382786624033976,36443249347866344,45456424852479264⟩,⟨12791575760365826,28533897945977872,28190753057731788,35519365097008316,25757012527863528,33535593338095588,31613738949003496,37973742280505744⟩,⟨12791574378684194,26904428127539908,28190751676050156,34760788083191044,23284101565373708,32730440609389936,31613737567321864,37315424764510720⟩,⟨10232313298919020,25105325332740756,26790824995221412,33123629682614764,21290231441067440,30873788750999796,30411625375128340,35823264054922332⟩,⟨8870644938644030,25105324532157536,23479121855377712,31519968012056744,20033649033421896,30218280743796228,28006865795419844,34456845445657120⟩,⟨7869054000519785,22084071042174100,23479120397371016,30023575901573904,18932387001067160,27843020565509212,27658576342025296,33007824101823160⟩,⟨7869053857988881,22084070899643196,21527861955233708,29031137651618024,18010442441823974,27363107962700380,26147807483821208,32084633028450096⟩,⟨2800178133813721,20698830519837408,19576601968833460,27852205386025852,14012096344842314,26022459254396604,23881087217649940,30647383599210528⟩,⟨2800177305100181,18682080126501484,19576601140119920,26919742200445564,14012095516128774,24669178097845956,23881086388936400,29884983178208468⟩,⟨2800177154561085,18682079975962388,19576600989580824,26919742049906468,14012095365589678,24669177947306860,23881086238397304,29884983027669372⟩,⟨2212737142845309,16715747672805226,19576599511930492,26010589774311060,13938539383564598,23349728150015352,23881084760746972,29141641947537736⟩,⟨2212736699659109,16715747229619026,16682622007230096,24461448980873888,13069960996621412,22858321745554328,21813521464761216,27901146719044176⟩,⟨2212736292982361,10777920047994920,9611997521507140,17077151407147234,8727070871159743,15621628725504040,15347525113507110,20502194491224072⟩,⟨6345426396,4922486804271892,5373617625620663,10296098084466158,6137868034510226,11110831690654410,11511479314704494,16484442970848676⟩]
private theorem credit : claim92 p_27_9_0_0_0 mn introIndices startCap (flat92 51368630928104408) qs92 = true := by decide +kernel
private theorem amount : price p_27_9_0_0_0 lg 51368630928104408 ≤ 97442732106789151 := by decide +kernel
theorem cert : Cert p_27_9_0_0_0 vx1 97442732106789151 := approve _ lg mn tickets _ success 51368630928104408 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_27_9_0_0_0 97442732106789151 ≤ 101221828151910220 := by decide +kernel
end p_27_9_0_0_0_v
namespace p_27_9_1_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![506676120405,88854139232,3228433613,794265575],
![0,0,20938421630,0],
vx10,
vx32,
vx8,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,713494999127,1647018356,0],
![13780868473365,0,137944627768,2147247090],
![0,2602443695,1047843958,0],
![29925221619630,414288810048,37674741797,0],
![22461283544191,133886868782,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1758905136183,113674026244,16762258208,562668741]
  | some i => match i.val with
    | 1 => ![339162338038,51041099034,8669967065,546762948]
    | 3 => ![767455439773,58268899848,12751569863,270204070]
    | 4 => ![649613274801,55817115410,11628541665,297596287]
    | 5 => vx23
    | 7 => vx23
    | 9 => ![1694712673541,115118977531,16891626001,546517941]
    | 10 => vx23
    | 12 => ![1723706352375,115641775791,17230574700,540674231]
    | 13 => ![1614577598482,113674004167,16578821691,562668741]
    | 15 => ![1945354184652,119638393035,20313132360,496001306]
    | 16 => ![2744945470541,134489752056,29169213018,334845431]
    | 17 => vx23
    | 18 => ![1762410900654,115390183735,17559405793,543484971]
    | 23 => ![2114028703872,120878840139,20146560151,482136971]
    | 24 => ![1732924492691,114636221239,16514664715,551912496]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt4,rt185,rt482,rt213,rt160,rt161,rt2,rt0,rt4,rt3,rt2,rt1,rt0,rt3,rt1,rt2,rt1,rt1,rt0,rt403,rt404,rt3,(195109771,1326077),rt191,rt166] [rt14,rt14,rt14,rt14,rt14,rt14,rt48,rt48,rt192,rt192,rt128,rt27,rt27,rt27,rt128,rt27,rt27,rt27,rt128,rt27,rt27,rt713,rt713,rt191,rt166],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt0,rt251,rt2,rt187,rt214,rt188,rt1,rt186,rt1,rt1,rt0,rt1,rt0,rt1,rt2,rt13,rt0,rt0,rt4,rt405,rt406,rt3,(199953181,1285937),rt318,rt319] [rt22,rt22,rt22,rt22,rt22,rt22,rt49,rt49,rt1,rt299,rt129,rt43,rt43,rt43,rt129,rt43,rt43,rt43,rt129,rt43,rt407,(118314796,2275295),rt807,rt318,rt319],
quote90 11937 55816333041 8022729763 176189969 1482876 176189969 1482876 134217601 1990835 102907393 2633591 [rt308,rt0,rt2,rt0,rt230,rt156,rt0,rt253,rt1,rt2,rt1,rt0,rt3,rt2,rt2,rt2,rt0,rt3,rt1,rt408,rt409,rt3,(198620546,1296981),rt320,rt321] [rt17,rt17,rt17,rt17,rt17,rt17,rt88,rt88,rt193,rt193,rt130,rt28,rt28,rt28,rt130,rt28,rt28,rt28,rt130,rt28,rt28,(117597206,2289081),rt808,rt320,rt321],
quote90 11937 113673112260 5126234290 135210282 1975877 0 0 0 0 0 0 [rt6,rt11,rt9,rt4,rt2,rt2,rt0,rt4,rt4,rt0,rt4,rt0,rt6,rt1,rt4,rt4,rt6,rt11,rt6,rt89,rt64,(297175437,828008),rt240,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt2,rt0,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt90,rt90,rt50,rt51],
quote90 11937 113673112260 5374504535 135210282 1975877 0 0 0 0 0 0 [rt1,rt1,rt1,rt0,rt2,rt69,rt1,rt2,rt0,rt0,rt586,rt1,rt0,rt3,rt0,rt2,rt0,rt2,rt0,rt89,rt64,(297175437,828008),rt240,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt1,rt1,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt90,rt90,rt50,rt51],
quote90 11937 115118065075 4960390462 143149302 1856250 0 0 0 0 0 0 [rt2,rt0,rt0,rt0,rt0,rt0,rt0,rt0,rt1,rt1,rt3,rt3,rt0,rt13,rt3,rt1,rt3,rt1,rt3,rt410,rt411,rt3,rt0,rt714,rt715] [rt52,rt52,rt52,rt52,rt52,rt52,rt194,rt194,rt1,rt1,rt131,rt29,rt29,rt29,rt131,rt29,rt29,rt29,rt131,rt29,rt29,rt716,rt716,rt714,rt715],
quote90 11937 113673112260 5478213892 135210282 1975877 0 0 0 0 0 0 [rt4,rt1,rt4,rt2,rt0,rt11,rt0,rt2,rt0,rt9,rt0,rt4,rt0,rt0,rt1,rt0,rt0,rt0,rt0,rt89,rt64,rt4,rt240,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt0,rt0,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt90,rt90,rt50,rt51],
quote90 11937 115640868830 4756425277 146021749 1812967 0 0 0 0 0 0 [rt1,rt2,rt1,rt4,rt2,rt0,rt2,rt3,rt0,rt0,rt1,rt4,rt3,rt2,rt0,rt1,rt0,rt3,rt1,rt412,rt413,rt1,(204013042,1255162),rt717,rt718] [rt53,rt53,rt53,rt53,rt53,rt53,rt195,rt195,(228054229,1119314),rt0,rt132,rt30,rt30,rt30,rt132,rt30,rt30,rt30,rt132,rt30,rt30,rt719,rt719,rt717,rt718],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt0,rt4,rt2,rt21,rt2,rt118,rt4,rt9,rt11,rt0,rt0,rt6,rt1,rt11,rt0,rt6,rt9,rt1,rt0,rt414,rt64,rt2,rt240,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt2,rt0,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt90,rt90,rt50,rt51],
quote90 11937 119637513202 4538335636 172145119 1516398 0 0 0 0 0 0 [rt9,rt9,rt2,rt4,rt0,rt2,rt2,rt4,rt0,rt2,rt6,rt0,rt11,rt0,rt6,rt0,rt9,rt21,rt2,(124420592,2157990),(85428637,3202435),rt3,(206519576,1240998),(143453111,1851672),(143887205,1845131)] [rt724,rt724,rt724,rt724,rt724,rt724,(78823138,3482527),(78823138,3482527),rt1,rt0,(144054411,1842611),rt466,rt466,rt466,(144054411,1842611),rt466,rt466,rt466,(144054411,1842611),rt466,rt466,(122416631,2196490),(122416631,2196490),(143453111,1851672),(143887205,1845131)],
quote90 11937 134488944588 1028640612 247196650 1011148 0 0 0 0 0 0 [rt13,rt2,rt3,rt0,rt0,rt0,rt0,rt3,rt0,rt0,rt0,rt0,rt3,rt0,rt1,rt2,rt1,rt3,rt0,(145258429,1824469),(100671720,2698440),rt3,(215561860,1189904),(145833484,1815804),(145515701,1820592)] [rt725,rt725,rt725,rt725,rt725,rt725,(104526852,2589654),(104526852,2589654),rt3,rt3,(169758126,1538373),rt467,rt467,rt467,(169758126,1538373),rt467,rt467,rt467,(169758126,1538373),rt467,rt467,(127776539,2093515),(127776539,2093515),(145833484,1815804),(145515701,1820592)],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt0,rt9,rt0,rt9,rt6,rt69,rt2,rt1,rt0,rt1,rt0,rt2,rt2,rt1,rt2,rt4,rt0,rt4,rt2,rt89,rt64,rt2,rt240,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt12,rt12,rt2,rt1,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt8,rt18,rt8,rt8,rt90,rt90,rt50,rt51],
quote90 11937 115389343045 5342720106 148808451 1777761 0 0 0 0 0 0 [rt1,rt3,rt2,(266051547,937438),rt1,rt0,rt3,rt1,rt0,rt1,rt1,rt0,rt0,rt3,rt0,rt3,rt0,rt0,rt0,(117941235,2282472),(81941082,3344763),rt1,(204450738,1252688),(142908491,1859878),(143514612,1850745)] [rt726,rt726,rt726,rt726,rt726,rt726,(72942232,3774687),(72942232,3774687),rt1,(230126428,1107605),(138173506,1931226),rt530,rt530,rt530,(138173506,1931226),rt530,rt530,rt530,(138173506,1931226),rt530,(102131383,2656101),(120837351,2226831),(121190305,2220050),(142908491,1859878),(143514612,1850745)],
quote90 11937 120877923495 2408982855 170733488 1528097 0 0 0 0 0 0 [rt13,rt2,rt1,rt0,rt0,rt1,rt2,rt3,rt0,rt2,rt1,rt6,rt2,rt1,rt0,rt1,rt2,rt1,rt0,(124028657,2165519),(88644181,3081525),rt3,(208427055,1230220),(143955253,1844105),(144230738,1839954)] [rt727,rt727,rt727,rt727,rt727,rt727,(84245362,3250725),(84245362,3250725),(248951664,1001231),rt0,(149476635,1770125),rt531,rt531,rt531,(149476635,1770125),rt531,rt531,rt531,(149476635,1770125),rt531,(110486127,2447477),(122877760,2187631),(123547309,2174767),(143955253,1844105),(144230738,1839954)],
quote90 11937 114635377359 1555967679 139954715 1904387 0 0 0 0 0 0 [rt3,(266365506,936334),rt1,(250222139,994052),rt1,rt2,rt2,rt2,rt0,rt1,rt1,rt1,rt4,rt0,rt1,rt2,rt2,rt2,rt0,(115483021,2329699),(81378965,3367703),rt1,rt1,(142820710,1861201),(143454558,1851650)] [rt728,rt728,rt728,rt728,rt728,rt728,(71994361,3826462),(71994361,3826462),(228547759,1116525),rt1,(137225634,1945509),rt532,rt532,rt532,(137225634,1945509),rt532,rt532,rt532,(137225634,1945509),rt532,(101430761,2676423),(120557060,2232216),(120992649,2223848),(142820710,1861201),(143454558,1851650)],
quote90 11937 113673112260 2742779795 142052965 1872770 0 0 0 0 0 0 [rt0,rt0,rt2,rt1,rt4,rt348,rt2,rt3,rt0,rt2,rt3,rt0,rt3,rt4,rt1,rt0,rt1,rt3,rt1,(116065594,2318507),(81874250,3347490),rt3,rt1,rt871,rt872] [rt26,rt26,rt26,rt26,rt26,rt26,rt266,rt266,rt1,rt1,rt369,rt8,rt8,rt8,rt369,rt8,rt8,rt8,rt369,rt8,(102048084,2658517),rt90,(121166805,2220502),rt871,rt872]]
private theorem success : checkAll p_27_9_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨20226896204641944,38697891915579264,34053887875382776,46282558900518704,28886559917045176,42607246055619424,40814242585683616,48292604038456464⟩,⟨20226895926041736,35299711722865488,29629250262145504,41238213871910992,26025777876311752,38502805567982960,34563268291815332,43576443796428256⟩,⟨10911594704403764,26653916890015812,26310772001769700,33639384041046308,23877031471901436,31655612282133500,29733757893041408,36093761224543680⟩,⟨10911584190992532,25024437939848244,26310761488358468,32880797895499424,21404111377682024,30850450421698244,29733747379630176,35435434576819060⟩,⟨8352313450965551,23225325484787288,24910825147267920,31243629834661320,19410231593113968,28993788903046300,28531625527174852,33943264206968856⟩,⟨6990645092290188,23225324685804144,21599122009024304,29639968165703372,18153649187068500,28338280897442812,26126865949066436,32576845599303720⟩,⟨5989044457050984,20204061498705280,21599110853902204,28143566358105124,17052377457598348,25963011022040392,25778566798556476,31127814558354364⟩,⟨5989044323384396,20204061365038692,19647852420629212,27151128117013556,16130432907219478,25483098428095880,24267797949216716,30204623493845612⟩,⟨920157371519057,18402422104166308,17038824930872158,23259533335795788,12132075582547534,24142438492101840,22001066455355180,28767362836915772⟩,⟨920154390943801,16432586477658966,17038821950296902,22558605464524912,12132072601972278,22771006795321544,22001063474779924,28004960264052000⟩,⟨920153256271781,16432585342986946,17038820815624882,22558604329852892,12132071467300258,22771005660649524,22001062340107904,28004959129379984⟩,⟨332703570334016,14511987361330924,17038809663752642,21875191409552424,12058505811053304,21453793132457852,22001051188235664,27261608375026436⟩,⟨332697149329683,14511980940326592,14254452227178542,20647984313844508,11189921446291988,20939578876555228,19892879675193108,25875436566698980⟩,⟨332696866448637,8706694177798257,8685749913157951,14300883033625088,6847031444626018,13651400284672190,13321317625714148,18221222457471520⟩,⟨7360377258,4710707907011173,4447999003569507,9158699550203422,5109875448860351,9867778514607994,9557867092052600,14315770157800242⟩]
private theorem credit : claim92 p_27_9_1_0_0 mn introIndices startCap (flat92 49488649971309448) qs92 = true := by decide +kernel
private theorem amount : price p_27_9_1_0_0 lg 49488649971309448 ≤ 95519933689686614 := by decide +kernel
theorem cert : Cert p_27_9_1_0_0 vx1 95519933689686614 := approve _ lg mn tickets _ success 49488649971309448 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_27_9_1_0_0 95519933689686614 ≤ 99117218474952315 := by decide +kernel
end p_27_9_1_0_0_v
namespace p_27_9_8_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![409386999323,95561422595,29513403464,465960022],
![0,0,0,528900558],
vx12,
vx16,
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
![0,83275991613,9299734178,0],
![14123827930133,656379164075,142268040690,2109984503],
![0,0,15218266153,0],
![27564707872140,419840370574,0,0],
![22909134300221,138519392245,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1881153155623,114030140046,17927271849,480101278]
  | some i => match i.val with
    | 1 => vx17
    | 3 => ![767455448362,58268899848,12751569679,278809628]
    | 4 => ![595596400801,54817640343,11113764179,364869780]
    | 5 => vx19
    | 7 => ![1614577740874,113673920819,15573434424,562667710]
    | 9 => ![1671672699484,120658672043,19663631048,543235628]
    | 10 => vx19
    | 12 => ![1691322545044,121161874489,19965861826,536745570]
    | 13 => ![1614577740874,113673920819,16578821649,562667710]
    | 15 => ![1832263340164,121641656450,20254037624,493614746]
    | 16 => ![2536480203944,128004575058,23665301824,357766570]
    | 17 => ![1614577740874,113673920819,15954821774,562667710]
    | 18 => ![1739618968623,117294141069,17642785248,520794278]
    | 23 => ![1841654747476,117141092573,17550856200,491018794]
    | 24 => ![1683267640864,115008858605,16041437624,539405958]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt802,rt593,rt0,rt2,rt416,rt351,rt0,rt258,rt2,rt4,rt550,rt2,rt13,rt2,rt1,rt1,rt4,rt1,rt0,rt295,rt296,rt1,rt814,rt140,rt157] [rt44,rt44,rt44,rt44,rt44,rt44,rt48,rt48,rt167,rt167,rt86,rt20,rt20,rt20,rt86,rt20,rt20,rt20,rt86,rt20,rt20,rt378,rt378,rt140,rt157],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt0,rt1,rt1,(211101148,1215109),rt352,rt353,rt1,rt1,rt2,rt2,(223948843,1142512),rt0,rt0,rt1,rt0,rt1,rt0,rt2,rt1,rt354,rt355,rt1,(193507149,1339359),rt272,rt273] [rt45,rt45,rt45,rt45,rt45,rt45,rt49,rt49,rt168,rt168,rt115,rt32,rt32,rt32,rt115,rt32,rt32,rt32,rt115,rt32,rt356,rt720,rt720,rt272,rt273],
quote90 11937 54816855342 8044308052 168390311 1554003 168390311 1554003 123057078 2184186 98351840 2765732 [rt417,rt0,rt2,rt0,rt615,rt357,rt0,rt493,rt2,rt2,rt616,rt4,rt3,rt2,rt1,rt1,rt0,rt3,rt1,rt358,rt418,rt1,(191563656,1355466),rt274,rt275] [rt46,rt46,rt46,rt46,rt46,rt46,rt169,rt169,rt170,rt170,rt116,rt33,rt33,rt33,rt116,rt33,rt33,rt33,rt116,rt33,rt359,rt721,rt721,rt274,rt275],
quote90 11937 113673112260 5126234290 130396771 2048409 0 0 0 0 0 0 [rt9,rt4,rt4,rt2,rt6,rt360,rt2,rt6,rt6,rt1,rt9,rt0,rt4,rt0,rt6,rt6,rt11,rt11,rt6,rt171,rt55,rt3,rt255,rt41,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt25,rt25,rt16,rt10,rt10,rt10,rt16,rt10,rt10,rt10,rt16,rt10,rt56,rt108,rt108,rt41,rt36],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt0,rt2,rt2,(235961072,1074636),rt0,rt141,rt2,rt1,rt2,rt0,rt500,rt3,rt1,rt3,rt2,rt2,rt0,rt0,rt1,rt361,rt55,rt3,rt255,rt41,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt25,rt25,rt16,rt10,rt10,rt10,rt16,rt10,rt10,rt10,rt16,rt10,rt56,rt108,rt108,rt41,rt36],
quote90 11937 120657888722 4758370303 166640868 1573993 0 0 0 0 0 0 [rt0,rt0,rt0,rt0,rt0,rt419,rt0,rt0,rt0,rt3,rt3,rt0,rt0,rt3,rt3,rt2,rt1,rt0,rt3,rt420,rt421,(317132313,757841),(195878371,1319707),rt276,rt277] [rt54,rt54,rt54,rt54,rt54,rt54,rt196,rt196,rt227,rt0,rt133,rt31,rt31,rt31,rt133,rt31,rt31,rt31,rt133,rt31,rt31,rt722,rt722,rt276,rt277],
quote90 11937 113673112260 5478213892 130396771 2048409 0 0 0 0 0 0 [rt9,rt2,rt2,rt1,rt2,rt4,rt0,rt0,rt2,rt2,rt2,rt9,rt1,rt1,rt3,rt0,rt0,rt0,rt1,rt171,rt55,rt1,rt2,rt41,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt25,rt25,rt16,rt10,rt10,rt10,rt16,rt10,rt10,rt10,rt16,rt10,rt56,rt108,rt108,rt41,rt36],
quote90 11937 121161079323 4546636189 169202148 1544726 0 0 0 0 0 0 [rt0,rt1,rt2,rt2,rt0,rt0,rt0,rt1,rt2,rt0,(255047722,976126),rt0,rt1,rt0,rt0,rt2,rt0,rt3,rt0,rt362,rt363,rt3,(196100585,1317866),rt278,rt279] [rt47,rt47,rt47,rt47,rt47,rt47,rt172,rt172,(172232289,1515676),rt2,rt117,rt24,rt24,rt24,rt117,rt24,rt24,rt24,rt117,rt24,rt24,rt723,rt723,rt278,rt279],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt0,rt4,rt6,rt6,rt6,rt118,rt9,rt9,rt6,rt2,rt1,rt6,rt1,rt4,rt0,rt9,rt11,rt1,rt2,rt364,rt55,rt2,rt255,rt41,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt2,rt2,rt16,rt10,rt10,rt10,rt16,rt10,rt10,rt10,rt16,rt10,rt56,rt108,rt108,rt41,rt36],
quote90 11937 121640868911 4461133498 171644316 1520549 0 0 0 0 0 0 [rt4,rt4,rt6,rt4,rt0,rt0,rt0,rt6,rt2,rt0,rt6,rt2,rt4,rt2,rt9,rt2,rt6,rt6,rt6,rt602,rt603,rt1,(197694434,1304657),rt424,rt425] [rt70,rt70,rt70,rt70,rt70,rt70,rt268,rt268,rt0,rt2,rt173,rt57,rt57,rt57,rt173,rt57,rt57,rt57,rt173,rt57,rt604,rt953,rt953,rt424,rt425],
quote90 11937 128003768127 1415451140 170456489 1530393 0 0 0 0 0 0 [rt3,rt1,rt0,rt0,rt0,rt0,rt1,rt3,rt0,rt1,rt4,rt2,rt1,rt1,rt1,rt0,rt1,rt0,rt4,(125126319,2144431),(77438469,3548250),rt3,rt1,rt954,rt955] [rt174,rt174,rt174,rt174,rt174,rt174,rt11,rt11,rt605,rt605,rt365,rt150,rt150,rt150,rt365,rt150,rt150,rt150,rt365,rt150,(126988632,2108652),rt956,rt956,rt954,rt955],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt2,rt9,rt2,rt6,rt9,rt2,rt0,rt2,rt6,rt0,rt0,rt2,rt2,rt0,rt1,rt4,rt2,rt0,rt1,rt366,rt55,rt0,rt255,rt41,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt25,rt25,rt16,rt10,rt10,rt10,rt16,rt10,rt10,rt10,rt16,rt10,rt56,rt108,rt108,rt41,rt36],
quote90 11937 117293341802 5279507665 149515057 1769686 0 0 0 0 0 0 [rt2,rt0,rt4,rt1,rt2,rt0,rt3,rt1,rt1,rt1,rt0,rt2,rt0,rt1,rt3,rt3,rt1,rt1,rt1,rt892,rt893,rt1,(196646750,1313339),rt957,rt958] [rt134,rt134,rt134,rt134,rt134,rt134,rt422,rt422,rt423,rt423,rt269,rt112,rt112,rt112,rt269,rt112,rt112,rt112,rt269,rt112,rt896,rt959,rt959,rt957,rt958],
quote90 11937 117140287542 2614989801 148735999 1778589 0 0 0 0 0 0 [rt3,rt0,rt3,rt1,(240422644,1049425),(177281314,1473832),rt1,rt1,rt1,rt0,rt1,rt0,rt1,rt0,rt2,rt0,rt0,rt0,rt1,rt606,rt607,(313794596,769576),(197800638,1303776),rt426,rt427] [rt71,rt71,rt71,rt71,rt71,rt71,rt270,rt270,rt300,rt300,rt175,rt58,rt58,rt58,rt175,rt58,rt58,rt58,rt175,rt58,rt608,rt960,rt960,rt426,rt427],
quote90 11937 115008066778 1531686522 135944316 1964816 0 0 0 0 0 0 [rt1,rt1,rt567,rt1,rt221,rt252,rt0,rt2,rt2,rt0,rt0,rt1,rt0,rt1,rt0,rt4,rt0,rt2,rt0,rt609,rt610,rt3,(196009495,1318621),rt428,rt429] [rt19,rt19,rt19,rt19,rt19,rt19,rt271,rt271,rt301,rt0,rt176,rt59,rt59,rt59,rt176,rt59,rt59,rt59,rt176,rt59,rt611,rt961,rt961,rt428,rt429],
quote90 11937 114029101476 3706668520 151925961 1742138 0 0 0 0 0 0 [rt2,rt0,rt1,rt0,rt0,rt392,rt1,rt0,rt1,rt0,rt1,rt0,rt3,rt1,rt0,rt0,rt1,rt3,rt0,(111625072,2420304),(64945577,4254139),rt3,(198247309,1300075),rt912,rt913] [rt35,rt35,rt35,rt35,rt35,rt35,rt632,rt632,rt633,rt633,rt370,rt153,rt153,rt153,rt370,rt153,rt153,rt153,rt370,rt153,(106501975,2542531),(117513159,2290696),(117513159,2290696),rt912,rt913]]
private theorem success : checkAll p_27_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22086791991175192,40557787702112512,35913783661916028,48142454687051952,30746455703578424,44467141842152688,42674138372216864,50152499824989728⟩,⟨22086791725214968,37159607522038720,31489146061318740,43098109671084224,27885673675484988,40362701367156192,36423164090988560,45436339595601504⟩,⟨20091142304275320,27680934710441220,28170667701863352,35499279741139940,25875394240913792,33515507982227156,31593653593135060,37953656924637296⟩,⟨12962419513855868,26895321306684656,28170664389271328,34740700796412272,23264014278594880,32724685878867604,31593650280543036,37295337477731888⟩,⟨10348477943872000,25094086015226020,26788093077665032,33106619420922504,21277920425161024,30868388487873824,30391535964667372,35804510021491812⟩,⟨8896521027992185,25094085423906352,23500169459586744,31504112148463528,20035937733694864,30212217161025984,27992830128416916,34440788194472992⟩,⟨8061381621088849,22079737007044708,23500165986359352,30014585708472072,18925785500297688,27838522948019696,27647237372971820,32992655884838424⟩,⟨8061381321225349,22079736707181208,21570317640837040,29022729320930152,18020418210500120,27358623819741612,26141494093341800,32071250663960696⟩,⟨2786793612574838,20694662895867676,19640465751634908,27845956912836260,13998711823603432,26018291630426868,23883638775163368,30636483096301468⟩,⟨2786793433571830,18676874628606320,19640465572631900,26921394349472536,13998711644600424,24663972599950796,23883638596160360,29875599050127968⟩,⟨2786793276729810,18676874471764300,19640465415789880,26921394192630516,13998711487758404,24663972443108776,23883638439318340,29875598893285948⟩,⟨2203350823749412,16709527423349604,19640461753427072,26019942205516012,13929153064468700,23343507900559732,23883634776955532,29133733460431908⟩,⟨2203347804903636,16709524404503828,16734273579635020,24468203389642500,13060572101865938,22852098920439132,21817864221357488,27894582518005100⟩,⟨2203347666432988,10040018061969868,10921903131271818,17089225775158282,8717682244610369,15614109915445118,15357729593562858,20504464298906816⟩,⟨15266446476,4922495725291972,5373626546640743,10296107005486238,6137876955530306,11110840611674490,11511488235724574,16484451891868756⟩]
private theorem credit : claim92 p_27_9_8_0_0 mn introIndices startCap (flat92 51348547385173168) qs92 = true := by decide +kernel
private theorem amount : price p_27_9_8_0_0 lg 51348547385173168 ≤ 93370100149249772 := by decide +kernel
theorem cert : Cert p_27_9_8_0_0 vx1 93370100149249772 := approve _ lg mn tickets _ success 51348547385173168 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_27_9_8_0_0 93370100149249772 ≤ 97149196194370841 := by decide +kernel
end p_27_9_8_0_0_v
namespace p_27_9_9_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![409386999323,95561422595,2301275269,465960022],
![0,0,27212128196,455841535],
vx12,
vx16,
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
![0,83275991613,6105556112,2154203783],
![14123827930133,653441769558,148763037359,0],
vx0,
![27564707872140,561297157335,11917447551,0],
vx5] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1758905167384,114762983162,16762258208,533578994]
  | some i => match i.val with
    | 1 => vx17
    | 3 => ![767455448362,58268899848,12751569678,278809628]
    | 4 => ![595596400801,54817640343,11113764178,364869780]
    | 5 => ![1614577740874,113673920819,15386827296,562669036]
    | 7 => ![1614577740874,113673920819,15573434423,562669036]
    | 9 => ![1671672699484,120658672043,19663630967,551161591]
    | 10 => ![1614577740874,113673920819,15386827296,562669036]
    | 12 => ![1691322545044,121161874489,19965861782,547200576]
    | 13 => ![1614577740874,113673920819,16578821648,562669036]
    | 15 => ![1941333307044,126516338572,22921054254,496810706]
    | 16 => ![2709585556624,141236630280,29871650773,341971171]
    | 17 => ![1614577740874,113673920819,15954821773,562669036]
    | 18 => ![1761999730623,116767520969,17326482383,532955946]
    | 23 => ![2077232041623,120878891894,19795891023,469421641]
    | 24 => ![1763793844623,116004610214,16808846723,532594431]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt802,rt593,rt0,rt613,rt416,rt351,rt4,rt258,rt2,rt1,rt550,rt1,rt3,rt4,rt2,rt0,rt1,rt3,rt4,rt295,rt296,rt3,rt814,rt140,rt157] [rt44,rt44,rt44,rt44,rt44,rt44,rt48,rt48,rt167,rt167,rt86,rt20,rt20,rt20,rt86,rt20,rt20,rt20,rt86,rt20,rt20,rt378,rt378,rt140,rt157],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt0,rt594,rt0,rt1,rt352,rt353,rt1,rt186,rt0,rt0,rt1,rt0,rt2,rt0,rt2,rt13,rt4,rt2,rt2,rt354,rt355,(313293240,771339),(193507149,1339359),rt272,rt273] [rt45,rt45,rt45,rt45,rt45,rt45,rt49,rt49,rt168,rt168,rt115,rt32,rt32,rt32,rt115,rt32,rt32,rt32,rt115,rt32,rt356,rt720,rt720,rt272,rt273],
quote90 11937 54816855342 8044308052 168390311 1554003 168390311 1554003 123057078 2184186 98351840 2765732 [rt417,rt0,rt0,rt0,rt615,rt357,rt2,rt493,rt4,rt0,rt1,rt1,rt3,rt0,rt1,rt1,rt0,rt1,rt2,rt358,rt418,rt3,(191563656,1355466),rt274,rt275] [rt46,rt46,rt46,rt46,rt46,rt46,rt169,rt169,rt170,rt170,rt116,rt33,rt33,rt33,rt116,rt33,rt33,rt33,rt116,rt33,rt359,rt721,rt721,rt274,rt275],
quote90 11937 113673112260 5126234290 130396771 2048409 0 0 0 0 0 0 [rt2,rt6,rt4,rt9,rt6,rt360,rt1,rt9,rt6,rt0,rt4,rt0,rt6,rt4,rt11,rt6,rt6,rt4,rt4,rt171,rt55,(315590472,763262),rt255,rt41,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt25,rt25,rt16,rt10,rt10,rt10,rt16,rt10,rt10,rt10,rt16,rt10,rt56,rt108,rt108,rt41,rt36],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt3,rt0,rt1,rt2,rt1,rt2,rt0,rt0,rt0,rt1,rt500,rt1,rt2,rt3,rt0,rt1,rt4,rt0,rt1,rt361,rt55,rt1,rt255,rt41,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt25,rt25,rt16,rt10,rt10,rt10,rt16,rt10,rt10,rt10,rt16,rt10,rt56,rt108,rt108,rt41,rt36],
quote90 11937 120657888722 4758370303 166640868 1573993 0 0 0 0 0 0 [rt0,rt0,rt2,rt0,rt0,rt419,rt0,rt0,rt4,rt3,rt3,rt3,rt2,rt1,rt3,rt0,rt3,rt1,rt13,rt420,rt421,rt1,(195878371,1319707),rt276,rt277] [rt54,rt54,rt54,rt54,rt54,rt54,rt196,rt196,rt227,rt227,rt133,rt31,rt31,rt31,rt133,rt31,rt31,rt31,rt133,rt31,rt31,rt722,rt722,rt276,rt277],
quote90 11937 113673112260 5478213892 130396771 2048409 0 0 0 0 0 0 [rt2,rt2,rt0,rt0,rt0,rt6,rt1,rt2,rt2,rt4,rt1,rt0,rt0,rt0,rt0,rt1,rt4,rt1,rt1,rt171,rt55,rt1,rt255,rt41,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt25,rt25,rt16,rt10,rt10,rt10,rt16,rt10,rt10,rt10,rt16,rt10,rt56,rt108,rt108,rt41,rt36],
quote90 11937 121161079323 4546636189 169202148 1544726 0 0 0 0 0 0 [rt2,rt0,rt0,rt0,rt2,rt2,rt0,(255872043,973228),rt0,rt2,rt3,rt0,rt1,rt0,rt0,rt0,rt2,rt3,rt0,rt362,rt363,rt3,(196100585,1317866),rt278,rt279] [rt47,rt47,rt47,rt47,rt47,rt47,rt172,rt172,rt2,rt0,rt117,rt24,rt24,rt24,rt117,rt24,rt24,rt24,rt117,rt24,rt24,rt723,rt723,rt278,rt279],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt0,rt6,rt0,rt9,rt9,rt118,rt9,rt4,rt6,rt1,rt0,rt6,rt2,rt11,rt1,rt9,rt4,rt2,rt2,rt364,rt55,rt0,rt255,rt41,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt25,rt25,rt16,rt10,rt10,rt10,rt16,rt10,rt10,rt10,rt16,rt10,rt56,rt108,rt108,rt41,rt36],
quote90 11937 126515537090 4273281284 194246152 1333235 0 0 0 0 0 0 [rt4,rt6,rt6,rt6,rt0,rt2,rt0,rt6,rt2,rt1,rt6,rt2,rt9,rt0,rt6,rt2,rt6,rt6,rt9,(123375148,2178075),(66092829,4177669),rt0,(198927866,1294435),rt914,rt915] [rt9,rt9,rt9,rt9,rt9,rt9,rt916,rt916,rt0,rt2,rt643,rt533,rt533,rt533,rt643,rt533,rt533,rt533,rt643,rt533,(108383314,2497646),(117916566,2282945),(117916566,2282945),rt914,rt915],
quote90 11937 141235821811 626220854 202924386 1261313 0 0 0 0 0 0 [rt3,rt0,rt0,rt1,rt0,rt0,rt1,rt0,rt2,rt2,rt1,rt1,rt3,rt1,rt0,rt4,rt0,rt1,rt1,(139729493,1907780),(80738479,3393841),rt1,rt1,(136714457,1953212),(140189180,1900854)] [rt729,rt729,rt729,rt729,rt729,rt729,(100262712,2710304),(100262712,2710304),rt1,(226748992,1126689),(136145611,1961783),rt534,rt534,rt534,(136145611,1961783),rt534,rt534,rt534,(136145611,1961783),rt534,(132400202,2018220),(123066399,2184006),(123066399,2184006),(136714457,1953212),(140189180,1900854)],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt0,rt9,rt2,rt6,rt9,rt69,rt0,rt0,rt9,rt2,rt0,rt1,rt0,rt2,rt0,rt2,rt0,rt2,rt0,rt366,rt55,rt1,rt255,rt41,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt23,rt23,rt2,rt25,rt16,rt10,rt10,rt10,rt16,rt10,rt10,rt10,rt16,rt10,rt56,rt108,rt108,rt41,rt36],
quote90 11937 116766722958 5296991323 146834525 1800720 0 0 0 0 0 0 [rt2,rt2,rt0,rt3,rt1,rt2,rt1,rt0,rt1,rt3,rt2,rt1,rt1,rt13,rt13,rt13,rt0,rt1,rt2,(110211449,2454030),(62674084,4414152),rt3,(196899847,1311242),(133893505,1995719),(138259270,1929934)] [rt730,rt730,rt730,rt730,rt730,rt730,(69801547,3946681),(69801547,3946681),(176016263,1484316),(176016263,1484316),(105684446,2562036),rt535,rt535,rt535,(105684446,2562036),rt535,rt535,rt535,(105684446,2562036),rt535,(102777034,2637373),(116714436,2306041),(116714436,2306041),(133893505,1995719),(138259270,1929934)],
quote90 11937 120878091173 2408973613 167761716 1561186 0 0 0 0 0 0 [rt3,rt3,rt3,rt1,rt2,(199958432,1285894),rt0,(302876859,807962),rt0,rt1,rt0,rt2,rt0,rt0,rt0,rt1,rt1,rt0,rt1,(116021823,2319347),(68683548,4016313),rt3,(200464695,1281698),(134831948,1981578),(138901291,1920260)] [rt731,rt731,rt731,rt731,rt731,rt731,(79935033,3429750),(79935033,3429750),(192893470,1344445),(192893470,1344445),(115817932,2323265),rt536,rt536,rt536,(115817932,2323265),rt536,rt536,rt536,(115817932,2323265),rt536,(112631744,2396286),(118827537,2265444),(118827537,2265444),(134831948,1981578),(138901291,1920260)],
quote90 11937 116003809408 1466812710 142447781 1866820 0 0 0 0 0 0 [rt1,(271110375,919651),rt3,rt3,rt1,rt2,rt0,rt0,rt1,rt0,rt1,rt0,rt4,rt0,rt0,rt0,rt0,rt0,rt0,(108993483,2483088),(62708287,4411743),rt3,(196920136,1311074),(133898846,1995638),(138262924,1929879)] [rt732,rt732,rt732,rt732,rt732,rt732,(69859223,3943089),(69859223,3943089),(176112322,1483520),(176112322,1483520),(105742122,2560660),rt537,rt537,rt537,(105742122,2560660),rt537,rt537,rt537,(105742122,2560660),rt537,(102833123,2635746),(116726463,2305810),(116726463,2305810),(133898846,1995638),(138262924,1929879)],
quote90 11937 114762181586 2682171011 142052965 1872770 0 0 0 0 0 0 [rt0,rt0,rt0,rt1,rt4,rt348,rt0,rt1,rt0,rt1,(238534301,1060095),rt0,rt3,rt1,rt1,rt0,rt0,rt1,rt1,(108883863,2485704),(62615092,4418308),rt1,(196864853,1311532),rt917,rt918] [rt26,rt26,rt26,rt26,rt26,rt26,rt640,rt640,rt641,rt641,rt371,rt538,rt538,rt538,rt371,rt538,rt538,rt538,rt371,rt538,(102680296,2640179),(116693693,2306439),(116693693,2306439),rt917,rt918]]
private theorem success : checkAll p_27_9_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨20216151992141684,38687147703079016,34043143662882528,46271814688018448,28875815704544924,42596501843119176,40803498373183368,48281859825956216⟩,⟨20216151726516796,35288967523340552,29618506062620572,41227469672386056,26015033676786824,38492061368458024,34552524092290396,43565699596903328⟩,⟨18220502305666068,25810294711831968,26300027703254104,33628639742530704,24004754242304548,31644867983617908,29723013594525812,36083016926028040⟩,⟨11091777196390846,25024678989219636,26300022071806312,32870058478947264,21393371961129864,30854043561402596,29723007963078020,35424695160266864⟩,⟨8477833209137389,23223441280491412,24917448342930428,31235974686187908,19407275690426416,28997743753139236,28520891229932772,33933865286757204⟩,⟨7025876295531518,23223440691445596,21629524727126000,29633467416002792,18165293001234064,28341572428565252,26122185395956172,32570143462012204⟩,⟨6190734307775916,20209089693731828,21629518673046464,28143938395159188,17055138186984800,25967875634706812,25776590059658928,31122008571525492⟩,⟨6190734009466316,20209089395422228,19699670329078048,27152082009171164,16149770898741124,25487976507982632,24270846781582808,30200603352201696⟩,⟨916143049309831,18422270127163208,17002474992219560,23811956709544804,12128061260338424,24147641067161876,22012988211898352,28765832533036472⟩,⟨916141165459307,16449746882427796,17002473108369036,23044689280080168,12128059376487900,22754521297926904,22012986328047836,28004946782015456⟩,⟨916140494209375,16449746211177864,17002472437119104,23044688608830236,12128058705237968,22754520626676972,22012985656797904,28004946110765528⟩,⟨332695728423925,14526531909147222,17002466461951228,22296598726688604,12058497969143210,21438857461235696,22012979681630028,27263078365106424⟩,⟨332691247112217,14526527427835514,14224166858384968,21001583109120000,11189915544074520,20926828864954472,19899840984791340,25900460230135052⟩,⟨332691090669905,8271829481839260,8667576457433555,14422175835350384,6847025668847286,13650316399880686,13316552974210802,18274278183455776⟩,⟨1544071570,4692916147543074,4471329764783923,9164244368255426,5109869632554663,9849986755139896,9581197853267016,14321314975852248⟩]
private theorem credit : claim92 p_27_9_9_0_0 mn introIndices startCap (flat92 49477907386139664) qs92 = true := by decide +kernel
private theorem amount : price p_27_9_9_0_0 lg 49477907386139664 ≤ 91457038788286819 := by decide +kernel
theorem cert : Cert p_27_9_9_0_0 vx1 91457038788286819 := approve _ lg mn tickets _ success 49477907386139664 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_27_9_9_0_0 91457038788286819 ≤ 95054323573552520 := by decide +kernel
end p_27_9_9_0_0_v
namespace p_30_16_16_0_0_v
private def lg : Ledger := ⟨vx1,![643487892871,80859221157,694637776,393372705],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![324814427259,31120599831,3131697744,194125389],
vx0,
![2245164210167,21863539777,21360014296,0],
vx0,
![0,18271353090,839303013,0],
![0,126458573534,0,866302414],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,142104232630,0],
![7178721024173,549505227701,0,2136668291],
![0,30346983757,22368604378,0],
![32017891965978,661392637392,0,0],
vx9] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1964482561403,114551586235,18721395785,458201712]
  | some i => match i.val with
    | 1 => ![339162344146,51041107850,8669967009,546763034]
    | 3 => ![767009209252,58285707578,12759172952,270022592]
    | 4 => ![603370988662,54961492473,11187855209,351848656]
    | 5 => ![1614577594025,113686593619,15386827405,568760112]
    | 7 => ![1614577596639,113673908407,15573434385,562667710]
    | 9 => ![1687944317993,117817528147,17787971486,537861274]
    | 10 => ![1614577594025,113686593619,15386827405,568760112]
    | 12 => ![1730319028583,123742943647,16666463410,523865846]
    | 13 => ![1614577596639,113673908407,16578821642,562667710]
    | 15 => ![1832263010843,132360062887,20280977910,493614924]
    | 16 => ![2507213160154,140972577511,23893580335,354326898]
    | 17 => ![1614577596639,113673908407,15954821735,562667710]
    | 18 => ![1755286832672,113903618576,16910302060,515619462]
    | 23 => ![1840992846672,125893082227,17568336289,491201778]
    | 24 => ![1683267580145,122252878651,16041437833,542045496]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,(151041960,1752239),rt2,(141887898,1875257),(128282213,2083800),(94591906,2875394),(156203735,1693256),(77137618,3562530),rt0,rt1,(178843364,1460886),rt3,rt2,rt1,rt1,rt0,rt0,rt2,rt0,(81636706,3357184),(67725881,4075958),rt843,rt844,rt125,rt100] [rt120,rt120,rt120,rt120,rt120,rt120,(55293268,5018850),(55293268,5018850),(190203921,1366735),(190203921,1366735),(150242275,1761377),rt468,rt468,rt468,(150242275,1761377),rt468,rt468,rt468,(150242275,1761377),rt468,rt468,rt122,rt122,rt125,rt100],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt4,(216996894,1181795),rt0,rt1,(184298733,1415674),rt4,(207318810,1236482),(102379630,2648900),rt2,rt2,rt2,rt0,rt4,rt4,rt0,rt1,rt0,rt1,rt0,(91258367,2990925),(75882178,3622120),rt1,(126195284,2123894),rt962,rt963] [rt733,rt733,rt733,rt733,rt733,rt733,(73387100,3750387),(73387100,3750387),rt1,(213110375,1203756),(168336106,1554622),rt539,rt539,rt539,(168336106,1554622),rt539,rt539,rt539,(168336106,1554622),rt539,(79012179,3473554),(115584001,2327759),(117475119,2291427),rt962,rt963],
quote90 11937 54960708588 8041202323 169512903 1541175 169512903 1541175 124663394 2153325 99007514 2746713 [rt308,rt0,rt1,rt870,rt2,rt156,rt2,(92680137,2941651),rt4,rt0,(191822169,1353323),rt1,rt1,rt2,rt0,rt4,rt1,rt1,rt4,(87561149,3119060),(72762645,3784497),(201317484,1274630),(124344758,2159447),(128050520,2088251),(134725333,1983184)] [rt17,rt17,rt17,rt17,rt17,rt17,(66434366,4156397),(66434366,4156397),rt0,rt0,(161415772,1633699),rt540,rt540,rt540,(161415772,1633699),rt540,rt540,rt540,(161415772,1633699),rt540,(75763971,3627731),(114579964,2349805),(115752466,2324522),(128050520,2088251),(134725333,1983184)],
quote90 11937 113685742759 5125785772 130396771 2048409 0 0 0 0 0 0 [rt6,rt9,rt9,rt4,rt6,rt360,rt0,rt9,rt6,rt1,rt1,rt0,rt6,rt2,rt4,rt4,rt6,rt9,rt2,(95806641,2839559),rt809,(208050042,1232350),rt810,rt336,rt337] [rt5,rt5,rt5,rt5,rt5,rt5,rt964,rt964,rt1,rt0,rt734,rt241,rt241,rt241,rt0,rt241,rt241,rt241,rt734,rt241,rt119,(114910355,2341923),rt811,rt336,rt337],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt0,rt4,rt0,rt0,rt2,rt141,rt0,(115463726,2330070),rt0,rt1,rt1,rt3,rt2,rt3,rt0,rt2,rt2,rt1,rt0,(96245717,2826823),rt809,(208050042,1232350),rt810,rt336,rt337] [rt5,rt5,rt5,rt5,rt5,rt5,rt735,rt735,rt2,rt0,rt734,rt119,rt119,rt119,rt734,rt119,rt119,rt119,rt734,rt119,rt119,(114906516,2342014),rt811,rt336,rt337],
quote90 11937 117816693996 4861979849 150745450 1755627 0 0 0 0 0 0 [rt2,rt0,rt0,rt2,rt1,(179676418,1453982),rt2,rt4,rt2,rt1,rt0,rt1,rt0,rt0,rt1,rt2,rt1,rt2,rt1,(101456392,2675680),(81171320,3376177),(209393309,1224760),(129332833,2064440),(129363626,2063976),(135623674,1969648)] [rt736,rt736,rt736,rt736,rt736,rt736,(85120467,3215012),(85120467,3215012),(227964599,1119821),rt0,(180069473,1450725),rt469,rt469,rt469,(180069473,1450725),rt469,rt469,rt469,(180069473,1450725),rt469,rt469,(116048655,2318832),(120395862,2235313),(129363626,2063976),(135623674,1969648)],
quote90 11937 113685742759 5477802941 130396771 2048409 0 0 0 0 0 0 [rt2,rt0,rt2,rt1,rt4,rt4,rt1,(114311831,2356202),rt0,rt4,rt0,rt4,rt0,rt0,rt1,rt0,rt0,rt2,rt2,(95806641,2839559),rt809,rt0,rt810,rt336,rt337] [rt5,rt5,rt5,rt5,rt5,rt5,rt964,rt964,rt0,rt2,rt0,rt241,rt241,rt241,rt4,rt241,rt241,rt241,rt0,rt241,rt119,(114910355,2341923),rt811,rt336,rt337],
quote90 11937 123742124783 4448546601 141241144 1885002 0 0 0 0 0 0 [rt2,rt1,rt2,rt1,rt1,(168348053,1554486),rt0,(122210819,2200444),rt0,rt1,rt1,rt1,rt3,rt0,rt0,rt0,rt2,rt3,rt2,(98817550,2752223),(81979136,3343210),(210169149,1220376),(129812034,2057220),(129489775,2062075),(135709977,1968348)] [rt737,rt737,rt737,rt737,rt737,rt737,(86912517,3141878),(86912517,3141878),(230233301,1107001),rt1,rt0,rt470,rt470,rt470,(181861524,1435873),rt470,rt470,rt470,(181861524,1435873),rt470,rt470,(117636814,2288320),(120841950,2226743),(129489775,2062075),(135709977,1968348)],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt0,rt2,rt6,rt6,rt21,rt118,rt6,rt9,rt11,rt1,rt6,rt6,rt2,rt4,rt0,rt2,rt9,rt4,rt1,(98611334,2758205),rt809,rt2,rt810,rt336,rt337] [rt5,rt5,rt5,rt5,rt5,rt5,rt735,rt735,rt4,rt2,rt4,rt119,rt119,rt119,rt11,rt119,rt119,rt119,rt4,rt119,rt119,(114906516,2342014),rt811,rt336,rt337],
quote90 11937 132359232474 4048086239 171872622 1518657 0 0 0 0 0 0 [rt4,rt6,rt11,rt6,rt0,rt1,rt0,(144522636,1835556),rt0,rt0,rt1,rt0,rt11,rt1,rt4,rt1,rt4,rt6,rt6,(107322290,2522960),(83922553,3263899),(212035638,1209829),(130964880,2039848),(129793261,2057502),(135917602,1965219)] [rt738,rt738,rt738,rt738,rt738,rt738,(91223770,2992124),(91223770,2992124),rt0,rt2,rt2,rt471,rt471,rt471,rt2,rt471,rt471,rt471,(186172777,1400143),rt471,rt471,(119946408,2243948),(121915134,2206125),(129793261,2057502),(135917602,1965219)],
quote90 11937 140971782124 641969590 170456489 1530393 0 0 0 0 0 0 [rt1,rt1,rt0,rt0,rt1,rt0,rt2,(166822651,1571916),rt4,rt0,rt3,rt2,rt0,rt1,rt2,rt3,rt0,rt0,rt1,(115822531,2323176),(96789533,2811049),rt1,(138597647,1924835),(131802579,2027225),(137292246,1944505)] [rt739,rt739,rt739,rt739,rt739,rt739,(119580770,2250973),(119580770,2250973),rt0,rt2,(214716729,1194679),rt541,rt541,rt541,(214716729,1194679),rt541,rt541,rt541,(214716729,1194679),rt541,(100781923,2695244),(122254780,2199599),(129020472,2069616),(131802579,2027225),(137292246,1944505)],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt2,rt4,rt2,rt6,rt4,rt69,rt2,(117817969,2284840),rt6,rt0,rt2,rt1,rt0,rt2,rt1,rt21,rt4,rt2,rt2,(97143099,2800793),rt809,rt2,rt810,rt336,rt337] [rt5,rt5,rt5,rt5,rt5,rt5,rt735,rt735,rt1,rt1,rt0,rt119,rt119,rt119,rt734,rt119,rt119,rt119,rt2,rt119,rt119,(114906516,2342014),rt811,rt336,rt337],
quote90 11937 113902818809 5392072462 143307573 1853865 0 0 0 0 0 0 [rt2,rt1,rt2,rt1,rt2,rt0,(250524950,992341),(123715995,2171526),rt13,rt3,rt1,rt1,rt0,rt3,rt3,rt3,rt1,rt0,rt4,(99391288,2735581),(82455110,3323785),(210626282,1217793),(130094385,2052965),(129564103,2060955),(135760828,1967581)] [rt740,rt740,rt740,rt740,rt740,rt740,(87968412,3104945),(87968412,3104945),(231570044,1099448),rt1,rt0,rt472,rt472,rt472,(182917418,1427122),rt472,rt472,rt472,(182917418,1427122),rt472,rt472,(114976343,2340348),(121104790,2221693),(129564103,2060955),(135760828,1967581)],
quote90 11937 125892214440 2132610630 148884129 1776896 0 0 0 0 0 0 [rt3,rt0,rt3,rt2,rt1,rt0,rt1,(127777932,2093488),rt4,rt2,(221130636,1158437),rt0,rt1,rt0,rt1,rt1,rt4,rt0,rt2,(100939602,2690670),(84088977,3257107),(212195474,1208926),(131063604,2038361),(129819249,2057111),(135935382,1964951)] [rt741,rt741,rt741,rt741,rt741,rt741,(91592962,2979329),(91592962,2979329),rt4,rt2,(186541969,1397083),rt542,rt542,rt542,(186541969,1397083),rt542,rt542,rt542,(186541969,1397083),rt542,(87557493,3119186),(118213091,2277249),(122007036,2204359),(129819249,2057111),(135935382,1964951)],
quote90 11937 122252045133 1059732753 135944316 1964816 0 0 0 0 0 0 [rt3,rt3,rt567,rt220,rt221,rt252,rt0,(118352636,2274568),rt3,rt4,rt0,rt2,rt2,rt0,rt2,rt13,rt2,rt0,rt2,(97346901,2794882),(81082167,3379815),(209307685,1225244),(129279947,2065237),(129349703,2064186),(135614149,1969792)] [rt19,rt19,rt19,rt19,rt19,rt19,(84836776,3226589),(84836776,3226589),rt2,rt2,(179871697,1452364),rt543,rt543,rt543,(179871697,1452364),rt543,rt543,rt543,(179871697,1452364),rt543,(84426657,3243326),(117237437,2295993),(120346630,2236259),(129349703,2064186),(135614149,1969792)],
quote90 11937 114550772757 5167797427 158655825 1665237 0 0 0 0 0 0 [rt13,rt1,rt2,rt0,rt1,(189104945,1375843),rt2,(134895586,1980619),rt1,rt2,(227074245,1124852),rt0,rt1,rt1,rt0,rt2,rt0,rt0,rt4,(103652685,2611973),(86443134,3161034),rt1,(132460104,2017318),(130186877,2051571),(136186888,1961161)] [rt184,rt184,rt184,rt184,rt184,rt184,(96694998,2813791),(96694998,2813791),rt1,rt4,(191764403,1353802),rt544,rt544,rt544,(191764403,1353802),rt544,rt544,rt544,(191764403,1353802),rt544,(90008755,3034233),rt6,(123307037,2179383),(130186877,2051571),(136186888,1961161)]]
private theorem success : checkAll p_30_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨26556805814382980,45027801525320320,40383797485123824,52612468510259744,35216469526786224,48937155665360480,47144152195424672,54622513648197520⟩,⟨26556804875890544,41629620672714304,35959159211994320,47568122821759808,32355686826160572,44832714517831784,40893177241664152,49906352746277080⟩,⟨17420830058621966,32975307177569280,32640680831892788,39969292871169384,30325478024432300,37985521112256592,36063666723164496,42423670054666736⟩,⟨17420824395420454,31365276689774980,32640675168691276,39210711575832224,27733598803933896,37192633796104848,36063661059962984,41765348257151840⟩,⟨14818490736659036,29564098808013056,31257050788828844,37576493610236208,25747933217948060,35336580275638176,34861548757454408,40274357268367696⟩,⟨13359473912347514,29564097445202072,27969337415583904,35974013286980592,24505949754990596,34680615109687976,32462746233201444,38910347413825576⟩,⟨12518081871531060,26548432849641580,27969331459545644,34484347919897656,23395258166289552,32307218790616564,32117093445038752,37462289734123920⟩,⟨12518081633312480,26548432611423000,26037925022825240,33492358297897068,22488826570174432,31827319723983404,30611118899130584,36540776683794440⟩,⟨7256321718268090,25163354548898616,24106517066639608,32315378724700300,18468239929296684,30486983283457808,28352898862484280,35105895635447732⟩,⟨7256321160381341,23145660150940828,24106516508752864,31390436008158836,18468239371409940,29132758122285300,28352898304597536,34344994032720032⟩,⟨7256321035298473,23145660025857960,24106516383669996,31390435883075968,18468239246327072,29132757997202432,28352898179514668,34344993907637164⟩,⟨6672747903486884,21178406934812140,24106514786693444,30488615681411056,18398550144206172,27812387412022264,28352896582538116,33603113791940684⟩,⟨6672746579810780,21178405611136036,21200885649149580,28936912899968464,17529970876773084,27320980127071332,26286952195437020,32363837441613252⟩,⟨4006930635526443,15239494164785494,15389629700207556,21557573301557168,13187080836781656,20083202842294612,19826347488141984,24973292711715488⟩,⟨4070170560,5447727122786963,7358204153263761,12805927205880164,8094717652184126,13595160154888976,15452917735277326,20953360237982176⟩]
private theorem credit : claim92 p_30_16_16_0_0 mn introIndices startCap (flat92 55818562075746048) qs92 = true := by decide +kernel
private theorem amount : price p_30_16_16_0_0 lg 55818562075746048 ≤ 98266200676479605 := by decide +kernel
theorem cert : Cert p_30_16_16_0_0 vx1 98266200676479605 := approve _ lg mn tickets _ success 55818562075746048 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_30_16_16_0_0 98266200676479605 ≤ 102481281401593822 := by decide +kernel
end p_30_16_16_0_0_v
namespace p_30_24_24_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![316281774105,31192869097,3048864158,197756172],
vx0,
![666013947592,0,17538383640,0],
![0,103307841694,0,0],
vx0,
![0,0,0,1087110725],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,171897965401,9189585157,124368312],
![7026418536881,402934344199,113647773894,2222354061],
![0,12468035612,46819931587,0],
![33804119729130,717157859078,0,0],
vx9] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1964482579602,114551643965,18721396228,458202616]
  | some i => match i.val with
    | 1 => ![339162328557,51041128462,8669967114,546763224]
    | 3 => ![767009209252,58285707578,12759173039,270022592]
    | 4 => ![649613274801,55817115410,11628541545,332517888]
    | 5 => ![1614577620966,113674024731,15386827398,567558638]
    | 7 => ![1614577620966,113673906740,15573434310,562667931]
    | 9 => ![1663988348541,115989832198,20114662790,545773552]
    | 10 => ![1614577620966,113674024731,15386827398,567558638]
    | 12 => ![1685629664541,116288571127,20447523800,538625784]
    | 13 => ![1614577620966,113673913053,16578821740,562667931]
    | 15 => ![1832263029042,116137038089,20278682190,493614924]
    | 16 => ![2507051801622,125259411545,23892041983,354350038]
    | 17 => ![1614577620966,113673906740,15954821718,562667931]
    | 18 => ![1732102057062,114667731073,18334337496,523277022]
    | 23 => ![1822283311541,114452253624,17870805165,496373568]
    | 24 => ![1683267563535,113673664066,16041437826,539405958]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt185,rt0,rt4,rt160,rt161,(149659736,1768033),(73906013,3722043),rt4,rt3,(152119376,1739927),rt13,rt0,rt3,rt0,rt1,rt0,rt1,rt4,(69437992,3969324),(36577389,7658193),rt797,rt798,rt125,rt100] [rt14,rt14,rt14,rt14,rt14,rt14,rt965,rt965,rt966,rt966,rt742,rt209,rt209,rt209,rt742,rt209,rt209,rt209,rt742,rt209,rt209,rt329,rt329,rt125,rt100],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt0,(209889050,1221958),rt0,(197168497,1309015),(178261934,1465705),(131445639,2032604),(200774810,1279128),(99148025,2742637),rt0,rt1,(173197757,1507675),rt0,rt0,rt0,rt0,rt3,rt0,rt4,rt0,(79059653,3471301),(44733687,6238729),(171609521,1520837),(105995485,2554615),rt962,rt963] [rt289,rt289,rt289,rt289,rt289,rt289,rt967,rt967,rt968,rt968,rt743,rt242,rt242,rt242,rt743,rt242,rt242,rt242,rt743,rt242,(73357205,3752020),(98671138,2756470),(98671138,2756470),rt962,rt963],
quote90 11937 55816333041 8022729763 176189969 1482876 176189969 1482876 134217601 1990835 102907393 2633591 [rt1,rt483,rt0,rt0,rt230,rt156,rt0,(92168819,2959371),rt4,rt1,(167369760,1565664),rt1,rt1,rt0,rt2,rt1,rt4,rt2,rt0,(76399343,3597573),(42495699,6573218),(169460122,1541778),(104667898,2586289),rt264,rt265] [rt17,rt17,rt17,rt17,rt17,rt17,rt969,rt969,rt970,rt970,rt744,rt243,rt243,rt243,rt744,rt243,rt243,rt243,rt744,rt243,(69687208,3953802),(97435288,2792318),(97435288,2792318),rt264,rt265],
quote90 11937 113673213661 5126230689 130396771 2048409 0 0 0 0 0 0 [rt11,rt6,rt6,rt6,rt2,rt360,rt0,rt971,rt4,rt0,rt0,rt0,rt11,rt2,rt6,rt6,rt6,rt6,rt9,rt972,rt338,(176192680,1482854),rt812,rt42,rt40] [rt5,rt5,rt5,rt5,rt5,rt5,rt473,rt473,rt210,rt210,rt111,rt113,rt113,rt113,rt111,rt113,rt113,rt113,rt111,rt113,rt339,rt340,rt340,rt42,rt40],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt2,rt2,rt1,rt1,rt2,rt141,rt0,(114952408,2340919),rt4,rt2,(186395231,1398300),rt3,rt1,rt3,rt0,rt2,rt2,rt2,rt2,(85083911,3216504),rt338,(176192680,1482854),rt812,rt42,rt40] [rt5,rt5,rt5,rt5,rt5,rt5,rt290,rt290,rt210,rt210,rt111,rt244,rt244,rt244,rt111,rt244,rt244,rt244,rt111,rt244,rt339,rt340,rt340,rt42,rt40],
quote90 11937 115989040049 4928628711 170463172 1530338 0 0 0 0 0 0 [rt1,rt0,rt2,rt1,rt0,(203178349,1259878),rt2,(142984681,1858730),rt1,rt3,rt2,rt3,rt0,rt3,rt3,rt4,rt3,rt1,rt3,(95769155,2840646),(50447687,5515438),(177097338,1475356),(109385063,2473746),(129429972,2062977),(135669064,1968964)] [rt291,rt291,rt291,rt291,rt291,rt291,rt973,rt973,rt974,rt974,rt745,rt211,rt211,rt211,rt745,rt211,rt211,rt211,rt745,rt211,rt211,(101826494,2664944),(101826494,2664944),(129429972,2062977),(135669064,1968964)],
quote90 11937 113673213661 5478210593 130396771 2048409 0 0 0 0 0 0 [rt0,rt2,rt4,rt1,rt0,rt6,(230446097,1105799),rt971,rt0,rt6,rt0,rt4,rt2,rt1,rt0,rt2,rt0,rt0,rt0,rt972,rt338,rt0,rt812,rt42,rt40] [rt5,rt5,rt5,rt5,rt5,rt5,rt473,rt473,rt210,rt210,rt111,rt113,rt113,rt113,rt111,rt113,rt113,rt113,rt111,rt113,rt339,rt340,rt340,rt42,rt40],
quote90 11937 116287783193 4731840060 173284029 1506960 0 0 0 0 0 0 [rt2,rt0,rt2,rt1,rt1,rt1,rt2,(145039380,1827769),rt0,rt2,(211519404,1212746),rt0,rt3,rt0,rt2,rt0,rt0,rt1,rt2,(96552357,2817929),(50860250,5470834),(177493570,1472073),(109629798,2467907),(129494398,2062006),(135713140,1968300)] [rt292,rt292,rt292,rt292,rt292,rt292,rt975,rt975,rt976,rt976,rt746,rt212,rt212,rt212,rt746,rt212,rt212,rt212,rt746,rt212,rt212,(102054318,2658336),(102054318,2658336),(129494398,2062006),(135713140,1968300)],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt2,rt6,rt6,rt9,rt4,rt118,rt11,(121158503,2220661),rt6,rt2,rt4,rt6,rt0,rt6,rt0,rt4,rt21,rt1,rt1,(87449529,3122928),rt338,rt2,rt812,rt42,rt40] [rt5,rt5,rt5,rt5,rt5,rt5,rt290,rt290,rt4,rt4,rt111,rt245,rt245,rt245,rt111,rt245,rt245,rt245,rt9,rt245,rt339,rt340,rt340,rt42,rt40],
quote90 11937 116136247636 4673261844 171853167 1518818 0 0 0 0 0 0 [rt2,rt9,rt4,rt2,rt1,rt0,rt1,rt4,rt2,rt0,rt1,rt0,rt4,rt0,rt6,rt2,rt4,rt2,rt9,(96155083,2829452),(53655608,5179248),(180178277,1449823),(111288021,2428345),(129930924,2055428),(136011782,1963800)] [rt293,rt293,rt293,rt293,rt293,rt293,rt977,rt977,rt2,rt4,rt747,rt246,rt246,rt246,rt747,rt246,rt246,rt246,rt747,rt246,(87987952,3104268),(103597956,2613561),(103597956,2613561),(129930924,2055428),(136011782,1963800)],
quote90 11937 125258557952 1579190123 202474858 1265039 0 0 0 0 0 0 [rt1,rt2,rt0,rt0,rt0,rt0,rt1,(166301836,1577867),rt4,rt2,(229274650,1112418),rt0,rt0,rt1,rt1,rt1,rt1,rt0,rt2,(104657105,2586546),(66519509,4151094),(192532973,1347433),(118918961,2263687),(131939762,2025158),(137386097,1943091)] [rt294,rt294,rt294,rt294,rt294,rt294,rt978,rt978,rt0,rt0,rt748,rt247,rt247,rt247,rt748,rt247,rt247,rt247,rt748,rt247,(109083012,2480952),(106911535,2532760),(110701595,2442336),(131939762,2025158),(137386097,1943091)],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt1,rt2,rt0,rt4,rt2,rt69,rt1,(117306650,2294663),rt9,rt2,rt9,rt3,rt1,rt4,rt3,rt6,rt0,rt2,rt0,(85981293,3179882),rt338,rt0,rt812,rt42,rt40] [rt5,rt5,rt5,rt5,rt5,rt5,rt290,rt290,rt210,rt210,rt111,rt248,rt248,rt248,rt111,rt248,rt248,rt248,rt111,rt248,rt339,rt340,rt340,rt42,rt40],
quote90 11937 114666918471 5366704481 155375671 1702718 0 0 0 0 0 0 [rt0,rt1,rt1,(277792939,896156),rt0,rt2,rt3,(131995020,2024326),rt3,rt1,rt2,rt3,rt1,rt1,(321665956,741901),rt3,rt0,rt0,rt0,(91580154,2979773),(51746180,5375052),(178344431,1465021),(110155337,2455369),(129632746,2059921),(135807788,1966874)] [rt749,rt749,rt749,rt749,rt749,rt749,(86627070,3153527),(86627070,3153527),(145325926,1823452),(145325926,1823452),(114793100,2344720),rt545,rt545,rt545,(114793100,2344720),rt545,rt545,rt545,(114793100,2344720),rt545,(84856747,3225774),(102543542,2644145),(102543542,2644145),(129632746,2059921),(135807788,1966874)],
quote90 11937 114451465473 2763189367 151447430 1747606 0 0 0 0 0 0 [rt3,rt2,rt1,rt0,rt0,(180513121,1447048),rt1,rt4,rt1,rt2,(198237348,1300157),rt1,rt2,rt1,rt2,rt3,rt2,rt2,rt2,(90489490,3017572),(53465359,5197882),(179995558,1451337),(111175164,2431037),(129901214,2055876),(135991457,1964106)] [rt750,rt750,rt750,rt750,rt750,rt750,(90440875,3019257),(90440875,3019257),(150154133,1762384),(150154133,1762384),(118606906,2269683),rt546,rt546,rt546,(118606906,2269683),rt546,rt546,rt546,(118606906,2269683),rt546,(87675968,3115080),(103064099,2629046),(103492898,2616608),(129901214,2055876),(135991457,1964106)],
quote90 11937 113672857950 1618676959 135944316 1964816 0 0 0 0 0 0 [rt3,rt3,rt567,rt220,rt1,rt252,rt1,(117841317,2284391),rt1,rt1,(188807619,1378307),rt1,rt2,rt1,rt2,rt3,rt2,rt1,rt3,(86185096,3171564),(50815221,5475702),(177450323,1472431),(109603086,2468544),rt390,rt391] [rt19,rt19,rt19,rt19,rt19,rt19,rt979,rt979,(142711385,1862848),rt4,rt751,rt249,rt249,rt249,rt751,rt249,rt249,rt249,rt751,rt249,(83330100,3288077),(101895174,2662952),(102029452,2659057),rt390,rt391],
quote90 11937 114550772757 5167797427 158655825 1665237 0 0 0 0 0 0 [rt3,rt2,rt0,rt4,rt2,rt0,rt0,(134384268,1988324),rt1,rt0,(202621836,1263820),rt3,rt2,rt1,rt0,rt0,rt0,rt0,rt3,(92490879,2948210),(56176188,4940429),(182599082,1429760),(112783243,2392672),(130324540,2049497),(136281068,1959742)] [rt184,rt184,rt184,rt184,rt184,rt184,rt980,rt980,rt2,rt2,rt752,rt250,rt250,rt250,rt752,rt250,rt250,rt250,rt752,rt250,(92121363,2961016),(103607608,2613281),(104989858,2578607),(130324540,2049497),(136281068,1959742)]]
private theorem success : checkAll p_30_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨26559600887359560,45030596598296880,40386592558100400,52615263583236336,35219264599762800,48939950738337056,47146947268401248,54625308721174096⟩,⟨26559599919693584,41632415716517344,35961954255797360,47570917865562848,32358481869963608,44835509561634816,40895972285467184,49909147790080112⟩,⟨17426670995887866,32977811347335760,32643476006091960,39972088045368568,30209735476223692,37988316286455768,36066461897363664,42426465228865920⟩,⟨17426667656562090,31368128568123276,32643472666766184,39213509073907144,27736819134008840,37183161600105960,36066458558037888,41768145755226752⟩,⟨14821287822677728,29566895894031748,31260124762399064,37579330231604712,25750730303966752,35329853816947500,34864345843473096,40276288577594632⟩,⟨13325353690973316,29566895302264536,27972356782687548,35976842772322872,24508747612053028,34674971643030740,32465569261859464,38910846685814448⟩,⟨12521913221767988,26544362710091356,27972353234768116,34487215150099108,23398521018936536,32303148651066344,32119933984772956,37463372562383448⟩,⟨12521912874573668,26544362362897036,26041047885948780,33494358247903820,22492136688644836,31823249475457440,30614031255940724,36541345394743584⟩,⟨7256889266262035,25159445790133616,24109739963684748,32316556429375040,18468807477290628,30483074524692812,28355848330214380,35106087138830816⟩,⟨7256888772888039,23142255829281136,24109739470310752,31391844221557064,18468806983916632,29129353800625608,28355847836840384,34345496357162012⟩,⟨7256888570012011,23142255626405108,24109739267434724,31391844018681036,18468806781040604,29129353597749580,28355847633964356,34345496154285984⟩,⟨6673249729795305,21175493878296632,24109737250117776,30490248079781212,18399051970514592,27809474355506756,28355845616647408,33603918605881596⟩,⟨6673246144913693,21175490293415020,21203652411849084,28937785461318840,17530470441876000,27318064809350320,26289507978726776,32364071434731184⟩,⟨6673245789939813,15237976935612698,14057895548939150,21557955241117092,13187580368117196,20081685613121816,19828131385447968,24973507789586048⟩,⟨10643824628,5447733696441031,7358210726917829,12805933779534232,8094724225838194,13595166728543044,15452924308931394,20953366811636244⟩]
private theorem credit : claim92 p_30_24_24_0_0 mn introIndices startCap (flat92 55821362617930584) qs92 = true := by decide +kernel
private theorem amount : price p_30_24_24_0_0 lg 55821362617930584 ≤ 95255056717470956 := by decide +kernel
theorem cert : Cert p_30_24_24_0_0 vx1 95255056717470956 := approve _ lg mn tickets _ success 55821362617930584 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_30_24_24_0_0 95255056717470956 ≤ 99470137442585173 := by decide +kernel
end p_30_24_24_0_0_v
namespace p_30_24_8_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![316281774105,31192869097,3048864158,197756172],
vx0,
![666013947592,0,17538383640,0],
![0,7514854087,0,0],
vx0,
![0,95792987607,0,1087110725],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,171897965401,9189585157,2027442626],
![11031341591428,506766826875,128570566891,0],
![0,0,38879202985,0],
![31297819838112,625793412014,0,0],
vx5] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1964482579603,114551566280,18721395668,458201290]
  | some i => match i.val with
    | 1 => ![339162358799,51041128462,8669967114,546763224]
    | 3 => ![767009209253,58285707578,12759173039,270022592]
    | 4 => ![649613274802,55817115410,11628541545,332517888]
    | 5 => ![1614577610521,113674024731,15386827398,567558638]
    | 7 => ![1614577610521,113673906740,15573434310,562668898]
    | 9 => ![1663988348542,115989832198,20114662790,547873388]
    | 10 => ![1614577610011,113674024731,15386827398,567558638]
    | 12 => ![1685629664542,116288571127,20447523774,541392723]
    | 13 => ![1614577610011,113673913053,16578821740,562668898]
    | 15 => ![1832263029043,116137038089,20278682190,497488213]
    | 16 => ![2507051801623,122012957457,23892041972,354350038]
    | 17 => ![1614577610011,113673906740,15954821718,562668898]
    | 18 => ![1732570737542,114654341285,18305549580,527337458]
    | 23 => ![1840853422542,114311660032,17568284246,494915353]
    | 24 => ![1683267571447,113673664066,16041437826,542100103]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt307,rt185,rt0,rt213,rt160,rt161,(149659736,1768033),(73906013,3722043),rt2,rt2,(152119376,1739927),rt1,rt1,rt2,rt2,rt2,(194152371,1334012),rt2,rt0,(69437992,3969324),(36577389,7658193),rt1,rt800,rt140,rt157] [rt14,rt14,rt14,rt14,rt14,rt14,rt965,rt965,rt966,rt966,rt742,rt209,rt209,rt209,rt742,rt209,rt209,rt209,rt742,rt209,rt209,rt330,rt330,rt140,rt157],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt0,(209889050,1221958),rt1,(197168497,1309015),(178261934,1465705),(131445639,2032604),(200774810,1279128),(99148025,2742637),rt0,rt1,rt0,rt1,rt0,rt4,rt2,rt3,rt0,rt0,rt4,(79059653,3471301),(44733687,6238729),(244935586,1023924),(151285699,1749454),(132999052,2009197),(137647343,1939155)] [rt289,rt289,rt289,rt289,rt289,rt289,rt967,rt967,rt968,rt968,rt743,rt242,rt242,rt242,rt743,rt242,rt242,rt242,rt743,rt242,(73357205,3752020),(107282328,2523913),(107282328,2523913),(132999052,2009197),(137647343,1939155)],
quote90 11937 55816333041 8022729763 176189969 1482876 176189969 1482876 134217601 1990835 102907393 2633591 [rt308,rt483,rt4,rt2,rt2,rt156,rt0,(92168819,2959371),rt0,rt2,(167369760,1565664),rt3,rt0,rt2,rt2,rt0,rt1,rt4,rt0,(76399343,3597573),(42495699,6573218),(242786187,1036069),(149958112,1764624),(132649565,2014463),(137408248,1942758)] [rt17,rt17,rt17,rt17,rt17,rt17,rt969,rt969,rt970,rt970,rt744,rt243,rt243,rt243,rt744,rt243,rt243,rt243,rt744,rt243,(69687208,3953802),(106340887,2546374),(106340887,2546374),(132649565,2014463),(137408248,1942758)],
quote90 11937 113673213661 5126230689 130396771 2048409 0 0 0 0 0 0 [rt6,rt6,rt9,rt9,rt6,rt4,rt4,rt971,rt9,rt2,rt0,rt0,rt2,rt1,rt4,rt6,rt6,rt9,rt2,rt972,rt338,(249518746,998026),rt813,rt341,rt342] [rt5,rt5,rt5,rt5,rt5,rt5,rt473,rt473,rt210,rt210,rt111,rt113,rt113,rt113,rt111,rt113,rt113,rt113,rt111,rt113,rt339,rt343,rt343,rt341,rt342],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt0,rt2,rt1,rt4,rt2,rt141,rt0,(114952408,2340919),rt0,rt1,rt4,rt13,rt0,rt3,rt2,rt2,rt0,rt0,rt1,(85083911,3216504),rt338,(249518746,998026),rt813,rt341,rt342] [rt5,rt5,rt5,rt5,rt5,rt5,rt290,rt290,rt210,rt210,rt111,rt244,rt244,rt244,rt111,rt244,rt244,rt244,rt111,rt244,rt339,rt343,rt343,rt341,rt342],
quote90 11937 115989040049 4928628711 170463172 1530338 0 0 0 0 0 0 [rt2,rt0,rt0,rt0,rt0,rt1,rt0,(142984681,1858730),rt2,rt13,rt0,rt3,rt1,rt3,rt13,rt0,(267775689,931376),rt0,rt3,(95769155,2840646),(50447687,5515438),(250423403,992914),(154675277,1710722),(133891355,1995751),(138257799,1929956)] [rt291,rt291,rt291,rt291,rt291,rt291,rt973,rt973,rt974,rt974,rt745,rt211,rt211,rt211,rt745,rt211,rt211,rt211,rt745,rt211,rt211,(109686004,2466566),(109686004,2466566),(133891355,1995751),(138257799,1929956)],
quote90 11937 113673213661 5478210593 130396771 2048409 0 0 0 0 0 0 [rt4,rt0,rt2,rt2,rt2,rt9,rt0,rt971,rt0,rt11,(185433339,1406271),rt9,rt0,rt2,rt2,rt0,rt4,rt1,rt4,rt972,rt338,rt0,rt813,rt341,rt342] [rt5,rt5,rt5,rt5,rt5,rt5,rt473,rt473,rt210,rt210,rt111,rt113,rt113,rt113,rt111,rt113,rt113,rt113,rt111,rt113,rt339,rt343,rt343,rt341,rt342],
quote90 11937 116287783193 4731840060 173284029 1506960 0 0 0 0 0 0 [rt1,rt0,rt4,rt0,rt1,rt0,rt1,(145039380,1827769),rt0,rt2,rt1,rt0,rt1,rt0,rt0,rt4,rt2,rt0,rt1,(96552357,2817929),(50860250,5470834),(250819635,990992),(154920012,1707925),(133955781,1994780),(138301875,1929292)] [rt292,rt292,rt292,rt292,rt292,rt292,rt975,rt975,rt976,rt976,rt746,rt212,rt212,rt212,rt746,rt212,rt212,rt212,rt746,rt212,rt212,(109859555,2462425),(109859555,2462425),(133955781,1994780),(138301875,1929292)],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt1,rt4,rt6,rt6,rt4,rt118,rt4,rt9,rt6,rt2,rt4,rt9,rt1,rt4,rt2,rt9,rt9,rt0,rt4,(87449529,3122928),rt338,rt4,rt813,rt341,rt342] [rt5,rt5,rt5,rt5,rt5,rt5,rt290,rt290,rt9,rt4,rt111,rt245,rt245,rt245,rt111,rt245,rt245,rt245,rt111,rt245,rt339,rt343,rt343,rt341,rt342],
quote90 11937 116136247636 4673261844 171853167 1518818 0 0 0 0 0 0 [rt6,rt9,rt4,rt6,rt4,rt2,rt0,(143997147,1843474),rt4,rt2,rt0,rt0,rt4,rt0,rt9,rt2,rt11,rt6,rt2,(96155083,2829452),(53655608,5179248),rt3,(156578235,1688977),(134392307,1988203),(138600517,1924792)] [rt293,rt293,rt293,rt293,rt293,rt293,rt977,rt977,(150688436,1756278),rt2,rt747,rt246,rt246,rt246,rt747,rt246,rt246,rt246,rt747,rt246,(87987952,3104268),(111035462,2434371),(111035462,2434371),(134392307,1988203),(138600517,1924792)],
quote90 11937 122012092783 1772826629 202474858 1265039 0 0 0 0 0 0 [rt3,rt0,rt1,rt4,rt1,rt1,rt0,(166301836,1577867),rt2,rt2,rt1,rt1,rt4,rt1,rt2,rt0,rt2,rt0,rt4,(104657105,2586546),(66519509,4151094),rt1,(164209175,1601780),(136401145,1957933),(139974832,1904083)] [rt294,rt294,rt294,rt294,rt294,rt294,rt978,rt978,(186815902,1394813),(186815902,1394813),rt748,rt247,rt247,rt247,rt748,rt247,rt247,rt247,rt748,rt247,(109083012,2480952),(116446847,2311182),(116446847,2311182),(136401145,1957933),(139974832,1904083)],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt0,rt6,rt2,rt4,rt2,rt2,rt4,(117306650,2294663),rt2,rt1,rt4,rt1,rt0,rt4,rt0,rt6,rt1,rt0,rt0,(85981293,3179882),rt338,rt0,rt813,rt341,rt342] [rt5,rt5,rt5,rt5,rt5,rt5,rt290,rt290,rt210,rt210,rt111,rt248,rt248,rt248,rt111,rt248,rt248,rt248,rt111,rt248,rt339,rt343,rt343,rt341,rt342],
quote90 11937 114653537658 5367148722 155131705 1705506 0 0 0 0 0 0 [rt1,rt1,rt2,(277356759,897689),rt0,rt2,rt0,(131817317,2027003),rt3,rt3,rt0,rt3,rt0,rt1,rt3,rt13,rt2,rt3,rt0,(91512418,2982120),(51755115,5374086),(251679078,987970),(155450851,1701859),(134095524,1992675),(138397478,1927852)] [rt753,rt753,rt753,rt753,rt753,rt753,(86646891,3152719),(86646891,3152719),(145351020,1823073),(145351020,1823073),(114812922,2344247),rt547,rt547,rt547,(114812922,2344247),rt547,rt547,rt547,(114812922,2344247),rt547,(84871400,3225176),(110235993,2453444),(110235993,2453444),(134095524,1992675),(138397478,1927852)],
quote90 11937 114310851750 2770939561 148883694 1776901 0 0 0 0 0 0 [rt1,rt3,rt3,rt0,rt2,rt0,rt1,(127266296,2103318),rt0,rt4,(196677963,1313081),rt0,rt1,rt0,rt0,rt1,rt0,rt1,rt0,(89777676,3042241),(53819372,5163209),rt3,(156675380,1687867),(134417880,1987817),(138618013,1924528)] [rt754,rt754,rt754,rt754,rt754,rt754,(91226214,2992039),(91226214,2992039),(151148357,1751023),rt2,(119392245,2254595),rt548,rt548,rt548,(119392245,2254595),rt548,rt548,rt548,(119392245,2254595),rt548,(88256503,3094961),(111104352,2432727),(111104352,2432727),(134417880,1987817),(138618013,1924528)],
quote90 11937 113672857950 1618676959 135944316 1964816 0 0 0 0 0 0 [rt1,(258732812,963170),rt3,rt220,rt221,rt252,rt0,(117841317,2284391),rt3,rt4,rt2,rt0,rt1,rt0,rt0,rt0,rt0,rt0,rt1,(86185096,3171564),(50815221,5475702),rt3,(154893300,1708230),(133948749,1994886),(138297064,1929365)] [rt19,rt19,rt19,rt19,rt19,rt19,rt979,rt979,(142711385,1862848),(142711385,1862848),rt751,rt249,rt249,rt249,rt751,rt249,rt249,rt249,rt751,rt249,(83330100,3288077),(109840613,2462877),(109840613,2462877),(133948749,1994886),(138297064,1929365)],
quote90 11937 114550772757 5167797427 158655825 1665237 0 0 0 0 0 0 [rt3,rt2,rt0,rt2,rt2,rt2,rt1,(134384268,1988324),rt0,rt0,(202621836,1263820),rt4,rt1,rt0,rt1,rt1,rt1,rt2,rt0,(92490879,2948210),(56176188,4940429),rt0,(158073457,1671891),(134785923,1982272),(138869803,1920734)] [rt184,rt184,rt184,rt184,rt184,rt184,rt980,rt980,(157767329,1675389),rt4,rt752,rt250,rt250,rt250,rt752,rt250,rt250,rt250,rt752,rt250,(92121363,2961016),(112095781,2409073),(112095781,2409073),(134785923,1982272),(138869803,1920734)]]
private theorem success : checkAll p_30_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨26559596542227720,45030592253165048,40386588212968560,52615259238104480,35219260254630956,48939946393205216,47146942923269400,54625304376042256⟩,⟨26559595574556028,41632411371379792,35961949910659804,47570913520425280,32358477524826052,44835505216497264,40895967940329632,49909143444942560⟩,⟨24563936466549236,32153738667299736,32643471660952684,39972083700229256,30209731131084420,37988311941316480,36066457552224392,42426460883726632⟩,⟨17426663377853002,31368124289414188,32643468388057100,39213504795198024,27736814855299756,37183157321396880,36066454279328808,41768141476517656⟩,⟨14821281853658138,29566889925012160,31260118793379480,37579324262585104,25750724334947164,35329847847927916,34864339874453512,40276282608575040⟩,⟨13325347721950608,29566889333241828,27972350813664840,35976836803300144,24508741643030308,34674965674008032,32465563292836752,38910840716791704⟩,⟨12521907325015386,26544356813338788,27972347338015548,34487209253346524,23398515122183968,32303142754313776,32119928088020388,37463366665630848⟩,⟨12521906978736294,26544356467059696,26041041990111432,33494352352066468,22492130792807492,31823243579620100,30614025360103388,36541339498906224⟩,⟨7256881072511528,25159437596383140,24109731769934252,32316548235624536,18468799283540120,30483066330942328,28355840136463896,35106078945080320⟩,⟨7256880579134264,23142247635527384,24109731276556988,31391836027803296,18468798790162856,29129345606871856,28355839643086632,34345488163408248⟩,⟨7256880377402184,23142247433795304,24109731074824908,31391835826071216,18468798588430776,29129345405139776,28355839441354552,34345487961676168⟩,⟨6673239929619109,21175484078120444,24109727449941580,30490238279605012,18399042170338396,27809464555330572,28355835816471224,33603908805705400⟩,⟨6673237034264097,21175481182765432,21203643301199492,28937776350669240,17530461331226400,27318055698700736,26289498868077188,32364062324081588⟩,⟨6673236716842569,15237967862515460,14057886475841906,21557946168019848,13187571295019952,20081676540024576,19828122312350728,24973498716488804⟩,⟨1567404344,5447724620020747,7358201650497545,12805924703113948,8094715149417910,13595157652122760,15452915232511110,20953357735215960⟩]
private theorem credit : claim92 p_30_24_8_0_0 mn introIndices startCap (flat92 55821358819422896) qs92 = true := by decide +kernel
private theorem amount : price p_30_24_8_0_0 lg 55821358819422896 ≤ 95579249110405519 := by decide +kernel
theorem cert : Cert p_30_24_8_0_0 vx1 95579249110405519 := approve _ lg mn tickets _ success 55821358819422896 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_30_24_8_0_0 95579249110405519 ≤ 99794329835519736 := by decide +kernel
end p_30_24_8_0_0_v

end
end Band78A1.Early80

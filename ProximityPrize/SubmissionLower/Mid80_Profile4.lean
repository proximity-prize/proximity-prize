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
def p_31_31_7_0_0 : Profile := ⟨HS82, ML188, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def p_31_31_7_0_0_seedTab (i : ℕ) : Mass := ML189.getD i (fun _ => 0)
private theorem p_31_31_7_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_7_0_0.cutWeight 0) i k = p_31_31_7_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_7_0_0.cutWeight 0) p_31_31_7_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_7_0_0_seedLimit_eq : p_31_31_7_0_0.seedLimit = 1408977762 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_7_0_0.cutWeight 0) p_31_31_7_0_0.history p_31_31_7_0_0_seedTab p_31_31_7_0_0_seedRun]; decide +kernel
private def p_31_31_7_0_0_pointTab (i : ℕ) : Mass := ML190.getD i (fun _ => 0)
private theorem p_31_31_7_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_7_0_0.cutWeight 2) i k = p_31_31_7_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_7_0_0.cutWeight 2) p_31_31_7_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_7_0_0_pointLimit_eq : p_31_31_7_0_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_7_0_0.cutWeight 2) (fun _ => p_31_31_7_0_0.initialMass) p_31_31_7_0_0_pointTab p_31_31_7_0_0_pointRun]; decide +kernel
theorem p_31_31_7_0_0_valid : p_31_31_7_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_7_0_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_7_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_7_0_0
section Prof_p_31_3_0_0_0
def p_31_3_0_0_0 : Profile := ⟨HS267, ML525, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_31_3_0_0_0_seedTab (i : ℕ) : Mass := ML192.getD i (fun _ => 0)
private theorem p_31_3_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_3_0_0_0.cutWeight 0) i k = p_31_3_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_3_0_0_0.cutWeight 0) p_31_3_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_3_0_0_0_seedLimit_eq : p_31_3_0_0_0.seedLimit = 1601257695 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_3_0_0_0.cutWeight 0) p_31_3_0_0_0.history p_31_3_0_0_0_seedTab p_31_3_0_0_0_seedRun]; decide +kernel
private def p_31_3_0_0_0_pointTab (i : ℕ) : Mass := ML193.getD i (fun _ => 0)
private theorem p_31_3_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_3_0_0_0.cutWeight 2) i k = p_31_3_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_3_0_0_0.cutWeight 2) p_31_3_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_3_0_0_0_pointLimit_eq : p_31_3_0_0_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_3_0_0_0.cutWeight 2) (fun _ => p_31_3_0_0_0.initialMass) p_31_3_0_0_0_pointTab p_31_3_0_0_0_pointRun]; decide +kernel
theorem p_31_3_0_0_0_valid : p_31_3_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_3_0_0_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_3_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_3_0_0_0
section Prof_p_31_3_1_0_0
def p_31_3_1_0_0 : Profile := ⟨HS83, ML191, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_31_3_1_0_0_seedTab (i : ℕ) : Mass := ML192.getD i (fun _ => 0)
private theorem p_31_3_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_3_1_0_0.cutWeight 0) i k = p_31_3_1_0_0_seedTab i k := running_eq_table_fast 25 (p_31_3_1_0_0.cutWeight 0) p_31_3_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_3_1_0_0_seedLimit_eq : p_31_3_1_0_0.seedLimit = 1575292375 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_3_1_0_0.cutWeight 0) p_31_3_1_0_0.history p_31_3_1_0_0_seedTab p_31_3_1_0_0_seedRun]; decide +kernel
private def p_31_3_1_0_0_pointTab (i : ℕ) : Mass := ML193.getD i (fun _ => 0)
private theorem p_31_3_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_3_1_0_0.cutWeight 2) i k = p_31_3_1_0_0_pointTab i k := running_eq_table_fast 25 (p_31_3_1_0_0.cutWeight 2) p_31_3_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_3_1_0_0_pointLimit_eq : p_31_3_1_0_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_3_1_0_0.cutWeight 2) (fun _ => p_31_3_1_0_0.initialMass) p_31_3_1_0_0_pointTab p_31_3_1_0_0_pointRun]; decide +kernel
theorem p_31_3_1_0_0_valid : p_31_3_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_3_1_0_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_3_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_3_1_0_0
section Prof_p_31_3_3_0_0
def p_31_3_3_0_0 : Profile := ⟨HS268, ML526, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_31_3_3_0_0_seedTab (i : ℕ) : Mass := ML527.getD i (fun _ => 0)
private theorem p_31_3_3_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_3_3_0_0.cutWeight 0) i k = p_31_3_3_0_0_seedTab i k := running_eq_table_fast 25 (p_31_3_3_0_0.cutWeight 0) p_31_3_3_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_3_3_0_0_seedLimit_eq : p_31_3_3_0_0.seedLimit = 1459893993 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_3_3_0_0.cutWeight 0) p_31_3_3_0_0.history p_31_3_3_0_0_seedTab p_31_3_3_0_0_seedRun]; decide +kernel
private def p_31_3_3_0_0_pointTab (i : ℕ) : Mass := ML528.getD i (fun _ => 0)
private theorem p_31_3_3_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_3_3_0_0.cutWeight 2) i k = p_31_3_3_0_0_pointTab i k := running_eq_table_fast 25 (p_31_3_3_0_0.cutWeight 2) p_31_3_3_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_3_3_0_0_pointLimit_eq : p_31_3_3_0_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_3_3_0_0.cutWeight 2) (fun _ => p_31_3_3_0_0.initialMass) p_31_3_3_0_0_pointTab p_31_3_3_0_0_pointRun]; decide +kernel
theorem p_31_3_3_0_0_valid : p_31_3_3_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_3_3_0_0 W28 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_3_3_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_3_3_0_0
section Prof_p_31_8_0_0_0
def p_31_8_0_0_0 : Profile := ⟨HS84, ML194, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_31_8_0_0_0_seedTab (i : ℕ) : Mass := ML195.getD i (fun _ => 0)
private theorem p_31_8_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_8_0_0_0.cutWeight 0) i k = p_31_8_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_8_0_0_0.cutWeight 0) p_31_8_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_8_0_0_0_seedLimit_eq : p_31_8_0_0_0.seedLimit = 1730754165 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_8_0_0_0.cutWeight 0) p_31_8_0_0_0.history p_31_8_0_0_0_seedTab p_31_8_0_0_0_seedRun]; decide +kernel
private def p_31_8_0_0_0_pointTab (i : ℕ) : Mass := ML196.getD i (fun _ => 0)
private theorem p_31_8_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_8_0_0_0.cutWeight 2) i k = p_31_8_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_8_0_0_0.cutWeight 2) p_31_8_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_8_0_0_0_pointLimit_eq : p_31_8_0_0_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_8_0_0_0.cutWeight 2) (fun _ => p_31_8_0_0_0.initialMass) p_31_8_0_0_0_pointTab p_31_8_0_0_0_pointRun]; decide +kernel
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
def p_31_8_8_0_0 : Profile := ⟨HS269, ML529, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_31_8_8_0_0_seedTab (i : ℕ) : Mass := ML199.getD i (fun _ => 0)
private theorem p_31_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_8_8_0_0.cutWeight 0) i k = p_31_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_31_8_8_0_0.cutWeight 0) p_31_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_8_8_0_0_seedLimit_eq : p_31_8_8_0_0.seedLimit = 1707856358 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_8_8_0_0.cutWeight 0) p_31_8_8_0_0.history p_31_8_8_0_0_seedTab p_31_8_8_0_0_seedRun]; decide +kernel
private def p_31_8_8_0_0_pointTab (i : ℕ) : Mass := ML200.getD i (fun _ => 0)
private theorem p_31_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_8_8_0_0.cutWeight 2) i k = p_31_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_31_8_8_0_0.cutWeight 2) p_31_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_8_8_0_0_pointLimit_eq : p_31_8_8_0_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_8_8_0_0.cutWeight 2) (fun _ => p_31_8_8_0_0.initialMass) p_31_8_8_0_0_pointTab p_31_8_8_0_0_pointRun]; decide +kernel
theorem p_31_8_8_0_0_valid : p_31_8_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_8_8_0_0 W1 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_8_8_0_0
section Prof_p_31_9_1_0_0
def p_31_9_1_0_0 : Profile := ⟨HS85, ML197, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_31_9_1_0_0_seedTab (i : ℕ) : Mass := ML195.getD i (fun _ => 0)
private theorem p_31_9_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_9_1_0_0.cutWeight 0) i k = p_31_9_1_0_0_seedTab i k := running_eq_table_fast 25 (p_31_9_1_0_0.cutWeight 0) p_31_9_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_9_1_0_0_seedLimit_eq : p_31_9_1_0_0.seedLimit = 1683511285 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_9_1_0_0.cutWeight 0) p_31_9_1_0_0.history p_31_9_1_0_0_seedTab p_31_9_1_0_0_seedRun]; decide +kernel
private def p_31_9_1_0_0_pointTab (i : ℕ) : Mass := ML196.getD i (fun _ => 0)
private theorem p_31_9_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_9_1_0_0.cutWeight 2) i k = p_31_9_1_0_0_pointTab i k := running_eq_table_fast 25 (p_31_9_1_0_0.cutWeight 2) p_31_9_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_9_1_0_0_pointLimit_eq : p_31_9_1_0_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_9_1_0_0.cutWeight 2) (fun _ => p_31_9_1_0_0.initialMass) p_31_9_1_0_0_pointTab p_31_9_1_0_0_pointRun]; decide +kernel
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
section Prof_p_31_9_8_0_0
def p_31_9_8_0_0 : Profile := ⟨HS270, ML530, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_31_9_8_0_0_seedTab (i : ℕ) : Mass := ML199.getD i (fun _ => 0)
private theorem p_31_9_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_9_8_0_0.cutWeight 0) i k = p_31_9_8_0_0_seedTab i k := running_eq_table_fast 25 (p_31_9_8_0_0.cutWeight 0) p_31_9_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_9_8_0_0_seedLimit_eq : p_31_9_8_0_0.seedLimit = 1686578798 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_9_8_0_0.cutWeight 0) p_31_9_8_0_0.history p_31_9_8_0_0_seedTab p_31_9_8_0_0_seedRun]; decide +kernel
private def p_31_9_8_0_0_pointTab (i : ℕ) : Mass := ML200.getD i (fun _ => 0)
private theorem p_31_9_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_9_8_0_0.cutWeight 2) i k = p_31_9_8_0_0_pointTab i k := running_eq_table_fast 25 (p_31_9_8_0_0.cutWeight 2) p_31_9_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_9_8_0_0_pointLimit_eq : p_31_9_8_0_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_9_8_0_0.cutWeight 2) (fun _ => p_31_9_8_0_0.initialMass) p_31_9_8_0_0_pointTab p_31_9_8_0_0_pointRun]; decide +kernel
theorem p_31_9_8_0_0_valid : p_31_9_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_9_8_0_0 W1 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_9_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_9_8_0_0
section Prof_p_31_9_9_0_0
def p_31_9_9_0_0 : Profile := ⟨HS86, ML198, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_31_9_9_0_0_seedTab (i : ℕ) : Mass := ML199.getD i (fun _ => 0)
private theorem p_31_9_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_9_9_0_0.cutWeight 0) i k = p_31_9_9_0_0_seedTab i k := running_eq_table_fast 25 (p_31_9_9_0_0.cutWeight 0) p_31_9_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_9_9_0_0_seedLimit_eq : p_31_9_9_0_0.seedLimit = 1660613478 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_9_9_0_0.cutWeight 0) p_31_9_9_0_0.history p_31_9_9_0_0_seedTab p_31_9_9_0_0_seedRun]; decide +kernel
private def p_31_9_9_0_0_pointTab (i : ℕ) : Mass := ML200.getD i (fun _ => 0)
private theorem p_31_9_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_9_9_0_0.cutWeight 2) i k = p_31_9_9_0_0_pointTab i k := running_eq_table_fast 25 (p_31_9_9_0_0.cutWeight 2) p_31_9_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_9_9_0_0_pointLimit_eq : p_31_9_9_0_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_9_9_0_0.cutWeight 2) (fun _ => p_31_9_9_0_0.initialMass) p_31_9_9_0_0_pointTab p_31_9_9_0_0_pointRun]; decide +kernel
theorem p_31_9_9_0_0_valid : p_31_9_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_9_9_0_0 W1 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_9_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_9_9_0_0
section Prof_p_3_1_0_0_0
def p_3_1_0_0_0 : Profile := ⟨HS271, ML531, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def p_3_1_0_0_0_seedTab (i : ℕ) : Mass := ML532.getD i (fun _ => 0)
private theorem p_3_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_1_0_0_0.cutWeight 0) i k = p_3_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_3_1_0_0_0.cutWeight 0) p_3_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_3_1_0_0_0_seedLimit_eq : p_3_1_0_0_0.seedLimit = 1985345536 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_3_1_0_0_0.cutWeight 0) p_3_1_0_0_0.history p_3_1_0_0_0_seedTab p_3_1_0_0_0_seedRun]; decide +kernel
private def p_3_1_0_0_0_pointTab (i : ℕ) : Mass := ML533.getD i (fun _ => 0)
private theorem p_3_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_1_0_0_0.cutWeight 2) i k = p_3_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_3_1_0_0_0.cutWeight 2) p_3_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_3_1_0_0_0_pointLimit_eq : p_3_1_0_0_0.pointLimit = 1334081590128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_3_1_0_0_0.cutWeight 2) (fun _ => p_3_1_0_0_0.initialMass) p_3_1_0_0_0_pointTab p_3_1_0_0_0_pointRun]; decide +kernel
theorem p_3_1_0_0_0_valid : p_3_1_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_3_1_0_0_0 W5 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_3_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_3_1_0_0_0
section Prof_p_9_0_0_0_0
def p_9_0_0_0_0 : Profile := ⟨HS87, ML201, [], [], ![0, 0, 0, 0], 0, 0, 311, 8616⟩
private def p_9_0_0_0_0_seedTab (i : ℕ) : Mass := ML15.getD i (fun _ => 0)
private theorem p_9_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_0_0_0_0.cutWeight 0) i k = p_9_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_9_0_0_0_0.cutWeight 0) p_9_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_9_0_0_0_0_seedLimit_eq : p_9_0_0_0_0.seedLimit = 2315149231 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_9_0_0_0_0.cutWeight 0) p_9_0_0_0_0.history p_9_0_0_0_0_seedTab p_9_0_0_0_0_seedRun]; decide +kernel
private def p_9_0_0_0_0_pointTab (i : ℕ) : Mass := ML16.getD i (fun _ => 0)
private theorem p_9_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_0_0_0_0.cutWeight 2) i k = p_9_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_9_0_0_0_0.cutWeight 2) p_9_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_9_0_0_0_0_pointLimit_eq : p_9_0_0_0_0.pointLimit = 1397749831776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_9_0_0_0_0.cutWeight 2) (fun _ => p_9_0_0_0_0.initialMass) p_9_0_0_0_0_pointTab p_9_0_0_0_0_pointRun]; decide +kernel
theorem p_9_0_0_0_0_valid : p_9_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_9_0_0_0_0 W3 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_9_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_9_0_0_0_0
section Prof_p_9_1_1_0_0
def p_9_1_1_0_0 : Profile := ⟨HS272, ML534, [], [], ![0, 0, 0, 0], 0, 0, 311, 8616⟩
private def p_9_1_1_0_0_seedTab (i : ℕ) : Mass := ML15.getD i (fun _ => 0)
private theorem p_9_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_1_1_0_0.cutWeight 0) i k = p_9_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_9_1_1_0_0.cutWeight 0) p_9_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_9_1_1_0_0_seedLimit_eq : p_9_1_1_0_0.seedLimit = 2267906351 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_9_1_1_0_0.cutWeight 0) p_9_1_1_0_0.history p_9_1_1_0_0_seedTab p_9_1_1_0_0_seedRun]; decide +kernel
private def p_9_1_1_0_0_pointTab (i : ℕ) : Mass := ML16.getD i (fun _ => 0)
private theorem p_9_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_1_1_0_0.cutWeight 2) i k = p_9_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_9_1_1_0_0.cutWeight 2) p_9_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_9_1_1_0_0_pointLimit_eq : p_9_1_1_0_0.pointLimit = 1256386296672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_9_1_1_0_0.cutWeight 2) (fun _ => p_9_1_1_0_0.initialMass) p_9_1_1_0_0_pointTab p_9_1_1_0_0_pointRun]; decide +kernel
theorem p_9_1_1_0_0_valid : p_9_1_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_9_1_1_0_0 W3 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_9_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_9_1_1_0_0
section Prof_p_9_8_8_0_0
def p_9_8_8_0_0 : Profile := ⟨HS88, ML202, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def p_9_8_8_0_0_seedTab (i : ℕ) : Mass := ML203.getD i (fun _ => 0)
private theorem p_9_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_8_8_0_0.cutWeight 0) i k = p_9_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_9_8_8_0_0.cutWeight 0) p_9_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_9_8_8_0_0_seedLimit_eq : p_9_8_8_0_0.seedLimit = (47786372230 / 21 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_9_8_8_0_0.cutWeight 0) p_9_8_8_0_0.history p_9_8_8_0_0_seedTab p_9_8_8_0_0_seedRun]; decide +kernel
private def p_9_8_8_0_0_pointTab (i : ℕ) : Mass := ML204.getD i (fun _ => 0)
private theorem p_9_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_8_8_0_0.cutWeight 2) i k = p_9_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_9_8_8_0_0.cutWeight 2) p_9_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_9_8_8_0_0_pointLimit_eq : p_9_8_8_0_0.pointLimit = 1397749831776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_9_8_8_0_0.cutWeight 2) (fun _ => p_9_8_8_0_0.initialMass) p_9_8_8_0_0_pointTab p_9_8_8_0_0_pointRun]; decide +kernel
theorem p_9_8_8_0_0_valid : p_9_8_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_9_8_8_0_0 W27 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_9_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_9_8_8_0_0
section Prof_p_9_9_0_0_0
def p_9_9_0_0_0 : Profile := ⟨HS273, ML535, [], [], ![0, 0, 0, 0], 0, 0, 322, 8616⟩
private def p_9_9_0_0_0_seedTab (i : ℕ) : Mass := ML203.getD i (fun _ => 0)
private theorem p_9_9_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_9_0_0_0.cutWeight 0) i k = p_9_9_0_0_0_seedTab i k := running_eq_table_fast 25 (p_9_9_0_0_0.cutWeight 0) p_9_9_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_9_9_0_0_0_seedLimit_eq : p_9_9_0_0_0.seedLimit = (47905421623 / 21 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_9_9_0_0_0.cutWeight 0) p_9_9_0_0_0.history p_9_9_0_0_0_seedTab p_9_9_0_0_0_seedRun]; decide +kernel
private def p_9_9_0_0_0_pointTab (i : ℕ) : Mass := ML204.getD i (fun _ => 0)
private theorem p_9_9_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_9_0_0_0.cutWeight 2) i k = p_9_9_0_0_0_pointTab i k := running_eq_table_fast 25 (p_9_9_0_0_0.cutWeight 2) p_9_9_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_9_9_0_0_0_pointLimit_eq : p_9_9_0_0_0.pointLimit = 1334081590128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_9_9_0_0_0.cutWeight 2) (fun _ => p_9_9_0_0_0.initialMass) p_9_9_0_0_0_pointTab p_9_9_0_0_0_pointRun]; decide +kernel
theorem p_9_9_0_0_0_valid : p_9_9_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_9_9_0_0_0 W61 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_9_9_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_9_9_0_0_0
section Prof_p_9_9_8_0_0
def p_9_9_8_0_0 : Profile := ⟨HS89, ML205, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def p_9_9_8_0_0_seedTab (i : ℕ) : Mass := ML203.getD i (fun _ => 0)
private theorem p_9_9_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_9_8_0_0.cutWeight 0) i k = p_9_9_8_0_0_seedTab i k := running_eq_table_fast 25 (p_9_9_8_0_0.cutWeight 0) p_9_9_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_9_9_8_0_0_seedLimit_eq : p_9_9_8_0_0.seedLimit = (47339543470 / 21 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_9_9_8_0_0.cutWeight 0) p_9_9_8_0_0.history p_9_9_8_0_0_seedTab p_9_9_8_0_0_seedRun]; decide +kernel
private def p_9_9_8_0_0_pointTab (i : ℕ) : Mass := ML204.getD i (fun _ => 0)
private theorem p_9_9_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_9_8_0_0.cutWeight 2) i k = p_9_9_8_0_0_pointTab i k := running_eq_table_fast 25 (p_9_9_8_0_0.cutWeight 2) p_9_9_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_9_9_8_0_0_pointLimit_eq : p_9_9_8_0_0.pointLimit = 1334081590128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_9_9_8_0_0.cutWeight 2) (fun _ => p_9_9_8_0_0.initialMass) p_9_9_8_0_0_pointTab p_9_9_8_0_0_pointRun]; decide +kernel
theorem p_9_9_8_0_0_valid : p_9_9_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_9_9_8_0_0 W27 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_9_9_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_9_9_8_0_0
section Prof_pk1_10_10_0_0
def pk1_10_10_0_0 : Profile := ⟨HS274, ML536, [], [], ![0, 0, 0, 0], 0, 0, 322, 8616⟩
private def pk1_10_10_0_0_seedTab (i : ℕ) : Mass := ML537.getD i (fun _ => 0)
private theorem pk1_10_10_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_10_0_0.cutWeight 0) i k = pk1_10_10_0_0_seedTab i k := running_eq_table_fast 25 (pk1_10_10_0_0.cutWeight 0) pk1_10_10_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_10_10_0_0_seedLimit_eq : pk1_10_10_0_0.seedLimit = 1725657061 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_10_10_0_0.cutWeight 0) pk1_10_10_0_0.history pk1_10_10_0_0_seedTab pk1_10_10_0_0_seedRun]; decide +kernel
private def pk1_10_10_0_0_pointTab (i : ℕ) : Mass := ML538.getD i (fun _ => 0)
private theorem pk1_10_10_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_10_0_0.cutWeight 2) i k = pk1_10_10_0_0_pointTab i k := running_eq_table_fast 25 (pk1_10_10_0_0.cutWeight 2) pk1_10_10_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_10_10_0_0_pointLimit_eq : pk1_10_10_0_0.pointLimit = 1381627082232 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_10_10_0_0.cutWeight 2) (fun _ => pk1_10_10_0_0.initialMass) pk1_10_10_0_0_pointTab pk1_10_10_0_0_pointRun]; decide +kernel
theorem pk1_10_10_0_0_valid : pk1_10_10_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_10_10_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_10_10_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_10_10_0_0
section Prof_pk1_10_10_2_0
def pk1_10_10_2_0 : Profile := ⟨HS90, ML206, [], [], ![0, 0, 0, 0], 0, 0, 322, 8616⟩
private def pk1_10_10_2_0_seedTab (i : ℕ) : Mass := ML207.getD i (fun _ => 0)
private theorem pk1_10_10_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_10_2_0.cutWeight 0) i k = pk1_10_10_2_0_seedTab i k := running_eq_table_fast 25 (pk1_10_10_2_0.cutWeight 0) pk1_10_10_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_10_10_2_0_seedLimit_eq : pk1_10_10_2_0.seedLimit = 1571909617 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_10_10_2_0.cutWeight 0) pk1_10_10_2_0.history pk1_10_10_2_0_seedTab pk1_10_10_2_0_seedRun]; decide +kernel
private def pk1_10_10_2_0_pointTab (i : ℕ) : Mass := ML208.getD i (fun _ => 0)
private theorem pk1_10_10_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_10_2_0.cutWeight 2) i k = pk1_10_10_2_0_pointTab i k := running_eq_table_fast 25 (pk1_10_10_2_0.cutWeight 2) pk1_10_10_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_10_10_2_0_pointLimit_eq : pk1_10_10_2_0.pointLimit = 1295779703472 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_10_10_2_0.cutWeight 2) (fun _ => pk1_10_10_2_0.initialMass) pk1_10_10_2_0_pointTab pk1_10_10_2_0_pointRun]; decide +kernel
theorem pk1_10_10_2_0_valid : pk1_10_10_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_10_10_2_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_10_10_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_10_10_2_0
section Prof_pk1_10_10_8_0
def pk1_10_10_8_0 : Profile := ⟨HS275, ML539, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def pk1_10_10_8_0_seedTab (i : ℕ) : Mass := ML537.getD i (fun _ => 0)
private theorem pk1_10_10_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_10_8_0.cutWeight 0) i k = pk1_10_10_8_0_seedTab i k := running_eq_table_fast 25 (pk1_10_10_8_0.cutWeight 0) pk1_10_10_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_10_10_8_0_seedLimit_eq : pk1_10_10_8_0.seedLimit = 1704092088 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_10_10_8_0.cutWeight 0) pk1_10_10_8_0.history pk1_10_10_8_0_seedTab pk1_10_10_8_0_seedRun]; decide +kernel
private def pk1_10_10_8_0_pointTab (i : ℕ) : Mass := ML538.getD i (fun _ => 0)
private theorem pk1_10_10_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_10_8_0.cutWeight 2) i k = pk1_10_10_8_0_pointTab i k := running_eq_table_fast 25 (pk1_10_10_8_0.cutWeight 2) pk1_10_10_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_10_10_8_0_pointLimit_eq : pk1_10_10_8_0.pointLimit = 1381627082232 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_10_10_8_0.cutWeight 2) (fun _ => pk1_10_10_8_0.initialMass) pk1_10_10_8_0_pointTab pk1_10_10_8_0_pointRun]; decide +kernel
theorem pk1_10_10_8_0_valid : pk1_10_10_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_10_10_8_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_10_10_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_10_10_8_0
section Prof_pk1_10_2_0_0
def pk1_10_2_0_0 : Profile := ⟨HS91, ML209, [], [], ![0, 0, 0, 0], 0, 0, 311, 8616⟩
private def pk1_10_2_0_0_seedTab (i : ℕ) : Mass := ML33.getD i (fun _ => 0)
private theorem pk1_10_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_2_0_0.cutWeight 0) i k = pk1_10_2_0_0_seedTab i k := running_eq_table_fast 25 (pk1_10_2_0_0.cutWeight 0) pk1_10_2_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_10_2_0_0_seedLimit_eq : pk1_10_2_0_0.seedLimit = 1739903965 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_10_2_0_0.cutWeight 0) pk1_10_2_0_0.history pk1_10_2_0_0_seedTab pk1_10_2_0_0_seedRun]; decide +kernel
private def pk1_10_2_0_0_pointTab (i : ℕ) : Mass := ML34.getD i (fun _ => 0)
private theorem pk1_10_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_2_0_0.cutWeight 2) i k = pk1_10_2_0_0_pointTab i k := running_eq_table_fast 25 (pk1_10_2_0_0.cutWeight 2) pk1_10_2_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_10_2_0_0_pointLimit_eq : pk1_10_2_0_0.pointLimit = 1381627082232 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_10_2_0_0.cutWeight 2) (fun _ => pk1_10_2_0_0.initialMass) pk1_10_2_0_0_pointTab pk1_10_2_0_0_pointRun]; decide +kernel
theorem pk1_10_2_0_0_valid : pk1_10_2_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_10_2_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_10_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_10_2_0_0
section Prof_pk1_14_10_0_0
def pk1_14_10_0_0 : Profile := ⟨HS276, ML540, [], [], ![0, 0, 0, 0], 0, 0, 322, 8616⟩
private def pk1_14_10_0_0_seedTab (i : ℕ) : Mass := ML437.getD i (fun _ => 0)
private theorem pk1_14_10_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_10_0_0.cutWeight 0) i k = pk1_14_10_0_0_seedTab i k := running_eq_table_fast 25 (pk1_14_10_0_0.cutWeight 0) pk1_14_10_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_10_0_0_seedLimit_eq : pk1_14_10_0_0.seedLimit = 1690532957 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_10_0_0.cutWeight 0) pk1_14_10_0_0.history pk1_14_10_0_0_seedTab pk1_14_10_0_0_seedRun]; decide +kernel
private def pk1_14_10_0_0_pointTab (i : ℕ) : Mass := ML438.getD i (fun _ => 0)
private theorem pk1_14_10_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_10_0_0.cutWeight 2) i k = pk1_14_10_0_0_pointTab i k := running_eq_table_fast 25 (pk1_14_10_0_0.cutWeight 2) pk1_14_10_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_10_0_0_pointLimit_eq : pk1_14_10_0_0.pointLimit = 1381627082232 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_10_0_0.cutWeight 2) (fun _ => pk1_14_10_0_0.initialMass) pk1_14_10_0_0_pointTab pk1_14_10_0_0_pointRun]; decide +kernel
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
def pk1_14_10_10_0 : Profile := ⟨HS92, ML210, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def pk1_14_10_10_0_seedTab (i : ℕ) : Mass := ML40.getD i (fun _ => 0)
private theorem pk1_14_10_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_10_10_0.cutWeight 0) i k = pk1_14_10_10_0_seedTab i k := running_eq_table_fast 25 (pk1_14_10_10_0.cutWeight 0) pk1_14_10_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_10_10_0_seedLimit_eq : pk1_14_10_10_0.seedLimit = 1515682272 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_10_10_0.cutWeight 0) pk1_14_10_10_0.history pk1_14_10_10_0_seedTab pk1_14_10_10_0_seedRun]; decide +kernel
private def pk1_14_10_10_0_pointTab (i : ℕ) : Mass := ML41.getD i (fun _ => 0)
private theorem pk1_14_10_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_10_10_0.cutWeight 2) i k = pk1_14_10_10_0_pointTab i k := running_eq_table_fast 25 (pk1_14_10_10_0.cutWeight 2) pk1_14_10_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_10_10_0_pointLimit_eq : pk1_14_10_10_0.pointLimit = 1295779703472 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_10_10_0.cutWeight 2) (fun _ => pk1_14_10_10_0.initialMass) pk1_14_10_10_0_pointTab pk1_14_10_10_0_pointRun]; decide +kernel
theorem pk1_14_10_10_0_valid : pk1_14_10_10_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_14_10_10_0 W11 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_14_10_10_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_14_10_10_0
section Prof_pk1_14_14_0_0
def pk1_14_14_0_0 : Profile := ⟨HS277, ML541, [], [], ![0, 0, 0, 0], 0, 0, 322, 8616⟩
private def pk1_14_14_0_0_seedTab (i : ℕ) : Mass := ML542.getD i (fun _ => 0)
private theorem pk1_14_14_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_0_0.cutWeight 0) i k = pk1_14_14_0_0_seedTab i k := running_eq_table_fast 25 (pk1_14_14_0_0.cutWeight 0) pk1_14_14_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_14_0_0_seedLimit_eq : pk1_14_14_0_0.seedLimit = 1678871541 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_0_0.cutWeight 0) pk1_14_14_0_0.history pk1_14_14_0_0_seedTab pk1_14_14_0_0_seedRun]; decide +kernel
private def pk1_14_14_0_0_pointTab (i : ℕ) : Mass := ML543.getD i (fun _ => 0)
private theorem pk1_14_14_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_0_0.cutWeight 2) i k = pk1_14_14_0_0_pointTab i k := running_eq_table_fast 25 (pk1_14_14_0_0.cutWeight 2) pk1_14_14_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_14_0_0_pointLimit_eq : pk1_14_14_0_0.pointLimit = 1381627082232 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_0_0.cutWeight 2) (fun _ => pk1_14_14_0_0.initialMass) pk1_14_14_0_0_pointTab pk1_14_14_0_0_pointRun]; decide +kernel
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
def pk1_14_14_10_0 : Profile := ⟨HS93, ML211, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def pk1_14_14_10_0_seedTab (i : ℕ) : Mass := ML212.getD i (fun _ => 0)
private theorem pk1_14_14_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_10_0.cutWeight 0) i k = pk1_14_14_10_0_seedTab i k := running_eq_table_fast 25 (pk1_14_14_10_0.cutWeight 0) pk1_14_14_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_14_10_0_seedLimit_eq : pk1_14_14_10_0.seedLimit = 1497350516 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_10_0.cutWeight 0) pk1_14_14_10_0.history pk1_14_14_10_0_seedTab pk1_14_14_10_0_seedRun]; decide +kernel
private def pk1_14_14_10_0_pointTab (i : ℕ) : Mass := ML213.getD i (fun _ => 0)
private theorem pk1_14_14_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_10_0.cutWeight 2) i k = pk1_14_14_10_0_pointTab i k := running_eq_table_fast 25 (pk1_14_14_10_0.cutWeight 2) pk1_14_14_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_14_10_0_pointLimit_eq : pk1_14_14_10_0.pointLimit = 1295779703472 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_10_0.cutWeight 2) (fun _ => pk1_14_14_10_0.initialMass) pk1_14_14_10_0_pointTab pk1_14_14_10_0_pointRun]; decide +kernel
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
def pk1_14_14_12_0 : Profile := ⟨HS278, ML544, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def pk1_14_14_12_0_seedTab (i : ℕ) : Mass := ML215.getD i (fun _ => 0)
private theorem pk1_14_14_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_12_0.cutWeight 0) i k = pk1_14_14_12_0_seedTab i k := running_eq_table_fast 25 (pk1_14_14_12_0.cutWeight 0) pk1_14_14_12_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_14_12_0_seedLimit_eq : pk1_14_14_12_0.seedLimit = 1641457820 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_12_0.cutWeight 0) pk1_14_14_12_0.history pk1_14_14_12_0_seedTab pk1_14_14_12_0_seedRun]; decide +kernel
private def pk1_14_14_12_0_pointTab (i : ℕ) : Mass := ML216.getD i (fun _ => 0)
private theorem pk1_14_14_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_12_0.cutWeight 2) i k = pk1_14_14_12_0_pointTab i k := running_eq_table_fast 25 (pk1_14_14_12_0.cutWeight 2) pk1_14_14_12_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_14_12_0_pointLimit_eq : pk1_14_14_12_0.pointLimit = 1381627082232 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_12_0.cutWeight 2) (fun _ => pk1_14_14_12_0.initialMass) pk1_14_14_12_0_pointTab pk1_14_14_12_0_pointRun]; decide +kernel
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
def pk1_14_14_8_0 : Profile := ⟨HS94, ML214, [], [], ![0, 0, 0, 0], 0, 0, 326, 8616⟩
private def pk1_14_14_8_0_seedTab (i : ℕ) : Mass := ML215.getD i (fun _ => 0)
private theorem pk1_14_14_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_8_0.cutWeight 0) i k = pk1_14_14_8_0_seedTab i k := running_eq_table_fast 25 (pk1_14_14_8_0.cutWeight 0) pk1_14_14_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_14_8_0_seedLimit_eq : pk1_14_14_8_0.seedLimit = 1647322176 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_8_0.cutWeight 0) pk1_14_14_8_0.history pk1_14_14_8_0_seedTab pk1_14_14_8_0_seedRun]; decide +kernel
private def pk1_14_14_8_0_pointTab (i : ℕ) : Mass := ML216.getD i (fun _ => 0)
private theorem pk1_14_14_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_8_0.cutWeight 2) i k = pk1_14_14_8_0_pointTab i k := running_eq_table_fast 25 (pk1_14_14_8_0.cutWeight 2) pk1_14_14_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_14_8_0_pointLimit_eq : pk1_14_14_8_0.pointLimit = 1381627082232 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_8_0.cutWeight 2) (fun _ => pk1_14_14_8_0.initialMass) pk1_14_14_8_0_pointTab pk1_14_14_8_0_pointRun]; decide +kernel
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
def pk1_14_2_2_0 : Profile := ⟨HS279, ML545, [], [], ![0, 0, 0, 0], 0, 0, 311, 8616⟩
private def pk1_14_2_2_0_seedTab (i : ℕ) : Mass := ML49.getD i (fun _ => 0)
private theorem pk1_14_2_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_2_2_0.cutWeight 0) i k = pk1_14_2_2_0_seedTab i k := running_eq_table_fast 25 (pk1_14_2_2_0.cutWeight 0) pk1_14_2_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_2_2_0_seedLimit_eq : pk1_14_2_2_0.seedLimit = 1559119249 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_2_2_0.cutWeight 0) pk1_14_2_2_0.history pk1_14_2_2_0_seedTab pk1_14_2_2_0_seedRun]; decide +kernel
private def pk1_14_2_2_0_pointTab (i : ℕ) : Mass := ML50.getD i (fun _ => 0)
private theorem pk1_14_2_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_2_2_0.cutWeight 2) i k = pk1_14_2_2_0_pointTab i k := running_eq_table_fast 25 (pk1_14_2_2_0.cutWeight 2) pk1_14_2_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_2_2_0_pointLimit_eq : pk1_14_2_2_0.pointLimit = 1295779703472 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_2_2_0.cutWeight 2) (fun _ => pk1_14_2_2_0.initialMass) pk1_14_2_2_0_pointTab pk1_14_2_2_0_pointRun]; decide +kernel
theorem pk1_14_2_2_0_valid : pk1_14_2_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_14_2_2_0 W11 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_14_2_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_14_2_2_0
section Prof_pk1_18_18_0_0
def pk1_18_18_0_0 : Profile := ⟨HS95, ML217, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk1_18_18_0_0_seedTab (i : ℕ) : Mass := ML218.getD i (fun _ => 0)
private theorem pk1_18_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_0_0.cutWeight 0) i k = pk1_18_18_0_0_seedTab i k := running_eq_table_fast 25 (pk1_18_18_0_0.cutWeight 0) pk1_18_18_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_18_0_0_seedLimit_eq : pk1_18_18_0_0.seedLimit = 1727499350 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_0_0.cutWeight 0) pk1_18_18_0_0.history pk1_18_18_0_0_seedTab pk1_18_18_0_0_seedRun]; decide +kernel
private def pk1_18_18_0_0_pointTab (i : ℕ) : Mass := ML219.getD i (fun _ => 0)
private theorem pk1_18_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_0_0.cutWeight 2) i k = pk1_18_18_0_0_pointTab i k := running_eq_table_fast 25 (pk1_18_18_0_0.cutWeight 2) pk1_18_18_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_18_0_0_pointLimit_eq : pk1_18_18_0_0.pointLimit = 1065744162232 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_0_0.cutWeight 2) (fun _ => pk1_18_18_0_0.initialMass) pk1_18_18_0_0_pointTab pk1_18_18_0_0_pointRun]; decide +kernel
theorem pk1_18_18_0_0_valid : pk1_18_18_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_18_18_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_18_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_18_18_0_0
section Prof_pk1_18_18_18_0
def pk1_18_18_18_0 : Profile := ⟨HS280, ML546, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk1_18_18_18_0_seedTab (i : ℕ) : Mass := ML68.getD i (fun _ => 0)
private theorem pk1_18_18_18_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_18_0.cutWeight 0) i k = pk1_18_18_18_0_seedTab i k := running_eq_table_fast 25 (pk1_18_18_18_0.cutWeight 0) pk1_18_18_18_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_18_18_0_seedLimit_eq : pk1_18_18_18_0.seedLimit = 1567783923 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_18_0.cutWeight 0) pk1_18_18_18_0.history pk1_18_18_18_0_seedTab pk1_18_18_18_0_seedRun]; decide +kernel
private def pk1_18_18_18_0_pointTab (i : ℕ) : Mass := ML69.getD i (fun _ => 0)
private theorem pk1_18_18_18_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_18_0.cutWeight 2) i k = pk1_18_18_18_0_pointTab i k := running_eq_table_fast 25 (pk1_18_18_18_0.cutWeight 2) pk1_18_18_18_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_18_18_0_pointLimit_eq : pk1_18_18_18_0.pointLimit = 997238783472 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_18_0.cutWeight 2) (fun _ => pk1_18_18_18_0.initialMass) pk1_18_18_18_0_pointTab pk1_18_18_18_0_pointRun]; decide +kernel
theorem pk1_18_18_18_0_valid : pk1_18_18_18_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_18_18_18_0 W14 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_18_18_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_18_18_18_0
section Prof_pk1_18_18_2_0
def pk1_18_18_2_0 : Profile := ⟨HS96, ML220, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk1_18_18_2_0_seedTab (i : ℕ) : Mass := ML221.getD i (fun _ => 0)
private theorem pk1_18_18_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_2_0.cutWeight 0) i k = pk1_18_18_2_0_seedTab i k := running_eq_table_fast 25 (pk1_18_18_2_0.cutWeight 0) pk1_18_18_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_18_2_0_seedLimit_eq : pk1_18_18_2_0.seedLimit = 1571809042 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_2_0.cutWeight 0) pk1_18_18_2_0.history pk1_18_18_2_0_seedTab pk1_18_18_2_0_seedRun]; decide +kernel
private def pk1_18_18_2_0_pointTab (i : ℕ) : Mass := ML222.getD i (fun _ => 0)
private theorem pk1_18_18_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_2_0.cutWeight 2) i k = pk1_18_18_2_0_pointTab i k := running_eq_table_fast 25 (pk1_18_18_2_0.cutWeight 2) pk1_18_18_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_18_2_0_pointLimit_eq : pk1_18_18_2_0.pointLimit = 997238783472 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_2_0.cutWeight 2) (fun _ => pk1_18_18_2_0.initialMass) pk1_18_18_2_0_pointTab pk1_18_18_2_0_pointRun]; decide +kernel
theorem pk1_18_18_2_0_valid : pk1_18_18_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_18_18_2_0 W14 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_18_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_18_18_2_0
section Prof_pk1_18_2_0_0
def pk1_18_2_0_0 : Profile := ⟨HS281, ML547, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def pk1_18_2_0_0_seedTab (i : ℕ) : Mass := ML548.getD i (fun _ => 0)
private theorem pk1_18_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_2_0_0.cutWeight 0) i k = pk1_18_2_0_0_seedTab i k := running_eq_table_fast 25 (pk1_18_2_0_0.cutWeight 0) pk1_18_2_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_2_0_0_seedLimit_eq : pk1_18_2_0_0.seedLimit = 1741826169 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_2_0_0.cutWeight 0) pk1_18_2_0_0.history pk1_18_2_0_0_seedTab pk1_18_2_0_0_seedRun]; decide +kernel
private def pk1_18_2_0_0_pointTab (i : ℕ) : Mass := ML549.getD i (fun _ => 0)
private theorem pk1_18_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_2_0_0.cutWeight 2) i k = pk1_18_2_0_0_pointTab i k := running_eq_table_fast 25 (pk1_18_2_0_0.cutWeight 2) pk1_18_2_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_2_0_0_pointLimit_eq : pk1_18_2_0_0.pointLimit = 1065744162232 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_2_0_0.cutWeight 2) (fun _ => pk1_18_2_0_0.initialMass) pk1_18_2_0_0_pointTab pk1_18_2_0_0_pointRun]; decide +kernel
theorem pk1_18_2_0_0_valid : pk1_18_2_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_18_2_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_18_2_0_0
section Prof_pk1_18_2_2_0
def pk1_18_2_2_0 : Profile := ⟨HS97, ML223, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def pk1_18_2_2_0_seedTab (i : ℕ) : Mass := ML224.getD i (fun _ => 0)
private theorem pk1_18_2_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_2_2_0.cutWeight 0) i k = pk1_18_2_2_0_seedTab i k := running_eq_table_fast 25 (pk1_18_2_2_0.cutWeight 0) pk1_18_2_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_2_2_0_seedLimit_eq : pk1_18_2_2_0.seedLimit = 1586135861 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_2_2_0.cutWeight 0) pk1_18_2_2_0.history pk1_18_2_2_0_seedTab pk1_18_2_2_0_seedRun]; decide +kernel
private def pk1_18_2_2_0_pointTab (i : ℕ) : Mass := ML225.getD i (fun _ => 0)
private theorem pk1_18_2_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_2_2_0.cutWeight 2) i k = pk1_18_2_2_0_pointTab i k := running_eq_table_fast 25 (pk1_18_2_2_0.cutWeight 2) pk1_18_2_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_2_2_0_pointLimit_eq : pk1_18_2_2_0.pointLimit = 997238783472 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_2_2_0.cutWeight 2) (fun _ => pk1_18_2_2_0.initialMass) pk1_18_2_2_0_pointTab pk1_18_2_2_0_pointRun]; decide +kernel
theorem pk1_18_2_2_0_valid : pk1_18_2_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_18_2_2_0 W14 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_2_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_18_2_2_0
section Prof_pk1_22_18_0_0
def pk1_22_18_0_0 : Profile := ⟨HS282, ML550, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk1_22_18_0_0_seedTab (i : ℕ) : Mass := ML551.getD i (fun _ => 0)
private theorem pk1_22_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_22_18_0_0.cutWeight 0) i k = pk1_22_18_0_0_seedTab i k := running_eq_table_fast 25 (pk1_22_18_0_0.cutWeight 0) pk1_22_18_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_22_18_0_0_seedLimit_eq : pk1_22_18_0_0.seedLimit = 1671502318 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_22_18_0_0.cutWeight 0) pk1_22_18_0_0.history pk1_22_18_0_0_seedTab pk1_22_18_0_0_seedRun]; decide +kernel
private def pk1_22_18_0_0_pointTab (i : ℕ) : Mass := ML552.getD i (fun _ => 0)
private theorem pk1_22_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_22_18_0_0.cutWeight 2) i k = pk1_22_18_0_0_pointTab i k := running_eq_table_fast 25 (pk1_22_18_0_0.cutWeight 2) pk1_22_18_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_22_18_0_0_pointLimit_eq : pk1_22_18_0_0.pointLimit = 1065744162232 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_22_18_0_0.cutWeight 2) (fun _ => pk1_22_18_0_0.initialMass) pk1_22_18_0_0_pointTab pk1_22_18_0_0_pointRun]; decide +kernel
theorem pk1_22_18_0_0_valid : pk1_22_18_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_22_18_0_0 W15 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_22_18_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_22_18_0_0
section Prof_pk1_22_22_4_0
def pk1_22_22_4_0 : Profile := ⟨HS98, ML226, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk1_22_22_4_0_seedTab (i : ℕ) : Mass := ML227.getD i (fun _ => 0)
private theorem pk1_22_22_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_22_22_4_0.cutWeight 0) i k = pk1_22_22_4_0_seedTab i k := running_eq_table_fast 25 (pk1_22_22_4_0.cutWeight 0) pk1_22_22_4_0_seedTab (by decide) (by decide +kernel)
theorem pk1_22_22_4_0_seedLimit_eq : pk1_22_22_4_0.seedLimit = 1633003738 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_22_22_4_0.cutWeight 0) pk1_22_22_4_0.history pk1_22_22_4_0_seedTab pk1_22_22_4_0_seedRun]; decide +kernel
private def pk1_22_22_4_0_pointTab (i : ℕ) : Mass := ML228.getD i (fun _ => 0)
private theorem pk1_22_22_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_22_22_4_0.cutWeight 2) i k = pk1_22_22_4_0_pointTab i k := running_eq_table_fast 25 (pk1_22_22_4_0.cutWeight 2) pk1_22_22_4_0_pointTab (by decide) (by decide +kernel)
theorem pk1_22_22_4_0_pointLimit_eq : pk1_22_22_4_0.pointLimit = 1065744162232 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_22_22_4_0.cutWeight 2) (fun _ => pk1_22_22_4_0.initialMass) pk1_22_22_4_0_pointTab pk1_22_22_4_0_pointRun]; decide +kernel
theorem pk1_22_22_4_0_valid : pk1_22_22_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_22_22_4_0 W16 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_22_22_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_22_22_4_0
section Prof_pk1_26_10_0_0
def pk1_26_10_0_0 : Profile := ⟨HS283, ML553, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def pk1_26_10_0_0_seedTab (i : ℕ) : Mass := ML101.getD i (fun _ => 0)
private theorem pk1_26_10_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_0_0.cutWeight 0) i k = pk1_26_10_0_0_seedTab i k := running_eq_table_fast 25 (pk1_26_10_0_0.cutWeight 0) pk1_26_10_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_10_0_0_seedLimit_eq : pk1_26_10_0_0.seedLimit = 1653027211 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_0_0.cutWeight 0) pk1_26_10_0_0.history pk1_26_10_0_0_seedTab pk1_26_10_0_0_seedRun]; decide +kernel
private def pk1_26_10_0_0_pointTab (i : ℕ) : Mass := ML102.getD i (fun _ => 0)
private theorem pk1_26_10_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_0_0.cutWeight 2) i k = pk1_26_10_0_0_pointTab i k := running_eq_table_fast 25 (pk1_26_10_0_0.cutWeight 2) pk1_26_10_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_10_0_0_pointLimit_eq : pk1_26_10_0_0.pointLimit = 1065744162232 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_0_0.cutWeight 2) (fun _ => pk1_26_10_0_0.initialMass) pk1_26_10_0_0_pointTab pk1_26_10_0_0_pointRun]; decide +kernel
theorem pk1_26_10_0_0_valid : pk1_26_10_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_10_0_0 W5 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_10_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_10_0_0
section Prof_pk1_26_10_2_0
def pk1_26_10_2_0 : Profile := ⟨HS99, ML229, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def pk1_26_10_2_0_seedTab (i : ℕ) : Mass := ML230.getD i (fun _ => 0)
private theorem pk1_26_10_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_2_0.cutWeight 0) i k = pk1_26_10_2_0_seedTab i k := running_eq_table_fast 25 (pk1_26_10_2_0.cutWeight 0) pk1_26_10_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_10_2_0_seedLimit_eq : pk1_26_10_2_0.seedLimit = 1499279767 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_2_0.cutWeight 0) pk1_26_10_2_0.history pk1_26_10_2_0_seedTab pk1_26_10_2_0_seedRun]; decide +kernel
private def pk1_26_10_2_0_pointTab (i : ℕ) : Mass := ML231.getD i (fun _ => 0)
private theorem pk1_26_10_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_2_0.cutWeight 2) i k = pk1_26_10_2_0_pointTab i k := running_eq_table_fast 25 (pk1_26_10_2_0.cutWeight 2) pk1_26_10_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_10_2_0_pointLimit_eq : pk1_26_10_2_0.pointLimit = 997238783472 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_2_0.cutWeight 2) (fun _ => pk1_26_10_2_0.initialMass) pk1_26_10_2_0_pointTab pk1_26_10_2_0_pointRun]; decide +kernel
theorem pk1_26_10_2_0_valid : pk1_26_10_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_10_2_0 W5 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_10_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_10_2_0
section Prof_pk1_26_10_8_0
def pk1_26_10_8_0 : Profile := ⟨HS284, ML554, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def pk1_26_10_8_0_seedTab (i : ℕ) : Mass := ML101.getD i (fun _ => 0)
private theorem pk1_26_10_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_8_0.cutWeight 0) i k = pk1_26_10_8_0_seedTab i k := running_eq_table_fast 25 (pk1_26_10_8_0.cutWeight 0) pk1_26_10_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_10_8_0_seedLimit_eq : pk1_26_10_8_0.seedLimit = 1634729428 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_8_0.cutWeight 0) pk1_26_10_8_0.history pk1_26_10_8_0_seedTab pk1_26_10_8_0_seedRun]; decide +kernel
private def pk1_26_10_8_0_pointTab (i : ℕ) : Mass := ML102.getD i (fun _ => 0)
private theorem pk1_26_10_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_8_0.cutWeight 2) i k = pk1_26_10_8_0_pointTab i k := running_eq_table_fast 25 (pk1_26_10_8_0.cutWeight 2) pk1_26_10_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_10_8_0_pointLimit_eq : pk1_26_10_8_0.pointLimit = 1065744162232 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_8_0.cutWeight 2) (fun _ => pk1_26_10_8_0.initialMass) pk1_26_10_8_0_pointTab pk1_26_10_8_0_pointRun]; decide +kernel
theorem pk1_26_10_8_0_valid : pk1_26_10_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_10_8_0 W22 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_10_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_10_8_0
section Prof_pk1_26_18_0_0
def pk1_26_18_0_0 : Profile := ⟨HS100, ML232, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk1_26_18_0_0_seedTab (i : ℕ) : Mass := ML233.getD i (fun _ => 0)
private theorem pk1_26_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_0_0.cutWeight 0) i k = pk1_26_18_0_0_seedTab i k := running_eq_table_fast 25 (pk1_26_18_0_0.cutWeight 0) pk1_26_18_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_18_0_0_seedLimit_eq : pk1_26_18_0_0.seedLimit = 1653896132 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_0_0.cutWeight 0) pk1_26_18_0_0.history pk1_26_18_0_0_seedTab pk1_26_18_0_0_seedRun]; decide +kernel
private def pk1_26_18_0_0_pointTab (i : ℕ) : Mass := ML234.getD i (fun _ => 0)
private theorem pk1_26_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_0_0.cutWeight 2) i k = pk1_26_18_0_0_pointTab i k := running_eq_table_fast 25 (pk1_26_18_0_0.cutWeight 2) pk1_26_18_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_18_0_0_pointLimit_eq : pk1_26_18_0_0.pointLimit = 1065744162232 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_0_0.cutWeight 2) (fun _ => pk1_26_18_0_0.initialMass) pk1_26_18_0_0_pointTab pk1_26_18_0_0_pointRun]; decide +kernel
theorem pk1_26_18_0_0_valid : pk1_26_18_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_18_0_0 W13 (by decide +kernel)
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

private def quote90 (z x y q t a b c d f n : Nat) (v w : List (Nat × Nat)) : Ticket :=
  ⟨z,x,y,q,t,a,b,c,d,f,n,v.map Prod.fst,v.map Prod.snd,w.map Prod.fst,w.map Prod.snd⟩
private def vx0:Vec:=![0,0,0,0]
private def vx1:Vec:=![5000000000000,1490000000000,0,0]
private def vx2:Vec:=![442130108072,67124425878,253948307,441017534]
private def vx3:Vec:=![2094334871261,131217734240,15954822349,562667710]
private def vx4:Vec:=![480712447738,64517778514,694634682,393372705]
private def vx5:Vec:=![247967995399,46540120715,176260917,450245449]
private def vx6:Vec:=![253123918350,46203477226,253944537,441017534]
private def vx7:Vec:=![597245532740,84294032014,253951401,441017534]
private def vx8:Vec:=![2094334871261,131217741005,15954822350,562668941]
private def vx9:Vec:=![1415603838091,104247132984,16169002531,534984794]
private def vx10:Vec:=![1415603831336,104247135288,16169002530,534984841]
private def vx11:Vec:=![1415603838715,104247176493,16169002530,534984794]
private def vx12:Vec:=![1415604036873,104247140560,16169001969,534984929]
private def vx13:Vec:=![1415604036874,104247169165,16169001968,534984794]
private def vx14:Vec:=![1415604036873,104247153202,16169001968,534984794]
private def vx15:Vec:=![22856032845581,0,0,0]
private def vx16:Vec:=![1415604036873,104247266786,16169001792,534984929]
private def vx17:Vec:=![1415603838091,104247341571,16169001975,534984794]
private def vx18:Vec:=![1415603877289,104247176493,16169002530,534984794]
private def vx19:Vec:=![22461283544191,0,0,0]
private def vx20:Vec:=![22909134300221,0,0,0]
private def vx21:Vec:=![935473581459,110172410125,694643326,393372705]
private def vx22:Vec:=![2094334839955,131217734240,15954821643,562667710]
private def vx23:Vec:=![2094334839955,131217734240,15954821628,562667710]
private def vx24:Vec:=![1415604036874,104247132984,16169001968,534984794]
private def vx25:Vec:=![1415604036872,104247223867,16169001792,534984794]
private def vx26:Vec:=![1415604036873,104247189801,16169001792,534984794]
private def rt0:Nat×Nat:=(170456489,1530393)
private def rt1:Nat×Nat:=(202924386,1261313)
private def rt2:Nat×Nat:=(146945252,1799051)
private def rt3:Nat×Nat:=(250671290,991514)
private def rt4:Nat×Nat:=(129133709,2067441)
private def rt5:Nat×Nat:=(90837000,3005528)
private def rt6:Nat×Nat:=(115173309,2335649)
private def rt7:Nat×Nat:=(86442744,3161050)
private def rt8:Nat×Nat:=(103936890,2603729)
private def rt9:Nat×Nat:=(327800896,720331)
private def rt10:Nat×Nat:=(94698056,2871715)
private def rt11:Nat×Nat:=(50134267,5549324)
private def rt12:Nat×Nat:=(86967603,3139630)
private def rt13:Nat×Nat:=(66755472,4136398)
private def rt14:Nat×Nat:=(120100814,2240982)
private def rt15:Nat×Nat:=(105315254,2570844)
private def rt16:Nat×Nat:=(109176096,2478732)
private def rt17:Nat×Nat:=(98645368,2757218)
private def rt18:Nat×Nat:=(121068532,2222390)
private def rt19:Nat×Nat:=(81751163,3352513)
private def rt20:Nat×Nat:=(108498910,2494888)
private def rt21:Nat×Nat:=(101301026,2680186)
private def rt22:Nat×Nat:=(93839122,2901483)
private def rt23:Nat×Nat:=(96525742,2818701)
private def rt24:Nat×Nat:=(52610033,5281656)
private def rt25:Nat×Nat:=(80009040,3426238)
private def rt26:Nat×Nat:=(65593669,4208757)
private def rt27:Nat×Nat:=(90896220,3003476)
private def rt28:Nat×Nat:=(94204032,2888837)
private def rt29:Nat×Nat:=(103257412,2623439)
private def rt30:Nat×Nat:=(113434046,2377145)
private def rt31:Nat×Nat:=(109822942,2463299)
private def rt32:Nat×Nat:=(75789804,3626504)
private def rt33:Nat×Nat:=(73117973,3765088)
private def rt34:Nat×Nat:=(101423537,2676633)
private def rt35:Nat×Nat:=(102996889,2630995)
private def rt36:Nat×Nat:=(117258672,2295585)
private def rt37:Nat×Nat:=(88770834,3077136)
private def rt38:Nat×Nat:=(79992328,3427031)
private def rt39:Nat×Nat:=(96885000,2808280)
private def rt40:Nat×Nat:=(112971090,2388190)
private def rt41:Nat×Nat:=(88522918,3085728)
private def rt42:Nat×Nat:=(78265570,3508992)
private def rt43:Nat×Nat:=(68051531,4055676)
private def rt44:Nat×Nat:=(101423539,2676633)
private def rt45:Nat×Nat:=(92950799,2932270)
private def rt46:Nat×Nat:=(74761624,3675307)
private def rt47:Nat×Nat:=(80493919,3403821)
private def rt48:Nat×Nat:=(163323189,1611904)
private def rt49:Nat×Nat:=(70519449,3907026)
private def rt50:Nat×Nat:=(136775965,1952285)
private def rt51:Nat×Nat:=(59981979,4619198)
private def rt52:Nat×Nat:=(49697842,5601166)
private def rt53:Nat×Nat:=(79697742,3441014)
private def rt54:Nat×Nat:=(67906497,4064709)
private def rt55:Nat×Nat:=(133744260,1997968)
private def rt56:Nat×Nat:=(138157166,1931473)
private def rt57:Nat×Nat:=(116378380,2312497)
private def rt58:Nat×Nat:=(145001048,1828347)
private def rt59:Nat×Nat:=(138307928,1929201)
private def rt60:Nat×Nat:=(108294469,2499766)
private def rt61:Nat×Nat:=(127394546,2100854)
private def rt62:Nat×Nat:=(80134167,3420299)
private def rt63:Nat×Nat:=(68342922,4037528)
private def rt64:Nat×Nat:=(92856530,2935537)
private def rt65:Nat×Nat:=(104586074,2588241)
private def rt66:Nat×Nat:=(101422728,2676656)
private def rt67:Nat×Nat:=(93978039,2896669)
private def rt68:Nat×Nat:=(95548716,2847041)
private def rt69:Nat×Nat:=(96648960,2815126)
private def rt70:Nat×Nat:=(91914032,2968201)
private def rt71:Nat×Nat:=(134643798,1984413)
private def rt72:Nat×Nat:=(89290921,3059111)
private def rt73:Nat×Nat:=(85595598,3195622)
private def rt74:Nat×Nat:=(100473998,2704176)
private def rt75:Nat×Nat:=(96664100,2814687)
private def rt76:Nat×Nat:=(75040872,3662053)
private def rt77:Nat×Nat:=(64830953,4262213)
private def rt78:Nat×Nat:=(69234522,3981997)
private def rt79:Nat×Nat:=(138664422,1923829)
private def rt80:Nat×Nat:=(147800298,1789281)
private def rt81:Nat×Nat:=(105776182,2559847)
private def rt82:Nat×Nat:=(141832325,1876094)
private def rt83:Nat×Nat:=(65768133,4197891)
private def rt84:Nat×Nat:=(90120330,3030366)
private def rt85:Nat×Nat:=(103762544,2608786)
private def rt86:Nat×Nat:=(73040721,3769307)
private def rt87:Nat×Nat:=(83403941,3285063)
private def rt88:Nat×Nat:=(147800369,1789280)
private def rt89:Nat×Nat:=(101309885,2679929)
private def rt90:Nat×Nat:=(156661224,1688029)
private def rt91:Nat×Nat:=(136583869,1955180)
private def rt92:Nat×Nat:=(89778972,3042196)
private def rt93:Nat×Nat:=(121714557,2209978)
private def rt94:Nat×Nat:=(132277904,2020063)
private def rt95:Nat×Nat:=(102315042,2650773)
private def rt96:Nat×Nat:=(100180803,2712680)
private def rt97:Nat×Nat:=(104617815,2587484)
private def rt98:Nat×Nat:=(104634878,2587077)
private def rt99:Nat×Nat:=(115914307,2321413)
private def rt100:Nat×Nat:=(104797335,2583201)
private def rt101:Nat×Nat:=(106633746,2539387)
private def rt102:Nat×Nat:=(106453240,2543694)
private def rt103:Nat×Nat:=(106500395,2542569)
private def rt104:Nat×Nat:=(139033799,1918263)
private def rt105:Nat×Nat:=(161159753,1636625)
private def rt106:Nat×Nat:=(143589300,1849620)
private def rt107:Nat×Nat:=(143331600,1853503)
private def rt108:Nat×Nat:=(148218819,1784498)
private def rt109:Nat×Nat:=(68293373,4040614)
private def rt110:Nat×Nat:=(65995342,4183740)
private def rt111:Nat×Nat:=(73497255,3744370)
private def rt112:Nat×Nat:=(74272433,3702028)
private def rt113:Nat×Nat:=(110386494,2449854)
private def rt114:Nat×Nat:=(69392415,3972163)
private def rt115:Nat×Nat:=(167462783,1564601)
private def rt116:Nat×Nat:=(140449490,1896931)
private def rt117:Nat×Nat:=(142133963,1871549)
private def rt118:Nat×Nat:=(74063528,3713439)
private def rt119:Nat×Nat:=(119354663,2255317)
private def rt120:Nat×Nat:=(138424631,1927442)
private def rt121:Nat×Nat:=(139046737,1918068)
private def rt122:Nat×Nat:=(144544897,1835220)
private def rt123:Nat×Nat:=(62418011,4432191)
private def rt124:Nat×Nat:=(148218748,1784499)
private def rt125:Nat×Nat:=(144623477,1834036)
private def rt126:Nat×Nat:=(76959582,3570981)
private def rt127:Nat×Nat:=(80404011,3407490)
private def rt128:Nat×Nat:=(66833940,4131511)
private def rt129:Nat×Nat:=(194497841,1331149)
private def rt130:Nat×Nat:=(142984731,1858729)
private def rt131:Nat×Nat:=(100714904,2697188)
private def rt132:Nat×Nat:=(94169884,2890020)
private def rt133:Nat×Nat:=(90246791,3025983)
private def rt134:Nat×Nat:=(143589371,1849618)
private def rt135:Nat×Nat:=(71870486,3833229)
private def rt136:Nat×Nat:=(136574681,1955318)
private def rt137:Nat×Nat:=(137989262,1934003)
private def rt138:Nat×Nat:=(132260432,2020326)
private def rt139:Nat×Nat:=(107317082,2523084)
private def rt140:Nat×Nat:=(138067842,1932819)
private def rt141:Nat×Nat:=(137372545,1943296)
private def rt142:Nat×Nat:=(78455768,3499964)
private def rt143:Nat×Nat:=(75661076,3632614)
private def rt144:Nat×Nat:=(83138184,3295909)
private def rt145:Nat×Nat:=(77554639,3542736)
private def rt146:Nat×Nat:=(74789508,3673984)
private def rt147:Nat×Nat:=(80346969,3410198)
private def rt148:Nat×Nat:=(81733803,3353222)
private def rt149:Nat×Nat:=(103829844,2606834)
private def rt150:Nat×Nat:=(113092662,2385290)
private def rt151:Nat×Nat:=(123432058,2176981)
private def rt152:Nat×Nat:=(127250782,2103616)
private def rt153:Nat×Nat:=(145734218,1817299)
private def rt154:Nat×Nat:=(94597081,2875215)
private def rt155:Nat×Nat:=(140393231,1897779)
private def rt156:Nat×Nat:=(111047341,2434087)
private def rt157:Nat×Nat:=(46443320,6003833)
private def rt158:Nat×Nat:=(59295830,4673478)
private def rt159:Nat×Nat:=(147937160,1787717)
private def rt160:Nat×Nat:=(147937230,1787716)
private def rt161:Nat×Nat:=(95293745,2854436)
private def rt162:Nat×Nat:=(95864468,2837882)
private def rt163:Nat×Nat:=(98084164,2773496)
private def rt164:Nat×Nat:=(96256328,2826515)
private def rt165:Nat×Nat:=(88430340,3088936)
private def rt166:Nat×Nat:=(85120408,3215014)
private def rt167:Nat×Nat:=(92001646,2965165)
private def rt168:Nat×Nat:=(92028108,2964248)
private def rt169:Nat×Nat:=(97438215,2792233)
private def rt170:Nat×Nat:=(107228791,2525191)
private def rt171:Nat×Nat:=(92280058,2955516)
private def rt172:Nat×Nat:=(91494583,2982738)
private def rt173:Nat×Nat:=(94921287,2865240)
private def rt174:Nat×Nat:=(99532934,2731473)
private def rt175:Nat×Nat:=(100099786,2715030)
private def rt176:Nat×Nat:=(84911832,3223526)
private def rt177:Nat×Nat:=(92848151,2935828)
private def rt178:Nat×Nat:=(89688526,3045331)
private def rt179:Nat×Nat:=(97708668,2784388)
private def rt180:Nat×Nat:=(98194543,2770295)
private def rt181:Nat×Nat:=(100011869,2717580)
private def rt182:Nat×Nat:=(113145126,2384038)
private def rt183:Nat×Nat:=(98534894,2760422)
private def rt184:Nat×Nat:=(102410056,2648017)
private def rt185:Nat×Nat:=(99152466,2742509)
private def rt186:Nat×Nat:=(106088879,2552387)
private def rt187:Nat×Nat:=(85379205,3204453)
private def rt188:Nat×Nat:=(54508736,5095690)
private def rt189:Nat×Nat:=(140859512,1890753)
private def rt190:Nat×Nat:=(140859583,1890752)
private def rt191:Nat×Nat:=(80166875,3418746)
private def rt192:Nat×Nat:=(104906210,2580603)
private def rt193:Nat×Nat:=(102749155,2638181)
private def rt194:Nat×Nat:=(109248871,2476995)
private def rt195:Nat×Nat:=(109623889,2468048)
private def rt196:Nat×Nat:=(111026573,2434583)
private def rt197:Nat×Nat:=(121162192,2220590)
private def rt198:Nat×Nat:=(109886586,2461781)
private def rt199:Nat×Nat:=(112877590,2390421)
private def rt200:Nat×Nat:=(110363252,2450408)
private def rt201:Nat×Nat:=(115717053,2325203)
private def rt202:Nat×Nat:=(104060771,2600774)
private def rt203:Nat×Nat:=(107235204,2525038)
private def rt204:Nat×Nat:=(49505743,5623985)
private def rt205:Nat×Nat:=(81182734,3375711)
private def rt206:Nat×Nat:=(136230135,1960510)
private def rt207:Nat×Nat:=(119866620,2245481)
private def rt208:Nat×Nat:=(118057871,2280231)
private def rt209:Nat×Nat:=(74079527,3712565)
private def rt210:Nat×Nat:=(78008423,3521197)
private def rt211:Nat×Nat:=(74763103,3675237)
private def rt212:Nat×Nat:=(74448482,3692412)
private def rt213:Nat×Nat:=(71781496,3838089)
private def rt214:Nat×Nat:=(78904127,3478683)
private def rt215:Nat×Nat:=(137710599,1938202)
private def rt216:Nat×Nat:=(124331845,2159695)
private def rt217:Nat×Nat:=(124321923,2159885)
private def rt218:Nat×Nat:=(136230064,1960511)
private def rt219:Nat×Nat:=(113548435,2374416)
private def rt220:Nat×Nat:=(140393160,1897780)
private def rt221:Nat×Nat:=(122925039,2186722)
private def rt222:Nat×Nat:=(109546285,2469900)
private def rt223:Nat×Nat:=(117655155,2287968)
private def rt224:Nat×Nat:=(109536363,2470136)
private def rt225:Nat×Nat:=(104776546,2583697)
private def rt226:Nat×Nat:=(102689037,2639925)
private def rt227:Nat×Nat:=(95904022,2836734)
private def rt228:Nat×Nat:=(97099182,2802067)
private def rt229:Nat×Nat:=(166480984,1575820)
private def rt230:Nat×Nat:=(147564445,1791976)
private def rt231:Nat×Nat:=(120462860,2234026)
private def rt232:Nat×Nat:=(116494680,2310263)
private def rt233:Nat×Nat:=(132755461,2012867)
private def rt234:Nat×Nat:=(97410592,2793034)
private def rt235:Nat×Nat:=(150242275,1761377)
private def rt236:Nat×Nat:=(90926529,3002425)
private def rt237:Nat×Nat:=(143780979,1846731)
private def rt238:Nat×Nat:=(81142838,3377339)
private def rt239:Nat×Nat:=(98097381,2773113)
private def rt240:Nat×Nat:=(81666870,3355953)
private def rt241:Nat×Nat:=(93369498,2917759)
private def rt242:Nat×Nat:=(99965821,2718916)
private def rt243:Nat×Nat:=(149127317,1774117)
private def rt244:Nat×Nat:=(149127388,1774116)
private def rt245:Nat×Nat:=(53031188,5240407)
private def rt246:Nat×Nat:=(82272379,3331242)
private def rt247:Nat×Nat:=(72291641,3810224)
private def rt248:Nat×Nat:=(99787078,2724101)
private def rt249:Nat×Nat:=(94010764,2895535)
private def rt250:Nat×Nat:=(153464873,1724553)
private def rt251:Nat×Nat:=(108244197,2500965)
private def rt252:Nat×Nat:=(54178960,5127989)
private def rt253:Nat×Nat:=(93887759,2899798)
private def rt254:Nat×Nat:=(95429048,2850512)
private def rt255:Nat×Nat:=(70897148,3886395)
private def rt256:Nat×Nat:=(96487303,2819816)
private def rt257:Nat×Nat:=(74780903,3674392)
private def rt258:Nat×Nat:=(69505383,3965127)
private def rt259:Nat×Nat:=(80738590,3393836)
private def rt260:Nat×Nat:=(123702024,2171795)
private def rt261:Nat×Nat:=(125370883,2139733)
private def rt262:Nat×Nat:=(91673246,2976546)
private def rt263:Nat×Nat:=(92685131,2941477)
private def rt264:Nat×Nat:=(93848662,2901153)
private def rt265:Nat×Nat:=(96544477,2818157)
private def rt266:Nat×Nat:=(143881801,1845212)
private def rt267:Nat×Nat:=(95422148,2850712)
private def rt268:Nat×Nat:=(96478215,2820079)
private def rt269:Nat×Nat:=(140909150,1890005)
private def rt270:Nat×Nat:=(140909221,1890004)
private def rt271:Nat×Nat:=(92749576,2939244)
private def rt272:Nat×Nat:=(92815013,2936976)
private def rt273:Nat×Nat:=(99102850,2743948)
private def rt274:Nat×Nat:=(75765607,3627653)
private def rt275:Nat×Nat:=(75386877,3645629)
private def rt276:Nat×Nat:=(92607754,2944159)
private def rt277:Nat×Nat:=(93750640,2904550)
private def rt278:Nat×Nat:=(196332912,1315940)
private def rt279:Nat×Nat:=(145736590,1817264)
private def rt280:Nat×Nat:=(206069991,1243538)
private def rt281:Nat×Nat:=(134744782,1982891)
private def rt282:Nat×Nat:=(163323151,1611904)
private def rt283:Nat×Nat:=(135210784,1975870)
private def rt284:Nat×Nat:=(122245371,2199780)
private def rt285:Nat×Nat:=(90140497,3029667)
private def rt286:Nat×Nat:=(120025088,2242436)
private def rt287:Nat×Nat:=(78512660,3497264)
private def rt288:Nat×Nat:=(174171536,1499604)
private def rt289:Nat×Nat:=(142330730,1868584)
private def rt290:Nat×Nat:=(143119346,1856701)
private def rt291:Nat×Nat:=(119889356,2245044)
private def rt292:Nat×Nat:=(142468393,1866510)
private def rt293:Nat×Nat:=(143213526,1855282)
private def rt294:Nat×Nat:=(144618621,1834109)
private def rt295:Nat×Nat:=(66703463,4139637)
private def rt296:Nat×Nat:=(142647101,1863817)
private def rt297:Nat×Nat:=(134598454,1985096)
private def rt298:Nat×Nat:=(64221906,4305117)
private def rt299:Nat×Nat:=(139157801,1916395)
private def rt300:Nat×Nat:=(153905019,1719523)
private def rt301:Nat×Nat:=(75548831,3637942)
private def rt302:Nat×Nat:=(94164081,2890221)
private def rt303:Nat×Nat:=(46960184,5936659)
private def rt304:Nat×Nat:=(58353357,4748239)
private def rt305:Nat×Nat:=(53875352,5157726)
private def rt306:Nat×Nat:=(62709666,4411646)
private def rt307:Nat×Nat:=(63184975,4378163)
private def rt308:Nat×Nat:=(63220776,4375641)
private def rt309:Nat×Nat:=(64955581,4253434)
private def rt310:Nat×Nat:=(63561640,4351629)
private def rt311:Nat×Nat:=(67134957,4112763)
private def rt312:Nat×Nat:=(60146755,4606162)
private def rt313:Nat×Nat:=(98632557,2757589)
private def rt314:Nat×Nat:=(92904860,2933862)
private def rt315:Nat×Nat:=(96737015,2812572)
private def rt316:Nat×Nat:=(135003124,1978999)
private def rt317:Nat×Nat:=(142337827,1868477)
private def rt318:Nat×Nat:=(143124202,1856628)
private def rt319:Nat×Nat:=(142222968,1870208)
private def rt320:Nat×Nat:=(143045622,1857812)
private def rt321:Nat×Nat:=(119646707,2249706)
private def rt322:Nat×Nat:=(133498835,2001666)
private def rt323:Nat×Nat:=(115825754,2323114)
private def rt324:Nat×Nat:=(134528939,1986144)
private def rt325:Nat×Nat:=(138585842,1925013)
private def rt326:Nat×Nat:=(117056486,2299469)
private def rt327:Nat×Nat:=(99236670,2740066)
private def rt328:Nat×Nat:=(94271945,2886483)
private def rt329:Nat×Nat:=(112827763,2391610)
private def rt330:Nat×Nat:=(115343122,2332387)
private def rt331:Nat×Nat:=(165037024,1592320)
private def rt332:Nat×Nat:=(240532714,1048803)
private def rt333:Nat×Nat:=(160726045,1641581)
private def rt334:Nat×Nat:=(141136486,1886579)
private def rt335:Nat×Nat:=(56224555,4936159)
private def rt336:Nat×Nat:=(64645855,4275252)
private def rt337:Nat×Nat:=(61335923,4512089)
private def rt338:Nat×Nat:=(66539250,4149865)
private def rt339:Nat×Nat:=(67988344,4059612)
private def rt340:Nat×Nat:=(67790902,4071909)
private def rt341:Nat×Nat:=(67534021,4087908)
private def rt342:Nat×Nat:=(67735667,4075349)
private def rt343:Nat×Nat:=(69648418,3956218)
private def rt344:Nat×Nat:=(73776555,3729114)
private def rt345:Nat×Nat:=(82401548,3325971)
private def rt346:Nat×Nat:=(68786273,4009915)
private def rt347:Nat×Nat:=(71188520,3870479)
private def rt348:Nat×Nat:=(70990334,3881305)
private def rt349:Nat×Nat:=(67628474,4082025)
private def rt350:Nat×Nat:=(69618045,3958110)
private def rt351:Nat×Nat:=(143934065,1844425)
private def rt352:Nat×Nat:=(141639737,1878996)
private def rt353:Nat×Nat:=(142646614,1863824)
private def rt354:Nat×Nat:=(67042661,4118511)
private def rt355:Nat×Nat:=(237649746,1065093)
private def rt356:Nat×Nat:=(61088545,4531659)
private def rt357:Nat×Nat:=(82219295,3333409)
private def rt358:Nat×Nat:=(85071157,3217024)
private def rt359:Nat×Nat:=(97494410,2790603)
private def rt360:Nat×Nat:=(83800078,3268897)
private def rt361:Nat×Nat:=(85235339,3210324)
private def rt362:Nat×Nat:=(81667550,3355925)
private def rt363:Nat×Nat:=(86166133,3172338)
private def rt364:Nat×Nat:=(82663393,3315285)
private def rt365:Nat×Nat:=(88559143,3084472)
private def rt366:Nat×Nat:=(102129296,2656161)
private def rt367:Nat×Nat:=(84441142,3242735)
private def rt368:Nat×Nat:=(87006956,3138266)
private def rt369:Nat×Nat:=(82523560,3320992)
private def rt370:Nat×Nat:=(84141488,3254964)
private def rt371:Nat×Nat:=(79136390,3467658)
private def rt372:Nat×Nat:=(80183702,3417947)
private def rt373:Nat×Nat:=(79967426,3428213)
private def rt374:Nat×Nat:=(80255577,3414536)
private def rt375:Nat×Nat:=(85182442,3212483)
private def rt376:Nat×Nat:=(95038245,2861848)
private def rt377:Nat×Nat:=(80936670,3385753)
private def rt378:Nat×Nat:=(84035931,3259272)
private def rt379:Nat×Nat:=(82867500,3306955)
private def rt380:Nat×Nat:=(80060235,3423808)
private def rt381:Nat×Nat:=(81708429,3354257)
private def rt382:Nat×Nat:=(115653350,2326427)
private def rt383:Nat×Nat:=(82560537,3319483)
private def rt384:Nat×Nat:=(83178417,3294267)
private def rt385:Nat×Nat:=(85955665,3180927)
private def rt386:Nat×Nat:=(83643481,3275288)
private def rt387:Nat×Nat:=(131725357,2028389)
private def rt388:Nat×Nat:=(111832397,2415357)
private def rt389:Nat×Nat:=(82727394,3312673)
private def rt390:Nat×Nat:=(81583708,3359347)
private def rt391:Nat×Nat:=(83568015,3278367)
private def rt392:Nat×Nat:=(84252525,3250433)
private def rt393:Nat×Nat:=(89894527,3038192)
private def rt394:Nat×Nat:=(108733385,2489294)
private def rt395:Nat×Nat:=(82727399,3312673)
private def rt396:Nat×Nat:=(82726777,3312698)
private def rt397:Nat×Nat:=(91268088,2990588)
private def rt398:Nat×Nat:=(145470540,1821272)
private def rt399:Nat×Nat:=(118520371,2271345)
private def rt400:Nat×Nat:=(119060689,2260964)
private def rt401:Nat×Nat:=(120593829,2231510)
private def rt402:Nat×Nat:=(132809729,2012049)
private def rt403:Nat×Nat:=(119357619,2255260)
private def rt404:Nat×Nat:=(120737653,2228747)
private def rt405:Nat×Nat:=(118311069,2275366)
private def rt406:Nat×Nat:=(126315884,2121577)
private def rt407:Nat×Nat:=(139034427,1918254)
private def rt408:Nat×Nat:=(122916713,2186882)
private def rt409:Nat×Nat:=(105783082,2559683)
private def rt410:Nat×Nat:=(126604389,2116034)
private def rt411:Nat×Nat:=(122829287,2188562)
private def rt412:Nat×Nat:=(182137383,1433587)
private def rt413:Nat×Nat:=(121917924,2206071)
private def rt414:Nat×Nat:=(109617191,2468208)
private def rt415:Nat×Nat:=(93957286,2897388)
private def rt416:Nat×Nat:=(105045112,2577289)
private def rt417:Nat×Nat:=(121218989,2219499)
private def rt418:Nat×Nat:=(116765234,2305065)
private def rt419:Nat×Nat:=(116958081,2301360)
private def rt420:Nat×Nat:=(121992737,2204634)
private def rt421:Nat×Nat:=(109606772,2468456)
private def rt422:Nat×Nat:=(108632637,2491697)
private def rt423:Nat×Nat:=(94809396,2868486)
private def rt424:Nat×Nat:=(95485780,2848866)
private def rt425:Nat×Nat:=(108632613,2491698)
private def rt426:Nat×Nat:=(140577924,1894996)
private def rt427:Nat×Nat:=(140577995,1894995)
private def rt428:Nat×Nat:=(202454969,1265203)
private def rt429:Nat×Nat:=(114308359,2356285)
private def rt430:Nat×Nat:=(114663249,2347818)
private def rt431:Nat×Nat:=(81967587,3343681)
private def rt432:Nat×Nat:=(82537756,3320412)
private def rt433:Nat×Nat:=(84760006,3229722)
private def rt434:Nat×Nat:=(82928806,3304454)
private def rt435:Nat×Nat:=(60440129,4582954)
private def rt436:Nat×Nat:=(75882104,3622123)
private def rt437:Nat×Nat:=(75906271,3620976)
private def rt438:Nat×Nat:=(60315086,4592846)
private def rt439:Nat×Nat:=(75959086,3618469)
private def rt440:Nat×Nat:=(77084709,3565042)
private def rt441:Nat×Nat:=(79306959,3459562)
private def rt442:Nat×Nat:=(77475759,3546480)
private def rt443:Nat×Nat:=(70408861,3913066)
private def rt444:Nat×Nat:=(70433028,3911746)
private def rt445:Nat×Nat:=(50105167,5552780)
private def rt446:Nat×Nat:=(116447916,2311161)
private def rt447:Nat×Nat:=(70797515,3891837)
private def rt448:Nat×Nat:=(71354309,3861423)
private def rt449:Nat×Nat:=(75201084,3654448)
private def rt450:Nat×Nat:=(75757878,3628020)
private def rt451:Nat×Nat:=(80578624,3400364)
private def rt452:Nat×Nat:=(80662576,3396938)
private def rt453:Nat×Nat:=(85182202,3212492)
private def rt454:Nat×Nat:=(95276264,2854944)
private def rt455:Nat×Nat:=(80873056,3388349)
private def rt456:Nat×Nat:=(84000063,3260736)
private def rt457:Nat×Nat:=(83018455,3300795)
private def rt458:Nat×Nat:=(80216866,3416373)
private def rt459:Nat×Nat:=(83079550,3298302)
private def rt460:Nat×Nat:=(133945708,1994932)
private def rt461:Nat×Nat:=(138186834,1931026)
private def rt462:Nat×Nat:=(129206006,2066351)
private def rt463:Nat×Nat:=(108123306,2503849)
private def rt464:Nat×Nat:=(67036017,4118925)
private def rt465:Nat×Nat:=(104290861,2595284)
private def rt466:Nat×Nat:=(141881011,1875361)
private def rt467:Nat×Nat:=(142811678,1861337)
private def rt468:Nat×Nat:=(79052565,3471637)
private def rt469:Nat×Nat:=(85178134,3212659)
private def rt470:Nat×Nat:=(83021078,3300688)
private def rt471:Nat×Nat:=(89520795,3051144)
private def rt472:Nat×Nat:=(89895813,3038147)
private def rt473:Nat×Nat:=(91298497,2989534)
private def rt474:Nat×Nat:=(101434116,2676326)
private def rt475:Nat×Nat:=(90158509,3029043)
private def rt476:Nat×Nat:=(93149514,2925383)
private def rt477:Nat×Nat:=(90635176,3012523)
private def rt478:Nat×Nat:=(95988977,2834270)
private def rt479:Nat×Nat:=(70274059,3920430)
private def rt480:Nat×Nat:=(76399628,3597559)
private def rt481:Nat×Nat:=(74242572,3703659)
private def rt482:Nat×Nat:=(80418022,3406919)
private def rt483:Nat×Nat:=(80692476,3395718)
private def rt484:Nat×Nat:=(82519991,3321137)
private def rt485:Nat×Nat:=(92655610,2942501)
private def rt486:Nat×Nat:=(81158673,3376693)
private def rt487:Nat×Nat:=(84371008,3245597)
private def rt488:Nat×Nat:=(81856670,3348207)
private def rt489:Nat×Nat:=(87210471,3131213)
private def rt490:Nat×Nat:=(94978850,2863570)
private def rt491:Nat×Nat:=(94848156,2867361)
private def rt492:Nat×Nat:=(157307355,1680645)
private def rt493:Nat×Nat:=(136268633,1959930)
private def rt494:Nat×Nat:=(162773790,1618182)
private def rt495:Nat×Nat:=(201353969,1274328)
private def rt496:Nat×Nat:=(70885792,3887015)
private def rt497:Nat×Nat:=(78387705,3503195)
private def rt498:Nat×Nat:=(80431176,3406382)
private def rt499:Nat×Nat:=(95313699,2853858)
private def rt500:Nat×Nat:=(79162883,3466401)
private def rt501:Nat×Nat:=(82444549,3324216)
private def rt502:Nat×Nat:=(79338932,3458045)
private def rt503:Nat×Nat:=(84274529,3249535)
private def rt504:Nat×Nat:=(83060767,3299068)
private def rt505:Nat×Nat:=(90404994,3020500)
private def rt506:Nat×Nat:=(79108847,3468966)
private def rt507:Nat×Nat:=(77551828,3542870)
private def rt508:Nat×Nat:=(77522087,3544281)
private def rt509:Nat×Nat:=(120199333,2239089)
private def rt510:Nat×Nat:=(79283409,3460680)
private def rt511:Nat×Nat:=(81326880,3369828)
private def rt512:Nat×Nat:=(80058587,3423886)
private def rt513:Nat×Nat:=(83784387,3269537)
private def rt514:Nat×Nat:=(88684742,3080119)
private def rt515:Nat×Nat:=(81297950,3371009)
private def rt516:Nat×Nat:=(81699718,3354613)
private def rt517:Nat×Nat:=(75058510,3661215)
private def rt518:Nat×Nat:=(83060738,3299069)
private def rt519:Nat×Nat:=(90404975,3020501)
private def rt520:Nat×Nat:=(79143844,3467304)
private def rt521:Nat×Nat:=(77551826,3542870)
private def rt522:Nat×Nat:=(76615190,3587327)
private def rt523:Nat×Nat:=(107815583,2511191)
private def rt524:Nat×Nat:=(78050430,3519203)
private def rt525:Nat×Nat:=(82938891,3304042)
private def rt526:Nat×Nat:=(76151536,3609335)
private def rt527:Nat×Nat:=(245057255,1023236)
private def rt528:Nat×Nat:=(105018382,2577927)
private def rt529:Nat×Nat:=(113314322,2380001)
private def rt530:Nat×Nat:=(110136041,2455829)
private def rt531:Nat×Nat:=(117980720,2281713)
private def rt532:Nat×Nat:=(134714647,1983346)
private def rt533:Nat×Nat:=(124776268,2151156)
private def rt534:Nat×Nat:=(123391545,2177760)
private def rt535:Nat×Nat:=(114894878,2342292)
private def rt536:Nat×Nat:=(109630966,2467879)
private def rt537:Nat×Nat:=(131043831,2038658)
private def rt538:Nat×Nat:=(117888101,2283492)
private def rt539:Nat×Nat:=(109565486,2469441)
private def rt540:Nat×Nat:=(224674142,1138414)
private def rt541:Nat×Nat:=(75050014,3661619)
private def rt542:Nat×Nat:=(97044615,2803650)
private def rt543:Nat×Nat:=(87128795,3134044)
private def rt544:Nat×Nat:=(83318897,3288534)
private def rt545:Nat×Nat:=(91431343,2984930)
private def rt546:Nat×Nat:=(70835601,3889757)
private def rt547:Nat×Nat:=(66569663,4147970)
private def rt548:Nat×Nat:=(79839917,3434265)
private def rt549:Nat×Nat:=(88720971,3078864)
private def rt550:Nat×Nat:=(75255316,3651874)
private def rt551:Nat×Nat:=(77856149,3528425)
private def rt552:Nat×Nat:=(79264968,3461555)
private def rt553:Nat×Nat:=(74482875,3690533)
private def rt554:Nat×Nat:=(79359222,3457081)
private def rt555:Nat×Nat:=(69610023,3958610)
private def rt556:Nat×Nat:=(66328449,4162994)
private def rt557:Nat×Nat:=(119109333,2260030)
private def rt558:Nat×Nat:=(91591568,2979377)
private def rt559:Nat×Nat:=(81675748,3355591)
private def rt560:Nat×Nat:=(77865850,3527965)
private def rt561:Nat×Nat:=(85978296,3180004)
private def rt562:Nat×Nat:=(65362358,4224779)
private def rt563:Nat×Nat:=(61096420,4531036)
private def rt564:Nat×Nat:=(70225390,3923088)
private def rt565:Nat×Nat:=(75354721,3647156)
private def rt566:Nat×Nat:=(83247728,3291438)
private def rt567:Nat×Nat:=(69478936,3966774)
private def rt568:Nat×Nat:=(72382906,3805239)
private def rt569:Nat×Nat:=(73791725,3728285)
private def rt570:Nat×Nat:=(69009632,3996003)
private def rt571:Nat×Nat:=(73885979,3723137)
private def rt572:Nat×Nat:=(60462778,4581162)
private def rt573:Nat×Nat:=(56118530,4945518)
private def rt574:Nat×Nat:=(143549505,1850219)
private def rt575:Nat×Nat:=(65663920,4204382)
private def rt576:Nat×Nat:=(74141571,3709176)
private def rt577:Nat×Nat:=(81381649,3367593)
private def rt578:Nat×Nat:=(69836752,3944488)
private def rt579:Nat×Nat:=(71465829,3855332)
private def rt580:Nat×Nat:=(67655931,4080315)
private def rt581:Nat×Nat:=(75768377,3627521)
private def rt582:Nat×Nat:=(63803673,4334579)
private def rt583:Nat×Nat:=(60522099,4576470)
private def rt584:Nat×Nat:=(70067489,3931713)
private def rt585:Nat×Nat:=(78089056,3517370)
private def rt586:Nat×Nat:=(85785218,3187883)
private def rt587:Nat×Nat:=(74463913,3691569)
private def rt588:Nat×Nat:=(75869398,3622726)
private def rt589:Nat×Nat:=(72059500,3822904)
private def rt590:Nat×Nat:=(80171946,3418505)
private def rt591:Nat×Nat:=(243208399,1033684)
private def rt592:Nat×Nat:=(108825648,2487093)
private def rt593:Nat×Nat:=(159307787,1657787)
private def rt594:Nat×Nat:=(90901607,3003289)
private def rt595:Nat×Nat:=(90704838,3010109)
private def rt596:Nat×Nat:=(100062905,2716100)
private def rt597:Nat×Nat:=(122052227,2203491)
private def rt598:Nat×Nat:=(89918145,3037373)
private def rt599:Nat×Nat:=(102299211,2651233)
private def rt600:Nat×Nat:=(115561720,2328187)
private def rt601:Nat×Nat:=(167150669,1568168)
private def rt602:Nat×Nat:=(141220604,1885312)
private def rt603:Nat×Nat:=(142359871,1868145)
private def rt604:Nat×Nat:=(161196553,1636204)
private def rt605:Nat×Nat:=(87956061,3105373)
private def rt606:Nat×Nat:=(177126594,1475114)
private def rt607:Nat×Nat:=(97175202,2799862)
private def rt608:Nat×Nat:=(128588155,2077922)
private def rt609:Nat×Nat:=(93066219,2928270)
private def rt610:Nat×Nat:=(97705948,2784467)
private def rt611:Nat×Nat:=(86172450,3172080)
private def rt612:Nat×Nat:=(89391685,3055619)
private def rt613:Nat×Nat:=(108450725,2496038)
private def rt614:Nat×Nat:=(95138570,2858938)
private def rt615:Nat×Nat:=(103433010,2618345)
private def rt616:Nat×Nat:=(88939649,3071285)
private def rt617:Nat×Nat:=(39886208,7013073)
private def rt618:Nat×Nat:=(141504591,1881033)
private def rt619:Nat×Nat:=(142554156,1865217)
private def rt620:Nat×Nat:=(54874740,5059842)
private def rt621:Nat×Nat:=(165230806,1590106)
private def rt622:Nat×Nat:=(141089891,1887281)
private def rt623:Nat×Nat:=(142270445,1869492)
private def rt624:Nat×Nat:=(48983605,5686009)
private def rt625:Nat×Nat:=(159339672,1657423)
private def rt626:Nat×Nat:=(60823822,4552601)
private def rt627:Nat×Nat:=(171179889,1524398)
private def rt628:Nat×Nat:=(90908757,3003041)
private def rt629:Nat×Nat:=(91215251,2992419)
private def rt630:Nat×Nat:=(63778482,4336354)
private def rt631:Nat×Nat:=(100479825,2704007)
private def rt632:Nat×Nat:=(117468895,2291546)
private def rt633:Nat×Nat:=(89979010,3035264)
private def rt634:Nat×Nat:=(90889267,3003717)
private def rt635:Nat×Nat:=(102353174,2649667)
private def rt636:Nat×Nat:=(75516487,3639477)
private def rt637:Nat×Nat:=(135150317,1976781)
private def rt638:Nat×Nat:=(120025119,2242436)
private def rt639:Nat×Nat:=(82017762,3341633)
private def rt640:Nat×Nat:=(90447334,3019033)
private def rt641:Nat×Nat:=(91839565,2970782)
private def rt642:Nat×Nat:=(98097370,2773113)
private def rt643:Nat×Nat:=(134275305,1989966)
private def rt644:Nat×Nat:=(92887467,2934465)
private def rt645:Nat×Nat:=(98570741,2759382)
private def rt646:Nat×Nat:=(102725322,2638873)
private def rt647:Nat×Nat:=(132999052,2009197)
private def rt648:Nat×Nat:=(137647343,1939155)
private def rt649:Nat×Nat:=(125631775,2134720)
private def rt650:Nat×Nat:=(114700387,2346932)
private def rt651:Nat×Nat:=(132649565,2014463)
private def rt652:Nat×Nat:=(137408248,1942758)
private def rt653:Nat×Nat:=(119346527,2255473)
private def rt654:Nat×Nat:=(113913446,2365707)
private def rt655:Nat×Nat:=(84644836,3234422)
private def rt656:Nat×Nat:=(81656912,3356360)
private def rt657:Nat×Nat:=(89088134,3066139)
private def rt658:Nat×Nat:=(133955781,1994780)
private def rt659:Nat×Nat:=(138301875,1929292)
private def rt660:Nat×Nat:=(142837846,1860943)
private def rt661:Nat×Nat:=(116854664,2303347)
private def rt662:Nat×Nat:=(119028952,2261574)
private def rt663:Nat×Nat:=(134224847,1990726)
private def rt664:Nat×Nat:=(92734872,2939754)
private def rt665:Nat×Nat:=(98557303,2759772)
private def rt666:Nat×Nat:=(112727871,2393993)
private def rt667:Nat×Nat:=(90241658,3026161)
private def rt668:Nat×Nat:=(91784021,2972707)
private def rt669:Nat×Nat:=(104496801,2590371)
private def rt670:Nat×Nat:=(94590587,2875440)
private def rt671:Nat×Nat:=(113293133,2380507)
private def rt672:Nat×Nat:=(92934912,2932821)
private def rt673:Nat×Nat:=(81656837,3356363)
private def rt674:Nat×Nat:=(89088142,3066139)
private def rt675:Nat×Nat:=(134224794,1990727)
private def rt676:Nat×Nat:=(92719863,2940274)
private def rt677:Nat×Nat:=(98557295,2759772)
private def rt678:Nat×Nat:=(89087077,3066176)
private def rt679:Nat×Nat:=(103714953,2610167)
private def rt680:Nat×Nat:=(146406486,1807169)
private def rt681:Nat×Nat:=(94459908,2879969)
private def rt682:Nat×Nat:=(113404210,2377857)
private def rt683:Nat×Nat:=(75540385,3638343)
private def rt684:Nat×Nat:=(90851733,3005018)
private def rt685:Nat×Nat:=(92739868,2939580)
private def rt686:Nat×Nat:=(98097403,2773112)
private def rt687:Nat×Nat:=(129426566,2063028)
private def rt688:Nat×Nat:=(93777485,2903620)
private def rt689:Nat×Nat:=(98599991,2758534)
private def rt690:Nat×Nat:=(168147740,1556775)
private def rt691:Nat×Nat:=(145779946,1816610)
private def rt692:Nat×Nat:=(144281992,1839182)
private def rt693:Nat×Nat:=(183148456,1425207)
private def rt694:Nat×Nat:=(145780017,1816609)
private def rt695:Nat×Nat:=(150340719,1760252)
private def rt696:Nat×Nat:=(99365923,2736317)
private def rt697:Nat×Nat:=(150340790,1760251)
private def rt698:Nat×Nat:=(249729191,996837)
private def rt699:Nat×Nat:=(92297926,2954897)
private def rt700:Nat×Nat:=(199892639,1286439)
private def rt701:Nat×Nat:=(148199091,1784724)
private def rt702:Nat×Nat:=(150811911,1754868)
private def rt703:Nat×Nat:=(145734655,1817293)
private def rt704:Nat×Nat:=(153336409,1726021)
private def rt705:Nat×Nat:=(147560294,1792023)
private def rt706:Nat×Nat:=(234892263,1080675)
private def rt707:Nat×Nat:=(153336480,1726020)
private def rt708:Nat×Nat:=(96419907,2821770)
private def rt709:Nat×Nat:=(92116138,2961197)
private def rt710:Nat×Nat:=(96877723,2808491)
private def rt711:Nat×Nat:=(97273095,2797022)
private def rt712:Nat×Nat:=(118687504,2268134)
private def rt713:Nat×Nat:=(92122551,2960975)
private def rt714:Nat×Nat:=(114188708,2359140)
private def rt715:Nat×Nat:=(148688891,1779127)
private def rt716:Nat×Nat:=(96538844,2818321)
private def rt717:Nat×Nat:=(92229288,2957276)
private def rt718:Nat×Nat:=(92564278,2945666)
private def rt719:Nat×Nat:=(96493106,2819647)
private def rt720:Nat×Nat:=(211902416,1210582)
private def rt721:Nat×Nat:=(92108795,2961452)
private def rt722:Nat×Nat:=(100635669,2699486)
private def rt723:Nat×Nat:=(96560494,2817693)
private def rt724:Nat×Nat:=(141720180,1877784)
private def rt725:Nat×Nat:=(141720251,1877783)
private def rt726:Nat×Nat:=(128282171,2083801)
private def rt727:Nat×Nat:=(94591874,2875395)
private def rt728:Nat×Nat:=(175975496,1484654)
private def rt729:Nat×Nat:=(190839507,1361467)
private def rt730:Nat×Nat:=(140720011,1892855)
private def rt731:Nat×Nat:=(146507310,1805650)
private def rt732:Nat×Nat:=(144145889,1841233)
private def rt733:Nat×Nat:=(121096707,2221848)
private def rt734:Nat×Nat:=(146507381,1805649)
private def rt735:Nat×Nat:=(165934042,1582070)
private def rt736:Nat×Nat:=(122355375,2197667)
private def rt737:Nat×Nat:=(205286129,1247968)
private def rt738:Nat×Nat:=(115979837,2320154)
private def rt739:Nat×Nat:=(128922867,2071491)
private def rt740:Nat×Nat:=(129694998,2058983)
private def rt741:Nat×Nat:=(132698025,2013733)
private def rt742:Nat×Nat:=(88506618,3086293)
private def rt743:Nat×Nat:=(150307495,1760631)
private def rt744:Nat×Nat:=(130225146,2050995)
private def rt745:Nat×Nat:=(136581779,1955211)
private def rt746:Nat×Nat:=(131306260,2034704)
private def rt747:Nat×Nat:=(142539466,1865439)
private def rt748:Nat×Nat:=(119637369,2249885)
private def rt749:Nat×Nat:=(115159365,2335982)
private def rt750:Nat×Nat:=(109669546,2466959)
private def rt751:Nat×Nat:=(123993679,2166191)
private def rt752:Nat×Nat:=(124468988,2157060)
private def rt753:Nat×Nat:=(124504789,2156372)
private def rt754:Nat×Nat:=(126239593,2123043)
private def rt755:Nat×Nat:=(70540107,3905897)
private def rt756:Nat×Nat:=(131824119,2026901)
private def rt757:Nat×Nat:=(145069786,1827311)
private def rt758:Nat×Nat:=(124845652,2149823)
private def rt759:Nat×Nat:=(95720468,2842059)
private def rt760:Nat×Nat:=(100540920,2702234)
private def rt761:Nat×Nat:=(62498970,4426488)
private def rt762:Nat×Nat:=(123782983,2170239)
private def rt763:Nat×Nat:=(128418970,2081172)
private def rt764:Nat×Nat:=(95124889,2859334)
private def rt765:Nat×Nat:=(90008020,3034258)
private def rt766:Nat×Nat:=(102348576,2649801)
private def rt767:Nat×Nat:=(102931463,2632893)
private def rt768:Nat×Nat:=(106726207,2537181)
private def rt769:Nat×Nat:=(104281971,2595496)
private def rt770:Nat×Nat:=(110609962,2444522)
private def rt771:Nat×Nat:=(105334442,2570386)
private def rt772:Nat×Nat:=(116567649,2308861)
private def rt773:Nat×Nat:=(137510875,1941211)
private def rt774:Nat×Nat:=(150363385,1759993)
private def rt775:Nat×Nat:=(145246515,1824648)
private def rt776:Nat×Nat:=(158234773,1670048)
private def rt777:Nat×Nat:=(159021625,1661057)
private def rt778:Nat×Nat:=(92165863,2959474)
private def rt779:Nat×Nat:=(183233418,1424503)
private def rt780:Nat×Nat:=(159572809,1654759)
private def rt781:Nat×Nat:=(165848458,1583048)
private def rt782:Nat×Nat:=(160572938,1643330)
private def rt783:Nat×Nat:=(171806144,1519208)
private def rt784:Nat×Nat:=(93882356,2899985)
private def rt785:Nat×Nat:=(100846103,2693382)
private def rt786:Nat×Nat:=(137765818,1937370)
private def rt787:Nat×Nat:=(101696759,2668708)
private def rt788:Nat×Nat:=(92382303,2951973)
private def rt789:Nat×Nat:=(88329557,3092429)
private def rt790:Nat×Nat:=(91076147,2997240)
private def rt791:Nat×Nat:=(73796052,3728049)
private def rt792:Nat×Nat:=(240398457,1049562)
private def rt793:Nat×Nat:=(99706558,2726436)
private def rt794:Nat×Nat:=(95041826,2861744)
private def rt795:Nat×Nat:=(148268386,1783932)
private def rt796:Nat×Nat:=(148268457,1783931)
private def rt797:Nat×Nat:=(92592806,2944677)
private def rt798:Nat×Nat:=(91512783,2982108)
private def rt799:Nat×Nat:=(133526575,2001248)
private def rt800:Nat×Nat:=(137900091,1935346)
private def rt801:Nat×Nat:=(227649604,1121600)
private def rt802:Nat×Nat:=(229223153,1112709)
private def rt803:Nat×Nat:=(230010006,1108263)
private def rt804:Nat×Nat:=(135134944,1977012)
private def rt805:Nat×Nat:=(139000431,1918766)
private def rt806:Nat×Nat:=(119380912,2254812)
private def rt807:Nat×Nat:=(137104375,1947336)
private def rt808:Nat×Nat:=(140347787,1898464)
private def rt809:Nat×Nat:=(135494611,1971593)
private def rt810:Nat×Nat:=(139246492,1915058)
private def rt811:Nat×Nat:=(135006055,1978954)
private def rt812:Nat×Nat:=(138912254,1920095)
private def rt813:Nat×Nat:=(136046341,1963279)
private def rt814:Nat×Nat:=(139623949,1909371)
private def rt815:Nat×Nat:=(224320539,1140412)
private def rt816:Nat×Nat:=(129719118,2058620)
private def rt817:Nat×Nat:=(104252276,2596205)
private def rt818:Nat×Nat:=(86886984,3142920)
private def rt819:Nat×Nat:=(67414751,4095336)
private def rt820:Nat×Nat:=(223736166,1143714)
private def rt821:Nat×Nat:=(223357432,1145854)
private def rt822:Nat×Nat:=(92619922,2943737)
private def rt823:Nat×Nat:=(93769411,2903899)
private def rt824:Nat×Nat:=(95721971,2842015)
private def rt825:Nat×Nat:=(94804419,2868630)
private def rt826:Nat×Nat:=(142681042,1863305)
private def rt827:Nat×Nat:=(134033703,1993606)
private def rt828:Nat×Nat:=(121181161,2220226)
private def rt829:Nat×Nat:=(89355776,3056863)
private def rt830:Nat×Nat:=(194331602,1332526)
private def rt831:Nat×Nat:=(143294990,1854054)
private def rt832:Nat×Nat:=(122094569,2202677)
private def rt833:Nat×Nat:=(178478255,1463912)
private def rt834:Nat×Nat:=(217590283,1178442)
private def rt835:Nat×Nat:=(184802707,1411498)
private def rt836:Nat×Nat:=(162773832,1618181)
private def rt837:Nat×Nat:=(155422436,1702184)
private def rt838:Nat×Nat:=(64813272,4263459)
private def rt839:Nat×Nat:=(80783278,3392013)
private def rt840:Nat×Nat:=(65694818,4202458)
private def rt841:Nat×Nat:=(81882036,3347172)
private def rt842:Nat×Nat:=(145902729,1814760)
private def rt843:Nat×Nat:=(248675046,1002794)
private def rt844:Nat×Nat:=(122205758,2200541)
private def rt845:Nat×Nat:=(127246522,2103698)
private def rt846:Nat×Nat:=(247008273,1012212)
private def rt847:Nat×Nat:=(232497599,1094206)
private def rt848:Nat×Nat:=(239602556,1054059)
private def rt849:Nat×Nat:=(71084543,3876159)
private def rt850:Nat×Nat:=(116569051,2308834)
private def rt851:Nat×Nat:=(91009327,2999556)
private def rt852:Nat×Nat:=(224698128,1138278)
private def rt853:Nat×Nat:=(211080056,1215229)
private def rt854:Nat×Nat:=(177362477,1473159)
private def rt855:Nat×Nat:=(143934004,1844425)
private def rt856:Nat×Nat:=(135210727,1975870)
private def rt857:Nat×Nat:=(122245320,2199781)
private def rt858:Nat×Nat:=(90140459,3029668)
private def rt859:Nat×Nat:=(195395761,1323707)
private def rt860:Nat×Nat:=(122879252,2187602)
private def rt861:Nat×Nat:=(166954224,1570413)
private def rt862:Nat×Nat:=(141887851,1875258)
private def rt863:Nat×Nat:=(168970714,1547371)
private def rt864:Nat×Nat:=(204402989,1252958)
private def rt865:Nat×Nat:=(64858720,4260257)
private def rt866:Nat×Nat:=(80839924,3389701)
private def rt867:Nat×Nat:=(60483683,4579509)
private def rt868:Nat×Nat:=(112950530,2388681)
private def rt869:Nat×Nat:=(42646703,6549990)
private def rt870:Nat×Nat:=(69934834,3938959)
private def rt871:Nat×Nat:=(45332027,6153979)
private def rt872:Nat×Nat:=(152588351,1734569)
private def rt873:Nat×Nat:=(74338403,3698425)
private def rt874:Nat×Nat:=(220111495,1164195)
private def rt875:Nat×Nat:=(236836838,1069687)
private def rt876:Nat×Nat:=(231561319,1099497)
private def rt877:Nat×Nat:=(219031081,1170300)
private def rt878:Nat×Nat:=(223456372,1145295)
private def rt879:Nat×Nat:=(120746667,2228573)
private def rt880:Nat×Nat:=(110455855,2448199)
private def rt881:Nat×Nat:=(99532927,2731473)
private def rt882:Nat×Nat:=(201846653,1270245)
private def rt883:Nat×Nat:=(117748465,2286175)
private def rt884:Nat×Nat:=(173455389,1505539)
private def rt885:Nat×Nat:=(133810562,1996969)
private def rt886:Nat×Nat:=(138094376,1932419)
private def rt887:Nat×Nat:=(115813307,2323353)
private def rt888:Nat×Nat:=(133395862,2003217)
private def rt889:Nat×Nat:=(137810665,1936694)
private def rt890:Nat×Nat:=(114696194,2347032)
private def rt891:Nat×Nat:=(79074942,3470575)
private def rt892:Nat×Nat:=(238743756,1058912)
private def rt893:Nat×Nat:=(141629557,1879150)
private def rt894:Nat×Nat:=(69940493,3938650)
private def rt895:Nat×Nat:=(178843364,1460886)
private def rt896:Nat×Nat:=(81636706,3357184)
private def rt897:Nat×Nat:=(67725881,4075958)
private def rt898:Nat×Nat:=(198713126,1296214)
private def rt899:Nat×Nat:=(98129909,2772169)
private def rt900:Nat×Nat:=(118241810,2276697)
private def rt901:Nat×Nat:=(88203298,3096805)
private def rt902:Nat×Nat:=(117298044,2294829)
private def rt903:Nat×Nat:=(109834992,2463011)
private def rt904:Nat×Nat:=(96843551,2809482)
private def rt905:Nat×Nat:=(142341981,1868415)
private def rt906:Nat×Nat:=(143127043,1856585)
private def rt907:Nat×Nat:=(77018586,3568180)
private def rt908:Nat×Nat:=(119823059,2246318)
private def rt909:Nat×Nat:=(194919145,1327657)
private def rt910:Nat×Nat:=(233744221,1087162)
private def rt911:Nat×Nat:=(195109771,1326077)
private def rt912:Nat×Nat:=(148191330,1784812)
private def rt913:Nat×Nat:=(141723185,1877739)
private def rt914:Nat×Nat:=(142703703,1862964)
private def rt915:Nat×Nat:=(202256007,1266852)
private def rt916:Nat×Nat:=(81940271,3344796)
private def rt917:Nat×Nat:=(162034662,1626627)
private def rt918:Nat×Nat:=(122245414,2199779)
private def rt919:Nat×Nat:=(90140528,3029666)
private def rt920:Nat×Nat:=(152119376,1739927)
private def rt921:Nat×Nat:=(69437992,3969324)
private def rt922:Nat×Nat:=(36577389,7658193)
private def rt923:Nat×Nat:=(188663738,1379499)
private def rt924:Nat×Nat:=(197168497,1309015)
private def rt925:Nat×Nat:=(178261934,1465705)
private def rt926:Nat×Nat:=(131445639,2032604)
private def rt927:Nat×Nat:=(237649808,1065093)
private def rt928:Nat×Nat:=(81573750,3359753)
private def rt929:Nat×Nat:=(133891355,1995751)
private def rt930:Nat×Nat:=(138257799,1929956)
private def rt931:Nat×Nat:=(134392307,1988203)
private def rt932:Nat×Nat:=(138600517,1924792)
private def rt933:Nat×Nat:=(117837592,2284463)
private def rt934:Nat×Nat:=(134417880,1987817)
private def rt935:Nat×Nat:=(133948749,1994886)
private def rt936:Nat×Nat:=(138297064,1929365)
private def rt937:Nat×Nat:=(142711385,1862848)
private def rt938:Nat×Nat:=(116838830,2303651)
private def rt939:Nat×Nat:=(52986766,5244757)
private def rt940:Nat×Nat:=(71080598,3876374)
private def rt941:Nat×Nat:=(66077804,4178604)
private def rt942:Nat×Nat:=(202778945,1262518)
private def rt943:Nat×Nat:=(87669686,3115298)
private def rt944:Nat×Nat:=(81573675,3359756)
private def rt945:Nat×Nat:=(150442278,1759091)
private def rt946:Nat×Nat:=(145342843,1823197)
private def rt947:Nat×Nat:=(99598830,2729561)
private def rt948:Nat×Nat:=(150442349,1759090)
private def rt949:Nat×Nat:=(150811982,1754867)
private def rt950:Nat×Nat:=(252243963,985984)
private def rt951:Nat×Nat:=(182186695,1433178)
private def rt952:Nat×Nat:=(149130437,1774081)
private def rt953:Nat×Nat:=(149130507,1774081)
private def rt954:Nat×Nat:=(107693298,2514108)
private def rt955:Nat×Nat:=(67426639,4094596)
private def rt956:Nat×Nat:=(82596376,3318020)
private def rt957:Nat×Nat:=(145668333,1818292)
private def rt958:Nat×Nat:=(104736277,2584657)
private def rt959:Nat×Nat:=(48790017,5709005)
private def rt960:Nat×Nat:=(105635182,2563211)
private def rt961:Nat×Nat:=(138420710,1927501)
private def rt962:Nat×Nat:=(137726357,1937964)
private def rt963:Nat×Nat:=(124895634,2148863)
private def rt964:Nat×Nat:=(138420781,1927500)
private def rt965:Nat×Nat:=(142981483,1858778)
private def rt966:Nat×Nat:=(139083097,1917520)
private def rt967:Nat×Nat:=(104597066,2587979)
private def rt968:Nat×Nat:=(152391071,1736823)
private def rt969:Nat×Nat:=(142981554,1858777)
private def rt970:Nat×Nat:=(137831573,1936379)
private def rt971:Nat×Nat:=(142195197,1870626)
private def rt972:Nat×Nat:=(138798069,1921815)
private def rt973:Nat×Nat:=(100098270,2715074)
private def rt974:Nat×Nat:=(146614757,1804031)
private def rt975:Nat×Nat:=(142195267,1870625)
private def rt976:Nat×Nat:=(140791953,1891771)
private def rt977:Nat×Nat:=(145929272,1814360)
private def rt978:Nat×Nat:=(140983877,1888879)
private def rt979:Nat×Nat:=(145929343,1814359)
private def rt980:Nat×Nat:=(141723299,1877737)
private def rt981:Nat×Nat:=(141723370,1877736)
private def rt982:Nat×Nat:=(131316644,2034548)
private def rt983:Nat×Nat:=(197044134,1310046)
private def rt984:Nat×Nat:=(92622284,2943656)
private def rt985:Nat×Nat:=(64192093,4307217)
private def rt986:Nat×Nat:=(241727180,1042053)
private def rt987:Nat×Nat:=(145345585,1823155)
private def rt988:Nat×Nat:=(143821702,1846118)
private def rt989:Nat×Nat:=(145345656,1823154)
private def rt990:Nat×Nat:=(67121991,4113570)
private def rt991:Nat×Nat:=(67894121,4065480)
private def rt992:Nat×Nat:=(148199096,1784724)
private def rt993:Nat×Nat:=(150719369,1755925)
private def rt994:Nat×Nat:=(144880907,1830157)
private def rt995:Nat×Nat:=(68424269,4032461)
private def rt996:Nat×Nat:=(150023012,1763882)
private def rt997:Nat×Nat:=(145126968,1826450)
private def rt998:Nat×Nat:=(150023083,1763881)
private def rt999:Nat×Nat:=(148825268,1777569)
private def rt1000:Nat×Nat:=(144792730,1831486)
private def rt1001:Nat×Nat:=(148825339,1777568)
private def rt1002:Nat×Nat:=(151375634,1748426)
private def rt1003:Nat×Nat:=(145504425,1820762)
private def rt1004:Nat×Nat:=(151375705,1748425)
private def rt1005:Nat×Nat:=(221148754,1158334)
private def rt1006:Nat×Nat:=(216119549,1186752)
private def rt1007:Nat×Nat:=(144079673,1842230)
private def rt1008:Nat×Nat:=(221103075,1158592)
private def rt1009:Nat×Nat:=(147001429,1798409)
private def rt1010:Nat×Nat:=(144053431,1842626)
private def rt1011:Nat×Nat:=(147001500,1798408)
private def rt1012:Nat×Nat:=(145660316,1818413)
private def rt1013:Nat×Nat:=(143769720,1846901)
private def rt1014:Nat×Nat:=(145660387,1818412)
private def rt1015:Nat×Nat:=(73359054,3751919)
private def rt1016:Nat×Nat:=(91434742,2984812)
private def rt1017:Nat×Nat:=(83785774,3269481)
private def rt1018:Nat×Nat:=(164228002,1601565)
private def rt1019:Nat×Nat:=(137590254,1940015)
private def rt1020:Nat×Nat:=(189883539,1369390)
private def rt1021:Nat×Nat:=(137266067,1944900)
private def rt1022:Nat×Nat:=(179669500,1454040)
private def rt1023:Nat×Nat:=(138047921,1933119)
private def rt1024:Nat×Nat:=(66519517,4151094)
private def rt1025:Nat×Nat:=(138084851,1932562)
private def rt1026:Nat×Nat:=(67102404,4114790)
private def rt1027:Nat×Nat:=(138170414,1931273)
private def rt1028:Nat×Nat:=(68452912,4030677)
private def rt1029:Nat×Nat:=(138571333,1925232)
private def rt1030:Nat×Nat:=(138237095,1930268)
private def rt1031:Nat×Nat:=(210263337,1219844)
private def rt1032:Nat×Nat:=(138948790,1919544)
private def rt1033:Nat×Nat:=(234700317,1081760)
private def rt1034:Nat×Nat:=(183533102,1422020)
private def rt1035:Nat×Nat:=(67167218,4110753)
private def rt1036:Nat×Nat:=(67954071,4061746)
private def rt1037:Nat×Nat:=(68505254,4027417)
private def rt1038:Nat×Nat:=(145479763,1821133)
private def rt1039:Nat×Nat:=(143859146,1845553)
private def rt1040:Nat×Nat:=(145479834,1821132)
private def rt1041:Nat×Nat:=(93183602,2924202)
private def rt1042:Nat×Nat:=(148861284,1777157)
private def rt1043:Nat×Nat:=(144769006,1831843)
private def rt1044:Nat×Nat:=(148861354,1777156)
private def rt1045:Nat×Nat:=(148480685,1781506)
private def rt1046:Nat×Nat:=(151002410,1752691)
private def rt1047:Nat×Nat:=(144959486,1828973)
private def rt1048:Nat×Nat:=(83936685,3263322)
private def rt1049:Nat×Nat:=(153421906,1725044)
private def rt1050:Nat×Nat:=(146075450,1812158)
private def rt1051:Nat×Nat:=(153421977,1725043)
private def rt1052:Nat×Nat:=(148984221,1775752)
private def rt1053:Nat×Nat:=(144802525,1831338)
private def rt1054:Nat×Nat:=(148984292,1775751)
private def rt1055:Nat×Nat:=(150304601,1760664)
private def rt1056:Nat×Nat:=(145205547,1825265)
private def rt1057:Nat×Nat:=(89046043,3067598)
private def rt1058:Nat×Nat:=(150304672,1760664)
private def rt1059:Nat×Nat:=(149106857,1774351)
private def rt1060:Nat×Nat:=(144871309,1830302)
private def rt1061:Nat×Nat:=(82105721,3338044)
private def rt1062:Nat×Nat:=(149106927,1774350)
private def rt1063:Nat×Nat:=(151657223,1745208)
private def rt1064:Nat×Nat:=(145583004,1819578)
private def rt1065:Nat×Nat:=(96883805,2808314)
private def rt1066:Nat×Nat:=(151657294,1745208)
private def rt1067:Nat×Nat:=(139642193,1909096)
private def rt1068:Nat×Nat:=(137497796,1941408)
private def rt1069:Nat×Nat:=(139642264,1909095)
private def rt1070:Nat×Nat:=(138301080,1929304)
private def rt1071:Nat×Nat:=(137214085,1945683)
private def rt1072:Nat×Nat:=(138301151,1929303)
private def rt1073:Nat×Nat:=(137784297,1937091)
private def rt1074:Nat×Nat:=(141228698,1885190)
private def rt1075:Nat×Nat:=(137811837,1936676)
private def rt1076:Nat×Nat:=(141228768,1885189)
private def rt1077:Nat×Nat:=(141236295,1885075)
private def rt1078:Nat×Nat:=(137813412,1936652)
private def rt1079:Nat×Nat:=(141236366,1885074)
private def rt1080:Nat×Nat:=(141171019,1886059)
private def rt1081:Nat×Nat:=(137926590,1934947)
private def rt1082:Nat×Nat:=(141171089,1886058)
private def rt1083:Nat×Nat:=(71125325,3873931)
private def rt1084:Nat×Nat:=(145264942,1824370)
private def rt1085:Nat×Nat:=(138917399,1920017)
private def rt1086:Nat×Nat:=(145265013,1824369)
private def rt1087:Nat×Nat:=(165259632,1589776)
private def rt1088:Nat×Nat:=(61944654,4465537)
private def rt1089:Nat×Nat:=(141849292,1875839)
private def rt1090:Nat×Nat:=(137964704,1934373)
private def rt1091:Nat×Nat:=(141849363,1875837)
private def rt1092:Nat×Nat:=(142292192,1869165)
private def rt1093:Nat×Nat:=(138058399,1932961)
private def rt1094:Nat×Nat:=(66515445,4151347)
private def rt1095:Nat×Nat:=(142292263,1869164)
private def rt1096:Nat×Nat:=(242131295,1039770)
private def rt1097:Nat×Nat:=(140788812,1891818)
private def rt1098:Nat×Nat:=(137740361,1937753)
private def rt1099:Nat×Nat:=(140788883,1891817)
private def rt1100:Nat×Nat:=(142321824,1868718)
private def rt1101:Nat×Nat:=(138064667,1932866)
private def rt1102:Nat×Nat:=(66645607,4143240)
private def rt1103:Nat×Nat:=(142321894,1868717)
private def rt1104:Nat×Nat:=(53321300,5211992)
private def rt1105:Nat×Nat:=(73556295,3741145)
private def rt1106:Nat×Nat:=(66412338,4157769)
private def rt1107:Nat×Nat:=(86870898,3143577)
private def rt1108:Nat×Nat:=(85454603,3201376)
private def rt1109:Nat×Nat:=(93812282,2902414)
private def rt1110:Nat×Nat:=(121409924,2215831)
private def rt1111:Nat×Nat:=(99823272,2723051)
private def rt1112:Nat×Nat:=(91529158,2981540)
private def rt1113:Nat×Nat:=(109189880,2478403)
private def rt1114:Nat×Nat:=(66813178,4132804)
private def rt1115:Nat×Nat:=(51413580,5411011)
private def rt1116:Nat×Nat:=(138120527,1932025)
private def rt1117:Nat×Nat:=(137303511,1944336)
private def rt1118:Nat×Nat:=(64504618,4285202)
private def rt1119:Nat×Nat:=(138120598,1932024)
private def rt1120:Nat×Nat:=(75051392,3661553)
private def rt1121:Nat×Nat:=(142735262,1862488)
private def rt1122:Nat×Nat:=(138124044,1931972)
private def rt1123:Nat×Nat:=(142735333,1862487)
private def rt1124:Nat×Nat:=(142910306,1859851)
private def rt1125:Nat×Nat:=(138160318,1931425)
private def rt1126:Nat×Nat:=(142910376,1859850)
private def rt1127:Nat×Nat:=(141121378,1886807)
private def rt1128:Nat×Nat:=(141121449,1886806)
private def rt1129:Nat×Nat:=(146062671,1812350)
private def rt1130:Nat×Nat:=(139519815,1910940)
private def rt1131:Nat×Nat:=(146062741,1812349)
private def rt1132:Nat×Nat:=(142945365,1859323)
private def rt1133:Nat×Nat:=(138649912,1924048)
private def rt1134:Nat×Nat:=(97915552,2778387)
private def rt1135:Nat×Nat:=(142945436,1859322)
private def rt1136:Nat×Nat:=(141747621,1877371)
private def rt1137:Nat×Nat:=(138315674,1929084)
private def rt1138:Nat×Nat:=(89621439,3047656)
private def rt1139:Nat×Nat:=(141747692,1877369)
private def rt1140:Nat×Nat:=(144297987,1838941)
private def rt1141:Nat×Nat:=(139027369,1918360)
private def rt1142:Nat×Nat:=(104088156,2600120)
private def rt1143:Nat×Nat:=(144298058,1838940)
private def rt1144:Nat×Nat:=(80149170,3419586)
private def rt1145:Nat×Nat:=(144321453,1838587)
private def rt1146:Nat×Nat:=(163829159,1606122)
private def rt1147:Nat×Nat:=(115889100,2321897)
private def rt1148:Nat×Nat:=(116177363,2316359)
private def rt1149:Nat×Nat:=(54769952,5070105)
private def rt1150:Nat×Nat:=(215585616,1189769)
private def rt1151:Nat×Nat:=(134789522,1982217)
private def rt1152:Nat×Nat:=(138764116,1922327)
private def rt1153:Nat×Nat:=(68407488,4033506)
private def rt1154:Nat×Nat:=(134862391,1981119)
private def rt1155:Nat×Nat:=(138813968,1921576)
private def rt1156:Nat×Nat:=(69194341,3984499)
private def rt1157:Nat×Nat:=(72137417,3818648)
private def rt1158:Nat×Nat:=(93403710,2916574)
private def rt1159:Nat×Nat:=(134913435,1980350)
private def rt1160:Nat×Nat:=(138848889,1921050)
private def rt1161:Nat×Nat:=(69745524,3950170)
private def rt1162:Nat×Nat:=(230561189,1105148)
private def rt1163:Nat×Nat:=(76021173,3615522)
private def rt1164:Nat×Nat:=(70745654,3894670)
private def rt1165:Nat×Nat:=(81978860,3343221)
private def rt1166:Nat×Nat:=(214674772,1194916)
private def rt1167:Nat×Nat:=(238530372,1060117)
private def rt1168:Nat×Nat:=(210196767,1220220)
private def rt1169:Nat×Nat:=(128695495,2075860)
private def rt1170:Nat×Nat:=(135166583,1976536)
private def rt1171:Nat×Nat:=(219506391,1167615)
private def rt1172:Nat×Nat:=(62016200,4460497)
private def rt1173:Nat×Nat:=(134186982,1991297)
private def rt1174:Nat×Nat:=(68676713,4016738)
private def rt1175:Nat×Nat:=(224998128,1136583)
private def rt1176:Nat×Nat:=(141908020,1874954)
private def rt1177:Nat×Nat:=(142830156,1861059)
private def rt1178:Nat×Nat:=(141952038,1874290)
private def rt1179:Nat×Nat:=(142860270,1860605)
private def rt1180:Nat×Nat:=(141955353,1874240)
private def rt1181:Nat×Nat:=(142862538,1860571)
private def rt1182:Nat×Nat:=(142116010,1871820)
private def rt1183:Nat×Nat:=(142972449,1858914)
private def rt1184:Nat×Nat:=(141986920,1873765)
private def rt1185:Nat×Nat:=(142884134,1860245)
private def rt1186:Nat×Nat:=(142308676,1868916)
private def rt1187:Nat×Nat:=(143104258,1856928)
private def rt1188:Nat×Nat:=(142317838,1868778)
private def rt1189:Nat×Nat:=(143110526,1856834)
private def rt1190:Nat×Nat:=(118620266,2269426)
private def rt1191:Nat×Nat:=(195400621,1323667)
private def rt1192:Nat×Nat:=(166044670,1580806)
private def rt1193:Nat×Nat:=(117318950,2294427)

namespace p_31_31_7_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![163780746368,25744240805,2484131640,257139819],
vx0,
![1615355600247,22844724061,16332164131,0],
vx0,
![0,159797295714,0,0],
![0,0,0,1202415529],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,637206012381,0,0],
![11721002441703,0,149137358476,1575105594],
![0,1913176977,947419559,0],
![30506618134902,475002339230,30015332269,0],
![22856032845581,116451125915,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1150808796802,94560399500,17339097417,550938024]
  | some i => match i.val with
    | 1 => ![339162324337,51041105711,8669967150,546762984]
    | 3 => ![693581342800,59423138920,14009949350,259446018]
    | 4 => ![554279421711,53828834459,11911107675,328445965]
    | 5 => ![1021234710199,91976459540,15386820463,582180471]
    | 7 => ![1082221329199,91976459540,15573434342,567475379]
    | 9 => ![1073911655236,92930672502,16191171654,569480144]
    | 10 => ![1063100678980,91976459540,15386820459,572085869]
    | 12 => ![1071587109220,92886885974,16746512021,570040414]
    | 13 => ![1152087192199,92055208708,16578821748,558855359]
    | 15 => ![1325823951820,96705195117,17811209861,514614374]
    | 16 => ![1688815351930,104609253591,21725308452,439417689]
    | 17 => ![1115802942520,92711792894,16005441892,559378069]
    | 18 => ![1216903790680,93775682277,16856266010,542487024]
    | 23 => ![1208562994199,95974768646,18209271742,537012654]
    | 24 => ![1067075710876,92401275400,15757091474,571128089]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt826,rt884,rt827,rt828,rt829,(141629448,1879151),(69940439,3938653),rt1,rt1,(142590291,1864673),rt2,rt1,rt0,(228615860,1116140),rt2,rt0,rt1,(244801041,1024684),(65088245,4244088),(45109551,6185491),rt3,rt593,rt233,rt141] [rt52,rt52,rt52,rt52,rt52,rt52,rt11,rt11,rt2,(155407369,1702356),(122400480,2196800),rt335,rt335,rt335,(122400480,2196800),rt335,rt335,rt335,(122400480,2196800),rt335,rt335,rt40,rt40,rt233,rt141],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt0,rt0,rt4,(214942524,1193403),rt830,rt831,(208379226,1230490),(102903292,2633710),rt0,rt2,(170115972,1534284),rt3,rt3,rt3,rt2,rt0,rt0,rt2,rt2,(77652909,3538072),(51866048,5362092),(264412609,943200),(163315780,1611988),rt885,rt886] [rt53,rt53,rt53,rt53,rt53,rt53,(73762507,3729881),(73762507,3729881),rt4,(185407269,1406487),(146028720,1812862),rt336,rt336,rt336,(146028720,1812862),rt336,rt336,rt336,(146028720,1812862),rt336,rt336,rt887,rt887,rt885,rt886],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [(241747318,1041940),rt0,rt1,(183141893,1425262),(165580346,1586112),rt832,rt0,(89947480,3036356),rt2,rt2,rt2,rt1,rt2,rt3,rt2,rt1,rt0,rt2,rt0,(72714458,3787129),(49210456,5659062),rt3,(161740468,1629989),rt888,rt889] [rt54,rt54,rt54,rt54,rt54,rt54,(64475597,4287246),(64475597,4287246),rt2,rt0,(136741810,1952800),rt337,rt337,rt337,(136741810,1952800),rt337,rt337,rt337,(136741810,1952800),rt337,rt337,rt890,rt890,rt888,rt889],
quote90 11937 91975669838 5896726121 124540803 2155680 0 0 0 0 0 0 [rt8,rt6,rt10,rt2,rt10,(155422367,1702185),rt0,(110314467,2451572),rt8,rt4,rt4,rt2,rt6,rt3,rt4,rt6,rt4,rt8,rt8,(80477874,3404476),(53385140,5205739),rt3,(164216914,1601691),(134047784,1993394),(138256668,1929973)] [rt7,rt7,rt7,rt7,rt7,rt7,rt891,rt891,rt0,rt4,(151341155,1748820),rt338,rt338,rt338,(151341155,1748820),rt338,rt338,rt338,(151341155,1748820),rt338,rt338,(116452335,2311076),(116452335,2311076),(134047784,1993394),(138256668,1929973)],
quote90 11937 91975669838 6099475411 131978186 2024579 0 0 0 0 0 0 [rt2,rt1,rt1,rt0,rt2,rt492,rt1,(111466405,2424089),rt2,rt3,rt2,rt3,rt0,rt2,rt2,rt1,(226248186,1129519),rt0,rt0,(80916965,3386557),(54547762,5091867),rt1,(164906589,1593811),(134229340,1990658),(138380877,1928102)] [rt7,rt7,rt7,rt7,rt7,rt7,(79900667,3431382),(79900667,3431382),rt0,rt0,(152166880,1739385),rt339,rt339,rt339,(152166880,1739385),rt339,rt339,rt339,(152166880,1739385),rt339,rt339,(116941409,2301680),(116941409,2301680),(134229340,1990658),(138380877,1928102)],
quote90 11937 92929887202 5769524383 130964827 2039849 0 0 0 0 0 0 [rt1,rt2,rt2,rt1,rt2,(163547127,1609345),rt0,(115279598,2333607),rt0,rt2,rt0,rt1,rt2,rt1,rt3,rt3,(230312248,1106555),rt2,rt3,(82370465,3327239),(54389353,5107383),rt3,(164812619,1594884),(134204603,1991031),(138363953,1928357)] [rt594,rt594,rt594,rt594,rt594,rt594,(82634018,3316484),(82634018,3316484),rt0,rt2,(154900231,1708151),rt340,rt340,rt340,(154900231,1708151),rt340,rt340,rt340,(154900231,1708151),rt340,rt340,(116874772,2302961),(116874772,2302961),(134204603,1991031),(138363953,1928357)],
quote90 11937 91975669838 6184169404 129646404 2059715 0 0 0 0 0 0 [rt4,rt2,rt0,rt1,rt1,rt6,rt0,(110314467,2451572),rt0,rt6,(176304685,1481926),rt4,rt1,rt0,rt2,rt0,rt0,rt0,rt2,(80477874,3404476),(54183255,5127569),rt1,rt2,(134172419,1991516),(138341934,1928688)] [rt7,rt7,rt7,rt7,rt7,rt7,rt891,rt891,(192152271,1350588),rt0,rt6,rt341,rt341,rt341,rt6,rt341,rt341,rt341,rt4,rt341,rt341,(116788073,2304626),(116788073,2304626),(134172419,1991516),(138341934,1928688)],
quote90 11937 92886094042 5621193653 130681336 2044121 0 0 0 0 0 0 [rt0,rt2,rt4,rt2,rt0,(169156625,1545246),rt2,(118707625,2267748),rt1,rt2,(183313405,1423840),rt0,rt0,rt1,rt0,rt2,rt0,(293907437,839498),rt4,(83677148,3273914),(54345037,5111723),rt3,(164786331,1595185),(134197683,1991135),(138359218,1928428)] [rt595,rt595,rt595,rt595,rt595,rt595,(82478815,3322818),(82478815,3322818),(199790987,1287281),rt2,(157357489,1680073),rt342,rt342,rt342,(157357489,1680073),rt342,rt342,rt342,rt2,rt342,rt342,(116856129,2303319),(116856129,2303319),(134197683,1991135),(138359218,1928428)],
quote90 11937 92054330911 6261551373 140498418 1896194 0 0 0 0 0 0 [rt2,rt8,rt6,rt6,rt4,rt115,rt2,rt12,rt8,rt1,rt4,rt6,rt2,rt4,rt0,rt10,rt4,rt0,rt2,(83282583,3290016),(55879658,4966605),rt1,(165696677,1584782),(134437330,1987524),(138523170,1925958)] [rt12,rt12,rt12,rt12,rt12,rt12,(84349284,3246484),(84349284,3246484),rt4,rt2,(156615496,1688551),rt343,rt343,rt343,(156615496,1688551),rt343,rt343,rt343,(156615496,1688551),rt343,rt343,(117228106,2296172),(117501690,2290916),(134437330,1987524),(138523170,1925958)],
quote90 11937 96704403401 5422095371 150942380 1753377 0 0 0 0 0 0 [rt10,rt6,rt6,rt0,rt1,rt0,rt1,rt8,rt2,rt2,(188801535,1378357),rt4,rt6,rt2,rt6,rt1,rt10,rt2,rt4,(86182318,3171678),(59191705,4681715),rt1,(167661402,1562332),(134954543,1979731),(138877012,1920626)] [rt596,rt596,rt596,rt596,rt596,rt596,(89802326,3041387),(89802326,3041387),rt2,rt0,rt2,rt344,rt344,rt344,(162068539,1626240),rt344,rt344,rt344,(162068539,1626240),rt344,rt344,(118699513,2267903),(118894950,2264149),(134954543,1979731),(138877012,1920626)],
quote90 11937 104608361574 2810878022 184112713 1417216 0 0 0 0 0 0 [rt9,rt1,rt3,rt3,rt3,rt0,rt1,(149440936,1770533),rt4,rt3,rt6,rt3,rt0,rt1,rt2,rt2,rt0,rt1,rt1,(95391963,2851588),(66111628,4176498),rt3,(171766340,1519537),(136035164,1963448),(139616302,1909486)] [rt597,rt597,rt597,rt597,rt597,rt597,(107121349,2527754),(107121349,2527754),rt1,rt4,(179387562,1456376),rt345,rt345,rt345,(179387562,1456376),rt345,rt345,rt345,(179387562,1456376),rt345,rt345,(121200534,2219854),(121805914,2208223),(136035164,1963448),(139616302,1909486)],
quote90 11937 92711006794 6118855637 135639266 1969413 0 0 0 0 0 0 [rt0,rt6,rt0,rt4,rt6,(161671067,1630782),rt0,(114133117,2360466),rt8,rt2,rt4,rt0,rt1,rt0,rt3,rt4,rt1,rt1,rt0,(81933454,3345074),(55187949,5029165),rt0,(165286351,1589471),(134329313,1989152),(138449271,1927071)] [rt598,rt598,rt598,rt598,rt598,rt598,(81812204,3350022),(81812204,3350022),rt8,rt4,(154078417,1717542),rt346,rt346,rt346,(154078417,1717542),rt346,rt346,rt346,rt2,rt346,rt346,(117210713,2296506),(117210713,2296506),(134329313,1989152),(138449271,1927071)],
quote90 11937 93774829179 6060318359 142849641 1860765 0 0 0 0 0 0 [rt0,rt1,rt0,rt3,rt2,(170265251,1532578),rt0,(119385119,2254732),rt4,rt3,rt4,rt0,rt0,rt1,rt1,rt0,rt2,rt1,rt0,(83935393,3263375),(57115297,4857529),rt3,(166429665,1576407),(134630289,1984617),(138655179,1923968)] [rt10,rt10,rt10,rt10,rt10,rt10,(85576913,3196384),(85576913,3196384),rt2,(200407583,1282171),(157843126,1674523),rt347,rt347,rt347,(157843126,1674523),rt347,rt347,rt347,(157843126,1674523),rt347,rt347,(117772518,2285713),(118021479,2280930),(134630289,1984617),(138655179,1923968)],
quote90 11937 95973976005 3781611499 147385717 1794018 0 0 0 0 0 0 [rt3,rt1,rt1,rt3,(249442033,998460),rt2,rt3,(127737005,2094274),rt0,rt2,rt0,rt9,rt0,rt1,rt4,rt2,rt4,rt2,rt0,(87118936,3134386),(56956291,4871565),rt3,(166335342,1577484),(134605458,1984991),(138638192,1924224)] [rt599,rt599,rt599,rt599,rt599,rt599,(91563664,2980344),(91563664,2980344),rt2,rt2,(163829877,1606114),rt348,rt348,rt348,(163829877,1606114),rt348,rt348,rt348,(163829877,1606114),rt348,rt348,(117954591,2282215),(117954591,2282215),(134605458,1984991),(138638192,1924224)],
quote90 11937 92400483578 3004597343 130131176 2052411 0 0 0 0 0 0 [rt1,rt3,rt3,rt892,rt1,(159162478,1659447),rt1,(112600091,2397041),rt2,rt3,rt2,rt3,rt0,rt0,rt0,rt2,rt2,rt0,rt1,(81349100,3368921),(54259035,5120146),rt3,(164735314,1595768),(134184252,1991338),(138350030,1928566)] [rt41,rt41,rt41,rt41,rt41,rt41,(80713309,3394868),(80713309,3394868),rt0,rt0,(152979522,1730099),rt349,rt349,rt349,(152979522,1730099),rt349,rt349,rt349,(152979522,1730099),rt349,rt349,(116819952,2304014),(116819952,2304014),(134184252,1991338),(138350030,1928566)],
quote90 11937 94559613227 3806482453 140342529 1898543 0 0 0 0 0 0 [rt0,rt2,rt1,rt2,(237521839,1065816),rt2,rt1,(122365559,2197471),rt0,rt1,rt0,rt1,rt2,rt3,rt0,rt2,rt0,rt4,rt4,(85071467,3217012),(55855289,4968756),rt1,(165682221,1584948),(134433525,1987582),(138520566,1925997)] [rt234,rt234,rt234,rt234,rt234,rt234,(87713335,3113785),(87713335,3113785),rt1,rt1,(159979548,1650111),rt350,rt350,rt350,(159979548,1650111),rt350,rt350,rt350,(159979548,1650111),rt350,rt350,(117491439,2291113),(117491439,2291113),(134433525,1987582),(138520566,1925997)]]
private theorem success : checkAll p_31_31_7_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨13831511233315074,32302506944252400,27658502904055916,39887173929191840,22491174945718312,36211861084292568,34418857614356756,41897219067129600⟩,⟨13831509920007910,28904325716831668,23233864256111680,34842827865877168,19630391870277932,32107419561949144,28167882285781508,37181057790394448⟩,⟨13831509514170982,21621249749513168,19915385849296932,27243997888573536,17620112388347384,25260226129660736,23338371740568636,29698375072070880⟩,⟨10081755784445582,20814940929759096,19915383474955476,26485419882096432,17392252224815050,24469404964551760,23338369366227180,29040056563416032⟩,⟨7531932783465908,19326870423065964,19021414530900652,25086058357739024,15720228500450774,23136288812633964,22361135068986524,27597930821679848⟩,⟨7474966374910627,19326870131005612,16723517889353354,23934220478744060,14789740058733054,22703400067213608,20543244875279736,26390672394961880⟩,⟨5346563003489409,17121243968191978,16723515071283858,22592315609285792,13906332055665418,20914565629318088,20249416904446672,25093997676382560⟩,⟨5346562463732521,17121243428435090,15301395523052664,21908431114392176,13193017428227194,20598454951134028,19110269488963840,24349640046046732⟩,⟨121641940729988,15981012637954928,13879265593543716,21062656995362912,9872552487534286,19625379494074804,17325506037292774,23213493972414108⟩,⟨121641301843618,14194040652902370,13879264954657346,20253260142187056,9872551848647916,18526468769944432,17325505398406404,22550058073232376⟩,⟨121641121639600,14194040472698352,13879264774453328,20253259961983036,9872551668443898,18526468589740412,17325505218202386,22550057893028360⟩,⟨121639838064020,12451742126610734,13879263490877748,19464097369475208,9872550384868318,17455029973051932,17325503934626806,21903207230664804⟩,⟨121631860880216,12451734149426930,11586318238224990,18295363518480660,9150252737550862,17084408081316930,15750224529204862,20949505054343184⟩,⟨121631532067997,7403539767695222,7000443358474859,12290542262903302,5538804058070383,11263018050220988,10666318633628570,15012350725339240⟩,⟨1423814000,4352206845453359,3342766766640393,7694972188279751,4094224589863236,8495256909690882,7436989932689628,11838022252517274⟩]
private theorem credit : claim92 p_31_31_7_0_0 mn introIndices startCap (flat92 43093266525536032) qs92 = true := by decide +kernel
private theorem amount : price p_31_31_7_0_0 lg 43093266525536032 ≤ 81062824490983399 := by decide +kernel
theorem cert : Cert p_31_31_7_0_0 vx1 81062824490983399 := approve _ lg mn tickets _ success 43093266525536032 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_31_31_7_0_0 81062824490983399 ≤ 84660109276249100 := by decide +kernel
end p_31_31_7_0_0_v
namespace p_31_3_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![404182467252,53261469574,2406452918,276570525],
vx0,
![2367153954973,15268321208,23365251603,0],
vx0,
![0,139288766836,0,0],
![0,0,0,810200337],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,690089753131,146158622768,0],
![13686868686680,0,0,1917878115],
![0,416566250197,38949546781,0],
![29938890983030,0,0,0],
![22461283544191,124484354137,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1569541187245,105684904323,17927268854,480101389]
  | some i => match i.val with
    | 1 => ![339162335895,51041102788,8669967013,546762948]
    | 3 => ![738978220802,59395480719,13236652567,259662526]
    | 4 => ![598187407802,55423529064,11628541535,306567903]
    | 5 => ![1347123775874,103893767628,15386824367,562667773]
    | 7 => ![1347123775874,103893767628,15573434266,562667773]
    | 9 => ![1370707487874,103982370746,18401493442,553268605]
    | 10 => ![1347123775874,103893767628,15386824367,562667773]
    | 12 => ![1416999081685,104255358160,16184937924,534818605]
    | 13 => ![1347123775874,103893767628,16578821642,562667773]
    | 15 => ![1514378506874,105047777704,19906446304,498376246]
    | 16 => ![2140237161295,115474416487,22888707606,370678154]
    | 17 => ![1347123775874,103893767628,15954821628,562667773]
    | 18 => ![1450343993855,104452010720,16565802842,521528701]
    | 23 => ![1522649536295,105143293496,17391674742,495635936]
    | 24 => ![1342911486874,103919443629,15338711940,564866697]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt833,rt351,rt0,rt283,rt284,rt285,rt893,rt894,rt2,rt1,rt895,rt0,rt0,rt4,rt2,rt1,rt0,rt0,rt0,rt896,rt897,rt3,(194955189,1327358),rt116,rt82] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,(194919124,1327657),(194919124,1327657),rt235,rt49,rt49,rt49,rt235,rt49,rt49,rt49,rt235,rt49,rt49,rt600,rt600,rt116,rt82],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt4,rt834,rt0,rt1,rt0,rt493,rt898,rt899,rt1,rt0,rt0,rt1,rt0,rt0,rt0,rt0,rt2,rt0,rt1,(92381848,2951988),(75347809,3647484),rt3,(199476561,1289887),rt352,rt353] [rt32,rt32,rt32,rt32,rt32,rt32,rt354,rt354,rt1,rt2,rt601,rt142,rt142,rt142,rt601,rt142,rt142,rt142,rt601,rt142,rt142,rt900,rt900,rt352,rt353],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [rt355,(191653009,1354725),rt1,rt0,rt494,rt286,rt0,rt901,rt0,rt0,(194093748,1334498),rt4,rt4,rt1,rt2,rt1,rt2,rt0,rt2,(88598058,3083123),(72663826,3789894),rt1,(197884407,1303082),rt602,rt603] [rt13,rt13,rt13,rt13,rt13,rt13,rt356,rt356,rt1,rt1,rt604,rt143,rt143,rt143,rt604,rt143,rt143,rt143,rt604,rt143,rt143,rt902,rt902,rt602,rt603],
quote90 11937 103892825714 5473539320 130396745 2048409 0 0 0 0 0 0 [rt2,rt8,rt6,rt6,rt6,(155422405,1702184),rt2,rt903,rt8,rt1,rt1,rt0,rt2,rt2,rt2,rt6,rt6,rt4,rt2,rt904,rt287,rt3,rt495,rt117,rt130] [rt7,rt7,rt7,rt7,rt7,rt7,rt118,rt118,rt1,rt0,rt0,rt19,rt19,rt19,rt0,rt19,rt19,rt19,rt2,rt19,rt19,rt119,rt119,rt117,rt130],
quote90 11937 103892825714 5701290649 131978186 2024579 0 0 0 0 0 0 [rt2,rt1,rt4,rt4,rt2,rt2,rt1,(110986906,2435529),rt2,rt1,rt0,rt3,rt2,rt3,rt0,rt2,rt0,rt4,rt0,(97282633,2796746),rt287,rt1,rt0,rt117,rt130] [rt7,rt7,rt7,rt7,rt7,rt7,rt118,rt118,(232275972,1095459),(232275972,1095459),rt288,rt19,rt19,rt19,rt288,rt19,rt19,rt19,rt288,rt19,rt19,rt119,rt119,rt117,rt130],
quote90 11937 103981578511 5366503533 155944788 1696215 0 0 0 0 0 0 [rt0,rt1,rt0,rt1,rt0,(185873609,1402623),rt2,(128444061,2080690),rt0,rt3,rt4,rt3,rt0,rt9,rt3,rt0,rt0,rt1,rt3,rt8,(78962247,3475924),rt1,(201620666,1272118),(142204171,1870491),(143032763,1858006)] [rt605,rt605,rt605,rt605,rt605,rt605,(75060886,3661103),(75060886,3661103),rt1,(248163944,1005682),(175168894,1491339),rt357,rt357,rt357,(175168894,1491339),rt357,rt357,rt357,(175168894,1491339),rt357,rt357,(119512751,2252279),(119512751,2252279),(142204171,1870491),(143032763,1858006)],
quote90 11937 103892825714 5796428687 130396745 2048409 0 0 0 0 0 0 [rt6,rt1,rt2,rt4,rt0,rt8,rt0,rt903,rt0,rt2,rt0,rt8,rt1,rt2,rt2,rt0,rt0,rt0,rt2,rt904,rt287,rt2,rt495,rt117,rt130] [rt7,rt7,rt7,rt7,rt7,rt7,rt118,rt118,rt0,rt1,rt4,rt19,rt19,rt19,rt0,rt19,rt19,rt19,rt0,rt19,rt19,rt119,rt119,rt117,rt130],
quote90 11937 104254576023 5189147905 137160420 1946492 0 0 0 0 0 0 [rt0,rt2,rt1,rt2,rt0,rt2,rt1,(114761620,2345471),rt0,rt0,rt1,rt0,rt3,rt4,rt1,rt4,rt1,rt3,rt0,(98721465,2755010),(79844735,3434036),rt0,(202144163,1267779),rt905,rt906] [rt236,rt236,rt236,rt236,rt236,rt236,rt907,rt907,rt2,rt0,rt606,rt144,rt144,rt144,rt606,rt144,rt144,rt144,rt606,rt144,rt144,rt908,rt908,rt905,rt906],
quote90 11937 103892825714 5886154935 140498418 1896194 0 0 0 0 0 0 [rt1,rt4,rt6,rt4,rt6,rt4,rt6,rt6,rt8,rt1,rt6,rt4,rt0,rt4,rt0,rt4,rt6,rt4,rt2,(99648250,2728128),rt287,rt0,rt0,rt117,rt130] [rt7,rt7,rt7,rt7,rt7,rt7,rt118,rt118,rt8,rt6,rt6,rt19,rt19,rt19,rt2,rt19,rt19,rt19,rt4,rt19,rt19,rt119,rt119,rt117,rt130],
quote90 11937 105046988706 5100602079 168698627 1550480 0 0 0 0 0 0 [rt4,rt12,rt2,rt6,rt2,rt2,rt2,(137733894,1937851),rt1,rt2,rt1,rt0,rt8,rt4,rt8,rt3,rt6,rt4,rt4,(107477955,2519246),(81701135,3354555),rt1,rt1,(142631878,1864046),(143325372,1853597)] [rt607,rt607,rt607,rt607,rt607,rt607,(81136801,3377585),(81136801,3377585),rt0,rt1,rt0,rt358,rt358,rt358,rt0,rt358,rt358,rt358,rt2,rt358,rt358,(120475823,2233777),(120475823,2233777),(142631878,1864046),(143325372,1853597)],
quote90 11937 115473544122 2162820560 193972026 1335506 0 0 0 0 0 0 [rt3,rt0,rt9,rt0,rt0,rt1,rt1,(156142913,1693951),rt1,rt0,rt3,rt2,rt0,rt1,rt0,rt1,rt0,rt0,rt1,(114495040,2351831),(93632251,2908653),rt3,(210322998,1219506),(144495052,1835971),(144600033,1834390)] [rt608,rt608,rt608,rt608,rt608,rt608,(107604646,2516223),(107604646,2516223),rt0,rt4,(207712653,1234256),rt359,rt359,rt359,(207712653,1234256),rt359,rt359,rt359,(207712653,1234256),rt359,rt359,(124484910,2156754),(124671149,2153176),(144495052,1835971),(144600033,1834390)],
quote90 11937 103892825714 5750287353 135210282 1975877 0 0 0 0 0 0 [rt1,rt10,rt1,rt2,rt2,rt105,rt2,(113341149,2379361),rt2,rt0,rt6,rt3,rt0,rt0,rt0,rt6,rt0,rt2,rt1,(98180015,2770716),rt287,rt0,rt495,rt117,rt130] [rt7,rt7,rt7,rt7,rt7,rt7,rt118,rt118,rt10,rt8,rt4,rt19,rt19,rt19,rt288,rt19,rt19,rt19,rt288,rt19,rt19,rt119,rt119,rt117,rt130],
quote90 11937 104451221824 5705863905 140388088 1897856 0 0 0 0 0 0 [rt0,rt0,rt2,rt3,rt0,rt2,(237153150,1067900),(117112637,2298391),rt3,rt3,rt1,rt1,rt1,rt3,rt1,rt3,rt0,rt0,rt0,(99617618,2729016),(80480409,3404373),rt3,(202521249,1264654),(142441248,1866919),(143194955,1855562)] [rt609,rt609,rt609,rt609,rt609,rt609,(78428758,3501246),(78428758,3501246),rt1,rt1,(178536766,1463427),rt360,rt360,rt360,(178536766,1463427),rt360,rt360,rt360,(178536766,1463427),rt360,rt360,(120046581,2242023),(120046581,2242023),(142441248,1866919),(143194955,1855562)],
quote90 11937 105142503431 3276270594 147387002 1794003 0 0 0 0 0 0 [rt3,rt2,rt3,rt2,(238242074,1061746),rt2,rt0,(122210612,2200448),rt2,rt0,(222491608,1150746),rt2,rt1,rt0,rt2,rt3,rt0,rt0,rt0,(101560846,2672650),(81858813,3348120),rt0,(203338926,1258971),(142656501,1863675),(143342217,1853343)] [rt610,rt610,rt610,rt610,rt610,rt610,(81486592,3363310),(81486592,3363310),rt2,rt4,(181594600,1438085),rt361,rt361,rt361,(181594600,1438085),rt361,rt361,rt361,(181594600,1438085),rt361,rt361,(120531267,2232712),(120531267,2232712),(142656501,1863675),(143342217,1853343)],
quote90 11937 103918655913 2254174774 129989013 2054553 0 0 0 0 0 0 [rt3,(247398526,1010007),rt3,(232404672,1094731),(210119298,1220657),(154936422,1707738),rt1,(109538003,2470097),rt9,rt1,rt0,rt1,rt0,rt2,rt0,rt9,rt0,rt0,rt0,(96730345,2812766),(78432359,3501075),rt3,(201306334,1274723),(142121423,1871738),(142976152,1858859)] [rt611,rt611,rt611,rt611,rt611,rt611,(73885389,3723169),(73885389,3723169),rt0,rt1,(173993397,1501081),rt362,rt362,rt362,(173993397,1501081),rt362,rt362,rt362,rt0,rt362,rt362,(119326427,2255859),(119326427,2255859),(142121423,1871738),(142976152,1858859)],
quote90 11937 105684004201 4101927049 151925935 1742138 0 0 0 0 0 0 [rt1,rt2,rt2,rt0,rt0,rt2,rt2,(125516748,2136930),rt0,rt0,(225252402,1135146),rt1,rt2,rt4,rt2,rt1,rt0,rt0,rt1,(102821067,2636095),(82752735,3311639),(299932924,818313),(203869205,1255974),(142796097,1861572),(143437719,1851904)] [rt131,rt131,rt131,rt131,rt131,rt131,(83469658,3282381),(83469658,3282381),rt0,rt1,(183577665,1421650),rt363,rt363,rt363,(183577665,1421650),rt363,rt363,rt363,(183577665,1421650),rt363,rt363,(120845596,2226673),(120845596,2226673),(142796097,1861572),(143437719,1851904)]]
private theorem success : checkAll p_31_3_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨18905050618679932,37376046329617256,32732042289420772,44960713314556696,27564714331083168,41285400469657424,39492396999721616,46970758452494464⟩,⟨18905050401875168,33977866198698928,28307404737978936,39916368347744432,24703932352145192,37180960043816400,33241422767648768,42254598272261696⟩,⟨18278232230567568,25461066338614064,24988926245843360,32317538285119964,22643432747064760,30333766526207164,28411912137115068,34771915468617312⟩,⟨12218698933820582,24717567185624564,24988913430353408,31558949837494364,21156652503024640,29537736705507736,28411899321625116,34113586518813968⟩,⟨9813742815579826,23127678016818104,23827971280282332,30032713784490344,19412903874599556,27926334267711156,27318755821618284,32644540617171872⟩,⟨8949455396720336,23127677251688956,21025124822212680,28651705865826756,18322089352763620,27381031655889616,25202077866531668,31354399409841056⟩,⟨7512665187739225,20489115776732168,21025111360624488,27232395931996480,17287660190703382,25294696184617156,24880760324611248,29980443243115492⟩,⟨7512664971825449,20489115560818392,19336055373100056,26389485696674664,16473077057875928,24894230934712964,23548658657054076,29144288065871528⟩,⟨2534215036666096,19501362688222800,17646984388066720,25372465123330948,12901246525972918,23761850486845192,21531183878494140,27853553432370372⟩,⟨2534214466152904,17589570833027164,17646983817553528,24501987850252772,12901245955459726,22538119892571744,21531183307980948,27141173193814784⟩,⟨2534214068817924,17589570435692184,17646983420218548,24501987452917792,12901245558124746,22538119495236764,21531182910645968,27141172796479804⟩,⟨2199074949461331,15725560208439910,17646969695531660,23653258943230048,12827246577345492,21344968997383628,21531169185959080,26446588895451588⟩,⟨2199074757314783,15725560016293362,15072320379040060,22331975628618476,12039974412763078,20928716302352360,19709537829660620,25354515528317764⟩,⟨2199074593545233,10049206276884558,9923021966580398,15690852119820152,8103614386814210,14448707849449118,13954236166111392,18721422118994008⟩,⟨8558583212,4749444790038973,4781370118574815,9530806350030576,5582577332466016,10382496752507762,10363938892457618,15163858312499366⟩]
private theorem credit : claim92 p_31_3_0_0_0 mn introIndices startCap (flat92 48166805131276320) qs92 = true := by decide +kernel
private theorem amount : price p_31_3_0_0_0 lg 48166805131276320 ≤ 91475953128230449 := by decide +kernel
theorem cert : Cert p_31_3_0_0_0 vx1 91475953128230449 := approve _ lg mn tickets _ success 48166805131276320 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_31_3_0_0_0 91475953128230449 ≤ 95255049173351518 := by decide +kernel
end p_31_3_0_0_0_v
namespace p_31_3_1_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![404182467252,53261469574,2406452918,276570525],
vx0,
![1852144741971,6920093004,23365251603,0],
![515009213003,147636995040,0,0],
vx0,
![0,0,0,810200337],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![13686868686680,687870410242,146158622768,1880138407],
![0,1655909618,0,0],
![29938890983030,417129683467,38949546781,0],
![22461283544191,124484354137,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1467543552774,104553509064,16762255267,555293112]
  | some i => match i.val with
    | 1 => ![339162335894,51041102788,8669967216,546762948]
    | 3 => ![738978220801,59395480719,13236652567,259662526]
    | 4 => ![598187407801,55423529064,11628541535,306567903]
    | 5 => ![1347123755304,103893767629,15386824367,562668957]
    | 7 => ![1347123775873,103893767629,15573434300,562668957]
    | 9 => ![1393080057414,104722320324,15911735692,553405722]
    | 10 => ![1347123775873,103893767629,15386824367,562668957]
    | 12 => ![1416999081684,105153672740,16184937924,548585522]
    | 13 => ![1347123775873,103893767629,16578821642,562668957]
    | 15 => ![1690096263054,110077982140,21962895788,493542907]
    | 16 => ![2373733332366,122404985528,26156270817,355757177]
    | 17 => ![1347123775873,103893767629,15954821628,562668957]
    | 18 => ![1482639590694,104681312176,16934681247,553864267]
    | 23 => ![1611900115834,108668074288,18411091642,509304022]
    | 24 => ![1386035569704,104595261152,15831273426,554825177]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt833,rt351,rt0,rt283,rt284,rt285,rt893,rt894,rt0,rt0,rt895,rt2,rt1,rt0,rt0,rt0,rt1,rt0,rt0,rt896,rt897,(285709617,868321),(194955189,1327358),rt116,rt82] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt2,rt0,rt235,rt49,rt49,rt49,rt235,rt49,rt49,rt49,rt235,rt49,rt49,rt600,rt600,rt116,rt82],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt2,rt0,rt0,rt1,rt835,rt493,rt898,rt899,rt1,rt0,rt0,rt0,rt4,rt2,rt0,rt3,rt0,rt1,rt0,(92381848,2951988),(75347809,3647484),rt3,(199476561,1289887),rt352,rt353] [rt32,rt32,rt32,rt32,rt32,rt32,rt354,rt354,rt0,rt0,rt601,rt142,rt142,rt142,rt601,rt142,rt142,rt142,rt601,rt142,rt142,rt900,rt900,rt352,rt353],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [rt355,rt0,rt0,rt0,rt494,rt286,rt0,rt901,rt4,rt4,(194093748,1334498),rt2,rt1,rt2,rt0,rt2,rt4,rt0,rt2,(88598058,3083123),(72663826,3789894),(290383510,851888),(197884407,1303082),rt602,rt603] [rt13,rt13,rt13,rt13,rt13,rt13,rt356,rt356,rt2,rt1,rt604,rt143,rt143,rt143,rt604,rt143,rt143,rt143,rt604,rt143,rt143,rt902,rt902,rt602,rt603],
quote90 11937 103892825714 5473539320 130396745 2048409 0 0 0 0 0 0 [rt6,rt6,rt2,rt10,rt6,rt2,rt1,rt903,rt6,rt1,rt2,rt1,rt6,rt2,rt4,rt2,rt4,rt2,rt4,rt904,rt287,rt1,rt495,rt117,rt82] [rt7,rt7,rt7,rt7,rt7,rt7,rt118,rt118,rt2,rt0,rt2,rt19,rt19,rt19,rt2,rt19,rt19,rt19,rt288,rt19,rt19,rt119,rt119,rt117,rt82],
quote90 11937 103892825714 5701290649 131978186 2024579 0 0 0 0 0 0 [rt4,rt2,rt2,rt1,rt1,rt2,rt1,(110986906,2435529),rt0,rt2,rt0,rt3,rt2,rt3,rt4,rt0,rt0,rt0,rt4,(97282633,2796746),rt287,(296214386,831387),rt495,rt117,rt130] [rt7,rt7,rt7,rt7,rt7,rt7,rt118,rt118,rt1,(232275972,1095459),rt288,rt19,rt19,rt19,rt288,rt19,rt19,rt19,rt288,rt19,rt19,rt119,rt119,rt117,rt130],
quote90 11937 104721487199 5339521361 134845147 1981379 0 0 0 0 0 0 [rt1,rt0,rt4,rt2,rt0,(160724541,1641598),rt0,(113075186,2385706),rt0,rt3,(214863056,1193852),rt3,rt0,rt0,rt3,rt0,rt3,rt4,rt1,(98078636,2773657),(79388752,3455680),rt3,(201873672,1270021),(142270774,1869488),(143078328,1857319)] [rt612,rt612,rt612,rt612,rt612,rt612,(76007040,3616193),(76007040,3616193),(234176541,1084719),(234176541,1084719),(176115048,1483497),rt364,rt364,rt364,(176115048,1483497),rt364,rt364,rt364,(176115048,1483497),rt364,rt364,(119662723,2249398),(119662723,2249398),(142270774,1869488),(143078328,1857319)],
quote90 11937 103892825714 5796428687 130396745 2048409 0 0 0 0 0 0 [rt10,rt0,rt2,rt0,rt1,rt4,rt1,rt903,rt2,rt2,rt2,rt8,rt0,rt0,rt0,rt2,rt0,rt2,rt2,rt904,rt287,rt4,rt495,rt117,rt130] [rt7,rt7,rt7,rt7,rt7,rt7,rt118,rt118,rt0,rt1,rt288,rt19,rt19,rt19,rt0,rt19,rt19,rt19,rt0,rt19,rt19,rt119,rt119,rt117,rt130],
quote90 11937 105152783243 5155012599 137160420 1946492 0 0 0 0 0 0 [rt2,rt0,rt2,rt1,rt0,(163484160,1610064),rt0,(114761620,2345471),rt0,rt0,rt0,rt1,rt0,rt1,rt1,rt0,rt2,rt3,rt4,(98721465,2755010),(79844735,3434036),rt3,(202144163,1267779),rt905,rt906] [rt236,rt236,rt236,rt236,rt236,rt236,rt907,rt907,rt1,rt1,rt606,rt144,rt144,rt144,rt606,rt144,rt144,rt144,rt606,rt144,rt144,rt908,rt908,rt905,rt906],
quote90 11937 103892825714 5886154935 140498418 1896194 0 0 0 0 0 0 [rt0,rt6,rt10,rt6,rt6,rt2,rt2,rt6,rt4,rt0,rt4,rt4,rt0,rt6,rt4,rt8,rt6,rt0,rt0,(99648250,2728128),rt287,rt0,rt0,rt117,rt130] [rt7,rt7,rt7,rt7,rt7,rt7,rt118,rt118,rt4,rt6,rt4,rt19,rt19,rt19,rt6,rt19,rt19,rt19,rt8,rt19,rt19,rt119,rt119,rt117,rt130],
quote90 11937 110077136914 4906758222 186126165 1400529 0 0 0 0 0 0 [rt6,rt8,rt8,rt8,rt1,rt1,rt2,rt2,rt0,rt2,rt4,rt2,rt0,rt0,rt4,rt0,rt6,rt8,rt8,(112316660,2403804),(85050947,3217849),rt3,(205232518,1248271),(143154988,1856164),(143683249,1848204)] [rt613,rt613,rt613,rt613,rt613,rt613,(88567984,3084166),(88567984,3084166),rt1,rt2,rt0,rt365,rt365,rt365,rt4,rt365,rt365,rt365,(188675992,1379398),rt365,rt365,(121653714,2211147),(121653714,2211147),(143154988,1856164),(143683249,1848204)],
quote90 11937 122404150569 1749442210 202924386 1261313 0 0 0 0 0 0 [rt3,rt0,rt3,rt1,rt2,rt1,rt0,(176313057,1481856),rt2,rt0,(267669938,931748),rt0,rt2,rt0,rt0,rt3,rt0,rt4,rt0,(122183425,2200970),(98083531,2773515),rt3,rt1,(145190167,1825497),(145075585,1827224)] [rt2,rt2,rt2,rt2,rt2,rt2,(117479310,2291346),(117479310,2291346),rt4,rt1,(217587318,1178459),rt366,rt366,rt366,(217587318,1178459),rt366,rt366,rt366,rt1,rt366,rt366,(126236347,2123105),(126236347,2123105),(145190167,1825497),(145075585,1827224)],
quote90 11937 103892825714 5750287353 135210282 1975877 0 0 0 0 0 0 [rt1,rt2,rt3,rt8,rt10,rt105,rt0,(113341149,2379361),rt0,rt0,rt6,rt0,rt0,rt0,rt2,rt4,rt0,rt2,rt0,(98180015,2770716),rt287,rt0,rt495,rt117,rt130] [rt7,rt7,rt7,rt7,rt7,rt7,rt118,rt118,rt4,rt8,rt0,rt19,rt19,rt19,rt0,rt19,rt19,rt19,rt0,rt19,rt19,rt119,rt119,rt117,rt130],
quote90 11937 104680470237 5698252896 143514177 1850752 0 0 0 0 0 0 [rt0,rt0,rt2,rt3,rt2,(171057324,1525413),(241764131,1041845),(119389665,2254644),rt1,rt3,rt0,rt1,rt0,rt3,rt3,rt3,rt2,rt0,rt0,(100485567,2703840),(81096078,3379247),rt3,(202886467,1261627),(142537392,1865470),(143260730,1854571)] [rt614,rt614,rt614,rt614,rt614,rt614,(79794550,3436419),(79794550,3436419),rt1,(239923427,1052246),(179902558,1452108),rt367,rt367,rt367,(179902558,1452108),rt367,rt367,rt367,(179902558,1452108),rt367,rt367,(119647475,2249691),(120263068,2237864),(142537392,1865470),(143260730,1854571)],
quote90 11937 108667143405 3082003328 156026129 1695286 0 0 0 0 0 0 [rt1,rt0,rt1,rt0,rt3,rt2,rt0,(128503309,2079552),rt2,rt1,(227746334,1121054),rt2,rt0,rt0,rt0,rt3,rt0,rt1,rt4,(103959474,2603190),(83560249,3278684),rt3,(204348228,1253268),(142922199,1859672),(143523990,1850604)] [rt615,rt615,rt615,rt615,rt615,rt615,(85261037,3209275),(85261037,3209275),rt1,rt0,(185369045,1406804),rt368,rt368,rt368,(185369045,1406804),rt368,rt368,rt368,(185369045,1406804),rt368,rt368,(121129542,2221218),(121129542,2221218),(142922199,1859672),(143523990,1850604)],
quote90 11937 104594463924 2210145081 134163263 1991654 0 0 0 0 0 0 [rt3,rt3,rt3,rt1,(216866715,1182530),(159911791,1650885),(227971533,1119781),(112578506,2397556),rt3,rt0,rt2,rt0,rt1,rt0,rt0,rt3,rt0,rt2,rt0,(97889313,2779148),(79254459,3462054),rt1,(201794008,1270681),(142249803,1869804),(143063981,1857535)] [rt616,rt616,rt616,rt616,rt616,rt616,(75709124,3630334),(75709124,3630334),rt1,(233724506,1087273),(175817132,1485966),rt369,rt369,rt369,(175817132,1485966),rt369,rt369,rt369,(175817132,1485966),rt369,rt369,(119615501,2250305),(119615501,2250305),(142249803,1869804),(143063981,1857535)],
quote90 11937 104552652951 3250350742 142052939 1872770 0 0 0 0 0 0 [rt0,rt0,rt2,rt2,rt0,(169315647,1543429),rt0,(118325307,2275093),rt1,rt2,rt0,rt2,rt1,rt0,rt0,rt1,rt1,rt2,rt1,(100079859,2715608),(80808294,3390992),rt0,(202715752,1263042),(142492451,1866147),(143229985,1855034)] [rt132,rt132,rt132,rt132,rt132,rt132,(79156133,3466721),(79156133,3466721),rt0,rt2,(179264141,1457399),rt370,rt370,rt370,(179264141,1457399),rt370,rt370,rt370,(179264141,1457399),rt370,rt370,(119599958,2250604),(120161875,2239808),(142492451,1866147),(143229985,1855034)]]
private theorem success : checkAll p_31_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨16966665002546652,35437660713483980,30793656673287492,43022327698423416,25626328714949888,39347014853524144,37554011383588336,45032372836361184⟩,⟨16966664785747600,32039480582571356,26369019121851372,37977982731616864,22765546736017624,35242574427688836,31303037151521196,40316212656134128⟩,⟨10280326133184686,24222312245764476,23050540629717516,30379152668994124,20705047130938908,28395380910081324,26473526520989224,32833529852491464⟩,⟨10280311377912734,22779179629716720,23050525874445564,29620562281586520,19218264947116796,27599349149599888,26473511765717272,32175198962906120⟩,⟨7875353088726381,21189288289964660,21889581553428888,28094324057636896,17474514147746114,25987944540857708,25380366094764844,30706150890318428⟩,⟨7011066242181914,21189288097150548,19086735667674276,26713316711288336,16383700198225216,25442642501351204,23263688711993268,29416010255302656⟩,⟨5574273728657055,18550724317649988,19086719901542316,25294004472914300,15349268731621214,23356304725534976,22942368865529076,28042051784033324⟩,⟨5574273512746267,18550724101739200,17397663914020872,24451094237595476,14534685598796746,22955839475633772,21610267197974892,27205896606792344⟩,⟨595820673829114,16915875508453172,15204659512234648,23281984047663700,10962852163135956,21823456124008228,19592789515657196,25915159069533408⟩,⟨595818519015114,15076993935653364,15204657357420648,22371860818435156,10962850008321956,20599723945433972,19592787360843164,25202777246677016⟩,⟨595818384986454,15076993801624704,15204657223391988,22371860684406496,10962849874293296,20599723811405312,19592787226814504,25202777112648356⟩,⟨260677200103541,13284070578875302,15204641433178752,21484476846639084,10888848827987694,19406571248025828,19592771436601268,24508191146093792⟩,⟨260670362001773,13284063740773534,12713973889564450,20117735630576684,10101570017450064,18953045841838836,17740026612557770,23395678866135952⟩,⟨260670121912725,7952022008651120,7732652238450331,13432699870939154,6165209915181698,12378251885910470,11903847136035516,16640907524139942⟩,⟨4535387778,4511347763648333,3919245278432216,8430588506692771,4590665844924014,9149211583585592,8509906587968452,13068452326630030⟩]
private theorem credit : claim92 p_31_3_1_0_0 mn introIndices startCap (flat92 46228419719552864) qs92 = true := by decide +kernel
private theorem amount : price p_31_3_1_0_0 lg 46228419719552864 ≤ 89525411410549456 := by decide +kernel
theorem cert : Cert p_31_3_1_0_0 vx1 89525411410549456 := approve _ lg mn tickets _ success 46228419719552864 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_31_3_1_0_0 89525411410549456 ≤ 93122696195815157 := by decide +kernel
end p_31_3_1_0_0_v
namespace p_31_3_3_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![356018980813,100238645344,168079012,587947141],
vx0,
![1359625491238,0,25681312898,0],
![1249854062849,0,0,0],
vx0,
![0,122205742746,0,512663874],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,684223909392,146158622768,0],
![13686868686681,0,0,1879714270],
![0,419643471006,38949546780,0],
![29938890983030,0,0,0],
![22461283544191,112647146593,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1150808795439,94560398452,17339097392,549686446]
  | some i => match i.val with
    | 1 => ![339162335893,51041126173,8669967011,546762936]
    | 3 => ![693581342799,59423138920,14009949175,259446018]
    | 4 => ![554279434260,53828834459,11911107565,328445965]
    | 5 => ![1021234710198,91976459540,15386820603,605478960]
    | 7 => ![1082221329198,91976459540,15573434278,577208640]
    | 9 => ![1073996104539,92932261430,16181770812,581021148]
    | 10 => ![1063100678979,91976459540,15386820603,586072020]
    | 12 => ![1077617222198,93000477330,16236326753,579342936]
    | 13 => ![1152087060779,92055193398,16578821642,558855781]
    | 15 => ![1325822632198,96031325598,17885420842,514412911]
    | 16 => ![1822338233289,103445948474,20909475500,431533641]
    | 17 => ![1111929284198,92725343848,16016275786,565181700]
    | 18 => ![1268063847198,92927971710,16178301544,549099571]
    | 23 => ![1209200474599,95990372538,18218876988,537917646]
    | 24 => ![1067776210269,92401275400,15757091420,583904760]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt2,rt826,rt0,rt827,rt828,rt829,(112678790,2395164),(55643818,4987424),rt2,rt3,rt895,rt3,rt4,rt3,rt3,rt0,rt1,rt0,rt0,rt896,rt897,rt0,rt0,rt116,rt82] [rt52,rt52,rt52,rt52,rt52,rt52,rt617,rt617,rt909,rt909,rt235,rt49,rt49,rt49,rt235,rt49,rt49,rt49,rt235,rt49,rt49,rt600,rt600,rt116,rt82],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt2,rt1,rt1,(214942524,1193403),rt830,rt831,(179428568,1456036),(88606671,3082825),rt2,rt0,rt0,rt1,rt0,rt4,rt0,rt3,rt2,rt0,rt1,(94201370,2888929),(74482378,3690560),rt0,(198963182,1294142),rt618,rt619] [rt53,rt53,rt53,rt53,rt53,rt53,rt620,rt620,rt1,(224919045,1137030),rt621,rt145,rt145,rt145,rt621,rt145,rt145,rt145,rt621,rt145,rt145,(117937500,2282543),(117937500,2282543),rt618,rt619],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [(241747318,1041940),(194957503,1327339),(237007164,1068724),rt0,rt2,rt832,(153193047,1727659),(75650858,3633099),rt0,rt0,(195550274,1322427),rt0,rt0,rt0,rt0,rt3,(249583912,997658),rt4,rt2,(89262919,3060081),(71826785,3835616),rt1,(197387869,1307197),rt622,rt623] [rt54,rt54,rt54,rt54,rt54,rt54,rt624,rt624,(213127800,1203658),rt1,rt625,rt146,rt146,rt146,rt625,rt146,rt146,rt146,rt625,rt146,rt146,(117003717,2300483),(117003717,2300483),rt622,rt623],
quote90 11937 91975669838 5896726121 124540803 2155680 0 0 0 0 0 0 [rt4,rt6,rt8,rt4,rt6,(155422367,1702185),(194436197,1331660),(96017846,2833433),rt6,rt0,rt2,rt2,rt4,rt0,rt6,rt2,rt8,rt8,rt4,(97026336,2804180),(76001469,3616458),rt3,(199864316,1286674),rt116,(142716448,1862772)] [rt7,rt7,rt7,rt7,rt7,rt7,(58244673,4757833),(58244673,4757833),rt0,rt4,(168600740,1551598),rt371,rt371,rt371,(168600740,1551598),rt371,rt371,rt371,rt2,rt371,rt371,(118471656,2272281),(118471656,2272281),rt116,(142716448,1862772)],
quote90 11937 91975669838 6099475411 131978186 2024579 0 0 0 0 0 0 [rt0,rt2,rt0,rt0,rt2,rt492,(196768870,1312327),(97169783,2800019),rt2,rt0,rt2,rt3,rt3,rt3,rt0,rt0,rt0,rt4,rt0,(97465427,2791444),(77164092,3561274),rt1,(200553990,1280958),(141923369,1874722),(142840657,1860900)] [rt7,rt7,rt7,rt7,rt7,rt7,rt626,rt626,(232712439,1092992),(232712439,1092992),rt627,rt147,rt147,rt147,rt627,rt147,rt147,rt147,rt627,rt147,rt147,(118880468,2264427),(118880468,2264427),(141923369,1874722),(142840657,1860900)],
quote90 11937 92931478621 5769466349 130975129 2039694 0 0 0 0 0 0 [rt2,rt0,rt0,rt0,rt0,(163452169,1610430),rt1,(100924947,2691095),rt1,rt0,rt1,rt1,rt0,rt3,rt3,rt0,rt3,rt2,rt3,(98896807,2749924),(77007293,3568716),rt3,(200460976,1281729),(141898883,1875091),(142823905,1861153)] [rt628,rt628,rt628,rt628,rt628,rt628,(60475980,4580118),(60475980,4580118),rt1,rt1,(170832047,1527280),rt372,rt372,rt372,(170832047,1527280),rt372,rt372,rt372,(170832047,1527280),rt372,rt372,(118825333,2265486),(118825333,2265486),(141898883,1875091),(142823905,1861153)],
quote90 11937 91975669838 6184169404 129646404 2059715 0 0 0 0 0 0 [rt10,rt1,rt4,rt4,rt2,rt8,rt2,(96017846,2833433),rt1,rt8,rt0,rt6,rt1,rt0,rt2,rt1,rt0,rt1,rt1,(97026336,2804180),(76799584,3578575),rt0,(200337762,1282750),(141866448,1875580),(142801714,1861487)] [rt7,rt7,rt7,rt7,rt7,rt7,(60015202,4616569),(60015202,4616569),rt0,rt2,(170371269,1531367),rt373,rt373,rt373,(170371269,1531367),rt373,rt373,rt373,(170371269,1531367),rt373,rt373,(118752297,2266889),(118752297,2266889),(141866448,1875580),(142801714,1861487)],
quote90 11937 92999692178 5616876489 131416704 2033040 0 0 0 0 0 0 [rt2,rt2,rt2,rt1,rt1,rt2,rt0,(101261712,2681327),rt2,rt2,rt1,rt3,rt3,rt0,rt2,rt0,rt0,rt3,rt1,(99025174,2746201),(77076320,3565440),rt0,rt0,(141909663,1874929),(142831280,1861042)] [rt629,rt629,rt629,rt629,rt629,rt629,(60629110,4568004),(60629110,4568004),rt0,rt0,(170985177,1526011),rt374,rt374,rt374,(170985177,1526011),rt374,rt374,rt374,(170985177,1526011),rt374,rt374,(118849605,2265020),(118849605,2265020),(141909663,1874929),(142831280,1861042)],
quote90 11937 92054330911 6261551373 140498418 1896194 0 0 0 0 0 0 [rt2,rt8,rt8,rt8,rt4,rt2,rt4,(103375878,2620002),rt4,rt0,rt8,rt4,rt4,rt8,rt2,rt6,rt6,rt1,rt1,(99831044,2722825),(78495987,3498055),rt2,(201344078,1274410),(142131359,1871588),rt82] [rt12,rt12,rt12,rt12,rt12,rt12,rt630,rt630,rt4,rt8,rt6,rt148,rt148,rt148,rt4,rt148,rt148,rt148,rt6,rt148,rt148,(119035264,2261453),(119348801,2255429),(142131359,1871588),rt82],
quote90 11937 96030440433 5448067485 151571292 1746190 0 0 0 0 0 0 [rt6,rt6,rt6,rt8,rt0,(180660755,1445824),rt0,(111441305,2424688),rt0,rt1,rt2,rt0,rt6,rt2,rt6,rt0,rt8,rt8,rt4,(102905395,2633649),(81808011,3350193),rt3,(203308790,1259141),(142648568,1863795),(143336790,1853424)] [rt631,rt631,rt631,rt631,rt631,rt631,(71125836,3873903),(71125836,3873903),rt2,rt2,rt2,rt375,rt375,rt375,(181481903,1439019),rt375,rt375,rt375,(181481903,1439019),rt375,rt375,(120513404,2233055),(120513404,2233055),(142648568,1863795),(143336790,1853424)],
quote90 11937 103445159031 2880257628 177198873 1474515 0 0 0 0 0 0 [rt1,rt1,rt3,rt1,rt1,rt1,rt3,(130108308,2052755),rt9,rt0,rt1,rt0,rt2,rt0,rt0,rt3,rt4,rt1,rt4,(110020818,2458578),(91273385,2990404),rt1,(208923704,1227413),(144126689,1841522),(144348023,1838187)] [rt632,rt632,rt632,rt632,rt632,rt632,(92123706,2960935),(92123706,2960935),rt1,rt1,(202479773,1264998),rt376,rt376,rt376,(202479773,1264998),rt376,rt376,rt376,(202479773,1264998),rt376,rt376,(123269865,2180097),(123841703,2169111),(144126689,1841522),(144348023,1838187)],
quote90 11937 92724552991 6118409135 135601106 1969988 0 0 0 0 0 0 [rt2,rt4,rt1,rt4,rt4,(161780501,1629532),rt0,(99903373,2720727),rt4,rt0,rt10,rt0,rt2,rt2,rt2,rt6,rt0,rt1,rt0,(98507407,2761219),(77730432,3534392),rt2,(200889947,1278174),(142011810,1873390),(142901162,1859989)] [rt633,rt633,rt633,rt633,rt633,rt633,(62080184,4455989),(62080184,4455989),rt8,rt2,rt2,rt377,rt377,rt377,rt2,rt377,rt377,rt377,rt2,rt377,rt377,(119079610,2260601),(119079610,2260601),(142011810,1873390),(142901162,1859989)],
quote90 11937 92927140820 6088461471 137104179 1947339 0 0 0 0 0 0 [rt4,rt0,rt6,rt1,rt0,(163417125,1610830),(204329711,1253372),(100903532,2691716),rt3,rt1,rt0,rt3,rt1,rt9,rt3,rt1,rt2,rt2,rt0,(98888644,2750161),(80706919,3395129),rt1,(202655616,1263541),(142476620,1866386),(143219155,1855197)] [rt634,rt634,rt634,rt634,rt634,rt634,(68683186,4016335),(68683186,4016335),(236110570,1073791),rt1,(179039253,1459263),rt378,rt378,rt378,(179039253,1459263),rt378,rt378,rt378,(179039253,1459263),rt378,rt378,(119359736,2255219),(120126228,2240493),(142476620,1866386),(143219155,1855197)],
quote90 11937 95989588438 3780750990 147463463 1793130 0 0 0 0 0 0 [rt3,rt1,rt1,rt1,(249573614,997716),rt0,(229836904,1109241),(113499676,2375579),rt3,rt0,rt1,rt1,rt2,rt2,rt2,rt1,rt0,rt2,rt0,(103689998,2610891),(79584774,3446376),(300516329,816262),(201989953,1269057),(142301385,1869026),(143099270,1857003)] [rt635,rt635,rt635,rt635,rt635,rt635,(66193833,4171378),(66193833,4171378),rt1,(247574477,1009013),(176549899,1479893),rt379,rt379,rt379,(176549899,1479893),rt379,rt379,rt379,(176549899,1479893),rt379,rt379,(119731650,2248074),(119731650,2248074),(142301385,1869026),(143099270,1857003)],
quote90 11937 92400483578 3004597343 130216590 2051124 0 0 0 0 0 0 [rt1,(254146583,979295),rt3,rt892,(215850524,1188272),rt2,(199064584,1293301),(98303469,2767135),rt9,rt0,rt2,rt1,rt2,rt2,rt2,rt3,rt2,rt0,rt0,(97897561,2778909),(76888717,3574344),(296627252,829935),(200390636,1282312),(141880367,1875370),(142811237,1861344)] [rt41,rt41,rt41,rt41,rt41,rt41,(60212932,4600927),(60212932,4600927),rt910,rt910,(170568999,1529461),rt380,rt380,rt380,(170568999,1529461),rt380,rt380,rt380,(170568999,1529461),rt380,rt380,(118783638,2266287),(118783638,2266287),(141880367,1875370),(142811237,1861344)],
quote90 11937 94559613227 3806482453 140342529 1898543 0 0 0 0 0 0 [rt1,rt0,rt1,rt1,rt1,rt0,rt2,(108068938,2505146),rt0,rt0,rt1,rt0,rt2,rt4,rt0,rt3,rt2,rt1,rt1,(101619928,2670936),(78471619,3499212),rt3,(201329623,1274530),(142127554,1871646),(142980346,1858795)] [rt234,rt234,rt234,rt234,rt234,rt234,(63724423,4340162),(63724423,4340162),(242631895,1036941),(242631895,1036941),(174080490,1500359),rt381,rt381,rt381,(174080490,1500359),rt381,rt381,rt381,(174080490,1500359),rt381,rt381,(119340232,2255594),(119340232,2255594),(142127554,1871646),(142980346,1858795)]]
private theorem success : checkAll p_31_3_3_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨13831907962011010,32302903672948336,27658899632751848,39887570657887776,22491571674414248,36212257812988504,34419254343052692,41897615795825536⟩,⟨13831906707391962,28904722504215720,23234261043495732,34843224653261216,19630788657661984,32107816349333192,28168279073165560,37181454577778496⟩,⟨13831906267652486,21621646502994680,19915782602778452,27244394642055056,17620509141828898,25260622883142252,23338768494050156,29698771825552400⟩,⟨10041409025248542,20815338232699824,19915780777896208,26485817185037164,17392649527755782,24469802267492484,23338766669167912,29040453866356764⟩,⟨7514583960626456,19327267827273404,19018107929459200,25085984606629092,15720625904658214,23136686216841396,22361532473193960,27598280148814084⟩,⟨7473347243222253,19327267616027096,16717402924446346,23934241039511644,14788120927044662,22703797552235096,20542902309172984,26390992956666244⟩,⟨5319661651287416,17121266580703442,16717400523523598,22591194774126076,13905989906705410,20914588241829552,20248630724809728,25094093832131104⟩,⟨5319660836876956,17121265766292982,15292682350083636,21907452935537788,13190461737676784,20598477288991920,19108873353298504,24349637995316680⟩,⟨121641155928434,15980979425688240,13867955335947964,21061592131288392,9872551702732730,19625346281808112,17323034938605018,23213274381985360⟩,⟨121640820854162,14194011398246668,13867955000873692,20251041171387032,9872551367658458,18526439515288728,17323034603530746,22549585095544288⟩,⟨121640682163338,14194011259555844,13867954862182868,20251041032696208,9872551228967634,18526439376597904,17323034464839922,22549584956853464⟩,⟨121638379413614,12451715456748000,13867952559433144,19460751870740068,9872548926217908,17455003303189196,17323032162090198,21902485926521112⟩,⟨121632137373856,12451709214708242,11576893954056796,18292572893034968,9150253014044498,17084383146598238,15747620583700246,20948739270403240⟩,⟨121631903040699,7403525249437456,6994788993050464,12287232564334038,5538804429043085,11263003531963220,10663119590123060,15010476784293138⟩,⟨1752323914,4350469882004471,3342767095150307,7693235224830862,4094224918373150,8493519946241994,7436990261199542,11836285289068386⟩]
private theorem credit : claim92 p_31_3_3_0_0 mn introIndices startCap (flat92 43093667620433816) qs92 = true := by decide +kernel
private theorem amount : price p_31_3_3_0_0 lg 43093667620433816 ≤ 84797232848024268 := by decide +kernel
theorem cert : Cert p_31_3_3_0_0 vx1 84797232848024268 := approve _ lg mn tickets _ success 43093667620433816 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_31_3_3_0_0 84797232848024268 ≤ 88394517633289969 := by decide +kernel
end p_31_3_3_0_0_v
namespace p_31_8_0_0_0_v
private def lg : Ledger := ⟨vx1,![643487892871,80859221157,694637776,393372705],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![324814427259,31120599831,3131697744,194125389],
vx0,
![1460453045591,273308065,13881773194,0],
![0,24591179551,0,0],
![0,0,5979888351,0],
![0,114802194139,0,966780775],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,31289751788,149557609543,1823028853],
![14485249214657,690472182082,0,0],
![0,546409699626,547550446,0],
![29925221619630,0,37340665324,0],
vx19] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1938076835297,114304853692,18469751799,464364934]
  | some i => match i.val with
    | 1 => ![339162338038,51041126939,8669967148,546763034]
    | 3 => ![767009209252,58285707578,12759173073,272305350]
    | 4 => ![603370988662,54961492473,11187855177,358134750]
    | 5 => ![1614577607144,113686544529,15386827405,571524999]
    | 7 => ![1614577607144,113673906740,15573434325,562668015]
    | 9 => ![1689375483672,113552214094,17626467493,537388684]
    | 10 => ![1614577607144,113686544529,15386827405,571524999]
    | 12 => ![1715379431333,113530871908,17930464453,528800006]
    | 13 => ![1614577607144,113673906740,16578821881,562667710]
    | 15 => ![1832262696285,113793743086,20292083374,493614924]
    | 16 => ![2507994251672,123640307688,23901023197,360020124]
    | 17 => ![1614577607144,113673906740,15954821725,562667710]
    | 18 => ![1734952235213,113514817554,18159276134,522335580]
    | 23 => ![1841104323736,113836445940,17569401624,491170806]
    | 24 => ![1683267574037,113557225340,16041437833,540454215]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(187292045,1390867),rt2,(183619641,1421302),(141887898,1875257),(128282213,2083800),(94591906,2875394),rt2,(77137618,3562530),rt1,rt3,(166793592,1572248),rt3,rt1,rt1,rt1,rt1,rt2,rt1,rt0,(76136340,3610056),(52766464,5266335),rt3,rt911,rt116,rt82] [rt24,rt24,rt24,rt24,rt24,rt24,(55293268,5018850),(55293268,5018850),rt912,rt912,rt326,rt83,rt83,rt83,rt326,rt83,rt83,rt83,rt326,rt83,rt83,rt382,rt382,rt116,rt82],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt1,rt1,rt0,rt1,(184298733,1415674),(135897016,1965529),rt1,(102379630,2648900),rt1,rt0,(187871973,1386061),rt2,rt2,rt2,rt0,rt1,rt4,rt1,rt2,(85758001,3188994),(60922762,4544774),rt3,(199948134,1285979),rt913,rt914] [rt636,rt636,rt636,rt636,rt636,rt636,(73387100,3750387),(73387100,3750387),(171097784,1525078),rt0,rt637,rt209,rt209,rt209,rt637,rt209,rt209,rt209,rt637,rt209,(75934144,3619653),(118521340,2271327),(118521340,2271327),rt913,rt914],
quote90 11937 54960708588 8041202323 169512903 1541175 169512903 1541175 124663394 2153325 99007514 2746713 [rt1,rt0,rt1,(180037718,1450988),rt836,rt638,rt0,(92680137,2941651),rt1,rt0,(179772397,1453187),rt0,rt2,rt2,rt2,rt0,rt0,rt0,rt1,(82060782,3339878),(57803228,4796801),(291363991,848441),(198097608,1301315),(141236036,1885079),(142370428,1867986)] [rt13,rt13,rt13,rt13,rt13,rt13,(66434366,4156397),(66434366,4156397),(162336769,1623175),rt4,(128229983,2084803),rt496,rt496,rt496,(128229983,2084803),rt496,rt496,rt496,(128229983,2084803),rt496,(72045957,3823644),(117424422,2292401),(117424422,2292401),(141236036,1885079),(142370428,1867986)],
quote90 11937 113685742759 5125785772 130396771 2048409 0 0 0 0 0 0 [rt2,rt4,rt2,rt4,rt2,rt837,rt1,rt8,rt4,rt4,rt0,rt2,rt4,rt0,rt6,rt4,rt6,rt6,rt8,(90306275,3023922),rt838,rt3,rt915,rt289,rt290] [rt7,rt7,rt7,rt7,rt7,rt7,rt916,rt916,(182024041,1434526),rt2,rt237,rt210,rt210,rt210,rt4,rt210,rt210,rt210,rt237,rt210,rt839,rt291,rt291,rt289,rt290],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt2,rt0,rt1,rt1,rt0,rt492,rt2,(115463726,2330070),rt2,rt1,(198797868,1295512),rt3,rt2,rt3,rt0,rt4,rt0,rt1,rt2,(90745350,3008705),rt838,(297194862,827940),rt915,rt289,rt290] [rt7,rt7,rt7,rt7,rt7,rt7,rt639,rt639,(182024041,1434526),rt2,rt237,rt497,rt497,rt497,rt237,rt497,rt497,rt497,rt237,rt497,rt839,rt291,rt291,rt289,rt290],
quote90 11937 113551422590 5017521047 149376771 1771267 0 0 0 0 0 0 [rt2,rt1,rt2,rt1,rt4,(178045063,1467502),rt4,(128136770,2086594),rt0,rt1,rt1,rt3,rt2,rt3,rt3,rt1,rt3,rt0,rt3,(95576016,2846249),(66239186,4168553),rt1,rt1,(142553402,1865229),(143271684,1854405)] [rt640,rt640,rt640,rt640,rt640,rt640,(85180991,3212542),(85180991,3212542),(186028631,1401338),(186028631,1401338),(146944209,1799067),rt383,rt383,rt383,(146944209,1799067),rt383,rt383,rt383,(146944209,1799067),rt383,rt383,(120390748,2235411),(120390748,2235411),(142553402,1865229),(143271684,1854405)],
quote90 11937 113685742759 5477802941 130396771 2048409 0 0 0 0 0 0 [rt6,rt1,rt0,rt2,rt1,rt8,rt0,(114311831,2356202),rt2,rt8,rt4,rt10,rt0,rt1,rt1,rt1,rt4,rt0,rt0,(90306275,3023922),rt838,rt0,rt915,rt289,rt290] [rt7,rt7,rt7,rt7,rt7,rt7,rt916,rt916,(182024041,1434526),rt0,rt237,rt210,rt210,rt210,rt237,rt210,rt210,rt210,rt237,rt210,rt839,rt291,rt291,rt289,rt290],
quote90 11937 113530086433 4836643073 151953016 1741828 0 0 0 0 0 0 [rt0,rt2,rt0,rt1,rt0,rt0,rt1,(130013294,2054187),rt1,rt4,(210947507,1215978),rt1,rt1,rt2,rt0,rt0,rt1,rt9,rt0,(96291303,2825501),(66734917,4137678),rt3,(203395938,1258649),(142630816,1864062),(143324645,1853607)] [rt641,rt641,rt641,rt641,rt641,rt641,(86280716,3167662),(86280716,3167662),(187420862,1389800),(187420862,1389800),(148043934,1786497),rt384,rt384,rt384,(148043934,1786497),rt384,rt384,rt384,(148043934,1786497),rt384,rt384,(120565062,2232062),(120565062,2232062),(142630816,1864062),(143324645,1853607)],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt0,rt6,rt6,rt10,rt2,rt115,rt4,(121669821,2210838),rt4,rt2,rt10,rt6,rt2,rt6,rt0,rt4,rt6,rt0,rt0,(93110968,2926719),rt838,rt4,rt2,rt289,rt290] [rt7,rt7,rt7,rt7,rt7,rt7,rt639,rt639,rt12,rt10,rt237,rt498,rt498,rt498,rt8,rt498,rt498,rt498,rt6,rt498,rt839,rt291,rt291,rt289,rt290],
quote90 11937 113792955422 4763563914 171966737 1517877 0 0 0 0 0 0 [rt8,rt10,rt4,rt2,rt1,rt1,rt2,rt8,rt1,rt0,rt0,rt0,rt8,rt0,rt4,rt1,rt6,rt2,rt8,(101848054,2664319),(68963133,3998899),rt3,(204717728,1251180),(142978776,1858819),rt82] [rt642,rt642,rt642,rt642,rt642,rt642,(91223763,2992124),(91223763,2992124),rt4,rt0,(152986980,1730013),rt385,rt385,rt385,(152986980,1730013),rt385,rt385,rt385,rt2,rt385,rt385,(121348567,2217010),(121348567,2217010),(142978776,1858819),rt82],
quote90 11937 123639386368 1675766156 202550972 1264408 0 0 0 0 0 0 [rt0,rt2,rt2,rt0,rt0,rt0,rt1,(166868595,1571391),rt0,rt1,(241723583,1042074),rt2,rt0,rt2,rt0,rt1,rt1,rt2,rt0,(110339677,2450971),(81845005,3348683),rt3,(212359329,1208000),(144990420,1828507),(144938932,1829283)] [rt643,rt643,rt643,rt643,rt643,rt643,(119613703,2250340),(119613703,2250340),rt2,rt1,(181563969,1438339),rt499,rt499,rt499,(181563969,1438339),rt499,rt499,rt499,(181563969,1438339),rt499,(102011633,2659574),(125528333,2136708),(125878205,2129986),(144990420,1828507),(144938932,1829283)],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt1,rt8,rt1,rt2,rt12,rt105,rt1,(117817969,2284840),rt4,rt4,rt4,rt1,rt2,rt0,rt1,rt8,rt2,rt0,rt2,(91642732,2977604),rt838,rt0,rt915,rt289,rt290] [rt7,rt7,rt7,rt7,rt7,rt7,rt639,rt639,rt2,rt0,rt237,rt500,rt500,rt500,rt237,rt500,rt500,rt500,rt237,rt500,rt839,rt291,rt291,rt289,rt290],
quote90 11937 113514027169 5404980280 153892100 1719671 0 0 0 0 0 0 [rt2,rt3,rt0,(275140494,905482),rt2,(183426970,1422899),rt1,(131425713,2032904),rt3,rt1,rt0,rt1,rt2,rt3,rt1,rt3,rt4,rt2,rt4,(96829684,2809884),(67108044,4114439),rt3,(203617279,1257398),(142689084,1863184),(143364508,1853007)] [rt644,rt644,rt644,rt644,rt644,rt644,(87108455,3134749),(87108455,3134749),(188468764,1381115),(188468764,1381115),(148871673,1777038),rt386,rt386,rt386,(148871673,1777038),rt386,rt386,rt386,(148871673,1777038),rt386,rt386,(120696264,2229542),(120696264,2229542),(142689084,1863184),(143364508,1853007)],
quote90 11937 113835661526 2797130578 148893163 1776793 0 0 0 0 0 0 [rt1,rt0,rt3,rt0,rt4,rt0,rt0,(127784512,2093362),rt1,rt0,(209086359,1226494),rt0,rt0,rt4,rt4,rt9,rt2,rt1,rt2,(95441744,2850144),(69131686,3988402),rt3,(204817715,1250615),(143005097,1858423),(143580704,1849749)] [rt645,rt645,rt645,rt645,rt645,rt645,(91597679,2979165),(91597679,2979165),rt2,rt2,(153360897,1725741),rt501,rt501,rt501,(153360897,1725741),rt501,rt501,rt501,(153360897,1725741),rt501,(86165750,3172354),(121407835,2215871),(121407835,2215871),(143005097,1858423),(143580704,1849749)],
quote90 11937 113556433972 1626262119 135944316 1964816 0 0 0 0 0 0 [(320828702,744845),(258732812,963170),rt1,(243052032,1034567),rt1,rt917,rt0,(118352636,2274568),rt1,rt0,rt2,rt2,rt0,rt1,rt1,rt3,rt0,rt0,rt1,(91846535,2970541),(66122750,4175805),rt3,(203032797,1260700),(142535219,1865503),(143259244,1854593)] [rt84,rt84,rt84,rt84,rt84,rt84,(84836776,3226589),(84836776,3226589),(185701627,1404048),rt2,(146685908,1802959),rt502,rt502,rt502,(146685908,1802959),rt502,rt502,rt502,(146685908,1802959),rt502,(82415411,3325405),(120349806,2236198),(120349806,2236198),(142535219,1865503),(143259244,1854593)],
quote90 11937 114304050354 4306502804 156523249 1689605 0 0 0 0 0 0 [rt3,rt0,rt0,rt0,rt0,rt2,rt0,(133342229,2004026),rt0,rt0,(213727339,1200270),rt3,rt4,rt2,rt1,rt1,rt2,rt0,rt0,(97560215,2788694),(70980331,3881851),rt3,(205914342,1244418),(143293783,1854073),(143778204,1846773)] [rt85,rt85,rt85,rt85,rt85,rt85,(95581529,2846089),(95581529,2846089),rt0,rt0,(157461907,1678879),rt503,rt503,rt503,(157461907,1678879),rt503,rt503,rt503,(157461907,1678879),rt503,(88469901,3087565),(122057872,2203382),(122057872,2203382),(143293783,1854073),(143778204,1846773)]]
private theorem success : checkAll p_31_8_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23749594335430336,42220590046367664,37576586006171184,49805257031307104,32409258047833576,46129944186407824,44336940716472016,51815302169244880⟩,⟨23749593356363208,38822409153186960,33151947692466980,44760911302232464,29548475306633228,42025502998304432,38085965722136800,47099141226749744⟩,⟨14608783290685226,30168653574493700,29833469315210888,37162081354487496,27518266507750396,35178309595574688,33256455206482592,39616458537984832⟩,⟨14608781370835810,28558068590179896,29833467395361472,36403503802502432,24926391030604084,34385426022775040,33256453286633176,38958140483822024⟩,⟨12011282489059158,26756890560413180,28449402972933016,34769229422973312,22940724970348184,32529309238620604,32054340509854532,37467143312638944⟩,⟨10552022995755222,26756889932165780,25161778247910860,33166761022213884,21698742241954304,31873351942395092,29655498759410976,36103119636931744⟩,⟨9705476468217992,23741183976201308,25161776228542932,31677042477583284,20588014629169416,29499969917176292,29309825931466120,34655056233217148⟩,⟨9705476285747824,23741183793731140,23229738576032148,30685059982440372,19681136266619964,29020070906291540,27803777606194176,33733536071341740⟩,⟨4449081086056227,22356095981731588,21297699328548528,29508053819293748,15660999297084798,27679724716290776,25545403885451108,32298636028464168⟩,⟨4449080956135407,20338404032579740,21297699198627708,28582943324218540,15660999167163978,26325502003924216,25545403755530288,31537708333133428⟩,⟨4449080776530819,20338403852975152,21297699019023120,28582943144613952,15660998987559390,26325501824319628,25545403575925700,31537708153528840⟩,⟨3865462212129894,18371152794999684,21297697484797904,27680959004363204,15591264452849182,25005133272209812,25545402041700484,30795802243028948⟩,⟨3865461739331690,18371152322201480,18392324466555036,26129324163337748,14722686036293994,24513726838136784,23479411661806912,29556515007556708⟩,⟨1201895294786028,12432228145509290,12581579241960052,18749874880903744,10379796183803428,17275936823018408,17018664463521694,22165801344087144⟩,⟨1885291028,5116562389590515,6085694490775391,11202254995074878,6891651289237546,12060222614290440,12977343894721906,18145915219774800⟩]
private theorem credit : claim92 p_31_8_0_0_0 mn introIndices startCap (flat92 53011354882643360) qs92 = true := by decide +kernel
private theorem amount : price p_31_8_0_0_0 lg 53011354882643360 ≤ 96402915820771368 := by decide +kernel
theorem cert : Cert p_31_8_0_0_0 vx1 96402915820771368 := approve _ lg mn tickets _ success 53011354882643360 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_31_8_0_0_0 96402915820771368 ≤ 100330999053042381 := by decide +kernel
end p_31_8_0_0_0_v
namespace p_31_8_8_0_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![316281774105,31192869097,3048864158,197756172],
vx0,
![666013947592,0,12843679671,0],
vx0,
![0,103307841694,4694703969,0],
![0,0,0,1087110725],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,171897965401,9189585157,1804632329],
![14764453557401,579257656245,167449769876,0],
vx0,
![27564707872140,414991371949,0,0],
![22909134300221,138311210695,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1938076832471,114304837573,18469751748,464366235]
  | some i => match i.val with
    | 1 => ![339162328557,51041128462,8669967114,546763224]
    | 3 => ![767009209252,58285707578,12759173039,270022592]
    | 4 => ![649613274801,55817115410,11628541545,332517888]
    | 5 => ![1614577605483,113674024731,15386827398,567558638]
    | 7 => ![1614577605483,113673906740,15573434310,562667710]
    | 9 => ![1663988348541,115989832198,20114662790,545773552]
    | 10 => ![1614577605483,113674024731,15386827398,567558638]
    | 12 => ![1685629664541,116288571127,20447523800,538625784]
    | 13 => ![1614577605483,113673913053,16578821740,562667710]
    | 15 => ![1832263029042,116137038089,20278682190,493614924]
    | 16 => ![2507051801622,122012900991,23892041730,354350038]
    | 17 => ![1614577605483,113673906740,15954821718,562667710]
    | 18 => ![1732102057062,114667731073,18334337496,523277022]
    | 23 => ![1840853422541,114311660032,17568284246,491240226]
    | 24 => ![1683267563535,113673706874,16041437826,539405958]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,(143934115,1844424),rt0,(135210831,1975869),rt918,rt919,rt2,(73906013,3722043),rt0,rt3,rt920,rt3,rt0,rt3,rt1,rt0,rt4,rt2,rt0,rt921,rt922,rt3,rt923,rt387,rt50] [rt11,rt11,rt11,rt11,rt11,rt11,(52976808,5245733),(52976808,5245733),rt646,rt646,rt238,rt51,rt51,rt51,rt238,rt51,rt51,rt51,rt238,rt51,rt51,rt388,rt388,rt387,rt50],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt2,(209889050,1221958),rt4,rt924,rt925,rt926,(200774810,1279128),(99148025,2742637),rt0,rt0,rt0,rt2,rt2,rt2,rt0,rt3,rt0,rt4,rt4,(79059653,3471301),(44733687,6238729),rt3,(193502101,1339401),rt647,rt648] [rt86,rt86,rt86,rt86,rt86,rt86,(71070640,3876918),(71070640,3876918),rt649,rt649,rt327,rt109,rt109,rt109,rt327,rt109,rt109,rt109,rt327,rt109,(73357205,3752020),rt650,rt650,rt647,rt648],
quote90 11937 55816333041 8022729763 176189969 1482876 176189969 1482876 134217601 1990835 102907393 2633591 [rt927,(191653059,1354725),rt1,rt2,rt836,rt638,rt0,(92168819,2959371),rt1,rt2,(167369760,1565664),rt0,rt1,rt0,rt0,rt0,rt0,rt2,rt0,(76399343,3597573),(42495699,6573218),rt1,(192174514,1350403),rt651,rt652] [rt13,rt13,rt13,rt13,rt13,rt13,(66067846,4179225),(66067846,4179225),rt653,rt653,rt328,rt110,rt110,rt110,rt328,rt110,rt110,rt110,rt328,rt110,(69687208,3953802),rt654,rt654,rt651,rt652],
quote90 11937 113673213661 5126230689 130396771 2048409 0 0 0 0 0 0 [rt4,rt12,rt4,rt2,rt8,rt837,rt1,rt8,rt6,rt0,rt2,rt4,rt0,rt0,rt2,rt2,rt2,rt6,rt8,rt655,rt204,rt3,rt0,rt55,rt56] [rt7,rt7,rt7,rt7,rt7,rt7,rt928,rt928,rt104,rt104,rt31,rt33,rt33,rt33,rt31,rt33,rt33,rt33,rt31,rt33,rt205,rt57,rt57,rt55,rt56],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt0,rt2,rt0,rt2,rt2,rt492,rt2,(114952408,2340919),rt4,rt2,rt4,rt3,rt2,rt3,rt1,rt0,rt4,rt0,rt2,(85083911,3216504),rt204,rt3,rt278,rt55,rt56] [rt7,rt7,rt7,rt7,rt7,rt7,rt656,rt656,rt104,rt104,rt31,rt111,rt111,rt111,rt31,rt111,rt111,rt111,rt31,rt111,rt205,rt57,rt57,rt55,rt56],
quote90 11937 115989040049 4928628711 170463172 1530338 0 0 0 0 0 0 [rt1,rt0,rt0,rt0,rt0,rt0,rt4,(142984681,1858730),rt2,rt9,rt2,rt1,rt1,rt3,rt3,rt1,rt1,rt0,rt1,(95769155,2840646),(50447687,5515438),rt3,(196891679,1311310),rt929,rt930] [rt657,rt657,rt657,rt657,rt657,rt657,(83746509,3271083),(83746509,3271083),(141679189,1878402),(141679189,1878402),(111912539,2413445),rt389,rt389,rt389,(111912539,2413445),rt389,rt389,rt389,(111912539,2413445),rt389,rt389,(116709595,2306134),(116709595,2306134),rt929,rt930],
quote90 11937 113673213661 5478210593 130396771 2048409 0 0 0 0 0 0 [rt10,rt0,rt2,rt2,rt0,rt2,rt1,(113800513,2368402),rt0,rt6,(185433339,1406271),rt4,rt0,rt0,rt1,rt0,rt0,rt1,rt4,rt655,rt204,rt2,rt0,rt55,rt56] [rt7,rt7,rt7,rt7,rt7,rt7,rt928,rt928,rt104,rt104,rt31,rt33,rt33,rt33,rt31,rt33,rt33,rt33,rt31,rt33,rt205,rt57,rt57,rt55,rt56],
quote90 11937 116287783193 4731840060 173284029 1506960 0 0 0 0 0 0 [rt0,rt0,rt0,rt3,rt4,rt2,rt1,(145039380,1827769),rt2,rt0,(211519404,1212746),rt0,rt3,rt0,rt0,rt2,rt2,rt3,rt4,(96552357,2817929),(50860250,5470834),rt0,(197136413,1309281),rt658,rt659] [rt133,rt133,rt133,rt133,rt133,rt133,(84661733,3233733),(84661733,3233733),rt660,rt660,rt329,rt87,rt87,rt87,rt329,rt87,rt87,rt87,rt329,rt87,rt87,rt661,rt661,rt658,rt659],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt0,rt6,rt2,rt8,rt8,rt115,rt8,(121158503,2220661),rt6,rt0,rt12,rt8,rt1,rt4,rt0,rt4,rt6,rt0,rt2,(87449529,3122928),rt204,rt1,rt278,rt55,rt56] [rt7,rt7,rt7,rt7,rt7,rt7,rt656,rt656,rt104,rt6,rt31,rt211,rt211,rt211,rt31,rt211,rt211,rt211,rt31,rt211,rt205,rt57,rt57,rt55,rt56],
quote90 11937 116136247636 4673261844 171853167 1518818 0 0 0 0 0 0 [rt6,rt4,rt6,rt4,rt4,rt0,rt0,rt4,rt2,rt1,rt2,rt0,rt4,rt1,rt4,rt0,rt4,rt6,rt4,(96155083,2829452),(53655608,5179248),rt3,(198794636,1295539),rt931,rt932] [rt239,rt239,rt239,rt239,rt239,rt239,(90862922,3004630),(90862922,3004630),(150688436,1756278),rt2,rt662,rt504,rt504,rt504,rt662,rt504,rt504,rt504,rt662,rt504,(87987952,3104268),rt933,rt933,rt931,rt932],
quote90 11937 122012092783 1772826629 202474858 1265039 0 0 0 0 0 0 [rt3,rt0,rt0,rt1,rt2,rt0,rt0,(166301836,1577867),rt0,rt2,(229274650,1112418),rt1,rt2,rt1,rt0,rt3,rt1,rt1,rt0,(104657105,2586546),(66519509,4151094),rt1,(206425577,1241529),(136401145,1957933),(139974832,1904083)] [rt663,rt663,rt663,rt663,rt663,rt663,(119207442,2258145),(119207442,2258145),rt0,(186815902,1394813),(147566075,1791957),rt505,rt505,rt505,(147566075,1791957),rt505,rt505,rt505,(147566075,1791957),rt505,(109083012,2480952),(122360912,2197560),(122360912,2197560),(136401145,1957933),(139974832,1904083)],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt0,rt8,rt1,rt6,rt2,rt105,rt0,(117306650,2294663),rt4,rt4,rt4,rt0,rt1,rt2,rt0,rt6,rt0,rt1,rt2,(85981293,3179882),rt204,rt0,rt278,rt55,rt56] [rt7,rt7,rt7,rt7,rt7,rt7,rt656,rt656,rt104,rt104,rt31,rt112,rt112,rt112,rt31,rt112,rt112,rt112,rt31,rt112,rt205,rt57,rt57,rt55,rt56],
quote90 11937 114666918471 5366704481 155375671 1702718 0 0 0 0 0 0 [rt0,rt2,rt0,rt3,rt0,(185195266,1408244),rt3,(131995020,2024326),rt0,rt0,rt2,rt0,rt1,rt0,rt3,rt3,rt1,rt2,rt4,(91580154,2979773),(51746180,5375052),rt1,(197661953,1304926),(134094129,1992696),(138396523,1927866)] [rt664,rt664,rt664,rt664,rt664,rt664,(86627070,3153527),(86627070,3153527),(145325926,1823452),(145325926,1823452),(114793100,2344720),rt506,rt506,rt506,(114793100,2344720),rt506,rt506,rt506,(114793100,2344720),rt506,(84856747,3225774),(117166182,2297362),(117166182,2297362),(134094129,1992696),(138396523,1927866)],
quote90 11937 114310851750 2770939561 148883694 1776901 0 0 0 0 0 0 [rt1,rt2,rt1,rt0,rt1,(177457354,1472373),rt0,(127266296,2103318),rt2,rt1,(196677963,1313081),rt2,rt0,rt1,rt0,rt1,rt0,rt1,rt1,(89777676,3042241),(53819372,5163209),rt1,(198891782,1294734),rt934,(138618013,1924528)] [rt665,rt665,rt665,rt665,rt665,rt665,(91226214,2992039),(91226214,2992039),rt2,(151148357,1751023),(119392245,2254595),rt507,rt507,rt507,(119392245,2254595),rt507,rt507,rt507,(119392245,2254595),rt507,(88256503,3094961),(117895177,2283356),(117895177,2283356),rt934,(138618013,1924528)],
quote90 11937 113672857950 1618676959 135944316 1964816 0 0 0 0 0 0 [rt1,rt3,rt3,rt1,rt1,rt917,rt2,(117841317,2284391),rt3,rt0,rt0,rt2,rt0,rt2,rt4,rt1,rt1,rt0,rt4,(86185096,3171564),(50815221,5475702),rt1,(197109702,1309503),rt935,rt936] [rt84,rt84,rt84,rt84,rt84,rt84,(84470256,3241547),(84470256,3241547),rt937,rt937,rt666,rt212,rt212,rt212,rt666,rt212,rt212,rt212,rt666,rt212,(83330100,3288077),rt938,rt938,rt935,rt936],
quote90 11937 114304050354 4306502804 156523249 1689605 0 0 0 0 0 0 [rt3,rt0,rt0,rt4,rt1,rt4,rt3,(132830910,2011730),rt2,rt0,(201324702,1274571),rt1,rt1,rt0,rt2,rt1,rt2,rt0,rt2,(91898776,2968730),(55672802,4984865),(323791168,734429),(199991247,1285622),(134707313,1983456),(138816024,1921545)] [rt85,rt85,rt85,rt85,rt85,rt85,(95215009,2856720),(95215009,2856720),rt4,rt2,(123503870,2175602),rt508,rt508,rt508,(123503870,2175602),rt508,rt508,rt508,(123503870,2175602),rt508,(91295877,2989625),(118546896,2270836),(118546896,2270836),(134707313,1983456),(138816024,1921545)]]
private theorem success : checkAll p_31_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23752149313390252,42223145024327584,37579140984131088,49807812009267024,32411813025793492,46132499164367744,44339495694431936,51817857147204784⟩,⟨23752148345724276,38824964142548032,33154502681828052,44763466291593536,29551030295994300,42028057987665520,38088520711497888,47101696216110800⟩,⟨14619219421918532,30170359773366436,29836024432122644,37164636471399248,27402283902254384,35180864712486448,33259010323394356,39619013654896576⟩,⟨14619216181064628,28560677092625820,29836021191268740,36406057598409696,24929367658511404,34375710124608528,33259007082540452,38960694279729288⟩,⟨12013836857988136,26759444929342160,28452673797709484,34771879266915136,22943279339277164,32522402852257928,32056894878783528,37468837612905040⟩,⟨10517902726283536,26759444337574964,25164905817998020,33169391807633344,21701296647363488,31867520678341212,29658118297169940,36103395721124896⟩,⟨9714462359219794,23736911847543776,25164902372220536,31679764287551536,20591070156388960,29495697788518756,29312483122225384,34655921699835836⟩,⟨9714462012025466,23736911500349448,23233597023401116,30686907385356236,19684685826097200,29015798612909848,27806580393393128,33733894532195988⟩,⟨4449439049700336,22351995573571932,21302289747122904,29509106212813348,15661357260728928,27675624308131116,25548398113652672,32298636922269116⟩,⟨4449438556326330,20334805612719440,21302289253748900,28584394004995352,15661356767354924,26321903584063912,25548397620278668,31538046140600304⟩,⟨4449438379777114,20334805436170224,21302289077199684,28584393828446136,15661356590805708,26321903407514696,25548397443729452,31538045964051088⟩,⟨3865800037216166,18368044185717500,21302287557538492,27682798387202052,15591602277935454,25002024662927628,25548395924068260,30796468913302456⟩,⟨3865796452334554,18368040600835888,18396202719269824,26130335768739676,14723020749296856,24510615116771192,23482058286147620,29556621742152048⟩,⟨3865796134915006,11701218061202564,12584039895076168,18750505586092248,10380130713092388,17274235958097016,17020681730423120,22166058134561224⟩,⟨3822127652,5116564326427139,6085696427612015,11202256931911502,6891653226074170,12060224551127064,12977345831558530,18145917156611424⟩]
private theorem credit : claim92 p_31_8_8_0_0 mn introIndices startCap (flat92 53013911043961280) qs92 = true := by decide +kernel
private theorem amount : price p_31_8_8_0_0 lg 53013911043961280 ≤ 92823094267794047 := by decide +kernel
theorem cert : Cert p_31_8_8_0_0 vx1 92823094267794047 := approve _ lg mn tickets _ success 53013911043961280 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_31_8_8_0_0 92823094267794047 ≤ 96751177500065060 := by decide +kernel
end p_31_8_8_0_0_v
namespace p_31_9_1_0_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![316517244472,31177792635,3051114699,197535745],
vx0,
![1514992588510,139302584713,20382930964,0],
vx0,
vx0,
![0,0,0,924350571],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,28161845168,2515913919,0],
![14485249214657,689538570042,146207325638,1819626351],
![0,550778122524,1017130371,0],
![29925221619630,0,37705455385,0],
vx19] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1758905135794,113495178314,16762258209,564665679]
  | some i => match i.val with
    | 1 => ![339162338037,51041126940,8669967149,546762948]
    | 3 => ![767009209251,58285707578,12759173074,270022592]
    | 4 => ![649613274800,55817115410,11628541546,325438177]
    | 5 => ![1614577598481,113768987006,15386827399,589627959]
    | 7 => ![1614577598481,113673918402,15573434300,580770483]
    | 9 => ![1685533919540,114953458722,17681460488,548367769]
    | 10 => ![1614577599520,113768987006,15386827399,589627959]
    | 12 => ![1714342021841,115472925638,18018239215,542561619]
    | 13 => ![1614577598481,113674004166,16578821875,562668739]
    | 15 => ![1951791435540,119754464214,21302474500,494703919]
    | 16 => ![2744643505540,132993346986,30062822335,346726909]
    | 17 => ![1614577599520,113674004166,15954821719,562668739]
    | 18 => ![1766763006734,113492740922,17787915750,564693849]
    | 23 => ![2116089364540,120968698926,20198890395,481130674]
    | 24 => ![1735838383991,114722010298,16564588525,550953149]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt4,rt0,(135210831,1975869),rt918,rt919,(149687868,1767712),(73919905,3721284),rt1,rt3,(166793592,1572248),rt3,rt3,rt3,rt3,rt2,rt0,rt1,rt2,(76136340,3610056),(52766464,5266335),rt3,rt911,rt116,rt82] [rt11,rt11,rt11,rt11,rt11,rt11,rt939,rt939,rt912,rt912,rt326,rt83,rt83,rt83,rt326,rt83,rt83,rt83,rt326,rt83,rt83,rt382,rt382,rt116,rt82],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt1,(209889050,1221958),rt0,rt924,rt925,rt926,(200802942,1278895),(99161917,2742234),rt0,rt1,(187871973,1386061),rt0,rt0,rt0,rt2,rt3,rt0,rt0,rt0,(85758001,3188994),(60922762,4544774),rt3,(199948134,1285979),rt913,rt914] [rt86,rt86,rt86,rt86,rt86,rt86,rt940,rt940,rt2,rt0,rt637,rt209,rt209,rt209,rt637,rt209,rt209,rt209,rt637,rt209,(75934144,3619653),(118319654,2275201),(118521340,2271327),rt913,rt914],
quote90 11937 55816333041 8022729763 176189969 1482876 176189969 1482876 134217601 1990835 102907393 2633591 [rt1,rt2,rt0,rt2,rt836,rt638,rt0,(92182711,2958890),rt0,rt0,(182043976,1434361),rt2,rt2,rt0,rt4,rt0,rt1,rt2,rt1,(83097691,3297561),(58684774,4721818),rt3,(198620546,1296981),(141373698,1883005),(142464608,1866567)] [rt13,rt13,rt13,rt13,rt13,rt13,rt941,rt941,rt2,rt2,(130185593,2051591),rt213,rt213,rt213,(130185593,2051591),rt213,rt213,rt213,(130185593,2051591),rt213,(73144716,3763627),(117597206,2289081),(117734399,2286445),(141373698,1883005),(142464608,1866567)],
quote90 11937 113768167327 5122858816 130396771 2048409 0 0 0 0 0 0 [rt2,rt4,rt8,rt2,rt4,rt2,rt0,rt10,rt6,rt2,rt4,rt1,rt6,rt0,rt8,rt2,rt4,rt4,rt4,(91343184,2987985),rt840,rt3,rt942,rt292,rt293] [rt7,rt7,rt7,rt7,rt7,rt7,rt390,rt390,rt0,rt0,rt279,rt214,rt214,rt214,rt279,rt214,rt214,rt214,rt279,rt214,rt841,(119836397,2246062),rt509,rt292,rt293],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt0,rt1,rt0,rt1,rt1,rt2,rt0,(114966300,2340588),rt0,rt1,rt4,rt3,rt0,rt3,rt2,rt4,rt0,rt1,rt2,(91782259,2972768),rt840,rt3,rt942,rt292,rt293] [rt7,rt7,rt7,rt7,rt7,rt7,rt240,rt240,rt0,rt0,rt279,rt510,rt510,rt510,rt279,rt510,rt510,rt510,rt279,rt510,rt841,(119955635,2243771),rt509,rt292,rt293],
quote90 11937 114952558351 4966425979 149842815 1765941 0 0 0 0 0 0 [rt1,rt4,rt0,rt0,rt1,(178600549,1462899),rt1,(127978807,2089629),rt2,rt3,rt2,rt3,rt0,rt1,rt9,rt1,rt1,rt0,rt3,(96742321,2812418),(67047497,4118210),rt3,(203581362,1257601),(142679629,1863327),(143358040,1853104)] [rt667,rt667,rt667,rt667,rt667,rt667,(84667636,3233492),(84667636,3233492),(188298721,1382524),(188298721,1382524),(148737356,1778573),rt391,rt391,rt391,(148737356,1778573),rt391,rt391,rt391,(148737356,1778573),rt391,rt391,(120674974,2229951),(120674974,2229951),(142679629,1863327),(143358040,1853104)],
quote90 11937 113768167327 5475121147 130396771 2048409 0 0 0 0 0 0 [rt8,rt2,rt2,rt0,rt1,rt6,rt1,(113814405,2368070),rt0,rt4,rt0,rt6,rt0,rt0,rt2,rt1,rt1,rt0,rt0,(91343184,2987985),rt840,rt2,rt942,rt292,rt293] [rt7,rt7,rt7,rt7,rt7,rt7,rt390,rt390,(184499808,1414008),(184499808,1414008),rt279,rt214,rt214,rt214,rt279,rt214,rt214,rt214,rt279,rt214,rt841,(119836397,2246062),rt509,rt292,rt293],
quote90 11937 115472015047 4762842366 152696871 1733328 0 0 0 0 0 0 [rt1,rt4,rt2,rt4,rt0,rt2,rt0,(130057688,2053518),rt2,rt0,rt1,rt2,rt1,rt1,rt1,rt1,rt2,rt3,rt0,(97534741,2789433),(67596686,4084005),rt1,(203907144,1255760),(142765390,1862034),(143416712,1852220)] [rt668,rt668,rt668,rt668,rt668,rt668,(85885951,3183773),(85885951,3183773),(189841085,1369742),(189841085,1369742),(149955670,1764652),rt392,rt392,rt392,(149955670,1764652),rt392,rt392,rt392,(149955670,1764652),rt392,rt392,(120868085,2226241),(120868085,2226241),(142765390,1862034),(143416712,1852220)],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt0,rt6,rt4,rt6,rt12,rt4,rt2,rt6,rt4,rt0,rt8,rt6,rt0,rt6,rt0,rt4,rt6,rt2,rt0,(94147877,2890783),rt840,rt4,rt0,rt292,rt293] [rt7,rt7,rt7,rt7,rt7,rt7,rt240,rt240,rt6,rt4,rt4,rt511,rt511,rt511,rt10,rt511,rt511,rt511,rt6,rt511,rt841,rt509,rt509,rt292,rt293],
quote90 11937 119753585289 4533862635 180529374 1446913 0 0 0 0 0 0 [rt2,rt6,rt8,rt2,rt4,rt0,rt1,rt4,rt1,rt0,rt0,rt0,rt4,rt2,rt8,rt2,rt6,rt4,rt4,(105262354,2572106),(72123323,3819418),rt1,rt1,(143472274,1851383),(143900316,1844933)] [rt669,rt669,rt669,rt669,rt669,rt669,(95927788,2836045),(95927788,2836045),rt0,rt0,(159997508,1649906),rt393,rt393,rt393,rt2,rt393,rt393,rt393,rt2,rt393,rt393,(122459781,2195661),(122459781,2195661),(143472274,1851383),(143900316,1844933)],
quote90 11937 132992418201 1117901431 250671290 991514 0 0 0 0 0 0 [rt9,rt0,rt0,rt1,rt2,rt1,rt2,rt1,rt0,rt2,rt3,rt0,rt0,rt0,rt0,rt9,rt0,rt0,rt0,(125874937,2130049),(87237937,3130261),rt1,(215558448,1189923),(145832585,1815817),(145515086,1820601)] [rt2,rt2,rt2,rt2,rt2,rt2,(129457864,2062556),(129457864,2062556),rt2,rt0,(193527584,1339190),rt394,rt394,rt394,(193527584,1339190),rt394,rt394,rt394,(193527584,1339190),rt394,rt394,(127381388,2101107),(127774516,2093554),(145832585,1815817),(145515086,1820601)],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt2,rt6,rt0,rt6,rt8,rt105,rt0,(117320543,2294396),rt6,rt2,rt6,rt2,rt1,rt0,rt1,rt4,rt3,rt2,rt1,(92679641,2941668),rt840,rt3,rt942,rt292,rt293] [rt7,rt7,rt7,rt7,rt7,rt7,rt240,rt240,rt0,(184499808,1414008),rt279,rt512,rt512,rt512,rt4,rt512,rt512,rt512,rt279,rt512,rt841,rt509,rt509,rt292,rt293],
quote90 11937 113491892841 5405715136 150744977 1755632 0 0 0 0 0 0 [rt0,rt4,rt1,rt3,rt0,(179675853,1453987),(260487833,956999),(128635938,2077004),rt3,rt3,rt1,rt3,rt2,rt9,rt3,rt1,rt1,rt0,rt4,(96992804,2805153),(68596019,4021764),rt3,(204499954,1252410),(142921447,1859683),(143523476,1850611)] [rt670,rt670,rt670,rt670,rt670,rt670,(88102860,3100286),(88102860,3100286),(192647650,1346482),(192647650,1346482),(152172579,1739319),rt513,rt513,rt513,(152172579,1739319),rt513,rt513,rt513,(152172579,1739319),rt513,(85498094,3199601),(120131964,2240383),(121219479,2219490),(142921447,1859683),(143523476,1850611)],
quote90 11937 120967868799 2404025348 171176961 1524422 0 0 0 0 0 0 [rt3,rt0,rt9,rt1,rt2,rt2,rt0,(143518494,1850686),rt0,rt0,rt0,rt1,rt0,rt0,rt1,rt1,rt4,rt1,rt0,(102665684,2640602),(75255432,3651868),(303880126,804435),rt1,(143961387,1844013),(144234935,1839891)] [rt671,rt671,rt671,rt671,rt671,rt671,(102876020,2634501),(102876020,2634501),rt4,rt4,(166945740,1570510),rt514,rt514,rt514,(166945740,1570510),rt514,rt514,rt514,(166945740,1570510),rt514,(93798388,2902895),(122911198,2186988),(123561121,2174502),(143961387,1844013),(144234935,1839891)],
quote90 11937 114721186805 1550377092 140377797 1898011 0 0 0 0 0 0 [rt3,rt3,rt0,rt3,(226912126,1125768),rt2,rt0,(121084535,2222082),rt3,rt0,rt4,rt1,rt1,rt0,rt0,rt9,rt1,rt0,rt0,(94114387,2891944),(68006483,4058482),rt3,(204150238,1254386),(142829385,1861070),(143460493,1851560)] [rt672,rt672,rt672,rt672,rt672,rt672,(86795040,3146673),(86795040,3146673),(190991976,1360204),(190991976,1360204),(150864760,1754264),rt515,rt515,rt515,(150864760,1754264),rt515,rt515,rt515,(150864760,1754264),rt515,(84763297,3229588),(120588960,2231603),(121012181,2223472),(142829385,1861070),(143460493,1851560)],
quote90 11937 113494373924 2752726924 142052965 1872770 0 0 0 0 0 0 [rt2,rt0,rt1,rt2,rt0,(169315678,1543429),rt0,(122304719,2198640),rt2,rt0,rt1,rt0,rt1,rt2,rt2,rt0,rt0,rt2,rt0,(94579492,2875824),(68446220,4031094),rt3,(204411092,1252912),(142898054,1860035),(143507472,1850853)] [rt132,rt132,rt132,rt132,rt132,rt132,rt943,rt943,rt2,(192226948,1349969),(151840266,1743117),rt516,rt516,rt516,(151840266,1743117),rt516,rt516,rt516,(151840266,1743117),rt516,(85311384,3207221),(120132886,2240365),(121166805,2220502),(142898054,1860035),(143507472,1850853)]]
private theorem success : checkAll p_31_9_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨20222979377760564,38693975088697888,34049971048501408,46278642073637328,28882643090163804,42603329228738064,40810325758802256,48288687211575104⟩,⟨20222978398363820,35295794195187584,29625332734467600,41234296344233088,26021860348633848,38498888040305056,34559350764137428,43572526268750352⟩,⟨11044299997688756,26646010635563368,26306854484674992,33635466523951568,23873113954806728,31651694765038796,29729840375946700,36089843707448944⟩,⟨11044296164902148,25031092894645876,26306850651888384,32876887059029316,21396992622820616,30846539585228168,29729836543160092,35431523740348944⟩,⟨8451659591843874,23230273201943480,24919343026966964,31242145680821132,19381102073132900,28992234443758604,28527723151384836,33939575278133572⟩,⟨6951861629969103,23230272420296508,21625805558295416,29639770403398672,18139119191339488,28337465339178128,26121967177292960,32573931792541988⟩,⟨6134535691860340,20200877997993620,21625801484865064,28148378253413232,17051603386481798,25959663938968604,25776104517785872,31125160589327312⟩,⟨6134535435457476,20200877741590756,19689393004336608,27154940465082920,16141847488860480,25479764854151156,24269195902000548,30202428852750716⟩,⟨917962659337269,18375652504307364,16954746143391918,23363550300267088,12129880870365850,24139429875292576,22009762997220124,28766253671731968⟩,⟨917959642281109,16408585842747530,16954743126335758,22641428504971472,12129877853309690,22786238237962984,22009759980163964,28004955930787144⟩,⟨917957875370713,16408584075837134,16954741359425362,22641426738061076,12129876086399294,22786236471052588,22009758213253568,28004954163876748⟩,⟨332698582776085,14490685848519116,16954730185498426,21937349755350672,12058500823495370,21466866392359052,22009747039326632,27262680634158368⟩,⟨332691587314593,14490678853057624,14184384589583212,20696232108750588,11189915884276896,20950105282539044,19894397939870296,25881854784349104⟩,⟨332691003599963,8694111019238057,8643706804961133,14295733823443072,6847025581777344,13650095483503734,13305045442335434,18222242397894992⟩,⟨1467345200,4709768269670650,4444163105463620,9153929907789068,5109869555828293,9866838877267470,9554031193946712,14311000515385890⟩]
private theorem credit : claim92 p_31_9_1_0_0 mn introIndices startCap (flat92 49484739451201664) qs92 = true := by decide +kernel
private theorem amount : price p_31_9_1_0_0 lg 49484739451201664 ≤ 92859442576648601 := by decide +kernel
theorem cert : Cert p_31_9_1_0_0 vx1 92859442576648601 := approve _ lg mn tickets _ success 49484739451201664 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_31_9_1_0_0 92859442576648601 ≤ 96456727361914302 := by decide +kernel
end p_31_9_1_0_0_v
namespace p_31_9_8_0_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![316279999311,31192982732,3048847195,197757833],
vx0,
![666015722386,0,17538400602,0],
vx0,
![0,103375283333,0,0],
![0,0,0,1087109063],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,751088067102,9189579370,124368312],
![14764453557400,0,155519551573,1676001460],
![0,0,11930224091,0],
![27564707872140,553302581915,0,0],
vx20] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1881153229542,114029897424,17927271941,480100274]
  | some i => match i.val with
    | 1 => ![339162328557,51041099034,8669967115,546763225]
    | 3 => ![767009209253,58285707578,12759173154,270022592]
    | 4 => ![649613274802,55817115410,11628541546,332517889]
    | 5 => ![1614577605483,113673906740,15386827399,567558639]
    | 7 => ![1614577605483,113673906740,15573434266,562667710]
    | 9 => ![1663988401363,115922285659,20114664991,545773552]
    | 10 => ![1614577605483,113673906740,15386827399,567558639]
    | 12 => ![1685629664542,116221015853,20447523801,538625784]
    | 13 => ![1614577605483,113673906740,16578821741,562667710]
    | 15 => ![1832263029043,116069464140,20278668166,493614924]
    | 16 => ![2507050793893,122012869346,23892032383,354350216]
    | 17 => ![1614577605483,113673906740,15954821719,562667710]
    | 18 => ![1731821624775,114608151502,18351556241,523369582]
    | 23 => ![1840853255473,114244101264,17568283075,491240226]
    | 24 => ![1683267563535,113606108792,16041437827,539405958]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,(143934115,1844424),rt4,rt4,rt918,rt919,(149659524,1768036),(73905908,3722049),rt2,rt1,rt920,rt3,rt0,rt3,(243893898,1029810),rt2,rt0,rt1,rt2,rt921,rt922,(305451629,798909),rt923,rt387,rt50] [rt11,rt11,rt11,rt11,rt11,rt11,(52976733,5245740),(52976733,5245740),rt646,rt646,rt238,rt51,rt51,rt51,rt238,rt51,rt51,rt51,rt238,rt51,rt51,rt388,rt388,rt387,rt50],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt1,(209889050,1221958),rt0,rt924,rt925,rt926,(200774598,1279130),(99147921,2742640),rt0,rt1,rt2,rt2,rt1,rt0,rt0,rt1,rt0,rt0,rt0,(79059653,3471301),(44733687,6238729),(313285068,771368),(193502101,1339401),rt647,rt648] [rt86,rt86,rt86,rt86,rt86,rt86,(71070565,3876922),(71070565,3876922),rt649,rt649,rt327,rt109,rt109,rt109,rt327,rt109,rt109,rt109,rt327,rt109,(73357205,3752020),rt650,rt650,rt647,rt648],
quote90 11937 55816333041 8022729763 176189969 1482876 176189969 1482876 134217601 1990835 102907393 2633591 [rt927,rt2,rt2,rt0,rt2,rt638,rt0,(92168714,2959375),rt0,rt0,(167369760,1565664),rt0,rt0,rt0,rt0,rt1,rt2,rt1,rt1,(76399343,3597573),(42495699,6573218),rt3,(192174514,1350403),rt651,rt652] [rt13,rt13,rt13,rt13,rt13,rt13,(66067771,4179229),(66067771,4179229),rt653,rt653,rt328,rt110,rt110,rt110,rt328,rt110,rt110,rt110,rt328,rt110,(69687208,3953802),rt654,rt654,rt651,rt652],
quote90 11937 113673112260 5126234290 130396771 2048409 0 0 0 0 0 0 [rt4,rt6,rt8,rt6,rt8,rt837,rt2,(113800408,2368404),rt4,rt1,rt0,rt3,rt10,rt1,rt4,rt6,rt0,rt6,rt2,rt655,rt204,rt1,rt278,rt55,rt56] [rt7,rt7,rt7,rt7,rt7,rt7,rt944,rt944,rt104,rt4,rt31,rt33,rt33,rt33,rt31,rt33,rt33,rt33,rt31,rt33,rt205,rt57,rt57,rt55,rt56],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt1,rt1,rt2,rt0,rt0,rt492,rt0,(114952303,2340922),rt1,rt0,rt2,rt9,rt0,rt1,rt2,rt2,rt0,rt1,rt0,(85083911,3216504),rt204,rt3,rt278,rt55,rt56] [rt7,rt7,rt7,rt7,rt7,rt7,rt673,rt673,rt4,rt104,rt31,rt111,rt111,rt111,rt31,rt111,rt111,rt111,rt31,rt111,rt205,rt57,rt57,rt55,rt56],
quote90 11937 115921486830 4931092167 170463191 1530337 0 0 0 0 0 0 [rt2,rt0,rt2,rt0,rt0,rt0,rt1,(142984591,1858732),rt0,rt9,rt2,rt0,rt1,rt1,rt1,rt1,(267775704,931376),rt4,rt3,(95769160,2840646),(50447690,5515438),rt3,(196891681,1311310),rt929,rt930] [rt674,rt674,rt674,rt674,rt674,rt674,(83746440,3271086),(83746440,3271086),(141679197,1878402),(141679197,1878402),(111912545,2413445),rt395,rt395,rt395,(111912545,2413445),rt395,rt395,rt395,(111912545,2413445),rt395,rt395,(116709596,2306134),(116709596,2306134),rt929,rt930],
quote90 11937 113673112260 5478213892 130396771 2048409 0 0 0 0 0 0 [rt8,rt0,rt1,rt1,rt0,rt12,rt1,(113800408,2368404),rt0,rt6,(185433339,1406271),rt2,rt0,rt0,rt2,rt0,rt0,rt0,rt0,rt655,rt204,rt0,rt0,rt55,rt56] [rt7,rt7,rt7,rt7,rt7,rt7,rt944,rt944,rt104,rt104,rt31,rt33,rt33,rt33,rt31,rt33,rt33,rt33,rt31,rt33,rt205,rt57,rt57,rt55,rt56],
quote90 11937 116220227920 4734407419 173284029 1506960 0 0 0 0 0 0 [rt0,rt0,rt1,rt2,rt0,rt2,rt0,(145039275,1827771),rt2,rt2,(211519404,1212746),rt0,rt1,rt0,rt0,rt1,rt1,rt3,rt0,(96552357,2817929),(50860250,5470834),rt1,(197136413,1309281),rt658,rt659] [rt133,rt133,rt133,rt133,rt133,rt133,(84661658,3233736),(84661658,3233736),rt660,rt660,rt329,rt87,rt87,rt87,rt329,rt87,rt87,rt87,rt329,rt87,rt87,rt661,rt661,rt658,rt659],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt0,rt6,rt6,rt2,rt8,rt4,rt4,(121158398,2220663),rt6,rt2,rt4,rt8,rt0,rt4,rt2,rt4,rt2,rt1,rt2,(87449529,3122928),rt204,rt1,rt278,rt55,rt56] [rt7,rt7,rt7,rt7,rt7,rt7,rt673,rt673,rt12,rt8,rt31,rt517,rt517,rt517,rt31,rt517,rt517,rt517,rt31,rt517,rt205,rt57,rt57,rt55,rt56],
quote90 11937 116068679739 4675865668 171853048 1518819 0 0 0 0 0 0 [rt8,rt4,rt2,rt8,rt1,rt1,rt0,rt6,rt2,rt1,rt2,rt0,rt6,rt0,rt4,rt4,rt2,rt6,rt2,(96155050,2829453),(53655608,5179248),rt1,(198794636,1295539),rt931,rt932] [rt239,rt239,rt239,rt239,rt239,rt239,(90862847,3004632),(90862847,3004632),rt2,(150688436,1756278),rt662,rt518,rt518,rt518,rt662,rt518,rt518,rt518,rt662,rt518,(87987952,3104268),rt933,rt933,rt931,rt932],
quote90 11937 122012074218 1772827736 202474779 1265039 0 0 0 0 0 0 [rt3,rt0,rt4,rt0,rt2,rt2,rt2,(166301673,1577869),rt1,rt2,rt0,rt1,rt4,rt4,rt2,rt1,rt2,rt0,rt1,(104657083,2586547),(66519490,4151095),rt3,(206425566,1241529),(136401142,1957933),(139974830,1904083)] [rt675,rt675,rt675,rt675,rt675,rt675,(119207325,2258147),(119207325,2258147),rt0,(186815849,1394814),(147566033,1791958),rt519,rt519,rt519,(147566033,1791958),rt519,rt519,rt519,(147566033,1791958),rt519,(109082981,2480953),(122360905,2197560),(122360905,2197560),(136401142,1957933),(139974830,1904083)],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt0,rt6,rt0,rt6,rt6,rt105,rt1,(117306546,2294665),rt4,rt1,rt6,rt2,rt2,rt1,rt1,rt10,rt0,rt0,rt2,(85981293,3179882),rt204,rt3,rt278,rt55,rt56] [rt7,rt7,rt7,rt7,rt7,rt7,rt673,rt673,rt104,rt104,rt31,rt112,rt112,rt112,rt31,rt112,rt112,rt112,rt31,rt112,rt205,rt57,rt57,rt55,rt56],
quote90 11937 114607366524 5368681596 155521591 1701051 0 0 0 0 0 0 [rt0,rt4,rt0,(278053827,895238),rt0,rt0,rt1,(132101203,2022726),rt1,rt1,rt2,rt1,rt2,rt1,rt3,rt1,rt1,rt2,rt0,(91620669,2978369),(51740836,5375629),rt3,(197658782,1304952),(134093294,1992708),(138395952,1927875)] [rt676,rt676,rt676,rt676,rt676,rt676,(86615140,3154014),(86615140,3154014),(145310917,1823678),(145310917,1823678),(114781245,2345003),rt520,rt520,rt520,(114781245,2345003),rt520,rt520,rt520,(114781245,2345003),rt520,(84847984,3226132),(117164303,2297398),(117164303,2297398),(134093294,1992708),(138395952,1927875)],
quote90 11937 114243295858 2774663033 148883682 1776901 0 0 0 0 0 0 [rt3,rt2,rt1,rt1,rt2,rt0,rt0,(127266183,2103320),rt0,rt4,(196677956,1313081),rt0,rt0,rt2,rt0,rt3,rt0,rt2,rt0,(89777673,3042241),(53819369,5163209),rt3,(198891781,1294734),rt934,(138618012,1924528)] [rt677,rt677,rt677,rt677,rt677,rt677,(91226133,2992042),(91226133,2992042),(151148350,1751023),rt2,(119392239,2254595),rt521,rt521,rt521,(119392239,2254595),rt521,rt521,rt521,(119392239,2254595),rt521,(88256498,3094961),(117895176,2283356),(117895176,2283356),rt934,(138618012,1924528)],
quote90 11937 113605302677 1623078265 135944316 1964816 0 0 0 0 0 0 [rt3,rt3,rt3,rt1,(219745677,1166262),rt917,rt0,(117841212,2284393),rt3,rt2,rt4,rt1,rt1,rt0,rt2,rt9,rt1,rt1,rt1,(86185096,3171564),(50815221,5475702),rt3,(197109702,1309503),rt935,rt936] [rt84,rt84,rt84,rt84,rt84,rt84,(84470181,3241550),(84470181,3241550),rt937,rt937,rt666,rt212,rt212,rt212,rt666,rt212,rt212,rt212,rt666,rt212,(83330100,3288077),rt938,rt938,rt935,rt936],
quote90 11937 114029101476 3706668520 151925961 1742138 0 0 0 0 0 0 [rt2,rt2,rt0,rt0,rt2,rt0,rt0,(129482164,2062190),rt2,rt0,(198528414,1297745),rt1,rt1,rt1,rt0,rt0,rt0,rt0,rt0,(90622353,3012967),(54587629,5087963),rt3,(199347516,1290957),(134537852,1986010),(138700090,1923292)] [rt131,rt131,rt131,rt131,rt131,rt131,(92814580,2936991),(92814580,2936991),rt4,(153305959,1726369),(121096536,2221852),rt522,rt522,rt522,(121096536,2221852),rt522,rt522,rt522,(121096536,2221852),rt522,(89516340,3051299),(118165318,2278166),(118165318,2278166),(134537852,1986010),(138700090,1923292)]]
private theorem success : checkAll p_31_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22090663764078604,40561659475015936,35917655434819444,48146326459955368,30750327476481844,44471013615056096,42678010145120288,50156371597893144⟩,⟨22090662757844196,37163478554667952,31493017093947964,43101980703713456,27889544708114220,40366572399785432,36427035123617800,45440210628230728⟩,⟨12957741475324272,28508873792771060,28174538844151928,35503150883428528,25740798314283668,33519379124515728,31597524735423628,37957528066925872⟩,⟨12957739482574784,26899193191724444,28174536851402440,34744573258543396,23267886740725988,32714225784742220,31597522742674140,37299209939862992⟩,⟨10352352533841242,25097960605195264,26791190168233176,33110395065961224,21281795015130268,30860919057265156,30395410554636616,35807353336863064⟩,⟨8856420755757935,25097960315779792,23503422351939316,31507907884392560,20039812625568312,30206037125569012,27996634338526628,34441911838444440⟩,⟨8052987803302512,22075429516878784,23503420215553584,30018281758783468,18929591047249056,27834215457853768,27651000510864944,32994439116922648⟩,⟨8052987456069884,22075429169646156,21572115816789568,29025424881312756,18023207096354220,27354316282206560,26145098300356108,32072411984723604⟩,⟨2787957068488247,20690513888488948,19640810056865368,27847624348779560,13999875279516840,26014142623048132,23886916748044212,30637155003998236⟩,⟨2787956575868275,18673323895023828,19640809564245396,26922912386648132,13999874786896868,24660421866368300,23886916255424240,29876564285355280⟩,⟨2787956404024019,18673323723179572,19640809392401140,26922912214803876,13999874615052612,24660421694524044,23886916083579984,29876564113511024⟩,⟨2204318186313947,16706562439832200,19640807872377792,26021317012006856,13930120427033236,23340542917042324,23886914563556636,29134987123115256⟩,⟨2204317383673383,16706561637191636,16734725455393252,24468857114003852,13061541680635686,22849136153126936,21820579729562004,27895142767206340⟩,⟨2204317101182675,10769048308876426,9588966531891162,17089027167191070,8718651679360057,15612756986385544,15359203314186286,20504579457046556⟩,⟨1788543278,4922482247388774,5373613068737545,10296093527583040,6137863477627108,11110827133771292,11511474757821376,16484438413965558⟩]
private theorem credit : claim92 p_31_9_8_0_0 mn introIndices startCap (flat92 51352418939618568) qs92 = true := by decide +kernel
private theorem amount : price p_31_9_8_0_0 lg 51352418939618568 ≤ 91161461722788081 := by decide +kernel
theorem cert : Cert p_31_9_8_0_0 vx1 91161461722788081 := approve _ lg mn tickets _ success 51352418939618568 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_31_9_8_0_0 91161461722788081 ≤ 94940557767909150 := by decide +kernel
end p_31_9_8_0_0_v
namespace p_31_9_9_0_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![316517244472,31177792635,3051114699,197535745],
vx0,
![665778477226,0,12841429129,0],
![0,6074283388,0,0],
![0,0,4694703969,0],
![0,97248634770,0,1087331152],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,750071201947,6881513950,124368312],
![14764453557401,0,139727798173,1647161716],
![0,0,30030042910,0],
![27564707872140,554387002343,0,0],
vx20] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1758905135009,113673568398,16762258285,533579346]
  | some i => match i.val with
    | 1 => ![339162328556,51041099034,8669967115,546763224]
    | 3 => ![767009209251,58285707578,12759173040,270022592]
    | 4 => ![649613274800,55817115410,11628541546,332517888]
    | 5 => ![1614577605482,113687461145,15386827399,567558638]
    | 7 => ![1614577605482,113673906740,15573434273,562668001]
    | 9 => ![1663968480497,115989553997,20114358967,552713036]
    | 10 => ![1614577605482,113687461145,15386827399,567558638]
    | 12 => ![1685629664540,116288571125,20447523801,548348251]
    | 13 => ![1614577605482,113673913051,16578821741,562668001]
    | 15 => ![1937187920789,120607569634,24316684116,497646946]
    | 16 => ![2734580460540,134181092163,32458051691,336933966]
    | 17 => ![1614577605482,113673906740,15954821719,562668001]
    | 18 => ![1764322244781,114425657728,17813596341,532486976]
    | 23 => ![2118163869737,116085116256,20218719069,461171491]
    | 24 => ![1768770344841,113991432326,16879340673,531591796]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt4,(143934115,1844424),rt2,(135210831,1975869),rt918,rt919,rt2,(73919905,3721284),rt0,rt3,rt920,rt3,rt2,rt3,(243893898,1029810),rt2,rt4,rt0,rt1,rt921,rt922,rt1,rt923,rt387,rt50] [rt11,rt11,rt11,rt11,rt11,rt11,rt939,rt939,rt646,rt646,rt238,rt51,rt51,rt51,rt238,rt51,rt51,rt51,rt238,rt51,rt51,rt388,rt388,rt387,rt50],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt0,rt1,rt0,rt924,rt925,rt926,(200802942,1278895),(99161917,2742234),rt2,rt1,rt0,rt0,rt2,rt0,rt0,rt3,rt2,rt1,rt1,(79059653,3471301),(44733687,6238729),rt3,(193502101,1339401),rt647,rt648] [rt86,rt86,rt86,rt86,rt86,rt86,rt940,rt940,rt649,rt649,rt327,rt109,rt109,rt109,rt327,rt109,rt109,rt109,rt327,rt109,(73357205,3752020),rt650,rt650,rt647,rt648],
quote90 11937 55816333041 8022729763 176189969 1482876 176189969 1482876 134217601 1990835 102907393 2633591 [rt927,rt2,rt1,rt0,rt836,rt638,rt0,(92182711,2958890),rt0,rt0,(167369760,1565664),rt0,rt1,rt2,rt1,rt1,rt4,rt1,rt1,(76399343,3597573),(42495699,6573218),rt0,(192174514,1350403),rt651,rt652] [rt13,rt13,rt13,rt13,rt13,rt13,rt941,rt941,rt653,rt653,rt328,rt110,rt110,rt110,rt328,rt110,rt110,rt110,rt328,rt110,(69687208,3953802),rt654,rt654,rt651,rt652],
quote90 11937 113686667017 5125752951 130396771 2048409 0 0 0 0 0 0 [rt6,rt8,rt6,rt8,rt2,rt837,rt1,(113814405,2368070),rt0,rt2,(185433339,1406271),rt0,rt6,rt3,rt6,rt2,rt8,rt4,rt8,rt655,rt204,rt1,rt278,rt55,rt56] [rt7,rt7,rt7,rt7,rt7,rt7,rt390,rt390,rt104,rt104,rt31,rt33,rt33,rt33,rt31,rt33,rt33,rt33,rt31,rt33,rt205,rt57,rt57,rt55,rt56],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt0,rt0,rt1,rt0,rt2,rt492,rt0,(114966300,2340588),rt1,rt0,rt4,rt1,rt2,rt3,rt1,rt0,rt4,rt0,rt0,(85083911,3216504),rt204,rt3,rt278,rt55,rt56] [rt7,rt7,rt7,rt7,rt7,rt7,rt240,rt240,rt104,rt104,rt31,rt111,rt111,rt111,rt31,rt111,rt111,rt111,rt31,rt111,rt205,rt57,rt57,rt55,rt56],
quote90 11937 115988767496 4928638650 170460598 1530359 0 0 0 0 0 0 [rt0,rt0,rt4,rt1,rt0,(203175281,1259895),rt1,(142996699,1858549),rt4,rt9,rt0,rt1,rt1,rt9,rt1,rt0,rt1,rt0,rt3,(95768440,2840667),(50447310,5515479),rt3,(196891456,1311311),(133891296,1995752),(138257758,1929957)] [rt678,rt678,rt678,rt678,rt678,rt678,(83755632,3270711),(83755632,3270711),(141678132,1878418),(141678132,1878418),(111911704,2413465),rt396,rt396,rt396,(111911704,2413465),rt396,rt396,rt396,(111911704,2413465),rt396,rt396,(116709462,2306136),(116709462,2306136),(133891296,1995752),(138257758,1929957)],
quote90 11937 113686667017 5477772869 130396771 2048409 0 0 0 0 0 0 [rt4,rt0,rt4,rt1,rt1,rt6,rt0,(113814405,2368070),rt1,rt6,rt0,rt8,rt0,rt0,rt0,rt0,rt0,rt2,rt0,rt655,rt204,rt0,rt0,rt55,rt56] [rt7,rt7,rt7,rt7,rt7,rt7,rt390,rt390,rt104,rt104,rt31,rt33,rt33,rt33,rt31,rt33,rt33,rt33,rt31,rt33,rt205,rt57,rt57,rt55,rt56],
quote90 11937 116287783193 4731840060 173284029 1506960 0 0 0 0 0 0 [rt2,rt0,rt2,rt0,rt1,rt2,rt2,(145053272,1827560),rt0,rt2,(211519404,1212746),rt0,rt3,rt1,rt0,rt0,rt0,rt1,rt2,(96552357,2817929),(50860250,5470834),rt3,(197136413,1309281),rt658,rt659] [rt133,rt133,rt133,rt133,rt133,rt133,(84671691,3233326),(84671691,3233326),rt660,rt660,rt329,rt87,rt87,rt87,rt329,rt87,rt87,rt87,rt329,rt87,rt87,rt661,rt661,rt658,rt659],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt1,rt8,rt10,rt4,rt2,rt115,rt6,(121172395,2220394),rt8,rt0,rt4,rt8,rt0,rt2,rt1,rt8,rt6,rt2,rt1,(87449529,3122928),rt204,rt0,rt278,rt55,rt56] [rt7,rt7,rt7,rt7,rt7,rt7,rt240,rt240,rt4,rt6,rt31,rt211,rt211,rt211,rt31,rt211,rt211,rt211,rt8,rt211,rt205,rt57,rt57,rt55,rt56],
quote90 11937 120606772599 4500983858 202924386 1261313 0 0 0 0 0 0 [rt8,rt2,rt2,rt4,rt0,rt2,rt1,rt8,rt0,rt0,rt0,rt0,rt10,rt1,rt6,rt1,rt12,rt2,rt8,(105656264,2562708),(55655856,4986361),rt3,(199981195,1285705),(134704667,1983496),rt50] [rt679,rt679,rt679,rt679,rt679,rt679,(95310206,2853959),(95310206,2853959),(156306007,1692088),(156306007,1692088),(123466278,2176324),rt397,rt397,rt397,(123466278,2176324),rt397,rt397,rt397,(123466278,2176324),rt397,rt397,(118540937,2270950),(118540937,2270950),(134704667,1983496),rt50],
quote90 11937 134180289777 1047050432 202924386 1261313 0 0 0 0 0 0 [rt3,rt2,rt2,rt2,rt0,rt1,rt2,rt0,rt1,rt4,rt0,rt2,rt2,rt2,rt0,rt3,rt2,rt0,rt0,(124812423,2150462),(70857024,3888586),rt1,(208998615,1226990),(137078495,1947726),(140438231,1897101)] [rt680,rt680,rt680,rt680,rt680,rt680,(129032293,2069389),(129032293,2069389),(198997541,1293857),rt0,(157188365,1682005),rt523,rt523,rt523,(157188365,1682005),rt523,rt523,rt523,(157188365,1682005),rt523,(116195950,2316002),(123886107,2168258),(123886107,2168258),(137078495,1947726),(140438231,1897101)],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt0,rt6,rt1,rt2,rt2,rt105,rt1,(117320543,2294396),rt8,rt2,rt2,rt1,rt2,rt0,rt0,rt10,rt2,rt2,rt3,(85981293,3179882),rt204,rt2,rt278,rt55,rt56] [rt7,rt7,rt7,rt7,rt7,rt7,rt240,rt240,rt104,rt104,rt31,rt112,rt112,rt112,rt31,rt112,rt112,rt112,rt31,rt112,rt205,rt57,rt57,rt55,rt56],
quote90 11937 114424874459 5374740302 150962610 1753146 0 0 0 0 0 0 [rt1,rt0,rt0,rt1,rt0,rt2,rt1,(128794460,2073958),rt1,rt1,rt2,rt3,rt2,rt3,rt1,rt3,rt0,rt2,rt1,(90354881,3022237),(52360413,5308644),rt1,(198026319,1301906),(134190048,1991250),(138462145,1926877)] [rt681,rt681,rt681,rt681,rt681,rt681,(87999636,3103863),(87999636,3103863),(147050963,1797843),(147050963,1797843),(116155708,2316775),rt524,rt524,rt524,(116155708,2316775),rt524,rt524,rt524,(116155708,2316775),rt524,(85864007,3184668),(117382165,2293212),(117382165,2293212),(134190048,1991250),(138462145,1926877)],
quote90 11937 116084275648 2673193914 171345005 1523029 0 0 0 0 0 0 [rt3,rt2,rt3,rt0,rt2,rt0,rt4,(143640897,1848842),rt0,rt0,rt1,rt0,rt1,rt0,rt2,rt3,rt1,rt2,rt0,(96013993,2833545),(59105908,4688502),rt3,(202027786,1268744),(135243430,1975378),(139182800,1916018)] [rt682,rt682,rt682,rt682,rt682,rt682,(102963760,2631956),(102963760,2631956),(165995265,1581370),(165995265,1581370),(131119832,2037513),rt525,rt525,rt525,(131119832,2037513),rt525,rt525,rt525,(131119832,2037513),rt525,(96925708,2807099),(119754075,2247643),(119754075,2247643),(135243430,1975378),(139182800,1916018)],
quote90 11937 113990626136 1597973985 143045189 1857818 0 0 0 0 0 0 [rt1,rt3,rt9,rt3,(231223801,1101404),rt0,rt2,(123027450,2184755),rt3,rt1,rt0,rt2,rt1,rt1,rt1,rt9,rt0,rt4,rt0,(88156632,3098422),(52445211,5299476),rt3,(198076622,1301489),(134203290,1991051),(138471204,1926741)] [rt10,rt10,rt10,rt10,rt10,rt10,(88187750,3097344),(88187750,3097344),rt2,rt4,(116343822,2313161),rt526,rt526,rt526,(116343822,2313161),rt526,rt526,rt526,(116343822,2313161),rt526,(86003064,3178993),(117411982,2292640),(117411982,2292640),(134203290,1991051),(138471204,1926741)],
quote90 11937 113672774232 2742798607 142052965 1872770 0 0 0 0 0 0 [rt0,rt2,rt0,rt0,rt4,rt2,rt0,(122304719,2198640),rt1,rt1,(192523190,1347514),rt0,rt0,rt0,rt0,rt0,rt0,rt2,rt0,(87881144,3107970),(52257145,5319809),rt1,(197965060,1302414),(134173921,1991493),(138451112,1927043)] [rt132,rt132,rt132,rt132,rt132,rt132,rt943,rt943,(146760939,1801828),(146760939,1801828),(115926618,2321177),rt46,rt46,rt46,(115926618,2321177),rt46,rt46,rt46,(115926618,2321177),rt46,(85694661,3191579),(117345852,2293910),(117345852,2293910),(134173921,1991493),(138451112,1927043)]]
private theorem success : checkAll p_31_9_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨20219081175812124,38690076886749456,34046072846552964,46274743871688888,28878744888215364,42599431026789616,40806427556853808,48284789009626656⟩,⟨20219080207816532,35291896004640292,29621434543920308,41230398153685792,26017962158086556,38494989849757768,34555452573590132,43568628078203064⟩,⟨11085137465902458,26637343726766936,26302956294127696,33631568333404352,23869215764259436,31647796574491496,29725942185399404,36085945516901640⟩,⟨11085135501453682,25027551991456752,26302954329678920,32872990736819920,21395846773054476,30842643263018700,29725940220950628,35427627418139480⟩,⟨8480769479058712,23226377550412732,24919514253505400,31238795543380908,19410211960347736,28989265267913796,28523827499854084,33935763851665184⟩,⟨6984563586915557,23226377349919544,21631765098122876,29636311744294084,18168229659708068,28334391463159128,26125042930853176,32570310276452672⟩,⟨6180314550677960,20203795552016640,21631762991541340,28146674275308492,17057526445694354,25962581492991624,25779404067907768,31122838871286796⟩,⟨6180314203451308,20203795204789988,19700331589206792,27153814087670360,16151091773883000,25482682317350392,24273432565512964,30200806996431336⟩,⟨916350800051858,18279356593755176,16718032836736810,23717267375296940,12128269011080450,24142496769615560,22015228188922472,28765540321907752⟩,⟨916348236691022,16322959011385514,16718030273375974,22928618666746232,12128266447719614,22788778402476120,22015225625561636,28004939208351396⟩,⟨916347631918470,16322958406612962,16718029668603422,22928618061973680,12128265842947062,22788777797703568,22015225020789084,28004938603578844⟩,⟨332692168748244,14415471235422486,16718027640946550,22159686042756684,12058494409467532,21468902861362556,22015222993132212,27263352989481336⟩,⟨332691310461575,14415470377135818,13987137537293500,20868982716580984,11189915607423880,20946425586339588,19884017012856396,25895489870834576⟩,⟨332691158552621,8394168128845478,8525358894651774,14290727205091904,6847025736730002,13631025269647090,13253969337125370,18221087305074400⟩,⟨1641946872,4670326294512753,4447986041864192,9118310694430072,5109869730429965,9827396902109574,9557854130347284,14275381302026892⟩]
private theorem credit : claim92 p_31_9_9_0_0 mn introIndices startCap (flat92 49480836345810944) qs92 = true := by decide +kernel
private theorem amount : price p_31_9_9_0_0 lg 49480836345810944 ≤ 89285408713889795 := by decide +kernel
theorem cert : Cert p_31_9_9_0_0 vx1 89285408713889795 := approve _ lg mn tickets _ success 49480836345810944 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_31_9_9_0_0 89285408713889795 ≤ 92882693499155496 := by decide +kernel
end p_31_9_9_0_0_v
namespace p_3_1_0_0_0_v
private def lg : Ledger := ⟨vx1,![643487892871,80859221157,694637776,393372705],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![460433760274,92288950090,6869349816,418313037],
![0,0,29859289469,0],
![3393597276415,0,0,0],
vx0,
![2184864958913,148720857448,5575865815,0],
![0,0,0,224191590],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,859432096022,167178424016,0],
![24442124389726,0,0,1766335684],
![0,0,5870058136,0],
![16769411498910,338517011521,0,0],
![22142733992091,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1881153209671,114029932832,17927272160,480100470]
  | some i => match i.val with
    | 1 => ![339162332627,51041092155,8669967152,546762873]
    | 3 => ![767455456987,58268899848,12751569915,270204070]
    | 4 => ![603370988661,54961492473,11187855120,342906949]
    | 5 => ![1614577609278,113673927143,15386827296,562667710]
    | 7 => ![1614577609278,113673927143,15573434266,562667710]
    | 9 => ![1696928709006,114295970496,16795400631,534894014]
    | 10 => ![1614577609278,113673927143,15386827296,562667710]
    | 12 => ![1732195421842,114562338172,16507715438,523246050]
    | 13 => ![1614577609278,113673927143,16578821763,562667710]
    | 15 => ![1832263357671,115318271172,20254755400,574271215]
    | 16 => ![2629595311671,122335229002,23037947912,402872415]
    | 17 => ![1614577609278,113673927143,15954821666,562667710]
    | 18 => ![1751575895358,114708774802,17138222698,516845170]
    | 23 => ![1841650786671,115389190690,17550817407,491019862]
    | 24 => ![1683267589672,114192770572,16041437818,539405958]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,(151041960,1752239),(183619641,1421302),(141887898,1875257),(128282213,2083800),(94591906,2875394),rt1,rt0,rt2,rt1,rt1,rt3,rt1,rt3,rt1,rt2,rt2,rt1,rt2,(121574330,2212672),(133855920,1996285),rt9,rt527,rt106,rt107] [rt24,rt24,rt24,rt24,rt24,rt24,(46389480,6010830),(46389480,6010830),rt3,rt0,(225715127,1132531),rt528,rt528,rt528,(225715127,1132531),rt528,rt528,rt528,rt1,rt528,(107576929,2516885),(139838535,1906137),(139838535,1906137),rt106,rt107],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt0,(216874259,1182488),rt0,rt1,(184194578,1416538),(135820214,1966686),rt3,(227938742,1119967),rt2,rt1,rt2,rt0,rt1,rt1,rt2,rt3,rt0,rt0,rt1,(131178100,2036635),(142020727,1873255),(352178643,674414),(249508294,998085),(144864323,1830407),(144203887,1840359)] [rt683,rt683,rt683,rt683,rt683,rt683,(60157421,4605319),(60157421,4605319),rt3,rt3,rt1,rt529,rt529,rt529,(239483068,1054734),rt529,rt529,rt529,(239483068,1054734),rt529,(114138797,2360331),(141742060,1877454),(141742060,1877454),(144864323,1830407),(144203887,1840359)],
quote90 11937 54960708588 8041202323 169512903 1541175 169512903 1541175 124663394 2153325 99007514 2746713 [rt927,(191653059,1354725),rt4,rt0,rt836,rt638,rt2,(207952799,1232899),rt0,rt0,rt3,rt2,rt9,rt0,rt0,rt0,rt0,rt1,rt3,(127498772,2098851),(138892685,1920390),rt9,(247803043,1007721),(144375846,1837768),(143869703,1845394)] [rt13,rt13,rt13,rt13,rt13,rt13,(54882746,5059058),(54882746,5059058),rt3,rt3,(234208393,1084539),rt530,rt530,rt530,rt1,rt530,rt530,rt530,(234208393,1084539),rt530,(111624861,2420309),(141012795,1888443),(141012795,1888443),(144375846,1837768),(143869703,1845394)],
quote90 11937 113673112260 5126234290 130396771 2048409 0 0 0 0 0 0 [rt2,rt8,rt8,rt6,rt8,rt837,rt0,rt6,rt2,rt2,rt8,rt1,rt4,rt2,rt2,rt2,rt6,rt8,rt6,(135744265,1967831),rt842,rt1,(251624564,988162),rt106,rt294] [rt7,rt7,rt7,rt7,rt7,rt7,rt295,rt295,rt0,rt2,rt0,rt36,rt36,rt36,rt4,rt36,rt36,rt36,rt0,rt36,rt36,rt296,rt296,rt106,rt294],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt2,rt0,rt2,rt2,rt2,rt492,rt1,rt2,rt1,rt0,rt3,rt1,rt0,rt9,rt2,rt1,rt0,rt0,rt1,(136183340,1961215),rt842,rt9,(251828061,987447),rt398,rt294] [rt7,rt7,rt7,rt7,rt7,rt7,rt295,rt295,rt3,rt3,rt1,rt36,rt36,rt36,(246029110,1017745),rt36,rt36,rt36,(246029110,1017745),rt36,rt36,rt296,rt296,rt398,rt294],
quote90 11937 114295164325 4990399097 142333833 1868537 0 0 0 0 0 0 [rt1,rt4,rt0,rt0,rt4,(169650450,1539603),rt0,rt0,rt1,rt3,(304638652,801768),rt1,rt2,rt3,rt3,rt0,rt1,rt2,rt1,(139058555,1917890),(147472637,1793025),rt1,rt3,(145715698,1817578),(144786342,1831582)] [rt684,rt684,rt684,rt684,rt684,rt684,(69350727,3974759),(69350727,3974759),rt1,rt3,(248676375,1002786),rt399,rt399,rt399,(248676375,1002786),rt399,rt399,rt399,(248676375,1002786),rt399,rt399,(143013106,1858302),(143013106,1858302),(145715698,1817578),(144786342,1831582)],
quote90 11937 113673112260 5478213892 130396771 2048409 0 0 0 0 0 0 [rt2,rt0,rt1,rt1,rt0,rt2,rt0,rt3,rt0,rt4,rt0,rt8,rt0,rt1,rt0,rt0,rt2,rt0,rt0,(135744265,1967831),rt842,rt0,rt3,rt398,rt294] [rt7,rt7,rt7,rt7,rt7,rt7,rt295,rt295,rt0,rt1,(246029110,1017745),rt36,rt36,rt36,rt1,rt36,rt36,rt36,rt1,rt36,rt36,rt296,rt296,rt398,rt294],
quote90 11937 114561555960 4797443290 139895822 1905274 0 0 0 0 0 0 [rt1,rt1,rt2,rt0,(226133044,1130170),(166744538,1572809),rt1,rt3,rt2,rt0,rt1,rt0,rt9,rt2,rt2,rt4,rt0,rt1,rt2,(138381649,1928090),(148144945,1785342),rt3,(252846906,983864),(145820687,1815996),(144858168,1830500)] [rt685,rt685,rt685,rt685,rt685,rt685,(70484409,3908940),(70484409,3908940),rt0,rt1,(249810056,996380),rt400,rt400,rt400,(249810056,996380),rt400,rt400,rt400,(249810056,996380),rt400,rt400,(143169846,1855940),(143169846,1855940),(145820687,1815996),(144858168,1830500)],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt4,rt6,rt10,rt4,rt4,rt115,rt4,rt4,rt4,rt0,rt2,rt8,rt0,rt6,rt0,rt6,rt4,rt0,rt1,(138548958,1925569),rt842,rt0,rt1,rt398,rt294] [rt7,rt7,rt7,rt7,rt7,rt7,rt295,rt295,rt4,rt4,rt1,rt36,rt36,rt36,rt2,rt36,rt36,rt36,rt1,rt36,rt36,rt296,rt296,rt398,rt294],
quote90 11937 115317435650 4704815918 171650399 1520498 0 0 0 0 0 0 [rt4,rt6,rt6,rt2,rt2,rt1,rt0,rt6,rt2,rt1,rt4,rt0,rt4,rt0,rt6,rt2,rt8,rt2,rt10,(147198213,1796161),(150052601,1763544),rt1,rt3,(146118588,1811507),(145061973,1827429)] [rt686,rt686,rt686,rt686,rt686,rt686,(73701203,3733230),(73701203,3733230),rt0,rt0,rt0,rt401,rt401,rt401,rt1,rt401,rt401,rt401,rt0,rt401,rt401,(139838535,1906137),(143614593,1849238),(146118588,1811507),(145061973,1827429)],
quote90 11937 122334441108 1753600055 195236773 1325025 0 0 0 0 0 0 [rt1,rt1,rt2,rt0,rt0,rt0,rt2,rt3,rt0,rt1,rt0,rt1,rt1,rt1,rt1,rt2,rt0,rt3,rt4,(153746901,1721330),(165252613,1589857),rt9,(259968207,958826),(148492235,1781374),(146685867,1802960)] [rt687,rt687,rt687,rt687,rt687,rt687,(99332289,2737293),(99332289,2737293),rt1,rt3,rt1,rt402,rt402,rt402,rt1,rt402,rt402,rt402,rt3,rt402,rt402,(147158290,1796617),(147158290,1796617),(148492235,1781374),(146685867,1802960)],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt2,rt8,rt2,rt10,rt8,rt105,rt1,rt1,rt6,rt0,rt0,rt0,rt2,rt2,rt0,rt4,rt1,rt0,rt0,(137080722,1947693),rt842,rt1,(252243969,985984),rt398,rt294] [rt7,rt7,rt7,rt7,rt7,rt7,rt295,rt295,rt0,rt0,rt0,rt36,rt36,rt36,rt0,rt36,rt36,rt36,rt1,rt36,rt36,rt296,rt296,rt398,rt294],
quote90 11937 114707950510 5365342224 145239103 1824760 0 0 0 0 0 0 [rt1,rt0,rt1,rt3,rt1,rt0,rt3,rt0,rt1,rt1,rt4,rt0,rt2,rt9,rt3,rt1,rt1,rt1,rt2,(139865195,1905736),(148514409,1781121),(358011211,663429),(253534482,981447),(145878382,1815127),(144897640,1829905)] [rt688,rt688,rt688,rt688,rt688,rt688,(71107420,3874909),(71107420,3874909),rt3,rt3,(250433067,992860),rt403,rt403,rt403,(250433067,992860),rt403,rt403,rt403,rt1,rt403,rt403,(143255982,1854642),(143255982,1854642),(145878382,1815127),(144897640,1829905)],
quote90 11937 115388344519 2711551488 148735670 1778592 0 0 0 0 0 0 [rt3,rt4,rt3,rt1,rt2,rt0,rt4,rt1,rt0,rt4,rt1,rt2,rt4,rt0,rt1,rt2,rt2,rt3,rt1,(140836006,1891107),(150231558,1761499),rt3,(253984422,979865),(146146534,1811086),(145081092,1827141)] [rt689,rt689,rt689,rt689,rt689,rt689,(74002970,3716747),(74002970,3716747),(304940662,800706),rt3,rt3,rt404,rt404,rt404,rt3,rt404,rt404,rt404,rt3,rt404,rt404,(143656315,1848610),(143656315,1848610),(146146534,1811086),(145081092,1827141)],
quote90 11937 114191972648 1584856021 135944316 1964816 0 0 0 0 0 0 [(320828702,744845),rt3,rt3,rt1,(219745677,1166262),rt917,rt0,rt0,rt0,rt0,rt3,rt2,rt1,rt4,rt2,rt0,rt0,rt0,rt1,(137284525,1944622),(147212206,1796001),(356278533,666692),(252338425,985652),(145675029,1818191),(144758519,1832001)] [rt84,rt84,rt84,rt84,rt84,rt84,(68911575,4002111),(68911575,4002111),rt3,rt3,(248237222,1005268),rt405,rt405,rt405,(248237222,1005268),rt405,rt405,rt405,(248237222,1005268),rt405,rt405,(142952390,1859217),(142952390,1859217),(145675029,1818191),(144758519,1832001)],
quote90 11937 114029101476 3706668520 151925961 1742138 0 0 0 0 0 0 [rt1,rt2,rt1,rt0,rt1,(181083492,1442321),rt2,rt3,rt1,rt0,rt3,rt0,rt3,rt2,rt2,rt0,rt0,rt1,rt1,(141721782,1877760),(150984615,1752894),rt9,(254394951,978422),(146264132,1809314),(145161545,1825929)] [rt131,rt131,rt131,rt131,rt131,rt131,(75272815,3651043),(75272815,3651043),rt3,rt3,rt3,rt531,rt531,rt531,rt3,rt531,rt531,rt531,rt3,rt531,(121342867,2217119),(143831881,1845964),(143831881,1845964),(146264132,1809314),(145161545,1825929)]]
private theorem success : checkAll p_3_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22087275717096180,40558271428033520,35914267387837032,48142938412972960,30746939429499428,44467625568073680,42674622098137872,50152983550910720⟩,⟨22087275322732564,37160091119556320,31489629658836344,43098593268601824,27886157273002592,40363184964673808,36423647688506176,45436823193119104⟩,⟨12962906411234946,28504499409106596,28171151286650400,35499763325927004,25855948479189916,33515991567014208,31594137177922112,37954140509424360⟩,⟨12962903459029498,26895805251858292,28171148334444952,34741184741585908,23264498223768508,32723106961858528,31594134225716664,37295821422905520⟩,⟨10348962355592416,25094570426946436,26788577489385444,33107103832642924,21278404836881440,30867256157413104,30392020376387788,35804847456650312⟩,⟨8890738386383672,25094570093102776,23500654128783152,31504596817659940,20036422402891272,30211268808743660,27993314797613320,34440882039629696⟩,⟨8061475834370982,22079055706257180,23500651023681188,30015070745793912,18926270537619520,27837841647232160,27647722410293648,32992847298580240⟩,⟨8061475276473658,22079055148359856,21570753567120088,29023068307954500,18020870421118148,27357942260920256,26141974801546056,32071354140405264⟩,⟨2786897358146899,20694006592828124,19640853094040484,27846154649529224,13998815569175492,26017635327387316,23884111610327624,30636520924667796⟩,⟨2786897083188619,18676303868891680,19640852819082204,26921613354234184,13998815294217212,24663401840236152,23884111335369344,29875685797389496⟩,⟨2786896806855823,18676303592558884,19640852542749408,26921613077901388,13998815017884416,24663401563903356,23884111059036548,29875685521056700⟩,⟨2203437930723716,16709040521645914,19640849359590152,26020182399913792,13929240171443004,23343020998856040,23884107875877292,29133868356885428⟩,⟨2203437265315928,16709039856238126,16734613456037958,24468324754794692,13060661562278232,22851614372173428,21818270064395208,27894622634743504⟩,⟨2203436908585568,10039766191003082,10922142623018786,17089252238767102,8717771486762950,15613860159719028,15357992833298348,20504483211304676⟩,⟨3877765882,4922484336611378,5373615157960149,10296095616805644,6137865566849712,11110829222993896,11511476847043980,16484440503188162⟩]
private theorem credit : claim92 p_3_1_0_0_0 mn introIndices startCap (flat92 51349027525531088) qs92 = true := by decide +kernel
private theorem amount : price p_3_1_0_0_0 lg 51349027525531088 ≤ 117224051281221482 := by decide +kernel
theorem cert : Cert p_3_1_0_0_0 vx1 117224051281221482 := approve _ lg mn tickets _ success 51349027525531088 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_3_1_0_0_0 117224051281221482 ≤ 121003452592094551 := by decide +kernel
end p_3_1_0_0_0_v
namespace p_9_0_0_0_0_v
private def lg : Ledger := ⟨vx1,vx21,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![836164218609,35795298679,5868959543,103824693],
vx0,
![3119939813602,17867746676,22628039226,0],
![0,0,567988756,0],
![0,140265626393,14069842240,0],
![0,0,0,534375503],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,7244623633,3608051644,0],
![28052715489940,904748800914,168610100292,1668927974],
![37092360665588,192872916964,0,0],
vx0,
![0,140163901824,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2513959183261,128783643253,18469757271,464365621]
  | some i => match i.val with
    | 1 => ![339162335914,51041092931,8669967153,546762873]
    | 3 => ![805804793802,56824507411,12098328143,288942867]
    | 4 => ![1471964133802,52578385776,19235937922,354778694]
    | 5 => vx3
    | 7 => vx3
    | 9 => ![2236194202849,130977636641,22840338764,525972476]
    | 10 => vx3
    | 12 => ![2262156236091,131379084143,20089521049,519361912]
    | 13 => ![2094334871261,131217734240,16578822279,562667710]
    | 15 => ![2454535927355,134354413001,20667996710,477028172]
    | 16 => ![3350924657261,144294486808,24618836064,394101816]
    | 17 => vx3
    | 18 => ![2336061536261,132426407163,18255145424,502275870]
    | 23 => ![2454321341261,132080177924,18036489679,477073918]
    | 24 => ![2454321341261,132080177924,18036489679,477073918]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(187292156,1390866),(151042049,1752238),rt0,(141887982,1875256),(128282290,2083798),(94591962,2875392),rt2,(94034330,2894718),rt1,rt2,rt2,rt0,rt1,rt0,rt1,rt4,rt2,rt1,rt9,(123528048,2175137),(99716713,2726142),rt9,rt527,rt106,rt107] [rt24,rt24,rt24,rt24,rt24,rt24,(67405038,4095941),(67405038,4095941),(212705532,1206044),rt1,rt690,rt149,rt149,rt149,rt690,rt149,rt149,rt149,rt690,rt149,rt149,rt134,rt134,rt106,rt107],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt1,(206338188,1242023),rt2,(193832839,1336660),rt0,(129221867,2066112),rt1,(115197050,2335193),rt3,rt0,rt3,rt4,rt0,rt0,rt1,rt1,rt0,rt0,rt0,(131594779,2030357),(108612592,2492176),rt1,(248795925,1002111),rt691,rt692] [rt135,rt135,rt135,rt135,rt135,rt135,(82574775,3318902),(82574775,3318902),rt0,(235156933,1079179),rt693,rt150,rt150,rt150,rt693,rt150,rt150,rt150,rt693,rt150,rt150,rt694,rt694,rt691,rt692],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt1,rt1,rt2,rt1,rt2,(201318939,1274618),rt0,(159256372,1658374),rt2,rt0,rt3,rt1,rt1,rt2,rt2,rt2,rt0,rt3,rt3,(148389156,1782552),(121311987,2217712),rt3,rt3,rt695,(145638732,1818738)] [rt696,rt696,rt696,rt696,rt696,rt696,(104269056,2595804),(104269056,2595804),rt1,(262652370,949389),(204562865,1252055),rt406,rt406,rt406,rt0,rt406,rt406,rt406,rt1,rt406,rt406,rt697,rt697,rt695,(145638732,1818738)],
quote90 11937 131216935897 4503240457 135210282 1975877 0 0 0 0 0 0 [rt4,rt1,rt4,rt4,rt6,rt105,rt2,rt532,rt6,rt1,rt0,rt0,rt4,rt1,rt4,rt6,rt4,rt4,rt6,rt407,rt10,rt3,rt1,rt80,rt58] [rt7,rt7,rt7,rt7,rt7,rt7,rt28,rt28,rt2,rt2,rt0,rt14,rt14,rt14,rt4,rt14,rt14,rt14,rt0,rt14,rt14,rt88,rt88,rt80,rt58],
quote90 11937 131216935897 4788317419 135210282 1975877 0 0 0 0 0 0 [rt2,rt0,rt0,rt0,rt0,rt105,rt0,rt532,rt0,rt1,rt1,rt1,rt0,rt1,rt1,rt2,rt3,rt0,rt0,rt407,rt330,rt3,rt1,rt80,rt58] [rt7,rt7,rt7,rt7,rt7,rt7,rt28,rt28,rt698,rt1,rt129,rt14,rt14,rt14,rt129,rt14,rt14,rt14,rt129,rt14,rt14,rt88,rt88,rt80,rt58],
quote90 11937 130976773617 4382072626 193562121 1338903 0 0 0 0 0 0 [rt4,rt3,rt2,rt2,rt0,rt0,rt0,(177217838,1474358),rt2,rt3,rt3,rt9,rt2,rt3,rt3,rt1,rt3,rt0,rt3,(155235644,1704318),(118047471,2280431),rt3,rt1,(152199989,1739006),(145289967,1823993)] [rt699,rt699,rt699,rt699,rt699,rt699,(98764252,2753769),(98764252,2753769),rt3,rt3,(199058062,1293356),rt408,rt408,rt408,(199058062,1293356),rt408,rt408,rt408,(199058062,1293356),rt408,rt408,(152200060,1739005),(152200060,1739005),(152199989,1739006),(145289967,1823993)],
quote90 11937 131216935897 4907401961 135210282 1975877 0 0 0 0 0 0 [rt4,rt0,rt1,rt4,rt0,rt2,rt2,rt4,rt0,rt6,rt0,rt4,rt1,rt1,rt0,rt1,rt3,rt2,rt0,rt407,rt330,rt2,rt3,rt80,rt58] [rt7,rt7,rt7,rt7,rt7,rt7,rt28,rt28,rt1,rt698,rt129,rt14,rt14,rt14,rt129,rt14,rt14,rt14,rt129,rt14,rt14,rt88,rt88,rt80,rt58],
quote90 11937 131378296233 4158342912 170250102 1532751 0 0 0 0 0 0 [rt2,(324024469,733609),rt0,rt1,rt1,rt1,rt0,(160237478,1647164),rt4,rt0,rt1,rt1,rt1,rt2,rt2,rt0,rt2,rt3,rt2,(148763130,1778279),(118542401,2270922),rt9,rt0,rt945,rt946] [rt241,rt241,rt241,rt241,rt241,rt241,rt947,rt947,rt3,rt3,rt700,rt151,rt151,rt151,rt700,rt151,rt151,rt151,rt700,rt151,rt151,rt948,rt948,rt945,rt946],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt1,rt0,rt2,rt6,rt2,rt2,rt4,(138566499,1925305),rt8,rt1,rt0,rt4,rt0,rt6,rt0,rt8,rt0,rt4,rt0,(140502663,1896130),rt330,rt1,rt1,(148199020,1784725),rt58] [rt7,rt7,rt7,rt7,rt7,rt7,rt28,rt28,rt1,rt0,rt0,rt14,rt14,rt14,rt0,rt14,rt14,rt14,rt2,rt14,rt14,rt701,rt701,(148199020,1784725),rt58],
quote90 11937 134353592551 3971230761 175152444 1491475 0 0 0 0 0 0 [rt8,rt4,rt6,rt4,rt3,rt0,rt2,(163808320,1606360),rt0,rt1,rt1,rt2,rt6,rt2,rt8,rt1,rt2,rt10,rt4,(150124251,1762725),rt8,rt3,rt3,rt702,rt703] [rt89,rt89,rt89,rt89,rt89,rt89,rt409,rt409,rt2,rt1,rt0,rt152,rt152,rt152,rt4,rt152,rt152,rt152,rt0,rt152,rt152,rt949,rt949,rt702,rt703],
quote90 11937 144293660043 443835066 208634130 1229050 0 0 0 0 0 0 [rt3,rt3,rt4,rt4,rt3,rt843,rt1,(188196215,1383374),rt2,rt1,rt0,rt1,rt3,rt0,rt2,rt2,rt0,rt3,rt1,(159420343,1656501),(139298240,1914279),rt3,rt3,rt704,rt705] [rt59,rt59,rt59,rt59,rt59,rt59,rt297,rt297,rt3,rt3,rt706,rt215,rt215,rt215,rt706,rt215,rt215,rt215,rt706,rt215,(145044037,1827699),rt707,rt707,rt704,rt705],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt0,rt0,rt1,rt8,rt2,rt2,rt0,rt532,rt2,rt0,rt0,rt1,rt2,rt2,rt0,rt2,rt0,rt0,rt0,rt407,rt330,rt0,rt950,rt80,rt58] [rt7,rt7,rt7,rt7,rt7,rt7,rt28,rt28,rt1,rt698,rt129,rt14,rt14,rt14,rt129,rt14,rt14,rt14,rt129,rt14,rt14,rt88,rt88,rt80,rt58],
quote90 11937 132425615909 4777118690 154704550 1710387 0 0 0 0 0 0 [rt1,rt0,rt0,rt0,rt0,(184395345,1414874),(301551264,812623),(148914175,1776553),rt3,rt3,rt3,rt0,rt0,rt9,rt3,rt1,rt1,rt2,rt1,(144446954,1836696),(119951302,2243854),rt1,rt3,(149270153,1772485),(145493363,1820929)] [rt708,rt708,rt708,rt708,rt708,rt708,(101974595,2660649),(101974595,2660649),rt3,rt1,(202268404,1266750),rt533,rt533,rt533,(202268404,1266750),rt533,rt533,rt533,(202268404,1266750),rt533,(124899073,2148797),(149270224,1772484),(149270224,1772484),(149270153,1772485),(145493363,1820929)],
quote90 11937 132079350776 1791594791 152851531 1731561 0 0 0 0 0 0 [rt9,(290911059,850033),rt0,rt2,rt1,rt951,rt0,rt230,rt0,rt2,rt2,rt1,rt2,rt0,rt1,rt2,rt0,rt1,rt2,(143932468,1844449),rt844,rt3,rt1,rt952,rt153] [rt21,rt21,rt21,rt21,rt21,rt21,rt81,rt81,rt3,rt3,rt280,rt216,rt216,rt216,rt280,rt216,rt216,rt216,rt280,rt216,rt845,rt953,rt953,rt952,rt153],
quote90 11937 132079350776 419472151 152851531 1731561 0 0 0 0 0 0 [rt1,rt1,rt3,rt1,rt1,rt951,rt3,rt230,rt0,rt0,rt3,rt2,rt1,rt2,rt0,rt0,rt1,rt1,rt1,(143932468,1844449),rt844,rt3,rt3,rt952,rt153] [rt21,rt21,rt21,rt21,rt21,rt21,rt81,rt81,rt3,rt3,rt280,rt216,rt216,rt216,rt280,rt216,rt216,rt216,rt280,rt216,rt845,rt953,rt953,rt952,rt153],
quote90 11937 128782812204 3695314751 156523296 1689605 0 0 0 0 0 0 [rt0,rt1,rt2,rt0,rt1,(186563143,1396908),rt0,(150238941,1761415),rt0,rt0,rt3,rt1,rt1,rt0,rt2,rt2,rt0,rt9,rt1,(144951923,1829087),(123342667,2178699),rt1,rt3,(149407285,1770918),(145855680,1815469)] [rt85,rt85,rt85,rt85,rt85,rt85,rt954,rt954,rt3,rt3,rt1,rt14,rt14,rt14,(207987108,1232706),rt14,rt14,rt14,rt1,rt14,(128430325,2080954),(149407356,1770917),(149407356,1770917),(149407285,1770918),(145855680,1815469)]]
private theorem success : checkAll p_9_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨30206892586227240,48677888297164568,44033884256968080,56262555282104000,38866556298630480,52587242437204736,50794238967268920,58272600420041776⟩,⟨30206891036897552,45279706833721312,39609245373001320,51218208982766808,36005772987167576,48482800678838784,44543263402671152,53556438907284072⟩,⟨16518266273808714,33650585606159640,36290767045802112,43619379085078712,30732278520613692,40606040501032584,39713752937073816,46073756268576056⟩,⟨16518264143697530,31877238141647224,36290764915690928,42860801322831880,29081929058390476,39584017394000848,39713750806962632,45415438004151488⟩,⟨13584105592389910,29771641243665272,34493262582230464,40924941069854408,26330769200858320,37398685837261680,38313142078345568,43780084197617792⟩,⟨13098746131726642,29285023359485748,30311430490023488,38694280410377712,24882284005657140,36531975530114136,35279708136042688,42070903442565664⟩,⟨10931032767038954,26272776691572796,30311428238935632,37134241066488512,23975855764266936,33741580999556908,34897530681414896,40524543664564712⟩,⟨10931032616216674,26272776540750516,27888878654126268,35776557868801764,22888787030342324,33119180489735952,33062034289963940,39351663571298568⟩,⟨5269892290474514,24000075993736292,25466326734078076,34221571055395800,17997363606078356,31422397536956808,30380462544393928,37566882439116272⟩,⟨5269892141838650,21889632610930084,25466326585442212,33235064504357940,17997363457442492,29909717508785340,30380462395758064,36757144837553944⟩,⟨5269891899609570,21889632368701004,25466326343213132,33235064262128860,17997363215213412,29909717266556260,30380462153528984,36757144595324864⟩,⟨4187551560338388,19831947929160352,25466324056988560,32273218233562340,17882277492471670,28434852097784480,30380459867304412,35967648292496996⟩,⟨4187550508565640,19831946877387604,21919860922440784,30043451552453052,16867852297577938,27797598885372904,27825016012519876,34377921276626508⟩,⟨4187550202862004,10548031544161398,14826936451187090,21401218360108800,11795731276269384,19364368448492352,19996064712978516,25568154894707764⟩,⟨5528149832,5416798158887868,7234526500389390,12651319131127428,7917877911488949,13386681378609192,15152398883728506,20621202350848748⟩]
private theorem credit : claim92 p_9_0_0_0_0 mn introIndices startCap (flat92 59468644628106424) qs92 = true := by decide +kernel
private theorem amount : price p_9_0_0_0_0 lg 59468644628106424 ≤ 115903502137939005 := by decide +kernel
theorem cert : Cert p_9_0_0_0_0 vx1 115903502137939005 := approve _ lg mn tickets _ success 59468644628106424 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_9_0_0_0_0 115903502137939005 ≤ 119831903497562018 := by decide +kernel
end p_9_0_0_0_0_v
namespace p_9_1_1_0_0_v
private def lg : Ledger := ⟨vx1,vx21,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![836164218609,34199834857,5873841432,90210435],
vx0,
![3119939813602,17248678248,23191146093,0],
![0,140265626393,0,0],
![0,0,14069842240,0],
![0,0,0,449686878],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,7244623633,172218151935,0],
![28002685825544,1240000151951,0,1697664364],
vx0,
![37142390329984,0,0,1268],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2454321341261,130998175503,18031607085,562668070]
  | some i => match i.val with
    | 1 => ![339162335914,51041092931,8669967154,546762873]
    | 3 => ![805804793802,56824507411,12098328144,288942867]
    | 4 => ![1486498353957,51596681600,19235937922,385046874]
    | 5 => vx8
    | 7 => vx8
    | 9 => ![2231789848349,133124003074,22461719880,536877430]
    | 10 => vx8
    | 12 => ![2262156236091,133593616393,20089521050,531179578]
    | 13 => ![2094334871261,131217741005,16578822280,562668941]
    | 15 => ![2454535927355,136568945251,20667996710,843802114]
    | 16 => ![3350924657261,146509019058,24618836065,463667041]
    | 17 => vx8
    | 18 => ![2347153717261,133562084644,17573861800,544167511]
    | 23 => ![2454321341261,134286948260,18031607221,538937281]
    | 24 => ![2454321341261,134286948260,18031607221,538937281]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(187292156,1390866),(151042049,1752238),rt2,(141887982,1875256),(128282290,2083798),(94591962,2875392),rt4,(94064465,2893674),rt0,rt2,rt2,rt0,rt3,rt1,rt0,rt2,rt1,rt1,rt3,(123528048,2175137),(99716713,2726142),rt1,rt527,rt106,rt107] [rt24,rt24,rt24,rt24,rt24,rt24,rt955,rt955,rt1,rt1,rt690,rt149,rt149,rt149,rt690,rt149,rt149,rt149,rt690,rt149,rt149,rt134,rt134,rt106,rt107],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt0,rt0,rt0,(193832839,1336660),rt0,(129221867,2066112),(233335108,1089474),(115227185,2334614),rt0,rt1,rt1,rt1,rt0,rt1,rt0,rt3,rt2,rt0,rt4,(131594779,2030357),(108612592,2492176),rt3,rt1,rt691,rt692] [rt135,rt135,rt135,rt135,rt135,rt135,rt956,rt956,(235156933,1079179),(235156933,1079179),rt693,rt150,rt150,rt150,rt693,rt150,rt150,rt150,rt693,rt150,rt150,rt694,rt694,rt691,rt692],
quote90 11937 51595897299 8113847135 204849302 1250436 204849302 1250436 160421219 1645064 80404011 3407490 [rt9,rt1,rt1,rt0,rt0,(201318939,1274618),rt2,(159286507,1658030),rt1,rt0,rt3,rt2,rt3,rt0,rt0,rt0,rt2,rt3,rt9,(148389156,1782552),(121589063,2212389),rt1,rt3,rt695,rt957] [rt242,rt242,rt242,rt242,rt242,rt242,rt958,rt958,rt3,rt3,(205030086,1249415),rt410,rt410,rt410,(205030086,1249415),rt410,rt410,rt410,(205030086,1249415),rt410,rt410,rt697,rt697,rt695,rt957],
quote90 11937 131216935897 4503240457 135210282 1975877 0 0 0 0 0 0 [rt4,rt2,rt6,rt4,rt6,rt105,rt1,rt281,rt8,rt0,rt1,rt0,rt6,rt0,rt10,rt6,rt4,rt8,rt4,rt407,rt330,rt3,rt950,rt80,rt58] [rt7,rt7,rt7,rt7,rt7,rt7,rt28,rt28,rt0,rt0,rt2,rt14,rt14,rt14,rt2,rt14,rt14,rt14,rt2,rt14,rt14,rt88,rt88,rt80,rt58],
quote90 11937 131216935897 4788317419 135210282 1975877 0 0 0 0 0 0 [rt0,rt1,rt2,rt0,rt2,rt105,rt1,rt281,rt2,rt2,rt3,rt3,rt0,rt1,rt2,rt0,rt9,rt4,rt0,rt407,rt330,rt3,rt3,rt80,rt58] [rt7,rt7,rt7,rt7,rt7,rt7,rt28,rt28,rt698,rt698,rt129,rt14,rt14,rt14,rt129,rt14,rt14,rt14,rt129,rt14,rt14,rt88,rt88,rt80,rt58],
quote90 11937 133123189257 4303799516 190353487 1365495 0 0 0 0 0 0 [rt2,rt3,rt0,rt2,rt1,rt0,rt0,(174910820,1493477),rt4,rt1,rt9,rt3,rt0,rt3,rt1,rt1,rt1,rt1,rt3,(154344776,1714498),(117963509,2282044),rt3,rt1,(151958060,1741771),(145280997,1824129)] [rt709,rt709,rt709,rt709,rt709,rt709,(98622670,2757876),(98622670,2757876),rt3,rt3,(198916479,1294529),rt411,rt411,rt411,(198916479,1294529),rt411,rt411,rt411,(198916479,1294529),rt411,rt411,(151958131,1741770),(151958131,1741770),(151958060,1741771),(145280997,1824129)],
quote90 11937 131216935897 4907401961 135210282 1975877 0 0 0 0 0 0 [rt4,rt4,rt0,rt0,rt4,rt105,rt3,rt281,rt1,rt12,rt1,rt4,rt0,rt1,rt0,rt0,rt0,rt2,rt1,rt407,rt330,rt1,rt3,rt80,rt58] [rt7,rt7,rt7,rt7,rt7,rt7,rt28,rt28,rt698,rt1,rt129,rt14,rt14,rt14,rt129,rt14,rt14,rt14,rt129,rt14,rt14,rt88,rt88,rt80,rt58],
quote90 11937 133592828484 4074182226 170250102 1532751 0 0 0 0 0 0 [rt0,rt3,rt0,rt0,rt4,rt1,rt0,(160267613,1646819),rt1,rt0,rt0,rt0,rt9,rt1,rt1,rt2,rt2,rt9,rt0,(148763130,1778279),(118542401,2270922),rt3,rt1,rt945,rt946] [rt241,rt241,rt241,rt241,rt241,rt241,rt947,rt947,rt1,rt3,rt700,rt151,rt151,rt151,rt700,rt151,rt151,rt151,rt700,rt151,rt151,rt948,rt948,rt945,rt946],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt1,rt1,rt6,rt4,rt4,rt2,rt10,(138596634,1924851),rt6,rt0,rt0,rt8,rt1,rt6,rt0,rt4,rt0,rt2,rt1,(140502663,1896130),rt330,rt3,rt0,rt80,rt58] [rt7,rt7,rt7,rt7,rt7,rt7,rt28,rt28,rt0,rt4,rt0,rt14,rt14,rt14,rt129,rt14,rt14,rt14,rt0,rt14,rt14,rt701,rt701,rt80,rt58],
quote90 11937 136568124801 3885890637 175152444 1491475 0 0 0 0 0 0 [rt8,rt10,rt2,rt6,rt2,rt0,rt0,rt4,rt1,rt0,rt2,rt0,rt8,rt1,rt4,rt1,rt6,rt4,rt4,(150124251,1762725),rt10,rt3,rt3,rt702,rt703] [rt89,rt89,rt89,rt89,rt89,rt89,rt409,rt409,rt1,rt4,rt0,rt152,rt152,rt152,rt1,rt152,rt152,rt152,rt0,rt152,rt152,(135672135,1968918),rt949,rt702,rt703],
quote90 11937 146508192293 311748546 208634130 1229050 0 0 0 0 0 0 [rt3,rt3,rt0,rt1,rt9,rt843,rt4,(188226350,1383124),rt4,rt1,rt0,rt2,rt1,rt1,rt1,rt2,rt0,rt3,rt0,(159420343,1656501),(139298240,1914279),rt9,rt1,rt704,rt705] [rt59,rt59,rt59,rt59,rt59,rt59,rt297,rt297,rt3,rt3,rt706,rt215,rt215,rt215,rt706,rt215,rt215,rt215,rt706,rt215,(145044037,1827699),rt707,rt707,rt704,rt705],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt1,rt1,rt3,rt6,rt10,rt105,rt0,rt281,rt6,rt1,rt1,rt2,rt0,rt1,rt1,rt4,rt0,rt1,rt0,rt407,rt330,rt0,rt950,rt80,rt58] [rt7,rt7,rt7,rt7,rt7,rt7,rt28,rt28,rt0,rt0,rt129,rt14,rt14,rt14,rt129,rt14,rt14,rt14,rt129,rt14,rt14,rt88,rt88,rt80,rt58],
quote90 11937 133561263929 4739415365 148930959 1776361 0 0 0 0 0 0 [rt1,rt0,rt2,rt0,rt0,(177513691,1471906),rt1,(144738855,1832298),rt1,rt3,rt3,rt2,rt1,rt1,rt3,rt3,rt3,rt3,rt3,(142843933,1860851),(120162755,2239792),rt1,rt3,(148834828,1777459),(145515954,1820588)] [rt710,rt710,rt710,rt710,rt710,rt710,(102331159,2650306),(102331159,2650306),rt1,rt1,(202624968,1263795),rt534,rt534,rt534,(202624968,1263795),rt534,rt534,rt534,(202624968,1263795),rt534,(125119248,2144567),(148834899,1777458),(148834899,1777458),(148834828,1777459),(145515954,1820588)],
quote90 11937 134286152042 1669962723 152810159 1732034 0 0 0 0 0 0 [rt3,rt3,rt0,rt0,rt846,rt412,rt2,rt230,rt1,rt4,rt1,rt1,rt1,rt0,rt1,rt0,rt1,rt1,rt2,(143920981,1844622),rt844,rt1,rt3,rt243,rt153] [rt21,rt21,rt21,rt21,rt21,rt21,rt81,rt81,rt3,rt1,rt1,rt217,rt217,rt217,rt1,rt217,rt217,rt217,rt280,rt217,rt845,rt244,rt244,rt243,rt153],
quote90 11383 134286152042 276350969 152810159 1732034 0 0 0 0 0 0 [rt3,rt3,rt3,rt3,rt846,rt412,rt3,rt230,rt0,rt1,rt3,rt0,rt0,rt2,rt0,rt1,rt0,rt4,rt2,(143920981,1844622),rt844,rt9,rt1,rt243,rt153] [rt21,rt21,rt21,rt21,rt21,rt21,rt81,rt81,rt3,rt3,rt280,rt217,rt217,rt217,rt280,rt217,rt217,rt217,rt280,rt217,rt845,rt244,rt244,rt243,rt153],
quote90 11937 130997344454 1778653247 152810159 1732034 0 0 0 0 0 0 [rt4,rt0,rt1,rt2,rt2,rt412,rt0,rt230,rt1,rt2,rt1,rt2,rt3,rt1,rt0,rt0,rt1,rt3,rt1,(143920981,1844622),rt844,rt0,rt1,rt243,rt153] [rt21,rt21,rt21,rt21,rt21,rt21,rt81,rt81,rt3,(264587473,942585),rt1,rt14,rt14,rt14,rt280,rt14,rt14,rt14,rt1,rt14,rt845,rt244,rt244,rt243,rt153]]
private theorem success : checkAll p_9_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨26938731707967624,45409727418904944,40765723378708464,52994394403844384,35598395420370860,49319081558945120,47526078089009312,55004439541782160⟩,⟨26938730158302604,42011545955126360,36341084494406368,47950048104171856,32737612108572628,45214639800243832,41275102524076208,50288278028689136⟩,⟨13250105535770468,30382424868121392,33022606307763868,40351218347040464,27680131348751592,37312938862007264,36445592199035568,42805595530537808⟩,⟨13250100742802692,28609074740752384,33022601514796092,39592637921937040,25813765657495636,36315853993106000,36445587406067792,42147274603256640⟩,⟨10315939404653594,26503475055928964,31225096394494156,37656774882118096,23062603013122004,34130519649525380,35044975890609252,40511918009881472⟩,⟨9830577401141830,26016854628900988,27043261759438676,35426111679792900,21614115275072320,33263806799529328,32011539405457872,38802734711980840⟩,⟨7662861105256286,23004605029790128,27043256577152964,33866069404705840,20707684102484268,30473409337774244,31629359019632224,37256372002782032⟩,⟨7662860954398694,23004604878932536,24620706992308288,32508386206983788,19620615368524344,29851008827917976,29793862628145896,36083491909480584⟩,⟨2001717002057442,20731900705319232,22198151445661004,30953395766978732,14729188317661282,28154222248539740,27112287255976784,34298707150699200⟩,⟨2001716853421570,18621457322513016,22198151297025132,29966889215940860,14729188169025410,26641542220368268,27112287107340912,33488969549136860⟩,⟨2001716611088358,18621457080179804,22198151054691920,29966888973607648,14729187926692198,26641541978035056,27112286865007724,33488969306803648⟩,⟨919373575316822,16563769944138792,22198146071966992,29005040248540776,14614099507450092,25166674112762916,27112281882282796,32699470307475416⟩,⟨919368166288454,16563764535110424,18651678580163596,26776918330375224,13599669955300744,24529416543095724,24556833670242652,31109738934349320⟩,⟨919367928649799,8160066378292491,9951540042307452,18133620448054196,8527549002057175,16096186174280152,16727882438766296,22300206365358596⟩,⟨3045528432,5189034255182118,5614774434792029,10803805644445714,6498700585715460,11738508800776888,12113471974979056,17353280190040488⟩]
private theorem credit : claim92 p_9_1_1_0_0 mn introIndices startCap (flat92 56200483750853840) qs92 = true := by decide +kernel
private theorem amount : price p_9_1_1_0_0 lg 56200483750853840 ≤ 112497567297972982 := by decide +kernel
theorem cert : Cert p_9_1_1_0_0 vx1 112497567297972982 := approve _ lg mn tickets _ success 56200483750853840 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_9_1_1_0_0 112497567297972982 ≤ 116095141653790683 := by decide +kernel
end p_9_1_1_0_0_v
namespace p_9_8_8_0_0_v
private def lg : Ledger := ⟨vx1,![945677330624,109439184760,769608959,386030275],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![836164218609,35795298679,5868959543,103824693],
vx0,
![438325332472,0,29991356312,0],
vx0,
![0,101643001613,0,0],
![0,0,0,696667870],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,54929251789,10663300127,1667277232],
![29028747572900,890753500746,157237195951,0],
vx0,
![35568922529593,355837862255,0,1672],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2513958970426,128783608065,18469757367,464364986]
  | some i => match i.val with
    | 1 => ![339162332019,51041109131,8669966992,546762981]
    | 3 => ![805804793802,56824507411,12098327938,292190407]
    | 4 => ![1471964133802,52578385776,19235937844,354778694]
    | 5 => ![2094334839955,131217734240,15954821643,562668789]
    | 7 => vx22
    | 9 => ![2231945264426,133016097533,22539681204,527054360]
    | 10 => vx22
    | 12 => ![2277692824815,134422981138,18775008847,515406040]
    | 13 => ![2094334839955,131217734240,16578821667,562668789]
    | 15 => ![2454535927355,138208289817,20667997057,477028172]
    | 16 => ![3350924524775,147260607924,24618836427,371709161]
    | 17 => vx22
    | 18 => ![2338943162951,133029512509,18078152187,501661948]
    | 23 => ![2454321294987,132946222550,18036489209,477073918]
    | 24 => ![2454321294987,132946222550,18036489209,477073918]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(188791468,1378441),rt2,rt2,(143023825,1858140),(129309216,2064796),(95349190,2852828),(191356648,1357181),(94497081,2878681),rt1,rt1,(233504559,1088516),rt3,rt0,rt1,rt3,rt0,rt0,rt0,rt0,(106587934,2540480),rt959,rt3,rt847,rt218,rt50] [rt245,rt245,rt245,rt245,rt245,rt245,(67736744,4075282),(67736744,4075282),rt960,rt960,rt246,rt25,rt25,rt25,rt246,rt25,rt25,rt25,rt246,rt25,rt25,rt206,rt206,rt218,rt50],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt0,(207547311,1235191),rt2,(194968682,1327247),rt0,(129979095,2054702),(234211155,1084524),(115659801,2326303),rt2,rt2,rt1,rt0,rt0,rt0,rt1,rt3,rt4,rt1,rt0,(114654665,2348023),(57685897,4807159),rt1,(236236269,1073080),rt961,rt962] [rt247,rt247,rt247,rt247,rt247,rt247,(82906481,3305365),(82906481,3305365),rt963,rt963,rt711,rt154,rt154,rt154,rt711,rt154,rt154,rt154,rt711,rt154,rt154,rt964,rt964,rt961,rt962],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt1,rt1,rt0,rt0,rt0,(202076168,1268343),rt1,(159719123,1653087),rt0,rt1,rt1,rt2,rt3,rt1,rt0,rt1,rt1,rt3,rt2,(131449042,2032553),(70385291,3914354),rt3,(244019923,1029098),rt965,rt966] [rt248,rt248,rt248,rt248,rt248,rt248,rt967,rt967,rt968,rt968,rt712,rt219,rt219,rt219,rt712,rt219,rt219,rt219,rt712,rt219,(115422373,2330864),rt969,rt969,rt965,rt966],
quote90 11937 131216935897 4503240457 135210282 1975877 0 0 0 0 0 0 [rt4,rt0,rt2,rt8,rt10,rt2,rt4,rt532,rt4,rt0,rt2,rt0,rt6,rt1,rt6,rt8,rt6,rt8,rt2,rt413,rt298,rt1,rt848,rt970,rt120] [rt7,rt7,rt7,rt7,rt7,rt7,rt28,rt28,rt121,rt121,rt60,rt15,rt15,rt15,rt60,rt15,rt15,rt15,rt60,rt15,rt15,rt155,rt155,rt970,rt120],
quote90 11937 131216935897 4788317419 135210282 1975877 0 0 0 0 0 0 [rt1,rt2,rt2,rt0,rt2,rt105,rt0,rt532,rt0,rt0,rt3,rt3,rt2,rt9,rt1,rt1,rt1,rt1,rt1,rt413,rt298,rt9,rt848,rt220,rt120] [rt7,rt7,rt7,rt7,rt7,rt7,rt28,rt28,rt121,rt121,rt60,rt15,rt15,rt15,rt60,rt15,rt15,rt15,rt60,rt15,rt15,rt155,rt155,rt220,rt120],
quote90 11937 133015168663 4307738691 191014177 1360020 0 0 0 0 0 0 [rt0,rt1,rt2,rt1,rt2,rt0,rt4,(175361928,1489739),rt0,rt3,rt1,rt1,rt1,rt1,rt9,rt0,rt9,rt0,rt3,(137411711,1942705),(66845255,4130806),rt9,rt1,(144600738,1834379),(138704897,1923219)] [rt713,rt713,rt713,rt713,rt713,rt713,(98627664,2757731),(98627664,2757731),(144726545,1832483),(144726545,1832483),(112718102,2394226),rt414,rt414,rt414,(112718102,2394226),rt414,rt414,rt414,(112718102,2394226),rt414,rt414,(144600809,1834378),(144600809,1834378),(144600738,1834379),(138704897,1923219)],
quote90 11937 131216935897 4907401961 135210282 1975877 0 0 0 0 0 0 [rt2,rt2,rt0,rt2,rt0,rt2,rt2,rt532,rt1,rt8,rt0,rt4,rt3,rt4,rt0,rt0,rt2,rt1,rt1,rt413,rt298,rt2,rt0,rt220,rt120] [rt7,rt7,rt7,rt7,rt7,rt7,rt28,rt28,rt121,rt121,rt60,rt15,rt15,rt15,rt60,rt15,rt15,rt15,rt60,rt15,rt15,rt155,rt155,rt220,rt120],
quote90 11937 134422186302 4042663461 159110168 1660045 0 0 0 0 0 0 [rt1,rt3,rt1,rt0,rt2,rt0,rt2,(152123206,1739884),rt0,rt1,rt0,rt1,rt3,rt2,rt2,rt4,rt0,rt3,rt1,(128553657,2078585),(67717369,4076489),rt3,(242678005,1036681),rt971,rt972] [rt249,rt249,rt249,rt249,rt249,rt249,rt973,rt973,rt974,rt974,rt714,rt156,rt156,rt156,rt714,rt156,rt156,rt156,rt714,rt156,rt156,rt975,rt975,rt971,rt972],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt1,rt1,rt4,rt4,rt4,rt115,rt2,(138566499,1925305),rt4,rt1,rt0,rt6,rt0,rt4,rt1,rt4,rt0,rt0,rt0,(123386159,2177863),rt298,rt0,rt0,rt970,rt120] [rt7,rt7,rt7,rt7,rt7,rt7,rt28,rt28,rt121,rt121,rt60,rt15,rt15,rt15,rt60,rt15,rt15,rt15,rt60,rt15,rt15,rt976,rt976,rt970,rt120],
quote90 11937 138207492636 3822715285 175152444 1491475 0 0 0 0 0 0 [rt4,rt6,rt4,rt10,rt1,rt0,rt0,(163808320,1606360),rt0,rt2,rt0,rt2,rt6,rt0,rt10,rt0,rt2,rt10,rt8,(133007748,2009066),(71088634,3875935),rt9,rt0,(143404774,1852400),(139158238,1916388)] [rt89,rt89,rt89,rt89,rt89,rt89,rt409,rt409,(153913878,1719422),rt4,(119873519,2245348),rt535,rt535,rt535,(119873519,2245348),rt535,rt535,rt535,(119873519,2245348),rt535,(116575761,2308705),(143404845,1852399),(143404845,1852399),(143404774,1852400),(139158238,1916388)],
quote90 11695 147259818639 267034514 202924386 1261313 0 0 0 0 0 0 [rt9,rt3,rt1,rt3,rt3,rt843,rt1,(188196215,1383374),rt0,rt1,rt4,rt0,rt0,rt2,rt2,rt2,rt0,rt2,rt2,(142303840,1868989),(88177025,3097715),rt3,(249050772,1000671),rt977,rt978] [rt59,rt59,rt59,rt59,rt59,rt59,rt297,rt297,(190911922,1360867),rt0,rt715,rt221,rt221,rt221,rt715,rt221,rt221,rt221,rt715,rt221,(144598413,1834414),rt979,rt979,rt977,rt978],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt1,rt1,rt2,rt8,rt4,rt105,rt0,rt532,rt0,rt0,rt2,rt2,rt1,rt0,rt2,rt10,rt0,rt4,rt1,rt413,rt298,rt2,rt1,rt220,rt120] [rt7,rt7,rt7,rt7,rt7,rt7,rt28,rt28,rt121,rt121,rt60,rt15,rt15,rt15,rt60,rt15,rt15,rt15,rt60,rt15,rt15,rt155,rt155,rt220,rt120],
quote90 11937 133028721043 4757095700 153204608 1727527 0 0 0 0 0 0 [rt1,rt2,rt1,rt1,rt2,rt0,rt3,(147821625,1789037),rt0,rt0,rt1,rt0,rt4,rt3,rt3,rt3,rt0,rt0,rt4,(126913996,2110086),(68885021,4003764),rt3,(241918075,1040975),(141749921,1877336),(138922815,1919936)] [rt716,rt716,rt716,rt716,rt716,rt716,(102067228,2657962),(102067228,2657962),(149142838,1773940),(149142838,1773940),(116157666,2316738),rt536,rt536,rt536,(116157666,2316738),rt536,rt536,rt536,(116157666,2316738),rt536,(112962132,2388404),(141749992,1877335),(141749992,1877335),(141749921,1877336),(138922815,1919936)],
quote90 11937 132945409409 1743860315 152851531 1731561 0 0 0 0 0 0 [rt3,rt3,rt1,rt0,rt1,rt951,rt4,rt230,rt1,rt4,rt1,rt1,rt0,rt0,rt4,rt1,rt0,rt0,rt1,(126815965,2111969),rt849,rt9,(241872641,1041232),rt980,rt299] [rt21,rt21,rt21,rt21,rt21,rt21,rt81,rt81,rt300,rt300,rt207,rt222,rt222,rt222,rt207,rt222,rt222,rt222,rt207,rt222,rt850,rt981,rt981,rt980,rt299],
quote90 11937 132945409409 363047405 152851531 1731561 0 0 0 0 0 0 [rt3,rt1,rt3,rt3,(247075148,1011834),rt951,rt1,rt230,rt0,rt0,rt3,rt0,rt2,rt1,rt1,rt1,rt2,rt0,rt4,(126815965,2111969),rt849,rt3,(241872641,1041232),rt980,rt299] [rt21,rt21,rt21,rt21,rt21,rt21,rt81,rt81,rt300,rt300,rt207,rt222,rt222,rt222,rt207,rt222,rt222,rt222,rt207,rt222,rt850,rt981,rt981,rt980,rt299],
quote90 11937 128782812204 3695314751 156523296 1689605 0 0 0 0 0 0 [rt3,rt3,rt1,rt3,rt0,(186563143,1396908),rt4,(150238941,1761415),rt0,rt0,rt3,rt0,rt3,rt1,rt0,rt0,rt1,rt1,rt2,(127835420,2092384),(72221451,3814058),rt1,(242345125,1038562),(142000148,1873565),(139279263,1914565)] [rt85,rt85,rt85,rt85,rt85,rt85,rt954,rt954,(156366537,1691396),(156366537,1691396),(121783736,2208649),rt15,rt15,rt15,(121783736,2208649),rt15,rt15,rt15,(121783736,2208649),rt15,(118433427,2273015),(142000219,1873564),(142000219,1873564),(142000148,1873565),(139279263,1914565)]]
private theorem success : checkAll p_9_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨30206903090630840,48677898801568168,44033894761371680,56262565786507600,38866566803034080,52587252941608336,50794249471672520,58272610924445376⟩,⟨30206901610043392,45279717406867152,39609255946147160,51218219555912648,36005783560313416,48482811251984624,44543273975816992,53556449480429912⟩,⟨22123101404571648,33003462426643608,36290776393139512,43619388432416112,30732287867951092,40606049848369984,39713762284411216,46073765615913456⟩,⟨16518272040552364,31877246038502064,36290772812545768,42860809219686720,29081936955245316,39584025290855688,39713758703817472,45415445901006328⟩,⟨13584113959578510,29771649610853872,34493270949419064,40924949437043008,26330777568046920,37398694204450304,38313150445534160,43780092564806392⟩,⟨13098743605670814,29285020833429904,30311427963967608,38694277884321840,24882281479601260,36531973004058272,35279705609986808,42070900916509784⟩,⟨10931030706527442,26272774631061296,30311426178424120,37134239005977000,23975853703755428,33741578939045408,34897528620903384,40524541604053200⟩,⟨10931030541523682,26272774466057536,27888876579433276,35776555794108776,22888784955649336,33119178415042972,33062032215270948,39351661496605576⟩,⟨5269888032970188,24000071736231976,25466322476573748,34221566797891476,17997359348574028,31422393279452492,30380458286889600,37566878181611944⟩,⟨5269887870440328,21889628339531776,25466322314043888,33235060232959616,17997359186044168,29909713237387032,30380458124359740,36757140566155616⟩,⟨5269887683443364,21889628152534812,25466322127046924,33235060045962652,17997358999047204,29909713050390068,30380457937362776,36757140379158656⟩,⟨4187547826568832,19831944195390808,25466320323219004,32273214499792784,17882273758702114,28434848364014936,30380456133534856,35967644558727440⟩,⟨4187546427384448,19831942796206424,21919856841259592,30043447471271872,16867848216396746,27797594804191728,27825011931338684,34377917195445324⟩,⟨4187546268174100,10548027609473440,14826932516499186,21401214425420904,11795727341581480,19364364513804456,19996060778290612,25568150960019868⟩,⟨1626156652,5416794256894688,7234522598396210,12651315229134248,7917874009495769,13386677476616012,15152394981735326,20621198448855568⟩]
private theorem credit : claim92 p_9_8_8_0_0 mn introIndices startCap (flat92 59468659108580768) qs92 = true := by decide +kernel
private theorem amount : price p_9_8_8_0_0 lg 59468659108580768 ≤ 109401550049931889 := by decide +kernel
theorem cert : Cert p_9_8_8_0_0 vx1 109401550049931889 := approve _ lg mn tickets _ success 59468659108580768 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_9_8_8_0_0 109401550049931889 ≤ 113329951409554902 := by decide +kernel
end p_9_8_8_0_0_v
namespace p_9_9_0_0_0_v
private def lg : Ledger := ⟨vx1,vx21,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![836164218609,35506415989,5873841432,101452476],
vx0,
![1843486257574,591322378,13813205983,0],
vx0,
![0,133158241648,20167724202,0],
![0,0,0,591030834],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,935795631089,6025957097,1606942319],
![29322976776455,0,169472252987,0],
![37098552935101,0,0,0],
![0,333907303977,0,0],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2454321341261,128957824564,18031607084,477074597]
  | some i => match i.val with
    | 1 => ![339162341422,51041092931,8669967153,546762873]
    | 3 => ![805804793802,56824507411,12098328143,288942867]
    | 4 => ![1486498355498,51596681600,19235937888,385046874]
    | 5 => vx3
    | 7 => vx3
    | 9 => ![2234531272362,131743856740,22785701484,526395938]
    | 10 => vx3
    | 12 => ![2242647362869,131924826199,21740118724,524329358]
    | 13 => ![2094334871261,131217734240,16578822279,562667710]
    | 15 => ![2454535927355,136649559795,20667996710,772288372]
    | 16 => ![3350924657261,145476566401,24618836064,401804357]
    | 17 => vx3
    | 18 => ![2337835028261,132797578491,18146216729,501897976]
    | 23 => ![2454321341261,132578998765,18031607221,477074597]
    | 24 => ![2454321341261,132578998765,18031607221,477074597]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,(151042049,1752238),rt0,(141887982,1875256),(128282290,2083798),(94591962,2875392),rt0,(94064465,2893674),rt3,rt1,rt3,rt9,rt0,rt1,rt1,rt2,rt0,rt0,rt2,(115810264,2323412),(75382918,3645817),rt0,rt1,rt106,rt107] [rt24,rt24,rt24,rt24,rt24,rt24,rt955,rt955,(163211423,1613181),(163211423,1613181),(127114773,2106229),rt415,rt415,rt415,(127114773,2106229),rt415,rt415,rt415,(127114773,2106229),rt415,rt415,rt134,rt134,rt106,rt107],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt0,(206338188,1242023),rt0,(193832839,1336660),rt2,(129221867,2066112),(233335108,1089474),(115227185,2334614),rt1,rt0,rt1,rt0,rt2,rt0,rt2,rt0,rt2,rt4,rt0,(123876995,2168433),(84278797,3249360),rt9,rt1,rt691,rt692] [rt135,rt135,rt135,rt135,rt135,rt135,rt956,rt956,(182471876,1430815),(182471876,1430815),(142115488,1871827),rt416,rt416,rt416,(142115488,1871827),rt416,rt416,rt416,(142115488,1871827),rt416,rt416,rt694,rt694,rt691,rt692],
quote90 11937 51595897299 8113847135 204849302 1250436 204849302 1250436 160421219 1645064 80404011 3407490 [rt3,rt1,rt1,rt4,rt4,(201318939,1274618),rt0,(159286507,1658030),rt0,rt1,rt1,rt2,rt9,rt1,rt0,rt0,rt0,rt9,rt1,(140671372,1893588),(97255268,2797540),rt1,rt3,rt695,rt957] [rt242,rt242,rt242,rt242,rt242,rt242,rt958,rt958,(210567211,1218126),(210567211,1218126),(163997119,1604203),rt417,rt417,rt417,(163997119,1604203),rt417,rt417,rt417,(163997119,1604203),rt417,rt417,rt697,rt697,rt695,rt957],
quote90 11937 131216935897 4503240457 135210282 1975877 0 0 0 0 0 0 [rt8,rt2,rt8,rt4,rt6,rt105,rt0,rt281,rt6,rt2,rt1,rt4,rt6,rt0,rt2,rt4,rt6,rt6,rt10,rt982,rt851,rt3,rt1,rt80,rt58] [rt7,rt7,rt7,rt7,rt7,rt7,rt28,rt28,rt2,rt2,rt2,rt30,rt30,rt30,rt2,rt30,rt30,rt30,rt250,rt30,rt30,rt88,rt88,rt80,rt58],
quote90 11937 131216935897 4788317419 135210282 1975877 0 0 0 0 0 0 [rt0,rt2,rt0,rt2,rt4,rt105,rt0,rt281,rt0,rt0,rt1,rt9,rt0,rt3,rt0,rt0,rt3,rt1,rt1,rt982,rt851,rt1,rt0,rt80,rt58] [rt7,rt7,rt7,rt7,rt7,rt7,rt28,rt28,rt983,rt0,rt250,rt30,rt30,rt30,rt250,rt30,rt30,rt30,rt250,rt30,rt30,rt88,rt88,rt80,rt58],
quote90 11937 131743046934 4354129019 193099091 1342741 0 0 0 0 0 0 [rt2,rt1,rt0,rt0,rt0,rt1,rt2,(176910704,1476903),rt2,rt3,rt3,rt1,rt2,rt1,rt9,rt0,rt3,rt4,rt3,(147389301,1793977),(93681974,2906930),rt1,rt1,(152165077,1739405),(145286580,1824044)] [rt717,rt717,rt717,rt717,rt717,rt717,(98710794,2755320),(98710794,2755320),(202830678,1262090),(202830678,1262090),(157971636,1673055),rt418,rt418,rt418,(157971636,1673055),rt418,rt418,rt418,(157971636,1673055),rt418,rt418,(152165148,1739404),(152165148,1739404),(152165077,1739405),(145286580,1824044)],
quote90 11937 131216935897 4907401961 135210282 1975877 0 0 0 0 0 0 [rt4,rt2,rt2,rt2,rt2,rt2,rt2,rt4,rt4,rt8,rt2,rt12,rt0,rt2,rt2,rt4,rt1,rt0,rt1,rt982,rt851,rt0,rt1,rt80,rt58] [rt7,rt7,rt7,rt7,rt7,rt7,rt28,rt28,rt983,rt0,rt250,rt30,rt30,rt30,rt250,rt30,rt30,rt30,rt250,rt30,rt30,rt88,rt88,rt80,rt58],
quote90 11937 131924022129 4137603243 184238219 1416176 0 0 0 0 0 0 [rt0,rt0,rt0,rt1,rt1,(219597092,1167102),rt2,rt0,rt4,rt0,rt0,rt2,rt1,rt4,rt1,rt1,rt1,rt3,rt4,(144929106,1829431),(93836697,2901567),rt9,rt3,(151496973,1747039),(145303110,1823795)] [rt718,rt718,rt718,rt718,rt718,rt718,(98971697,2747752),(98971697,2747752),rt1,(203165668,1259950),(158232538,1670074),rt419,rt419,rt419,(158232538,1670074),rt419,rt419,rt419,(158232538,1670074),rt419,rt419,(151497044,1747039),(151497044,1747039),(151496973,1747039),(145303110,1823795)],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt4,rt2,rt2,rt6,rt6,rt115,rt6,(138596634,1924851),rt6,rt0,rt2,rt6,rt2,rt4,rt0,rt2,rt0,rt1,rt0,(132784879,2012424),rt851,rt2,rt0,rt2,rt58] [rt7,rt7,rt7,rt7,rt7,rt7,rt28,rt28,rt2,rt983,rt250,rt30,rt30,rt30,rt4,rt30,rt30,rt30,rt250,rt30,rt30,rt701,rt701,rt2,rt58],
quote90 11937 136648746358 3882783771 175152444 1491475 0 0 0 0 0 0 [rt4,rt4,rt10,rt6,rt1,rt4,rt2,rt2,rt0,rt1,rt2,rt1,rt6,rt0,rt4,rt0,rt8,rt8,rt8,(142406467,1867443),(97876055,2779533),rt3,rt3,rt702,rt703] [rt89,rt89,rt89,rt89,rt89,rt89,rt409,rt409,rt0,rt0,(165043923,1592241),rt420,rt420,rt420,(165043923,1592241),rt420,rt420,rt420,(165043923,1592241),rt420,rt420,rt949,(136081335,1962752),rt702,rt703],
quote90 11937 145475772442 373327575 170456489 1530393 0 0 0 0 0 0 [rt3,rt3,rt1,rt0,rt1,rt843,rt2,(188226350,1383124),rt1,rt0,rt0,rt1,rt3,rt0,rt1,rt2,rt0,rt3,rt0,(151702559,1744690),(114964445,2340632),rt3,rt3,rt704,rt705] [rt59,rt59,rt59,rt59,rt59,rt59,rt297,rt297,(248909318,1001470),rt1,(193859295,1336441),rt537,rt537,rt537,(193859295,1336441),rt537,rt537,rt537,(193859295,1336441),rt537,(143291711,1854104),rt707,rt707,rt704,rt705],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt1,rt1,rt0,rt6,rt4,rt105,rt0,rt281,rt10,rt0,rt4,rt2,rt2,rt3,rt1,rt2,rt0,rt2,rt2,rt982,rt851,rt3,rt950,rt80,rt58] [rt7,rt7,rt7,rt7,rt7,rt7,rt28,rt28,rt983,rt0,rt250,rt30,rt30,rt30,rt250,rt30,rt30,rt30,rt250,rt30,rt30,rt88,rt88,rt80,rt58],
quote90 11937 132796790554 4764795753 153781427 1720935 0 0 0 0 0 0 [rt2,rt2,rt2,rt1,rt4,(183295057,1423992),rt1,(148271912,1783892),rt0,rt3,rt3,rt2,rt0,rt3,rt0,rt1,rt3,rt2,rt2,(136472867,1956852),(95651316,2844065),rt1,rt1,(149200550,1773280),(145496975,1820874)] [rt719,rt719,rt719,rt719,rt719,rt719,(102031605,2658995),(102031605,2658995),(207094496,1237749),(207094496,1237749),(161292447,1635109),rt538,rt538,rt538,(161292447,1635109),rt538,rt538,rt538,(161292447,1635109),rt538,(119219822,2257907),(149200621,1773279),(149200621,1773279),(149200550,1773280),(145496975,1820874)],
quote90 11937 132578184241 1764100631 152810159 1732034 0 0 0 0 0 0 [rt9,rt1,rt1,rt1,rt1,rt412,rt1,rt230,rt0,rt4,rt4,rt0,rt2,rt1,rt1,rt0,rt0,rt3,rt4,(136203197,1960916),(97871963,2779651),rt1,rt1,rt243,rt153] [rt21,rt21,rt21,rt21,rt21,rt21,rt81,rt81,rt720,rt720,rt331,rt223,rt223,rt223,rt331,rt223,rt223,rt223,rt331,rt223,(121987638,2204732),rt244,rt244,rt243,rt153],
quote90 11937 132578184241 386972560 152810159 1732034 0 0 0 0 0 0 [rt3,(290832319,850310),rt3,rt3,rt846,rt0,(298818060,822233),rt230,rt1,rt2,rt3,rt2,rt0,rt0,rt0,rt0,rt2,rt1,rt0,(136203197,1960916),(97871963,2779651),rt3,(254508723,978022),rt243,rt153] [rt21,rt21,rt21,rt21,rt21,rt21,rt81,rt81,rt720,rt720,rt331,rt223,rt223,rt223,rt331,rt223,rt223,rt223,rt331,rt223,(121987638,2204732),rt244,rt244,rt243,rt153],
quote90 11937 128957011321 2999620597 152810159 1732034 0 0 0 0 0 0 [rt0,rt1,rt1,rt1,rt0,rt412,rt2,rt230,rt0,rt0,rt3,rt0,rt1,rt2,rt0,rt1,rt0,rt3,rt9,(136203197,1960916),(97871963,2779651),rt3,rt3,rt243,rt153] [rt21,rt21,rt21,rt21,rt21,rt21,rt81,rt81,rt720,rt720,rt331,rt30,rt30,rt30,rt331,rt30,rt30,rt30,rt331,rt30,(121987638,2204732),rt244,rt244,rt243,rt153]]
private theorem success : checkAll p_9_9_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨28499024541157308,46970020252094632,42326016211898152,54554687237034080,37158688253560544,50879374392134792,49086370922198992,56564732374971840⟩,⟨28499022991827620,43571838788651376,37901377327931392,49510340937696880,34297904942097644,46774932633768848,42835395357601216,51848570862214144⟩,⟨14810398370182924,31942717702533860,34582899142176320,41911511181452920,29240424183164152,38873231696419720,38005885033448024,44365888364950272⟩,⟨14810396240071740,30169370238021436,34582897012065136,41152933419206088,27374061154764692,37876149490375064,38005882903336840,43707570100525696⟩,⟨11876237688764112,28063773340039480,32785394678604660,39217073166228608,24622901297232524,35690817933635892,36605274174719760,42072216293991984⟩,⟨11390875902700818,27577153130460088,28603560260997756,36986410181351992,23174413776631412,34824105301088412,33571837907016960,40363033213539936⟩,⟨9223162538013220,24564906462547056,28603558009909884,35426370837462768,22267985535241196,32033710770531164,33189660452389152,38816673435538976⟩,⟨9223162392887972,24564906317421808,26181008430797556,34068687645473052,21180916807013616,31411310266407248,31354164066635244,37643793347969856⟩,⟨3562022067145804,22292205770407588,23758456510749368,32513700832067088,16289493382749646,29714527313628104,28672592321065228,35859012215787568⟩,⟨3562021918509936,20181762387601380,23758456362113500,31527194281029224,16289493234113778,28201847285456628,28672592172429360,35049274614225236⟩,⟨3562021676280864,20181762145372308,23758456119884428,31527194038800152,16289492991884706,28201847043227556,28672591930200288,35049274371996164⟩,⟨2479681337009683,18124077705831648,23758453833659852,30565348010233628,16174407269142966,26726981874455768,28672589643975712,34259778069168292⟩,⟨2479680364592715,18124076733414680,20211990778467856,28337230528679528,15159982153605014,26089728741399976,26117145868546956,32670051132653584⟩,⟨2479680126954071,8841433346700501,13119066375279154,19693932646358472,10087861200361450,17656498372584420,18288194637070584,23860518563662876⟩,⟨3116287364,5236296458591271,6451062225246004,11687355567549908,7175462931674479,12462533279386130,13626522040633118,18913592388344768⟩]
private theorem credit : claim92 p_9_9_0_0_0 mn introIndices startCap (flat92 57760776682593600) qs92 = true := by decide +kernel
private theorem amount : price p_9_9_0_0_0 lg 57760776682593600 ≤ 112456400796429696 := by decide +kernel
theorem cert : Cert p_9_9_0_0_0 vx1 112456400796429696 := approve _ lg mn tickets _ success 57760776682593600 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_9_9_0_0_0 112456400796429696 ≤ 116235802107302765 := by decide +kernel
end p_9_9_0_0_0_v
namespace p_9_9_8_0_0_v
private def lg : Ledger := ⟨vx1,![945677330624,109439184760,769608959,386030275],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![836164218609,35506415989,5873841432,101452476],
vx0,
![438325332472,0,3489669386,0],
![0,0,26496805037,0],
![0,101757685186,0,0],
![0,0,0,686330892],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,55103450906,10663300127,1673881083],
![45059927449757,890545676750,157237195951,0],
vx0,
![0,206292569387,0,0],
![19537742652736,149753116864,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2454321294987,128957950858,18031607447,477074630]
  | some i => match i.val with
    | 1 => ![339162332019,51041109131,8669967025,546762981]
    | 3 => ![805804793802,56824507411,12098327938,292190407]
    | 4 => ![1471964133802,52578385776,19235937844,354778694]
    | 5 => vx23
    | 7 => vx23
    | 9 => ![2231612035962,133179987525,22507975382,527139266]
    | 10 => ![2094334839955,131217734240,15954821624,562667710]
    | 12 => ![2277692824815,134597180255,18775008847,515406040]
    | 13 => ![2094334839955,131217734240,16578821648,562667710]
    | 15 => ![2438201107426,138656411607,20804984883,480509318]
    | 16 => ![3350924524775,147434807041,24618836427,377816070]
    | 17 => vx23
    | 18 => ![2339467881426,133139283322,18045936382,501550164]
    | 23 => ![2454321294987,133110637101,18031607447,477074630]
    | 24 => ![2454321294987,133110637101,18031607447,477074630]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,(152251172,1738421),rt0,(143023825,1858140),(129309216,2064796),(95349190,2852828),rt0,(94527216,2877636),rt1,rt3,(233504559,1088516),rt3,rt0,rt3,rt3,rt1,rt2,rt2,rt0,(106587934,2540480),rt959,rt3,rt847,rt218,rt50] [rt245,rt245,rt245,rt245,rt245,rt245,(67758345,4073936),(67758345,4073936),rt960,rt960,rt246,rt25,rt25,rt25,rt246,rt25,rt25,rt25,rt246,rt25,rt25,rt206,rt206,rt218,rt50],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt0,rt1,rt1,(194968682,1327247),rt0,(129979095,2054702),(234272179,1084179),(115689936,2325724),rt1,rt2,rt3,rt0,rt0,rt2,rt1,rt3,rt0,rt0,rt2,(114654665,2348023),(57685897,4807159),rt1,rt0,rt961,rt962] [rt247,rt247,rt247,rt247,rt247,rt247,(82928082,3304483),(82928082,3304483),rt963,rt963,rt711,rt154,rt154,rt154,rt711,rt154,rt154,rt154,rt711,rt154,rt154,rt964,rt964,rt961,rt962],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt1,rt3,rt0,rt1,rt1,(202076168,1268343),rt2,(159749258,1652742),rt1,rt1,rt1,rt0,rt3,rt0,rt2,rt0,rt0,rt0,rt4,(131449042,2032553),(70385291,3914354),rt3,(244019923,1029098),rt965,rt966] [rt248,rt248,rt248,rt248,rt248,rt248,rt967,rt967,rt968,rt968,rt712,rt219,rt219,rt219,rt712,rt219,rt219,rt219,rt712,rt219,(115422373,2330864),rt969,rt969,rt965,rt966],
quote90 11937 131216935897 4503240457 135210282 1975877 0 0 0 0 0 0 [rt6,rt0,rt4,rt6,rt4,rt105,rt1,rt281,rt4,rt2,rt2,rt0,rt4,rt0,rt6,rt6,rt10,rt2,rt4,rt413,rt298,rt9,rt848,rt220,rt120] [rt7,rt7,rt7,rt7,rt7,rt7,rt28,rt28,rt121,rt121,rt60,rt15,rt15,rt15,rt60,rt15,rt15,rt15,rt60,rt15,rt15,rt155,rt155,rt220,rt120],
quote90 11937 131216935897 4788317419 135210282 1975877 0 0 0 0 0 0 [rt0,rt0,rt1,rt2,rt0,rt105,rt0,rt281,rt0,rt1,(267088300,933793),rt1,rt0,rt3,rt0,rt0,rt1,rt1,rt0,rt413,rt298,rt1,rt848,rt220,rt120] [rt7,rt7,rt7,rt7,rt7,rt7,rt28,rt28,rt121,rt121,rt60,rt15,rt15,rt15,rt60,rt15,rt15,rt15,rt60,rt15,rt15,rt155,rt155,rt220,rt120],
quote90 11937 133179117391 4301759990 190745477 1362247 0 0 0 0 0 0 [rt0,rt0,rt0,rt0,rt1,rt2,rt0,(175196344,1491111),rt0,rt3,rt1,rt9,rt0,rt3,rt1,rt0,rt1,rt4,rt3,(137337108,1943829),(66838901,4131202),rt3,(246748852,1013678),(144580479,1834684),(138704218,1923229)] [rt721,rt721,rt721,rt721,rt721,rt721,(98616951,2758042),(98616951,2758042),(144712789,1832690),(144712789,1832690),(112707388,2394481),rt421,rt421,rt421,(112707388,2394481),rt421,rt421,rt421,(112707388,2394481),rt421,rt421,(144580550,1834683),(144580550,1834683),(144580479,1834684),(138704218,1923229)],
quote90 11937 131216935897 4907401961 135210282 1975877 0 0 0 0 0 0 [rt10,rt0,rt2,rt0,rt1,rt2,rt4,rt281,rt1,rt8,rt4,rt2,rt0,rt2,rt3,rt2,rt0,rt0,rt0,rt413,rt298,rt0,rt848,rt220,rt120] [rt7,rt7,rt7,rt7,rt7,rt7,rt28,rt28,rt121,rt121,rt60,rt15,rt15,rt15,rt60,rt15,rt15,rt15,rt60,rt15,rt15,rt155,rt155,rt220,rt120],
quote90 11937 134596385419 4036043229 159110168 1660045 0 0 0 0 0 0 [rt0,rt1,rt0,rt1,rt0,(189646486,1371355),rt2,(152153341,1739539),rt1,rt2,rt1,rt0,rt9,rt1,rt0,rt2,rt2,rt1,rt2,(128553657,2078585),(67717369,4076489),rt3,rt1,rt971,rt972] [rt249,rt249,rt249,rt249,rt249,rt249,rt973,rt973,rt974,rt974,rt714,rt156,rt156,rt156,rt714,rt156,rt156,rt156,rt714,rt156,rt156,rt975,rt975,rt971,rt972],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt4,rt0,rt10,rt4,rt6,rt115,rt6,(138596634,1924851),rt6,rt1,rt4,rt8,rt0,rt10,rt0,rt6,rt0,rt1,rt0,(123386159,2177863),rt298,rt0,rt2,(140791882,1891772),rt120] [rt7,rt7,rt7,rt7,rt7,rt7,rt28,rt28,rt121,rt121,rt60,rt15,rt15,rt15,rt60,rt15,rt15,rt15,rt60,rt15,rt15,rt976,rt976,(140791882,1891772),rt120],
quote90 11937 138655619338 3805446090 176313359 1481854 0 0 0 0 0 0 [rt6,rt2,rt4,rt8,rt0,rt0,rt4,(164684060,1596353),rt2,rt1,rt1,rt0,rt0,rt1,rt8,rt1,rt6,rt2,rt4,(133330073,2004209),(70777233,3892945),rt1,(244891720,1024172),(143492306,1851081),(139124970,1916889)] [rt722,rt722,rt722,rt722,rt722,rt722,(105257979,2572211),(105257979,2572211),(153239662,1727126),rt4,(119348416,2255437),rt6,rt6,rt6,(119348416,2255437),rt6,rt6,rt6,(119348416,2255437),rt6,(116065104,2318516),(143492377,1851080),(143492377,1851080),(143492306,1851081),(139124970,1916889)],
quote90 11472 147434017757 256949531 208634130 1229050 0 0 0 0 0 0 [rt1,rt3,rt0,rt0,rt0,rt843,rt0,(188226350,1383124),rt1,rt2,rt1,rt2,rt3,rt0,rt2,rt0,rt2,rt2,rt0,(142303840,1868989),(88177025,3097715),rt1,rt1,rt977,rt978] [rt59,rt59,rt59,rt59,rt59,rt59,rt297,rt297,(190911922,1360867),(190911922,1360867),rt715,rt221,rt221,rt221,rt715,rt221,rt221,rt221,rt715,rt221,(144598413,1834414),rt979,rt979,rt977,rt978],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt1,rt1,rt0,rt2,rt6,rt105,rt2,rt281,rt2,rt0,rt0,rt0,rt0,rt2,rt0,rt2,rt2,rt0,rt0,rt413,rt298,rt1,rt1,rt220,rt120] [rt7,rt7,rt7,rt7,rt7,rt7,rt28,rt28,rt121,rt121,rt60,rt15,rt15,rt15,rt60,rt15,rt15,rt15,rt60,rt15,rt15,rt155,rt155,rt220,rt120],
quote90 11937 133138498729 4753451099 152931588 1730646 0 0 0 0 0 0 [rt2,rt1,rt0,rt1,rt2,(182282117,1432387),(298997169,821603),(147652894,1790965),rt3,rt1,(277867239,895894),rt4,rt0,rt3,rt3,rt3,rt1,rt1,rt2,(126838193,2111542),(68895020,4003142),rt3,(241882943,1041173),(141729336,1877646),(138923884,1919919)] [rt723,rt723,rt723,rt723,rt723,rt723,(102084089,2657472),(102084089,2657472),(149164487,1773692),(149164487,1773692),(116174527,2316414),rt539,rt539,rt539,(116174527,2316414),rt539,rt539,rt539,(116174527,2316414),rt539,(112978529,2388013),(141729406,1877645),(141729406,1877645),(141729336,1877646),(138923884,1919919)],
quote90 11937 133109846477 1734797052 152810159 1732034 0 0 0 0 0 0 [rt3,rt3,rt0,rt2,rt846,rt412,rt0,rt230,rt0,rt2,rt0,rt2,rt1,rt1,rt0,rt2,rt2,rt4,rt2,(126804478,2112190),rt849,rt1,(241867317,1041262),rt724,rt299] [rt21,rt21,rt21,rt21,rt21,rt21,rt81,rt81,rt300,rt300,rt207,rt224,rt224,rt224,rt207,rt224,rt224,rt224,rt207,rt224,rt850,rt725,rt725,rt724,rt299],
quote90 11937 133109846477 352334135 152810159 1732034 0 0 0 0 0 0 [rt3,rt3,rt3,rt3,rt846,rt412,rt0,rt230,rt2,rt2,(277793380,896154),rt2,rt0,rt0,rt2,rt2,rt0,rt4,rt2,(126804478,2112190),rt849,rt3,(241867317,1041262),rt724,rt299] [rt21,rt21,rt21,rt21,rt21,rt21,rt81,rt81,rt300,rt300,rt207,rt224,rt224,rt224,rt207,rt224,rt224,rt224,rt207,rt224,rt850,rt725,rt725,rt724,rt299],
quote90 11937 128957011321 2999620597 152810159 1732034 0 0 0 0 0 0 [rt2,rt0,rt0,rt0,rt0,rt412,rt1,rt230,rt1,rt0,rt1,rt2,rt9,rt1,rt2,rt0,rt0,rt0,rt0,(126804478,2112190),rt849,rt3,(241867317,1041262),rt724,rt299] [rt21,rt21,rt21,rt21,rt21,rt21,rt81,rt81,rt300,rt300,rt207,rt15,rt15,rt15,rt207,rt15,rt15,rt15,rt207,rt15,rt850,rt725,rt725,rt724,rt299]]
private theorem success : checkAll p_9_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨28499035774729308,46970031485666640,42326027445470152,54554698470606064,37158699487132544,50879385625706808,49086382155770992,56564743608543848⟩,⟨28499034294141852,43571850090965608,37901388630245624,49510352240011112,34297916244411876,46774943936083080,42835406659915456,51848582164528384⟩,⟨20415234088670124,31295595110742064,34582909077237976,41911521116514576,29024420552049560,38898182532468440,38005894968509680,44365898300011920⟩,⟨14810406616605146,30169380614554844,34582907388598552,41152943795739504,27374071531298096,37876159866908464,38005893279870256,43707580477059104⟩,⟨11876248540990170,28063784192265536,32785405530830720,39217084018454672,24622912149458584,35690828785861956,36605285026945832,42072227146218048⟩,⟨11390881893078716,27577159120837824,28603566251375528,36986416171729760,23174419767009176,34824111291466184,33571843897394724,40363039203917696⟩,⟨9223169000906114,24564912925439964,28603564472802792,35426377300355668,22267991998134096,32033717233424076,33189666915282052,38816679898431880⟩,⟨9223168835902354,24564912760436204,26181014873811944,34068694088487448,21180923250028000,31411316709421640,31354170509649560,37643799790984248⟩,⟨3562028981375608,22292212684637400,23758463424979172,32513707746296892,16289500296979450,29714534227857912,28672599235294976,35859019130017364⟩,⟨3562028766170344,20181769235261796,23758463209773908,31527201128689628,16289500081774186,28201854133117048,28672599020089712,35049281461885632⟩,⟨3562028579173332,20181769048264784,23758463022776896,31527200941692616,16289499894777174,28201853946120036,28672598833092700,35049281274888620⟩,⟨2479688727731064,18124085096553048,23758461224381244,30565355400955020,16174414659864348,26726989265177172,28672597034697048,34259785459889664⟩,⟨2479686491538544,18124082860360528,20211996905413696,28337236655625340,15159988280550842,26089734868345828,26117151995492752,32670057259599412⟩,⟨2479686317081984,9865771209935528,11246008934582036,19693938836486392,10087867390489364,17656504562712344,18288200827198488,23860524753790788⟩,⟨9319474444,5236302661778351,6451068428433084,11687361770736988,7175469134861559,12462539482573210,13626528243820198,18913598591531848⟩]
private theorem credit : claim92 p_9_9_8_0_0 mn introIndices startCap (flat92 57760791825911360) qs92 = true := by decide +kernel
private theorem amount : price p_9_9_8_0_0 lg 57760791825911360 ≤ 107675576725425893 := by decide +kernel
theorem cert : Cert p_9_9_8_0_0 vx1 107675576725425893 := approve _ lg mn tickets _ success 57760791825911360 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_9_9_8_0_0 107675576725425893 ≤ 111454978036298962 := by decide +kernel
end p_9_9_8_0_0_v
namespace pk1_10_10_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![624884060127,108455901454,29999888626,437015400],
vx0,
![1922501669858,0,0,0],
![0,0,0,455531708],
vx0,
![0,73345728531,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,205934405,351172776,0],
![29783904091246,944195732645,185001928942,1448158567],
vx0,
![37224651500229,312755618046,0,1268],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1886732028701,111149038616,21550214584,395586868]
  | some i => match i.val with
    | 1 => ![339162333661,51041100438,8669967154,546762873]
    | 3 => ![738978220802,59395480719,13236652830,259662526]
    | 4 => ![579802631461,54741731620,11418553610,328538437]
    | 5 => vx9
    | 7 => vx9
    | 9 => ![1463146877359,104808337773,16884677031,516164854]
    | 10 => vx9
    | 12 => ![1487166355540,105108699210,17165472666,507391946]
    | 13 => ![1415603838091,104247132984,16578821662,534984794]
    | 15 => ![1580584506540,106276817161,20523160088,476441484]
    | 16 => ![2128379949540,116786874736,24310309581,364047423]
    | 17 => vx9
    | 18 => ![1503658145536,105314887068,17358268146,501928058]
    | 23 => ![1701400457540,107627852792,19433361116,441215106]
    | 24 => ![1537289599540,105529484692,17558891756,492281135]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(187291983,1390868),(151041910,1752239),(183619580,1421303),rt4,rt726,rt727,rt2,rt728,rt0,rt0,(202909706,1261435),rt2,rt4,rt2,rt2,rt1,rt0,rt1,rt2,rt984,rt985,rt0,rt527,rt106,rt107] [rt24,rt24,rt24,rt24,rt24,rt24,rt157,rt157,(216071643,1187023),(216071643,1187023),rt251,rt25,rt25,rt25,rt251,rt25,rt25,rt25,rt251,rt25,rt25,rt134,rt134,rt106,rt107],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt1,rt852,rt0,rt853,rt729,rt730,rt3,rt1,rt2,rt0,rt0,rt0,rt0,rt2,rt0,rt1,rt3,rt1,rt0,(103367426,2620247),(71814022,3836313),rt3,(250037283,995096),rt731,rt732] [rt42,rt42,rt42,rt42,rt42,rt42,rt158,rt158,rt986,rt986,rt733,rt72,rt72,rt72,rt733,rt72,rt72,rt72,rt733,rt72,(89509013,3051552),rt734,rt734,rt731,rt732],
quote90 11937 54740946090 8045946900 169532929 1540946 169532929 1540946 119793929 2246877 98005851 2775768 [(242263714,1039022),rt2,rt4,rt2,rt735,rt736,rt0,rt737,rt1,rt1,(217077678,1181338),rt0,rt2,rt1,rt2,rt1,rt1,rt0,rt2,(99089546,2744334),(68779563,4010333),rt3,(248054623,1006300),rt987,rt988] [rt43,rt43,rt43,rt43,rt43,rt43,rt252,rt252,rt1,(231513141,1099769),rt738,rt73,rt73,rt73,rt738,rt73,rt73,rt73,rt738,rt73,(85726863,3190265),rt989,rt989,rt987,rt988],
quote90 11937 104246347963 5460985490 137025368 1948527 0 0 0 0 0 0 [rt2,rt8,rt8,rt4,rt2,rt48,rt2,rt4,rt2,rt2,rt4,rt1,rt6,rt2,rt4,rt8,rt4,rt10,rt6,rt422,rt301,rt3,rt3,rt159,rt122] [rt5,rt5,rt5,rt5,rt5,rt5,rt26,rt26,rt2,rt2,rt61,rt22,rt22,rt22,rt61,rt22,rt22,rt22,rt61,rt22,rt302,rt160,rt160,rt159,rt122],
quote90 11937 104246347963 5689478504 137025368 1948527 0 0 0 0 0 0 [rt2,rt0,rt0,rt4,rt2,rt48,rt1,rt0,rt0,rt0,rt2,rt1,rt0,rt3,rt1,rt1,rt1,rt2,rt1,rt422,rt301,rt3,rt3,rt159,rt122] [rt5,rt5,rt5,rt5,rt5,rt5,rt26,rt26,rt3,rt3,rt61,rt22,rt22,rt22,rt61,rt22,rt22,rt22,rt61,rt22,rt302,rt160,rt160,rt159,rt122],
quote90 11937 104807554616 5336382750 143090408 1857137 0 0 0 0 0 0 [rt3,rt1,rt0,rt4,rt4,(170552226,1529600),rt2,rt0,rt0,rt3,rt2,rt3,rt0,rt3,rt1,rt2,rt1,rt0,rt3,(110316577,2451522),(76455173,3594923),rt1,rt3,(148394460,1782491),(144641726,1833761)] [rt253,rt253,rt253,rt253,rt253,rt253,rt990,rt990,rt1,rt1,rt739,rt161,rt161,rt161,rt739,rt161,rt161,rt161,rt739,rt161,rt161,(148394530,1782490),(148394530,1782490),(148394460,1782491),(144641726,1833761)],
quote90 11937 104246347963 5784926364 137025368 1948527 0 0 0 0 0 0 [rt8,rt4,rt1,rt0,rt2,rt6,rt2,rt0,rt1,rt6,rt0,rt10,rt2,rt2,rt1,rt0,rt4,rt0,rt0,rt422,rt301,rt2,rt1,rt159,rt122] [rt5,rt5,rt5,rt5,rt5,rt5,rt26,rt26,rt2,rt0,rt61,rt22,rt22,rt22,rt61,rt22,rt22,rt22,rt61,rt22,rt302,rt160,rt160,rt159,rt122],
quote90 11937 105107887915 5156718793 145470031 1821280 0 0 0 0 0 0 [rt1,rt0,rt3,rt1,rt0,rt2,rt0,rt0,rt0,rt0,(243120378,1034181),rt1,rt3,rt2,rt0,rt1,rt0,rt3,rt0,(110977273,2435759),(76913069,3573188),rt3,rt3,(148573882,1780441),(144690646,1833024)] [rt254,rt254,rt254,rt254,rt254,rt254,rt991,rt991,rt2,rt2,rt740,rt162,rt162,rt162,rt740,rt162,rt162,rt162,rt740,rt162,rt162,(148573953,1780440),(148573953,1780440),(148573882,1780441),(144690646,1833024)],
quote90 11937 104246347963 5874944811 140498418 1896194 0 0 0 0 0 0 [rt1,rt4,rt4,rt8,rt4,rt2,rt2,rt4,rt6,rt0,rt4,rt4,rt1,rt6,rt0,rt10,rt4,rt1,rt0,(109596919,2468691),rt301,rt2,rt0,rt2,rt122] [rt5,rt5,rt5,rt5,rt5,rt5,rt26,rt26,rt3,rt0,rt61,rt22,rt22,rt22,rt61,rt22,rt22,rt22,rt61,rt22,rt302,rt992,rt992,rt2,rt122],
quote90 11937 106275966261 5053241695 173925015 1501647 0 0 0 0 0 0 [rt10,rt2,rt6,rt6,rt1,rt2,rt0,rt6,rt2,rt1,rt4,rt4,rt4,rt3,rt12,rt1,rt6,rt8,rt6,(118877715,2264480),(78693955,3488658),rt3,rt3,rt993,rt994] [rt44,rt44,rt44,rt44,rt44,rt44,rt255,rt255,rt6,rt2,rt741,rt163,rt163,rt163,rt741,rt163,rt163,rt163,rt741,rt163,rt163,(150719440,1755924),rt2,rt993,rt994],
quote90 11937 116786085049 2084533615 206019498 1243824 0 0 0 0 0 0 [rt1,rt0,rt9,rt1,rt4,rt4,rt0,rt1,rt0,rt2,rt3,rt1,rt2,rt1,rt2,rt0,rt2,rt0,rt1,(127788654,2093282),(89136906,3064449),rt1,rt3,(153139273,1728273),(145996580,1813346)] [rt136,rt136,rt136,rt136,rt136,rt136,rt742,rt742,rt1,(300036291,817949),rt743,rt113,rt113,rt113,rt743,rt113,rt113,rt113,rt743,rt113,(111100260,2432825),(153139344,1728272),(153139344,1728272),(153139273,1728273),(145996580,1813346)],
quote90 11937 104246347963 5738634769 137025368 1948527 0 0 0 0 0 0 [rt0,rt4,rt0,rt2,rt8,rt48,rt1,rt0,rt2,rt0,rt1,rt1,rt0,rt0,rt2,rt6,rt0,rt0,rt2,rt422,rt301,rt0,(252477538,985163),rt159,rt122] [rt5,rt5,rt5,rt5,rt5,rt5,rt26,rt26,rt1,rt1,rt61,rt22,rt22,rt22,rt61,rt22,rt22,rt22,rt61,rt22,rt302,rt160,rt160,rt159,rt122],
quote90 11937 105314097984 5677216560 147103890 1797238 0 0 0 0 0 0 [rt1,rt1,rt1,rt3,(237784442,1064332),rt0,rt9,rt1,rt1,rt9,rt0,rt1,rt0,rt3,rt3,rt3,rt1,rt2,rt1,(111430909,2424936),(77227463,3558266),rt0,rt1,(148697074,1779033),(144724234,1832518)] [rt256,rt256,rt256,rt256,rt256,rt256,rt995,rt995,rt3,rt3,rt744,rt164,rt164,rt164,rt744,rt164,rt164,rt164,rt744,rt164,rt164,(148697145,1779033),(148697145,1779033),(148697074,1779033),(144724234,1832518)],
quote90 11937 107627056160 3139329724 164689428 1596292 0 0 0 0 0 0 [rt3,rt4,rt3,rt2,rt3,rt0,rt2,rt3,rt1,rt0,rt0,rt4,rt4,rt0,rt0,rt0,rt1,rt1,rt2,(116313482,2313744),(80997140,3383285),rt1,rt3,rt996,rt997] [rt16,rt16,rt16,rt16,rt16,rt16,rt257,rt257,rt3,rt1,rt745,rt74,rt74,rt74,rt745,rt74,rt74,rt74,rt745,rt74,(100954854,2690228),rt998,rt998,rt996,rt997],
quote90 11937 105528681247 2149279716 148804093 1777810 0 0 0 0 0 0 [rt3,rt1,rt3,rt3,rt332,rt854,rt9,rt1,rt0,rt1,rt0,rt1,rt0,rt1,rt0,rt9,rt0,rt4,rt0,(111902965,2413673),(77868597,3527834),rt3,(253993230,979834),rt999,rt1000] [rt17,rt17,rt17,rt17,rt17,rt17,rt258,rt258,rt1,rt3,rt746,rt75,rt75,rt75,rt746,rt75,rt75,rt75,rt746,rt75,(97055437,2803336),rt1001,rt1001,rt999,rt1000],
quote90 11937 111148243673 4354192845 182628866 1429514 0 0 0 0 0 0 [rt3,rt1,rt0,rt1,rt2,rt0,rt2,rt0,rt0,rt2,rt3,rt2,rt4,rt1,rt0,rt2,rt0,rt1,rt2,(121294314,2218052),(84530229,3239100),rt3,rt1,rt1002,rt1003] [rt18,rt18,rt18,rt18,rt18,rt18,rt259,rt259,(284530142,872468),(284530142,872468),rt747,rt225,rt225,rt225,rt747,rt225,rt225,rt225,rt747,rt225,(105358497,2569812),rt1004,rt1004,rt1002,rt1003]]
private theorem success : checkAll pk1_10_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23199397712393000,41670393423330328,37026389383133840,49255060408269760,31859061424796236,45579747563370496,43786744093434680,51265105546207536⟩,⟨23199397407396972,38272213204220720,32601751743500740,44210715353266224,28998279357666996,41475307049338208,37535769773170576,46548945277783504⟩,⟨22189288914976640,29532145761089560,29283273616028268,36611885655304872,26988000155078720,34628113896392072,32706259507299980,39066262838802224⟩,⟨15836364333979040,28772094878053840,29283272827590204,35853309234731160,25248501153421080,33837294317186488,32706258718861916,38407945916050768⟩,⟨13440387973415384,27126648867830180,28060825767513880,34300231246700144,23446725177812160,32171506294130884,31592897593876348,36934440004418736⟩,⟨12469335812456120,27126648695647136,25136738036511136,32865514598743104,22309641232402212,31598226868959124,29415148745074860,35627723716151420⟩,⟨11073200849280668,24398941649808060,25136737199875768,31427198841333624,21270461157364128,29448810349568892,29086039392396128,34237388558677548⟩,⟨11073200546015524,24398941346542916,23378794852786240,30548666389127788,20420689161758696,29027987654657012,27714900396671512,33381303513428316⟩,⟨6347421276413220,23366630027895392,21620852186083204,29492738985215320,16930781355827176,27843446416624916,25644656981099896,32055712524715092⟩,⟨6347420992554004,21448972419925508,21620851902223988,28605765540890512,16930781071967960,26613850069577224,25644656697240680,31333339785237260⟩,⟨6347420768613920,21448972195985424,21620851678283904,28605765316950428,16930780848027876,26613849845637140,25644656473300596,31333339561297176⟩,⟨5837374644582519,19579255463557664,21620850836864044,27740965644076620,16815046093752266,25414992842608516,25644655631880736,30629025575649168⟩,⟨5837374479481519,19579255298456664,18990271306382792,25208958330484836,16001885080564618,24982715834614860,23789144057039148,29509698510141216⟩,⟨5837374031951887,13953050022868366,11505886498698050,19178960752564968,11936080392601746,18364688643120924,17896188862588884,22565303074720108⟩,⟨2489260624,5576552587519912,5849124576292163,11425674674551450,7409201796486384,13046437298659400,13258323883517924,18895559385690940⟩]
private theorem credit : claim92 pk1_10_10_0_0 mn introIndices startCap (flat92 52461151388392032) qs92 = true := by decide +kernel
private theorem amount : price pk1_10_10_0_0 lg 52461151388392032 ≤ 99817959147019376 := by decide +kernel
theorem cert : Cert pk1_10_10_0_0 vx1 99817959147019376 := approve _ lg mn tickets _ success 52461151388392032 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_10_10_0_0 99817959147019376 ≤ 103720372205205152 := by decide +kernel
end pk1_10_10_0_0_v
namespace pk1_10_10_2_0_v
private def lg : Ledger := ⟨vx1,vx6,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![868551194827,192283673232,30440578771,942727370],
vx0,
![1151813960175,0,0,0],
vx0,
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
![0,6637279090,0,1357784516],
![29720162040304,934086814355,185353101718,0],
![37288393551171,197010233588,0,0],
vx0,
![0,108940914816,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1219883090494,96251993362,18379831417,466973940]
  | some i => match i.val with
    | 1 => ![339162333660,51041096240,8669967154,546762948]
    | 3 => ![693581342801,59423138920,14009949305,259446018]
    | 4 => ![554279379804,53828834459,11911107630,328445965]
    | 5 => ![1073148334524,92916315791,16168998030,534985061]
    | 7 => ![1082221261151,92916428269,16168998030,534985061]
    | 9 => ![1097007235151,93365761710,16528474976,522526396]
    | 10 => ![1073148563151,92916428269,16168997992,534985061]
    | 12 => ![1098120823151,93386743380,16545254906,521944870]
    | 13 => ![1152087124151,92916315791,16578821667,534985061]
    | 15 => ![1325810499202,96675956151,18616333856,464271185]
    | 16 => ![1737856800322,104513204350,22316029851,421995840]
    | 17 => ![1108724459151,93315436217,16317849992,529825998]
    | 18 => ![1215174241151,94071445123,17038255353,505887312]
    | 23 => ![1243640457151,95466054548,17896296136,480998462]
    | 24 => ![1075666902151,93088876484,15757091396,549260394]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(178478180,1463913),rt855,rt0,rt856,rt857,rt858,rt2,(177933913,1468423),rt0,rt3,(202909706,1261435),rt0,rt4,rt3,rt1,rt1,rt0,rt0,rt0,rt984,rt985,rt3,rt1,rt106,rt107] [rt11,rt11,rt11,rt11,rt11,rt11,rt303,rt303,rt1005,rt1005,rt251,rt25,rt25,rt25,rt251,rt25,rt25,rt25,rt251,rt25,rt25,rt134,rt134,rt106,rt107],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt1,(230062749,1107965),rt0,rt1006,rt859,rt1007,rt3,rt1008,rt2,rt2,rt2,rt1,rt0,rt2,rt4,rt3,rt1,rt0,rt0,(105186948,2573905),(70948591,3883585),rt3,rt3,rt1009,rt1010] [rt62,rt62,rt62,rt62,rt62,rt62,rt304,rt304,rt3,rt3,rt748,rt165,rt165,rt165,rt748,rt165,rt165,rt165,rt748,rt165,rt165,rt1011,rt1011,rt1009,rt1010],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [rt1,rt2,rt1,rt2,rt2,rt860,rt2,(204135746,1254468),rt2,rt1,(219616616,1166992),rt0,rt0,rt2,rt0,rt1,rt0,rt4,rt2,(100248497,2710717),(68292998,4040637),rt1,(248591759,1003264),rt1012,rt1013] [rt63,rt63,rt63,rt63,rt63,rt63,rt305,rt305,rt1,(239357409,1055444),rt749,rt166,rt166,rt166,rt749,rt166,rt166,rt166,rt749,rt166,rt166,rt1014,rt1014,rt1012,rt1013],
quote90 11937 92915508260 5863351781 130871747 2041251 0 0 0 0 0 0 [rt0,rt10,rt6,rt8,rt2,rt282,rt0,rt4,rt4,rt0,rt2,rt1,rt10,rt2,rt2,rt4,rt2,rt8,rt8,rt750,rt1015,rt3,rt1,rt2,rt107] [rt5,rt5,rt5,rt5,rt5,rt5,rt123,rt123,rt1,rt1,rt260,rt27,rt27,rt27,rt260,rt27,rt27,rt27,rt260,rt27,rt1016,rt108,rt108,rt2,rt107],
quote90 11937 92915508260 6068072839 131978186 2024579 0 0 0 0 0 0 [rt0,rt3,rt1,rt4,rt2,rt282,rt2,rt0,rt1,rt1,rt2,rt3,rt2,rt3,rt1,rt2,rt0,rt1,rt0,rt750,(73532014,3742472),rt1,rt3,rt124,(144329431,1838467)] [rt5,rt5,rt5,rt5,rt5,rt5,rt306,rt306,rt2,rt2,rt751,rt27,rt27,rt27,rt751,rt27,rt27,rt27,rt751,rt27,(91650320,2977341),rt108,rt108,rt124,(144329431,1838467)],
quote90 11937 93364977043 5753658008 133781347 1997409 0 0 0 0 0 0 [rt3,rt4,rt0,rt0,rt2,rt861,rt0,rt2,rt0,rt3,rt0,rt1,rt0,rt3,rt3,rt2,(309006890,786409),rt0,rt3,(110515373,2446779),(73813887,3727075),rt1,rt3,(148448446,1781874),(144359545,1838013)] [rt64,rt64,rt64,rt64,rt64,rt64,rt307,rt307,rt0,rt2,rt752,rt167,rt167,rt167,rt752,rt167,rt167,rt167,rt752,rt167,rt167,(148448516,1781874),(148448516,1781874),(148448446,1781874),(144359545,1838013)],
quote90 11937 92915508260 6153590495 130871747 2041251 0 0 0 0 0 0 [rt10,rt1,rt1,rt2,rt0,rt2,rt0,rt1,rt0,rt12,rt0,rt2,rt0,rt0,rt1,rt0,rt0,rt0,rt0,rt750,rt1015,rt0,rt1,rt124,(144310953,1838745)] [rt5,rt5,rt5,rt5,rt5,rt5,rt123,rt123,rt2,rt0,rt260,rt27,rt27,rt27,rt260,rt27,rt27,rt27,rt260,rt27,rt1016,rt108,rt108,rt124,(144310953,1838745)],
quote90 11937 93385957731 5602196923 133917164 1995362 0 0 0 0 0 0 [rt2,rt0,rt6,rt1,rt1,rt4,rt2,rt0,rt0,rt0,(242194978,1039410),rt0,rt1,rt0,rt1,rt0,rt1,rt3,rt1,(110554855,2445837),(73835118,3725915),rt1,rt1,(148459168,1781752),(144361813,1837979)] [rt45,rt45,rt45,rt45,rt45,rt45,rt308,rt308,rt4,rt0,rt753,rt168,rt168,rt168,rt753,rt168,rt168,rt168,rt753,rt168,rt168,(148459238,1781751),(148459238,1781751),(148459168,1781752),(144361813,1837979)],
quote90 11937 92915508260 6234243602 140498418 1896194 0 0 0 0 0 0 [rt1,rt10,rt2,rt8,rt6,rt115,rt6,rt4,rt4,rt1,rt2,rt12,rt2,rt2,rt0,rt8,rt6,rt1,rt2,(110633837,2443953),(74863910,3670452),rt0,rt4,rt2,(144471724,1836323)] [rt5,rt5,rt5,rt5,rt5,rt5,rt309,rt309,rt4,rt12,rt754,rt27,rt27,rt27,rt754,rt27,rt27,rt27,rt754,rt27,(93310394,2919808),(148480687,1781506),(148480687,1781506),rt2,(144471724,1836323)],
quote90 11937 96675090540 5423224984 157765465 1675411 0 0 0 0 0 0 [rt4,rt6,rt8,rt4,rt2,rt0,rt1,rt4,rt1,rt2,rt0,rt2,rt6,rt0,rt8,rt0,rt10,rt10,rt6,(115427982,2330756),(78175703,3513257),rt1,rt1,(149782541,1766630),(144825539,1830992)] [rt65,rt65,rt65,rt65,rt65,rt65,rt755,rt755,rt0,rt2,rt756,rt169,rt169,rt169,rt756,rt169,rt169,rt169,rt756,rt169,rt169,(149782612,1766629),(149782612,1766629),(149782541,1766630),(144825539,1830992)],
quote90 11937 104512410927 2816601030 170456489 1530393 0 0 0 0 0 0 [rt9,rt2,rt9,rt3,rt1,rt2,rt3,rt3,rt3,rt2,rt0,rt0,rt4,rt4,rt4,rt3,rt2,rt1,rt0,(124133149,2163512),(86030786,3177862),rt3,rt3,(152146564,1739617),(145664737,1818346)] [rt261,rt261,rt261,rt261,rt261,rt261,rt1017,rt1017,rt3,rt3,rt757,rt170,rt170,rt170,rt757,rt170,rt170,rt170,rt757,rt170,rt170,(152146635,1739616),(152146635,1739616),(152146564,1739617),(145664737,1818346)],
quote90 11937 93314637156 6098959142 135210282 1975877 0 0 0 0 0 0 [rt0,rt2,rt1,rt4,rt6,rt2,rt4,rt4,rt4,rt1,rt4,rt0,rt1,rt0,rt2,rt8,rt0,rt4,rt0,(110019786,2458603),(74037260,3714874),rt1,(253120437,982903),(148313861,1783412),(144383409,1837654)] [rt262,rt262,rt262,rt262,rt262,rt262,rt310,rt310,rt0,rt6,rt758,rt171,rt171,rt171,rt758,rt171,rt171,rt171,rt758,rt171,rt171,(148313932,1783411),(148313932,1783411),(148313861,1783412),(144383409,1837654)],
quote90 11937 94070630964 6050497789 144391924 1837525 0 0 0 0 0 0 [rt1,rt0,rt1,rt3,rt0,(172103528,1516743),rt1,rt2,rt3,rt1,rt2,rt1,rt1,rt3,rt1,rt3,rt1,rt1,rt2,(111714857,2418161),(76066575,3613367),rt1,rt1,(148774184,1778152),(144600211,1834387)] [rt759,rt759,rt759,rt759,rt759,rt759,(66983580,4122191),(66983580,4122191),rt1,rt1,(128267592,2084081),rt423,rt423,rt423,(128267592,2084081),rt423,rt423,rt423,(128267592,2084081),rt423,rt423,(148774255,1778151),(148774255,1778151),(148774184,1778152),(144600211,1834387)],
quote90 11937 95465271619 3809649713 151663452 1745137 0 0 0 0 0 0 [rt1,rt0,rt3,rt3,(245154692,1022686),(180770602,1444914),rt9,rt1,rt3,rt2,(249159109,1000059),rt1,rt0,rt0,rt1,rt3,rt1,rt0,rt0,(113733776,2369994),(76609244,3587610),rt0,rt3,(149322453,1771887),(144658187,1833513)] [rt760,rt760,rt760,rt760,rt760,rt760,(67898659,4065197),(67898659,4065197),rt1,rt3,(129182671,2066703),rt424,rt424,rt424,(129182671,2066703),rt424,rt424,rt424,(129182671,2066703),rt424,rt424,(149322524,1771886),(149322524,1771886),(149322453,1771887),(144658187,1833513)],
quote90 11937 93088089053 2959799032 131178877 2036624 0 0 0 0 0 0 [rt1,rt1,rt3,rt892,(215850524,1188272),rt2,rt3,rt0,rt3,rt0,rt0,rt0,rt0,rt2,rt4,rt3,rt3,rt0,rt0,(108700354,2490082),(73407065,3749297),rt3,rt3,(147955549,1787507),(144316082,1838668)] [rt41,rt41,rt41,rt41,rt41,rt41,rt761,rt761,rt3,rt3,rt762,rt172,rt172,rt172,rt762,rt172,rt172,rt172,rt762,rt172,rt172,(147955620,1787506),(147955620,1787506),(147955549,1787507),(144316082,1838668)],
quote90 11937 96251200303 4233839110 148766228 1778243 0 0 0 0 0 0 [rt2,rt2,rt1,rt0,rt0,rt2,rt0,rt3,rt0,rt2,rt1,rt0,rt0,rt0,rt4,rt9,rt0,rt2,rt0,(114871507,2342850),(76156346,3609106),rt3,rt1,(149631421,1768357),(144609801,1834242)] [rt29,rt29,rt29,rt29,rt29,rt29,rt311,rt311,rt1,rt3,rt763,rt173,rt173,rt173,rt763,rt173,rt173,rt173,rt763,rt173,rt173,(149631492,1768356),(149631492,1768356),(149631421,1768357),(144609801,1834242)]]
private theorem success : checkAll pk1_10_10_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨15541535049228902,34012530760166232,29368526719969744,41597197745105664,24201198761632144,37921884900206400,36128881430270592,43607242883043440⟩,⟨15541533751005794,30614349547829548,24943888087109564,36552851696875056,21340415701275820,33817443392947032,29877906116779396,38891081621392328⟩,⟨11210389088429230,23624125967481128,21625409956022112,28954021995298700,19330136495072556,26970250236385908,25048395847293816,31408399178796056⟩,⟨11210386444790322,22339192664431584,21625407312383204,28195443719524148,18926082455676980,26179428801979476,25048393203654908,30750080400843760⟩,⟨9013106700368414,20923578426170036,20678574569176552,26774609073679056,17382730828644200,24814615790057400,24067795688960876,29303925098450984⟩,⟨9013106012117782,20923577737919404,18345480307164292,25604402255926620,16431636489453138,24372451765001388,22232452287569336,28087692060726744⟩,⟨6688221287234914,18707041782034436,18345467116394872,24253513455858384,15522002183401244,22572538783999788,21933441252153376,26786910227537024⟩,⟨6688220947364782,18707041442164304,16888311047879742,23560204156760256,14785853435517250,22250413693965876,20778369363621772,26035121015519360⟩,⟨1788368032868612,17631675525092962,15431151522903910,22703018346032340,11539278579672936,21276042381212836,18973288273074176,24886438089814864⟩,⟨1788367840073936,15846513924723710,15431151330109234,21883652877392204,11539278386878260,20178942041765776,18973288080279500,24220167495133912⟩,⟨1788367582182800,15846513666832574,15431151072218098,21883652619501068,11539278128987124,20178941783874640,18973287822388364,24220167237242776⟩,⟨1788364952198944,14105978664463510,15431148442234242,21084768845567896,11539275499003268,19109266510904712,18973285192404508,23570550965419804⟩,⟨1788360731797196,14105974444061762,13157346973493278,19921632928315416,10816981608467868,18738648375951764,17395247328069766,22611787009442076⟩,⟨1788360299972154,9062893035838544,8609752044989804,13916475162458120,7205532825974558,12922371318364320,12302265183038300,16656846286717298⟩,⟨2479992816,4824752179016734,3816176515079837,8640926214103755,4790484859363085,9666992163406652,8606658894450107,13483166198493672⟩]
private theorem credit : claim92 pk1_10_10_2_0 mn introIndices startCap (flat92 44803288203411904) qs92 = true := by decide +kernel
private theorem amount : price pk1_10_10_2_0 lg 44803288203411904 ≤ 89991045125705517 := by decide +kernel
theorem cert : Cert pk1_10_10_2_0 vx1 89991045125705517 := approve _ lg mn tickets _ success 44803288203411904 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_10_10_2_0 89991045125705517 ≤ 93692553254067513 := by decide +kernel
end pk1_10_10_2_0_v
namespace pk1_10_10_8_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![624884060127,108455901454,4271921155,1009715358],
![0,0,18777944942,0],
![1114570373841,0,0,0],
![0,0,37825399,0],
![0,39659851886,6912187033,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,89173204986,5180105383,0],
![64597670102493,866456083365,168655802298,1479286069],
vx0,
![0,335213873390,0,1672],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1886732028701,111149038616,21550214506,395587089]
  | some i => match i.val with
    | 1 => ![339162323400,51041109132,8669967002,546762873]
    | 3 => ![738978220801,59395480719,13236652598,259662526]
    | 4 => ![579802635562,54741731620,11418553598,328538433]
    | 5 => vx10
    | 7 => vx10
    | 9 => ![1444405165539,113142642429,18970357984,523583716]
    | 10 => vx10
    | 12 => ![1462537795539,113606954189,19249249410,516406044]
    | 13 => ![1415603831336,104247251025,16578821984,534984841]
    | 15 => ![1580584475768,115727916946,20523160284,579203844]
    | 16 => ![2128379949539,123095383177,24310309412,353997214]
    | 17 => vx10
    | 18 => ![1504549228539,110170022033,17184933235,501632756]
    | 23 => ![1701400457539,113913504801,19433360967,441215106]
    | 24 => ![1537289599539,110792638863,17558891550,490785614]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,(151041910,1752239),rt4,rt862,rt726,rt727,rt0,rt2,rt0,rt9,rt2,rt9,rt2,rt9,rt1,rt0,rt2,rt1,rt0,(92622260,2943656),rt959,rt3,rt847,rt218,rt50] [rt24,rt24,rt24,rt24,rt24,rt24,rt157,rt157,rt1018,rt1018,rt246,rt25,rt25,rt25,rt246,rt25,rt25,rt25,rt246,rt25,rt25,rt206,rt206,rt218,rt50],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt0,rt852,rt0,rt853,rt729,rt730,rt1,rt540,rt1,rt0,rt1,rt0,rt1,rt1,rt0,rt3,rt2,rt0,rt0,(103367402,2620248),(56411946,4919617),rt3,(237477627,1066066),(139148074,1916541),rt1019] [rt42,rt42,rt42,rt42,rt42,rt42,rt158,rt158,rt1020,rt1020,rt764,rt72,rt72,rt72,rt764,rt72,rt72,rt72,rt764,rt72,(92507973,2947617),(139148145,1916540),(139148145,1916540),(139148074,1916541),rt1019],
quote90 11937 54740946090 8045946900 169532929 1540946 169532929 1540946 119793929 2246877 98005851 2775768 [rt1,rt2,rt4,rt0,rt735,rt736,rt0,rt737,rt2,rt0,(217077626,1181339),rt0,rt0,rt0,rt2,rt1,rt1,rt4,rt0,(99089522,2744334),(53377487,5206489),rt1,(235494967,1077269),(137986349,1934047),rt1021] [rt43,rt43,rt43,rt43,rt43,rt43,rt252,rt252,rt1022,rt1022,rt765,rt73,rt73,rt73,rt765,rt73,rt73,rt73,rt765,rt73,(87531870,3120074),(137986420,1934045),(137986420,1934045),(137986349,1934047),rt1021],
quote90 11937 104246347963 5460985490 137025368 1948527 0 0 0 0 0 0 [rt0,rt8,rt2,rt6,rt6,rt48,rt4,rt6,rt6,rt1,rt8,rt0,rt10,rt4,rt6,rt6,rt6,rt2,rt6,rt425,rt312,rt3,(239917883,1052277),rt426,rt50] [rt5,rt5,rt5,rt5,rt5,rt5,rt26,rt26,rt2,rt6,rt66,rt12,rt12,rt12,rt66,rt12,rt12,rt12,rt66,rt12,rt313,rt427,rt427,rt426,rt50],
quote90 11937 104246347963 5689478504 137025368 1948527 0 0 0 0 0 0 [rt1,rt1,rt1,rt1,rt0,rt2,rt0,rt2,rt2,rt2,rt0,rt1,rt1,rt1,rt2,rt1,rt2,rt2,rt4,rt425,rt312,rt1,rt1,rt426,rt137] [rt5,rt5,rt5,rt5,rt5,rt5,rt26,rt26,rt428,rt428,rt66,rt12,rt12,rt12,rt66,rt12,rt12,rt12,rt66,rt12,rt313,rt427,rt427,rt426,rt137],
quote90 11937 113141829741 5032457626 160765673 1641128 0 0 0 0 0 0 [rt3,rt0,rt3,rt4,rt1,(191619713,1355001),rt1,rt0,rt2,rt9,rt3,rt3,rt4,rt1,rt9,rt0,rt3,rt1,rt3,(115224039,2334675),(60695811,4562727),rt1,(242972797,1035015),(142367927,1868024),rt1023] [rt263,rt263,rt263,rt263,rt263,rt263,rt1024,rt1024,(204303101,1253522),rt1,rt766,rt174,rt174,rt174,rt766,rt174,rt174,rt174,rt766,rt174,rt174,(142367998,1868023),(142367998,1868023),(142367927,1868024),rt1023],
quote90 11937 104246347963 5784926364 137025368 1948527 0 0 0 0 0 0 [rt2,rt2,rt0,rt2,rt2,rt6,rt1,rt1,rt0,rt4,rt1,rt8,rt4,rt2,rt2,rt4,rt0,rt0,rt1,rt425,rt312,rt1,(239917883,1052277),rt426,rt137] [rt5,rt5,rt5,rt5,rt5,rt5,rt26,rt26,rt428,rt2,rt66,rt12,rt12,rt12,rt66,rt12,rt12,rt12,rt66,rt12,rt313,rt427,rt427,rt426,rt137],
quote90 11937 113606161161 4833751942 163129156 1614121 0 0 0 0 0 0 [rt1,rt2,rt0,rt1,rt0,rt0,rt1,rt1,rt0,rt1,rt3,rt2,rt1,rt0,rt0,rt1,rt2,rt3,rt0,(115880253,2322067),(61041481,4535382),rt3,(243276931,1033296),(142546133,1865338),rt1025] [rt264,rt264,rt264,rt264,rt264,rt264,rt1026,rt1026,rt0,rt0,rt767,rt175,rt175,rt175,rt767,rt175,rt175,rt175,rt767,rt175,rt175,(142546203,1865337),(142546203,1865337),(142546133,1865338),rt1025],
quote90 11937 104246347963 5874944811 140498418 1896194 0 0 0 0 0 0 [rt2,rt4,rt4,rt2,rt12,rt2,rt4,rt6,rt8,rt0,rt6,rt4,rt4,rt6,rt0,rt4,rt2,rt1,rt4,(109596895,2468692),rt312,rt1,(240364797,1049752),(140839789,1891050),rt137] [rt5,rt5,rt5,rt5,rt5,rt5,rt26,rt26,rt0,rt0,rt66,rt12,rt12,rt12,rt66,rt12,rt12,rt12,rt66,rt12,rt313,(140839860,1891049),(140839860,1891049),(140839789,1891050),rt137],
quote90 11937 115727121932 4689028080 173925015 1501647 0 0 0 0 0 0 [rt6,rt6,rt2,rt10,rt0,rt1,rt1,rt4,rt1,rt4,rt1,rt0,rt10,rt0,rt8,rt0,rt6,rt6,rt8,(118877692,2264480),(63291880,4370632),rt9,(244666147,1025446),(143360133,1853073),rt50] [rt44,rt44,rt44,rt44,rt44,rt44,rt255,rt255,rt6,rt4,rt768,rt226,rt226,rt226,rt768,rt226,rt226,rt226,rt768,rt226,(103790135,2607986),(143360204,1853072),rt206,(143360133,1853073),rt50],
quote90 11937 123094575527 1708261582 202924386 1261313 0 0 0 0 0 0 [rt1,rt4,rt3,rt1,rt1,rt0,rt1,rt3,rt0,rt2,rt3,rt2,rt0,rt4,rt2,rt4,rt1,rt1,rt1,(127788630,2093283),(73734830,3731393),rt0,(248796081,1002110),(145780037,1816609),(139440945,1912128)] [rt136,rt136,rt136,rt136,rt136,rt136,rt742,rt742,rt0,(248192651,1005520),(124335677,2159621),rt113,rt113,rt113,(124335677,2159621),rt113,rt113,rt113,(124335677,2159621),rt113,(120915164,2225336),(145780108,1816608),(145780108,1816608),(145780037,1816609),(139440945,1912128)],
quote90 11937 104246347963 5738634769 137025368 1948527 0 0 0 0 0 0 [rt0,rt6,rt0,rt6,rt4,rt2,rt0,rt0,rt2,rt0,rt2,rt2,rt1,rt0,rt4,rt4,rt2,rt1,rt2,rt425,rt312,rt2,rt1,rt426,rt137] [rt5,rt5,rt5,rt5,rt5,rt5,rt26,rt26,rt2,rt2,rt66,rt12,rt12,rt12,rt66,rt12,rt12,rt12,rt66,rt12,rt313,rt427,rt427,rt426,rt137],
quote90 11937 110169239626 5516026668 145634952 1818795 0 0 0 0 0 0 [rt0,rt4,rt0,rt1,rt0,rt4,rt1,rt0,rt1,rt3,rt0,rt0,rt2,rt3,rt1,rt3,rt1,rt0,rt0,(111023039,2434667),(61842373,4472742),rt3,rt1,(141227081,1885214),rt1027] [rt265,rt265,rt265,rt265,rt265,rt265,rt1028,rt1028,(208162447,1231715),rt1,rt769,rt227,rt227,rt227,rt769,rt227,rt227,rt227,rt769,rt227,(101413141,2676934),(141227152,1885213),(141227152,1885213),(141227081,1885214),rt1027],
quote90 11937 113912693064 2792884837 164689428 1596292 0 0 0 0 0 0 [rt3,rt2,rt3,rt1,rt3,rt2,rt0,rt3,rt1,rt4,rt2,rt1,rt0,rt1,rt1,rt4,rt4,rt1,rt2,(116313458,2313745),(65595064,4208671),rt3,(243477707,1032162),(142663776,1863566),rt1029] [rt16,rt16,rt16,rt16,rt16,rt16,rt257,rt257,rt1,rt1,rt770,rt74,rt74,rt74,rt770,rt74,rt74,rt74,rt770,rt74,(107567047,2517120),(142663847,1863565),(142663847,1863565),(142663776,1863566),rt1029],
quote90 11937 110791850779 1806377988 148804093 1777810 0 0 0 0 0 0 [rt1,rt1,rt1,(266043754,937465),rt1,rt4,rt3,rt3,rt0,rt0,rt0,rt1,rt2,rt2,rt0,rt3,rt2,rt2,rt2,(111902941,2413674),(62466521,4428774),rt1,(241433575,1043713),(141466032,1881614),rt1030] [rt17,rt17,rt17,rt17,rt17,rt17,rt258,rt258,rt1031,rt1031,rt771,rt75,rt75,rt75,rt771,rt75,rt75,rt75,rt771,rt75,(102436659,2647246),(141466103,1881613),(141466103,1881613),(141466032,1881614),rt1030],
quote90 11937 111148243673 4354192845 182628866 1429514 0 0 0 0 0 0 [rt3,rt4,rt0,rt0,rt0,rt1,rt1,rt1,rt2,rt2,rt1,rt2,rt2,rt2,rt0,rt2,rt1,rt0,rt0,(121294290,2218052),(69128153,3988622),rt3,rt1,(144016398,1843184),rt1032] [rt18,rt18,rt18,rt18,rt18,rt18,rt259,rt259,(232686501,1093139),(232686501,1093139),rt772,rt228,rt228,rt228,rt772,rt228,rt228,rt228,rt772,rt228,(113360836,2378891),(144016469,1843183),(144016469,1843183),(144016398,1843184),rt1032]]
private theorem success : checkAll pk1_10_10_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23199411056819020,41670406767756352,37026402727559856,49255073752695776,31859074769222256,45579760907796512,43786757437860704,51265118890633552⟩,⟨23199410829624800,38272226626448552,32601765165728568,44210728775494056,28998292779894824,41475320471566032,37535783195398400,46548958700011336⟩,⟨22189302331234192,29532159177347112,29283287032285824,36611899071562432,26988013571336272,34628127312649624,32706272923557528,39066276255059776⟩,⟨15836377537717996,28772108081792696,29283286031329064,35853322438470020,25248514357159932,33837307520925344,32706271922600768,38407959119789624⟩,⟨13440400954266006,27126661848680816,28060838748364516,34300244227550780,23446738158662772,32171519274981504,31592910574726964,36934452985269360⟩,⟨12469348665319774,27126661548510820,25136750889374820,32865527451606792,22309654085265872,31598239721822800,29415161597938516,35627736569015088⟩,⟨11073213473427724,24398954273955116,25136749824022828,31427211465480688,21270473781511164,29448822973715948,29086052016543160,34237401182824604⟩,⟨11073212647954464,24398953448481856,23378806954725180,30548678491066732,20420701263697620,29027999756595952,27714912498610428,33381315615367240⟩,⟨6347422579592670,23366631331074856,21620853489262676,29492740288394800,16930782659006630,27843447719804384,25644658284279344,32055713827894540⟩,⟨6347422396254998,21448973823626512,21620853305925004,28605766944591536,16930782475668958,26613851473278232,25644658100941672,31333341188938256⟩,⟨6347422189901390,21448973617272904,21620853099571396,28605766738237928,16930782269315350,26613851266924624,25644657894588064,31333340982584648⟩,⟨5837375846288934,19579256665264088,21620852038570480,27740966845783060,16815047295458680,25414994044314944,25644656833587148,30629026777355584⟩,⟨5837374878615442,19579255697590596,18990271705516728,25208958729618664,16001885479698540,24982716233748796,23789144456173068,29509698909275152⟩,⟨5837374448923090,12737223923764548,13729112545063862,19178961169536144,11936080809572950,18364689060092132,17896189279560086,22565303491691304⟩,⟨2912043920,5576553010303208,5849124999075459,11425675097334746,7409202219269680,13046437721442696,13258324306301220,18895559808474236⟩]
private theorem credit : claim92 pk1_10_10_8_0 mn introIndices startCap (flat92 52461166332782496) qs92 = true := by decide +kernel
private theorem amount : price pk1_10_10_8_0 lg 52461166332782496 ≤ 95663406649916658 := by decide +kernel
theorem cert : Cert pk1_10_10_8_0 vx1 95663406649916658 := approve _ lg mn tickets _ success 52461166332782496 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_10_10_8_0 95663406649916658 ≤ 99565819708102434 := by decide +kernel
end pk1_10_10_8_0_v
namespace pk1_10_2_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![624884060127,108455901454,6869352910,437015400],
![0,0,25542717673,0],
![2832929493206,0,0,0],
![0,0,0,423174827],
vx0,
![0,97927914052,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,1232575099574,182940919762,0],
![28714988265542,0,0,1480515449],
vx0,
![37383139502585,0,0,1268],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1886732043307,111149038616,21550214545,395586867]
  | some i => match i.val with
    | 1 => ![339162339017,51041100438,8669967153,546762873]
    | 3 => ![738978220802,59395480719,13236652829,259662526]
    | 4 => ![579802626950,54741731620,11418553598,328538437]
    | 5 => vx11
    | 7 => vx11
    | 9 => ![1464553841540,104585127901,16728106810,515607892]
    | 10 => vx11
    | 12 => ![1489031219523,104755076088,17007687800,506774108]
    | 13 => ![1415603838715,104247176493,16578821642,534984794]
    | 15 => ![1580584506540,105812325952,20523160280,476861372]
    | 16 => ![2242211673091,115073354040,23542373265,372823645]
    | 17 => vx11
    | 18 => ![1506177420147,104953066936,17203530755,501093238]
    | 23 => ![1701400457540,107627852792,19433361115,442636376]
    | 24 => ![1537289599540,105312358520,17558891755,490785614]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt2,rt2,rt862,rt726,rt727,rt1,rt728,rt1,rt9,rt4,rt3,rt0,rt1,rt3,rt0,rt0,rt0,rt2,(98298006,2767293),(81548122,3360799),rt1,rt527,rt106,rt107] [rt24,rt24,rt24,rt24,rt24,rt24,rt157,rt157,rt1033,rt1033,rt773,rt176,rt176,rt176,rt773,rt176,rt176,rt176,rt773,rt176,rt176,rt134,rt134,rt106,rt107],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt2,rt1,rt0,rt1,rt729,rt730,rt3,rt540,rt0,rt0,rt1,rt2,rt2,rt0,rt0,rt3,rt2,rt2,rt0,(109043148,2481903),(89170050,3063300),rt1,(250037283,995096),rt731,rt732] [rt42,rt42,rt42,rt42,rt42,rt42,rt158,rt158,rt3,(260355854,957463),rt774,rt177,rt177,rt177,rt774,rt177,rt177,rt177,rt774,rt177,rt177,rt734,rt734,rt731,rt732],
quote90 11937 54740946090 8045946900 169532929 1540946 169532929 1540946 119793929 2246877 98005851 2775768 [(242263714,1039022),rt0,rt2,rt1034,rt735,rt736,rt1,rt737,rt1,rt2,rt1,rt2,rt1,rt0,rt0,rt0,rt2,rt2,rt0,(104765268,2583966),(86135591,3173585),rt3,rt1,rt987,rt988] [rt43,rt43,rt43,rt43,rt43,rt43,rt252,rt252,(250141815,994506),(250141815,994506),rt775,rt178,rt178,rt178,rt775,rt178,rt178,rt178,rt775,rt178,rt178,rt989,rt989,rt987,rt988],
quote90 11937 104246347963 5460985490 137025368 1948527 0 0 0 0 0 0 [rt1,rt8,rt4,rt8,rt8,rt48,rt2,rt6,rt2,rt0,rt6,rt1,rt6,rt0,rt2,rt4,rt6,rt6,rt4,rt429,rt314,rt3,(252477538,985163),rt159,rt122] [rt5,rt5,rt5,rt5,rt5,rt5,rt26,rt26,rt4,rt6,rt90,rt23,rt23,rt23,rt90,rt23,rt23,rt23,rt2,rt23,rt315,rt160,rt160,rt159,rt122],
quote90 11937 104246347963 5689478504 137025368 1948527 0 0 0 0 0 0 [rt0,rt2,rt0,rt0,rt2,rt48,rt0,rt4,rt2,rt0,rt4,rt1,rt2,rt1,rt4,rt0,rt0,rt0,rt0,rt429,rt314,rt3,rt3,rt159,rt122] [rt5,rt5,rt5,rt5,rt5,rt5,rt26,rt26,(272927284,913263),rt3,rt90,rt23,rt23,rt23,rt90,rt23,rt23,rt23,rt90,rt23,rt315,rt160,rt160,rt159,rt122],
quote90 11937 104584323673 5344523289 141763546 1877131 0 0 0 0 0 0 [rt3,rt4,rt0,rt1,rt1,rt863,rt2,rt2,rt2,rt3,rt2,rt1,rt0,rt0,rt1,rt1,rt3,rt0,rt3,(115623900,2326992),(93838022,2901522),rt1,rt0,(148294415,1783634),(144644592,1833718)] [rt67,rt67,rt67,rt67,rt67,rt67,rt1035,rt1035,rt1,rt1,rt776,rt179,rt179,rt179,rt776,rt179,rt179,rt179,rt776,rt179,rt179,(148294486,1783634),(148294486,1783634),(148294415,1783634),(144644592,1833718)],
quote90 11937 104246347963 5784926364 137025368 1948527 0 0 0 0 0 0 [rt4,rt1,rt0,rt2,rt0,rt4,rt1,rt1,rt2,rt6,(250417861,992946),rt4,rt2,rt1,rt0,rt0,rt2,rt0,rt0,rt429,rt314,rt2,rt3,rt159,rt122] [rt5,rt5,rt5,rt5,rt5,rt5,rt26,rt26,rt0,rt4,rt90,rt23,rt23,rt23,rt90,rt23,rt23,rt23,rt90,rt23,rt315,rt160,rt160,rt159,rt122],
quote90 11937 104754281287 5170157196 144132871 1841429 0 0 0 0 0 0 [rt1,rt1,rt0,rt1,rt2,rt0,rt3,rt0,rt0,rt1,rt3,rt2,rt3,rt0,rt4,rt2,rt0,rt3,rt0,(116281736,2314354),(94304650,2885350),rt1,rt1,(148473061,1781593),(144694444,1832967)] [rt68,rt68,rt68,rt68,rt68,rt68,rt1036,rt1036,rt0,rt0,rt777,rt180,rt180,rt180,rt777,rt180,rt180,rt180,rt777,rt180,rt180,(148473132,1781592),(148473132,1781592),(148473061,1781593),(144694444,1832967)],
quote90 11937 104246347963 5874944811 140498418 1896194 0 0 0 0 0 0 [rt0,rt2,rt2,rt6,rt2,rt4,rt6,rt6,rt4,rt3,rt8,rt6,rt2,rt4,rt1,rt2,rt4,rt4,rt0,(115272641,2333741),rt314,rt0,rt0,(148199025,1784724),rt122] [rt5,rt5,rt5,rt5,rt5,rt5,rt26,rt26,rt2,rt1,rt4,rt23,rt23,rt23,rt2,rt23,rt23,rt23,rt90,rt23,rt315,rt992,rt992,(148199025,1784724),rt122],
quote90 11937 105811532334 5071139311 173925015 1501647 0 0 0 0 0 0 [rt6,rt4,rt6,rt6,rt0,rt0,rt0,rt4,rt2,rt4,rt0,rt2,rt2,rt0,rt6,rt1,rt2,rt8,rt8,(124553438,2155437),(96049984,2832501),rt1,rt1,rt993,rt994] [rt44,rt44,rt44,rt44,rt44,rt44,rt255,rt255,rt6,rt4,(161964703,1627427),rt181,rt181,rt181,rt4,rt181,rt181,rt181,(161964703,1627427),rt181,rt181,(150015049,1763973),(150015049,1763973),rt993,rt994],
quote90 11937 115072570569 2186736762 199511562 1289597 0 0 0 0 0 0 [rt3,rt0,rt3,rt2,rt1,rt0,rt2,rt1,rt1,rt2,rt1,rt4,rt0,rt2,rt2,rt0,rt0,rt0,rt1,(131657467,2029412),(108662978,2490974),rt3,rt3,(152648579,1733880),(146228416,1809853)] [rt138,rt138,rt138,rt138,rt138,rt138,rt778,rt778,rt1,(314350716,767621),rt779,rt182,rt182,rt182,rt779,rt182,rt182,rt182,rt779,rt182,rt182,(152648649,1733880),(152648649,1733880),(152648579,1733880),(146228416,1809853)],
quote90 11937 104246347963 5738634769 137025368 1948527 0 0 0 0 0 0 [rt0,rt6,rt1,rt4,rt6,rt48,rt1,rt4,rt4,rt1,rt2,rt0,rt4,rt0,rt0,rt8,rt0,rt0,rt2,rt429,rt314,rt0,(252477538,985163),rt159,rt122] [rt5,rt5,rt5,rt5,rt5,rt5,rt26,rt26,rt0,rt0,rt2,rt23,rt23,rt23,rt2,rt23,rt23,rt23,rt90,rt23,rt315,rt160,rt160,rt159,rt122],
quote90 11937 104952284586 5689228705 145792562 1816420 0 0 0 0 0 0 [rt4,rt1,rt4,rt1,rt0,rt2,rt3,rt1,rt3,rt1,rt0,rt1,rt2,rt3,rt1,rt9,rt2,rt2,rt0,(116742545,2305501),(94631518,2874021),rt1,rt3,(148598200,1780163),(144729365,1832441)] [rt69,rt69,rt69,rt69,rt69,rt69,rt1037,rt1037,rt3,rt3,rt780,rt183,rt183,rt183,rt780,rt183,rt183,rt183,rt780,rt183,rt183,(148598271,1780162),(148598271,1780162),(148598200,1780163),(144729365,1832441)],
quote90 11937 107627056160 3139329724 164689428 1596292 0 0 0 0 0 0 [rt3,rt0,rt0,rt1,rt3,rt2,rt0,rt3,rt1,rt0,rt4,rt2,rt2,rt4,rt0,rt0,rt0,rt0,rt4,(121989204,2204702),(98353168,2765693),rt3,rt1,rt996,rt997] [rt16,rt16,rt16,rt16,rt16,rt16,rt257,rt257,rt1,rt3,rt781,rt184,rt184,rt184,rt781,rt184,rt184,rt184,rt781,rt184,rt184,rt998,rt998,rt996,rt997],
quote90 11937 105311564238 2163425147 148804093 1777810 0 0 0 0 0 0 [rt3,rt3,rt9,rt3,rt332,rt854,rt3,rt0,rt2,rt0,rt0,rt1,rt2,rt0,rt2,rt1,rt0,rt0,rt4,(117578687,2289437),(95224625,2856441),rt3,rt3,rt999,rt1000] [rt17,rt17,rt17,rt17,rt17,rt17,rt258,rt258,rt3,rt1,rt782,rt185,rt185,rt185,rt782,rt185,rt185,rt185,rt782,rt185,rt185,rt1001,rt1001,rt999,rt1000],
quote90 11937 111148243673 4354192845 182628866 1429514 0 0 0 0 0 0 [rt3,rt0,rt1,rt0,rt0,rt0,rt1,rt1,rt1,rt1,rt1,rt2,rt0,rt4,rt3,rt1,rt0,rt2,rt0,(126970036,2109009),(101886257,2663211),rt9,rt3,rt1002,rt1003] [rt18,rt18,rt18,rt18,rt18,rt18,rt259,rt259,(303158816,806971),rt3,rt783,rt186,rt186,rt186,rt783,rt186,rt186,rt186,rt783,rt186,rt186,rt1004,rt1004,rt1002,rt1003]]
private theorem success : checkAll pk1_10_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23199415329683316,41670411040620640,37026407000424160,49255078025560080,31859079042086552,45579765180660816,43786761710724992,51265123163497856⟩,⟨23199415025022616,38272230821846368,32601769361126384,44210732970891872,28998296975292640,41475324666963848,37535787390796216,46548962895409152⟩,⟨15836382748850760,30265671222671856,29283291242461832,36611903281738440,26988017781512280,34628131522825632,32706277133733536,39066280465235784⟩,⟨15836378678028888,28772109222103592,29283287171639960,35853323578780916,25248515497470828,33837308661236240,32706273062911664,38407960260100520⟩,⟨13440398827185834,27126659721600644,28060836621284344,34300242100470608,23446736031582600,32171517147901332,31592908447646792,36934450858189192⟩,⟨12469346549369006,27126659432560052,25136748773424052,32865525335656024,22309651969315104,31598237605872032,29415159481987748,35627734453064320⟩,⟨11073208142361328,24398948942888724,25136744492956436,31427206134414296,21270468450444772,29448817642649556,29086046685476768,34237395851758212⟩,⟨11073207955842636,24398948756370032,23378802262613356,30548673798954908,20420696571585796,29027995064484128,27714907806498604,33381310923255416⟩,⟨6347424784821001,23366633536303184,21620855694491004,29492742493623128,16930784864234954,27843449925032712,25644660489507672,32055716033122868⟩,⟨6347424500951417,21448975928322932,21620855410621420,28605769049287952,16930784580365370,26613853577974652,25644660205638088,31333343293634672⟩,⟨6347424324248833,21448975751620348,21620855233918836,28605768872585368,16930784403662786,26613853401272068,25644660028935504,31333343116932088⟩,⟨5837374667132606,19579255486107764,21620850859414152,27740965666626732,16815046116302352,25414992865158616,25644655654430820,30629025598199256⟩,⟨5837374513704758,19579255332679916,18990271340606044,25208958364707968,16001885114787856,24982715868838112,23789144091262384,29509698544364468⟩,⟨5837374066294858,12737223541136316,13729112162435630,19178960786907912,11936080426944718,18364688677463900,17896188896931854,22565303109063072⟩,⟨2523631808,5576552621891096,5849124610663347,11425674708922634,7409201830857568,13046437333030584,13258323917889108,18895559420062124⟩]
private theorem credit : claim92 pk1_10_2_0_0 mn introIndices startCap (flat92 52461169101485016) qs92 = true := by decide +kernel
private theorem amount : price pk1_10_2_0_0 lg 52461169101485016 ≤ 101148371356308727 := by decide +kernel
theorem cert : Cert pk1_10_2_0_0 vx1 101148371356308727 := approve _ lg mn tickets _ success 52461169101485016 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_10_2_0_0 101148371356308727 ≤ 105050784414494503 := by decide +kernel
end pk1_10_2_0_0_v
namespace pk1_14_10_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![404182467252,53261469574,2406452918,272057805],
vx0,
![1582442790397,126367478712,21027595839,0],
vx0,
vx0,
![0,0,0,867639492],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,36182880366,361565815,1195974012],
![30404796842451,1223147086429,191998062147,0],
![3551943305,0,0,0],
![37199549617722,0,0,0],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1886732024615,111149038616,21550214956,395586332]
  | some i => match i.val with
    | 1 => ![339162325881,51041126940,8669967154,546762948]
    | 3 => ![738978229943,59395480719,13236652830,259662526]
    | 4 => ![598187407801,55423529064,11628541749,311080623]
    | 5 => vx12
    | 7 => vx12
    | 9 => ![1463062665103,104527015864,16894047301,516198140]
    | 10 => vx12
    | 12 => ![1487058783453,104732293976,17174570216,507427546]
    | 13 => ![1415604036873,104247140560,16578821871,534984929]
    | 15 => ![1580584455873,105812324688,20525432856,479850627]
    | 16 => ![2128523031867,116790530960,24311944466,364029672]
    | 17 => vx12
    | 18 => ![1503516604873,104922343648,17366966826,501974872]
    | 23 => ![1701400406873,107627852792,19433361526,441215106]
    | 24 => ![1537289548873,105312358520,17558891961,490785614]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt2,rt351,rt2,rt283,rt284,rt285,rt893,rt894,rt1,(326848076,723681),rt4,rt3,rt0,rt3,rt1,rt0,rt0,rt1,rt4,(76136340,3610056),(52766464,5266335),rt3,rt1,rt106,rt107] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,(177612787,1471085),(177612787,1471085),rt326,rt83,rt83,rt83,rt326,rt83,rt83,rt83,rt326,rt83,rt83,rt134,rt134,rt106,rt107],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt4,rt834,rt2,rt864,rt835,rt493,rt898,rt899,rt2,rt2,(190333208,1365663),rt1,rt1,rt2,rt1,rt3,rt2,rt0,rt2,(86881482,3143145),(60388393,4587047),rt9,(250037283,995096),rt731,rt732] [rt32,rt32,rt32,rt32,rt32,rt32,rt354,rt354,rt1,rt1,(133964880,1994643),rt541,rt541,rt541,(133964880,1994643),rt541,rt541,rt541,(133964880,1994643),rt541,(75268106,3651267),rt734,rt734,rt731,rt732],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [rt1,rt2,rt2,rt2,rt494,rt286,rt0,rt901,rt0,rt0,(182043976,1434361),rt0,rt4,rt2,rt0,rt1,rt0,rt0,rt0,(83097691,3297561),(57704409,4805525),rt3,rt1,rt1038,rt1039] [rt13,rt13,rt13,rt13,rt13,rt13,rt356,rt356,rt0,rt0,(128010764,2089015),rt213,rt213,rt213,(128010764,2089015),rt213,rt213,rt213,(128010764,2089015),rt213,(71922789,3830372),rt1040,rt1040,rt1038,rt1039],
quote90 11937 104246347963 5460985490 137025368 1948527 0 0 0 0 0 0 [rt0,rt4,rt6,rt8,rt6,rt48,rt1,rt430,rt2,rt2,rt2,rt1,rt6,rt0,rt8,rt6,rt6,rt6,rt6,rt1041,rt865,rt3,rt3,rt124,rt125] [rt5,rt5,rt5,rt5,rt5,rt5,rt126,rt126,rt2,rt2,rt266,rt47,rt47,rt47,rt4,rt47,rt47,rt47,rt266,rt47,rt866,rt108,rt108,rt124,rt125],
quote90 11937 104246347963 5689478504 137025368 1948527 0 0 0 0 0 0 [rt1,rt1,rt2,rt0,rt2,rt48,rt2,rt430,rt2,rt0,rt0,rt3,rt0,rt3,rt0,rt0,rt2,rt0,rt1,rt1041,rt865,rt3,rt3,rt124,rt125] [rt5,rt5,rt5,rt5,rt5,rt5,rt126,rt126,(218315520,1174344),(218315520,1174344),rt266,rt47,rt47,rt47,rt266,rt47,rt47,rt47,rt266,rt47,rt866,rt108,rt108,rt124,rt125],
quote90 11937 104526228055 5346641856 143169817 1855940 0 0 0 0 0 0 [rt0,rt1,rt1,rt2,rt0,(170646875,1528815),rt2,(119138835,2259463),rt0,rt1,rt4,rt9,rt0,rt9,rt9,rt1,rt3,rt2,rt3,(94889590,2866160),(65763456,4198183),rt0,rt3,(148682036,1779205),(144720134,1832580)] [rt784,rt784,rt784,rt784,rt784,rt784,(78966637,3475716),(78966637,3475716),(221360877,1157136),(221360877,1157136),(145888856,1814969),rt431,rt431,rt431,(145888856,1814969),rt431,rt431,rt431,(145888856,1814969),rt431,rt431,(148682107,1779204),(148682107,1779204),(148682036,1779205),(144720134,1832580)],
quote90 11937 104246347963 5784926364 137025368 1948527 0 0 0 0 0 0 [rt6,rt0,rt2,rt2,rt1,rt8,rt0,rt430,rt2,rt10,rt0,rt8,rt1,rt1,rt0,rt4,rt0,rt2,rt2,rt1041,rt865,rt0,(252958112,983473),rt124,rt125] [rt5,rt5,rt5,rt5,rt5,rt5,rt126,rt126,rt1,rt0,rt266,rt47,rt47,rt47,rt266,rt47,rt47,rt47,rt266,rt47,rt866,rt108,rt108,rt124,rt125],
quote90 11937 104731503790 5171022827 145547129 1820118 0 0 0 0 0 0 [rt0,rt0,rt0,rt0,rt4,rt4,rt1,(120870458,2226195),rt1,rt2,rt1,rt1,rt3,rt0,rt1,rt2,rt0,rt1,rt0,(95549644,2847014),(66220908,4169692),rt3,rt0,rt1042,rt1043] [rt267,rt267,rt267,rt267,rt267,rt267,(79981443,3427548),(79981443,3427548),rt0,rt1,(146903662,1799678),rt432,rt432,rt432,(146903662,1799678),rt432,rt432,rt432,(146903662,1799678),rt432,rt432,rt1044,rt1044,rt1042,rt1043],
quote90 11937 104246347963 5874944811 140498418 1896194 0 0 0 0 0 0 [rt0,rt8,rt8,rt4,rt2,rt115,rt6,(117193001,2296847),rt6,rt1,rt4,rt6,rt0,rt2,rt0,rt6,rt2,rt4,rt0,(94147884,2890783),rt865,rt0,rt1,rt2,rt125] [rt5,rt5,rt5,rt5,rt5,rt5,rt126,rt126,rt6,rt6,rt266,rt47,rt47,rt47,rt8,rt47,rt47,rt47,rt6,rt47,rt866,rt1045,rt1045,rt2,rt125],
quote90 11937 105811531901 5071139328 173944274 1501488 0 0 0 0 0 0 [rt4,rt6,rt0,rt10,rt2,rt1,rt1,rt10,rt0,rt1,rt0,rt0,rt6,rt0,rt8,rt2,rt2,rt10,rt4,(103434028,2618316),(68003844,4058646),rt3,(257708855,966770),rt1046,rt1047] [rt34,rt34,rt34,rt34,rt34,rt34,rt1048,rt1048,rt2,rt2,(150858904,1754331),rt433,rt433,rt433,(150858904,1754331),rt433,rt433,rt433,(150858904,1754331),rt433,rt433,rt2,(151002481,1752690),rt1046,rt1047],
quote90 11937 116789733939 2084315976 206033356 1243745 0 0 0 0 0 0 [rt3,rt1,rt1,rt2,rt0,rt2,rt1,(164928327,1593562),rt0,rt4,rt1,rt1,rt1,rt0,rt0,rt1,rt0,rt2,rt0,(112343467,2403164),(78449524,3500260),rt1,rt1,rt1049,rt1050] [rt91,rt91,rt91,rt91,rt91,rt91,(107109256,2528042),(107109256,2528042),rt0,rt2,(174031475,1500765),rt542,rt542,rt542,(174031475,1500765),rt542,rt542,rt542,(174031475,1500765),rt542,(97779505,2782333),rt1051,rt1051,rt1049,rt1050],
quote90 11937 104246347963 5738634769 137025368 1948527 0 0 0 0 0 0 [rt0,rt6,rt0,rt10,rt6,rt48,rt0,rt430,rt2,rt2,rt6,rt1,rt1,rt0,rt0,rt4,rt0,rt1,rt0,rt1041,rt865,rt0,(252958112,983473),rt124,rt125] [rt5,rt5,rt5,rt5,rt5,rt5,rt126,rt126,rt8,rt2,rt266,rt47,rt47,rt47,rt266,rt47,rt47,rt47,rt266,rt47,rt866,rt108,rt108,rt124,rt125],
quote90 11937 104921556735 5690248864 147177610 1796396 0 0 0 0 0 0 [rt1,rt0,rt1,rt1,rt0,rt0,(247167695,1011311),(122058092,2203378),rt1,rt3,rt1,rt1,rt1,rt3,rt3,rt3,rt1,rt0,rt2,(96002342,2833883),(66534652,4150151),rt3,rt1,rt1052,rt1053] [rt268,rt268,rt268,rt268,rt268,rt268,(80677449,3396331),(80677449,3396331),(223956735,1142467),rt1,(147599668,1791573),rt434,rt434,rt434,(147599668,1791573),rt434,rt434,rt434,(147599668,1791573),rt434,rt434,rt1054,rt1054,rt1052,rt1053],
quote90 11937 107627056160 3139329724 164689428 1596292 0 0 0 0 0 0 [rt1,rt1,rt3,rt1,rt3,rt0,rt0,(134813614,1981854),rt4,rt0,(220965992,1159367),rt1,rt2,rt0,rt2,rt3,rt1,rt2,rt0,(100864447,2692850),(70307029,3918629),rt3,rt3,rt1055,rt1056] [rt16,rt16,rt16,rt16,rt16,rt16,rt1057,rt1057,rt0,rt1,(155968262,1695947),rt543,rt543,rt543,(155968262,1695947),rt543,rt543,rt543,(155968262,1695947),rt543,(87630697,3116649),rt1058,rt1058,rt1055,rt1056],
quote90 11937 105311564238 2163425147 148804093 1777810 0 0 0 0 0 0 [rt1,rt3,rt3,rt3,rt332,rt0,rt1,(123242814,2180617),rt0,rt2,rt6,rt1,rt4,rt0,rt0,rt3,rt2,rt4,rt0,(96453930,2820784),(67178486,4110051),rt3,rt3,rt1059,rt1060] [rt17,rt17,rt17,rt17,rt17,rt17,rt1061,rt1061,rt1,rt1,(149027940,1775253),rt544,rt544,rt544,(149027940,1775253),rt544,rt544,rt544,(149027940,1775253),rt544,(83731280,3271705),rt1062,rt1062,rt1059,rt1060],
quote90 11937 111148243673 4354192845 182628866 1429514 0 0 0 0 0 0 [rt1,rt2,rt0,rt1,rt1,rt0,rt1,(147880611,1788363),rt1,rt0,rt1,rt0,rt1,rt0,rt2,rt0,rt1,rt1,rt1,(105845279,2558199),(73840118,3725642),rt1,rt0,rt1063,rt1064] [rt18,rt18,rt18,rt18,rt18,rt18,rt1065,rt1065,rt0,rt4,(163806024,1606386),rt545,rt545,rt545,(163806024,1606386),rt545,rt545,rt545,(163806024,1606386),rt545,(92034340,2964032),rt1066,rt1066,rt1063,rt1064]]
private theorem success : checkAll pk1_14_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23201108467185320,41672104178122656,37028100137926168,49256771163062096,31860772179588568,45581458318162824,43788454848227008,51266816300999864⟩,⟨23201108109975912,38273923906799672,32603462446079692,44212426055845176,28999990060245940,41477017751917160,37537480475749528,46550655980362448⟩,⟨22185801019423360,29528657865536280,29284983934916944,36613595974193544,26939490436138344,34629824215280748,32707969826188648,39067973157690896⟩,⟨15838072770536806,28768605100169556,29284981264147872,35855017671288828,25250209589978740,33833804539302200,32707967155419576,38409654352608432⟩,⟨13442094372650200,27123818273638176,28062532166748704,34301525191987068,23448431577046968,32168675699938864,31594603993111152,36935733949705664⟩,⟨12471042248559170,27123818138323420,25138444472614248,32865983673002532,22311347668505308,31595396311635396,29416855181177960,35628192790410880⟩,⟨11073667956602502,24396953453919856,25138441669041248,31427896220029924,21272165626529600,29446822153680688,29087743861561596,34238085937373872⟩,⟨11073667789657514,24396953286974868,23380344788041416,30549028207321180,20422290653757356,29025999595088960,27716592112971256,33381665331621716⟩,⟨6347780661839352,23364718644134548,21622245018340664,29492792847783232,16931140741253308,27841535032864076,25646320486260640,32055771500348452⟩,⟨6347780420779752,21447316940281124,21622244777281064,28605970316082216,16931140500193708,26612194589932840,25646320245201040,31333579595729664⟩,⟨6347780303086064,21447316822587436,21622244659587376,28605970198388528,16931140382500020,26612194472239152,25646320127507352,31333579478035976⟩,⟨5837612475293278,19577847468915556,21622241732139476,27741315537565244,16815283924463024,25413584847966412,25646317200059452,30629439678617868⟩,⟨5837612040749102,19577847034371380,18991469754787600,25209209304876800,16002122641832200,24981307570529580,23790551357992788,29509804697183460⟩,⟨5837611642943154,13952315642799788,11506775828889426,19179050364057908,11936318003593014,18363954263052348,17897078192780066,22565392686213068⟩,⟨1501467932,5576551599727220,5849123588499471,11425673686758758,7409200808693692,13046436310866708,13258322895725232,18895558397898248⟩]
private theorem credit : claim92 pk1_14_10_0_0 mn introIndices startCap (flat92 52462868325941896) qs92 = true := by decide +kernel
private theorem amount : price pk1_14_10_0_0 lg 52462868325941896 ≤ 98050500039476609 := by decide +kernel
theorem cert : Cert pk1_14_10_0_0 vx1 98050500039476609 := approve _ lg mn tickets _ success 52462868325941896 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_14_10_0_0 98050500039476609 ≤ 101952913097662385 := by decide +kernel
end pk1_14_10_0_0_v
namespace pk1_14_10_10_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![356018980813,100238645344,168079013,587947141],
vx0,
![975554278226,0,20031260683,687691841],
![0,0,465598586,0],
vx0,
![0,55019331418,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,960535225296,2032430445,1181937023],
![29714480685931,0,181656791248,0],
![35523815043830,0,0,0],
![0,209182590232,0,1672],
![0,113983122791,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1219883089897,96251993362,18379832060,466973221]
  | some i => match i.val with
    | 1 => ![339162323400,51041097717,8669967114,546763224]
    | 3 => ![693581342801,59423138920,14009949314,259446018]
    | 4 => ![554279388082,53828834459,11911107821,328445965]
    | 5 => ![1073148344069,92916302429,16168998094,534984794]
    | 7 => ![1082221329200,92916302429,16168998094,534984794]
    | 9 => ![1095743515701,93341961280,16669089870,523186242]
    | 10 => ![1073148344069,92916302429,16168998056,534984794]
    | 12 => ![1096516794200,93356523312,16680979781,522782538]
    | 13 => ![1152087192200,92916473520,16578822235,534984794]
    | 15 => ![1325810488221,96675878574,18616333544,463409716]
    | 16 => ![1638574411200,106037252694,22985812329,397568601]
    | 17 => ![1108724527200,93155995470,16360709955,528340588]
    | 18 => ![1170801166200,95050003504,17640319685,488423554]
    | 23 => ![1216805411200,96176609410,18333458454,468317920]
    | 24 => ![1060648792215,92916377214,15980669031,541511698]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(176924507,1476789),rt826,rt884,rt827,rt828,rt829,(112678790,2395164),(55643818,4987424),rt0,rt1,rt920,rt1,rt1,rt0,rt0,rt3,rt2,rt4,rt1,rt921,rt922,rt1,rt847,rt218,rt50] [rt52,rt52,rt52,rt52,rt52,rt52,rt617,rt617,(162409308,1622346),(162409308,1622346),rt238,rt51,rt51,rt51,rt238,rt51,rt51,rt51,rt238,rt51,rt51,rt206,rt206,rt218,rt50],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt0,rt1,rt0,rt1,rt830,rt831,(179428568,1456036),(88606671,3082825),rt1,rt4,(179645057,1454242),rt2,rt2,rt0,rt4,rt3,rt1,rt0,rt2,(82002656,3342250),(43333886,6444286),rt3,rt1,rt1067,rt1068] [rt53,rt53,rt53,rt53,rt53,rt53,rt620,rt620,(192409208,1348458),(192409208,1348458),(96131370,2830140),rt546,rt546,rt546,(96131370,2830140),rt546,rt546,rt546,(96131370,2830140),rt546,(71061722,3877405),rt1069,rt1069,rt1067,rt1068],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [rt1,rt2,rt1,rt0,rt2,rt832,(153193047,1727659),(75650858,3633099),rt2,rt0,(168826286,1549021),rt1,rt0,rt2,rt4,rt3,rt6,rt2,rt0,(77064205,3566015),(40678294,6871975),rt3,(236032104,1074234),rt1070,rt1071] [rt54,rt54,rt54,rt54,rt54,rt54,rt624,rt624,(180617963,1446179),rt0,(90240235,3026210),rt547,rt547,rt547,(90240235,3026210),rt547,rt547,rt547,(90240235,3026210),rt547,(66706909,4139422),rt1072,rt1072,rt1070,rt1071],
quote90 11937 92915508260 5863351781 130871747 2041251 0 0 0 0 0 0 [rt1,rt8,rt2,rt2,rt0,rt282,rt1,rt785,rt2,rt1,rt4,rt0,rt12,rt2,rt6,rt2,rt8,rt10,rt4,(86668039,3151856),(45842640,6081900),rt3,(240483172,1049083),rt269,rt786] [rt5,rt5,rt5,rt5,rt5,rt5,rt435,rt435,rt0,rt0,rt787,rt46,rt46,rt46,rt787,rt46,rt46,rt46,rt787,rt46,(75175740,3655651),rt270,rt270,rt269,rt786],
quote90 11937 92915508260 6068072839 131978186 2024579 0 0 0 0 0 0 [rt0,rt0,rt0,rt0,rt2,rt2,rt0,rt785,rt4,rt4,rt0,rt1,rt0,rt3,rt2,rt1,rt0,rt3,rt0,(86668039,3151856),(46015601,6059421),rt1,(240483172,1049083),rt269,rt1073] [rt5,rt5,rt5,rt5,rt5,rt5,rt626,rt626,(204316436,1253447),(204316436,1253447),(102080452,2657578),rt46,rt46,rt46,(102080452,2657578),rt46,rt46,rt46,(102080452,2657578),rt46,(75459371,3642188),rt270,rt270,rt269,rt1073],
quote90 11937 93341173266 5754526058 133627255 1999731 0 0 0 0 0 0 [rt3,rt2,rt0,rt4,rt1,(168374576,1554183),rt0,(103933085,2603840),rt0,rt3,rt2,rt1,rt0,rt3,rt3,rt0,rt1,rt1,rt9,(87844724,3109232),(46273385,6025918),rt1,(241028528,1046001),rt1074,rt1075] [rt271,rt271,rt271,rt271,rt271,rt271,(61395689,4507361),(61395689,4507361),rt2,rt0,(102652319,2640990),rt436,rt436,rt436,(102652319,2640990),rt436,rt436,rt436,(102652319,2640990),rt436,rt436,rt1076,rt1076,rt1074,rt1075],
quote90 11937 92915508260 6153590495 130871747 2041251 0 0 0 0 0 0 [rt4,rt2,rt0,rt0,rt0,rt2,rt0,rt785,rt0,rt10,(189865614,1369539),rt8,rt0,rt0,rt0,rt0,rt1,rt1,rt2,(86668039,3151856),(45842640,6081900),rt1,rt1,rt269,rt786] [rt5,rt5,rt5,rt5,rt5,rt5,rt435,rt435,rt0,rt1,rt787,rt46,rt46,rt46,rt787,rt46,rt46,rt46,rt787,rt46,(75175740,3655651),rt270,rt270,rt269,rt786],
quote90 11937 93355737041 5603345424 133721533 1998310 0 0 0 0 0 0 [rt2,rt3,rt2,rt0,rt0,(168494682,1552810),rt1,(104006483,2602069),rt0,rt0,(192504694,1347667),rt2,(319195821,750586),rt0,rt2,rt2,(245696791,1019623),rt3,rt0,(87872702,3108262),(46288123,6024003),rt3,(241041494,1045928),rt1077,rt1078] [rt272,rt272,rt272,rt272,rt272,rt272,(61428382,4504775),(61428382,4504775),rt2,rt0,(102685013,2640042),rt437,rt437,rt437,(102685013,2640042),rt437,rt437,rt437,(102685013,2640042),rt437,rt437,rt1079,rt1079,rt1077,rt1078],
quote90 11937 92915508260 6234243602 140498418 1896194 0 0 0 0 0 0 [rt1,rt4,rt10,rt6,rt4,rt115,rt6,(103375878,2620002),rt4,rt4,rt4,rt4,rt0,rt4,rt2,rt10,rt4,rt1,rt2,(87632330,3116593),(47347496,5886323),rt1,rt2,rt1080,rt1081] [rt5,rt5,rt5,rt5,rt5,rt5,rt630,rt630,rt6,rt8,rt8,rt46,rt46,rt46,(105035113,2577528),rt46,rt46,rt46,(105035113,2577528),rt46,(77643500,3538518),rt1082,rt1082,rt1080,rt1081],
quote90 11937 96675090540 5423224984 157765465 1675411 0 0 0 0 0 0 [rt4,rt4,rt2,rt6,rt2,rt2,rt0,rt6,rt0,rt0,rt0,rt2,rt6,rt2,rt2,rt0,rt4,rt6,rt4,(92426475,2950442),(50659289,5492561),rt3,(243152022,1034002),(142472943,1866441),(138280405,1929616)] [rt65,rt65,rt65,rt65,rt65,rt65,rt1083,rt1083,rt0,rt2,(112381955,2402246),rt548,rt548,rt548,(112381955,2402246),rt548,rt548,rt548,(112381955,2402246),rt548,(83074394,3298512),(142473014,1866440),(142473014,1866440),(142472943,1866441),(138280405,1929616)],
quote90 11937 106036462498 2725698462 194794948 1328686 0 0 0 0 0 0 [rt3,rt2,rt3,rt1,rt1,rt4,rt1,(142925202,1859626),rt3,rt0,(225003831,1136551),rt0,rt1,rt4,rt0,rt1,rt2,rt0,rt0,(102707602,2639387),(56621691,4901102),rt3,(247916993,1007077),rt1084,rt1085] [rt4,rt4,rt4,rt4,rt4,rt4,(84352245,3246363),(84352245,3246363),(242613145,1037047),(245228868,1022267),(125608875,2135160),rt549,rt549,rt549,(125608875,2135160),rt549,rt549,rt549,(125608875,2135160),rt549,(92851928,2935697),rt1086,rt1086,rt1084,rt1085],
quote90 11937 93155213694 6104213960 135210282 1975877 0 0 0 0 0 0 [rt4,rt6,rt0,rt6,rt0,rt1087,rt2,(102029508,2659056),rt12,rt1,rt6,rt0,rt2,rt1,rt0,rt6,rt0,rt0,rt0,(87119125,3134379),(46520847,5993757),rt1,rt0,(141031650,1888159),(137838275,1936278)] [rt70,rt70,rt70,rt70,rt70,rt70,rt1088,rt1088,rt4,rt6,(103201284,2625067),rt550,rt550,rt550,(103201284,2625067),rt550,rt550,rt550,(103201284,2625067),rt550,(76287906,3602862),(141031721,1888158),(141031721,1888158),(141031650,1888159),(137838275,1936278)],
quote90 11937 95049213025 6018009028 142780619 1861805 0 0 0 0 0 0 [rt0,rt0,rt0,rt3,rt4,(178184982,1466343),rt1,(109928333,2460785),rt3,rt1,(197449744,1306685),rt3,rt0,rt3,rt1,rt3,rt0,rt0,rt0,(90129971,3030032),(47704253,5839957),rt3,(242087666,1040017),rt1089,rt1090] [rt273,rt273,rt273,rt273,rt273,rt273,(64569908,4280602),(64569908,4280602),rt1,rt1,(105826538,2558646),rt551,rt551,rt551,(105826538,2558646),rt551,rt551,rt551,(105826538,2558646),rt551,(78228533,3510750),rt1091,rt1091,rt1089,rt1090],
quote90 11937 96175826468 3770486125 148390884 1782532 0 0 0 0 0 0 [rt3,rt2,rt1,rt3,rt0,rt0,rt0,(114206968,2358704),rt1,rt1,(201022625,1277074),rt0,rt0,rt1,rt0,rt3,rt0,rt2,rt6,(91760887,2973509),(48581258,5733803),rt3,(242843543,1035745),rt1092,rt1093] [rt35,rt35,rt35,rt35,rt35,rt35,rt1094,rt1094,(215708355,1189076),(215708355,1189076),(107772075,2512229),rt552,rt552,rt552,(107772075,2512229),rt552,rt552,rt552,(107772075,2512229),rt552,(79666703,3442487),rt1095,rt1095,rt1092,rt1093],
quote90 11937 92915582784 2971038020 129347411 2064221 0 0 0 0 0 0 [(319613329,749118),rt3,(313346390,771152),rt1096,(218913230,1170966),(161420837,1633642),(201859304,1270140),(99683578,2727103),rt3,rt0,(188894845,1377584),rt0,rt1,rt0,rt0,rt3,rt0,rt2,rt0,(86224912,3169940),(45604354,6115406),rt3,rt1,rt1097,rt1098] [rt92,rt92,rt92,rt92,rt92,rt92,(59911517,4624772),(59911517,4624772),(202490438,1264909),(202490438,1264909),(101168148,2684041),rt553,rt553,rt553,(101168148,2684041),rt553,rt553,rt553,(101168148,2684041),rt553,(74784982,3674198),rt1099,rt1099,rt1097,rt1098],
quote90 11937 96251200303 4233839110 148766228 1778243 0 0 0 0 0 0 [rt2,rt2,rt1,rt1,rt1,rt0,rt2,(114493222,2351875),rt4,rt4,(201261662,1275093),rt1,rt4,rt4,rt0,rt3,rt1,rt1,rt0,(91870000,2969727),(48639932,5726833),rt1,rt1,rt1100,rt1101] [rt29,rt29,rt29,rt29,rt29,rt29,rt1102,rt1102,(215968878,1187604),(215968878,1187604),(107902238,2509123),rt554,rt554,rt554,(107902238,2509123),rt554,rt554,rt554,(107902238,2509123),rt554,(79762921,3437920),rt1103,rt1103,rt1100,rt1101]]
private theorem success : checkAll pk1_14_10_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨15541521383214610,34012517094151936,29368513053955448,41597184079091376,24201185095617848,37921871234192096,36128867764256288,43607229217029136⟩,⟨15541520081973546,30614335878797304,24943874418077316,36552838027842800,21340402032243568,33817429723914780,29877892447747148,38891067952360080⟩,⟨11210375388208206,23624112267260112,21625396255801084,28954008295077684,19330122794851536,26970236536164888,25048382147072784,31408385478575032⟩,⟨11210374136201878,22339180355843148,21625395003794756,28195431410935712,18926070147088532,26179416493391040,25048380895066456,30750068092255312⟩,⟨9013104464932746,20923576190734380,20678572333740880,26774606838243404,17382728593208530,24814613554621744,24067793453525204,29303922863015316⟩,⟨9013104294939546,20923576020741180,18345478589986056,25604400538748400,16431634772274900,24372450047823160,22232450570391100,28087690343548512⟩,⟨6688231461199478,18707051955999004,18345477290359432,24253523629822952,15522012357365802,22572548957964352,21933451426117932,26786920401501588⟩,⟨6688230700149430,18707051194948956,16888320800664394,23560213909544908,14785863188301894,22250423446750524,20778379116406412,26035130768304008⟩,⟨1788363590257113,17631671082481438,15431147080292388,22703013903420804,11539274137061412,21276037938601312,18973283830462648,24886433647203340⟩,⟨1788363445599137,15846509530248890,15431146935634412,21883648482917376,11539273992403436,20178937647290952,18973283685804672,24220163100659088⟩,⟨1788363199775913,15846509284425666,15431146689811188,21883648237094152,11539273746580212,20178937401467728,18973283439981448,24220162854835864⟩,⟨1788361471811141,14105975184075688,15431144961846416,21084765365180060,11539272018615440,19109263030516884,18973281712016676,23570547485031972⟩,⟨1788359738783989,14105973451048536,13157345980480052,19921631935302180,10816980615454636,18738647382938536,17395246335056532,22611786016428840⟩,⟨1788359317098791,9062892052965170,8609751062116428,13916474179584736,7205531843101180,12922370335490938,12302264200164916,16656845303843886⟩,⟨1531053920,4824751230077838,3816175566140941,8640925265164859,4790483910424189,9666991214467756,8606657945511211,13483165249554776⟩]
private theorem credit : claim92 pk1_14_10_10_0 mn introIndices startCap (flat92 44803276165360208) qs92 = true := by decide +kernel
private theorem amount : price pk1_14_10_10_0 lg 44803276165360208 ≤ 84861536259578104 := by decide +kernel
theorem cert : Cert pk1_14_10_10_0 vx1 84861536259578104 := approve _ lg mn tickets _ success 44803276165360208 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_14_10_10_0 84861536259578104 ≤ 88563044387940100 := by decide +kernel
end pk1_14_10_10_0_v
namespace pk1_14_14_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![271270049761,27482882366,3126718485,190130732],
vx0,
![1485858271846,26078315926,16943150693,0],
![0,6210057679,681280456,0],
vx0,
![0,121199142553,0,1081771168],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,55759536816,361565815,0],
![30634293778493,890241491763,194680961271,1063768142],
![37203101561026,0,0,1268],
![0,311987487979,0,0],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1886732019785,111149038616,21550214955,395587599]
  | some i => match i.val with
    | 1 => ![339162324440,51041113982,8669967153,546763037]
    | 3 => ![738601137007,59411246451,13243075953,259539130]
    | 4 => ![598187407802,55423529064,11628541748,335275853]
    | 5 => vx13
    | 7 => vx13
    | 9 => ![1439685831337,104389342633,19495543879,525452004]
    | 10 => vx13
    | 12 => ![1487058792481,104732293976,17174570215,507427546]
    | 13 => ![1415604036874,104247132984,16578821870,534984794]
    | 15 => ![1580584455874,106353612889,20525432779,479851894]
    | 16 => ![2128523031867,116790530960,24311944465,364029671]
    | 17 => vx13
    | 18 => ![1503516604874,104922343648,17366966825,501974872]
    | 23 => ![1701400406874,107627852792,19433361525,441215106]
    | 24 => ![1537289548874,105312358520,17558891960,490785614]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt833,rt351,(174978671,1492915),rt283,rt284,rt285,(150632876,1756913),(74386576,3695793),rt3,rt0,(152964215,1730274),rt0,rt0,rt2,rt2,rt3,rt2,rt0,rt0,(69823636,3945305),(48391427,5756353),rt1,rt527,rt106,rt107] [rt11,rt11,rt11,rt11,rt11,rt11,rt1104,rt1104,(162886341,1616895),(162886341,1616895),(128592742,2077834),rt438,rt438,rt438,(128592742,2077834),rt438,rt438,rt438,(128592742,2077834),rt438,rt438,rt134,rt134,rt106,rt107],
quote90 11937 59410463919 8080643165 246693760 1013989 200652611 1280141 152603536 1734395 117195308 2296802 [rt1,(217693885,1177856),rt4,(204500312,1252408),(184890698,1410768),(136333515,1958952),(207796737,1233781),(102615643,2642054),rt3,rt1,rt2,rt2,rt0,rt0,rt2,rt3,rt0,rt4,rt2,(80583892,3400149),(56006167,4955437),rt3,(250044287,995057),(146511414,1805588),(144145121,1841244)] [rt274,rt274,rt274,rt274,rt274,rt274,rt1105,rt1105,(188517681,1380710),(188517681,1380710),(148827737,1777540),rt555,rt555,rt555,(148827737,1777540),rt555,rt555,rt555,(148827737,1777540),rt555,(69806100,3946398),(146511485,1805587),(146511485,1805587),(146511414,1805588),(144145121,1841244)],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [rt355,rt0,rt0,rt0,rt2,rt286,rt2,(92649382,2942716),rt1,rt0,(168214599,1556011),rt1,rt0,rt1,rt6,rt1,rt1,rt2,rt0,(76784988,3579268),(53329372,5211201),rt1,(248283617,1005006),rt1038,rt1039] [rt13,rt13,rt13,rt13,rt13,rt13,rt1106,rt1106,(179507546,1455382),(179507546,1455382),(141714569,1877869),rt556,rt556,rt556,(141714569,1877869),rt556,rt556,rt556,(141714569,1877869),rt556,(66469742,4154194),rt1040,rt1040,rt1038,rt1039],
quote90 11937 104246347963 5460985490 137025368 1948527 0 0 0 0 0 0 [rt1,rt4,rt6,rt6,rt6,rt48,rt1,rt557,rt4,rt2,rt2,rt2,rt6,rt0,rt4,rt8,rt4,rt2,rt6,rt1107,rt867,rt1,rt1,rt124,rt125] [rt5,rt5,rt5,rt5,rt5,rt5,rt187,rt187,(203589074,1257557),rt0,rt333,rt76,rt76,rt76,rt4,rt76,rt76,rt76,rt333,rt76,rt275,rt108,rt108,rt124,rt125],
quote90 11937 104246347963 5689478504 137025368 1948527 0 0 0 0 0 0 [rt0,rt0,rt0,rt0,rt2,rt48,rt2,rt557,rt2,rt0,rt0,rt1,rt0,rt3,rt0,rt1,rt0,rt0,rt4,rt1107,rt867,rt1,rt3,rt124,rt125] [rt5,rt5,rt5,rt5,rt5,rt5,rt187,rt187,rt1,rt1,rt333,rt76,rt76,rt76,rt333,rt76,rt76,rt76,rt333,rt76,rt275,rt108,rt108,rt124,rt125],
quote90 11937 104388367315 5351669208 165216403 1590270 0 0 0 0 0 0 [rt3,rt4,rt1,rt0,rt2,(196924624,1311037),rt2,(139643543,1909075),rt2,rt3,rt2,rt3,rt0,rt1,rt3,rt1,rt3,rt1,rt3,rt10,(60942773,4543191),rt3,rt3,(150344334,1760210),(144672523,1833297)] [rt788,rt788,rt788,rt788,rt788,rt788,(86674562,3151589),(86674562,3151589),(205134377,1248825),(205134377,1248825),(161946004,1627641),rt439,rt439,rt439,(161946004,1627641),rt439,rt439,rt439,(161946004,1627641),rt439,rt439,(150344405,1760210),(150344405,1760210),(150344334,1760210),(144672523,1833297)],
quote90 11937 104246347963 5784926364 137025368 1948527 0 0 0 0 0 0 [rt8,rt2,rt0,rt0,rt2,rt6,rt2,rt557,rt0,rt4,rt2,rt4,rt1,rt0,rt1,rt1,rt0,rt2,rt2,rt1107,rt867,rt0,rt3,rt124,rt125] [rt5,rt5,rt5,rt5,rt5,rt5,rt187,rt187,rt0,rt1,rt4,rt76,rt76,rt76,rt2,rt76,rt76,rt76,rt4,rt76,rt275,rt108,rt108,rt124,rt125],
quote90 11937 104731503790 5171022827 145547129 1820118 0 0 0 0 0 0 [rt0,rt1,rt2,rt0,rt1,rt0,rt0,(125316541,2140777),rt0,rt1,(195493361,1322898),rt2,rt3,rt2,rt0,rt0,rt1,rt3,rt2,(89236940,3060982),(61845872,4472495),rt0,rt1,rt1042,rt1043] [rt267,rt267,rt267,rt267,rt267,rt267,(89074407,3066615),(89074407,3066615),rt0,rt1,(164345850,1600218),rt440,rt440,rt440,(164345850,1600218),rt440,rt440,rt440,(164345850,1600218),rt440,rt440,rt1044,rt1044,rt1042,rt1043],
quote90 11937 104246347963 5874944811 140498418 1896194 0 0 0 0 0 0 [rt2,rt4,rt6,rt4,rt6,rt2,rt6,rt6,rt4,rt0,rt2,rt4,rt0,rt6,rt2,rt8,rt10,rt0,rt0,(87835180,3109563),rt867,rt1,rt1,(148480614,1781507),rt125] [rt5,rt5,rt5,rt5,rt5,rt5,rt1108,rt1108,rt4,rt4,rt333,rt275,rt275,rt275,rt333,rt275,rt275,rt275,rt2,rt275,rt275,rt1045,rt1045,(148480614,1781507),rt125],
quote90 11937 106352704799 5050284467 173944274 1501488 0 0 0 0 0 0 [rt4,rt0,rt8,rt2,rt0,rt4,rt0,rt6,rt2,rt1,rt0,rt1,rt6,rt0,rt8,rt0,rt12,rt10,rt4,(97121324,2801425),(63628807,4346898),rt3,rt1,rt1046,rt1047] [rt34,rt34,rt34,rt34,rt34,rt34,rt1109,rt1109,rt2,rt2,(169083724,1546079),rt441,rt441,rt441,(169083724,1546079),rt441,rt441,rt441,(169083724,1546079),rt441,rt441,rt2,(151002481,1752690),rt1046,rt1047],
quote90 11937 116789733939 2084315976 206033356 1243745 0 0 0 0 0 0 [rt3,rt0,rt3,rt0,rt0,rt1,rt0,(169374410,1542758),rt1,rt1,rt1,rt2,rt4,rt0,rt0,rt3,rt6,rt2,rt2,(106030763,2553773),(74074487,3712840),rt3,rt3,rt1049,rt1050] [rt91,rt91,rt91,rt91,rt91,rt91,rt1110,rt1110,rt1,rt0,rt2,rt558,rt558,rt558,rt0,rt558,rt558,rt558,(196841506,1311725),rt558,(92326458,2953908),rt1051,rt1051,rt1049,rt1050],
quote90 11937 104246347963 5738634769 137025368 1948527 0 0 0 0 0 0 [rt0,rt4,rt0,rt6,rt0,rt48,rt1,rt557,rt6,rt1,rt4,rt2,rt0,rt0,rt0,rt6,rt4,rt0,rt0,rt1107,rt867,rt4,(252958112,983473),rt124,rt125] [rt5,rt5,rt5,rt5,rt5,rt5,rt187,rt187,rt0,rt6,rt2,rt76,rt76,rt76,rt333,rt76,rt76,rt76,rt333,rt76,rt275,rt108,rt108,rt124,rt125],
quote90 11937 104921556735 5690248864 147177610 1796396 0 0 0 0 0 0 [rt0,rt1,rt4,rt3,rt2,rt0,rt3,(126504176,2117960),rt3,rt1,(196485097,1314679),rt3,rt6,rt1,rt1,rt2,rt0,rt0,rt0,(89689638,3045293),(62159615,4450394),rt1,rt3,rt1052,rt1053] [rt268,rt268,rt268,rt268,rt268,rt268,(89908133,3037720),(89908133,3037720),rt0,(209230289,1225681),(165179575,1590691),rt442,rt442,rt442,(165179575,1590691),rt442,rt442,rt442,(165179575,1590691),rt442,rt442,rt1054,rt1054,rt1052,rt1053],
quote90 11937 107627056160 3139329724 164689428 1596292 0 0 0 0 0 0 [rt3,rt0,rt3,rt3,rt3,rt0,rt0,(139259697,1914859),rt3,rt0,rt0,rt0,rt2,rt0,rt0,rt3,rt2,rt1,rt2,(94551743,2876786),(65931992,4187686),rt1,rt1,rt1055,rt1056] [rt16,rt16,rt16,rt16,rt16,rt16,rt1111,rt1111,rt0,(221928170,1153930),rt4,rt559,rt559,rt559,(175204083,1491047),rt559,rt559,rt559,(175204083,1491047),rt559,(82177650,3335108),rt1058,rt1058,rt1055,rt1056],
quote90 11937 105311564238 2163425147 148804093 1777810 0 0 0 0 0 0 [rt3,rt3,rt3,rt3,rt332,rt0,rt3,(127688897,2095199),rt3,rt1,rt0,rt4,rt0,rt3,rt1,rt1,rt0,rt0,rt0,(90141226,3029642),(62803449,4405039),rt0,rt3,rt1059,rt1060] [rt17,rt17,rt17,rt17,rt17,rt17,rt1112,rt1112,(211397442,1213435),(211397442,1213435),(166890463,1571141),rt560,rt560,rt560,(166890463,1571141),rt560,rt560,rt560,(166890463,1571141),rt560,(78278233,3508391),rt1062,rt1062,rt1059,rt1060],
quote90 11937 111148243673 4354192845 182628866 1429514 0 0 0 0 0 0 [rt9,rt0,rt2,rt0,rt1,rt2,rt0,(152326695,1737558),rt3,rt1,(218048231,1175854),rt1,rt1,rt0,rt1,rt3,rt1,rt0,rt0,(99532575,2731483),(69465081,3967637),rt3,rt1,rt1063,rt1064] [rt18,rt18,rt18,rt18,rt18,rt18,rt1113,rt1113,(233820606,1086730),(233820606,1086730),rt2,rt561,rt561,rt561,rt2,rt561,rt561,rt561,(184592721,1413238),rt561,(86581293,3155396),rt1066,rt1066,rt1063,rt1064]]
private theorem success : checkAll pk1_14_14_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23201117943394604,41672113654331928,37028109614135448,49256780639271368,31860781655797840,45581467794372096,43788464324436288,51266825777209136⟩,⟨23201117688046272,38273933484870032,32603472024150048,44212435633915536,28999999638316296,41477027329987504,37537490053819872,46550665558432800⟩,⟨22185810597580876,29528667443693844,29284993513074504,36613605552351112,26939500014295904,34629833793438308,32707979404346212,39067982735848456⟩,⟨15838080429491166,28768612759123916,29284988923102232,35855025330243188,25250217248933100,33833812198256560,32707974814373940,38409662011562784⟩,⟨13442099986031884,27123823887019868,28062537780130392,34301530805368756,23448437190428656,32168681313320552,31594609606492848,36935739563087344⟩,⟨12471047878688238,27123823768452476,25138450102743300,32865989303131584,22311353298634360,31595401941764448,29416860811307008,35628198420539888⟩,⟨11073671588165308,24396957085482708,25138445300604096,31427899851592776,21272169258092448,29446825785243532,29087747493124440,34238089568936688⟩,⟨11073671394279964,24396956891597364,23380348392663900,30549031811943672,20422294258380176,29026003199711452,27716595717593756,33381668936244200⟩,⟨6347785277990906,23364723260286108,21622249634492208,29492797463934788,16931145357404860,27841539649015636,25646325102412196,32055776116500012⟩,⟨6347785036932198,21447321556433576,21622249393433500,28605974932234664,16931145116346152,26612199206085292,25646324861353488,31333584211882112⟩,⟨6347784919342582,21447321438843960,21622249275843884,28605974814645048,16931144998756536,26612199088495676,25646324743763872,31333584094292496⟩,⟨5837615007313822,19577850000936104,21622244264160008,27741318069585788,16815286456483568,25413587379986956,25646319732079996,30629442210638408⟩,⟨5837614572819566,19577849566441848,18991472286858056,25209211836947284,16002125173902666,24981310102600044,23790553890063256,29509807229253928⟩,⟨1391313290176862,13952318174988000,13729928803554454,19179052896246120,11936320535781222,18363956795240556,17897080724968272,22565395218401276⟩,⟨4033683932,5576554131943220,5849126120715471,11425676218974758,7409203340909692,13046438843082708,13258325427941232,18895560930114248⟩]
private theorem credit : claim92 pk1_14_14_0_0 mn introIndices startCap (flat92 52462875377405856) qs92 = true := by decide +kernel
private theorem amount : price pk1_14_14_0_0 lg 52462875377405856 ≤ 97363324003627767 := by decide +kernel
theorem cert : Cert pk1_14_14_0_0 vx1 97363324003627767 := approve _ lg mn tickets _ success 52462875377405856 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_14_14_0_0 97363324003627767 ≤ 101265737061813543 := by decide +kernel
end pk1_14_14_0_0_v
namespace pk1_14_14_10_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![245743830275,66933793905,689230440,499090443],
vx0,
![910751331680,0,17282872285,0],
![0,93712670134,0,0],
vx0,
![0,0,0,1010982620],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,955146738020,2032430445,135000519],
![29889558783015,0,184349626804,812504095],
![35523815043830,0,0,0],
![0,209229100932,0,0],
![0,113936612091,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1219883089897,96251993362,18379832061,466973114]
  | some i => match i.val with
    | 1 => ![339162326356,51041110505,8669966988,546763207]
    | 3 => ![693581342801,59423138920,14009949343,259446018]
    | 4 => ![554279382642,53828834459,11911107822,328445965]
    | 5 => ![1073148344069,92916292424,16168998095,534984794]
    | 7 => ![1082221329200,92916292424,16168998026,534984794]
    | 9 => ![1095743515701,93341961280,16669089871,523186242]
    | 10 => ![1073148344069,92916292424,16168998026,534984794]
    | 12 => ![1096516794200,93356523312,16680979703,522782538]
    | 13 => ![1152087192200,92916423981,16578822236,534984794]
    | 15 => ![1267844025000,97632110832,19102452838,456085409]
    | 16 => ![1638574411200,106037252694,22985812330,397568494]
    | 17 => ![1117025995777,92969518896,16211566816,533509530]
    | 18 => ![1170801166200,95050003504,17640319686,488423554]
    | 23 => ![1216805411200,96176609410,18333458455,468317920]
    | 24 => ![1060648794117,92680926417,15980669220,541511698]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(176924507,1476789),rt826,rt884,rt827,rt828,rt829,(119193183,2258419),(58860802,4707892),rt1,rt0,(138238780,1930243),rt0,rt2,rt2,rt0,rt1,rt2,rt2,rt2,(63101908,4384015),(33239771,8441152),rt3,rt1,rt218,rt50] [rt52,rt52,rt52,rt52,rt52,rt52,(42192205,6619902),(42192205,6619902),(147589764,1791686),(147589764,1791686),rt789,rt188,rt188,rt188,rt789,rt188,rt188,rt188,rt789,rt188,rt188,rt206,rt206,rt218,rt50],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt1,rt1,rt2,(214942524,1193403),rt830,rt831,(185942961,1402048),(91823655,2971334),rt9,rt1,(165764462,1584008),rt4,rt3,rt0,rt0,rt3,rt0,rt2,rt1,(75666572,3632354),(39996268,6993296),rt3,(238320917,1061301),rt1067,rt1068] [rt53,rt53,rt53,rt53,rt53,rt53,(60146553,4606178),(60146553,4606178),(177589664,1471276),(177589664,1471276),(106283905,2547734),rt562,rt562,rt562,(106283905,2547734),rt562,rt562,rt562,(106283905,2547734),rt562,(65588479,4209081),rt1069,rt1069,rt1067,rt1068],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [(241747318,1041940),rt2,(237007164,1068724),rt2,(165580346,1586112),rt832,(159707440,1653220),(78867842,3480405),rt1,rt1,(154945690,1707632),rt0,rt2,rt0,rt1,rt1,(197759641,1304116),rt1,rt1,(70728121,3895627),(37340675,7499761),rt3,(236032104,1074234),rt1070,rt1071] [rt54,rt54,rt54,rt54,rt54,rt54,(53089725,5234673),(53089725,5234673),(165798418,1583620),(165798418,1583620),(99227077,2740344),rt563,rt563,rt563,(99227077,2740344),rt563,rt563,rt563,(99227077,2740344),rt563,(61233666,4520178),rt1072,rt1072,rt1070,rt1071],
quote90 11937 92915508260 5863351781 130871747 2041251 0 0 0 0 0 0 [rt2,rt10,rt4,rt4,rt6,rt282,rt1,rt10,rt8,rt0,rt0,rt0,rt8,rt1,rt8,rt8,rt4,rt4,rt4,(80331955,3410911),(42505022,6571784),rt1,(240483172,1049083),rt269,rt50] [rt5,rt5,rt5,rt5,rt5,rt5,rt1114,rt1114,(188728922,1378959),rt0,rt868,rt114,rt114,rt114,rt868,rt114,rt114,rt114,rt868,rt114,(69702497,3952850),rt270,rt270,rt269,rt50],
quote90 11937 92915508260 6068072839 131978186 2024579 0 0 0 0 0 0 [rt2,rt0,rt0,rt1,rt2,rt2,rt2,(104063087,2600718),rt0,rt0,rt2,rt3,rt1,rt3,rt4,rt0,rt0,rt0,rt0,(80331955,3410911),(42677982,6545178),rt3,rt0,rt269,rt1073] [rt5,rt5,rt5,rt5,rt5,rt5,(67272794,4104178),(67272794,4104178),(189496892,1372594),(189496892,1372594),(113410146,2377715),rt114,rt114,rt114,(113410146,2377715),rt114,rt114,rt114,(113410146,2377715),rt114,(69986128,3936157),rt270,rt270,rt269,rt1073],
quote90 11937 93341173266 5754526058 133627255 1999731 0 0 0 0 0 0 [rt3,rt0,rt1,rt1,rt2,(168374576,1554183),rt1,(107150069,2527069),rt0,rt3,rt0,rt1,rt0,rt1,(286290804,866278),rt2,(227902541,1120171),rt1,rt3,(81508640,3362410),(42935767,6505525),rt1,(241028528,1046001),rt1074,rt1075] [rt271,rt271,rt271,rt271,rt271,rt271,(67957817,4061513),(67957817,4061513),(190641497,1363108),(190641497,1363108),(114095169,2361372),rt443,rt443,rt443,(114095169,2361372),rt443,rt443,rt443,(114095169,2361372),rt443,rt443,rt1076,rt1076,rt1074,rt1075],
quote90 11937 92915508260 6153590495 130871747 2041251 0 0 0 0 0 0 [rt10,rt1,rt0,rt1,rt0,rt4,rt2,(104063087,2600718),rt4,rt8,rt2,rt6,rt2,rt1,rt0,rt2,rt0,rt0,rt2,(80331955,3410911),(42505022,6571784),rt0,rt1,rt269,rt786] [rt5,rt5,rt5,rt5,rt5,rt5,rt1114,rt1114,rt0,rt2,rt10,rt114,rt114,rt114,rt868,rt114,rt114,rt114,rt868,rt114,(69702497,3952850),rt270,rt270,rt269,rt786],
quote90 11937 93355737041 5603345424 133721533 1998310 0 0 0 0 0 0 [rt2,rt1,rt4,rt1,rt0,(168494682,1552810),rt2,(107223467,2525318),rt4,rt2,(178624099,1462703),rt3,rt3,rt0,rt1,rt2,rt2,rt3,rt4,(81536618,3361269),(42950505,6503258),rt3,rt1,rt1077,rt1078] [rt272,rt272,rt272,rt272,rt272,rt272,(67996980,4059074),(67996980,4059074),(190706935,1362566),rt0,(114134332,2360437),rt444,rt444,rt444,(114134332,2360437),rt444,rt444,rt444,(114134332,2360437),rt444,rt444,rt1079,rt1079,rt1077,rt1078],
quote90 11937 92915508260 6234243602 140498418 1896194 0 0 0 0 0 0 [rt3,rt4,rt8,rt4,rt4,rt2,rt10,(106592862,2540363),rt6,rt0,rt4,rt8,rt2,rt4,rt3,rt6,rt4,rt0,rt0,(81296246,3371078),(44009878,6341251),rt0,rt2,rt1080,rt1081] [rt5,rt5,rt5,rt5,rt5,rt5,(70812100,3891040),(70812100,3891040),rt4,rt2,(116949452,2301526),rt564,rt564,rt564,(116949452,2301526),rt564,rt564,rt564,(116949452,2301526),rt564,(72170257,3816854),rt1082,rt1082,rt1080,rt1081],
quote90 11937 97631325368 5386375126 154615124 1711409 0 0 0 0 0 0 [rt8,rt4,rt8,rt6,rt0,rt4,rt0,rt8,rt0,rt1,rt2,rt1,rt4,rt3,rt0,rt2,rt4,rt8,rt8,(87234202,3130391),(46216622,6033296),rt9,(243682141,1031007),(142783562,1861761),(138162347,1931395)] [rt139,rt139,rt139,rt139,rt139,rt139,(76676182,3584432),(76676182,3584432),rt2,rt1,(122813534,2188865),rt565,rt565,rt565,(122813534,2188865),rt565,rt565,rt565,(122813534,2188865),rt565,(75789019,3626542),(142783633,1861760),(142783633,1861760),(142783562,1861761),(138162347,1931395)],
quote90 11937 106036462498 2725698462 194794948 1328686 0 0 0 0 0 0 [rt3,rt1,rt3,rt3,rt3,rt4,rt3,(146142186,1811152),rt9,rt1,rt1,rt0,rt2,rt0,rt0,rt3,rt2,rt2,rt1,(96371518,2823174),(53284073,5215638),rt1,(247916993,1007077),rt1084,rt1085] [rt4,rt4,rt4,rt4,rt4,rt4,(95456841,2849706),(95456841,2849706),(230100578,1107751),(230100578,1107751),(141594193,1879682),rt566,rt566,rt566,(141594193,1879682),rt566,rt566,rt566,(141594193,1879682),rt566,(87378685,3125383),rt1086,rt1086,rt1084,rt1085],
quote90 11937 92968732992 6110360623 136222679 1960622 0 0 0 0 0 0 [rt4,rt8,rt0,rt6,rt6,(163753131,1606991),rt1,(104325853,2594449),rt4,rt0,rt12,rt1,rt0,rt2,rt0,rt2,rt4,rt2,rt0,(80432116,3406343),(43341488,6443116),rt0,rt0,(140936351,1889595),(137855182,1936023)] [rt790,rt790,rt790,rt790,rt790,rt790,(69035957,3994364),(69035957,3994364),rt6,rt10,rt6,rt567,rt567,rt567,rt6,rt567,rt567,rt567,rt6,rt567,(71074188,3876724),(140936421,1889594),(140936421,1889594),(140936351,1889595),(137855182,1936023)],
quote90 11937 95049213025 6018009028 142780619 1861805 0 0 0 0 0 0 [rt0,rt0,rt1,rt3,rt1,rt4,rt1,(113145317,2384033),rt3,rt3,rt2,rt3,rt0,rt1,rt3,rt0,rt2,rt1,rt2,(83793888,3269150),(44366635,6290719),rt3,(242087666,1040017),rt1089,rt1090] [rt273,rt273,rt273,rt273,rt273,rt273,(71760126,3839257),(71760126,3839257),(196994772,1310455),(196994772,1310455),(117897478,2283312),rt568,rt568,rt568,(117897478,2283312),rt568,rt568,rt568,(117897478,2283312),rt568,(72755290,3784898),rt1091,rt1091,rt1089,rt1090],
quote90 11937 96175826468 3770486125 148390884 1782532 0 0 0 0 0 0 [rt3,rt3,rt3,rt3,rt3,rt2,rt1,(117423953,2292410),rt3,rt4,rt0,rt2,rt0,rt1,rt4,rt3,rt0,rt2,rt0,(85424803,3202592),(45243640,6166498),rt3,(242843543,1035745),rt1092,rt1093] [rt35,rt35,rt35,rt35,rt35,rt35,(74090632,3711958),(74090632,3711958),(200888811,1278183),(200888811,1278183),(120227984,2238538),rt569,rt569,rt569,(120227984,2238538),rt569,rt569,rt569,(120227984,2238538),rt569,(74193460,3706342),rt1095,rt1095,rt1092,rt1093],
quote90 11937 92680032258 2986384416 129347411 2064221 0 0 0 0 0 0 [rt3,rt3,rt3,rt1096,rt1,(161420837,1633642),rt1,(102900562,2633789),rt0,rt0,rt0,rt2,rt2,rt1,rt0,rt9,rt1,rt0,rt1,(79888828,3431944),(42266736,6608437),rt3,(240277797,1050243),rt1097,rt1098] [rt92,rt92,rt92,rt92,rt92,rt92,(66179969,4172241),(66179969,4172241),(187670893,1387727),(187670893,1387727),(112317321,2403788),rt570,rt570,rt570,(112317321,2403788),rt570,rt570,rt570,(112317321,2403788),rt570,(69311739,3977188),rt1099,rt1099,rt1097,rt1098],
quote90 11937 96251200303 4233839110 148766228 1778243 0 0 0 0 0 0 [rt0,rt1,rt3,rt1,rt0,rt0,rt2,(117710206,2286910),rt3,rt0,(187381066,1390129),rt0,rt3,rt0,rt1,rt3,rt0,rt0,rt2,(85533916,3198139),(45302314,6158187),rt3,(242894113,1035460),rt1100,rt1101] [rt29,rt29,rt29,rt29,rt29,rt29,(74246550,3703442),(74246550,3703442),(201149334,1276024),(201149334,1276024),(120383902,2235543),rt571,rt571,rt571,(120383902,2235543),rt571,rt571,rt571,(120383902,2235543),rt571,(74289678,3701086),rt1103,rt1103,rt1100,rt1101]]
private theorem success : checkAll pk1_14_14_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨15541513595157098,34012509306094424,29368505265897936,41597176291033856,24201177307560336,37921863446134592,36128859976198784,43607221428971632⟩,⟨15541512284191522,30614328081015280,24943866620295292,36552830230060784,21340394234461544,33817421926132756,29877884649965124,38891060154578048⟩,⟨11210367599672302,23624104478724208,21625388467265180,28954000506541780,19330115006315632,26970228747628984,25048374358536880,31408377690039128⟩,⟨11210367101286614,22339173320927884,21625387968879492,28195424376020448,18926063112173268,26179409458475776,25048373860151192,30750061057340048⟩,⟨9013098255991730,20923569981793364,20678566124799864,26774600629302388,17382722384267514,24814607345680728,24067787244584188,29303916654074300⟩,⟨9013098085970458,20923569811772092,18345472381016968,25604394329779312,16431628563305812,24372443838854072,22232444361422012,28087684134579424⟩,⟨6688226054292178,18707046549091704,18345471883452132,24253518222915652,15522006950458502,22572543551057052,21933446019210636,26786914994594288⟩,⟨6688225295996778,18707045790796304,16888315396511738,23560208505392256,14785857784149242,22250418042597872,20778373712253760,26035125364151364⟩,⟨1788362632460199,17631670124684522,15431146122495468,22703012945623900,11539273179264502,21276036980804396,18973282872665732,24886432689406436⟩,⟨1788362509781551,15846508594431304,15431145999816820,21883647547099792,11539273056585854,20178936711473364,18973282749987084,24220162164841512⟩,⟨1788362263854275,15846508348504028,15431145753889544,21883647301172516,11539272810658578,20178936465546088,18973282504059808,24220161918914236⟩,⟨1788361315100115,14105975027364660,15431144805135384,21084765208469040,11539271861904418,19109262873805856,18973281555305648,23570547328320956⟩,⟨1788359581713423,14105973293977968,13157345823409482,19921631778231620,10816980458384074,18738647225867964,17395246177985964,22611785859358280⟩,⟨1788359159908523,9062891895774902,8609750904926157,13916474022394468,7205531685910913,12922370178300672,12302264042974646,16656845146653610⟩,⟨1367732740,4824751066756658,3816175402819761,8640925101843679,4790483747103009,9666991051146576,8606657782190031,13483165086233596⟩]
private theorem credit : claim92 pk1_14_14_10_0 mn introIndices startCap (flat92 44803271061294312) qs92 = true := by decide +kernel
private theorem amount : price pk1_14_14_10_0 lg 44803271061294312 ≤ 84451696701141015 := by decide +kernel
theorem cert : Cert pk1_14_14_10_0 vx1 84451696701141015 := approve _ lg mn tickets _ success 44803271061294312 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_14_14_10_0 84451696701141015 ≤ 88153204829503011 := by decide +kernel
end pk1_14_14_10_0_v
namespace pk1_14_14_12_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,11274271547,2695569068,235108990],
vx0,
![821471684109,34598871425,6687256894,0],
![0,0,6345033426,0],
vx0,
![0,101117400511,0,1509080648],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,958953291079,5333411803,146191221],
![29914122345463,0,183215201394,591980173],
![35640112846554,0,0,1672],
![0,333015080519,0,0],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1886732034403,111149038616,21550214750,395587189]
  | some i => match i.val with
    | 1 => ![339162332107,51041096714,8669966981,546762990]
    | 3 => ![707907740802,60094764567,13765912123,254188806]
    | 4 => ![598187407802,55423529064,11628541607,303476355]
    | 5 => ![1415603823584,104247132984,16169001968,534984794]
    | 7 => vx24
    | 9 => ![1443199264785,108294975231,19104550560,524061112]
    | 10 => vx24
    | 12 => ![1461009996795,108732018129,19378493780,517010710]
    | 13 => ![1415604036874,104247132984,16578821775,534984794]
    | 15 => ![1553827020428,111009628409,20749826800,485306418]
    | 16 => ![2128523035539,118304173061,24311945005,353972274]
    | 17 => vx24
    | 18 => ![1475774613874,105499310790,18631855755,511166080]
    | 23 => ![1701400406874,108868682445,19433361320,441215106]
    | 24 => ![1537289548874,106249914901,17558891960,490785614]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt351,rt2,rt283,rt284,rt285,(145243508,1824693),(71725160,3841167),rt0,rt1,(127070966,2107070),rt0,rt1,rt1,(203733637,1256740),rt1,(162182690,1624936),rt0,rt1,(58004129,4779067),(30554447,9195399),rt1,rt1,rt218,rt50] [rt11,rt11,rt11,rt11,rt11,rt11,rt1115,rt1115,(102846772,2635350),(102846772,2635350),(107007885,2530461),rt445,rt445,rt445,(107007885,2530461),rt445,rt445,rt445,(107007885,2530461),rt445,rt445,rt206,rt206,rt218,rt50],
quote90 11937 60093978491 8067331922 236442075 1071918 206990518 1238337 146261895 1809348 119659832 2249454 [rt0,rt1,rt0,(212422069,1207645),(192052834,1351412),(141614686,1879374),(208942818,1227305),(103181609,2625637),rt2,rt0,(153338723,1725994),rt1,rt1,rt3,rt1,rt2,rt2,rt0,rt4,(69994588,3935695),(37584057,7449243),rt3,(238054791,1062805),(139486259,1911445),(137526974,1940969)] [rt791,rt791,rt791,rt791,rt791,rt791,(73962008,3718984),(73962008,3718984),(126508557,2117875),(126508557,2117875),(131627010,2029871),rt572,rt572,rt572,(131627010,2029871),rt572,rt572,rt572,(131627010,2029871),rt572,(61632779,4488605),(139486330,1911444),(139486330,1911444),(139486259,1911445),(137526974,1940969)],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [rt355,rt0,rt2,rt2,rt2,rt286,rt0,(89987966,3034953),rt1,rt1,(142321350,1868725),rt1,rt0,rt3,rt2,rt2,(181646997,1437651),rt2,rt0,(64965481,4252737),(35492392,7897063),rt1,(235723962,1075975),rt1116,rt1117] [rt13,rt13,rt13,rt13,rt13,rt13,rt1118,rt1118,(119467977,2253140),(119467977,2253140),(122169619,2201235),rt573,rt573,rt573,(122169619,2201235),rt573,rt573,rt573,(122169619,2201235),rt573,(58202731,4761535),rt1119,rt1119,rt1116,rt1117],
quote90 11937 104246347963 5460985490 137025368 1948527 0 0 0 0 0 0 [rt4,rt4,rt2,rt4,rt6,rt48,rt0,rt446,rt8,rt2,(164416773,1599408),rt2,rt6,rt0,rt10,rt6,rt8,rt6,rt2,rt1120,rt869,rt3,rt792,rt189,rt50] [rt5,rt5,rt5,rt5,rt5,rt5,rt127,rt127,rt574,rt574,rt334,rt77,rt77,rt77,rt334,rt77,rt77,rt77,rt334,rt77,rt870,rt190,rt190,rt189,rt50],
quote90 11937 104246347963 5689478504 137025368 1948527 0 0 0 0 0 0 [rt2,rt2,rt0,rt0,rt0,rt2,rt2,rt446,rt2,rt0,(164416773,1599408),rt3,rt0,rt0,rt4,rt0,rt0,rt1,rt1,rt1120,rt869,rt1,rt792,rt189,rt140] [rt5,rt5,rt5,rt5,rt5,rt5,rt127,rt127,rt574,rt574,rt334,rt77,rt77,rt77,rt334,rt77,rt77,rt77,rt334,rt77,rt870,rt190,rt190,rt189,rt140],
quote90 11937 108294181864 5209236285 161902900 1628133 0 0 0 0 0 0 [rt1,rt0,rt0,rt2,rt2,(192975196,1343768),rt0,(134568588,1985546),rt2,rt4,rt2,rt0,rt0,rt2,(287871119,860721),rt1,rt1,rt1,rt3,(81958565,3344049),(43172771,6469069),rt3,rt1,rt1121,rt1122] [rt276,rt276,rt276,rt276,rt276,rt276,(96354603,2823665),(96354603,2823665),(145320260,1823537),(145320260,1823537),(151199822,1750435),rt447,rt447,rt447,(151199822,1750435),rt447,rt447,rt447,rt2,rt447,rt447,rt1123,rt1123,rt1121,rt1122],
quote90 11937 104246347963 5784926364 137025368 1948527 0 0 0 0 0 0 [rt4,rt2,rt1,rt0,rt1,rt10,rt1,rt446,rt2,rt6,(164416773,1599408),rt4,rt0,rt1,rt4,rt2,rt1,rt0,rt0,rt1120,rt869,rt0,rt1,rt189,rt140] [rt5,rt5,rt5,rt5,rt5,rt5,rt127,rt127,rt574,rt574,rt8,rt77,rt77,rt77,rt8,rt77,rt77,rt77,rt10,rt77,rt870,rt190,rt190,rt189,rt140],
quote90 11937 108731234298 5019017787 164224448 1601605 0 0 0 0 0 0 [rt0,rt0,rt2,rt0,rt3,rt0,rt1,rt4,rt0,rt0,(180960543,1443340),rt1,rt3,rt1,rt2,rt2,rt2,rt3,rt4,(82603136,3317744),(43512308,6416841),rt3,(243898448,1029784),rt1124,rt1125] [rt277,rt277,rt277,rt277,rt277,rt277,(97543729,2789172),(97543729,2789172),rt4,(146463145,1806316),(152388947,1736847),rt448,rt448,rt448,(152388947,1736847),rt448,rt448,rt448,(152388947,1736847),rt448,rt448,rt1126,rt1126,rt1124,rt1125],
quote90 11937 104246347963 5874944811 140498418 1896194 0 0 0 0 0 0 [rt0,rt6,rt4,rt6,rt8,rt115,rt8,(118977669,2262559),rt2,rt0,rt4,rt6,rt0,rt6,rt0,rt10,rt0,rt6,rt0,(76015674,3615783),rt869,rt2,rt2,rt1127,rt140] [rt5,rt5,rt5,rt5,rt5,rt5,rt127,rt127,rt6,rt6,(142949849,1859255),rt575,rt575,rt575,rt4,rt575,rt575,rt575,rt4,rt575,rt870,rt1128,rt1128,rt1127,rt140],
quote90 11937 111008845332 4870853524 175845913 1485728 0 0 0 0 0 0 [rt4,rt6,rt10,rt6,rt1,rt1,rt0,rt6,rt0,rt0,(188029269,1384757),rt0,rt2,rt0,rt6,rt2,rt8,rt4,rt6,(85829802,3186064),(45281734,6161102),rt9,(245393903,1021334),(143786557,1846647),(138349355,1928577)] [rt793,rt793,rt793,rt793,rt793,rt793,(103740619,2609422),(103740619,2609422),(152419063,1736503),(152419063,1736503),(158585838,1666036),rt576,rt576,rt576,(158585838,1666036),rt576,rt576,rt576,(158585838,1666036),rt576,(74255929,3702929),(143508537,1850837),(143786628,1846646),(143786557,1846647),(138349355,1928577)],
quote90 11937 118303384487 1994033781 206033356 1243745 0 0 0 0 0 0 [rt3,rt2,rt3,rt1,rt0,rt0,rt2,(166712994,1573169),rt1,rt0,rt0,rt1,rt1,rt0,rt2,rt4,rt0,rt4,rt0,(94211257,2888586),(56237507,4935016),rt1,(249278438,999384),rt1129,rt1130] [rt91,rt91,rt91,rt91,rt91,rt91,(119502205,2252482),(119502205,2252482),(189296374,1374256),rt2,(177167206,1474777),rt577,rt577,rt577,(177167206,1474777),rt577,rt577,rt577,(177167206,1474777),rt577,(92221917,2957531),rt1131,rt1131,rt1129,rt1130],
quote90 11937 104246347963 5738634769 137025368 1948527 0 0 0 0 0 0 [rt2,rt4,rt1,rt4,rt4,rt48,rt1,rt446,rt2,rt2,rt4,rt0,rt2,rt1,rt2,rt4,rt2,rt0,rt1,rt1120,rt869,rt4,rt1,rt189,rt140] [rt5,rt5,rt5,rt5,rt5,rt5,rt127,rt127,rt4,rt574,rt334,rt77,rt77,rt77,rt334,rt77,rt77,rt77,rt334,rt77,rt870,rt190,rt190,rt189,rt140],
quote90 11937 105498340787 5671099730 157897007 1673908 0 0 0 0 0 0 [rt0,rt0,rt4,rt3,rt1,(188200495,1383338),(266592757,935535),(131650715,2029514),rt1,rt3,rt0,rt2,rt0,rt2,rt3,rt2,rt0,rt2,rt3,(80846341,3389439),(43793773,6373545),rt3,rt1,(142433221,1867040),(138190389,1930972)] [rt10,rt10,rt10,rt10,rt10,rt10,rt12,rt12,rt4,rt2,(152034068,1740902),rt578,rt578,rt578,(152034068,1740902),rt578,rt578,rt578,(152034068,1740902),rt578,(71815874,3836212),(142433291,1867039),(142433291,1867039),(142433221,1867040),(138190389,1930972)],
quote90 11937 108867894480 3070938549 164689428 1596292 0 0 0 0 0 0 [rt3,rt2,rt3,rt0,rt1,rt0,rt0,(136598281,1954962),rt2,rt0,rt2,rt3,rt2,rt3,rt1,rt0,rt1,rt0,rt2,(82732237,3312476),(48095012,5791564),rt3,rt1,rt1132,rt1133] [rt16,rt16,rt16,rt16,rt16,rt16,rt1134,rt1134,(161888601,1628296),(161888601,1628296),(155580553,1700377),rt579,rt579,rt579,(155580553,1700377),rt579,rt579,rt579,(155580553,1700377),rt579,(78869324,3480335),rt1135,rt1135,rt1132,rt1133],
quote90 11937 106249127050 2102341819 148804093 1777810 0 0 0 0 0 0 [rt3,rt3,rt1,rt3,rt332,rt2,rt3,(125027481,2146330),rt2,rt3,rt0,rt3,rt0,rt0,rt0,rt1,rt1,rt1,rt1,(78321720,3506327),(44966468,6205757),rt9,(241914149,1040997),rt1136,rt1137] [rt17,rt17,rt17,rt17,rt17,rt17,rt1138,rt1138,(151357873,1748629),(151357873,1748629),(147286440,1795152),rt580,rt580,rt580,(147286440,1795152),rt580,rt580,rt580,(147286440,1795152),rt580,(73738936,3731169),rt1139,rt1139,rt1136,rt1137],
quote90 11937 111148243673 4354192845 182628866 1429514 0 0 0 0 0 0 [rt3,rt0,rt1,rt0,rt0,rt0,rt2,(149665279,1767970),rt0,rt1,(192154983,1350565),rt3,rt2,rt1,rt1,rt2,rt2,rt0,rt0,(87713069,3113795),(51628101,5387818),rt3,(246266737,1016402),rt1140,rt1141] [rt18,rt18,rt18,rt18,rt18,rt18,rt1142,rt1142,(173781037,1502841),(173781037,1502841),(164947162,1593347),rt581,rt581,rt581,(164947162,1593347),rt581,rt581,rt581,(164947162,1593347),rt581,(84663113,3233677),rt1143,rt1143,rt1140,rt1141]]
private theorem success : checkAll pk1_14_14_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23201120767089524,41672116478026848,37028112437830368,49256783462966288,31860784479492760,45581470618067016,43788467148131208,51266828600904056⟩,⟨23201119583650392,38273935380474144,32603473919754160,44212437529519648,29000001533920416,41477029225591632,37537491949423984,46550667454036928⟩,⟨15838086927605272,30261577001755316,29284995421216344,36613607460492952,26939501922437744,34629835701580148,32707981312488044,39067984643990288⟩,⟨15838086420685200,28768618750317956,29284994914296272,35855031321437228,25250223240127136,33833818189450600,32707980805567972,38409668002756832⟩,⟨13442108876337094,27123832777325076,28062546670435596,34301539695673964,23448446080733860,32168690203625760,31594618496798048,36935748453392544⟩,⟨12471056767352816,27123832657117100,25138458991407924,32865998191796208,22311362187298980,31595410830429068,29416869699971612,35628207309204512⟩,⟨11073683337516878,24396968834834264,25138457049955664,31427911600944344,21272181007443988,29446837534595100,29087759242475992,34238101318288252⟩,⟨11073683180519774,24396968677837160,23380360178903712,30549043598183480,20422306044619628,29026014985951256,27716607503833524,33381680722484004⟩,⟨6347797103515395,23364735085810596,21622261460016712,29492809289459280,16931157182929354,27841551474540128,25646336927936668,32055787942024512⟩,⟨6347796910304579,21447333429805956,21622261266805896,28605986805607052,16931156989718538,26612211079457672,25646336734725852,31333596085254496⟩,⟨6347796733945867,21447333253447244,21622261090447184,28605986629248340,16931156813359826,26612210903098960,25646336558367140,31333595908895784⟩,⟨5837629756485657,19577864750107936,21622259013331852,27741332818757624,16815301205655402,25413602129158784,25646334481251808,30629456959810240⟩,⟨5837613714001705,19577848707623984,18991471428040204,25209210978129392,16002124315084804,24981309243782180,23790553031245372,29509806370436060⟩,⟨5837613340852005,13952317340708640,11506777526798128,19179052061966752,11936319701501864,18363955960961196,17897079890688908,22565394384121912⟩,⟨3199404568,5576553297663856,5849125286436107,11425675384695394,7409202506630328,13046438008803344,13258324593661868,18895560095834884⟩]
private theorem credit : claim92 pk1_14_14_12_0 mn introIndices startCap (flat92 52462874056641808) qs92 = true := by decide +kernel
private theorem amount : price pk1_14_14_12_0 lg 52462874056641808 ≤ 92905280347313763 := by decide +kernel
theorem cert : Cert pk1_14_14_12_0 vx1 92905280347313763 := approve _ lg mn tickets _ success 52462874056641808 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_14_14_12_0 92905280347313763 ≤ 96807693405499539 := by decide +kernel
end pk1_14_14_12_0_v
namespace pk1_14_14_8_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![271270049761,27482882366,3126718485,190130732],
vx0,
![691062999520,1323463427,7865021941,0],
![0,13319328291,0,0],
![0,0,6902674910,0],
![0,101956004431,0,1329170246],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,216906167233,5333411803,135000519],
![29776812923596,747263112229,181048645446,828061207],
![16196243016669,0,0,0],
![0,206004627965,0,0],
![19440317886581,124703329141,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1886732024975,111149038616,21550214750,395587082]
  | some i => match i.val with
    | 1 => ![339162329143,51041108254,8669967033,546763207]
    | 3 => ![738601132801,59411246451,13243075997,259539130]
    | 4 => ![598187407801,55423529064,11628541607,308508556]
    | 5 => vx14
    | 7 => vx14
    | 9 => ![1443199267499,104409879366,19104550577,524061112]
    | 10 => vx14
    | 12 => ![1461009991999,104514912312,19378493780,517010710]
    | 13 => ![1415604036873,104247132984,16578821732,534984794]
    | 15 => ![1580584455873,105812491799,20525432696,476441484]
    | 16 => ![2128523161974,116790530960,24311945005,353972167]
    | 17 => vx14
    | 18 => ![1481131914873,104663853160,18741862940,509391242]
    | 23 => ![1701400406873,107627852792,19433361320,441215106]
    | 24 => ![1537289548873,105312358520,17558891960,490785614]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt4,rt0,rt283,rt284,rt285,(150632876,1756913),(74386576,3695793),rt1,rt0,(138238780,1930243),rt3,rt0,rt1,(221639058,1155564),rt0,rt0,rt0,(237330306,1066899),(63101908,4384015),(33239771,8441152),rt3,rt847,rt218,rt50] [rt11,rt11,rt11,rt11,rt11,rt11,rt1104,rt1104,(111885618,2414087),(111885618,2414087),rt789,rt188,rt188,rt188,rt789,rt188,rt188,rt188,rt789,rt188,rt188,rt206,rt206,rt218,rt50],
quote90 11937 59410463919 8080643165 246693760 1013989 200652611 1280141 152603536 1734395 117195308 2296802 [rt0,(217693885,1177856),rt1,(204500312,1252408),(184890698,1410768),(136333515,1958952),(207796737,1233781),(102615643,2642054),rt1,rt2,rt2,rt0,rt0,rt0,rt1,rt3,rt2,rt1,rt0,(73862164,3724438),(40854511,6842634),rt3,(237484632,1066026),(139152178,1916479),(137589486,1940027)] [rt274,rt274,rt274,rt274,rt274,rt274,rt1105,rt1105,(137516957,1941119),(137516957,1941119),(108564552,2493322),rt582,rt582,rt582,(108564552,2493322),rt582,rt582,rt582,(108564552,2493322),rt582,(66995881,4121424),(139152249,1916478),(139152249,1916478),(139152178,1916479),(137589486,1940027)],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [rt1,rt0,rt4,rt0,rt4,rt286,rt2,(92649382,2942716),rt3,rt0,(153489164,1724275),rt1,rt0,rt0,rt0,rt1,rt4,rt0,rt0,(70063260,3931944),(38177716,7332633),rt3,(235723962,1075975),rt1116,rt1117] [rt13,rt13,rt13,rt13,rt13,rt13,rt1106,rt1106,(128506823,2079485),(128506823,2079485),(101451384,2675825),rt583,rt583,rt583,(101451384,2675825),rt583,rt583,rt583,(101451384,2675825),rt583,(62606300,4418927),rt1119,rt1119,rt1116,rt1117],
quote90 11937 104246347963 5460985490 137025368 1948527 0 0 0 0 0 0 [rt3,rt4,rt4,rt4,rt4,rt2,rt0,rt6,rt0,rt0,(175584587,1487893),rt0,rt6,rt0,rt4,rt8,rt4,rt6,rt2,rt1144,rt871,rt3,rt792,rt189,rt140] [rt5,rt5,rt5,rt5,rt5,rt5,rt187,rt187,rt2,rt872,rt231,rt78,rt78,rt78,rt231,rt78,rt78,rt78,rt231,rt78,rt873,rt190,rt190,rt189,rt140],
quote90 11937 104246347963 5689478504 137025368 1948527 0 0 0 0 0 0 [rt2,rt1,rt1,rt0,rt2,rt48,rt4,rt557,rt2,rt1,rt4,rt0,rt0,rt3,rt1,rt1,rt0,rt2,rt0,rt1144,rt871,rt3,rt792,rt189,rt140] [rt5,rt5,rt5,rt5,rt5,rt5,rt187,rt187,rt872,rt872,rt231,rt78,rt78,rt78,rt231,rt78,rt78,rt78,rt231,rt78,rt873,rt190,rt190,rt189,rt140],
quote90 11937 104409087165 5350913620 161902900 1628133 0 0 0 0 0 0 [rt1,rt0,rt1,rt0,rt0,(192975196,1343768),rt0,(137230004,1945443),rt0,rt1,rt0,rt9,rt1,rt3,rt3,rt1,(243414211,1032521),rt1,(327424423,721654),(87056344,3136555),(45858095,6079891),rt9,rt1,rt1121,rt1122] [rt276,rt276,rt276,rt276,rt276,rt276,(86852548,3144326),(86852548,3144326),(154359105,1714334),(154359105,1714334),(121860805,2207168),rt449,rt449,rt449,(121860805,2207168),rt449,rt449,rt449,(121860805,2207168),rt449,rt449,rt1123,rt1123,rt1121,rt1122],
quote90 11937 104246347963 5784926364 137025368 1948527 0 0 0 0 0 0 [rt2,rt0,rt1,rt2,rt0,rt2,rt2,rt557,rt4,rt6,(175584587,1487893),rt2,rt2,rt2,rt1,rt1,rt0,rt2,rt0,rt1144,rt871,rt4,rt792,rt189,rt140] [rt5,rt5,rt5,rt5,rt5,rt5,rt187,rt187,rt872,rt872,rt8,rt78,rt78,rt78,rt231,rt78,rt78,rt78,rt6,rt78,rt873,rt190,rt190,rt189,rt140],
quote90 11937 104514122775 5179284137 164224448 1601605 0 0 0 0 0 0 [rt0,rt0,rt0,rt0,rt1,rt0,rt1,(138921008,1919963),rt0,rt0,(192128357,1350786),rt2,rt1,rt2,rt0,rt0,rt4,rt3,rt1,(87700915,3114216),(46197632,6035764),rt3,rt1,rt1124,rt1125] [rt277,rt277,rt277,rt277,rt277,rt277,(87754813,3112348),(87754813,3112348),(155501990,1701275),(155501990,1701275),(122763071,2189834),rt450,rt450,rt450,(122763071,2189834),rt450,rt450,rt450,(122763071,2189834),rt450,rt450,rt1126,rt1126,rt1124,rt1125],
quote90 11937 104246347963 5874944811 140498418 1896194 0 0 0 0 0 0 [rt2,rt2,rt6,rt10,rt0,rt115,rt2,(121639085,2211428),rt10,rt2,rt6,rt8,rt2,rt2,rt0,rt6,rt2,rt0,rt0,(81113452,3378538),rt871,rt0,rt0,rt1127,rt140] [rt5,rt5,rt5,rt5,rt5,rt5,rt1108,rt1108,rt6,rt8,rt231,rt584,rt584,rt584,rt231,rt584,rt584,rt584,rt231,rt584,rt873,rt1128,rt1128,rt1127,rt140],
quote90 11937 105811531901 5071139328 173944274 1501488 0 0 0 0 0 0 [rt8,rt8,rt6,rt6,rt0,rt0,rt0,(146000881,1813281),rt1,rt1,rt4,rt3,rt6,rt0,rt6,rt0,rt8,rt2,rt10,(90399596,3020687),(48477151,5746170),rt9,(245149199,1022717),(143643174,1848808),(138403851,1927755)] [rt34,rt34,rt34,rt34,rt34,rt34,rt1109,rt1109,(163174887,1613598),(163174887,1613598),(128820539,2073457),rt585,rt585,rt585,(128820539,2073457),rt585,rt585,rt585,(128820539,2073457),rt585,(79495981,3450590),(143643245,1848807),(143643245,1848807),(143643174,1848808),(138403851,1927755)],
quote90 11937 116789733939 2084315976 206033356 1243745 0 0 0 0 0 0 [rt1,rt2,rt3,rt1,rt0,rt1,rt4,(169374410,1542758),rt1,rt4,rt2,rt0,rt2,rt2,rt2,rt0,rt0,rt0,rt0,(99309035,2737967),(58922831,4702985),rt9,(249278438,999384),rt1129,rt1130] [rt91,rt91,rt91,rt91,rt91,rt91,rt1110,rt1110,(198335219,1299346),(198335219,1299346),(156578321,1688976),rt586,rt586,rt586,(156578321,1688976),rt586,rt586,rt586,(156578321,1688976),rt586,(96625486,2815807),rt1131,rt1131,rt1129,rt1130],
quote90 11937 104246347963 5738634769 137025368 1948527 0 0 0 0 0 0 [rt2,rt4,rt4,rt10,rt4,rt48,rt0,rt557,rt6,rt1,rt6,rt2,rt1,rt0,rt0,rt8,rt0,rt2,rt0,rt1144,rt871,rt1,rt792,rt189,rt140] [rt5,rt5,rt5,rt5,rt5,rt5,rt187,rt187,rt8,rt6,rt231,rt78,rt78,rt78,rt231,rt78,rt78,rt78,rt231,rt78,rt873,rt190,rt190,rt189,rt140],
quote90 11937 104663059999 5698830913 158829272 1663255 0 0 0 0 0 0 [rt1,rt2,rt1,rt3,rt2,rt0,rt3,(134991188,1979179),rt1,rt3,rt2,rt3,rt0,rt3,rt1,rt0,rt2,rt1,rt4,(86202960,3170835),(46581227,5985910),rt3,(243204194,1033707),(142503513,1865981),(138201300,1930808)] [rt794,rt794,rt794,rt794,rt794,rt794,(88774158,3077020),(88774158,3077020),(156793177,1686521),(156793177,1686521),(123782415,2170250),rt587,rt587,rt587,(123782415,2170250),rt587,rt587,rt587,(123782415,2170250),rt587,(76386922,3598162),(142503584,1865979),(142503584,1865979),(142503513,1865981),(138201300,1930808)],
quote90 11937 107627056160 3139329724 164689428 1596292 0 0 0 0 0 0 [rt3,rt1,rt3,rt0,rt1,rt0,rt2,(139259697,1914859),rt3,rt3,(192411180,1348442),rt2,rt0,rt0,rt2,rt1,rt1,rt2,rt1,(87830015,3109742),(50780336,5479474),rt3,rt1,rt1132,rt1133] [rt16,rt16,rt16,rt16,rt16,rt16,rt1111,rt1111,(170927447,1526490),(170927447,1526490),(134940898,1979936),rt588,rt588,rt588,(134940898,1979936),rt588,rt588,rt588,(134940898,1979936),rt588,(83272893,3290411),rt1135,rt1135,rt1132,rt1133],
quote90 11937 105311564238 2163425147 148804093 1777810 0 0 0 0 0 0 [rt9,rt3,rt9,(266043754,937465),rt332,rt2,rt3,(127688897,2095199),rt3,rt0,rt2,rt4,rt0,rt3,rt0,rt3,rt1,rt2,rt1,(83419499,3284428),(47651792,5846775),rt1,(241914149,1040997),rt1136,rt1137] [rt17,rt17,rt17,rt17,rt17,rt17,rt1112,rt1112,(160396719,1645344),(160396719,1645344),(126627278,2115595),rt589,rt589,rt589,(126627278,2115595),rt589,rt589,rt589,(126627278,2115595),rt589,(78142505,3514833),rt1139,rt1139,rt1136,rt1137],
quote90 11937 111148243673 4354192845 182628866 1429514 0 0 0 0 0 0 [rt3,rt2,rt1,rt1,rt1,rt2,rt2,(152326695,1737558),rt1,rt3,(203322797,1259062),rt0,rt0,rt1,rt3,rt3,rt1,rt0,rt2,(92810847,2937120),(54313425,5114819),rt3,(246266737,1016402),rt1140,rt1141] [rt18,rt18,rt18,rt18,rt18,rt18,rt1113,rt1113,rt0,(182819883,1427930),(144329536,1838465),rt590,rt590,rt590,(144329536,1838465),rt590,rt590,rt590,(144329536,1838465),rt590,(89066682,3066882),rt1143,rt1143,rt1140,rt1141]]
private theorem success : checkAll pk1_14_14_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23201113364952200,41672109075889528,37028105035693040,49256776060828968,31860777077355440,45581463215929696,43788459745993880,51266821198766736⟩,⟨23201113118874112,38273928915697872,32603467454977884,44212431064743368,28999995069144136,41477022760815352,37537485484647720,46550660989260640⟩,⟨15838080462830710,30261570536980752,29284988956441780,36613600995718376,26939495457663180,34629829236805584,32707974847713480,39067978179215728⟩,⟨15838077075804558,28768609405437312,29284985569415628,35855021976556584,25250213895246492,33833808844569956,32707971460687328,38409658657876184⟩,⟨13442097911435512,27123821812423496,28062535705534020,34301528730772392,23448435115832280,32168679238724180,31594607531896472,36935737488490976⟩,⟨12471045793495390,27123821683259760,25138448017550580,32865987217938876,22311351213441640,31595399856571732,29416858726114292,35628196335347168⟩,⟨11073670765109742,24396956262427148,25138444477548532,31427899028537216,21272168435036888,29446824962187980,29087746670068880,34238088745881124⟩,⟨11073670622443082,24396956119760488,23380347620827024,30549031040106796,20422293486542960,29026002427874584,27716594945756876,33381668164407328⟩,⟨6347784563226930,23364722545522136,21622248919728236,29492796749170816,16931144642640888,27841538934251668,25646324387648220,32055775401736032⟩,⟨6347784322175974,21447320841677352,21622248678677280,28605974217478444,16931144401589932,26612198491329072,25646324146597264,31333583497125892⟩,⟨6347784057059918,21447320576561296,21622248413561224,28605973952362388,16931144136473876,26612198226213016,25646323881481208,31333583232009836⟩,⟨5837615439765403,19577850433387680,21622244696611588,27741318502037372,16815286888935150,25413587812438536,25646320164531572,30629442643089988⟩,⟨5837613468327067,19577848461949344,18991471182365552,25209210732454800,16002124069410166,24981308998107548,23790552785570748,29509806124761420⟩,⟨5837613095179303,12736531696806350,13729927723602394,19179051816294064,11936319455829162,18363955715288496,17897079645016210,22565394138449216⟩,⟨2953732292,5576553051991580,5849125040763831,11425675139023118,7409202260958052,13046437763131068,13258324347989592,18895559850162608⟩]
private theorem credit : claim92 pk1_14_14_8_0 mn introIndices startCap (flat92 52462870424875504) qs92 = true := by decide +kernel
private theorem amount : price pk1_14_14_8_0 lg 52462870424875504 ≤ 93536306147063340 := by decide +kernel
theorem cert : Cert pk1_14_14_8_0 vx1 93536306147063340 := approve _ lg mn tickets _ success 52462870424875504 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_14_14_8_0 93536306147063340 ≤ 97438719205249116 := by decide +kernel
end pk1_14_14_8_0_v
namespace pk1_14_2_2_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![356018980813,100238645344,168079012,587947141],
vx0,
![1359625491238,0,25681312898,0],
![1249854062849,0,0,0],
![0,122205742746,0,567846508],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,190021972198,0],
![66823187238901,910759437187,0,1143830563],
![0,305755089804,0,0],
vx0,
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1219883086900,96251993362,18379831410,466974259]
  | some i => match i.val with
    | 1 => ![339162335893,51041126173,8669967155,546762936]
    | 3 => ![693581342800,59423138920,14009949175,259446018]
    | 4 => ![554279377459,53828834459,11911107565,328445965]
    | 5 => ![1073148344228,92916292424,16168998046,534984794]
    | 7 => ![1082221329199,92916292424,16168998046,534984794]
    | 9 => ![1093891435350,93307230703,16875199217,524153316]
    | 10 => ![1073148344228,92916292424,16168998046,534984794]
    | 12 => ![1098120891199,93386743380,16545254962,521944870]
    | 13 => ![1152087192199,92916292424,16578821642,534984794]
    | 15 => ![1325810487834,96675878574,18616333707,515897724]
    | 16 => ![1834329237199,103032280748,21665203228,429433039]
    | 17 => ![1108724527199,93155995470,16360710162,528340588]
    | 18 => ![1266256708802,93066703400,16289288052,530816034]
    | 23 => ![1216805411199,96176609410,18333458392,468317920]
    | 24 => ![1075666970199,92401275400,15757091420,549260394]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(176924507,1476789),rt826,rt884,rt827,rt828,rt829,(112678790,2395164),(55643818,4987424),rt1,rt2,rt895,rt1,rt0,rt0,rt2,rt3,rt0,rt0,rt2,rt896,rt897,rt3,rt527,rt106,rt107] [rt52,rt52,rt52,rt52,rt52,rt52,rt617,rt617,rt909,rt909,rt235,rt49,rt49,rt49,rt235,rt49,rt49,rt49,rt235,rt49,rt49,rt134,rt134,rt106,rt107],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt2,rt1,rt0,rt1,rt830,rt831,(179428568,1456036),(88606671,3082825),rt0,rt1,rt0,rt0,rt0,rt0,rt1,rt1,rt1,rt1,rt4,(94201370,2888929),(74482378,3690560),rt1,rt3,rt1009,rt1010] [rt53,rt53,rt53,rt53,rt53,rt53,rt620,rt620,(224919045,1137030),(224919045,1137030),rt621,rt145,rt145,rt145,rt621,rt145,rt145,rt145,rt621,rt145,rt145,rt1011,rt1011,rt1009,rt1010],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [rt1,rt0,(237007164,1068724),rt2,rt2,rt832,rt2,(75650858,3633099),rt1,rt0,(195550274,1322427),rt1,rt1,rt0,rt2,rt3,rt0,rt0,rt4,(89262919,3060081),(71826785,3835616),rt3,(248591759,1003264),rt1012,rt1013] [rt54,rt54,rt54,rt54,rt54,rt54,rt624,rt624,(213127800,1203658),rt1,rt625,rt146,rt146,rt146,rt625,rt146,rt146,rt146,rt625,rt146,rt146,rt1014,rt1014,rt1012,rt1013],
quote90 11937 92915508260 5863351781 130871747 2041251 0 0 0 0 0 0 [rt2,rt2,rt8,rt6,rt10,rt2,rt4,rt785,rt8,rt1,rt1,rt0,rt10,rt0,rt8,rt8,rt2,rt4,rt6,(98866753,2750796),(76991132,3569483),rt1,rt1,rt795,rt1145] [rt5,rt5,rt5,rt5,rt5,rt5,rt435,rt435,rt1,rt0,rt4,rt191,rt191,rt191,(170796196,1527578),rt191,rt191,rt191,rt0,rt191,rt191,rt796,rt796,rt795,rt1145],
quote90 11937 92915508260 6068072839 131978186 2024579 0 0 0 0 0 0 [rt0,rt4,rt4,rt1,rt2,rt282,rt2,rt785,rt1,rt0,rt0,rt9,rt2,rt3,rt2,rt0,rt0,rt1,rt0,(98866753,2750796),(77164092,3561274),rt3,rt1,rt795,(144339932,1838309)] [rt5,rt5,rt5,rt5,rt5,rt5,rt626,rt626,rt0,(236058303,1074086),rt627,rt147,rt147,rt147,rt627,rt147,rt147,rt147,rt627,rt147,rt147,rt796,rt796,rt795,(144339932,1838309)],
quote90 11937 93306282345 5755798421 133401391 2003134 0 0 0 0 0 0 [rt3,rt1,rt1,rt0,rt0,rt0,rt1,(105205365,2573466),rt0,rt3,rt1,rt3,rt0,rt3,rt0,rt0,rt3,rt2,rt3,(100528402,2702597),(77386570,3550714),rt3,rt3,(148719633,1778776),(144363700,1837951)] [rt797,rt797,rt797,rt797,rt797,rt797,(61317363,4513557),(61317363,4513557),rt1,rt0,(171673430,1520307),rt451,rt451,rt451,(171673430,1520307),rt451,rt451,rt451,(171673430,1520307),rt451,rt451,(148719704,1778775),(148719704,1778775),(148719633,1778776),(144363700,1837951)],
quote90 11937 92915508260 6153590495 130871747 2041251 0 0 0 0 0 0 [rt10,rt2,rt1,rt0,rt2,rt6,rt1,rt785,rt0,rt6,rt0,rt8,rt2,rt1,rt4,rt0,rt0,rt4,rt1,(98866753,2750796),(76991132,3569483),rt3,rt3,rt795,rt1145] [rt5,rt5,rt5,rt5,rt5,rt5,rt435,rt435,rt0,rt2,rt0,rt191,rt191,rt191,rt0,rt191,rt191,rt191,rt2,rt191,rt191,rt796,rt796,rt795,rt1145],
quote90 11937 93385957731 5602196923 133917164 1995362 0 0 0 0 0 0 [rt2,rt0,rt2,rt1,rt0,(167123718,1568476),rt4,(103168672,2626013),rt1,rt1,(218529066,1173137),rt0,rt1,rt0,rt2,rt0,rt0,rt3,rt2,(99752062,2725116),(77467196,3546887),rt1,rt1,(148508806,1781185),(144372314,1837821)] [rt45,rt45,rt45,rt45,rt45,rt45,(61496224,4499408),(61496224,4499408),rt2,rt0,(171852291,1518825),rt452,rt452,rt452,(171852291,1518825),rt452,rt452,rt452,(171852291,1518825),rt452,rt452,(148508877,1781184),(148508877,1781184),(148508806,1781185),(144372314,1837821)],
quote90 11937 92915508260 6234243602 140498418 1896194 0 0 0 0 0 0 [rt4,rt6,rt4,rt4,rt8,rt115,rt8,(103375878,2620002),rt4,rt1,rt4,rt4,rt1,rt6,rt1,rt6,rt2,rt1,rt0,(99831044,2722825),(78495987,3498055),rt0,rt0,(148530254,1780940),(144482225,1836165)] [rt5,rt5,rt5,rt5,rt5,rt5,rt630,rt630,rt4,rt6,rt4,rt148,rt148,rt148,rt6,rt148,rt148,rt148,rt8,rt148,rt148,(148530325,1780939),(148530325,1780939),(148530254,1780940),(144482225,1836165)],
quote90 11937 96675090540 5423224984 157765465 1675411 0 0 0 0 0 0 [rt8,rt4,rt4,rt4,rt0,rt2,rt0,(115953110,2320668),rt2,rt1,rt0,rt0,rt2,rt1,rt4,rt2,rt6,rt8,rt4,(104625189,2587308),(81807781,3350203),rt3,rt3,(149832179,1766063),(144836040,1830833)] [rt65,rt65,rt65,rt65,rt65,rt65,rt1083,rt1083,rt1,rt4,rt4,rt453,rt453,rt453,rt0,rt453,rt453,rt453,rt0,rt453,rt453,rt2,(149832250,1766062),(149832179,1766063),(144836040,1830833)],
quote90 11937 103031494985 2904930759 183603345 1421438 0 0 0 0 0 0 [rt9,rt1,rt3,rt3,rt3,rt4,rt3,(134773295,1982462),rt3,rt2,(244920555,1024009),rt2,rt0,rt1,rt2,rt3,rt0,rt0,rt0,(111799001,2416154),(91501975,2982482),rt1,rt3,(151780338,1743802),(145871720,1815227)] [rt93,rt93,rt93,rt93,rt93,rt93,(92630808,2943360),(92630808,2943360),rt1,rt1,(202986875,1260960),rt454,rt454,rt454,(202986875,1260960),rt454,rt454,rt454,(202986875,1260960),rt454,rt454,(151780409,1743801),(151780409,1743801),(151780338,1743802),(145871720,1815227)],
quote90 11937 93155213694 6104213960 135210282 1975877 0 0 0 0 0 0 [rt0,rt2,rt0,rt10,rt10,rt4,rt2,(102029508,2659056),rt2,rt4,rt4,rt0,rt1,rt2,rt4,rt6,rt1,rt2,rt0,(99317840,2737712),(77669338,3537292),rt2,(253251891,982441),(148390886,1782532),(144393910,1837495)] [rt70,rt70,rt70,rt70,rt70,rt70,rt1088,rt1088,rt8,rt8,rt2,rt455,rt455,rt455,rt2,rt455,rt455,rt455,(172300720,1515109),rt455,rt455,(148390957,1782531),(148390957,1782531),(148390886,1782532),(144393910,1837495)],
quote90 11937 93065911244 6083854316 138044737 1933167 0 0 0 0 0 0 [rt1,rt1,rt0,(246807331,1013347),rt2,(164538194,1598020),(205717034,1245533),(101588629,2671844),rt3,rt9,rt0,rt1,rt0,rt3,rt3,rt3,rt2,rt2,rt2,(99149787,2742586),(80672472,3396534),rt9,rt3,(148345249,1783054),(144714749,1832661)] [rt798,rt798,rt798,rt798,rt798,rt798,(68606769,4021095),(68606769,4021095),(236734086,1070268),(236734086,1070268),(178962836,1459896),rt456,rt456,rt456,(178962836,1459896),rt456,rt456,rt456,(178962836,1459896),rt456,rt456,(148345319,1783053),(148345319,1783053),(148345249,1783054),(144714749,1832661)],
quote90 11937 96175826468 3770486125 148390884 1782532 0 0 0 0 0 0 [rt1,rt0,rt1,rt3,rt3,rt0,(231269170,1101148),(114206968,2358704),rt3,rt2,rt1,rt2,rt1,rt0,rt4,rt3,rt2,rt2,rt0,(103959601,2603187),(79729750,3439494),rt9,rt1,(149651428,1768128),(144614034,1834179)] [rt35,rt35,rt35,rt35,rt35,rt35,rt1094,rt1094,(248218192,1005375),(248218192,1005375),(176871512,1477228),rt457,rt457,rt457,(176871512,1477228),rt457,rt457,rt457,(176871512,1477228),rt457,rt457,(149651499,1768127),(149651499,1768127),(149651428,1768128),(144614034,1834179)],
quote90 11937 92400483578 3004597343 131178877 2036624 0 0 0 0 0 0 [rt3,rt0,(308962517,786565),rt1,rt1,(159162478,1659447),(199064584,1293301),(98303469,2767135),rt3,rt0,rt2,rt1,rt2,rt0,rt2,rt3,rt2,rt1,rt2,(97897561,2778909),(77039143,3567204),rt3,rt1,(148005187,1786939),(144326583,1838510)] [rt41,rt41,rt41,rt41,rt41,rt41,(60546636,4574528),(60546636,4574528),rt910,rt910,(170902703,1526695),rt458,rt458,rt458,(170902703,1526695),rt458,rt458,rt458,(170902703,1526695),rt458,rt458,(148005258,1786939),(148005258,1786939),(148005187,1786939),(144326583,1838510)],
quote90 11937 96251200303 4233839110 148766228 1778243 0 0 0 0 0 0 [rt1,rt0,rt3,rt6,rt2,(185654800,1404436),rt2,(114493222,2351875),rt2,rt1,rt1,rt0,rt1,rt1,rt4,rt1,rt0,rt4,rt1,(104068714,2600584),(79788424,3436709),rt9,(255453769,974699),(149681059,1767790),(144620302,1834084)] [rt29,rt29,rt29,rt29,rt29,rt29,rt1102,rt1102,(248478715,1003903),rt0,(177001674,1476149),rt459,rt459,rt459,(177001674,1476149),rt459,rt459,rt459,(177001674,1476149),rt459,rt459,(149681130,1767789),(149681130,1767789),(149681059,1767790),(144620302,1834084)]]
private theorem success : checkAll pk1_14_2_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨15541503716919626,34012499427856952,29368495387660464,41597166412796384,24201167429322864,37921853567897120,36128850097961312,43607211550734160⟩,⟨15541502462294866,30614318259118624,24943856798398636,36552820408164128,21340384412564888,33817412104236100,29877874828068468,38891050332681392⟩,⟨15541502303720340,23124021211135948,21625378638846292,28953990678122892,19330105177896744,26970218919210096,25048364530117992,31408367861620240⟩,⟨11210357288327934,22339163507969204,21625378155920812,28195414563061768,18926053299214588,26179399645517096,25048364047192512,30750051244381368⟩,⟨9013088435894838,20923560161696472,20678556304702972,26774590809205496,17382712564170622,24814597525583836,24067777424487296,29303906833977408⟩,⟨9013088263329178,20923559989130812,18345462558375688,25604384507138032,16431618740664532,24372434016212792,22232434538780732,28087674311938144⟩,⟨6688216223264338,18707036718063864,18345462052424292,24253508391887812,15521997119430662,22572533720029212,21933436188182796,26786905163566448⟩,⟨6688215678089082,18707036172888608,16888305778604042,23560198887484560,14785848166241546,22250408424690176,20778364094346064,26035115746243668⟩,⟨1788365069142875,17631672561367198,15431148559178144,22703015382306584,11539275615947178,21276039417487072,18973285309348408,24886435126089112⟩,⟨1788364905454307,15846510990104054,15431148395489576,21883649942772556,11539275452258610,20178939107146120,18973285145659840,24220164560514264⟩,⟨1788364599678767,15846510684328514,15431148089714036,21883649636997016,11539275146483070,20178938801370580,18973284839884300,24220164254738724⟩,⟨1788362796755983,14105976509020524,15431146286791252,21084766690124912,11539273343560286,19109264355461724,18973283036961516,23570548809976824⟩,⟨1788361217832479,14105974930097020,13157347459528538,19921633414350676,10816982094503130,18738648861987020,17395247814105020,22611787495477336⟩,⟨1788360803570629,9062893539437006,8609752548588263,13916475666056574,7205533329573019,12922371821962774,12302265686636752,16656846790315722⟩,⟨2954334008,4824752653357926,3816176989421029,8640926688444947,4790485333704277,9666992637747844,8606659368791299,13483166672834864⟩]
private theorem credit : claim92 pk1_14_2_2_0 mn introIndices startCap (flat92 44803263520355328) qs92 = true := by decide +kernel
private theorem amount : price pk1_14_2_2_0 lg 44803263520355328 ≤ 89729073137885013 := by decide +kernel
theorem cert : Cert pk1_14_2_2_0 vx1 89729073137885013 := approve _ lg mn tickets _ success 44803263520355328 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_14_2_2_0 89729073137885013 ≤ 93430581266247009 := by decide +kernel
end pk1_14_2_2_0_v
namespace pk1_18_18_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![663466399793,105849254090,2831708580,401350826],
![0,0,35911861925,0],
![2728554963894,0,0,347064821],
vx0,
![2274098733700,142292516440,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,932655553,2499706520],
![7639856578257,573080937884,128199740799,0],
![0,19838015934,30962751827,0],
![30506618134902,597898190734,0,0],
vx15] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1886732041101,111149146762,21550214506,395586814]
  | some i => match i.val with
    | 1 => ![339162338805,51041100438,8669967101,546762948]
    | 3 => ![738978220801,59395480719,13236652599,259662526]
    | 4 => ![598187407801,55423529064,11628541544,303476398]
    | 5 => ![1415603865936,104247189802,16169001762,534984794]
    | 7 => ![1415604036873,104247189802,16169001788,534984794]
    | 9 => ![1464553860384,113634233458,16728106767,515607892]
    | 10 => ![1415604036873,104247189802,16169001762,534984794]
    | 12 => ![1489031286174,115557309592,17007687210,506774108]
    | 13 => ![1415604036873,104247189802,16578821642,534984794]
    | 15 => ![1580584564404,123228190990,20525432808,476441484]
    | 16 => ![2242136251873,132497514736,23545483331,359572024]
    | 17 => ![1415604036873,104247189802,16169001792,534984794]
    | 18 => ![1506177476214,109985092918,17203530808,501093238]
    | 23 => ![1701400406873,124193579752,19433361321,441215106]
    | 24 => ![1537289548873,120408464464,17558891961,490785614]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt4,rt351,rt4,rt283,rt284,rt285,rt2,rt728,rt2,rt1,rt2,rt3,rt4,rt3,rt9,rt2,rt0,rt2,rt0,(112158744,2407571),(122910868,2186995),(257923561,966015),rt593,rt233,rt141] [rt11,rt11,rt11,rt11,rt11,rt11,rt157,rt157,rt1,rt1,rt1,rt39,rt39,rt39,(207258985,1236820),rt39,rt39,rt39,rt1,rt39,(98780641,2753294),rt40,rt40,rt233,rt141],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt2,rt834,rt2,rt864,rt0,rt493,rt1,rt540,rt4,rt0,rt0,rt2,rt3,rt2,rt2,rt1,rt0,rt1,rt0,(122903886,2187129),(130532796,2046359),(265243783,940278),rt1146,rt460,rt461] [rt32,rt32,rt32,rt32,rt32,rt32,rt158,rt158,rt3,rt1,rt874,rt192,rt192,rt192,rt874,rt192,rt192,rt192,rt874,rt192,rt192,rt1147,rt1148,rt460,rt461],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [rt355,rt0,rt0,rt2,rt494,rt286,rt0,(207525418,1235314),rt1,rt0,rt3,rt2,rt0,rt0,rt0,rt2,rt2,rt0,rt0,(119120095,2259823),(127848813,2092126),(262666043,949341),(162237005,1624315),rt799,rt800] [rt13,rt13,rt13,rt13,rt13,rt13,rt1149,rt1149,rt3,rt1,rt1,rt193,rt193,rt193,rt1150,rt193,rt193,rt193,rt1150,rt193,rt193,(114861553,2343087),(115048307,2338631),rt799,rt800],
quote90 11937 104246347963 5460985490 137025368 1948527 0 0 0 0 0 0 [rt3,rt6,rt4,rt2,rt4,rt2,rt0,rt10,rt2,rt4,rt8,rt2,rt4,rt0,rt2,rt4,rt4,rt6,rt6,rt462,rt316,rt3,rt229,rt71,rt141] [rt5,rt5,rt5,rt5,rt5,rt5,rt128,rt128,rt6,rt6,rt0,rt20,rt20,rt20,rt0,rt20,rt20,rt20,rt2,rt20,rt20,rt40,rt208,rt71,rt141],
quote90 11937 104246347963 5689478504 137025368 1948527 0 0 0 0 0 0 [rt0,rt1,rt0,rt0,rt0,rt2,(237508834,1065890),rt2,rt1,rt0,rt1,rt9,rt0,rt3,rt0,rt4,rt2,rt0,rt0,rt462,rt316,(269537157,925183),rt229,rt71,rt79] [rt5,rt5,rt5,rt5,rt5,rt5,rt128,rt128,rt3,rt3,rt801,rt20,rt20,rt20,rt1,rt20,rt20,rt20,rt1,rt20,rt20,rt40,rt208,rt71,rt79],
quote90 11937 113633410954 5014531186 141763546 1877131 0 0 0 0 0 0 [rt3,rt0,rt1,rt0,rt0,rt863,rt1,rt0,rt2,rt3,rt2,rt1,rt0,rt9,rt3,rt1,rt3,rt2,rt1,(130521547,2046528),(135936286,1964937),(270433381,922031),(167034541,1569495),rt1151,rt1152] [rt67,rt67,rt67,rt67,rt67,rt67,rt1153,rt1153,rt0,rt1,rt802,rt194,rt194,rt194,rt802,rt194,rt194,rt194,rt802,rt194,rt194,(116345123,2313136),(118450419,2272689),rt1151,rt1152],
quote90 11937 104246347963 5784926364 137025368 1948527 0 0 0 0 0 0 [rt4,rt1,rt0,rt4,rt2,rt10,rt2,rt4,rt0,rt6,rt1,rt6,rt4,rt2,rt0,rt1,rt0,rt0,rt0,rt462,rt316,rt2,rt229,rt71,rt79] [rt5,rt5,rt5,rt5,rt5,rt5,rt128,rt128,rt0,rt1,rt1,rt20,rt20,rt20,rt1,rt20,rt20,rt20,rt801,rt20,rt20,rt40,rt208,rt71,rt79],
quote90 11937 115556502251 4759631530 144132871 1841429 0 0 0 0 0 0 [rt2,rt4,rt1,rt1,rt2,rt2,rt0,rt2,rt2,rt1,rt3,rt1,rt3,rt1,rt0,rt0,rt2,rt1,rt2,(131179383,2036616),(136402914,1957906),rt3,(167311347,1566332),rt1154,rt1155] [rt68,rt68,rt68,rt68,rt68,rt68,rt1156,rt1156,rt0,rt0,rt803,rt195,rt195,rt195,rt803,rt195,rt195,rt195,rt803,rt195,rt195,(116953640,2301445),(118646712,2268918),rt1154,rt1155],
quote90 11937 104246347963 5874944811 140498418 1896194 0 0 0 0 0 0 [rt0,rt6,rt8,rt6,rt2,rt115,rt12,rt8,rt10,rt0,rt10,rt2,rt1,rt4,rt0,rt4,rt4,rt1,rt2,(130170288,2051821),rt316,rt0,rt229,rt71,rt79] [rt5,rt5,rt5,rt5,rt5,rt5,rt128,rt128,rt0,rt1,rt4,rt20,rt20,rt20,rt0,rt20,rt20,rt20,rt2,rt20,rt20,rt40,rt208,rt71,rt79],
quote90 11937 123227388794 4399994717 173944274 1501488 0 0 0 0 0 0 [rt2,rt6,rt2,rt10,rt0,rt0,rt4,rt6,rt1,rt0,rt2,rt1,rt10,rt1,rt2,rt2,rt4,rt4,rt6,(139456432,1911895),(138148247,1931607),(272557784,914562),(168346689,1554501),rt804,rt805] [rt34,rt34,rt34,rt34,rt34,rt34,rt1157,rt1157,rt6,rt6,rt2,rt196,rt196,rt196,rt1,rt196,rt196,rt196,rt2,rt196,rt196,rt806,rt806,rt804,rt805],
quote90 11937 132496626624 1147473086 199537918 1289379 0 0 0 0 0 0 [rt1,rt2,rt3,rt1,rt0,rt0,rt4,rt3,rt4,rt0,rt3,rt2,rt1,rt2,rt2,rt0,rt0,rt0,rt0,(146562432,1804820),(150759804,1755463),(284670124,871976),(175827937,1485877),rt807,rt808] [rt94,rt94,rt94,rt94,rt94,rt94,rt1158,rt1158,rt3,rt1,rt3,rt197,rt197,rt197,rt1,rt197,rt197,rt197,rt3,rt197,rt197,(122313945,2198463),(124686144,2152888),rt807,rt808],
quote90 11937 104246347963 5738634769 137025368 1948527 0 0 0 0 0 0 [rt0,rt8,rt0,rt6,rt8,rt48,rt1,rt0,rt2,rt2,rt0,rt1,rt0,rt1,rt1,rt4,rt1,rt1,rt0,rt462,rt316,rt0,rt229,rt71,rt79] [rt5,rt5,rt5,rt5,rt5,rt5,rt128,rt128,rt0,rt2,rt0,rt20,rt20,rt20,rt0,rt20,rt20,rt20,rt4,rt20,rt20,rt40,rt208,rt71,rt79],
quote90 11937 109984263872 5522167832 145792562 1816420 0 0 0 0 0 0 [rt0,rt0,rt0,rt1,rt1,rt0,(250440444,992818),rt0,rt3,rt3,rt0,rt0,rt1,rt3,rt1,rt3,rt2,rt2,rt2,(131640192,2029672),(136729782,1952981),rt1,(167505247,1564116),rt1159,rt1160] [rt69,rt69,rt69,rt69,rt69,rt69,rt1161,rt1161,rt3,rt1,rt1162,rt198,rt198,rt198,rt1,rt198,rt198,rt198,rt1,rt198,rt198,(115190436,2335320),(118784214,2266276),rt1159,rt1160],
quote90 11937 124192790546 2226277625 164689428 1596292 0 0 0 0 0 0 [rt3,rt0,rt3,rt2,(266210380,936879),rt2,rt4,rt3,rt1,rt2,rt4,rt1,rt1,rt2,rt1,rt1,rt2,rt0,rt4,(136886851,1950614),(140451432,1896902),(274769800,906785),(169712952,1538889),rt809,rt810] [rt16,rt16,rt16,rt16,rt16,rt16,rt1163,rt1163,rt3,rt3,rt875,rt199,rt199,rt199,rt875,rt199,rt199,rt199,rt875,rt199,rt199,(119686391,2248943),(120349780,2236198),rt809,rt810],
quote90 11937 120407569923 1179902497 148804093 1777810 0 0 0 0 0 0 [rt1,rt3,rt3,rt1,rt332,rt2,rt3,rt1,rt2,rt0,rt2,rt4,rt4,rt0,rt0,rt9,rt1,rt0,rt0,(132476334,2017073),(137322889,1944044),(271765097,917349),(167857082,1560096),rt811,rt812] [rt17,rt17,rt17,rt17,rt17,rt17,rt1164,rt1164,(316305876,760747),(316305876,760747),rt876,rt200,rt200,rt200,rt876,rt200,rt200,rt200,rt876,rt200,rt200,(118488647,2271955),(119033713,2261483),rt811,rt812],
quote90 11937 111148243673 4354192845 182628866 1429514 0 0 0 0 0 0 [rt3,rt0,rt0,rt0,rt0,rt2,rt2,rt3,rt1,rt0,rt1,rt0,rt1,rt1,rt1,rt3,rt2,rt2,rt1,(141867683,1875561),(143984522,1843664),(278163035,894854),(171808800,1519186),rt813,rt814] [rt18,rt18,rt18,rt18,rt18,rt18,rt1165,rt1165,rt3,rt3,(242794525,1036022),rt201,rt201,rt201,(242794525,1036022),rt201,rt201,rt201,rt1,rt201,rt201,(115558750,2328244),(121836024,2207645),rt813,rt814]]
private theorem success : checkAll pk1_18_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23201139726521688,41672135437459008,37028131397262528,49256802422398448,31860803438924924,45581489577499184,43788486107563376,51266847560336224⟩,⟨23201139498992140,38273955295815896,32603493835095908,44212457444861400,29000021449262164,41477049140933376,37537511864765736,46550687369378672⟩,⟨15838106848550696,30261596922700740,29285015342161768,36613627381438376,26939521843383168,34629855622525572,32708001233433468,39068004564935712⟩,⟨15838101859828376,28768634189461132,29285010353439448,35855046760580404,25250238679270312,33833833628593776,32707996244711148,38409683441900000⟩,⟨13442119827081148,27123843728069124,28062557621179656,34301550646418028,23448457031477916,32168701154369816,31594629447542104,36935759404136608⟩,⟨12471065788853832,27123841678618084,25138468012908912,32866007213297208,22311371208799972,31595419851930060,29416878721472624,35628216330705504⟩,⟨11073687942230174,24396973439547560,25138461654668956,31427916205657640,21272185612157312,29446842139308392,29087763847189304,34238105923001552⟩,⟨11073686587365334,24396972084682720,23380363585749268,30549047005029040,20422309451465208,29026018392796816,27716610910679112,33381684129329576⟩,⟨6347795465212113,23364733447507300,21622259821713416,29492807651155984,16931155544626070,27841549836236832,25646335289633396,32055786303721216⟩,⟨6347794869584337,21447331389085696,21622259226085640,28605984764886796,16931154948998294,26612209038737416,25646334694005620,31333594044534248⟩,⟨6347794684232273,21447331203733632,21622259040733576,28605984579534732,16931154763646230,26612208853385352,25646334508653556,31333593859182184⟩,⟨5837623162123526,19577858155745796,21622252418969716,27741326224395488,16815294611293272,25413595534796656,25646327886889696,30629450365448112⟩,⟨5837618762349066,19577853755971336,18991476476387560,25209216026476756,16002129363432166,24981314292129540,23790558079592748,29509811418783420⟩,⟨5837618389081626,13952322388938256,11506782575027598,19179057110196368,11936324749731486,18363961009190816,17897084938918532,22565399432351532⟩,⟨8247606400,5576558345865688,5849130334637939,11425680432897226,7409207554832160,13046443057005176,13258329641863700,18895565144036716⟩]
private theorem credit : claim92 pk1_18_18_0_0 mn introIndices startCap (flat92 52462893856355824) qs92 = true := by decide +kernel
private theorem amount : price pk1_18_18_0_0 lg 52462893856355824 ≤ 104827422877905438 := by decide +kernel
theorem cert : Cert pk1_18_18_0_0 vx1 104827422877905438 := approve _ lg mn tickets _ success 52462893856355824 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_18_18_0_0 104827422877905438 ≤ 108729520053171214 := by decide +kernel
end pk1_18_18_0_0_v
namespace pk1_18_18_18_0_v
private def lg : Ledger := ⟨vx1,vx6,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![868551194827,125095086475,5789813152,466950977],
![0,0,45638515782,0],
![4862846580290,0,0,317022081],
vx0,
![0,133511748256,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,0,2448717499],
vx0,
vx0,
![0,0,116447611986,0],
![0,289375717,0,0],
![4407665861003,502713779909,0,0],
![0,23160769108,22368604378,0],
![32017891965978,654188155617,0,0],
![23136688578751,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1219883090440,96252023251,18379831328,466973434]
  | some i => match i.val with
    | 1 => ![339162344146,51041093886,8669966985,546762948]
    | 3 => ![693581342801,83913249859,14009949181,259446018]
    | 4 => ![554279421712,53828844376,11911107575,328445965]
    | 5 => ![1073148563151,92916335719,16168998030,534984794]
    | 7 => ![1082221261151,92916335719,16168998030,534984794]
    | 9 => ![1097007235151,99347393815,16528474332,522526396]
    | 10 => ![1073148563151,92916335719,16168997992,534984794]
    | 12 => ![1098120823151,102744635131,16545254214,521944917]
    | 13 => ![1152087124151,92916335719,16578821642,534984794]
    | 15 => ![1325810555782,115051401451,18616333652,460707708]
    | 16 => ![1834329252922,122320012279,21665203138,393376894]
    | 17 => ![1108724459151,93156083119,16360709688,528340588]
    | 18 => ![1228586922424,93775672783,16856265960,511166080]
    | 23 => ![1216805409412,114377056111,18333458337,468317920]
    | 24 => ![1060648912252,108767930767,15980669008,541511698]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(178478180,1463913),rt855,(174978597,1492916),rt856,rt857,rt858,rt0,(177933913,1468423),rt2,rt1,rt3,rt0,rt4,rt4,rt1,rt3,rt2,rt1,rt0,(227503067,1122428),(120552157,2232310),(196480095,1314721),(121356921,2216849),(127263974,2103362),(134187230,1991293)] [rt11,rt11,rt11,rt11,rt11,rt11,rt303,rt303,rt3,rt1,rt0,rt39,rt39,rt39,rt0,rt39,rt39,rt39,rt1,rt39,rt39,rt40,rt40,(127263974,2103362),(134187230,1991293)],
quote90 11937 83912464743 7603473965 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt0,rt1,rt4,rt1,rt859,rt1007,rt3,rt1008,rt2,rt4,rt0,rt0,rt2,rt2,rt0,rt1,rt1,rt0,rt0,(251644127,988093),(127308655,2102504),rt1,(125364914,2139847),(128319075,2083092),(134909061,1980416)] [rt62,rt62,rt62,rt62,rt62,rt62,rt304,rt304,rt3,rt9,rt1,rt95,rt95,rt95,rt1166,rt95,rt95,rt95,rt1,rt95,rt95,(116383219,2312404),(116702129,2306277),(128319075,2083092),(134909061,1980416)],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [(243300991,1033160),(196210464,1316955),rt1167,(184318917,1415507),(166644505,1573952),rt860,rt0,rt1,rt0,rt1,rt9,rt1,rt1,rt0,rt3,rt0,rt1,rt4,rt1,(229552864,1110846),(124653062,2153523),(200418669,1282079),(123789601,2170112),(127904375,2091059),(134625350,1984691)] [rt63,rt63,rt63,rt63,rt63,rt63,rt305,rt305,rt1,rt1,rt1,rt96,rt96,rt96,rt1168,rt96,rt96,rt96,rt1,rt96,rt96,(115042106,2338779),(115235671,2334451),(127904375,2091059),(134625350,1984691)],
quote90 11937 92915508260 5863351781 130871747 2041251 0 0 0 0 0 0 [rt4,rt4,rt4,rt8,rt4,rt282,rt2,rt6,rt8,rt0,rt2,rt2,rt2,rt2,rt6,rt8,rt8,rt6,rt2,rt815,rt816,(205284190,1247979),(126794815,2112376),rt1169,rt1170] [rt5,rt5,rt5,rt5,rt5,rt5,rt123,rt123,rt4,rt1,rt1,rt8,rt8,rt8,rt2,rt8,rt8,rt8,rt1,rt8,rt817,rt40,(118033222,2280704),rt1169,rt1170],
quote90 11937 92915508260 6068072839 131978186 2024579 0 0 0 0 0 0 [rt1,rt2,rt0,rt0,rt1,rt282,rt0,rt1,rt0,rt2,rt2,rt1,rt1,rt1,rt0,rt1,rt0,rt0,rt1,rt815,(129892078,2056013),(205450304,1247040),(126897416,2110405),(128722504,2075341),(135185061,1976257)] [rt5,rt5,rt5,rt5,rt5,rt5,rt306,rt306,rt1,rt1,rt1,rt8,rt8,rt8,rt877,rt8,rt8,rt8,rt877,rt8,(104391280,2592888),rt40,(118128734,2278869),(128722504,2075341),(135185061,1976257)],
quote90 11937 99346572339 5535527809 133781347 1997409 0 0 0 0 0 0 [rt3,rt4,rt0,rt2,rt0,rt861,rt1,rt1,rt0,rt1,rt0,rt3,rt2,rt3,rt3,rt1,rt0,rt2,rt3,(229049225,1113692),(130173951,2051766),(205721019,1245510),(127064624,2107192),(128766522,2074495),(135215175,1975803)] [rt64,rt64,rt64,rt64,rt64,rt64,rt307,rt307,rt0,rt1,rt1171,rt97,rt97,rt97,rt1171,rt97,rt97,rt97,rt1,rt97,rt97,(114926018,2341549),(118284388,2275879),(128766522,2074495),(135215175,1975803)],
quote90 11937 92915508260 6153590495 130871747 2041251 0 0 0 0 0 0 [rt2,rt0,rt0,rt1,rt1,rt6,rt0,rt4,rt1,rt4,rt2,rt6,rt0,rt0,rt1,rt4,rt0,rt1,rt1,rt0,rt816,rt4,(126794815,2112376),rt1169,rt1170] [rt5,rt5,rt5,rt5,rt5,rt5,rt123,rt123,rt1,rt3,rt1,rt8,rt8,rt8,rt0,rt8,rt8,rt8,rt0,rt8,rt817,rt40,(118033222,2280704),rt1169,rt1170],
quote90 11937 102743789036 5246563582 133917164 1995362 0 0 0 0 0 0 [rt0,rt1,rt0,rt1,rt2,(167123718,1568476),rt1,rt2,rt2,rt0,rt0,rt4,rt1,rt4,rt0,rt1,rt1,rt3,rt1,(231547158,1099577),(130195182,2051446),rt1,(127077219,2106950),(128769837,2074432),(135217443,1975769)] [rt45,rt45,rt45,rt45,rt45,rt45,rt308,rt308,rt1,rt3,(219542192,1167412),rt98,rt98,rt98,rt0,rt98,rt98,rt98,rt1,rt98,rt98,(115865807,2322345),(118296112,2275654),(128769837,2074432),(135217443,1975769)],
quote90 11937 92915508260 6234243602 140498418 1896194 0 0 0 0 0 0 [rt2,rt6,rt6,rt6,rt4,rt115,rt10,rt10,rt4,rt0,rt4,rt8,rt0,rt6,rt0,rt6,rt2,rt2,rt0,rt815,(131223974,2035944),rt0,(127687504,2095225),(128930494,2071345),(135327354,1974113)] [rt5,rt5,rt5,rt5,rt5,rt5,rt309,rt309,rt12,rt6,rt0,rt8,rt8,rt8,rt4,rt8,rt8,rt8,rt0,rt8,(105461694,2567350),rt40,(118864226,2264739),(128930494,2071345),(135327354,1974113)],
quote90 11937 115050600623 4715098783 157765465 1675411 0 0 0 0 0 0 [rt6,rt4,rt0,rt4,rt0,rt2,rt0,rt2,rt0,rt0,rt1,rt1,rt4,rt4,rt4,rt2,rt4,rt10,rt8,(240596211,1048444),(134535767,1986041),(209910177,1221839),(129652079,2059630),(129447667,2062710),(135681169,1968782)] [rt65,rt65,rt65,rt65,rt65,rt65,rt755,rt755,rt2,rt0,rt1,rt463,rt463,rt463,(226861522,1126054),rt463,rt463,rt463,(226861522,1126054),rt463,rt463,(119164331,2258973),(120693048,2229603),(129447667,2062710),(135681169,1968782)],
quote90 11937 122319195275 1754509397 183603345 1421438 0 0 0 0 0 0 [rt3,rt0,rt1,rt3,rt1,rt2,rt9,rt3,rt1,rt3,rt3,rt1,rt0,rt2,rt1,rt3,rt1,rt2,rt0,(245940723,1018244),(144229961,1839966),rt1,(135402731,1972977),(130961521,2039899),(136716849,1953176)] [rt93,rt93,rt93,rt93,rt93,rt93,rt818,rt818,rt3,rt1,rt591,rt99,rt99,rt99,rt1,rt99,rt99,rt99,rt591,rt99,rt99,(121112490,2221545),(126046327,2126756),(130961521,2039899),(136716849,1953176)],
quote90 11937 93155213694 6104213960 135210282 1975877 0 0 0 0 0 0 [rt0,rt4,rt4,rt4,rt6,rt1087,rt1,rt0,rt4,rt0,rt8,rt0,rt4,rt2,rt2,rt0,rt2,rt4,rt1,(224496792,1139416),(130397324,2048400),rt0,(127197131,2104646),(128801404,2073825),(135239039,1975444)] [rt70,rt70,rt70,rt70,rt70,rt70,rt310,rt310,rt4,rt4,rt0,rt100,rt100,rt100,rt1,rt100,rt100,rt100,rt1,rt100,rt100,(113043956,2386452),(118407738,2273509),(128801404,2073825),(135239039,1975444)],
quote90 11937 93774829179 6060318359 142849641 1860765 0 0 0 0 0 0 [rt1,rt2,rt2,rt1,rt1,(170265251,1532578),rt1,rt4,rt3,rt3,rt0,rt3,rt0,rt1,rt3,rt3,rt0,rt1,rt1,(224952388,1136841),(132682336,2013969),rt1,(128552613,2078605),(129158233,2067071),(135483158,1971765)] [rt10,rt10,rt10,rt10,rt10,rt10,rt819,rt819,rt1,rt3,rt1,rt101,rt101,rt101,rt820,rt101,rt101,rt101,rt1,rt101,rt101,(113232308,2381958),(119669556,2249267),(129158233,2067071),(135483158,1971765)],
quote90 11937 114376218363 2767336755 148390884 1782532 0 0 0 0 0 0 [rt3,rt2,rt0,rt1,rt3,rt2,rt3,(254002003,979803),rt9,rt3,rt3,rt0,rt1,rt4,rt2,rt3,rt4,rt2,rt0,(240100346,1051246),(132457736,2017353),rt1,(128419379,2081165),(129123160,2067643),(135459163,1972127)] [rt35,rt35,rt35,rt35,rt35,rt35,rt464,rt464,rt3,rt1,rt821,rt102,rt102,rt102,rt1,rt102,rt102,rt102,rt821,rt102,rt102,(118983580,2262446),(119545528,2251650),(129123160,2067643),(135459163,1972127)],
quote90 11937 108767099962 1938292902 129347411 2064221 0 0 0 0 0 0 [rt1,rt1,(313346390,771152),rt1096,(218913230,1170966),rt4,rt1,rt0,rt1,rt2,rt2,rt2,rt2,rt1,rt1,rt3,rt2,rt2,rt4,(235976028,1074551),(129480832,2062210),(205055336,1249272),(126653462,2115091),(128658284,2076575),(135141125,1976919)] [rt92,rt92,rt92,rt92,rt92,rt92,rt1172,rt1172,rt9,rt3,(218337615,1174219),rt202,rt202,rt202,(218337615,1174219),rt202,rt202,rt202,(218337615,1174219),rt202,rt202,(117480200,2291329),(117901637,2283232),(128658284,2076575),(135141125,1976919)],
quote90 11937 96251200303 4233839110 148766228 1778243 0 0 0 0 0 0 [rt0,rt1,rt3,rt2,rt2,rt2,rt0,rt3,rt0,rt0,rt9,rt2,rt2,rt0,rt1,rt3,rt0,rt0,rt2,(226773234,1126552),(132516410,2016469),(207970754,1232798),(128454184,2080496),(129132322,2067467),(135465431,1972032)] [rt29,rt29,rt29,rt29,rt29,rt29,rt311,rt311,rt9,rt1,rt878,rt103,rt103,rt103,rt878,rt103,rt103,rt103,rt1,rt103,rt103,(113985081,2363998),(119577929,2251027),(129132322,2067467),(135465431,1972032)]]
private theorem success : checkAll pk1_18_18_18_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨15541536116569160,34012531827506488,29368527787310000,41597198812445920,24201199828972396,37921885967546656,36128882497610840,43607243950383688⟩,⟨15541533460871736,30614349257695488,24943887796975508,36552851406740992,21340415411141760,33817443102812972,29877905826645340,38891081331258272⟩,⟨15541533080679860,23124051988095488,21625409415805832,28954021455082424,19330135954856284,26970249696169636,25048395307077536,31408398638579776⟩,⟨11210383415691016,22339189635332284,21625404283283896,28195440690424844,18926079426577676,26179425772880176,25048390174555600,30750077371744456⟩,⟨9013111573922722,20923583299724348,20678579442730852,26774613947233376,17382735702198506,24814620663611712,24067800562515180,29303929972005292⟩,⟨9013109274465882,20923581000267508,18345483569512388,25604405518274728,16431639751801236,24372455027349492,22232455549917432,28087695323074848⟩,⟨6688232386815167,18707052881614692,18345478215975120,24253524555438636,15522013282981488,22572549883580040,21933452351733620,26786921327117280⟩,⟨6688229530977387,18707050025776912,16888319631492364,23560212740372864,14785862019129850,22250422277578480,20778377947234364,26035129599131964⟩,⟨1788375492820503,17631682985044828,15431158982855790,22703025805984212,11539286039624804,21276049841164704,18973295733026040,24886445549766736⟩,⟨1788375142105563,15846521226755318,15431158632140850,21883660179423816,11539285688909864,20178949343797384,18973295382311100,24220174797165520⟩,⟨1788374811469663,15846520896119418,15431158301504950,21883659848787916,11539285358273964,20178949013161484,18973295051675200,24220174466529620⟩,⟨1788366563974979,14105980276239526,15431150054010266,21084770457343912,11539277110779280,19109268122680724,18973286804180516,23570552577195816⟩,⟨1788361316354023,14105975028618570,13157347558050094,19921633512872224,10816982193024672,18738648960508568,17395247912626568,22611787593998876⟩,⟨1788360912160315,9062893648026696,8609752657177957,13916475774646266,7205533438162704,12922371930552462,12302265795226444,16656846898905428⟩,⟨3076348788,4824752775372706,3816177111435809,8640926810459727,4790485455719057,9666992759762624,8606659490806079,13483166794849644⟩]
private theorem credit : claim92 pk1_18_18_18_0 mn introIndices startCap (flat92 44803288765226480) qs92 = true := by decide +kernel
private theorem amount : price pk1_18_18_18_0 lg 44803288765226480 ≤ 92964994843745455 := by decide +kernel
theorem cert : Cert pk1_18_18_18_0 vx1 92964994843745455 := approve _ lg mn tickets _ success 44803288765226480 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_18_18_18_0 92964994843745455 ≤ 96666204431187451 := by decide +kernel
end pk1_18_18_18_0_v
namespace pk1_18_18_2_0_v
private def lg : Ledger := ⟨vx1,vx6,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![868551194827,258606834730,42591480013,466950977],
vx0,
![1928421794286,0,0,0],
![2934424786005,0,0,0],
vx0,
![0,0,0,317022081],
vx0,
vx0,
vx0,
![0,0,0,2438320970],
vx0,
vx0,
vx0,
![0,0,125284490613,0],
![0,573946713387,0,0],
![7763585090249,0,0,0],
![0,13990939368,30962751827,0],
![30506618134902,592414427596,0,0],
vx15] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1219883080298,96252050573,18379831328,466973668]
  | some i => match i.val with
    | 1 => ![339162325599,51041093886,8669966985,546762948]
    | 3 => ![693581342800,59423139837,14009949183,259446018]
    | 4 => ![554279421711,53828844377,11911107571,328445965]
    | 5 => ![1073148459261,92916350099,16168997992,534984794]
    | 7 => ![1082221261150,92916350099,16168998030,534984794]
    | 9 => ![1097007235150,99347378879,16528474332,522526396]
    | 10 => ![1073148563150,92916350099,16168997992,534984794]
    | 12 => ![1098120823150,102744643547,16545254214,521944917]
    | 13 => ![1152087124150,92916350099,16578821642,534984794]
    | 15 => ![1267844055232,108761536283,19102452675,458347877]
    | 16 => ![1834329252921,117369670289,21665203138,393376894]
    | 17 => ![1108724459150,93156032831,16360709688,528340588]
    | 18 => ![1228586964483,93775647167,16856265960,511166080]
    | 23 => ![1216805409411,107467971413,18333458234,468317920]
    | 24 => ![1075666902150,103891026920,15757091467,549260394]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(178478180,1463913),rt855,(174978597,1492916),rt856,rt857,rt858,rt1,(177933913,1468423),rt0,rt0,(265543218,939225),rt2,rt0,rt1,rt4,rt9,rt1,rt1,rt0,(227503067,1122428),(120552157,2232310),(257923561,966015),rt593,rt233,rt141] [rt11,rt11,rt11,rt11,rt11,rt11,rt303,rt303,rt1,rt3,(203281599,1259295),rt39,rt39,rt39,rt1,rt39,rt39,rt39,(203281599,1259295),rt39,rt39,rt40,rt40,rt233,rt141],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt1,(230062749,1107965),rt0,rt1006,rt859,rt1007,rt1,rt1008,rt0,rt0,rt4,rt4,rt1,rt0,rt2,rt9,rt0,rt0,rt0,(233666292,1087602),(127308655,2102504),rt3,(163315780,1611988),rt885,rt886] [rt62,rt62,rt62,rt62,rt62,rt62,rt304,rt304,rt0,rt1,rt1166,rt95,rt95,rt95,rt1,rt95,rt95,rt95,rt1166,rt95,rt95,rt887,rt887,rt885,rt886],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [rt0,rt2,rt1167,rt0,(166644505,1573952),rt860,rt2,rt1,rt0,rt0,rt1,rt2,rt0,rt2,rt1,rt3,rt0,rt1,rt1,(229552864,1110846),(124653062,2153523),(261862135,952167),(161740468,1629989),rt888,rt889] [rt63,rt63,rt63,rt63,rt63,rt63,rt305,rt305,rt1,rt3,rt1,rt96,rt96,rt96,rt1168,rt96,rt96,rt96,rt1,rt96,rt96,rt890,rt890,rt888,rt889],
quote90 11937 92915508260 5863351781 130871747 2041251 0 0 0 0 0 0 [rt2,rt8,rt2,rt8,rt8,rt4,rt1,rt2,rt8,rt2,rt2,rt0,rt4,rt1,rt6,rt4,rt8,rt4,rt8,rt0,rt816,rt1,(164745681,1595649),rt1173,rt141] [rt5,rt5,rt5,rt5,rt5,rt5,rt123,rt123,rt0,rt1,rt1,rt8,rt8,rt8,rt4,rt8,rt8,rt8,rt0,rt8,rt817,rt40,(116827303,2303872),rt1173,rt141],
quote90 11937 92915508260 6068072839 131978186 2024579 0 0 0 0 0 0 [rt2,rt1,rt0,rt0,rt1,rt282,rt0,rt0,rt4,rt1,rt1,rt9,rt2,rt3,rt2,rt0,rt2,rt0,rt1,rt1,(129892078,2056013),rt1,(164848282,1594477),(134213991,1990890),(138370376,1928260)] [rt5,rt5,rt5,rt5,rt5,rt5,rt306,rt306,rt0,rt2,rt1,rt8,rt8,rt8,rt1,rt8,rt8,rt8,rt877,rt8,(104391280,2592888),rt40,(116900062,2302475),(134213991,1990890),(138370376,1928260)],
quote90 11937 99346572339 5535527809 133781347 1997409 0 0 0 0 0 0 [rt1,rt2,rt4,rt0,rt0,rt861,rt0,rt0,rt1,rt9,rt4,rt1,rt2,rt1,rt9,rt2,rt3,rt1,rt3,rt1,(130173951,2051766),rt3,(165015491,1592566),(134258009,1990226),(138400490,1927806)] [rt64,rt64,rt64,rt64,rt64,rt64,rt307,rt307,rt2,rt2,rt1,rt97,rt97,rt97,rt1171,rt97,rt97,rt97,rt1,rt97,rt97,(115409767,2331106),(117018635,2300197),(134258009,1990226),(138400490,1927806)],
quote90 11937 92915508260 6153590495 130871747 2041251 0 0 0 0 0 0 [rt6,rt0,rt1,rt2,rt0,rt6,rt2,rt2,rt0,rt2,rt0,rt8,rt1,rt2,rt0,rt0,rt0,rt0,rt1,rt2,rt816,rt0,(164745681,1595649),rt1173,(138351898,1928538)] [rt5,rt5,rt5,rt5,rt5,rt5,rt123,rt123,rt2,rt0,rt0,rt8,rt8,rt8,rt1,rt8,rt8,rt8,rt0,rt8,rt817,rt40,(116827303,2303872),rt1173,(138351898,1928538)],
quote90 11937 102743789036 5246563582 133917164 1995362 0 0 0 0 0 0 [rt0,rt0,rt0,rt1,rt1,rt4,rt4,rt0,rt1,rt3,rt3,rt0,rt9,rt2,rt0,rt0,rt2,rt0,rt0,(231547158,1099577),(130195182,2051446),rt3,(165028085,1592422),(134261324,1990176),(138402758,1927772)] [rt45,rt45,rt45,rt45,rt45,rt45,rt308,rt308,rt1,rt2,(219542192,1167412),rt98,rt98,rt98,rt0,rt98,rt98,rt98,(219542192,1167412),rt98,rt98,(116484736,2310454),(117027567,2300025),(134261324,1990176),(138402758,1927772)],
quote90 11937 92915508260 6234243602 140498418 1896194 0 0 0 0 0 0 [rt0,rt8,rt4,rt6,rt6,rt2,rt2,rt6,rt2,rt3,rt6,rt8,rt0,rt4,rt4,rt8,rt6,rt2,rt2,rt1,rt4,rt0,(165638370,1585449),(134421981,1987755),(138512669,1926116)] [rt5,rt5,rt5,rt5,rt5,rt5,rt309,rt309,rt6,rt12,rt4,rt8,rt8,rt8,rt1,rt8,rt8,rt8,rt1,rt8,(105461694,2567350),rt40,(117460342,2291710),(134421981,1987755),(138512669,1926116)],
quote90 11937 108760683736 4957489602 154615124 1711409 0 0 0 0 0 0 [rt10,rt8,rt12,rt2,rt1,(192954006,1343943),rt0,rt2,rt4,rt0,rt0,rt0,rt4,rt4,rt12,rt2,rt8,rt6,rt6,(235971310,1074578),(133430718,2002692),rt1,(166947424,1570490),(134766588,1982563),(138748426,1922563)] [rt139,rt139,rt139,rt139,rt139,rt139,rt1174,rt1174,rt0,rt1,rt1,rt203,rt203,rt203,rt1175,rt203,rt203,rt203,rt1175,rt203,rt203,(118388641,2273876),(118388641,2273876),(134766588,1982563),(138748426,1922563)],
quote90 11937 117368841521 2049774910 183603345 1421438 0 0 0 0 0 0 [rt3,rt4,rt3,rt1,rt3,rt2,rt3,rt9,rt1,rt0,rt1,rt1,rt0,rt0,rt1,rt3,rt1,rt0,rt0,(242300787,1038812),(144229961,1839966),rt1,(173353597,1506383),(136453008,1957151),(139902164,1905178)] [rt93,rt93,rt93,rt93,rt93,rt93,rt818,rt818,rt3,rt3,rt591,rt99,rt99,rt99,rt1,rt99,rt99,rt99,rt591,rt99,rt99,(121112490,2221545),(122931497,2186598),(136453008,1957151),(139902164,1905178)],
quote90 11937 93155213694 6104213960 135210282 1975877 0 0 0 0 0 0 [rt0,rt6,rt0,rt4,rt6,rt1087,rt1,rt1,rt4,rt2,rt6,rt2,rt0,rt1,rt2,rt12,rt0,rt1,rt1,(224496792,1139416),(130397324,2048400),rt2,(165147997,1591052),(134292891,1989701),(138424354,1927447)] [rt70,rt70,rt70,rt70,rt70,rt70,rt310,rt310,rt0,rt6,rt1,rt100,rt100,rt100,rt1,rt100,rt100,rt100,rt0,rt100,rt100,(113063965,2385974),(117112601,2298391),(134292891,1989701),(138424354,1927447)],
quote90 11937 93774829179 6060318359 142849641 1860765 0 0 0 0 0 0 [rt1,rt1,rt4,rt0,rt1,rt2,rt9,rt0,rt3,rt3,rt0,rt1,rt0,rt1,rt3,rt3,rt0,rt1,rt1,(224952388,1136841),(132682336,2013969),rt3,(166503479,1575563),(134649720,1984324),(138668473,1923768)] [rt10,rt10,rt10,rt10,rt10,rt10,rt819,rt819,rt3,rt1,rt820,rt101,rt101,rt101,rt820,rt101,rt101,rt101,rt820,rt101,rt101,(113304039,2380246),(118073824,2279924),(134649720,1984324),(138668473,1923768)],
quote90 11937 107467179651 3148141623 148390884 1782532 0 0 0 0 0 0 [rt1,rt0,rt3,rt1,rt1,rt2,rt3,rt1,rt1,rt0,rt1,rt2,rt0,rt1,rt3,rt3,rt0,rt4,rt4,(235020211,1079952),(132457736,2017353),rt3,(166370245,1577086),(134614647,1984852),(138644478,1924130)] [rt35,rt35,rt35,rt35,rt35,rt35,rt464,rt464,rt3,rt3,rt821,rt102,rt102,rt102,rt821,rt102,rt102,rt102,rt1,rt102,rt102,(117979342,2281739),(117979342,2281739),(134614647,1984852),(138644478,1924130)],
quote90 11937 103890228450 2256026857 131178877 2036624 0 0 0 0 0 0 [rt1,rt3,rt1,rt892,(215850524,1188272),(159162478,1659447),rt3,rt2,rt3,rt2,rt0,rt4,rt2,rt0,rt4,rt1,rt0,rt1,rt1,(232390121,1094814),(129767129,2057896),rt3,(164774162,1595324),(134194479,1991184),(138357027,1928461)] [rt41,rt41,rt41,rt41,rt41,rt41,rt761,rt761,rt9,rt3,(218820385,1171491),rt465,rt465,rt465,(218820385,1171491),rt465,rt465,rt465,(218820385,1171491),rt465,rt465,(116847500,2303484),(116847500,2303484),(134194479,1991184),(138357027,1928461)],
quote90 11937 96251200303 4233839110 148766228 1778243 0 0 0 0 0 0 [rt0,rt1,rt3,rt0,rt2,(185654800,1404436),rt4,rt1,rt1,rt0,rt3,rt2,rt2,rt0,rt0,rt3,rt2,rt2,rt1,(226773234,1126552),(132516410,2016469),rt1,(166405051,1576688),(134623809,1984714),(138650746,1924035)] [rt29,rt29,rt29,rt29,rt29,rt29,rt311,rt311,rt1,rt1,rt1,rt103,rt103,rt103,rt878,rt103,rt103,rt103,rt878,rt103,rt103,(114263524,2357355),(118004024,2281265),(134623809,1984714),(138650746,1924035)]]
private theorem success : checkAll pk1_18_18_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨15541533700662332,34012529411599660,29368525371403172,41597196396539088,24201197413065568,37921883551639824,36128880081704016,43607241534476864⟩,⟨15541532443354944,30614348240178696,24943886779458716,36552850389224200,21340414393624968,33817442085296180,29877904809128548,38891080313741480⟩,⟨11210387714112238,23624124593164144,21625408581705120,28954020620981712,19330135120755572,26970248862068924,25048394472976824,31408397804479064⟩,⟨11210382171456438,22339188391097708,21625403039049320,28195439446190268,18926078182343100,26179424528645600,25048388930321024,30750076127509872⟩,⟨9013109177454468,20923580903256100,20678577046262604,26774611550765128,17382733305730258,24814618267143464,24067798166046932,29303927575537044⟩,⟨9013107506208624,20923579232010256,18345481801255132,25604403750017476,16431637983543982,24372453259092240,22232453781660172,28087693554817592⟩,⟨6688229481595429,18707049976394956,18345475310755380,24253521650218904,15522010377761748,22572546978360308,21933449446513880,26786918421897536⟩,⟨6688226290870741,18707046785670268,16888316391385702,23560209500266220,14785858779023200,22250419037471840,20778374707127720,26035126359025320⟩,⟨1788370961928638,17631678454152970,15431154451963910,22703021275092336,11539281508732940,21276045310272844,18973291202134168,24886441018874872⟩,⟨1788370828465430,15846516913115190,15431154318500702,21883655865783672,11539281375269732,20178945030157252,18973291068670960,24220170483525388⟩,⟨1788370497831362,15846516582481122,15431153987866634,21883655535149604,11539281044635664,20178944699523184,18973290738036892,24220170152891320⟩,⟨1788366329103026,14105980041367576,15431149819138298,21084770222471952,11539276875907328,19109267887808776,18973286569308556,23570552342323864⟩,⟨1788362886657006,14105976598921556,13157349128353064,19921635083175204,10816983763327656,18738650530811556,17395249482929546,22611789164301860⟩,⟨1788362494794356,9062895230660738,8609754239811991,13916477357280302,7205535020796746,12922373513186508,12302267377860480,16656848481539474⟩,⟨4672812366,4824754371836284,3816178707899387,8640928406923305,4790487052182635,9666994356226202,8606661087269657,13483168391313222⟩]
private theorem credit : claim92 pk1_18_18_2_0 mn introIndices startCap (flat92 44803286014082632) qs92 = true := by decide +kernel
private theorem amount : price pk1_18_18_2_0 lg 44803286014082632 ≤ 94232670094652700 := by decide +kernel
theorem cert : Cert pk1_18_18_2_0 vx1 94232670094652700 := approve _ lg mn tickets _ success 44803286014082632 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_18_18_2_0 94232670094652700 ≤ 97933879682094696 := by decide +kernel
end pk1_18_18_2_0_v
namespace pk1_18_2_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![663466399793,105849254090,32737015616,401350826],
vx0,
![2202677708919,142292516440,0,347064821],
![2799975988676,0,6006554889,0],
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
![0,639500487579,134646839184,0],
![10931263984319,0,0,2394419823],
![0,551316656972,37489464380,0],
![29799712010230,0,0,0],
vx19] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1886732042953,111149075019,21550214506,395586571]
  | some i => match i.val with
    | 1 => ![339162338804,51041100438,8669967101,546762948]
    | 3 => ![738978220800,59395480719,13236652567,259662526]
    | 4 => ![598187407800,55423529064,11628541504,303476398]
    | 5 => vx25
    | 7 => vx25
    | 9 => ![1464553860383,113634323143,16728106767,515607892]
    | 10 => ![1415604036872,104247223867,16169001762,534984794]
    | 12 => ![1489031286173,115557425807,17007687210,506774108]
    | 13 => ![1415604036872,104247223867,16578821642,534984794]
    | 15 => ![1580584564403,105812382587,20525432808,476441484]
    | 16 => ![2242136251872,129378912967,23545483331,359572024]
    | 17 => vx25
    | 18 => ![1506177476213,109985187443,17203530808,501093238]
    | 23 => ![1701400406872,120838120707,19433360883,441215106]
    | 24 => ![1537289548872,117878956635,17558891292,490785614]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt351,rt0,rt283,rt284,rt285,rt1,rt728,rt2,rt3,rt2,rt1,rt4,rt3,rt3,rt0,rt0,rt0,rt4,(112158744,2407571),(122910868,2186995),(288016224,860211),(196529113,1314314),rt116,rt82] [rt11,rt11,rt11,rt11,rt11,rt11,rt157,rt157,rt1,rt3,rt0,rt39,rt39,rt39,rt1,rt39,rt39,rt39,(207258985,1236820),rt39,(98780641,2753294),rt232,rt232,rt116,rt82],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt2,rt834,rt0,rt864,rt835,rt493,rt3,rt540,rt0,rt1,rt4,rt0,rt4,rt0,rt0,rt3,rt2,rt1,rt2,(122903886,2187129),(130532796,2046359),(295230577,834846),rt0,rt352,rt353] [rt32,rt32,rt32,rt32,rt32,rt32,rt158,rt158,rt1,rt1,rt874,rt192,rt192,rt192,rt874,rt192,rt192,rt192,rt1,rt192,rt192,(119174770,2258773),(119174770,2258773),rt352,rt353],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [rt355,rt2,rt0,rt0,rt494,rt286,rt2,(207525418,1235314),rt0,rt2,rt1,rt0,rt2,rt0,rt4,rt0,rt4,rt0,rt4,(119120095,2259823),(127848813,2092126),rt3,(199458331,1290038),rt602,rt603] [rt13,rt13,rt13,rt13,rt13,rt13,rt1149,rt1149,rt3,rt3,rt1150,rt193,rt193,rt193,rt0,rt193,rt193,rt193,rt1150,rt193,rt193,(118231004,2276904),(118231004,2276904),rt602,rt603],
quote90 11937 104246347963 5460985490 137025368 1948527 0 0 0 0 0 0 [rt1,rt2,rt6,rt8,rt4,rt48,rt0,rt6,rt6,rt4,rt0,rt2,rt2,rt2,rt2,rt2,rt10,rt8,rt6,rt462,rt316,rt1,rt1,rt317,rt318] [rt5,rt5,rt5,rt5,rt5,rt5,rt128,rt128,rt4,rt2,rt0,rt20,rt20,rt20,rt2,rt20,rt20,rt20,rt1,rt20,rt20,rt232,rt879,rt317,rt318],
quote90 11937 104246347963 5689478504 137025368 1948527 0 0 0 0 0 0 [rt0,rt0,rt2,rt2,rt0,rt48,rt0,rt0,rt1,rt1,rt0,rt9,rt2,rt1,rt0,rt0,rt4,rt1,rt4,rt462,rt316,(299461858,819969),(203702309,1256917),rt317,rt318] [rt5,rt5,rt5,rt5,rt5,rt5,rt128,rt128,rt1,rt1,rt1,rt20,rt20,rt20,rt801,rt20,rt20,rt20,rt1,rt20,rt20,rt232,rt879,rt317,rt318],
quote90 11937 113633410954 5014531186 141763546 1877131 0 0 0 0 0 0 [rt3,rt1,rt0,rt0,rt0,rt863,rt0,rt0,rt0,rt3,rt0,rt1,rt2,rt3,rt0,rt0,rt1,rt1,rt3,(130521547,2046528),(135936286,1964937),rt3,(204255867,1253789),(142483551,1866281),(143223896,1855126)] [rt67,rt67,rt67,rt67,rt67,rt67,rt1153,rt1153,rt1,rt3,rt802,rt194,rt194,rt194,rt802,rt194,rt194,rt194,rt802,rt194,rt194,(119984371,2243219),(121074794,2222269),(142483551,1866281),(143223896,1855126)],
quote90 11937 104246347963 5784926364 137025368 1948527 0 0 0 0 0 0 [rt6,rt0,rt4,rt2,rt0,rt4,rt1,rt0,rt0,rt8,rt0,rt6,rt1,rt2,rt0,rt0,rt0,rt0,rt0,rt462,rt316,rt2,(203702309,1256917),rt317,rt318] [rt5,rt5,rt5,rt5,rt5,rt5,rt128,rt128,rt0,rt0,rt801,rt20,rt20,rt20,rt801,rt20,rt20,rt20,rt801,rt20,rt20,rt232,rt879,rt317,rt318],
quote90 11937 115556502251 4759631530 144132871 1841429 0 0 0 0 0 0 [rt1,rt0,rt1,rt0,rt2,rt2,rt3,rt0,rt1,rt2,(287377579,862457),rt2,rt3,rt0,rt0,rt1,rt0,rt1,rt2,(131179383,2036616),(136402914,1957906),rt3,rt1,(142556420,1865183),(143273748,1854374)] [rt68,rt68,rt68,rt68,rt68,rt68,rt1156,rt1156,rt0,rt0,rt803,rt195,rt195,rt195,rt803,rt195,rt195,rt195,rt803,rt195,rt195,(120699290,2229484),(121238873,2219117),(142556420,1865183),(143273748,1854374)],
quote90 11937 104246347963 5874944811 140498418 1896194 0 0 0 0 0 0 [rt2,rt6,rt4,rt6,rt4,rt115,rt4,rt4,rt8,rt0,rt6,rt4,rt0,rt6,rt4,rt4,rt4,rt0,rt2,(130170288,2051821),rt316,rt0,rt0,rt317,rt318] [rt5,rt5,rt5,rt5,rt5,rt5,rt128,rt128,rt1,rt0,rt1,rt20,rt20,rt20,rt1,rt20,rt20,rt20,rt2,rt20,rt20,rt232,rt879,rt317,rt318],
quote90 11937 105811531901 5071139328 173944274 1501488 0 0 0 0 0 0 [rt2,rt6,rt4,rt8,rt2,rt2,rt1,rt8,rt0,rt0,rt0,rt0,rt2,rt2,rt8,rt1,rt2,rt0,rt6,(139456432,1911895),(138148247,1931607),(306344055,795772),rt1,(142828973,1861076),(143460211,1851565)] [rt34,rt34,rt34,rt34,rt34,rt34,rt1157,rt1157,rt6,rt6,rt2,rt196,rt196,rt196,rt0,rt196,rt196,rt196,rt2,rt196,rt196,(117076545,2299084),(121852583,2207326),(142828973,1861076),(143460211,1851565)],
quote90 11937 129378077698 1333479985 199537918 1289379 0 0 0 0 0 0 [rt3,rt0,rt3,rt0,rt1,rt2,rt2,rt3,rt0,rt0,rt1,rt2,rt0,rt1,rt0,rt2,rt0,rt0,rt2,(146562432,1804820),(150759804,1755463),(311115066,778997),rt1,(144798404,1831400),(144807567,1831262)] [rt94,rt94,rt94,rt94,rt94,rt94,rt1158,rt1158,rt1,rt1,rt1,rt197,rt197,rt197,rt1,rt197,rt197,rt197,rt3,rt197,rt197,(125837535,2130767),(126287171,2122129),(144798404,1831400),(144807567,1831262)],
quote90 11937 104246347963 5738634769 137025368 1948527 0 0 0 0 0 0 [rt1,rt2,rt2,rt4,rt4,rt48,rt0,rt0,rt0,rt2,rt2,rt0,rt2,rt1,rt2,rt2,rt0,rt0,rt2,rt462,rt316,rt2,(203702309,1256917),rt317,rt318] [rt5,rt5,rt5,rt5,rt5,rt5,rt128,rt128,rt0,rt0,rt0,rt20,rt20,rt20,rt1,rt20,rt20,rt20,rt1,rt20,rt20,rt232,rt879,rt317,rt318],
quote90 11937 109984263872 5522167832 145792562 1816420 0 0 0 0 0 0 [rt2,rt2,rt0,rt3,rt0,rt0,rt3,rt0,rt3,rt3,rt0,rt2,rt0,rt3,rt1,rt3,rt2,rt2,rt2,(131640192,2029672),(136729782,1952981),(301096185,814223),(204726573,1251130),(142607464,1864414),(143308669,1853848)] [rt69,rt69,rt69,rt69,rt69,rt69,rt1161,rt1161,rt3,(314309468,767766),rt1162,rt198,rt198,rt198,rt1162,rt198,rt198,rt198,rt1162,rt198,rt198,(118627781,2269282),(121353810,2216909),(142607464,1864414),(143308669,1853848)],
quote90 11937 120837285701 2411222685 164689428 1596292 0 0 0 0 0 0 [rt3,rt1,rt3,rt1,(266210380,936879),rt0,rt0,rt3,rt0,rt1,rt0,rt0,rt1,rt4,rt2,rt2,rt1,rt1,rt0,(136886851,1950614),(140451432,1896902),rt3,(206934277,1238655),(143188640,1855657),(143706272,1847857)] [rt16,rt16,rt16,rt16,rt16,rt16,rt1163,rt1163,rt1,rt1,rt875,rt199,rt199,rt199,rt1,rt199,rt199,rt199,rt875,rt199,rt199,(122662450,2191767),(122662450,2191767),(143188640,1855657),(143706272,1847857)],
quote90 11937 117878118361 1344699262 148804093 1777810 0 0 0 0 0 0 [rt3,rt1,rt3,rt1,rt1,rt2,rt3,rt1,rt2,rt0,rt2,rt0,rt0,rt0,rt2,rt1,rt0,rt1,rt0,(132476334,2017073),(137322889,1944044),(301657576,812249),(205078408,1249142),(142700084,1863019),(143372034,1852893)] [rt17,rt17,rt17,rt17,rt17,rt17,rt1164,rt1164,rt0,rt1,rt876,rt200,rt200,rt200,rt1,rt200,rt200,rt200,rt876,rt200,rt200,(121562363,2212902),(121562363,2212902),(142700084,1863019),(143372034,1852893)],
quote90 11937 111148243673 4354192845 182628866 1429514 0 0 0 0 0 0 [rt1,rt1,rt1,rt2,rt0,rt4,rt2,rt1,rt0,rt1,rt3,rt2,rt2,rt0,rt2,rt0,rt2,rt1,rt1,(141867683,1875561),(143984522,1843664),(307962984,790080),(209030126,1226812),(143740370,1847343),(144083729,1842169)] [rt18,rt18,rt18,rt18,rt18,rt18,rt1165,rt1165,rt3,rt3,(242794525,1036022),rt201,rt201,rt201,rt1,rt201,rt201,rt201,rt1,rt201,rt201,(119060497,2260968),(123904786,2167899),(143740370,1847343),(144083729,1842169)]]
private theorem success : checkAll pk1_18_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23201166145522760,41672161856460088,37028157816263600,49256828841399520,31860829857925996,45581515996500256,43788512526564440,51266873979337296⟩,⟨23201165928729420,38273981725553184,32603520264833188,44212483874598672,29000047878999444,41477075570670656,37537538294503024,46550713799115952⟩,⟨22185858859963976,29528715706076900,29285041775457564,36613653814734168,26939548276678964,34629882055821368,32708027666729264,39068030998231504⟩,⟨15838124628816374,28768656958449136,29285033122427452,35855069529568404,25250261448258316,33833856397581780,32708019013699152,38409706210888008⟩,⟨13442139865086766,27123863766074744,28062577659185276,34301570684423640,23448477069483536,32168721192375436,31594649485547724,36935779442142224⟩,⟨12471082054711188,27123857944475440,25138484278766260,32866023479154556,22311387474657328,31595436117787412,29416894987329968,35628232596562856⟩,⟨11073701514710830,24396987012028224,25138475227149612,31427929778138292,21272199184637964,29446855711789064,29087777419669956,34238119495482208⟩,⟨11073695535421266,24396981032738660,23380372533805204,30549055953084968,20422318399521140,29026027340852760,27716619858735048,33381693077385492⟩,⟨6347801355498147,23364739337793364,21622265711999468,29492813541442040,16931161434912106,27841555726522896,25646341179919448,32055792194007264⟩,⟨6347800759873635,21447337279375028,21622265116374956,28605990655176112,16931160839287594,26612214929026752,25646340584294936,31333599934823560⟩,⟨6347800574522275,21447337094023668,21622264931023596,28605990469824752,16931160653936234,26612214743675392,25646340398943576,31333599749472200⟩,⟨5837626289476766,19577861283099048,21622255546322960,27741329351748732,16815297738646512,25413598662149904,25646331014242940,30629453492801352⟩,⟨5837614328464298,19577849322086580,18991472042502792,25209211592591996,16002124929547398,24981309858244780,23790553645707984,29509806984898652⟩,⟨5837614007627402,13952318007484040,11506778193573272,19179052728742152,11936320368277262,18363956627736600,17897080557464312,22565395050897312⟩,⟨3885026428,5576553983285716,5849125972057967,11425676070317254,7409203192252188,13046438694425204,13258325279283728,18895560781456744⟩]
private theorem credit : claim92 pk1_18_2_0_0 mn introIndices startCap (flat92 52462920275338816) qs92 = true := by decide +kernel
private theorem amount : price pk1_18_2_0_0 lg 52462920275338816 ≤ 107086204177224398 := by decide +kernel
theorem cert : Cert pk1_18_2_0_0 vx1 107086204177224398 := approve _ lg mn tickets _ success 52462920275338816 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_18_2_0_0 107086204177224398 ≤ 110988301352490174 := by decide +kernel
end pk1_18_2_0_0_v
namespace pk1_18_2_2_0_v
private def lg : Ledger := ⟨vx1,vx6,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![868551194827,125095086475,49424659922,466950977],
vx0,
![1285476150351,0,0,317022081],
![3577370429940,0,0,0],
![0,133511748256,0,0],
vx0,
vx0,
vx0,
vx0,
![0,0,0,2327337077],
vx0,
vx0,
vx0,
![0,0,123965753537,0],
![0,640366263082,0,0],
![11054992496310,0,0,0],
![0,426469904620,37489464380,0],
![29799712010230,0,0,0],
![22461283544191,113515912650,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1219883082356,96252098759,18379831328,466974021]
  | some i => match i.val with
    | 1 => ![339162323802,51041093886,8669967021,546762948]
    | 3 => ![693581342801,82550136554,14009949183,259446018]
    | 4 => ![554279434262,53828844376,11911107571,328445965]
    | 5 => ![1073148563151,92916384163,16168997992,534984794]
    | 7 => ![1082221261151,92916384163,16168998030,534984794]
    | 9 => ![1097007235151,99347433195,16528474332,522526396]
    | 10 => ![1073148563151,92916384163,16168997992,534984794]
    | 12 => ![1098120823151,102037298139,16545254214,521944917]
    | 13 => ![1152087124151,92916610883,16578821642,534984794]
    | 15 => ![1267844055232,105097627347,19102452588,458347877]
    | 16 => ![1834329252922,114816311223,21665203138,393376894]
    | 17 => ![1108724459151,93156094275,16360709688,528340588]
    | 18 => ![1228586976112,93775620415,16856265960,511166080]
    | 23 => ![1216805409412,104177322203,18333458274,468317920]
    | 24 => ![1060648912252,101361651403,15980669008,541511698]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt2,rt855,rt0,rt856,rt857,rt858,rt4,rt4,rt0,rt1,rt0,rt1,rt1,rt3,rt1,rt1,rt2,rt0,rt2,(227503067,1122428),(120552157,2232310),rt1,(196529113,1314314),rt116,rt82] [rt11,rt11,rt11,rt11,rt11,rt11,rt303,rt303,rt1,rt9,rt1,rt39,rt39,rt39,rt1,rt39,rt39,rt39,(203281599,1259295),rt39,rt39,rt232,rt232,rt116,rt82],
quote90 11937 82549340756 7630020401 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt1,rt1,rt2,rt1006,rt859,rt4,rt1,rt1008,rt0,rt1,rt1,rt1,rt0,rt2,rt2,rt1,rt1,rt0,rt0,rt3,(127308655,2102504),rt1,(200537106,1281098),rt618,rt619] [rt62,rt62,rt62,rt62,rt62,rt62,rt304,rt304,rt3,rt3,rt1166,rt95,rt95,rt95,rt1,rt95,rt95,rt95,rt1,rt95,rt95,(118870460,2264619),(118870460,2264619),rt618,rt619],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [(243300991,1033160),(196210464,1316955),rt1167,(184318917,1415507),(166644505,1573952),rt860,rt1,rt1,rt1,rt0,rt3,rt0,rt0,rt0,rt0,rt9,rt2,rt1,rt0,(229552864,1110846),(124653062,2153523),rt1,(198961793,1294153),rt622,rt623] [rt63,rt63,rt63,rt63,rt63,rt63,rt305,rt305,rt3,rt3,rt1168,rt96,rt96,rt96,rt1168,rt96,rt96,rt96,rt0,rt96,rt96,(117936677,2282559),(117936677,2282559),rt622,rt623],
quote90 11937 92915508260 5863351781 130871747 2041251 0 0 0 0 0 0 [rt4,rt6,rt6,rt6,rt4,rt2,rt0,rt2,rt6,rt0,rt4,rt4,rt6,rt0,rt4,rt2,rt4,rt8,rt6,rt815,rt816,rt3,(201967007,1269247),rt466,rt467] [rt5,rt5,rt5,rt5,rt5,rt5,rt123,rt123,rt2,rt0,rt4,rt8,rt8,rt8,rt2,rt8,rt8,rt8,rt4,rt8,rt817,rt232,(119718048,2248335),rt466,rt467],
quote90 11937 92915508260 6068072839 131978186 2024579 0 0 0 0 0 0 [rt2,rt1,rt0,rt0,rt1,rt282,rt2,rt0,rt1,rt0,rt1,rt3,rt1,rt3,rt1,rt0,rt4,rt0,rt2,rt815,(129892078,2056013),(299461858,819969),(202069608,1268397),rt1176,rt1177] [rt5,rt5,rt5,rt5,rt5,rt5,rt306,rt306,rt0,rt2,rt877,rt8,rt8,rt8,rt1,rt8,rt8,rt8,rt877,rt8,(104391280,2592888),rt232,(119778866,2247167),rt1176,rt1177],
quote90 11937 99346572339 5535527809 133781347 1997409 0 0 0 0 0 0 [rt9,rt0,rt1,rt2,rt0,rt861,rt4,rt0,rt2,rt3,rt2,rt1,rt1,rt3,rt1,rt0,rt9,rt2,rt3,rt1,(130173951,2051766),rt1,(202236817,1267011),rt1178,rt1179] [rt64,rt64,rt64,rt64,rt64,rt64,rt307,rt307,rt1,rt0,rt1,rt97,rt97,rt97,rt1171,rt97,rt97,rt97,rt0,rt97,rt97,(118885462,2264331),(119877981,2245263),rt1178,rt1179],
quote90 11937 92915508260 6153590495 130871747 2041251 0 0 0 0 0 0 [rt6,rt2,rt0,rt2,rt0,rt4,rt2,rt1,rt2,rt2,rt0,rt4,rt2,rt0,rt0,rt1,rt1,rt0,rt1,rt0,rt816,rt2,(201967007,1269247),rt466,rt467] [rt5,rt5,rt5,rt5,rt5,rt5,rt123,rt123,rt1,rt2,rt4,rt8,rt8,rt8,rt0,rt8,rt8,rt8,rt0,rt8,rt817,rt232,(119718048,2248335),rt466,rt467],
quote90 11937 102036470257 5273444398 133917164 1995362 0 0 0 0 0 0 [rt2,rt3,rt2,rt1,rt1,(167123718,1568476),rt2,rt0,rt0,rt2,rt9,rt0,rt0,rt0,rt2,rt0,rt0,rt3,rt1,(231027075,1102516),(130195182,2051446),rt3,(202249411,1266907),rt1180,rt1181] [rt45,rt45,rt45,rt45,rt45,rt45,rt308,rt308,rt1,rt2,rt1,rt98,rt98,rt98,rt1,rt98,rt98,rt98,rt1,rt98,rt98,(119885446,2245119),(119885446,2245119),rt1180,rt1181],
quote90 11937 92915508260 6234243602 140498418 1896194 0 0 0 0 0 0 [rt2,rt4,rt4,rt4,rt6,rt115,rt8,rt6,rt4,rt0,rt8,rt2,rt0,rt6,rt1,rt4,rt6,rt0,rt4,rt815,(131223974,2035944),rt2,rt0,rt1182,rt1183] [rt5,rt5,rt5,rt5,rt5,rt5,rt309,rt309,rt6,rt4,rt4,rt8,rt8,rt8,rt1,rt8,rt8,rt8,rt0,rt8,(105461694,2567350),rt232,(120247199,2238169),rt1182,rt1183],
quote90 11937 105096837794 5098681074 154615124 1711409 0 0 0 0 0 0 [rt8,rt6,rt6,rt8,rt4,rt0,rt0,rt6,rt0,rt0,rt1,rt0,rt2,rt0,rt2,rt2,rt4,rt2,rt8,rt1,(133430718,2002692),rt0,rt1,(142460617,1866627),(143208206,1855362)] [rt139,rt139,rt139,rt139,rt139,rt139,rt1174,rt1174,rt1,rt0,rt1,rt203,rt203,rt203,rt1175,rt203,rt203,rt203,rt1175,rt203,rt203,(121023154,2223261),(121023154,2223261),(142460617,1866627),(143208206,1855362)],
quote90 11937 114815396869 2202075973 183603345 1421438 0 0 0 0 0 0 [rt3,rt4,rt1,rt3,rt1,rt2,rt1,rt0,rt3,rt4,rt3,rt2,rt2,rt0,rt0,rt3,rt1,rt4,rt4,(240423269,1049421),(144229961,1839966),rt3,rt1,(144147037,1841215),(144361944,1837977)] [rt93,rt93,rt93,rt93,rt93,rt93,rt818,rt818,rt3,rt1,rt591,rt99,rt99,rt99,rt591,rt99,rt99,rt99,rt591,rt99,rt99,(124636080,2153850),(124820480,2150307),(144147037,1841215),(144361944,1837977)],
quote90 11937 93155213694 6104213960 135210282 1975877 0 0 0 0 0 0 [rt4,rt12,rt2,rt8,rt6,rt1087,rt0,rt2,rt10,rt2,rt8,rt2,rt0,rt3,rt0,rt4,rt2,rt0,rt1,(224496792,1139416),(130397324,2048400),rt1,(202369323,1265913),rt1184,rt1185] [rt70,rt70,rt70,rt70,rt70,rt70,rt310,rt310,rt8,rt8,rt1,rt100,rt100,rt100,rt2,rt100,rt100,rt100,rt1,rt100,rt100,(116583792,2308551),(119956525,2243754),rt1184,rt1185],
quote90 11937 93774829179 6060318359 142849641 1860765 0 0 0 0 0 0 [rt0,rt1,rt0,(255397916,974895),rt0,(170265251,1532578),rt3,rt0,rt1,rt3,rt0,rt3,rt0,rt1,rt3,rt1,rt2,rt1,rt1,(224952388,1136841),(132682336,2013969),rt3,(203724805,1256790),(142343749,1868388),(143128253,1856567)] [rt10,rt10,rt10,rt10,rt10,rt10,rt819,rt819,rt3,rt3,rt1,rt101,rt101,rt101,rt820,rt101,rt101,rt101,rt820,rt101,rt101,(116814137,2304125),(120760002,2228317),(142343749,1868388),(143128253,1856567)],
quote90 11937 104176531609 3329511976 148390884 1782532 0 0 0 0 0 0 [rt3,rt2,rt0,rt3,(251143221,989854),(185186385,1408318),rt3,rt1,rt1,rt2,rt3,rt0,rt1,rt4,rt1,rt3,rt0,rt1,rt0,(232600637,1093624),(132457736,2017353),rt1,(203591571,1257543),rt1186,rt1187] [rt35,rt35,rt35,rt35,rt35,rt35,rt464,rt464,rt1,rt3,rt821,rt102,rt102,rt102,rt0,rt102,rt102,rt102,rt821,rt102,rt102,(120681025,2229834),(120681025,2229834),rt1186,rt1187],
quote90 11937 101360793916 2420822512 129347411 2064221 0 0 0 0 0 0 [rt1,rt3,rt3,rt1096,(218913230,1170966),(161420837,1633642),rt3,rt0,rt3,rt0,rt0,rt1,rt2,rt2,rt2,rt9,rt0,rt2,rt4,(230530258,1105323),(129480832,2062210),rt3,(201825654,1270419),(141843800,1875921),(142786220,1861721)] [rt92,rt92,rt92,rt92,rt92,rt92,rt1172,rt1172,rt3,rt3,rt1,rt202,rt202,rt202,rt1,rt202,rt202,rt202,rt1,rt202,rt202,(119634260,2249945),(119634260,2249945),(141843800,1875921),(142786220,1861721)],
quote90 11937 96251200303 4233839110 148766228 1778243 0 0 0 0 0 0 [rt1,rt3,rt3,rt0,rt4,rt4,rt1,rt3,rt0,rt1,rt3,rt0,rt2,rt4,rt2,rt3,rt2,rt0,rt1,(226773234,1126552),(132516410,2016469),rt3,(203626377,1257346),rt1188,rt1189] [rt29,rt29,rt29,rt29,rt29,rt29,rt311,rt311,rt1,rt1,rt1,rt103,rt103,rt103,rt878,rt103,rt103,rt103,rt1,rt103,rt103,(117734741,2286439),(120701657,2229438),rt1188,rt1189]]
private theorem success : checkAll pk1_18_2_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨15541570898912952,34012566609850280,29368562569653792,41597233594789712,24201234611316188,37921920749890448,36128917279954632,43607278732727480⟩,⟨15541569641599852,30614385438423604,24943923977703624,36552887587469104,21340451591869876,33817479283541088,29877942007373456,38891117511986384⟩,⟨11210424890819632,23624161769871536,21625445758412512,28954057797689104,19330172297462964,26970286038776316,25048431649684216,31408434981186456⟩,⟨11210416120428520,22339222340069788,21625436988021400,28195473395162348,18926112131315180,26179458477617680,25048422879293104,30750110076481960⟩,⟨9013140396939394,20923612122741020,20678608265747524,26774642770250048,17382764525215178,24814649486628384,24067829385531852,29303958795021964⟩,⟨9013136441159754,20923608166961380,18345510736206260,25604432684968600,16431666918495108,24372482194043364,22232482716611304,28087722489768720⟩,⟨6688255723235738,18707076218035260,18345501552395688,24253547891859204,15522036619402056,22572573220000608,21933475688154188,26786944663537848⟩,⟨6688255407804274,18707075902603796,16888345508319248,23560238617199748,14785887895956734,22250448154405364,20778403824061248,26035155475958848⟩,⟨1788376670101255,17631684162325580,15431160160136542,22703026983264964,11539287216905556,21276051018445456,18973296910306792,24886446727047488⟩,⟨1788376547001827,15846522631651582,15431160037037114,21883661584320080,11539287093806128,20178950748693648,18973296787207364,24220176202061784⟩,⟨1788376216365927,15846522301015682,15431159706401214,21883661253684180,11539286763170228,20178950418057748,18973296456571464,24220175871425884⟩,⟨1788367064030395,14105980776294942,15431150554065682,21084770957399328,11539277610834696,19109268622736140,18973287304235932,23570553077251232⟩,⟨1788365694093783,14105979406358330,13157351935789854,19921637890611984,10816986570764432,18738653338248328,17395252290366328,22611791971738636⟩,⟨1788365297441175,9062898033307556,8609757042458817,13916480159927126,7205537823443564,12922376315833322,12302270180507304,16656851284186288⟩,⟨7461629648,4824757160653566,3816181496716669,8640931195740587,4790489840999917,9666997145043484,8606663876086939,13483171180130504⟩]
private theorem credit : claim92 pk1_18_2_2_0 mn introIndices startCap (flat92 44803323216105696) qs92 = true := by decide +kernel
private theorem amount : price pk1_18_2_2_0 lg 44803323216105696 ≤ 96484290070127412 := by decide +kernel
theorem cert : Cert pk1_18_2_2_0 vx1 96484290070127412 := approve _ lg mn tickets _ success 44803323216105696 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_18_2_2_0 96484290070127412 ≤ 100185499657569408 := by decide +kernel
end pk1_18_2_2_0_v
namespace pk1_22_18_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![404182467252,53261469574,2406452918,272057805],
vx0,
![3974286085693,55149279612,39214015489,0],
![0,143269376782,0,0],
vx0,
![0,0,0,726819071],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,51424248797,0],
![0,569542582447,0,2249245292],
![8927508122699,0,74831249652,0],
![0,19838015934,3712492153,0],
![30506618134902,469357126939,27250259675,0],
![22856032845581,128541063795,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1886732042879,111149146761,21550214506,395586813]
  | some i => match i.val with
    | 1 => ![339162340583,51041102788,8669967013,546762948]
    | 3 => ![738978220801,68555896665,13236652600,259662526]
    | 4 => ![598187407801,55423529064,11628541545,311080623]
    | 5 => vx16
    | 7 => vx16
    | 9 => ![1464553860384,113634233457,16728106843,515607892]
    | 10 => vx16
    | 12 => ![1489031286174,115557309591,17007687210,506774108]
    | 13 => ![1415604036873,104247266786,16578821642,534984929]
    | 15 => ![1580584564404,123228190989,20525432650,476441484]
    | 16 => ![2242136263645,132497514735,23545483332,359572024]
    | 17 => vx16
    | 18 => ![1506177476214,109985092917,17203530650,501093238]
    | 23 => ![1701400406873,124193579751,19433361322,441215106]
    | 24 => ![1537289548873,120408464463,17558891962,490785614]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt833,rt4,rt2,rt283,rt284,rt285,rt893,rt894,rt4,rt3,rt0,rt1,rt0,rt3,rt9,rt2,rt0,rt0,rt1,rt1,(98363599,2765391),rt3,rt593,rt233,rt141] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt1,rt1,(218208617,1174948),rt468,rt468,rt468,(218208617,1174948),rt468,rt468,rt468,(218208617,1174948),rt468,rt468,rt40,rt40,rt233,rt141],
quote90 11937 68555100866 7902554073 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt0,rt1,rt1,rt864,rt835,rt493,rt898,rt899,rt0,rt0,rt2,rt0,rt0,rt1,rt1,rt1,rt1,rt4,rt1,rt3,(105985527,2554853),rt0,rt1146,rt460,rt461] [rt32,rt32,rt32,rt32,rt32,rt32,rt354,rt354,rt4,rt4,rt1,rt469,rt469,rt469,(235117011,1079405),rt469,rt469,rt469,(235117011,1079405),rt469,rt469,rt1147,rt1148,rt460,rt461],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [rt355,rt0,rt2,rt0,rt494,rt286,(178611738,1462806),rt901,rt0,rt4,rt1,rt4,rt2,rt0,rt0,rt1,rt2,rt0,rt1,rt1,(103301544,2622158),rt1,(162237005,1624315),rt799,rt800] [rt13,rt13,rt13,rt13,rt13,rt13,rt356,rt356,rt1,rt0,rt1,rt470,rt470,rt470,rt1,rt470,rt470,rt470,(229162895,1113049),rt470,rt470,(114861553,2343087),(115048307,2338631),rt799,rt800],
quote90 11937 104246347963 5460985490 137025368 1948527 0 0 0 0 0 0 [rt2,rt6,rt2,rt8,rt4,rt48,rt0,rt430,rt8,rt0,rt0,rt1,rt0,rt1,rt4,rt6,rt6,rt6,rt6,rt0,rt880,rt3,rt229,rt71,rt79] [rt5,rt5,rt5,rt5,rt5,rt5,rt126,rt126,rt4,rt2,rt1,rt37,rt37,rt37,rt0,rt37,rt37,rt37,rt1,rt37,rt37,rt40,rt208,rt71,rt79],
quote90 11937 104246347963 5689478504 137025368 1948527 0 0 0 0 0 0 [rt2,rt2,rt1,rt0,rt0,rt48,rt0,rt430,rt3,rt0,rt0,rt3,rt2,rt3,rt0,rt0,rt1,rt1,rt4,(227558845,1122113),rt880,(269537157,925183),rt229,rt71,rt79] [rt5,rt5,rt5,rt5,rt5,rt5,rt126,rt126,rt3,rt3,rt1,rt37,rt37,rt37,(245033932,1023368),rt37,rt37,rt37,(245033932,1023368),rt37,rt37,rt40,rt208,rt71,rt79],
quote90 11937 113633410954 5014531186 141763546 1877131 0 0 0 0 0 0 [rt0,rt0,rt1,rt0,rt1,rt863,rt1,(118114514,2279142),rt1,rt3,rt0,rt9,rt0,rt3,rt1,rt0,rt9,rt2,rt3,(234461041,1083112),(111389017,2425935),rt1,(167034541,1569495),rt1151,rt1152] [rt67,rt67,rt67,rt67,rt67,rt67,(79029697,3472722),(79029697,3472722),rt1,rt9,rt1,rt471,rt471,rt471,(247104048,1011671),rt471,rt471,rt471,rt1,rt471,rt471,(116345123,2313136),(118450419,2272689),rt1151,rt1152],
quote90 11937 104246347963 5784926364 137025368 1948527 0 0 0 0 0 0 [rt4,rt1,rt4,rt0,rt1,rt6,rt1,rt430,rt2,rt6,rt0,rt8,rt4,rt1,rt2,rt2,rt2,rt1,rt2,rt0,rt880,rt1,rt2,rt71,rt79] [rt5,rt5,rt5,rt5,rt5,rt5,rt126,rt126,rt0,rt1,(245033932,1023368),rt37,rt37,rt37,rt2,rt37,rt37,rt37,rt0,rt37,rt37,rt40,rt208,rt71,rt79],
quote90 11937 115556502251 4759631530 144132871 1841429 0 0 0 0 0 0 [rt0,rt4,rt2,rt2,rt0,rt2,rt0,(119840319,2245986),rt0,rt1,rt3,rt0,rt9,rt2,rt2,rt0,rt4,rt3,rt1,rt1,(111855645,2414802),rt1,(167311347,1566332),rt1154,rt1155] [rt68,rt68,rt68,rt68,rt68,rt68,(80064858,3423588),(80064858,3423588),rt0,rt2,rt1,rt472,rt472,rt472,(248139209,1005822),rt472,rt472,rt472,(248139209,1005822),rt472,rt472,(116953640,2301445),(118646712,2268918),rt1154,rt1155],
quote90 11937 104246347963 5874944811 140498418 1896194 0 0 0 0 0 0 [rt0,rt6,rt2,rt4,rt8,rt115,rt4,rt8,rt4,rt4,rt6,rt6,rt4,rt2,rt0,rt6,rt8,rt1,rt0,(227558845,1122113),rt880,rt0,rt229,rt71,rt79] [rt5,rt5,rt5,rt5,rt5,rt5,rt126,rt126,rt8,rt4,rt6,rt37,rt37,rt37,rt6,rt37,rt37,rt37,rt2,rt37,rt37,rt40,rt208,rt71,rt79],
quote90 11937 123227388794 4399994717 173944274 1501488 0 0 0 0 0 0 [rt4,rt4,rt4,rt2,rt0,rt1,rt1,rt8,rt0,rt0,rt0,rt1,rt12,rt0,rt4,rt0,rt6,rt10,rt4,rt1,(113600978,2373162),rt1,(168346689,1554501),rt804,rt805] [rt34,rt34,rt34,rt34,rt34,rt34,rt1048,rt1048,rt0,rt2,rt0,rt473,rt473,rt473,rt1,rt473,rt473,rt473,rt1,rt473,rt473,rt806,rt806,rt804,rt805],
quote90 11937 132496626624 1147473086 199537918 1289379 0 0 0 0 0 0 [rt3,rt1,rt9,rt4,rt0,rt0,rt1,(160197081,1647625),rt1,rt4,rt1,rt0,rt2,rt0,rt0,rt1,rt1,rt1,rt2,(248330941,1004738),(126212535,2123563),rt3,(175827937,1485877),rt807,rt808] [rt94,rt94,rt94,rt94,rt94,rt94,(111914010,2413410),(111914010,2413410),rt0,rt2,rt3,rt474,rt474,rt474,rt1,rt474,rt474,rt474,rt1,rt474,rt474,(122313945,2198463),(124686144,2152888),rt807,rt808],
quote90 11937 104246347963 5738634769 137025368 1948527 0 0 0 0 0 0 [rt1,rt2,rt2,rt8,rt8,rt48,rt1,rt430,rt2,rt1,rt4,rt0,rt0,rt0,rt0,rt6,rt2,rt1,rt1,(227558845,1122113),rt880,rt1,rt229,rt71,rt79] [rt5,rt5,rt5,rt5,rt5,rt5,rt126,rt126,rt10,rt6,rt1,rt37,rt37,rt37,rt0,rt37,rt37,rt37,rt0,rt37,rt37,rt40,rt208,rt71,rt79],
quote90 11937 109984263872 5522167832 145792562 1816420 0 0 0 0 0 0 [rt0,rt2,rt1,rt0,rt2,rt4,(245124749,1022855),(121049229,2222760),rt3,rt3,rt2,rt3,rt2,rt1,rt1,rt3,rt1,rt1,rt2,(231777867,1098273),(112182513,2407004),rt1,(167505247,1564116),rt1159,rt1160] [rt69,rt69,rt69,rt69,rt69,rt69,(80789979,3391739),(80789979,3391739),rt9,rt1,rt1,rt475,rt475,rt475,(248864329,1001724),rt475,rt475,rt475,(248864329,1001724),rt475,rt475,(115190436,2335320),(118784214,2266276),rt1159,rt1160],
quote90 11937 124192790546 2226277625 164689428 1596292 0 0 0 0 0 0 [rt9,rt2,rt1,rt0,rt3,rt0,rt4,(134813614,1981854),rt1,rt2,rt3,rt0,rt2,rt2,rt0,rt3,rt0,rt0,rt0,rt1,(115904163,2321608),rt3,(169712952,1538889),rt809,rt810] [rt16,rt16,rt16,rt16,rt16,rt16,rt1057,rt1057,rt2,rt2,rt3,rt476,rt476,rt476,rt3,rt476,rt476,rt476,rt1,rt476,rt476,(119686391,2248943),(120349780,2236198),rt809,rt810],
quote90 11937 120407569923 1179902497 148804093 1777810 0 0 0 0 0 0 [rt3,rt3,rt3,rt3,rt1,rt854,rt0,(123242814,2180617),rt9,rt0,rt1,rt0,rt0,rt0,rt0,rt1,rt2,rt2,rt0,(239442000,1054966),(112775620,2392854),rt0,(167857082,1560096),rt811,rt812] [rt17,rt17,rt17,rt17,rt17,rt17,rt1061,rt1061,rt3,rt1,(250180071,994289),rt477,rt477,rt477,(250180071,994289),rt477,rt477,rt477,(250180071,994289),rt477,rt477,(118488647,2271955),(119033713,2261483),rt811,rt812],
quote90 11937 111148243673 4354192845 182628866 1429514 0 0 0 0 0 0 [rt1,rt1,rt1,rt0,rt0,rt1,rt2,(147880611,1788363),rt2,rt2,rt3,rt2,rt1,rt0,rt0,rt0,rt0,rt1,rt0,(232633727,1093437),(119437253,2253730),rt3,(171808800,1519186),rt813,rt814] [rt18,rt18,rt18,rt18,rt18,rt18,rt1065,rt1065,rt2,rt0,rt1,rt478,rt478,rt478,rt1,rt478,rt478,rt478,rt3,rt478,rt478,(115558750,2328244),(121836024,2207645),rt813,rt814]]
private theorem success : checkAll pk1_22_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23201173316086160,41672169027023488,37028164986827008,49256836011962928,31860837028489396,45581523167063648,43788519697127840,51266881149900688⟩,⟨23201173088221284,38273988885045040,32603527424325052,44212491034090544,29000055038491308,41477082730162520,37537545453994880,46550720958607816⟩,⟨15838140437690920,30261630511840964,29285048931301992,36613660970578600,26939555432523392,34629889211665796,32708034822573692,39068038154075936⟩,⟨15838128314281848,28768660643914604,29285036807892920,35855073215033876,25250265133723784,33833860083047248,32708022699164620,38409709896353472⟩,⟨13442139865393156,27123863766381132,28062577659491664,34301570684730036,23448477069789924,32168721192681824,31594649485854112,36935779442448624⟩,⟨12471085825609662,27123861715373988,25138488049664816,32866027250053100,22311391245555764,31595439888685968,29416898758228524,35628236367461408⟩,⟨11073701618406234,24396987115723608,25138475330845016,31427929881833688,21272199288333364,29446855815484440,29087777523365360,34238119599177612⟩,⟨11073700263581182,24396985760898556,23380377261965116,30549060681244876,20422323127681052,29026032069012652,27716624586894976,33381697805545408⟩,⟨6347801900035374,23364739882330572,21622266256536692,29492814085979256,16931161979449332,27841556271060100,25646341724456688,32055792738544476⟩,⟨6347801304416126,21447337823917496,21622265660917444,28605991199718592,16931161383830084,26612215473569216,25646341128837440,31333600479366044⟩,⟨6347801110696078,21447337630197448,21622265467197396,28605991005998544,16931161190110036,26612215279849168,25646340935117392,31333600285645996⟩,⟨5837623109065619,19577858102687892,21622252365911816,27741326171337580,16815294558235366,25413595481738744,25646327833831812,30629450312390208⟩,⟨5837618766180047,19577853759802320,18991476480218544,25209216030307756,16002129367263146,24981314295960516,23790558083423748,29509811422614400⟩,⟨5837618392792895,13952322392649528,11506782578739052,19179057113907648,11936324753442754,18363961012902084,17897084942629812,22565399436062808⟩,⟨8251289460,5576558349548748,5849130338320999,11425680436580286,7409207558515220,13046443060688236,13258329645546760,18895565147719776⟩]
private theorem credit : claim92 pk1_22_18_0_0 mn introIndices startCap (flat92 52462927913418152) qs92 = true := by decide +kernel
private theorem amount : price pk1_22_18_0_0 lg 52462927913418152 ≤ 100905383041973383 := by decide +kernel
theorem cert : Cert pk1_22_18_0_0 vx1 100905383041973383 := approve _ lg mn tickets _ success 52462927913418152 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_22_18_0_0 100905383041973383 ≤ 104807480217239159 := by decide +kernel
end pk1_22_18_0_0_v
namespace pk1_22_22_4_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,11274271547,2695569068,235108990],
vx0,
![3805495466325,271839033202,36219645262,0],
![0,0,4551045490,0],
![0,0,124409707037,0],
![0,0,0,921425580],
![0,0,0,2091587597],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![9500481209319,538109403666,0,0],
![0,19838015934,3712492153,0],
![30506618134902,597898190734,27250259675,0],
vx15] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1886732041115,111149146761,21550214506,395586814]
  | some i => match i.val with
    | 1 => ![339162324440,51041096714,8669966981,546762990]
    | 3 => ![738978223659,59395480719,13236652599,259662526]
    | 4 => ![598187407801,55423529064,11628541544,303476355]
    | 5 => vx26
    | 7 => vx26
    | 9 => ![1443388930674,113883189279,19083447645,523985996]
    | 10 => ![1415604036873,104247189801,16169001762,534984794]
    | 12 => ![1461302587494,116462236731,19353742896,516894832]
    | 13 => ![1415604036873,104247189801,16578821642,534984794]
    | 15 => ![1580584564404,123228190989,20525432664,477467073]
    | 16 => ![2242136263645,132497514735,23545483331,359572024]
    | 17 => vx26
    | 18 => ![1491731330754,106915863279,18090835008,505879480]
    | 23 => ![1701400406873,124193579751,19433361321,441215106]
    | 24 => ![1537289548873,120408464463,17558891961,490785614]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt833,rt351,rt0,rt283,rt284,rt285,(145243508,1824693),(71725160,3841167),rt0,rt1,rt0,rt2,rt3,rt0,rt3,rt4,rt1,rt4,rt9,rt1,(87440671,3123235),rt3,rt593,rt233,rt141] [rt11,rt11,rt11,rt11,rt11,rt11,rt1115,rt1115,rt2,rt0,rt3,rt479,rt479,rt479,rt1,rt479,rt479,rt479,rt3,rt479,rt479,rt40,rt40,rt233,rt141],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt2,rt834,rt2,rt864,rt835,rt493,(202327078,1266263),(99914577,2720402),rt2,rt2,rt2,rt3,rt2,rt3,rt0,rt2,rt2,rt0,rt0,(258533998,963869),(95062600,2861141),rt1,rt1146,rt460,rt461] [rt32,rt32,rt32,rt32,rt32,rt32,(71620153,3846902),(71620153,3846902),rt3,rt1,rt1,rt480,rt480,rt480,rt3,rt480,rt480,rt480,rt1,rt480,rt480,rt1147,rt1148,rt460,rt461],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [rt355,rt0,rt1,rt0,rt494,rt286,rt0,(89987966,3034953),rt1,rt1,rt0,rt1,rt2,rt1,rt0,rt0,rt0,rt2,rt1,rt3,(92378616,2952100),rt3,(162237005,1624315),rt799,rt800] [rt13,rt13,rt13,rt13,rt13,rt13,rt1118,rt1118,rt3,(310947943,779585),(323528692,735352),rt481,rt481,rt481,rt3,rt481,rt481,rt481,rt0,rt481,rt481,(114861553,2343087),(115048307,2338631),rt799,rt800],
quote90 11937 104246347963 5460985490 137025368 1948527 0 0 0 0 0 0 [rt0,rt4,rt6,rt6,rt6,rt48,rt2,rt446,rt8,rt2,rt2,rt0,rt6,rt2,rt4,rt2,rt4,rt2,rt6,rt0,rt881,rt1,rt229,rt71,rt79] [rt5,rt5,rt5,rt5,rt5,rt5,rt127,rt127,rt0,rt0,rt2,rt38,rt38,rt38,rt4,rt38,rt38,rt38,rt0,rt38,rt38,rt40,rt208,rt71,rt79],
quote90 11937 104246347963 5689478504 137025368 1948527 0 0 0 0 0 0 [rt0,rt2,rt1,rt4,rt1,rt48,rt2,rt446,rt2,rt2,rt2,rt3,rt2,rt0,rt0,rt2,rt0,rt1,rt0,rt3,rt881,rt1,rt229,rt71,rt79] [rt5,rt5,rt5,rt5,rt5,rt5,rt127,rt127,rt0,rt4,rt3,rt38,rt38,rt38,rt3,rt38,rt38,rt38,rt3,rt38,rt38,rt40,rt208,rt71,rt79],
quote90 11937 113882332879 5005453777 161724062 1630177 0 0 0 0 0 0 [rt9,rt0,rt2,rt2,rt0,(192762036,1345534),rt2,(134438323,1987509),rt2,rt4,rt0,rt0,rt2,rt1,rt3,rt0,rt3,rt1,rt3,rt1,(100062611,2716108),(270045873,923394),(166795195,1572230),(134726514,1983167),(138721010,1922976)] [rt822,rt822,rt822,rt822,rt822,rt822,(96367263,2823297),(96367263,2823297),rt0,rt0,rt3,rt482,rt482,rt482,rt3,rt482,rt482,rt482,rt0,rt482,rt482,(116423889,2311623),(118280690,2275950),(134726514,1983167),(138721010,1922976)],
quote90 11937 104246347963 5784926364 137025368 1948527 0 0 0 0 0 0 [rt10,rt0,rt0,rt1,rt2,rt6,rt1,rt446,rt0,rt6,rt0,rt2,rt1,rt2,rt0,rt2,rt0,rt0,rt1,rt3,rt881,rt2,rt229,rt71,rt79] [rt5,rt5,rt5,rt5,rt5,rt5,rt127,rt127,rt2,rt0,rt6,rt38,rt38,rt38,rt6,rt38,rt38,rt38,rt2,rt38,rt38,rt40,rt208,rt71,rt79],
quote90 11937 116461340209 4725244230 164014699 1604002 0 0 0 0 0 0 [rt0,rt0,rt2,rt0,rt0,rt0,rt0,(136106812,1962368),rt0,rt0,rt3,rt0,rt3,rt1,rt0,rt0,rt2,rt1,rt4,rt0,(100404109,2706203),rt3,(166997773,1569915),(134779843,1982363),(138757494,1922427)] [rt823,rt823,rt823,rt823,rt823,rt823,(97563260,2788606),(97563260,2788606),rt2,rt0,rt1,rt483,rt483,rt483,rt0,rt483,rt483,rt483,rt0,rt483,rt483,(117239955,2295945),(118424346,2273190),(134779843,1982363),(138757494,1922427)],
quote90 11937 104246347963 5874944811 140498418 1896194 0 0 0 0 0 0 [rt2,rt2,rt4,rt0,rt8,rt115,rt4,rt12,rt6,rt0,rt8,rt2,rt0,rt2,rt2,rt4,rt8,rt0,rt4,rt4,rt881,rt1,rt229,rt71,rt79] [rt5,rt5,rt5,rt5,rt5,rt5,rt127,rt127,rt2,rt6,rt2,rt38,rt38,rt38,rt0,rt38,rt38,rt38,rt0,rt38,rt38,rt40,rt208,rt71,rt79],
quote90 11937 123227388794 4399994717 173944274 1501488 0 0 0 0 0 0 [rt4,rt6,rt4,rt6,rt0,rt0,rt0,rt4,rt0,rt2,rt2,rt1,rt4,rt2,rt10,rt0,rt4,rt4,rt12,rt2,(102678051,2640244),rt1,(168346689,1554501),rt804,rt805] [rt34,rt34,rt34,rt34,rt34,rt34,(102747728,2638223),(102747728,2638223),rt1,rt2,rt2,rt484,rt484,rt484,rt1,rt484,rt484,rt484,rt1,rt484,rt484,rt806,rt806,rt804,rt805],
quote90 11937 132496626624 1147473086 199537918 1289379 0 0 0 0 0 0 [rt3,rt1,rt3,rt1,rt0,rt0,rt1,(161981749,1627232),rt1,rt1,rt2,rt3,rt0,rt1,rt0,rt0,rt0,rt0,rt4,rt3,(115289607,2333415),rt1,(175827937,1485877),rt807,rt808] [rt94,rt94,rt94,rt94,rt94,rt94,(116110781,2317638),(116110781,2317638),rt3,rt0,rt9,rt485,rt485,rt485,rt0,rt485,rt485,rt485,rt1,rt485,rt485,(122313945,2198463),(124686144,2152888),rt807,rt808],
quote90 11937 104246347963 5738634769 137025368 1948527 0 0 0 0 0 0 [rt0,rt2,rt0,rt4,rt10,rt48,rt2,rt446,rt4,rt1,rt2,rt2,rt1,rt0,rt6,rt8,rt2,rt2,rt0,rt0,rt881,rt1,rt229,rt71,rt79] [rt5,rt5,rt5,rt5,rt5,rt5,rt127,rt127,rt4,rt4,rt4,rt38,rt38,rt38,rt0,rt38,rt38,rt38,rt0,rt38,rt38,rt40,rt208,rt71,rt79],
quote90 11937 106915012401 5624066469 153312090 1726299 0 0 0 0 0 0 [rt0,rt0,rt0,rt3,rt0,(182735645,1428629),rt3,(128311084,2083245),rt0,rt3,rt1,rt0,rt0,rt0,rt1,rt0,rt0,rt0,rt1,rt3,(100984189,2689377),rt1,(167341880,1565983),(134870429,1980998),(138819467,1921493)] [rt824,rt824,rt824,rt824,rt824,rt824,(91975172,2966083),(91975172,2966083),rt0,rt1,rt1,rt486,rt486,rt486,rt1,rt486,rt486,rt486,rt3,rt486,rt486,(114005080,2363521),(118668365,2268502),(134870429,1980998),(138819467,1921493)],
quote90 11937 124192790546 2226277625 164689428 1596292 0 0 0 0 0 0 [rt0,rt0,rt3,rt1,rt3,(196296513,1316242),rt0,(136598281,1954962),rt0,rt0,rt0,rt9,rt0,rt0,rt0,rt0,rt1,rt2,rt0,rt3,(104981236,2578813),rt3,(169712952,1538889),rt809,rt810] [rt16,rt16,rt16,rt16,rt16,rt16,rt1134,rt1134,rt9,rt3,rt3,rt487,rt487,rt487,rt3,rt487,rt487,rt487,rt3,rt487,rt487,(119686391,2248943),(120349780,2236198),rt809,rt810],
quote90 11937 120407569923 1179902497 148804093 1777810 0 0 0 0 0 0 [rt3,rt3,rt9,rt3,rt1,rt0,rt3,(125027481,2146330),rt0,rt3,rt0,rt3,rt0,rt1,rt1,rt0,rt1,rt1,rt1,rt3,(101852693,2664184),rt3,(167857082,1560096),rt811,rt812] [rt17,rt17,rt17,rt17,rt17,rt17,rt1138,rt1138,rt2,rt1,rt9,rt488,rt488,rt488,rt0,rt488,rt488,rt488,rt1,rt488,rt488,(118488647,2271955),(119033713,2261483),rt811,rt812],
quote90 11937 111148243673 4354192845 182628866 1429514 0 0 0 0 0 0 [rt3,rt2,rt0,rt2,rt2,rt0,rt1,(149665279,1767970),rt0,rt0,rt0,rt3,rt4,rt3,rt0,rt0,rt2,rt0,rt2,rt3,(108514325,2494520),rt1,rt0,rt813,rt814] [rt18,rt18,rt18,rt18,rt18,rt18,rt1142,rt1142,rt1,rt3,rt3,rt489,rt489,rt489,rt3,rt489,rt489,rt489,rt3,rt489,rt489,(115558750,2328244),(121836024,2207645),rt813,rt814]]
private theorem success : checkAll pk1_22_22_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23201147798458548,41672143509395872,37028139469199392,49256810494335312,31860811510861784,45581497649436048,43788494179500224,51266855632273088⟩,⟨23201147554604104,38273963351427864,32603501890707872,44212465500473360,29000029504874128,41477057196545336,37537519920377704,46550695424990632⟩,⟨22185840482280144,29528697328393068,29285023397773732,36613635437050336,26939529898995132,34629863678137536,32708009289045432,39068012620547680⟩,⟨15838108818271820,28768641147904576,29285017311882892,35855053719023844,25250245637713756,33833840587037220,32708003203154592,38409690400343448⟩,⟨13442126784175690,27123850685163672,28062564578274200,34301557603512572,23448463988572460,32168708111464360,31594636404636648,36935766361231152⟩,⟨12471071421180624,27123847310944888,25138473645235712,32866012845624008,22311376841126768,31595425484256864,29416884353799424,35628221963032304⟩,⟨11073693574636040,24396979071953428,25138467287074820,31427921838063496,21272191244563172,29446847771714264,29087769479595168,34238111555407408⟩,⟨11073688713429096,24396974210746484,23380365711813028,30549049131092792,20422311577528968,29026020518860580,27716613036742872,33381686255393288⟩,⟨6347797591365584,23364735573660820,21622261947866924,29492809777309500,16931157670779536,27841551962390352,25646337415786912,32055788429874700⟩,⟨6347796995745576,21447333515246988,21622261352246916,28605986891048076,16931157075159528,26612211164898700,25646336820166904,31333596170695508⟩,⟨6347796802129576,21447333321630988,21622261158630916,28605986697432076,16931156881543528,26612210971282700,25646336626550904,31333595977079508⟩,⟨5837625280101963,19577860273724256,21622254536948168,27741328342373948,16815296729271710,25413597652775104,25646330004868156,30629452483426552⟩,⟨5837618762340255,19577853755962548,18991476476378760,25209216026467964,16002129363423354,24981314292120740,23790558079583956,29509811418774616⟩,⟨1391317504118689,13952322388929446,13729933017495906,19179057110187564,11936324749722662,18363961009182004,17897084938909720,22565399432342720⟩,⟨8247597584,5576558345856872,5849130334629123,11425680432888410,7409207554823344,13046443056996360,13258329641854884,18895565144027900⟩]
private theorem credit : claim92 pk1_22_22_4_0 mn introIndices startCap (flat92 52462900949429808) qs92 = true := by decide +kernel
private theorem amount : price pk1_22_22_4_0 lg 52462900949429808 ≤ 95663451106979869 := by decide +kernel
theorem cert : Cert pk1_22_22_4_0 vx1 95663451106979869 := approve _ lg mn tickets _ success 52462900949429808 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_22_22_4_0 95663451106979869 ≤ 99565548282245645 := by decide +kernel
end pk1_22_22_4_0_v
namespace pk1_26_10_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![624884060127,108455901454,2494815588,437015400],
![0,0,27505073039,0],
![1922501669858,73345728531,0,455531708],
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
![0,205934405,351172776,2137707925],
![13885906402655,715706721017,141281980462,0],
vx0,
![29925221619630,416450758066,38806145830,0],
![22461283544191,124793871608,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1886732028701,111149127165,21550214583,395587168]
  | some i => match i.val with
    | 1 => ![339162338038,51041100438,8669967104,546762873]
    | 3 => ![738978221254,59395480719,13236652540,259662526]
    | 4 => ![579802640462,54741731620,11418553598,328538437]
    | 5 => vx17
    | 7 => vx17
    | 9 => ![1463146877359,104808337773,16884676491,516164854]
    | 10 => vx17
    | 12 => ![1487166366830,105108699210,17165472207,507391946]
    | 13 => ![1415603838091,104247341571,16578821661,534984794]
    | 15 => ![1580584617380,106276758926,20523160088,476441484]
    | 16 => ![2128379949539,116786874736,24310309095,348047414]
    | 17 => vx17
    | 18 => ![1503658204190,105314887068,17358267411,501928058]
    | 23 => ![1701400457539,107807336589,19433360967,441215106]
    | 24 => ![1537289599539,105529484692,17558891304,492281135]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(187291983,1390868),(151041910,1752239),rt0,rt862,rt726,rt727,rt2,rt728,rt1,rt3,rt2,rt3,rt0,rt3,rt3,rt1,rt0,rt2,rt0,rt984,rt985,rt3,rt911,rt116,rt82] [rt24,rt24,rt24,rt24,rt24,rt24,rt157,rt157,(216071643,1187023),rt1,rt251,rt25,rt25,rt25,rt251,rt25,rt25,rt25,rt251,rt25,rt25,rt382,rt382,rt116,rt82],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt1,rt852,rt1,rt853,rt729,rt730,rt1,rt540,rt0,rt0,rt1,rt0,rt2,rt0,rt0,rt1,rt0,rt0,rt4,(103367426,2620247),(71814022,3836313),(293150511,842159),(199631143,1288606),rt352,rt353] [rt42,rt42,rt42,rt42,rt42,rt42,rt158,rt158,rt986,rt986,rt733,rt72,rt72,rt72,rt733,rt72,rt72,rt72,rt733,rt72,(89509013,3051552),(118333440,2274936),(118333440,2274936),rt352,rt353],
quote90 11937 54740946090 8045946900 169532929 1540946 169532929 1540946 119793929 2246877 98005851 2775768 [rt1,rt0,rt0,rt1034,rt735,rt736,rt2,rt737,rt0,rt0,(217077678,1181338),rt0,rt0,rt0,rt0,rt2,rt1,rt4,rt0,(99089546,2744334),(68779563,4010333),rt3,(197831084,1303524),(141165873,1886136),(142322427,1868709)] [rt43,rt43,rt43,rt43,rt43,rt43,rt252,rt252,rt1,rt1,rt738,rt73,rt73,rt73,rt738,rt73,rt73,rt73,rt738,rt73,(85726863,3190265),(117266437,2295436),(117266437,2295436),(141165873,1886136),(142322427,1868709)],
quote90 11937 104246347963 5460985490 137025368 1948527 0 0 0 0 0 0 [rt0,rt4,rt6,rt8,rt8,rt2,rt0,rt4,rt2,rt0,rt8,rt0,rt8,rt0,rt4,rt10,rt6,rt10,rt4,rt422,rt301,rt3,rt882,rt319,rt320] [rt5,rt5,rt5,rt5,rt5,rt5,rt26,rt26,rt6,rt4,rt61,rt22,rt22,rt22,rt61,rt22,rt22,rt22,rt61,rt22,rt302,rt321,rt321,rt319,rt320],
quote90 11937 104246347963 5689478504 137025368 1948527 0 0 0 0 0 0 [rt4,rt2,rt2,rt1,rt0,rt4,rt0,rt0,rt2,rt0,rt2,rt1,rt0,rt1,rt1,rt0,rt0,rt4,rt1,rt422,rt301,rt3,rt882,rt319,rt320] [rt5,rt5,rt5,rt5,rt5,rt5,rt26,rt26,rt3,rt3,rt61,rt22,rt22,rt22,rt61,rt22,rt22,rt22,rt61,rt22,rt302,rt321,rt321,rt319,rt320],
quote90 11937 104807554616 5336382750 143090408 1857137 0 0 0 0 0 0 [rt3,rt1,rt2,rt0,rt1,(170552226,1529600),rt0,rt0,rt2,rt1,rt0,rt3,rt0,rt1,rt3,rt2,rt1,rt0,rt1,(110316577,2451522),(76455173,3594923),rt1,(202384300,1265789),(142364503,1868075),(143142451,1856353)] [rt253,rt253,rt253,rt253,rt253,rt253,rt990,rt990,rt3,rt0,rt739,rt161,rt161,rt161,rt739,rt161,rt161,rt161,rt739,rt161,rt161,(119965403,2243583),(119965403,2243583),(142364503,1868075),(143142451,1856353)],
quote90 11937 104246347963 5784926364 137025368 1948527 0 0 0 0 0 0 [rt4,rt1,rt0,rt0,rt4,rt4,rt1,rt0,rt0,rt4,rt2,rt6,rt2,rt0,rt1,rt4,rt1,rt0,rt1,rt422,rt301,rt1,rt882,rt319,rt320] [rt5,rt5,rt5,rt5,rt5,rt5,rt26,rt26,rt2,rt2,rt61,rt22,rt22,rt22,rt61,rt22,rt22,rt22,rt61,rt22,rt302,rt321,rt321,rt319,rt320],
quote90 11937 105107887915 5156718793 145470031 1821280 0 0 0 0 0 0 [rt4,rt0,rt3,rt4,rt1,rt0,rt2,rt0,rt2,rt0,(243120378,1034181),rt1,rt0,rt0,rt0,rt0,rt0,rt1,rt0,(110977273,2435759),(76913069,3573188),(298259808,824195),(202655927,1263538),(142436009,1866998),(143191371,1855616)] [rt254,rt254,rt254,rt254,rt254,rt254,rt991,rt991,rt2,rt2,rt740,rt162,rt162,rt162,rt740,rt162,rt162,rt162,rt740,rt162,rt162,(120126413,2240490),(120126413,2240490),(142436009,1866998),(143191371,1855616)],
quote90 11937 104246347963 5874944811 140498418 1896194 0 0 0 0 0 0 [rt1,rt8,rt2,rt8,rt4,rt2,rt6,rt2,rt8,rt2,rt6,rt6,rt4,rt4,rt4,rt8,rt4,rt2,rt4,(109596919,2468691),rt301,rt0,rt882,rt319,rt320] [rt5,rt5,rt5,rt5,rt5,rt5,rt26,rt26,rt1,rt0,rt61,rt22,rt22,rt22,rt61,rt22,rt22,rt22,rt61,rt22,rt302,rt321,rt321,rt319,rt320],
quote90 11937 106275966261 5053241695 173925015 1501647 0 0 0 0 0 0 [rt2,rt6,rt4,rt6,rt0,rt0,rt0,rt6,rt1,rt1,rt0,rt0,rt8,rt2,rt8,rt4,rt6,rt4,rt2,(118877715,2264480),(78693955,3488658),rt1,(203712359,1256861),(142714114,1862807),(143381632,1852749)] [rt44,rt44,rt44,rt44,rt44,rt44,rt255,rt255,rt2,rt8,rt741,rt163,rt163,rt163,rt741,rt163,rt163,rt163,rt741,rt163,rt163,(120752624,2228459),(120752624,2228459),(142714114,1862807),(143381632,1852749)],
quote90 11937 116786085049 2084533615 206019498 1243824 0 0 0 0 0 0 [rt3,rt0,rt3,rt0,rt0,rt1,rt2,rt9,rt0,rt0,rt0,rt4,rt1,rt0,rt2,rt1,rt0,rt0,rt0,(127788654,2093282),(89136906,3064449),rt3,(209907178,1221856),(144344894,1838234),(144497305,1835937)] [rt136,rt136,rt136,rt136,rt136,rt136,rt742,rt742,rt0,rt1,rt743,rt113,rt113,rt113,rt743,rt113,rt113,rt113,rt743,rt113,(111100260,2432825),(124424667,2157911),(124424667,2157911),(144344894,1838234),(144497305,1835937)],
quote90 11937 104246347963 5738634769 137025368 1948527 0 0 0 0 0 0 [rt4,rt10,rt0,rt6,rt4,rt48,rt1,rt2,rt6,rt1,rt2,rt0,rt4,rt1,rt1,rt2,rt1,rt0,rt2,rt422,rt301,rt2,rt882,rt319,rt320] [rt5,rt5,rt5,rt5,rt5,rt5,rt26,rt26,rt4,rt0,rt61,rt22,rt22,rt22,rt61,rt22,rt22,rt22,rt61,rt22,rt302,rt321,rt321,rt319,rt320],
quote90 11937 105314097984 5677216560 147103890 1797238 0 0 0 0 0 0 [rt1,rt0,rt1,rt3,rt1,rt0,rt1,rt0,rt1,rt3,rt1,rt1,rt1,rt3,rt3,rt9,rt4,rt1,rt4,(111430909,2424936),(77227463,3558266),rt1,(202842428,1261992),(142485105,1866258),(143224959,1855110)] [rt256,rt256,rt256,rt256,rt256,rt256,rt995,rt995,rt3,rt1,rt744,rt164,rt164,rt164,rt744,rt164,rt164,rt164,rt744,rt164,rt164,(120236963,2238366),(120236963,2238366),(142485105,1866258),(143224959,1855110)],
quote90 11937 107806432148 3129443073 164689428 1596292 0 0 0 0 0 0 [rt1,rt4,rt3,rt0,rt1,rt0,rt1,rt1,rt0,rt2,rt0,rt2,rt2,rt1,rt2,rt0,rt2,rt2,rt0,(116313482,2313744),(80997140,3383285),rt3,(205078621,1249140),(143073781,1857388),(143627693,1849041)] [rt16,rt16,rt16,rt16,rt16,rt16,rt257,rt257,rt3,rt1,rt745,rt74,rt74,rt74,rt745,rt74,rt74,rt74,rt745,rt74,(100954854,2690228),(121562490,2212900),(121562490,2212900),(143073781,1857388),(143627693,1849041)],
quote90 11937 105528681247 2149279716 148804093 1777810 0 0 0 0 0 0 [rt3,rt3,rt1,rt3,rt332,rt854,rt3,rt3,rt1,rt0,rt2,rt2,rt4,rt1,rt2,rt3,rt1,rt0,rt0,(111902965,2413673),(77868597,3527834),rt3,(203222752,1259627),(142585225,1864749),(143293455,1854077)] [rt17,rt17,rt17,rt17,rt17,rt17,rt258,rt258,rt3,(262106978,951307),rt746,rt75,rt75,rt75,rt746,rt75,rt75,rt75,rt746,rt75,(97055437,2803336),(120462404,2234035),(120462404,2234035),(142585225,1864749),(143293455,1854077)],
quote90 11937 111148243673 4354192845 182628866 1429514 0 0 0 0 0 0 [rt9,rt0,rt4,rt0,rt2,rt0,rt0,rt3,rt1,rt0,rt1,rt0,rt0,rt2,rt0,rt0,rt1,rt4,rt2,(121294314,2218052),(84530229,3239100),rt1,(207174470,1237298),(143625511,1849074),(144005150,1843353)] [rt18,rt18,rt18,rt18,rt18,rt18,rt259,rt259,rt1,rt3,rt747,rt225,rt225,rt225,rt747,rt225,rt225,rt225,rt747,rt225,(105358497,2569812),(122804826,2189032),(122804826,2189032),(143625511,1849074),(144005150,1843353)]]
private theorem success : checkAll pk1_26_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23199487234421676,41670482945359008,37026478905162512,49255149930298432,31859150946824912,45579837085399168,43786833615463360,51265195068236208⟩,⟨23199487024088944,38272302820912696,32601841360192712,44210804969958200,28998368974358968,41475396666030176,37535859389862544,46549034894475480⟩,⟨15836454724730500,30265743198551592,29283363218341568,36611975257618176,26988089757392016,34628203498705368,32706349109613272,39066352441115520⟩,⟨15836438404493700,28772168948568400,29283346898104768,35853383305245724,25248575223935636,33837368387701048,32706332789376472,38408019986565328⟩,⟨13440445528906806,27126706423321616,28060883323005316,34300288802191580,23446782733303572,32171563849622304,31592955149367764,36934497559910160⟩,⟨12469393383106136,27126706266297436,25136795607161436,32865572169393408,22309698803052488,31598284439609416,29415206315725132,35627781286801704⟩,⟨11073242131777604,24398982932305000,25136778482372712,31427240123830572,21270502439861048,29448851632065832,29086080674893044,34237429841174488⟩,⟨11073241810987984,24398982611515380,23378836117758704,30548707654100256,20420730426731144,29028028919629476,27714941661643952,33381344778400780⟩,⟨6347443818404323,23366652569886496,21620874728074316,29492761527206440,16930803897818280,27843468958616024,25644679523090984,32055735066706192⟩,⟨6347443172430827,21448994599802332,21620874082100820,28605787720767352,16930803251844784,26613872249454052,25644678877117488,31333361965114080⟩,⟨6347442999063607,21448994426435112,21620873908733600,28605787547400132,16930803078477564,26613872076086832,25644678703750268,31333361791746860⟩,⟨5837380158313765,19579260977288912,21620856350595300,27740971157807880,16815051607483510,25414998356339764,25644661145611968,30629031089380416⟩,⟨5837379840684797,19579260659659944,18990276667586076,25208963691688028,16001890441767896,24982721195818140,23789149418242416,29509703871344500⟩,⟨5837379410992445,12737228885833792,13729117507133210,19178966131605496,11936085771642304,18364694022161484,17896194241629438,22565308453760656⟩,⟨7881053424,5576557979312712,5849129968084963,11425680066344250,7409207188279184,13046442690452200,13258329275310724,18895564777483740⟩]
private theorem credit : claim92 pk1_26_10_0_0 mn introIndices startCap (flat92 52461240939183280) qs92 = true := by decide +kernel
private theorem amount : price pk1_26_10_0_0 lg 52461240939183280 ≤ 96431892996412743 := by decide +kernel
theorem cert : Cert pk1_26_10_0_0 vx1 96431892996412743 := approve _ lg mn tickets _ success 52461240939183280 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_26_10_0_0 96431892996412743 ≤ 100333990171678519 := by decide +kernel
end pk1_26_10_0_0_v
namespace pk1_26_10_2_0_v
private def lg : Ledger := ⟨vx1,vx6,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![868551194827,125095086475,4712611300,942727370],
![0,67188586758,25727967472,0],
![1151813960175,0,0,0],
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
vx0,
![0,6637279090,0,0],
![13885906402655,705769846253,141633153238,2104672965],
![0,2135079994,0,0],
![29925221619630,418617123863,38806145830,0],
![22461283544191,113515912650,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1219883117379,96252090152,18379831416,466973916]
  | some i => match i.val with
    | 1 => ![339162338037,51041096239,8669967104,546762948]
    | 3 => ![693581342800,59423138920,14009949304,259446018]
    | 4 => ![554279434261,53828834459,11911107629,328445965]
    | 5 => ![1073148563150,92916375556,16168998030,534985061]
    | 7 => ![1082221261150,92916375556,16168998030,534985061]
    | 9 => ![1097007235150,94036370616,16528474466,522526396]
    | 10 => ![1073148563150,92916375556,16168997992,534985061]
    | 12 => ![1098120823150,94056513416,16545254316,521944870]
    | 13 => ![1152087124150,92916610883,16578821666,534985061]
    | 15 => ![1325810555781,98162092176,18616333291,460707708]
    | 16 => ![1737856703498,105591938620,22316029266,380873284]
    | 17 => ![1108724459150,93315451544,16317849991,529825998]
    | 18 => ![1222305690867,94160689882,16875198574,510616950]
    | 23 => ![1216805409411,96196534040,18333458391,468317920]
    | 24 => ![1075666902150,93651675080,15757091396,549260394]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt2,rt855,rt0,rt856,rt857,rt858,rt0,rt2,rt0,rt1,rt2,rt3,rt4,rt1,rt3,rt1,rt1,rt1,rt0,rt984,rt985,rt1,rt911,rt116,rt82] [rt11,rt11,rt11,rt11,rt11,rt11,rt303,rt303,rt1005,rt1005,rt251,rt25,rt25,rt25,rt251,rt25,rt25,rt25,rt251,rt25,rt25,rt382,rt382,rt116,rt82],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt1,rt1,rt0,rt1006,rt859,rt1007,rt1,rt1,rt2,rt1,rt1,rt1,rt2,rt2,rt4,rt3,rt3,rt1,rt4,(105186948,2573905),(70948591,3883585),rt1,(199117764,1292861),rt618,rt619] [rt62,rt62,rt62,rt62,rt62,rt62,rt304,rt304,rt1,rt3,rt748,rt165,rt165,rt165,rt748,rt165,rt165,rt165,rt748,rt165,rt165,(118029130,2280783),(118029130,2280783),rt618,rt619],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [(243300991,1033160),rt2,rt1167,(184318917,1415507),rt2,rt860,rt1,(204135746,1254468),rt2,rt1,rt1,rt0,rt2,rt2,rt0,rt3,rt0,rt0,rt2,(100248497,2710717),(68292998,4040637),rt3,(197542451,1305916),rt622,rt623] [rt63,rt63,rt63,rt63,rt63,rt63,rt305,rt305,(239357409,1055444),(239357409,1055444),rt749,rt166,rt166,rt166,rt749,rt166,rt166,rt166,rt749,rt166,rt166,(117095347,2298723),(117095347,2298723),rt622,rt623],
quote90 11937 92915508260 5863351781 130871747 2041251 0 0 0 0 0 0 [rt2,rt4,rt4,rt4,rt8,rt282,rt0,rt4,rt4,rt1,rt2,rt0,rt2,rt0,rt2,rt6,rt2,rt10,rt6,rt750,rt1015,rt3,(200547665,1281010),rt466,rt467] [rt5,rt5,rt5,rt5,rt5,rt5,rt123,rt123,rt2,rt1,rt260,rt27,rt27,rt27,rt260,rt27,rt27,rt27,rt260,rt27,rt1016,rt1190,(118876718,2264499),rt466,rt467],
quote90 11937 92915508260 6068072839 131978186 2024579 0 0 0 0 0 0 [rt1,rt0,rt0,rt1,rt0,rt282,rt0,rt0,rt0,rt0,rt0,rt1,rt0,rt3,rt3,rt1,rt1,rt0,rt0,rt750,(73532014,3742472),rt3,(200650266,1280160),rt1176,rt1177] [rt5,rt5,rt5,rt5,rt5,rt5,rt306,rt306,rt0,rt0,rt751,rt27,rt27,rt27,rt751,rt27,rt27,rt27,rt751,rt27,(91650320,2977341),rt1190,(118937536,2263331),rt1176,rt1177],
quote90 11937 94035559573 5729203946 133781347 1997409 0 0 0 0 0 0 [rt3,rt2,rt0,rt1,rt0,rt861,rt0,rt1,rt1,rt9,rt0,rt1,rt4,rt3,rt1,rt2,rt3,rt0,rt1,(110515373,2446779),(73813887,3727075),rt1,(200817474,1278774),rt1178,rt1179] [rt64,rt64,rt64,rt64,rt64,rt64,rt307,rt307,rt0,rt2,rt752,rt167,rt167,rt167,rt752,rt167,rt167,rt167,rt752,rt167,rt167,(119036651,2261426),(119036651,2261426),rt1178,rt1179],
quote90 11937 92915508260 6153590495 130871747 2041251 0 0 0 0 0 0 [rt12,rt2,rt1,rt0,rt2,rt6,rt1,rt2,rt0,rt8,rt0,rt10,rt2,rt1,rt0,rt2,rt2,rt1,rt0,rt750,rt1015,rt2,(200547665,1281010),rt466,rt467] [rt5,rt5,rt5,rt5,rt5,rt5,rt123,rt123,rt3,rt1,rt260,rt27,rt27,rt27,rt260,rt27,rt27,rt27,rt260,rt27,rt1016,rt1190,(118876718,2264499),rt466,rt467],
quote90 11937 94055641232 5576746391 133917164 1995362 0 0 0 0 0 0 [rt2,rt0,rt0,rt2,rt0,rt4,rt4,rt0,rt4,rt0,rt1,rt4,rt1,rt4,rt2,rt0,rt1,rt3,rt0,(110554855,2445837),(73835118,3725915),rt3,(200830069,1278670),rt1180,rt1181] [rt45,rt45,rt45,rt45,rt45,rt45,rt308,rt308,rt0,rt1,rt753,rt168,rt168,rt168,rt753,rt168,rt168,rt168,rt753,rt168,rt168,(119044116,2261283),(119044116,2261283),rt1180,rt1181],
quote90 11937 92915508260 6234243602 140498418 1896194 0 0 0 0 0 0 [rt0,rt12,rt12,rt10,rt6,rt2,rt2,rt6,rt2,rt0,rt4,rt2,rt2,rt6,rt0,rt2,rt10,rt1,rt1,(110633837,2443953),(74863910,3670452),rt2,(201440354,1273612),rt1182,rt1183] [rt5,rt5,rt5,rt5,rt5,rt5,rt309,rt309,rt2,rt6,rt754,rt27,rt27,rt27,rt754,rt27,rt27,rt27,rt754,rt27,(93310394,2919808),rt1190,(119405869,2254333),rt1182,rt1183],
quote90 11937 98161231718 5365954437 157765465 1675411 0 0 0 0 0 0 [rt4,rt2,rt6,rt10,rt2,rt0,rt4,rt6,rt2,rt1,rt1,rt1,rt6,rt1,rt6,rt1,rt8,rt2,rt4,(115427982,2330756),(78175703,3513257),rt3,rt1,(142633183,1864027),(143326264,1853583)] [rt65,rt65,rt65,rt65,rt65,rt65,rt755,rt755,rt2,rt2,rt756,rt169,rt169,rt169,rt756,rt169,rt169,rt169,rt756,rt169,rt169,(120570391,2231960),(120570391,2231960),(142633183,1864027),(143326264,1853583)],
quote90 11937 105591048673 2752265320 189118820 1375728 0 0 0 0 0 0 [rt1,rt1,rt3,rt1,rt3,rt1,rt3,rt1,rt3,rt0,rt1,rt4,rt1,rt1,rt2,rt3,rt2,rt0,rt2,(124133149,2163512),(86030786,3177862),rt1,rt1,(143859839,1845543),(144165462,1840938)] [rt261,rt261,rt261,rt261,rt261,rt261,rt1017,rt1017,rt3,rt3,rt757,rt170,rt170,rt170,rt757,rt170,rt170,rt170,rt757,rt170,rt170,(123332465,2178895),(123332465,2178895),(143859839,1845543),(144165462,1840938)],
quote90 11937 93314637156 6098959142 135210282 1975877 0 0 0 0 0 0 [rt1,rt4,rt0,rt2,rt2,(164826704,1594723),rt0,rt0,rt10,rt0,rt12,rt1,rt0,rt2,rt1,rt4,rt2,rt1,rt1,(110019786,2458603),(74037260,3714874),rt1,(200949981,1277676),rt1184,rt1185] [rt262,rt262,rt262,rt262,rt262,rt262,rt310,rt310,rt4,rt4,rt758,rt171,rt171,rt171,rt758,rt171,rt171,rt171,rt758,rt171,rt171,(118768644,2266575),(119115195,2259917),rt1184,rt1185],
quote90 11937 94159803128 6047537288 143010086 1858347 0 0 0 0 0 0 [rt0,rt0,rt2,rt0,rt0,rt0,rt3,rt0,rt3,rt3,rt0,rt3,rt2,rt3,rt1,rt3,rt0,rt0,rt2,(111331194,2427315),(76202529,3606914),rt3,(202234431,1267031),(142325050,1868670),(143115460,1856760)] [rt825,rt825,rt825,rt825,rt825,rt825,(67212833,4107912),(67212833,4107912),rt3,rt3,(128496846,2079676),rt490,rt490,rt490,(128496846,2079676),rt490,rt490,rt490,(128496846,2079676),rt490,rt490,(119082839,2260539),(119876566,2245290),(142325050,1868670),(143115460,1856760)],
quote90 11937 96195702584 3769390615 148390884 1782532 0 0 0 0 0 0 [rt3,rt0,rt3,rt0,(251143221,989854),rt0,rt1,rt3,rt0,rt0,rt1,rt2,rt2,rt2,rt0,rt0,rt4,rt0,rt2,(114762394,2345453),(76097672,3611891),rt3,(202172229,1267547),rt1186,rt1187] [rt35,rt35,rt35,rt35,rt35,rt35,rt464,rt464,rt1,rt3,(128320030,2083073),rt491,rt491,rt491,(128320030,2083073),rt491,rt491,rt491,(128320030,2083073),rt491,rt491,(119839695,2245998),(119839695,2245998),rt1186,rt1187],
quote90 11937 93650762562 2923140187 131178877 2036624 0 0 0 0 0 0 [rt3,rt1,rt3,rt1,rt1,rt2,rt3,rt2,rt9,rt0,rt0,rt0,rt1,rt0,rt0,rt1,rt0,rt2,rt1,(108700354,2490082),(73407065,3749297),rt3,(200576145,1280774),(141888508,1875248),(142816807,1861260)] [rt41,rt41,rt41,rt41,rt41,rt41,rt761,rt761,rt1,rt1,rt762,rt172,rt172,rt172,rt762,rt172,rt172,rt172,rt762,rt172,rt172,(118893600,2264175),(118893600,2264175),(141888508,1875248),(142816807,1861260)],
quote90 11937 96251200303 4233839110 148766228 1778243 0 0 0 0 0 0 [rt4,rt0,rt1,rt1,rt0,rt0,rt1,rt1,rt2,rt0,rt3,rt0,rt4,rt1,rt0,rt3,rt4,rt1,rt0,(114871507,2342850),(76156346,3609106),rt0,(202207035,1267258),rt1188,rt1189] [rt29,rt29,rt29,rt29,rt29,rt29,rt311,rt311,rt3,rt3,rt763,rt173,rt173,rt173,rt763,rt173,rt173,rt173,rt763,rt173,rt173,(119860327,2245602),(119860327,2245602),rt1188,rt1189]]
private theorem success : checkAll pk1_26_10_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨15541569859726302,34012565570663632,29368561530467144,41597232555603072,24201233572129544,37921919710703792,36128916240767984,43607277693540832⟩,⟨15541568561844234,30614384358667988,24943922897948004,36552886507713496,21340450512114260,33817478203785472,29877940927617836,38891116432230768⟩,⟨15541568105683810,23124087013099412,21625444440809768,28954056480086356,19330170979860212,26970284721173564,25048430332081472,31408433663583712⟩,⟨11210414971745746,22339221191387008,21625435839338628,28195472246479572,18926110982632404,26179457328934900,25048421730610332,30750108927799184⟩,⟨9013139451118068,20923611176919696,20678607319926212,26774641824428716,17382763579393860,24814648540807060,24067828439710536,29303957849200644⟩,⟨9013138777187280,20923610502988908,18345513072233796,25604435020996124,16431669254522640,24372484530070892,22232485052638840,28087724825796248⟩,⟨6688258220117070,18707078714916592,18345504049277028,24253550388740540,15522039116283400,22572575716881944,21933478185035532,26786947160419180⟩,⟨6688257901086366,18707078395885888,16888348001601326,23560241110481840,14785890389238834,22250450647687460,20778406317343356,26035157969240944⟩,⟨1788378498667240,17631685990891590,15431161988702538,22703028811830968,11539289045471564,21276052847011464,18973298738872804,24886448555613488⟩,⟨1788378147975068,15846524232624842,15431161638010366,21883663185293336,11539288694779392,20178952349666908,18973298388180632,24220177803035044⟩,⟨1788378018928308,15846524103578082,15431161508963606,21883663056246576,11539288565732632,20178952220620148,18973298259133872,24220177673988284⟩,⟨1788374146171532,14105987858436098,15431157636206830,21084778039540484,11539284692975856,19109275704877300,18973294386377096,23570560159392388⟩,⟨1788365265230812,14105978977495378,13157351506926894,19921637461749032,10816986141901484,18738652909385380,17395251861503382,22611791542875688⟩,⟨1788364854575266,9062897590441656,8609756599592916,13916479717061230,7205537380577670,12922375872967432,12302269737641412,16656850841320410⟩,⟨7034596348,4824756733620266,3816181069683369,8640930768707287,4790489413966617,9666996718010184,8606663449053639,13483170753097204⟩]
private theorem credit : claim92 pk1_26_10_2_0 mn introIndices startCap (flat92 44803323042448912) qs92 = true := by decide +kernel
private theorem amount : price pk1_26_10_2_0 lg 44803323042448912 ≤ 86619373447810004 := by decide +kernel
theorem cert : Cert pk1_26_10_2_0 vx1 86619373447810004 := approve _ lg mn tickets _ success 44803323042448912 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_26_10_2_0 86619373447810004 ≤ 90320583035252000 := by decide +kernel
end pk1_26_10_2_0_v
namespace pk1_26_10_8_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![624884060127,148115753340,12292788135,437015400],
![0,0,17707090394,0],
![1114570373840,0,0,0],
vx0,
![0,0,0,572699959],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,89173204986,7698862242,0],
![14123827930133,650147188038,146402355501,2135423933],
![0,0,12684823278,0],
![27564707872140,551522768717,0,0],
vx20] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1886732039792,111149056780,21550214506,395586429]
  | some i => match i.val with
    | 1 => ![339162323400,51041109132,8669967002,546762873]
    | 3 => ![738978220801,59395480719,13236652540,259662526]
    | 4 => ![579802654846,54741731620,11418553598,328538437]
    | 5 => ![1415603838116,104247135288,16169001792,534984840]
    | 7 => ![1415603838116,104247135288,16169001777,534984840]
    | 9 => ![1444405165539,113142642429,18970357759,523583716]
    | 10 => ![1415603831337,104247135288,16169001762,534984840]
    | 12 => ![1462537795539,113606954189,19249248726,516406044]
    | 13 => ![1415603838116,104247135288,16578821642,534984840]
    | 15 => ![1580584617380,115727916946,20523160284,476441484]
    | 16 => ![2242211764340,121559786347,23542372773,359618838]
    | 17 => ![1415603838116,104247135288,16169001792,534984840]
    | 18 => ![1504549228539,110170022033,17184932775,501632756]
    | 23 => ![1701400457539,113913504801,19433360967,441215106]
    | 24 => ![1537289599539,110792638863,17558891292,490785614]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt2,rt0,rt862,rt726,rt727,rt4,rt728,rt2,rt0,(202909654,1261435),rt2,rt0,rt1,rt0,rt0,rt4,rt4,rt0,(92622260,2943656),rt959,rt3,rt923,rt387,rt50] [rt24,rt24,rt24,rt24,rt24,rt24,rt157,rt157,rt1018,rt1018,rt246,rt25,rt25,rt25,rt246,rt25,rt25,rt25,rt246,rt25,rt25,rt388,rt388,rt387,rt50],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt2,rt852,rt4,rt853,rt729,rt730,rt9,rt540,rt2,rt0,rt2,rt2,rt2,rt0,rt2,rt9,rt2,rt2,rt1,(103367402,2620248),(56411946,4919617),rt1,(193185110,1342028),(132915604,2010454),rt1019] [rt42,rt42,rt42,rt42,rt42,rt42,rt158,rt158,rt1020,rt1020,rt764,rt72,rt72,rt72,rt764,rt72,rt72,rt72,rt764,rt72,(92507973,2947617),(114512487,2351415),(114512487,2351415),(132915604,2010454),rt1019],
quote90 11937 54740946090 8045946900 169532929 1540946 169532929 1540946 119793929 2246877 98005851 2775768 [rt1,rt0,rt1,rt1034,rt735,rt736,rt2,rt737,rt2,rt4,(217077626,1181339),rt2,rt1,rt2,rt4,rt1,rt0,rt2,rt0,(99089522,2744334),(53377487,5206489),rt3,(191385052,1356946),(132441740,2017594),rt1021] [rt43,rt43,rt43,rt43,rt43,rt43,rt252,rt252,rt1022,rt1022,rt765,rt73,rt73,rt73,rt765,rt73,rt73,rt73,rt765,rt73,(87531870,3120074),(113445484,2376872),(113445484,2376872),(132441740,2017594),rt1021],
quote90 11937 104246347963 5460985490 137025368 1948527 0 0 0 0 0 0 [rt1,rt0,rt8,rt6,rt8,rt48,rt2,rt6,rt4,rt2,rt2,rt2,rt2,rt0,rt4,rt8,rt6,rt6,rt2,rt425,rt312,(316358822,760560),rt1191,rt322,rt137] [rt5,rt5,rt5,rt5,rt5,rt5,rt26,rt26,rt2,rt6,rt66,rt12,rt12,rt12,rt66,rt12,rt12,rt12,rt66,rt12,rt313,rt323,rt323,rt322,rt137],
quote90 11937 104246347963 5689478504 137025368 1948527 0 0 0 0 0 0 [rt4,rt0,rt2,rt2,(221493132,1156388),rt2,rt1,rt1,rt0,rt2,rt0,rt3,rt2,rt9,rt0,rt4,rt0,rt2,rt0,rt425,rt312,(316358822,760560),rt1191,rt322,rt137] [rt5,rt5,rt5,rt5,rt5,rt5,rt26,rt26,rt428,rt428,rt66,rt12,rt12,rt12,rt66,rt12,rt12,rt12,rt66,rt12,rt313,rt323,rt323,rt322,rt137],
quote90 11937 113141829741 5032457626 160765673 1641128 0 0 0 0 0 0 [rt3,rt2,rt1,rt2,rt0,(191619713,1355001),rt0,rt0,rt1,rt1,rt0,rt3,rt0,rt1,rt3,rt0,rt3,rt1,rt3,(115224039,2334675),(60695811,4562727),rt0,(195726324,1320968),(133584576,2000374),rt1023] [rt263,rt263,rt263,rt263,rt263,rt263,rt1024,rt1024,(204303101,1253522),rt1,rt766,rt174,rt174,rt174,rt766,rt174,rt174,rt174,rt766,rt174,rt174,(116018818,2319405),(116018818,2319405),(133584576,2000374),rt1023],
quote90 11937 104246347963 5784926364 137025368 1948527 0 0 0 0 0 0 [rt4,rt0,rt1,rt2,rt0,rt6,rt2,rt4,rt0,rt4,rt0,rt4,rt0,rt1,rt0,rt1,rt0,rt1,rt2,rt425,rt312,rt2,rt2,rt322,rt137] [rt5,rt5,rt5,rt5,rt5,rt5,rt26,rt26,rt0,rt428,rt66,rt12,rt12,rt12,rt66,rt12,rt12,rt12,rt66,rt12,rt313,rt323,rt323,rt322,rt137],
quote90 11937 113606161161 4833751942 163129156 1614121 0 0 0 0 0 0 [rt0,rt2,rt0,rt0,rt4,rt2,rt0,rt2,rt2,rt2,rt0,rt0,rt0,rt0,rt2,rt2,rt0,rt3,rt0,(115880253,2322067),(61041481,4535382),rt1,(195931377,1319268),(133638556,1999560),rt1025] [rt264,rt264,rt264,rt264,rt264,rt264,rt1026,rt1026,rt1,rt0,rt767,rt175,rt175,rt175,rt767,rt175,rt175,rt175,rt767,rt175,rt175,(116140366,2317070),(116140366,2317070),(133638556,1999560),rt1025],
quote90 11937 104246347963 5874944811 140498418 1896194 0 0 0 0 0 0 [rt0,rt4,rt4,rt10,rt12,rt2,rt8,rt6,rt6,rt0,rt8,rt10,rt2,rt8,rt2,rt4,rt0,rt0,rt0,(109596895,2468692),rt312,rt1,rt1191,rt322,rt137] [rt5,rt5,rt5,rt5,rt5,rt5,rt26,rt26,rt0,rt428,rt66,rt12,rt12,rt12,rt66,rt12,rt12,rt12,rt66,rt12,rt313,rt323,rt323,rt322,rt137],
quote90 11937 115727121932 4689028080 173925015 1501647 0 0 0 0 0 0 [rt6,rt2,rt4,rt6,rt1,rt0,rt1,rt4,rt0,rt0,rt0,rt4,rt4,rt0,rt6,rt0,rt8,rt4,rt8,(118877692,2264480),(63291880,4370632),rt3,(197266327,1308205),(133989981,1994265),(138325272,1928940)] [rt44,rt44,rt44,rt44,rt44,rt44,rt255,rt255,rt4,rt8,rt768,rt226,rt226,rt226,rt768,rt226,rt226,rt226,rt768,rt226,(103790135,2607986),(116931671,2301867),(116931671,2301867),(133989981,1994265),(138325272,1928940)],
quote90 11937 121558974822 1799853002 199511562 1289597 0 0 0 0 0 0 [rt3,rt4,rt3,rt1,rt2,rt4,rt0,rt9,rt1,rt1,rt1,rt2,rt2,rt1,rt0,rt1,rt4,rt1,rt0,(125981721,2127997),(75904873,3621043),rt3,(204748427,1251006),(135959637,1964586),(139672781,1908635)] [rt138,rt138,rt138,rt138,rt138,rt138,rt778,rt778,rt3,(255497053,974547),(127994923,2089319),rt592,rt592,rt592,(127994923,2089319),rt592,rt592,rt592,(127994923,2089319),rt592,(124473742,2156968),(121366764,2216660),(121366764,2216660),(135959637,1964586),(139672781,1908635)],
quote90 11937 104246347963 5738634769 137025368 1948527 0 0 0 0 0 0 [rt0,rt8,rt0,rt10,rt4,rt48,rt0,rt1,rt4,rt0,rt0,rt0,rt0,rt0,rt1,rt6,rt2,rt2,rt1,rt425,rt312,rt4,rt1191,rt322,rt137] [rt5,rt5,rt5,rt5,rt5,rt5,rt26,rt26,rt428,rt0,rt66,rt12,rt12,rt12,rt66,rt12,rt12,rt12,rt66,rt12,rt313,rt323,rt323,rt322,rt137],
quote90 11937 110169239626 5516026668 145634952 1818795 0 0 0 0 0 0 [rt2,rt2,rt0,rt3,(235409994,1077749),(173585117,1504464),rt3,rt4,rt1,rt3,rt0,rt0,rt1,rt3,rt3,rt1,rt4,rt2,rt1,(111023039,2434667),(61842373,4472742),(317987320,754835),(196406471,1315331),(133763624,1997676),rt1027] [rt265,rt265,rt265,rt265,rt265,rt265,rt1028,rt1028,rt1,rt1,rt769,rt227,rt227,rt227,rt769,rt227,rt227,rt227,rt769,rt227,(101413141,2676934),(116421983,2311660),(116421983,2311660),(133763624,1997676),rt1027],
quote90 11937 113912693064 2792884837 164689428 1596292 0 0 0 0 0 0 [rt1,rt4,rt1,rt0,rt1,rt2,rt0,rt3,rt1,rt1,rt0,rt0,rt2,rt2,rt2,rt4,rt1,rt1,rt1,(116313458,2313745),(65595064,4208671),rt3,(198632589,1296882),(134349648,1988845),rt1029] [rt16,rt16,rt16,rt16,rt16,rt16,rt257,rt257,(220794065,1160338),rt0,rt770,rt74,rt74,rt74,rt770,rt74,rt74,rt74,rt770,rt74,(107567047,2517120),(117741537,2286308),(117741537,2286308),(134349648,1988845),rt1029],
quote90 11937 110791850779 1806377988 148804093 1777810 0 0 0 0 0 0 [rt3,rt1,rt1,rt3,rt332,rt0,rt1,rt1,rt1,rt4,rt1,rt2,rt2,rt1,rt0,rt3,rt0,rt2,rt2,(111902941,2413674),(62466521,4428774),rt3,(196776719,1312262),(133861092,1996207),rt1030] [rt17,rt17,rt17,rt17,rt17,rt17,rt258,rt258,rt1031,rt1031,rt771,rt75,rt75,rt75,rt771,rt75,rt75,rt75,rt771,rt75,(102436659,2647246),(116641451,2307443),(116641451,2307443),(133861092,1996207),rt1030],
quote90 11937 111148243673 4354192845 182628866 1429514 0 0 0 0 0 0 [rt3,rt1,rt0,rt2,rt1,rt2,rt0,rt1,rt2,rt0,rt3,rt0,rt0,rt2,rt1,rt0,rt1,rt0,rt2,(121294290,2218052),(69128153,3988622),rt1,(200728438,1279512),(134901378,1980532),rt1032] [rt18,rt18,rt18,rt18,rt18,rt18,rt259,rt259,(232686501,1093139),rt0,rt772,rt228,rt228,rt228,rt772,rt228,rt228,rt228,rt772,rt228,(113360836,2378891),(118983873,2262440),(118983873,2262440),(134901378,1980532),rt1032]]
private theorem success : checkAll pk1_26_10_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23199399705911596,41670395416848920,37026391376652440,49255062401788360,31859063418314832,45579749556889088,43786746086953280,51265107539726128⟩,⟨23199399498166400,38272215294990160,32601753834270176,44210717444035664,28998281448436452,41475309140107632,37535771863940000,46548947368552928⟩,⟨15836367174125026,30265655647946136,29283275667736096,36611887707012688,26988002206786556,34628115948099904,32706261559007808,39066264890510048⟩,⟨15836366379876402,28772096923951112,29283274873487472,35853311280628420,25248503199318348,33837296363083760,32706260764759184,38407947961948040⟩,⟨13440390020027442,27126650914442248,28060827814125940,34300233293312196,23446727224424208,32171508340742940,31592899640488400,36934442051030792⟩,⟨12469337737397642,27126650620588456,25136739961452516,32865516523684480,22309643157343580,31598228793900492,29415150670016228,35627725641092792⟩,⟨11073202829210552,24398943629737940,25136739179805652,31427200821263508,21270463137294012,29448812329498772,29086041372326008,34237390538607428⟩,⟨11073202027893436,24398942828420824,23378796334664148,30548667871005696,20420690643636608,29027989136534920,27714901878549408,33381304995306232⟩,⟨6347422446768031,23366631198250200,21620853356438016,29492740155570136,16930782526181990,27843447586979724,25644658151454696,32055713695069900⟩,⟨6347421800783951,21448973228155452,21620852710453936,28605766349120468,16930781880197910,26613850877807168,25644657505470616,31333340593467204⟩,⟨6347421488135147,21448972915506648,21620852397805132,28605766036471664,16930781567549106,26613850565158364,25644657192821812,31333340280818400⟩,⟨5837375364433831,19579256183408976,21620851556715360,27740966363927940,16815046813603578,25414993562459828,25644656351732040,30629026295500480⟩,⟨5837374562153335,19579255381128480,18990271389054612,25208958413156644,16001885163236434,24982715917286676,23789144139710956,29509698592813032⟩,⟨5837374132460959,13953050123377438,11505886599207132,19178960853074036,11936080493110818,18364688743629996,17896188963097956,22565303175229180⟩,⟨2602860484,5576552701119772,5849124689892023,11425674788151310,7409201910086244,13046437412259260,13258323997117784,18895559499290800⟩]
private theorem credit : claim92 pk1_26_10_8_0 mn introIndices startCap (flat92 52461154981875072) qs92 = true := by decide +kernel
private theorem amount : price pk1_26_10_8_0 lg 52461154981875072 ≤ 92616597108304308 := by decide +kernel
theorem cert : Cert pk1_26_10_8_0 vx1 92616597108304308 := approve _ lg mn tickets _ success 52461154981875072 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_26_10_8_0 92616597108304308 ≤ 96518694283570084 := by decide +kernel
end pk1_26_10_8_0_v
namespace pk1_26_18_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![624884060127,206383815506,6122419692,437015400],
![0,0,16927446405,0],
![2212810928321,0,9362204486,0],
![0,0,0,423174827],
![620118564886,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,60363059,135023209900,0],
![9809580782645,631207854386,0,2231623873],
![0,7417121748,3673014206,0],
![30506618134902,593889760382,27289737622,0],
vx15] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1886732043306,111149128515,21550214506,395587376]
  | some i => match i.val with
    | 1 => ![339162339016,51041090078,8669966998,546762873]
    | 3 => ![738978220800,59395480719,13236652598,259662526]
    | 4 => ![579802651731,54741731620,11418553598,328538437]
    | 5 => vx18
    | 7 => vx18
    | 9 => ![1464553913359,104585127901,16728106767,515607892]
    | 10 => vx18
    | 12 => ![1489031339149,104755076088,17007687595,506774108]
    | 13 => ![1415603877289,104247176493,16578821642,534984794]
    | 15 => ![1580584617379,105821136327,20523160280,476861372]
    | 16 => ![2242211764339,115171996647,23542373369,359618838]
    | 17 => vx18
    | 18 => ![1506177529189,104953066936,17203530755,501093238]
    | 23 => ![1701400457538,107627852792,19433360910,442636376]
    | 24 => ![1537289599538,105312358520,17558891550,490785614]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(187291983,1390868),rt2,rt2,rt862,rt726,rt727,rt2,rt0,rt0,rt1,rt1,rt3,rt4,rt1,rt3,rt4,rt2,rt2,rt2,(98298006,2767293),(81548122,3360799),rt3,rt593,rt233,rt141] [rt24,rt24,rt24,rt24,rt24,rt24,rt157,rt157,rt1033,rt1033,rt773,rt176,rt176,rt176,rt773,rt176,rt176,rt176,rt773,rt176,rt176,rt40,rt40,rt233,rt141],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt0,rt852,rt0,rt853,rt729,rt730,rt3,rt540,rt0,rt2,rt0,rt2,rt2,rt2,rt0,rt1,rt2,rt0,rt2,(109043148,2481903),(89170050,3063300),rt3,rt1146,rt460,rt461] [rt42,rt42,rt42,rt42,rt42,rt42,rt158,rt158,rt1,rt1,rt774,rt177,rt177,rt177,rt774,rt177,rt177,rt177,rt774,rt177,rt177,rt1147,rt1148,rt460,rt461],
quote90 11937 54740946090 8045946900 169532929 1540946 169532929 1540946 119793929 2246877 98005851 2775768 [(242263714,1039022),rt2,rt0,rt1034,rt735,rt736,rt0,rt737,rt1,rt1,rt1,rt0,rt3,rt1,rt2,rt1,rt0,rt0,rt2,(104765268,2583966),(86135591,3173585),rt1,(162029101,1626691),(133471844,2002072),(137862647,1935911)] [rt43,rt43,rt43,rt43,rt43,rt43,rt252,rt252,(250141815,994506),rt1,rt775,rt178,rt178,rt178,rt775,rt178,rt178,rt178,rt775,rt178,rt178,(114727375,2346288),(114900875,2342149),(133471844,2002072),(137862647,1935911)],
quote90 11937 104246347963 5460985490 137025368 1948527 0 0 0 0 0 0 [rt1,rt2,rt2,rt2,rt4,rt48,rt2,rt4,rt0,rt0,rt6,rt1,rt6,rt2,rt6,rt6,rt10,rt8,rt6,rt429,rt314,rt3,rt1192,rt324,rt325] [rt5,rt5,rt5,rt5,rt5,rt5,rt26,rt26,rt2,rt2,rt90,rt23,rt23,rt23,rt90,rt23,rt23,rt23,rt90,rt23,rt315,rt1193,rt883,rt324,rt325],
quote90 11937 104246347963 5689478504 137025368 1948527 0 0 0 0 0 0 [rt0,rt0,rt0,rt1,rt1,rt48,rt1,rt4,rt0,rt0,rt1,rt9,rt2,rt1,rt2,rt1,rt1,rt1,rt0,rt429,rt314,rt3,rt1192,rt324,rt325] [rt5,rt5,rt5,rt5,rt5,rt5,rt26,rt26,(272927284,913263),rt1,rt90,rt23,rt23,rt23,rt90,rt23,rt23,rt23,rt90,rt23,rt315,rt1193,rt883,rt324,rt325],
quote90 11937 104584323673 5344523289 141763546 1877131 0 0 0 0 0 0 [rt1,rt0,rt0,rt0,rt0,rt863,rt0,rt0,rt0,rt3,rt2,rt1,rt0,rt1,rt3,rt0,rt3,rt1,rt9,(115623900,2326992),(93838022,2901522),rt1,(166598227,1574481),(134674663,1983948),(138685537,1923511)] [rt67,rt67,rt67,rt67,rt67,rt67,rt1035,rt1035,rt3,rt1,rt776,rt179,rt179,rt179,rt776,rt179,rt179,rt179,rt776,rt179,rt179,(117676205,2287563),(118141013,2278633),(134674663,1983948),(138685537,1923511)],
quote90 11937 104246347963 5784926364 137025368 1948527 0 0 0 0 0 0 [rt6,rt1,rt1,rt0,rt0,rt6,rt1,rt0,rt2,rt6,rt1,rt8,rt2,rt4,rt0,rt2,rt2,rt0,rt0,rt429,rt314,rt2,rt2,rt324,rt325] [rt5,rt5,rt5,rt5,rt5,rt5,rt26,rt26,rt1,rt1,rt90,rt23,rt23,rt23,rt90,rt23,rt23,rt23,rt90,rt23,rt315,rt1193,rt883,rt324,rt325],
quote90 11937 104754281287 5170157196 144132871 1841429 0 0 0 0 0 0 [rt1,rt0,rt0,rt0,rt1,rt0,rt2,rt0,rt1,rt4,rt3,rt1,rt1,rt0,rt4,rt0,rt0,rt1,rt0,(116281736,2314354),(94304650,2885350),rt1,(166875033,1571318),(134747532,1982850),(138735389,1922760)] [rt68,rt68,rt68,rt68,rt68,rt68,rt1036,rt1036,rt4,rt0,rt777,rt180,rt180,rt180,rt777,rt180,rt180,rt180,rt777,rt180,rt180,(117854851,2284131),(118337306,2274862),(134747532,1982850),(138735389,1922760)],
quote90 11937 104246347963 5874944811 140498418 1896194 0 0 0 0 0 0 [rt2,rt2,rt12,rt4,rt10,rt2,rt6,rt8,rt4,rt1,rt4,rt8,rt0,rt2,rt2,rt6,rt8,rt1,rt2,(115272641,2333741),rt314,rt1,rt1192,rt324,rt325] [rt5,rt5,rt5,rt5,rt5,rt5,rt26,rt26,rt1,rt0,rt90,rt23,rt23,rt23,rt2,rt23,rt23,rt23,rt90,rt23,rt315,(117580815,2289396),rt883,rt324,rt325],
quote90 11937 105820251292 5070803314 173925015 1501647 0 0 0 0 0 0 [rt8,rt4,rt6,rt6,rt6,rt1,rt1,rt10,rt0,rt1,rt1,rt0,rt10,rt2,rt8,rt4,rt6,rt6,rt4,(124553438,2155437),rt10,rt3,(167910376,1559487),(135020085,1978743),(138921852,1919950)] [rt44,rt44,rt44,rt44,rt44,rt44,rt255,rt255,rt2,rt6,rt2,rt181,rt181,rt181,rt2,rt181,rt181,rt181,(161964703,1627427),rt181,rt181,(119071506,2260757),(119071506,2260757),(135020085,1978743),(138921852,1919950)],
quote90 11937 115171119501 2180858778 199511562 1289597 0 0 0 0 0 0 [rt1,rt0,rt3,rt1,rt1,rt0,rt0,rt3,rt0,rt4,rt1,rt0,rt0,rt1,rt2,rt0,rt2,rt2,rt0,(131657467,2029412),(108662978,2490974),rt3,(175392476,1489486),(136989741,1949064),(140269361,1899645)] [rt138,rt138,rt138,rt138,rt138,rt138,rt778,rt778,rt1,rt3,rt779,rt182,rt182,rt182,rt779,rt182,rt182,rt182,rt779,rt182,rt182,(122030369,2203911),(124377343,2158820),(136989741,1949064),(140269361,1899645)],
quote90 11937 104246347963 5738634769 137025368 1948527 0 0 0 0 0 0 [rt3,rt4,rt0,rt6,rt2,rt48,rt0,rt0,rt2,rt2,rt1,rt1,rt2,rt2,rt0,rt10,rt3,rt1,rt0,rt429,rt314,rt4,rt1192,rt324,rt325] [rt5,rt5,rt5,rt5,rt5,rt5,rt26,rt26,rt0,rt2,rt90,rt23,rt23,rt23,rt90,rt23,rt23,rt23,rt90,rt23,rt315,rt1193,rt883,rt324,rt325],
quote90 11937 104952284586 5689228705 145792562 1816420 0 0 0 0 0 0 [rt0,rt2,rt0,rt3,rt0,rt2,rt3,rt4,rt3,rt3,rt2,rt1,rt0,rt3,rt1,rt9,rt4,rt0,rt0,(116742545,2305501),(94631518,2874021),rt3,(167068934,1569102),(134798576,1982081),(138770310,1922234)] [rt69,rt69,rt69,rt69,rt69,rt69,rt1037,rt1037,rt1,rt3,rt780,rt183,rt183,rt183,rt780,rt183,rt183,rt183,rt780,rt183,rt183,(117979990,2281727),(118474808,2272220),(134798576,1982081),(138770310,1922234)],
quote90 11937 107627056160 3139329724 164689428 1596292 0 0 0 0 0 0 [rt0,rt0,rt1,rt0,rt1,rt4,rt4,rt3,rt2,rt0,rt4,rt0,rt3,rt2,rt0,rt2,rt1,rt1,rt2,(121989204,2204702),(98353168,2765693),rt3,(169276638,1543875),(135379752,1973324),(139167913,1916242)] [rt16,rt16,rt16,rt16,rt16,rt16,rt257,rt257,rt3,(291266380,848784),rt781,rt184,rt184,rt184,rt781,rt184,rt184,rt184,rt781,rt184,rt184,(119404802,2254353),(120040374,2242143),(135379752,1973324),(139167913,1916242)],
quote90 11937 105311564238 2163425147 148804093 1777810 0 0 0 0 0 0 [rt3,(283207871,877117),rt3,rt3,rt1,rt854,rt3,rt3,rt0,rt2,rt2,rt4,rt2,rt0,rt0,rt3,rt1,rt0,rt0,(117578687,2289437),(95224625,2856441),rt3,(167420768,1565082),(134891196,1980685),(138833675,1921279)] [rt17,rt17,rt17,rt17,rt17,rt17,rt258,rt258,rt3,rt3,rt782,rt185,rt185,rt185,rt782,rt185,rt185,rt185,rt782,rt185,rt185,(118207058,2277365),(118724307,2267427),(134891196,1980685),(138833675,1921279)],
quote90 11937 111148243673 4354192845 182628866 1429514 0 0 0 0 0 0 [rt1,rt0,rt0,rt1,rt0,rt1,rt1,rt0,rt0,rt1,rt1,rt4,rt1,rt0,rt2,rt1,rt0,rt2,rt0,(126970036,2109009),(101886257,2663211),rt3,(171372487,1522802),(135931482,1965010),(139545370,1910555)] [rt18,rt18,rt18,rt18,rt18,rt18,rt259,rt259,rt1,rt1,rt783,rt186,rt186,rt186,rt783,rt186,rt186,rt186,rt783,rt186,rt186,(120757424,2228367),(121526618,2213589),(135931482,1965010),(139545370,1910555)]]
private theorem success : checkAll pk1_26_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23199423900164952,41670419611102280,37026415570905792,49255086596041712,31859087612568188,45579773751142448,43786770281206632,51265131733979488⟩,⟨23199423672976444,38272239469800192,32601778009080212,44210741618845696,28998305623246468,41475333314917680,37535796038750048,46548971543362976⟩,⟨15836391354280392,30265679828101488,29283299847891464,36611911887168072,26988026386941912,34628140128255264,32706285739163168,39066289070665416⟩,⟨15836387038127880,28772117582202584,29283295531738952,35853331938879908,25248523857569820,33837317021335232,32706281423010656,38407968620199512⟩,⟨13440406918539762,27126667812954572,28060844712638272,34300250191824536,23446744122936528,32171525239255260,31592916539000720,36934458949543120⟩,⟨12469354417567474,27126667300758520,25136756641622520,32865533203854492,22309659837513572,31598245474070500,29415167350186216,35627742321262788⟩,⟨11073215756087124,24398956556614520,25136752106682232,31427213748140092,21270476064170568,29448825256375352,29086054299202564,34237403465484004⟩,⟨11073215219365724,24398956019893120,23378809526136444,30548681062477996,20420703835108884,29028002328007216,27714915070021692,33381318186778520⟩,⟨6347431789242554,23366640540724724,21620862698912544,29492749498044668,16930791868656510,27843456929454252,25644667493929212,32055723037544420⟩,⟨6347431143261958,21448982570633460,21620862052931948,28605775691598480,16930791222675914,26613860220285180,25644666847948616,31333349935945208⟩,⟨6347430804079286,21448982231450788,21620861713749276,28605775352415808,16930790883493242,26613859881102508,25644666508765944,31333349596762536⟩,⟨5837380867610145,19579261686585292,21620857059891680,27740971867104260,16815052316779890,25414999065636148,25644661854908348,30629031798676796⟩,⟨5837380357942089,19579261176917236,18990277184843368,25208964208945320,16001890959025188,24982721713075436,23789149935499708,29509704388601792⟩,⟨1390928676285513,13953055925991072,13729118031215354,19178966655687640,11936086295724448,18364694546243628,17896194765711582,22565308977842800⟩,⟨8398195836,5576558496455124,5849130485227375,11425680583486662,7409207705421596,13046443207594612,13258329792453136,18895565294626152⟩]
private theorem credit : claim92 pk1_26_18_0_0 mn introIndices startCap (flat92 52461175205889104) qs92 = true := by decide +kernel
private theorem amount : price pk1_26_18_0_0 lg 52461175205889104 ≤ 96452110773784898 := by decide +kernel
theorem cert : Cert pk1_26_18_0_0 vx1 96452110773784898 := approve _ lg mn tickets _ success 52461175205889104 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk1_26_18_0_0 96452110773784898 ≤ 100354207949050674 := by decide +kernel
end pk1_26_18_0_0_v

end
end Band78A1.Early80

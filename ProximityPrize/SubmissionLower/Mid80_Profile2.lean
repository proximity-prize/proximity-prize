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
def p_27_11_9_0_0 : Profile := ⟨HS21, ML57, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_27_11_9_0_0_seedTab (i : ℕ) : Mass := ML58.getD i (fun _ => 0)
private theorem p_27_11_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_11_9_0_0.cutWeight 0) i k = p_27_11_9_0_0_seedTab i k := running_eq_table_fast 25 (p_27_11_9_0_0.cutWeight 0) p_27_11_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_11_9_0_0_seedLimit_eq : p_27_11_9_0_0.seedLimit = (37031656247 / 25 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_11_9_0_0.cutWeight 0) p_27_11_9_0_0.history p_27_11_9_0_0_seedTab p_27_11_9_0_0_seedRun]; decide +kernel
private def p_27_11_9_0_0_pointTab (i : ℕ) : Mass := ML59.getD i (fun _ => 0)
private theorem p_27_11_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_11_9_0_0.cutWeight 2) i k = p_27_11_9_0_0_pointTab i k := running_eq_table_fast 25 (p_27_11_9_0_0.cutWeight 2) p_27_11_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_11_9_0_0_pointLimit_eq : p_27_11_9_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_11_9_0_0.cutWeight 2) (fun _ => p_27_11_9_0_0.initialMass) p_27_11_9_0_0_pointTab p_27_11_9_0_0_pointRun]; decide +kernel
theorem p_27_11_9_0_0_valid : p_27_11_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_11_9_0_0 W15 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_11_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_11_9_0_0
section Prof_p_27_16_0_0_0
def p_27_16_0_0_0 : Profile := ⟨HS115, ML281, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def p_27_16_0_0_0_seedTab (i : ℕ) : Mass := ML282.getD i (fun _ => 0)
private theorem p_27_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_16_0_0_0.cutWeight 0) i k = p_27_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_16_0_0_0.cutWeight 0) p_27_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_16_0_0_0_seedLimit_eq : p_27_16_0_0_0.seedLimit = 1628206474 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_16_0_0_0.cutWeight 0) p_27_16_0_0_0.history p_27_16_0_0_0_seedTab p_27_16_0_0_0_seedRun]; decide +kernel
private def p_27_16_0_0_0_pointTab (i : ℕ) : Mass := ML283.getD i (fun _ => 0)
private theorem p_27_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_16_0_0_0.cutWeight 2) i k = p_27_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_16_0_0_0.cutWeight 2) p_27_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_16_0_0_0_pointLimit_eq : p_27_16_0_0_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_16_0_0_0.cutWeight 2) (fun _ => p_27_16_0_0_0.initialMass) p_27_16_0_0_0_pointTab p_27_16_0_0_0_pointRun]; decide +kernel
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
def p_27_16_16_0_0 : Profile := ⟨HS209, ML438, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def p_27_16_16_0_0_seedTab (i : ℕ) : Mass := ML61.getD i (fun _ => 0)
private theorem p_27_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_16_16_0_0.cutWeight 0) i k = p_27_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_27_16_16_0_0.cutWeight 0) p_27_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_16_16_0_0_seedLimit_eq : p_27_16_16_0_0.seedLimit = 1619443350 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_16_16_0_0.cutWeight 0) p_27_16_16_0_0.history p_27_16_16_0_0_seedTab p_27_16_16_0_0_seedRun]; decide +kernel
private def p_27_16_16_0_0_pointTab (i : ℕ) : Mass := ML62.getD i (fun _ => 0)
private theorem p_27_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_16_16_0_0.cutWeight 2) i k = p_27_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_27_16_16_0_0.cutWeight 2) p_27_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_16_16_0_0_pointLimit_eq : p_27_16_16_0_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_16_16_0_0.cutWeight 2) (fun _ => p_27_16_16_0_0.initialMass) p_27_16_16_0_0_pointTab p_27_16_16_0_0_pointRun]; decide +kernel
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
def p_27_17_0_0_0 : Profile := ⟨HS302, ML439, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def p_27_17_0_0_0_seedTab (i : ℕ) : Mass := ML282.getD i (fun _ => 0)
private theorem p_27_17_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_0_0_0.cutWeight 0) i k = p_27_17_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_17_0_0_0.cutWeight 0) p_27_17_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_17_0_0_0_seedLimit_eq : p_27_17_0_0_0.seedLimit = 1623215354 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_17_0_0_0.cutWeight 0) p_27_17_0_0_0.history p_27_17_0_0_0_seedTab p_27_17_0_0_0_seedRun]; decide +kernel
private def p_27_17_0_0_0_pointTab (i : ℕ) : Mass := ML283.getD i (fun _ => 0)
private theorem p_27_17_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_0_0_0.cutWeight 2) i k = p_27_17_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_17_0_0_0.cutWeight 2) p_27_17_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_17_0_0_0_pointLimit_eq : p_27_17_0_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_17_0_0_0.cutWeight 2) (fun _ => p_27_17_0_0_0.initialMass) p_27_17_0_0_0_pointTab p_27_17_0_0_0_pointRun]; decide +kernel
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
def p_27_17_16_0_0 : Profile := ⟨HS22, ML60, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def p_27_17_16_0_0_seedTab (i : ℕ) : Mass := ML61.getD i (fun _ => 0)
private theorem p_27_17_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_16_0_0.cutWeight 0) i k = p_27_17_16_0_0_seedTab i k := running_eq_table_fast 25 (p_27_17_16_0_0.cutWeight 0) p_27_17_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_17_16_0_0_seedLimit_eq : p_27_17_16_0_0.seedLimit = 1614452230 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_17_16_0_0.cutWeight 0) p_27_17_16_0_0.history p_27_17_16_0_0_seedTab p_27_17_16_0_0_seedRun]; decide +kernel
private def p_27_17_16_0_0_pointTab (i : ℕ) : Mass := ML62.getD i (fun _ => 0)
private theorem p_27_17_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_16_0_0.cutWeight 2) i k = p_27_17_16_0_0_pointTab i k := running_eq_table_fast 25 (p_27_17_16_0_0.cutWeight 2) p_27_17_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_17_16_0_0_pointLimit_eq : p_27_17_16_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_17_16_0_0.cutWeight 2) (fun _ => p_27_17_16_0_0.initialMass) p_27_17_16_0_0_pointTab p_27_17_16_0_0_pointRun]; decide +kernel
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
def p_27_17_17_0_0 : Profile := ⟨HS116, ML60, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def p_27_17_17_0_0_seedTab (i : ℕ) : Mass := ML61.getD i (fun _ => 0)
private theorem p_27_17_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_17_0_0.cutWeight 0) i k = p_27_17_17_0_0_seedTab i k := running_eq_table_fast 25 (p_27_17_17_0_0.cutWeight 0) p_27_17_17_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_17_17_0_0_seedLimit_eq : p_27_17_17_0_0.seedLimit = 1614452230 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_17_17_0_0.cutWeight 0) p_27_17_17_0_0.history p_27_17_17_0_0_seedTab p_27_17_17_0_0_seedRun]; decide +kernel
private def p_27_17_17_0_0_pointTab (i : ℕ) : Mass := ML62.getD i (fun _ => 0)
private theorem p_27_17_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_17_0_0.cutWeight 2) i k = p_27_17_17_0_0_pointTab i k := running_eq_table_fast 25 (p_27_17_17_0_0.cutWeight 2) p_27_17_17_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_17_17_0_0_pointLimit_eq : p_27_17_17_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_17_17_0_0.cutWeight 2) (fun _ => p_27_17_17_0_0.initialMass) p_27_17_17_0_0_pointTab p_27_17_17_0_0_pointRun]; decide +kernel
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
def p_27_17_1_0_0 : Profile := ⟨HS210, ML439, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def p_27_17_1_0_0_seedTab (i : ℕ) : Mass := ML282.getD i (fun _ => 0)
private theorem p_27_17_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_1_0_0.cutWeight 0) i k = p_27_17_1_0_0_seedTab i k := running_eq_table_fast 25 (p_27_17_1_0_0.cutWeight 0) p_27_17_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_17_1_0_0_seedLimit_eq : p_27_17_1_0_0.seedLimit = 1623215354 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_17_1_0_0.cutWeight 0) p_27_17_1_0_0.history p_27_17_1_0_0_seedTab p_27_17_1_0_0_seedRun]; decide +kernel
private def p_27_17_1_0_0_pointTab (i : ℕ) : Mass := ML283.getD i (fun _ => 0)
private theorem p_27_17_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_1_0_0.cutWeight 2) i k = p_27_17_1_0_0_pointTab i k := running_eq_table_fast 25 (p_27_17_1_0_0.cutWeight 2) p_27_17_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_17_1_0_0_pointLimit_eq : p_27_17_1_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_17_1_0_0.cutWeight 2) (fun _ => p_27_17_1_0_0.initialMass) p_27_17_1_0_0_pointTab p_27_17_1_0_0_pointRun]; decide +kernel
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
def p_27_1_0_0_0 : Profile := ⟨HS303, ML63, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_27_1_0_0_0_seedTab (i : ℕ) : Mass := ML55.getD i (fun _ => 0)
private theorem p_27_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_1_0_0_0.cutWeight 0) i k = p_27_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_1_0_0_0.cutWeight 0) p_27_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_1_0_0_0_seedLimit_eq : p_27_1_0_0_0.seedLimit = 1632347330 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_1_0_0_0.cutWeight 0) p_27_1_0_0_0.history p_27_1_0_0_0_seedTab p_27_1_0_0_0_seedRun]; decide +kernel
private def p_27_1_0_0_0_pointTab (i : ℕ) : Mass := ML56.getD i (fun _ => 0)
private theorem p_27_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_1_0_0_0.cutWeight 2) i k = p_27_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_1_0_0_0.cutWeight 2) p_27_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_1_0_0_0_pointLimit_eq : p_27_1_0_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_1_0_0_0.cutWeight 2) (fun _ => p_27_1_0_0_0.initialMass) p_27_1_0_0_0_pointTab p_27_1_0_0_0_pointRun]; decide +kernel
theorem p_27_1_0_0_0_valid : p_27_1_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_1_0_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_1_0_0_0
section Prof_p_27_1_1_0_0
def p_27_1_1_0_0 : Profile := ⟨HS23, ML63, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_27_1_1_0_0_seedTab (i : ℕ) : Mass := ML55.getD i (fun _ => 0)
private theorem p_27_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_1_1_0_0.cutWeight 0) i k = p_27_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_27_1_1_0_0.cutWeight 0) p_27_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_1_1_0_0_seedLimit_eq : p_27_1_1_0_0.seedLimit = 1632347330 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_1_1_0_0.cutWeight 0) p_27_1_1_0_0.history p_27_1_1_0_0_seedTab p_27_1_1_0_0_seedRun]; decide +kernel
private def p_27_1_1_0_0_pointTab (i : ℕ) : Mass := ML56.getD i (fun _ => 0)
private theorem p_27_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_1_1_0_0.cutWeight 2) i k = p_27_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_27_1_1_0_0.cutWeight 2) p_27_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_1_1_0_0_pointLimit_eq : p_27_1_1_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_1_1_0_0.cutWeight 2) (fun _ => p_27_1_1_0_0.initialMass) p_27_1_1_0_0_pointTab p_27_1_1_0_0_pointRun]; decide +kernel
theorem p_27_1_1_0_0_valid : p_27_1_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_1_1_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_1_1_0_0
section Prof_p_27_24_0_0_0
def p_27_24_0_0_0 : Profile := ⟨HS117, ML284, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def p_27_24_0_0_0_seedTab (i : ℕ) : Mass := ML65.getD i (fun _ => 0)
private theorem p_27_24_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_0_0_0.cutWeight 0) i k = p_27_24_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_24_0_0_0.cutWeight 0) p_27_24_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_24_0_0_0_seedLimit_eq : p_27_24_0_0_0.seedLimit = 1614279872 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_24_0_0_0.cutWeight 0) p_27_24_0_0_0.history p_27_24_0_0_0_seedTab p_27_24_0_0_0_seedRun]; decide +kernel
private def p_27_24_0_0_0_pointTab (i : ℕ) : Mass := ML66.getD i (fun _ => 0)
private theorem p_27_24_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_0_0_0.cutWeight 2) i k = p_27_24_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_24_0_0_0.cutWeight 2) p_27_24_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_24_0_0_0_pointLimit_eq : p_27_24_0_0_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_24_0_0_0.cutWeight 2) (fun _ => p_27_24_0_0_0.initialMass) p_27_24_0_0_0_pointTab p_27_24_0_0_0_pointRun]; decide +kernel
theorem p_27_24_0_0_0_valid : p_27_24_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_24_0_0_0 W52 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_24_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_24_0_0_0
section Prof_p_27_24_16_0_0
def p_27_24_16_0_0 : Profile := ⟨HS211, ML440, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def p_27_24_16_0_0_seedTab (i : ℕ) : Mass := ML68.getD i (fun _ => 0)
private theorem p_27_24_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_16_0_0.cutWeight 0) i k = p_27_24_16_0_0_seedTab i k := running_eq_table_fast 25 (p_27_24_16_0_0.cutWeight 0) p_27_24_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_24_16_0_0_seedLimit_eq : p_27_24_16_0_0.seedLimit = 1605434568 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_24_16_0_0.cutWeight 0) p_27_24_16_0_0.history p_27_24_16_0_0_seedTab p_27_24_16_0_0_seedRun]; decide +kernel
private def p_27_24_16_0_0_pointTab (i : ℕ) : Mass := ML69.getD i (fun _ => 0)
private theorem p_27_24_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_16_0_0.cutWeight 2) i k = p_27_24_16_0_0_pointTab i k := running_eq_table_fast 25 (p_27_24_16_0_0.cutWeight 2) p_27_24_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_24_16_0_0_pointLimit_eq : p_27_24_16_0_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_24_16_0_0.cutWeight 2) (fun _ => p_27_24_16_0_0.initialMass) p_27_24_16_0_0_pointTab p_27_24_16_0_0_pointRun]; decide +kernel
theorem p_27_24_16_0_0_valid : p_27_24_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_24_16_0_0 W52 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_24_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_24_16_0_0
section Prof_p_27_24_24_0_0
def p_27_24_24_0_0 : Profile := ⟨HS304, ML561, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def p_27_24_24_0_0_seedTab (i : ℕ) : Mass := ML68.getD i (fun _ => 0)
private theorem p_27_24_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_24_0_0.cutWeight 0) i k = p_27_24_24_0_0_seedTab i k := running_eq_table_fast 25 (p_27_24_24_0_0.cutWeight 0) p_27_24_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_24_24_0_0_seedLimit_eq : p_27_24_24_0_0.seedLimit = (39785565672 / 25 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_24_24_0_0.cutWeight 0) p_27_24_24_0_0.history p_27_24_24_0_0_seedTab p_27_24_24_0_0_seedRun]; decide +kernel
private def p_27_24_24_0_0_pointTab (i : ℕ) : Mass := ML69.getD i (fun _ => 0)
private theorem p_27_24_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_24_0_0.cutWeight 2) i k = p_27_24_24_0_0_pointTab i k := running_eq_table_fast 25 (p_27_24_24_0_0.cutWeight 2) p_27_24_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_24_24_0_0_pointLimit_eq : p_27_24_24_0_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_24_24_0_0.cutWeight 2) (fun _ => p_27_24_24_0_0.initialMass) p_27_24_24_0_0_pointTab p_27_24_24_0_0_pointRun]; decide +kernel
theorem p_27_24_24_0_0_valid : p_27_24_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_24_24_0_0 W16 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_24_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_24_24_0_0
section Prof_p_27_24_8_0_0
def p_27_24_8_0_0 : Profile := ⟨HS24, ML64, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def p_27_24_8_0_0_seedTab (i : ℕ) : Mass := ML65.getD i (fun _ => 0)
private theorem p_27_24_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_8_0_0.cutWeight 0) i k = p_27_24_8_0_0_seedTab i k := running_eq_table_fast 25 (p_27_24_8_0_0.cutWeight 0) p_27_24_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_24_8_0_0_seedLimit_eq : p_27_24_8_0_0.seedLimit = (39905578697 / 25 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_24_8_0_0.cutWeight 0) p_27_24_8_0_0.history p_27_24_8_0_0_seedTab p_27_24_8_0_0_seedRun]; decide +kernel
private def p_27_24_8_0_0_pointTab (i : ℕ) : Mass := ML66.getD i (fun _ => 0)
private theorem p_27_24_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_8_0_0.cutWeight 2) i k = p_27_24_8_0_0_pointTab i k := running_eq_table_fast 25 (p_27_24_8_0_0.cutWeight 2) p_27_24_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_24_8_0_0_pointLimit_eq : p_27_24_8_0_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_24_8_0_0.cutWeight 2) (fun _ => p_27_24_8_0_0.initialMass) p_27_24_8_0_0_pointTab p_27_24_8_0_0_pointRun]; decide +kernel
theorem p_27_24_8_0_0_valid : p_27_24_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_24_8_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_24_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_24_8_0_0
section Prof_p_27_25_0_0_0
def p_27_25_0_0_0 : Profile := ⟨HS118, ML285, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def p_27_25_0_0_0_seedTab (i : ℕ) : Mass := ML65.getD i (fun _ => 0)
private theorem p_27_25_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_0_0_0.cutWeight 0) i k = p_27_25_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_0_0_0.cutWeight 0) p_27_25_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_0_0_0_seedLimit_eq : p_27_25_0_0_0.seedLimit = 1609288752 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_0_0_0.cutWeight 0) p_27_25_0_0_0.history p_27_25_0_0_0_seedTab p_27_25_0_0_0_seedRun]; decide +kernel
private def p_27_25_0_0_0_pointTab (i : ℕ) : Mass := ML66.getD i (fun _ => 0)
private theorem p_27_25_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_0_0_0.cutWeight 2) i k = p_27_25_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_0_0_0.cutWeight 2) p_27_25_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_0_0_0_pointLimit_eq : p_27_25_0_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_0_0_0.cutWeight 2) (fun _ => p_27_25_0_0_0.initialMass) p_27_25_0_0_0_pointTab p_27_25_0_0_0_pointRun]; decide +kernel
theorem p_27_25_0_0_0_valid : p_27_25_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_25_0_0_0 W52 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_25_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_25_0_0_0
section Prof_p_27_25_17_0_0
def p_27_25_17_0_0 : Profile := ⟨HS212, ML441, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def p_27_25_17_0_0_seedTab (i : ℕ) : Mass := ML68.getD i (fun _ => 0)
private theorem p_27_25_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_17_0_0.cutWeight 0) i k = p_27_25_17_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_17_0_0.cutWeight 0) p_27_25_17_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_17_0_0_seedLimit_eq : p_27_25_17_0_0.seedLimit = 1600443448 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_17_0_0.cutWeight 0) p_27_25_17_0_0.history p_27_25_17_0_0_seedTab p_27_25_17_0_0_seedRun]; decide +kernel
private def p_27_25_17_0_0_pointTab (i : ℕ) : Mass := ML69.getD i (fun _ => 0)
private theorem p_27_25_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_17_0_0.cutWeight 2) i k = p_27_25_17_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_17_0_0.cutWeight 2) p_27_25_17_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_17_0_0_pointLimit_eq : p_27_25_17_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_17_0_0.cutWeight 2) (fun _ => p_27_25_17_0_0.initialMass) p_27_25_17_0_0_pointTab p_27_25_17_0_0_pointRun]; decide +kernel
theorem p_27_25_17_0_0_valid : p_27_25_17_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_25_17_0_0 W52 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_25_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_25_17_0_0
section Prof_p_27_25_1_0_0
def p_27_25_1_0_0 : Profile := ⟨HS305, ML285, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def p_27_25_1_0_0_seedTab (i : ℕ) : Mass := ML65.getD i (fun _ => 0)
private theorem p_27_25_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_1_0_0.cutWeight 0) i k = p_27_25_1_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_1_0_0.cutWeight 0) p_27_25_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_1_0_0_seedLimit_eq : p_27_25_1_0_0.seedLimit = 1609288752 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_1_0_0.cutWeight 0) p_27_25_1_0_0.history p_27_25_1_0_0_seedTab p_27_25_1_0_0_seedRun]; decide +kernel
private def p_27_25_1_0_0_pointTab (i : ℕ) : Mass := ML66.getD i (fun _ => 0)
private theorem p_27_25_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_1_0_0.cutWeight 2) i k = p_27_25_1_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_1_0_0.cutWeight 2) p_27_25_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_1_0_0_pointLimit_eq : p_27_25_1_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_1_0_0.cutWeight 2) (fun _ => p_27_25_1_0_0.initialMass) p_27_25_1_0_0_pointTab p_27_25_1_0_0_pointRun]; decide +kernel
theorem p_27_25_1_0_0_valid : p_27_25_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_25_1_0_0 W52 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_25_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_25_1_0_0
section Prof_p_27_25_24_0_0
def p_27_25_24_0_0 : Profile := ⟨HS25, ML67, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def p_27_25_24_0_0_seedTab (i : ℕ) : Mass := ML68.getD i (fun _ => 0)
private theorem p_27_25_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_24_0_0.cutWeight 0) i k = p_27_25_24_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_24_0_0.cutWeight 0) p_27_25_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_24_0_0_seedLimit_eq : p_27_25_24_0_0.seedLimit = (39660787672 / 25 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_24_0_0.cutWeight 0) p_27_25_24_0_0.history p_27_25_24_0_0_seedTab p_27_25_24_0_0_seedRun]; decide +kernel
private def p_27_25_24_0_0_pointTab (i : ℕ) : Mass := ML69.getD i (fun _ => 0)
private theorem p_27_25_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_24_0_0.cutWeight 2) i k = p_27_25_24_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_24_0_0.cutWeight 2) p_27_25_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_24_0_0_pointLimit_eq : p_27_25_24_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_24_0_0.cutWeight 2) (fun _ => p_27_25_24_0_0.initialMass) p_27_25_24_0_0_pointTab p_27_25_24_0_0_pointRun]; decide +kernel
theorem p_27_25_24_0_0_valid : p_27_25_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_25_24_0_0 W16 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_25_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_25_24_0_0
section Prof_p_27_25_25_0_0
def p_27_25_25_0_0 : Profile := ⟨HS119, ML67, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def p_27_25_25_0_0_seedTab (i : ℕ) : Mass := ML68.getD i (fun _ => 0)
private theorem p_27_25_25_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_25_0_0.cutWeight 0) i k = p_27_25_25_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_25_0_0.cutWeight 0) p_27_25_25_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_25_0_0_seedLimit_eq : p_27_25_25_0_0.seedLimit = (39660787672 / 25 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_25_0_0.cutWeight 0) p_27_25_25_0_0.history p_27_25_25_0_0_seedTab p_27_25_25_0_0_seedRun]; decide +kernel
private def p_27_25_25_0_0_pointTab (i : ℕ) : Mass := ML69.getD i (fun _ => 0)
private theorem p_27_25_25_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_25_0_0.cutWeight 2) i k = p_27_25_25_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_25_0_0.cutWeight 2) p_27_25_25_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_25_0_0_pointLimit_eq : p_27_25_25_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_25_0_0.cutWeight 2) (fun _ => p_27_25_25_0_0.initialMass) p_27_25_25_0_0_pointTab p_27_25_25_0_0_pointRun]; decide +kernel
theorem p_27_25_25_0_0_valid : p_27_25_25_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_25_25_0_0 W16 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_25_25_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_25_25_0_0
section Prof_p_27_25_8_0_0
def p_27_25_8_0_0 : Profile := ⟨HS213, ML442, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def p_27_25_8_0_0_seedTab (i : ℕ) : Mass := ML65.getD i (fun _ => 0)
private theorem p_27_25_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_8_0_0.cutWeight 0) i k = p_27_25_8_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_8_0_0.cutWeight 0) p_27_25_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_8_0_0_seedLimit_eq : p_27_25_8_0_0.seedLimit = (39780800697 / 25 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_8_0_0.cutWeight 0) p_27_25_8_0_0.history p_27_25_8_0_0_seedTab p_27_25_8_0_0_seedRun]; decide +kernel
private def p_27_25_8_0_0_pointTab (i : ℕ) : Mass := ML66.getD i (fun _ => 0)
private theorem p_27_25_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_8_0_0.cutWeight 2) i k = p_27_25_8_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_8_0_0.cutWeight 2) p_27_25_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_8_0_0_pointLimit_eq : p_27_25_8_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_8_0_0.cutWeight 2) (fun _ => p_27_25_8_0_0.initialMass) p_27_25_8_0_0_pointTab p_27_25_8_0_0_pointRun]; decide +kernel
theorem p_27_25_8_0_0_valid : p_27_25_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_25_8_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_25_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_25_8_0_0
section Prof_p_27_25_9_0_0
def p_27_25_9_0_0 : Profile := ⟨HS306, ML442, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def p_27_25_9_0_0_seedTab (i : ℕ) : Mass := ML65.getD i (fun _ => 0)
private theorem p_27_25_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_9_0_0.cutWeight 0) i k = p_27_25_9_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_9_0_0.cutWeight 0) p_27_25_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_9_0_0_seedLimit_eq : p_27_25_9_0_0.seedLimit = (39780800697 / 25 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_9_0_0.cutWeight 0) p_27_25_9_0_0.history p_27_25_9_0_0_seedTab p_27_25_9_0_0_seedRun]; decide +kernel
private def p_27_25_9_0_0_pointTab (i : ℕ) : Mass := ML66.getD i (fun _ => 0)
private theorem p_27_25_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_9_0_0.cutWeight 2) i k = p_27_25_9_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_9_0_0.cutWeight 2) p_27_25_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_9_0_0_pointLimit_eq : p_27_25_9_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_9_0_0.cutWeight 2) (fun _ => p_27_25_9_0_0.initialMass) p_27_25_9_0_0_pointTab p_27_25_9_0_0_pointRun]; decide +kernel
theorem p_27_25_9_0_0_valid : p_27_25_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_25_9_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_25_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_25_9_0_0
section Prof_p_27_26_24_0_0
def p_27_26_24_0_0 : Profile := ⟨HS26, ML70, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def p_27_26_24_0_0_seedTab (i : ℕ) : Mass := ML71.getD i (fun _ => 0)
private theorem p_27_26_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_26_24_0_0.cutWeight 0) i k = p_27_26_24_0_0_seedTab i k := running_eq_table_fast 25 (p_27_26_24_0_0.cutWeight 0) p_27_26_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_26_24_0_0_seedLimit_eq : p_27_26_24_0_0.seedLimit = (36981703122 / 25 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_26_24_0_0.cutWeight 0) p_27_26_24_0_0.history p_27_26_24_0_0_seedTab p_27_26_24_0_0_seedRun]; decide +kernel
private def p_27_26_24_0_0_pointTab (i : ℕ) : Mass := ML72.getD i (fun _ => 0)
private theorem p_27_26_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_26_24_0_0.cutWeight 2) i k = p_27_26_24_0_0_pointTab i k := running_eq_table_fast 25 (p_27_26_24_0_0.cutWeight 2) p_27_26_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_26_24_0_0_pointLimit_eq : p_27_26_24_0_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_26_24_0_0.cutWeight 2) (fun _ => p_27_26_24_0_0.initialMass) p_27_26_24_0_0_pointTab p_27_26_24_0_0_pointRun]; decide +kernel
theorem p_27_26_24_0_0_valid : p_27_26_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_26_24_0_0 W17 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_26_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_26_24_0_0
section Prof_p_27_27_0_0_0
def p_27_27_0_0_0 : Profile := ⟨HS120, ML286, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def p_27_27_0_0_0_seedTab (i : ℕ) : Mass := ML287.getD i (fun _ => 0)
private theorem p_27_27_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_0_0_0.cutWeight 0) i k = p_27_27_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_27_0_0_0.cutWeight 0) p_27_27_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_27_0_0_0_seedLimit_eq : p_27_27_0_0_0.seedLimit = 1497134250 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_27_0_0_0.cutWeight 0) p_27_27_0_0_0.history p_27_27_0_0_0_seedTab p_27_27_0_0_0_seedRun]; decide +kernel
private def p_27_27_0_0_0_pointTab (i : ℕ) : Mass := ML288.getD i (fun _ => 0)
private theorem p_27_27_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_0_0_0.cutWeight 2) i k = p_27_27_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_27_0_0_0.cutWeight 2) p_27_27_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_27_0_0_0_pointLimit_eq : p_27_27_0_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_27_0_0_0.cutWeight 2) (fun _ => p_27_27_0_0_0.initialMass) p_27_27_0_0_0_pointTab p_27_27_0_0_0_pointRun]; decide +kernel
theorem p_27_27_0_0_0_valid : p_27_27_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_27_0_0_0 W54 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_27_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_27_0_0_0
section Prof_p_27_27_11_0_0
def p_27_27_11_0_0 : Profile := ⟨HS214, ML443, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def p_27_27_11_0_0_seedTab (i : ℕ) : Mass := ML74.getD i (fun _ => 0)
private theorem p_27_27_11_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_11_0_0.cutWeight 0) i k = p_27_27_11_0_0_seedTab i k := running_eq_table_fast 25 (p_27_27_11_0_0.cutWeight 0) p_27_27_11_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_27_11_0_0_seedLimit_eq : p_27_27_11_0_0.seedLimit = (33358117497 / 25 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_27_11_0_0.cutWeight 0) p_27_27_11_0_0.history p_27_27_11_0_0_seedTab p_27_27_11_0_0_seedRun]; decide +kernel
private def p_27_27_11_0_0_pointTab (i : ℕ) : Mass := ML75.getD i (fun _ => 0)
private theorem p_27_27_11_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_11_0_0.cutWeight 2) i k = p_27_27_11_0_0_pointTab i k := running_eq_table_fast 25 (p_27_27_11_0_0.cutWeight 2) p_27_27_11_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_27_11_0_0_pointLimit_eq : p_27_27_11_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_27_11_0_0.cutWeight 2) (fun _ => p_27_27_11_0_0.initialMass) p_27_27_11_0_0_pointTab p_27_27_11_0_0_pointRun]; decide +kernel
theorem p_27_27_11_0_0_valid : p_27_27_11_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_27_11_0_0 W53 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_27_11_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_27_11_0_0
section Prof_p_27_27_19_0_0
def p_27_27_19_0_0 : Profile := ⟨HS307, ML562, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def p_27_27_19_0_0_seedTab (i : ℕ) : Mass := ML563.getD i (fun _ => 0)
private theorem p_27_27_19_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_19_0_0.cutWeight 0) i k = p_27_27_19_0_0_seedTab i k := running_eq_table_fast 25 (p_27_27_19_0_0.cutWeight 0) p_27_27_19_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_27_19_0_0_seedLimit_eq : p_27_27_19_0_0.seedLimit = 1339632388 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_27_19_0_0.cutWeight 0) p_27_27_19_0_0.history p_27_27_19_0_0_seedTab p_27_27_19_0_0_seedRun]; decide +kernel
private def p_27_27_19_0_0_pointTab (i : ℕ) : Mass := ML564.getD i (fun _ => 0)
private theorem p_27_27_19_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_19_0_0.cutWeight 2) i k = p_27_27_19_0_0_pointTab i k := running_eq_table_fast 25 (p_27_27_19_0_0.cutWeight 2) p_27_27_19_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_27_19_0_0_pointLimit_eq : p_27_27_19_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_27_19_0_0.cutWeight 2) (fun _ => p_27_27_19_0_0.initialMass) p_27_27_19_0_0_pointTab p_27_27_19_0_0_pointRun]; decide +kernel
theorem p_27_27_19_0_0_valid : p_27_27_19_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_27_19_0_0 W9 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_27_19_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_27_19_0_0
section Prof_p_27_27_3_0_0
def p_27_27_3_0_0 : Profile := ⟨HS27, ML73, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def p_27_27_3_0_0_seedTab (i : ℕ) : Mass := ML74.getD i (fun _ => 0)
private theorem p_27_27_3_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_3_0_0.cutWeight 0) i k = p_27_27_3_0_0_seedTab i k := running_eq_table_fast 25 (p_27_27_3_0_0.cutWeight 0) p_27_27_3_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_27_3_0_0_seedLimit_eq : p_27_27_3_0_0.seedLimit = 1348477692 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_27_3_0_0.cutWeight 0) p_27_27_3_0_0.history p_27_27_3_0_0_seedTab p_27_27_3_0_0_seedRun]; decide +kernel
private def p_27_27_3_0_0_pointTab (i : ℕ) : Mass := ML75.getD i (fun _ => 0)
private theorem p_27_27_3_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_3_0_0.cutWeight 2) i k = p_27_27_3_0_0_pointTab i k := running_eq_table_fast 25 (p_27_27_3_0_0.cutWeight 2) p_27_27_3_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_27_3_0_0_pointLimit_eq : p_27_27_3_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_27_3_0_0.cutWeight 2) (fun _ => p_27_27_3_0_0.initialMass) p_27_27_3_0_0_pointTab p_27_27_3_0_0_pointRun]; decide +kernel
theorem p_27_27_3_0_0_valid : p_27_27_3_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_27_3_0_0 W9 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_27_3_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_27_3_0_0
section Prof_p_27_2_0_0_0
def p_27_2_0_0_0 : Profile := ⟨HS121, ML289, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_27_2_0_0_0_seedTab (i : ℕ) : Mass := ML290.getD i (fun _ => 0)
private theorem p_27_2_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_2_0_0_0.cutWeight 0) i k = p_27_2_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_2_0_0_0.cutWeight 0) p_27_2_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_2_0_0_0_seedLimit_eq : p_27_2_0_0_0.seedLimit = 1525183948 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_2_0_0_0.cutWeight 0) p_27_2_0_0_0.history p_27_2_0_0_0_seedTab p_27_2_0_0_0_seedRun]; decide +kernel
private def p_27_2_0_0_0_pointTab (i : ℕ) : Mass := ML291.getD i (fun _ => 0)
private theorem p_27_2_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_2_0_0_0.cutWeight 2) i k = p_27_2_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_2_0_0_0.cutWeight 2) p_27_2_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_2_0_0_0_pointLimit_eq : p_27_2_0_0_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_2_0_0_0.cutWeight 2) (fun _ => p_27_2_0_0_0.initialMass) p_27_2_0_0_0_pointTab p_27_2_0_0_0_pointRun]; decide +kernel
theorem p_27_2_0_0_0_valid : p_27_2_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_2_0_0_0 W55 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_2_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_2_0_0_0
section Prof_p_27_3_0_0_0
def p_27_3_0_0_0 : Profile := ⟨HS215, ML444, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_27_3_0_0_0_seedTab (i : ℕ) : Mass := ML290.getD i (fun _ => 0)
private theorem p_27_3_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_3_0_0_0.cutWeight 0) i k = p_27_3_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_3_0_0_0.cutWeight 0) p_27_3_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_3_0_0_0_seedLimit_eq : p_27_3_0_0_0.seedLimit = 1520192828 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_3_0_0_0.cutWeight 0) p_27_3_0_0_0.history p_27_3_0_0_0_seedTab p_27_3_0_0_0_seedRun]; decide +kernel
private def p_27_3_0_0_0_pointTab (i : ℕ) : Mass := ML291.getD i (fun _ => 0)
private theorem p_27_3_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_3_0_0_0.cutWeight 2) i k = p_27_3_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_3_0_0_0.cutWeight 2) p_27_3_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_3_0_0_0_pointLimit_eq : p_27_3_0_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_3_0_0_0.cutWeight 2) (fun _ => p_27_3_0_0_0.initialMass) p_27_3_0_0_0_pointTab p_27_3_0_0_0_pointRun]; decide +kernel
theorem p_27_3_0_0_0_valid : p_27_3_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_3_0_0_0 W55 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_3_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_3_0_0_0
section Prof_p_27_3_1_0_0
def p_27_3_1_0_0 : Profile := ⟨HS308, ML444, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_27_3_1_0_0_seedTab (i : ℕ) : Mass := ML290.getD i (fun _ => 0)
private theorem p_27_3_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_3_1_0_0.cutWeight 0) i k = p_27_3_1_0_0_seedTab i k := running_eq_table_fast 25 (p_27_3_1_0_0.cutWeight 0) p_27_3_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_3_1_0_0_seedLimit_eq : p_27_3_1_0_0.seedLimit = 1520192828 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_3_1_0_0.cutWeight 0) p_27_3_1_0_0.history p_27_3_1_0_0_seedTab p_27_3_1_0_0_seedRun]; decide +kernel
private def p_27_3_1_0_0_pointTab (i : ℕ) : Mass := ML291.getD i (fun _ => 0)
private theorem p_27_3_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_3_1_0_0.cutWeight 2) i k = p_27_3_1_0_0_pointTab i k := running_eq_table_fast 25 (p_27_3_1_0_0.cutWeight 2) p_27_3_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_3_1_0_0_pointLimit_eq : p_27_3_1_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_3_1_0_0.cutWeight 2) (fun _ => p_27_3_1_0_0.initialMass) p_27_3_1_0_0_pointTab p_27_3_1_0_0_pointRun]; decide +kernel
theorem p_27_3_1_0_0_valid : p_27_3_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_3_1_0_0 W55 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_3_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_3_1_0_0
section Prof_p_27_8_0_0_0
def p_27_8_0_0_0 : Profile := ⟨HS28, ML76, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_27_8_0_0_0_seedTab (i : ℕ) : Mass := ML77.getD i (fun _ => 0)
private theorem p_27_8_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_8_0_0_0.cutWeight 0) i k = p_27_8_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_8_0_0_0.cutWeight 0) p_27_8_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_8_0_0_0_seedLimit_eq : p_27_8_0_0_0.seedLimit = 1623068748 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_8_0_0_0.cutWeight 0) p_27_8_0_0_0.history p_27_8_0_0_0_seedTab p_27_8_0_0_0_seedRun]; decide +kernel
private def p_27_8_0_0_0_pointTab (i : ℕ) : Mass := ML78.getD i (fun _ => 0)
private theorem p_27_8_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_8_0_0_0.cutWeight 2) i k = p_27_8_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_8_0_0_0.cutWeight 2) p_27_8_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_8_0_0_0_pointLimit_eq : p_27_8_0_0_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_8_0_0_0.cutWeight 2) (fun _ => p_27_8_0_0_0.initialMass) p_27_8_0_0_0_pointTab p_27_8_0_0_0_pointRun]; decide +kernel
theorem p_27_8_0_0_0_valid : p_27_8_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_8_0_0_0 W14 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_8_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_8_0_0_0
section Prof_p_27_8_8_0_0
def p_27_8_8_0_0 : Profile := ⟨HS122, ML292, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_27_8_8_0_0_seedTab (i : ℕ) : Mass := ML77.getD i (fun _ => 0)
private theorem p_27_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_8_8_0_0.cutWeight 0) i k = p_27_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_27_8_8_0_0.cutWeight 0) p_27_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_8_8_0_0_seedLimit_eq : p_27_8_8_0_0.seedLimit = (39960296797 / 25 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_8_8_0_0.cutWeight 0) p_27_8_8_0_0.history p_27_8_8_0_0_seedTab p_27_8_8_0_0_seedRun]; decide +kernel
private def p_27_8_8_0_0_pointTab (i : ℕ) : Mass := ML78.getD i (fun _ => 0)
private theorem p_27_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_8_8_0_0.cutWeight 2) i k = p_27_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_27_8_8_0_0.cutWeight 2) p_27_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_8_8_0_0_pointLimit_eq : p_27_8_8_0_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_8_8_0_0.cutWeight 2) (fun _ => p_27_8_8_0_0.initialMass) p_27_8_8_0_0_pointTab p_27_8_8_0_0_pointRun]; decide +kernel
theorem p_27_8_8_0_0_valid : p_27_8_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_8_8_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_8_8_0_0
section Prof_p_27_9_0_0_0
def p_27_9_0_0_0 : Profile := ⟨HS216, ML445, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_27_9_0_0_0_seedTab (i : ℕ) : Mass := ML77.getD i (fun _ => 0)
private theorem p_27_9_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_0_0_0.cutWeight 0) i k = p_27_9_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_9_0_0_0.cutWeight 0) p_27_9_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_9_0_0_0_seedLimit_eq : p_27_9_0_0_0.seedLimit = 1618077628 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_9_0_0_0.cutWeight 0) p_27_9_0_0_0.history p_27_9_0_0_0_seedTab p_27_9_0_0_0_seedRun]; decide +kernel
private def p_27_9_0_0_0_pointTab (i : ℕ) : Mass := ML78.getD i (fun _ => 0)
private theorem p_27_9_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_0_0_0.cutWeight 2) i k = p_27_9_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_9_0_0_0.cutWeight 2) p_27_9_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_9_0_0_0_pointLimit_eq : p_27_9_0_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_9_0_0_0.cutWeight 2) (fun _ => p_27_9_0_0_0.initialMass) p_27_9_0_0_0_pointTab p_27_9_0_0_0_pointRun]; decide +kernel
theorem p_27_9_0_0_0_valid : p_27_9_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_9_0_0_0 W14 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_9_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_9_0_0_0
section Prof_p_27_9_1_0_0
def p_27_9_1_0_0 : Profile := ⟨HS309, ML445, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_27_9_1_0_0_seedTab (i : ℕ) : Mass := ML77.getD i (fun _ => 0)
private theorem p_27_9_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_1_0_0.cutWeight 0) i k = p_27_9_1_0_0_seedTab i k := running_eq_table_fast 25 (p_27_9_1_0_0.cutWeight 0) p_27_9_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_9_1_0_0_seedLimit_eq : p_27_9_1_0_0.seedLimit = 1618077628 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_9_1_0_0.cutWeight 0) p_27_9_1_0_0.history p_27_9_1_0_0_seedTab p_27_9_1_0_0_seedRun]; decide +kernel
private def p_27_9_1_0_0_pointTab (i : ℕ) : Mass := ML78.getD i (fun _ => 0)
private theorem p_27_9_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_1_0_0.cutWeight 2) i k = p_27_9_1_0_0_pointTab i k := running_eq_table_fast 25 (p_27_9_1_0_0.cutWeight 2) p_27_9_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_9_1_0_0_pointLimit_eq : p_27_9_1_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_9_1_0_0.cutWeight 2) (fun _ => p_27_9_1_0_0.initialMass) p_27_9_1_0_0_pointTab p_27_9_1_0_0_pointRun]; decide +kernel
theorem p_27_9_1_0_0_valid : p_27_9_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_9_1_0_0 W14 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_9_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_9_1_0_0
section Prof_p_27_9_8_0_0
def p_27_9_8_0_0 : Profile := ⟨HS29, ML79, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_27_9_8_0_0_seedTab (i : ℕ) : Mass := ML77.getD i (fun _ => 0)
private theorem p_27_9_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_8_0_0.cutWeight 0) i k = p_27_9_8_0_0_seedTab i k := running_eq_table_fast 25 (p_27_9_8_0_0.cutWeight 0) p_27_9_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_9_8_0_0_seedLimit_eq : p_27_9_8_0_0.seedLimit = (39835518797 / 25 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_9_8_0_0.cutWeight 0) p_27_9_8_0_0.history p_27_9_8_0_0_seedTab p_27_9_8_0_0_seedRun]; decide +kernel
private def p_27_9_8_0_0_pointTab (i : ℕ) : Mass := ML78.getD i (fun _ => 0)
private theorem p_27_9_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_8_0_0.cutWeight 2) i k = p_27_9_8_0_0_pointTab i k := running_eq_table_fast 25 (p_27_9_8_0_0.cutWeight 2) p_27_9_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_9_8_0_0_pointLimit_eq : p_27_9_8_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_9_8_0_0.cutWeight 2) (fun _ => p_27_9_8_0_0.initialMass) p_27_9_8_0_0_pointTab p_27_9_8_0_0_pointRun]; decide +kernel
theorem p_27_9_8_0_0_valid : p_27_9_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_9_8_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_9_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_9_8_0_0
section Prof_p_27_9_9_0_0
def p_27_9_9_0_0 : Profile := ⟨HS123, ML79, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_27_9_9_0_0_seedTab (i : ℕ) : Mass := ML77.getD i (fun _ => 0)
private theorem p_27_9_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_9_0_0.cutWeight 0) i k = p_27_9_9_0_0_seedTab i k := running_eq_table_fast 25 (p_27_9_9_0_0.cutWeight 0) p_27_9_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_9_9_0_0_seedLimit_eq : p_27_9_9_0_0.seedLimit = (39835518797 / 25 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_9_9_0_0.cutWeight 0) p_27_9_9_0_0.history p_27_9_9_0_0_seedTab p_27_9_9_0_0_seedRun]; decide +kernel
private def p_27_9_9_0_0_pointTab (i : ℕ) : Mass := ML78.getD i (fun _ => 0)
private theorem p_27_9_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_9_0_0.cutWeight 2) i k = p_27_9_9_0_0_pointTab i k := running_eq_table_fast 25 (p_27_9_9_0_0.cutWeight 2) p_27_9_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_9_9_0_0_pointLimit_eq : p_27_9_9_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_9_9_0_0.cutWeight 2) (fun _ => p_27_9_9_0_0.initialMass) p_27_9_9_0_0_pointTab p_27_9_9_0_0_pointRun]; decide +kernel
theorem p_27_9_9_0_0_valid : p_27_9_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_9_9_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_9_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_9_9_0_0
section Prof_p_30_16_16_0_0
def p_30_16_16_0_0 : Profile := ⟨HS217, ML446, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def p_30_16_16_0_0_seedTab (i : ℕ) : Mass := ML303.getD i (fun _ => 0)
private theorem p_30_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_16_16_0_0.cutWeight 0) i k = p_30_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_30_16_16_0_0.cutWeight 0) p_30_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_30_16_16_0_0_seedLimit_eq : p_30_16_16_0_0.seedLimit = 1592114686 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_30_16_16_0_0.cutWeight 0) p_30_16_16_0_0.history p_30_16_16_0_0_seedTab p_30_16_16_0_0_seedRun]; decide +kernel
private def p_30_16_16_0_0_pointTab (i : ℕ) : Mass := ML304.getD i (fun _ => 0)
private theorem p_30_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_16_16_0_0.cutWeight 2) i k = p_30_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_30_16_16_0_0.cutWeight 2) p_30_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_30_16_16_0_0_pointLimit_eq : p_30_16_16_0_0.pointLimit = 1012171416347 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_30_16_16_0_0.cutWeight 2) (fun _ => p_30_16_16_0_0.initialMass) p_30_16_16_0_0_pointTab p_30_16_16_0_0_pointRun]; decide +kernel
theorem p_30_16_16_0_0_valid : p_30_16_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_30_16_16_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_30_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_30_16_16_0_0
section Prof_p_30_24_24_0_0
def p_30_24_24_0_0 : Profile := ⟨HS310, ML565, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def p_30_24_24_0_0_seedTab (i : ℕ) : Mass := ML454.getD i (fun _ => 0)
private theorem p_30_24_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_24_24_0_0.cutWeight 0) i k = p_30_24_24_0_0_seedTab i k := running_eq_table_fast 25 (p_30_24_24_0_0.cutWeight 0) p_30_24_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_30_24_24_0_0_seedLimit_eq : p_30_24_24_0_0.seedLimit = 1567469404 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_30_24_24_0_0.cutWeight 0) p_30_24_24_0_0.history p_30_24_24_0_0_seedTab p_30_24_24_0_0_seedRun]; decide +kernel
private def p_30_24_24_0_0_pointTab (i : ℕ) : Mass := ML455.getD i (fun _ => 0)
private theorem p_30_24_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_24_24_0_0.cutWeight 2) i k = p_30_24_24_0_0_pointTab i k := running_eq_table_fast 25 (p_30_24_24_0_0.cutWeight 2) p_30_24_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_30_24_24_0_0_pointLimit_eq : p_30_24_24_0_0.pointLimit = 1012171416347 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_30_24_24_0_0.cutWeight 2) (fun _ => p_30_24_24_0_0.initialMass) p_30_24_24_0_0_pointTab p_30_24_24_0_0_pointRun]; decide +kernel
theorem p_30_24_24_0_0_valid : p_30_24_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_30_24_24_0_0 W10 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_30_24_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_30_24_24_0_0
section Prof_p_30_24_8_0_0
def p_30_24_8_0_0 : Profile := ⟨HS30, ML80, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def p_30_24_8_0_0_seedTab (i : ℕ) : Mass := ML81.getD i (fun _ => 0)
private theorem p_30_24_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_24_8_0_0.cutWeight 0) i k = p_30_24_8_0_0_seedTab i k := running_eq_table_fast 25 (p_30_24_8_0_0.cutWeight 0) p_30_24_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_30_24_8_0_0_seedLimit_eq : p_30_24_8_0_0.seedLimit = 1572269925 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_30_24_8_0_0.cutWeight 0) p_30_24_8_0_0.history p_30_24_8_0_0_seedTab p_30_24_8_0_0_seedRun]; decide +kernel
private def p_30_24_8_0_0_pointTab (i : ℕ) : Mass := ML82.getD i (fun _ => 0)
private theorem p_30_24_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_24_8_0_0.cutWeight 2) i k = p_30_24_8_0_0_pointTab i k := running_eq_table_fast 25 (p_30_24_8_0_0.cutWeight 2) p_30_24_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_30_24_8_0_0_pointLimit_eq : p_30_24_8_0_0.pointLimit = 1012171416347 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_30_24_8_0_0.cutWeight 2) (fun _ => p_30_24_8_0_0.initialMass) p_30_24_8_0_0_pointTab p_30_24_8_0_0_pointRun]; decide +kernel
theorem p_30_24_8_0_0_valid : p_30_24_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_30_24_8_0_0 W18 (by decide +kernel)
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

private def quote90 (z x y q t f n : Nat) (v w : List (Nat × Nat)) : Ticket :=
  ⟨z,x,y,q,t,f,n,v.map Prod.fst,v.map Prod.snd,w.map Prod.fst,w.map Prod.snd⟩
private def vx0:Vec:=![0,0,0,0]
private def vx1:Vec:=![5000000000000,1490000000000,0,0]
private def vx2:Vec:=![867039903889,46172425747,2699214416,231852765]
private def vx3:Vec:=![118699013798,62830266473,0,455857278]
private def vx4:Vec:=![1515229174706,101591102564,15341267396,477364264]
private def vx5:Vec:=![1515229174971,101591184214,15341267270,477363257]
private def vx6:Vec:=![1164446067851,92503921381,14324132360,512602426]
private def vx7:Vec:=![1515229174705,101591303942,15341267452,477363166]
private def vx8:Vec:=![482621246039,37037720009,1425446510,272923400]
private def vx9:Vec:=![26838815956500,171539391781,0,0]
private def vx10:Vec:=![1164446109952,92503949294,14324132651,512602682]
private def vx11:Vec:=![1515229169410,101591000125,15341267817,477363124]
private def vx12:Vec:=![1515229169410,101591102563,15341267396,477363124]
private def vx13:Vec:=![1515229169410,101591102564,15341267397,477363124]
private def vx14:Vec:=![1515229169410,101591000125,15341267397,477363124]
private def vx15:Vec:=![1515229169410,101591203387,15341267817,477363124]
private def vx16:Vec:=![1515229169410,101591266259,15341267300,477363124]
private def vx17:Vec:=![1515229169410,101591266257,15341267300,477363124]
private def vx18:Vec:=![1515229174971,101591000125,15341267816,477364264]
private def vx19:Vec:=![1515229174971,101591102564,15341267395,477364123]
private def vx20:Vec:=![625158032468,0,0,0]
private def vx21:Vec:=![1515229174706,101591000125,15341267816,477363166]
private def vx22:Vec:=![1515229174971,101591102564,15341267397,477364123]
private def vx23:Vec:=![1515229174971,101591042345,15341267816,477364264]
private def vx24:Vec:=![1515229174706,101591102564,15341267396,477364263]
private def vx25:Vec:=![26707074473190,171010967016,0,0]
private def vx26:Vec:=![1515229174706,101591303942,15341267818,477363166]
private def vx27:Vec:=![1515229174706,101591303943,15341267817,477363166]
private def vx28:Vec:=![1164446069539,92504018971,14324132594,512602682]
private def vx29:Vec:=![1164446067851,92504119794,14324133014,512602652]
private def vx30:Vec:=![1515229174971,101591042345,15341267270,477363257]
private def vx31:Vec:=![0,0,0,348415397]
private def vx32:Vec:=![1515229169410,101591203386,15341267817,477363124]
private def vx33:Vec:=![0,481791330829,0,0]
private def vx34:Vec:=![720380497283,55813553271,13372966602,223247593]
private def vx35:Vec:=![1164446067851,92504182667,14324132360,512602426]
private def vx36:Vec:=![1515229173178,101591102565,15341267396,477363501]
private def vx37:Vec:=![1515229167056,101591102563,15341267396,483263909]
private def vx38:Vec:=![1515229167056,101591303942,15341267816,483263909]
private def vx39:Vec:=![0,114458924817,0,0]
private def vx40:Vec:=![26577749408261,0,0,0]
private def vx41:Vec:=![2590319191608,0,0,0]
private def vx42:Vec:=![26577749408261,170499306802,0,0]
private def vx43:Vec:=![0,0,0,429657346]
private def vx44:Vec:=![26838815956501,171539391781,0,0]
private def vx45:Vec:=![0,58324492804,0,541653093]
private def vx46:Vec:=![1515229179136,101591203388,15341267815,477364264]
private def vx47:Vec:=![0,0,22589924954,0]
private def vx48:Vec:=![2724143339172,126553399793,29468438286,380678177]
private def vx49:Vec:=![77414909839,24675086942,0,332436242]
private def vx50:Vec:=![1437387892707,71788653518,20659673127,147077361]
private def vx51:Vec:=![1077201109740,68351420313,16959909433,157445920]
private def vx52:Vec:=![1200800426231,92831418588,14771335777,497108690]
private def vx53:Vec:=![2135083341746,110010866688,24294318308,313795460]
private def vx54:Vec:=![1515229174706,101591303943,15341267453,477363166]
private def vx55:Vec:=![1515229174705,101591303942,15341267168,477363166]
private def vx56:Vec:=![0,30116033668,0,303547141]
private def rt0:Nat×Nat:=(170456489,1529890)
private def rt1:Nat×Nat:=(202924386,1260898)
private def rt2:Nat×Nat:=(146945252,1798459)
private def rt3:Nat×Nat:=(93544212,2910746)
private def rt4:Nat×Nat:=(129133709,2066761)
private def rt5:Nat×Nat:=(250671290,991188)
private def rt6:Nat×Nat:=(61639058,4486632)
private def rt7:Nat×Nat:=(83918506,3262990)
private def rt8:Nat×Nat:=(95996894,2833108)
private def rt9:Nat×Nat:=(90528956,3015212)
private def rt10:Nat×Nat:=(115173309,2334881)
private def rt11:Nat×Nat:=(100872216,2691739)
private def rt12:Nat×Nat:=(103936890,2602873)
private def rt13:Nat×Nat:=(87342188,3125620)
private def rt14:Nat×Nat:=(115308974,2332275)
private def rt15:Nat×Nat:=(98001004,2774995)
private def rt16:Nat×Nat:=(134761449,1981988)
private def rt17:Nat×Nat:=(146856485,1799796)
private def rt18:Nat×Nat:=(119968299,2242789)
private def rt19:Nat×Nat:=(106536519,2540871)
private def rt20:Nat×Nat:=(94698056,2870771)
private def rt21:Nat×Nat:=(85222808,3209779)
private def rt22:Nat×Nat:=(149525600,1768984)
private def rt23:Nat×Nat:=(94028434,2893970)
private def rt24:Nat×Nat:=(139055090,1917312)
private def rt25:Nat×Nat:=(152106445,1739503)
private def rt26:Nat×Nat:=(123867710,2167898)
private def rt27:Nat×Nat:=(159357452,1656674)
private def rt28:Nat×Nat:=(143212513,1854687)
private def rt29:Nat×Nat:=(58375516,4744722)
private def rt30:Nat×Nat:=(57976022,4779975)
private def rt31:Nat×Nat:=(327800896,720094)
private def rt32:Nat×Nat:=(81950046,3343297)
private def rt33:Nat×Nat:=(64362429,4293805)
private def rt34:Nat×Nat:=(77785782,3530603)
private def rt35:Nat×Nat:=(113863495,2366120)
private def rt36:Nat×Nat:=(111345950,2426165)
private def rt37:Nat×Nat:=(124623191,2153389)
private def rt38:Nat×Nat:=(156478065,1689566)
private def rt39:Nat×Nat:=(85125834,3213736)
private def rt40:Nat×Nat:=(93506007,2912070)
private def rt41:Nat×Nat:=(41366113,6755227)
private def rt42:Nat×Nat:=(73291532,3754372)
private def rt43:Nat×Nat:=(115273658,2332954)
private def rt44:Nat×Nat:=(150249421,1760716)
private def rt45:Nat×Nat:=(97613960,2786218)
private def rt46:Nat×Nat:=(105584395,2563579)
private def rt47:Nat×Nat:=(77350167,3551273)
private def rt48:Nat×Nat:=(171311318,1522807)
private def rt49:Nat×Nat:=(134761623,1981986)
private def rt50:Nat×Nat:=(91950628,2965957)
private def rt51:Nat×Nat:=(100116457,2713654)
private def rt52:Nat×Nat:=(60123878,4606457)
private def rt53:Nat×Nat:=(58227580,4757776)
private def rt54:Nat×Nat:=(135241943,1974750)
private def rt55:Nat×Nat:=(178951695,1459508)
private def rt56:Nat×Nat:=(142081186,1871728)
private def rt57:Nat×Nat:=(142323129,1868084)
private def rt58:Nat×Nat:=(79933575,3428692)
private def rt59:Nat×Nat:=(86967603,3138598)
private def rt60:Nat×Nat:=(105329008,2569670)
private def rt61:Nat×Nat:=(127296303,2102050)
private def rt62:Nat×Nat:=(114533956,2350130)
private def rt63:Nat×Nat:=(156266565,1691982)
private def rt64:Nat×Nat:=(162641195,1619164)
private def rt65:Nat×Nat:=(103921018,2603333)
private def rt66:Nat×Nat:=(101617051,2670141)
private def rt67:Nat×Nat:=(79846092,3432843)
private def rt68:Nat×Nat:=(149906321,1764635)
private def rt69:Nat×Nat:=(216074136,1186619)
private def rt70:Nat×Nat:=(118878412,2263722)
private def rt71:Nat×Nat:=(112107136,2408010)
private def rt72:Nat×Nat:=(88560496,3083411)
private def rt73:Nat×Nat:=(187162448,1391483)
private def rt74:Nat×Nat:=(143212668,1854685)
private def rt75:Nat×Nat:=(90234144,3025426)
private def rt76:Nat×Nat:=(90069037,3031146)
private def rt77:Nat×Nat:=(168177746,1555920)
private def rt78:Nat×Nat:=(203888051,1255455)
private def rt79:Nat×Nat:=(108456486,2495079)
private def rt80:Nat×Nat:=(156089755,1694001)
private def rt81:Nat×Nat:=(111612310,2419812)
private def rt82:Nat×Nat:=(97863633,2778979)
private def rt83:Nat×Nat:=(138615492,1923933)
private def rt84:Nat×Nat:=(103672494,2610540)
private def rt85:Nat×Nat:=(98494733,2760679)
private def rt86:Nat×Nat:=(76011845,3614776)
private def rt87:Nat×Nat:=(210384130,1218760)
private def rt88:Nat×Nat:=(176336329,1481176)
private def rt89:Nat×Nat:=(91445942,2983443)
private def rt90:Nat×Nat:=(110097702,2455936)
private def rt91:Nat×Nat:=(160962844,1638336)
private def rt92:Nat×Nat:=(120403619,2234429)
private def rt93:Nat×Nat:=(136630618,1953832)
private def rt94:Nat×Nat:=(150249559,1760714)
private def rt95:Nat×Nat:=(91298101,2988565)
private def rt96:Nat×Nat:=(87118907,3133356)
private def rt97:Nat×Nat:=(109159489,2478312)
private def rt98:Nat×Nat:=(154277087,1714708)
private def rt99:Nat×Nat:=(168830047,1548469)
private def rt100:Nat×Nat:=(133717716,1997710)
private def rt101:Nat×Nat:=(94904617,2864781)
private def rt102:Nat×Nat:=(111198759,2429675)
private def rt103:Nat×Nat:=(103013442,2629650)
private def rt104:Nat×Nat:=(94854594,2866232)
private def rt105:Nat×Nat:=(97427586,2791623)
private def rt106:Nat×Nat:=(116086366,2317345)
private def rt107:Nat×Nat:=(176720818,1477991)
private def rt108:Nat×Nat:=(139055245,1917309)
private def rt109:Nat×Nat:=(145514857,1820006)
private def rt110:Nat×Nat:=(73323125,3752647)
private def rt111:Nat×Nat:=(106198993,2548921)
private def rt112:Nat×Nat:=(118032716,2279964)
private def rt113:Nat×Nat:=(119872302,2244633)
private def rt114:Nat×Nat:=(139270002,1914074)
private def rt115:Nat×Nat:=(108227501,2500541)
private def rt116:Nat×Nat:=(149581333,1768347)
private def rt117:Nat×Nat:=(138730102,1922207)
private def rt118:Nat×Nat:=(106932191,2531434)
private def rt119:Nat×Nat:=(83223753,3291334)
private def rt120:Nat×Nat:=(139055228,1917310)
private def rt121:Nat×Nat:=(225606828,1132771)
private def rt122:Nat×Nat:=(134976361,1978751)
private def rt123:Nat×Nat:=(147003514,1797794)
private def rt124:Nat×Nat:=(226147252,1129718)
private def rt125:Nat×Nat:=(59430510,4661290)
private def rt126:Nat×Nat:=(140385060,1897278)
private def rt127:Nat×Nat:=(114855172,2342469)
private def rt128:Nat×Nat:=(59347470,4667857)
private def rt129:Nat×Nat:=(164645125,1596273)
private def rt130:Nat×Nat:=(216674117,1183229)
private def rt131:Nat×Nat:=(87946178,3104694)
private def rt132:Nat×Nat:=(101369532,2677318)
private def rt133:Nat×Nat:=(107244686,2523981)
private def rt134:Nat×Nat:=(80846704,3388309)
private def rt135:Nat×Nat:=(112105746,2408043)
private def rt136:Nat×Nat:=(98561532,2758742)
private def rt137:Nat×Nat:=(227320630,1123090)
private def rt138:Nat×Nat:=(88733158,3077429)
private def rt139:Nat×Nat:=(134665279,1983437)
private def rt140:Nat×Nat:=(86906180,3141104)
private def rt141:Nat×Nat:=(162080823,1625565)
private def rt142:Nat×Nat:=(175504176,1488070)
private def rt143:Nat×Nat:=(223296816,1145819)
private def rt144:Nat×Nat:=(178639323,1462096)
private def rt145:Nat×Nat:=(136035651,1962794)
private def rt146:Nat×Nat:=(147728211,1789516)
private def rt147:Nat×Nat:=(126591080,2115594)
private def rt148:Nat×Nat:=(140014434,1902861)
private def rt149:Nat×Nat:=(110714426,2441227)
private def rt150:Nat×Nat:=(147988130,1786547)
private def rt151:Nat×Nat:=(89203720,3061126)
private def rt152:Nat×Nat:=(85040876,3217201)
private def rt153:Nat×Nat:=(137893627,1934807)
private def rt154:Nat×Nat:=(148136001,1784857)
private def rt155:Nat×Nat:=(110064582,2456726)
private def rt156:Nat×Nat:=(122939690,2185722)
private def rt157:Nat×Nat:=(158597390,1665357)
private def rt158:Nat×Nat:=(142569947,1864366)
private def rt159:Nat×Nat:=(116440757,2310539)
private def rt160:Nat×Nat:=(75764066,3626533)
private def rt161:Nat×Nat:=(114848459,2342629)
private def rt162:Nat×Nat:=(149906459,1764633)
private def rt163:Nat×Nat:=(133220368,2005202)
private def rt164:Nat×Nat:=(82841139,3306943)
private def rt165:Nat×Nat:=(101195690,2682359)
private def rt166:Nat×Nat:=(91932633,2966581)
private def rt167:Nat×Nat:=(82939434,3302933)
private def rt168:Nat×Nat:=(176039909,1483632)
private def rt169:Nat×Nat:=(117293207,2294167)
private def rt170:Nat×Nat:=(236828565,1069382)
private def rt171:Nat×Nat:=(114633409,2347758)
private def rt172:Nat×Nat:=(110107037,2455713)
private def rt173:Nat×Nat:=(105748723,2559660)
private def rt174:Nat×Nat:=(160233130,1646671)
private def rt175:Nat×Nat:=(106352217,2545267)
private def rt176:Nat×Nat:=(103908619,2603693)
private def rt177:Nat×Nat:=(98989512,2746332)
private def rt178:Nat×Nat:=(114626145,2347931)
private def rt179:Nat×Nat:=(149672629,1767304)
private def rt180:Nat×Nat:=(97781929,2781348)
private def rt181:Nat×Nat:=(111301346,2427228)
private def rt182:Nat×Nat:=(121236595,2218431)
private def rt183:Nat×Nat:=(98743471,2753466)
private def rt184:Nat×Nat:=(90760380,3007194)
private def rt185:Nat×Nat:=(110468699,2447087)
private def rt186:Nat×Nat:=(105454421,2566679)
private def rt187:Nat×Nat:=(120434158,2233842)
private def rt188:Nat×Nat:=(103957652,2602378)
private def rt189:Nat×Nat:=(59844646,4628539)
private def rt190:Nat×Nat:=(82249007,3331100)
private def rt191:Nat×Nat:=(124482644,2156088)
private def rt192:Nat×Nat:=(113136710,2383454)
private def rt193:Nat×Nat:=(29668532,9470750)
private def rt194:Nat×Nat:=(60187886,4601395)
private def rt195:Nat×Nat:=(97518583,2788984)
private def rt196:Nat×Nat:=(80404011,3406370)
private def rt197:Nat×Nat:=(124250567,2160545)
private def rt198:Nat×Nat:=(118165614,2277411)
private def rt199:Nat×Nat:=(118000506,2280582)
private def rt200:Nat×Nat:=(97349624,2793883)
private def rt201:Nat×Nat:=(178526480,1463031)
private def rt202:Nat×Nat:=(143427425,1851450)
private def rt203:Nat×Nat:=(152253474,1737823)
private def rt204:Nat×Nat:=(144486715,1835493)
private def rt205:Nat×Nat:=(152978171,1729545)
private def rt206:Nat×Nat:=(152238929,1737989)
private def rt207:Nat×Nat:=(98750538,2753261)
private def rt208:Nat×Nat:=(135491375,1970993)
private def rt209:Nat×Nat:=(108637137,2490771)
private def rt210:Nat×Nat:=(138742817,1922015)
private def rt211:Nat×Nat:=(236392027,1071848)
private def rt212:Nat×Nat:=(134327071,1988531)
private def rt213:Nat×Nat:=(115029692,2338306)
private def rt214:Nat×Nat:=(206823861,1238871)
private def rt215:Nat×Nat:=(135081375,1977169)
private def rt216:Nat×Nat:=(107643282,2514474)
private def rt217:Nat×Nat:=(140329292,1898118)
private def rt218:Nat×Nat:=(150397326,1759026)
private def rt219:Nat×Nat:=(102646844,2640280)
private def rt220:Nat×Nat:=(88029997,3101790)
private def rt221:Nat×Nat:=(131753159,2027303)
private def rt222:Nat×Nat:=(175505750,1488057)
private def rt223:Nat×Nat:=(130828435,2041233)
private def rt224:Nat×Nat:=(134403262,1987384)
private def rt225:Nat×Nat:=(138983364,1918392)
private def rt226:Nat×Nat:=(112401084,2400999)
private def rt227:Nat×Nat:=(105395517,2568084)
private def rt228:Nat×Nat:=(93922313,2897647)
private def rt229:Nat×Nat:=(131539377,2030523)
private def rt230:Nat×Nat:=(134680251,1983211)
private def rt231:Nat×Nat:=(169786672,1537541)
private def rt232:Nat×Nat:=(184737638,1411573)
private def rt233:Nat×Nat:=(149409191,1770314)
private def rt234:Nat×Nat:=(139617248,1908844)
private def rt235:Nat×Nat:=(149651133,1767550)
private def rt236:Nat×Nat:=(148500088,1780698)
private def rt237:Nat×Nat:=(101483364,2674018)
private def rt238:Nat×Nat:=(40395796,6919229)
private def rt239:Nat×Nat:=(135262249,1974444)
private def rt240:Nat×Nat:=(148638913,1779113)
private def rt241:Nat×Nat:=(150794946,1754484)
private def rt242:Nat×Nat:=(121174332,2219627)
private def rt243:Nat×Nat:=(148774054,1777569)
private def rt244:Nat×Nat:=(84653537,3233004)
private def rt245:Nat×Nat:=(71813471,3835081)
private def rt246:Nat×Nat:=(187463822,1388987)
private def rt247:Nat×Nat:=(196391286,1315024)
private def rt248:Nat×Nat:=(206877883,1238566)
private def rt249:Nat×Nat:=(204645475,1251176)
private def rt250:Nat×Nat:=(135112863,1976695)
private def rt251:Nat×Nat:=(140129699,1901124)
private def rt252:Nat×Nat:=(260098642,958053)
private def rt253:Nat×Nat:=(105923522,2555491)
private def rt254:Nat×Nat:=(42688004,6541485)
private def rt255:Nat×Nat:=(86600197,3153587)
private def rt256:Nat×Nat:=(115793759,2322965)
private def rt257:Nat×Nat:=(49203536,5658022)
private def rt258:Nat×Nat:=(99818111,2722305)
private def rt259:Nat×Nat:=(105325978,2569743)
private def rt260:Nat×Nat:=(113123995,2383758)
private def rt261:Nat×Nat:=(52992654,5242456)
private def rt262:Nat×Nat:=(54382849,5106339)
private def rt263:Nat×Nat:=(55347272,5011952)
private def rt264:Nat×Nat:=(86479228,3158522)
private def rt265:Nat×Nat:=(72891379,3776222)
private def rt266:Nat×Nat:=(63618707,4346179)
private def rt267:Nat×Nat:=(94592789,2874418)
private def rt268:Nat×Nat:=(150121233,1762180)
private def rt269:Nat×Nat:=(226801536,1126022)
private def rt270:Nat×Nat:=(76783412,3578165)
private def rt271:Nat×Nat:=(174754060,1494285)
private def rt272:Nat×Nat:=(158826152,1662743)
private def rt273:Nat×Nat:=(120880915,2225262)
private def rt274:Nat×Nat:=(78672058,3488550)
private def rt275:Nat×Nat:=(97637452,2785537)
private def rt276:Nat×Nat:=(162617795,1619431)
private def rt277:Nat×Nat:=(141003627,1887960)
private def rt278:Nat×Nat:=(91746305,2973036)
private def rt279:Nat×Nat:=(130751152,2042397)
private def rt280:Nat×Nat:=(85187590,3211216)
private def rt281:Nat×Nat:=(105723677,2560257)
private def rt282:Nat×Nat:=(120283371,2236738)
private def rt283:Nat×Nat:=(140350715,1897795)
private def rt284:Nat×Nat:=(137886009,1934922)
private def rt285:Nat×Nat:=(89717775,3043316)
private def rt286:Nat×Nat:=(154327963,1714126)
private def rt287:Nat×Nat:=(100416006,2704968)
private def rt288:Nat×Nat:=(111071953,2432699)
private def rt289:Nat×Nat:=(137101963,1946732)
private def rt290:Nat×Nat:=(148457711,1781182)
private def rt291:Nat×Nat:=(137729808,1937275)
private def rt292:Nat×Nat:=(136772166,1951700)
private def rt293:Nat×Nat:=(148232085,1783760)
private def rt294:Nat×Nat:=(138511476,1925500)
private def rt295:Nat×Nat:=(149422008,1770167)
private def rt296:Nat×Nat:=(111068259,2432788)
private def rt297:Nat×Nat:=(117640868,2287490)
private def rt298:Nat×Nat:=(114109639,2360250)
private def rt299:Nat×Nat:=(61445769,4501918)
private def rt300:Nat×Nat:=(92519337,2946254)
private def rt301:Nat×Nat:=(123979876,2165744)
private def rt302:Nat×Nat:=(67961301,4059960)
private def rt303:Nat×Nat:=(102329821,2649473)
private def rt304:Nat×Nat:=(113512095,2374501)
private def rt305:Nat×Nat:=(133579439,1999793)
private def rt306:Nat×Nat:=(177784494,1469178)
private def rt307:Nat×Nat:=(123138593,2181902)
private def rt308:Nat×Nat:=(184670256,1412131)
private def rt309:Nat×Nat:=(176158052,1482653)
private def rt310:Nat×Nat:=(142291178,1868565)
private def rt311:Nat×Nat:=(151739519,1743694)
private def rt312:Nat×Nat:=(126230594,2122517)
private def rt313:Nat×Nat:=(141137704,1885940)
private def rt314:Nat×Nat:=(111613746,2419778)
private def rt315:Nat×Nat:=(142654012,1863100)
private def rt316:Nat×Nat:=(151987747,1740859)
private def rt317:Nat×Nat:=(92677941,2940759)
private def rt318:Nat×Nat:=(83713807,3271341)
private def rt319:Nat×Nat:=(79409603,3453554)
private def rt320:Nat×Nat:=(89605425,3047208)
private def rt321:Nat×Nat:=(98515616,2760073)
private def rt322:Nat×Nat:=(87567710,3117807)
private def rt323:Nat×Nat:=(92794261,2936729)
private def rt324:Nat×Nat:=(102043404,2657778)
private def rt325:Nat×Nat:=(98440852,2762241)
private def rt326:Nat×Nat:=(88484972,3086027)
private def rt327:Nat×Nat:=(91984164,2964795)
private def rt328:Nat×Nat:=(101765220,2665845)
private def rt329:Nat×Nat:=(109191729,2477543)
private def rt330:Nat×Nat:=(109323619,2474398)
private def rt331:Nat×Nat:=(122731938,2189712)
private def rt332:Nat×Nat:=(76242117,3603850)
private def rt333:Nat×Nat:=(119819115,2245655)
private def rt334:Nat×Nat:=(68047384,4054600)
private def rt335:Nat×Nat:=(80789577,3390640)
private def rt336:Nat×Nat:=(73724571,3730726)
private def rt337:Nat×Nat:=(87001813,3137412)
private def rt338:Nat×Nat:=(134497667,1985962)
private def rt339:Nat×Nat:=(73450601,3745686)
private def rt340:Nat×Nat:=(117393991,2292231)
private def rt341:Nat×Nat:=(72106502,3819080)
private def rt342:Nat×Nat:=(116353692,2312211)
private def rt343:Nat×Nat:=(103159074,2625427)
private def rt344:Nat×Nat:=(96782705,2810322)
private def rt345:Nat×Nat:=(115034612,2338189)
private def rt346:Nat×Nat:=(89030409,3067130)
private def rt347:Nat×Nat:=(204419461,1252453)
private def rt348:Nat×Nat:=(161605091,1630999)
private def rt349:Nat×Nat:=(107749154,2511949)
private def rt350:Nat×Nat:=(208378777,1230088)
private def rt351:Nat×Nat:=(117137844,2297151)
private def rt352:Nat×Nat:=(107867364,2509130)
private def rt353:Nat×Nat:=(103563253,2613707)
private def rt354:Nat×Nat:=(103505902,2615370)
private def rt355:Nat×Nat:=(117980752,2280962)
private def rt356:Nat×Nat:=(107524638,2517304)
private def rt357:Nat×Nat:=(117953335,2281488)
private def rt358:Nat×Nat:=(103395801,2618563)
private def rt359:Nat×Nat:=(112329717,2402701)
private def rt360:Nat×Nat:=(105189813,2572990)
private def rt361:Nat×Nat:=(112564778,2397095)
private def rt362:Nat×Nat:=(106009276,2553446)
private def rt363:Nat×Nat:=(167838539,1559795)
private def rt364:Nat×Nat:=(98137054,2771050)
private def rt365:Nat×Nat:=(144060943,1841907)
private def rt366:Nat×Nat:=(101941026,2660747)
private def rt367:Nat×Nat:=(112676967,2394419)
private def rt368:Nat×Nat:=(98350221,2764869)
private def rt369:Nat×Nat:=(108811044,2486623)
private def rt370:Nat×Nat:=(105655206,2561891)
private def rt371:Nat×Nat:=(97835577,2779792)
private def rt372:Nat×Nat:=(104199544,2596608)
private def rt373:Nat×Nat:=(99068449,2744043)
private def rt374:Nat×Nat:=(142625597,1863528)
private def rt375:Nat×Nat:=(94915963,2864452)
private def rt376:Nat×Nat:=(90850022,3004089)
private def rt377:Nat×Nat:=(93964814,2896174)
private def rt378:Nat×Nat:=(113261852,2380470)
private def rt379:Nat×Nat:=(103921355,2603323)
private def rt380:Nat×Nat:=(96730513,2811836)
private def rt381:Nat×Nat:=(96940934,2805734)
private def rt382:Nat×Nat:=(89609790,3047057)
private def rt383:Nat×Nat:=(107806140,2510590)
private def rt384:Nat×Nat:=(98543083,2759277)
private def rt385:Nat×Nat:=(89549884,3049133)
private def rt386:Nat×Nat:=(111735763,2416867)
private def rt387:Nat×Nat:=(105220828,2572251)
private def rt388:Nat×Nat:=(121645062,2210586)
private def rt389:Nat×Nat:=(100278370,2708959)
private def rt390:Nat×Nat:=(91042771,2997411)
private def rt391:Nat×Nat:=(78711891,3486660)
private def rt392:Nat×Nat:=(96087165,2830491)
private def rt393:Nat×Nat:=(132183592,2020819)
private def rt394:Nat×Nat:=(78929040,3476356)
private def rt395:Nat×Nat:=(73337579,3751858)
private def rt396:Nat×Nat:=(74080878,3711270)
private def rt397:Nat×Nat:=(105034406,2576697)
private def rt398:Nat×Nat:=(88817808,3074496)
private def rt399:Nat×Nat:=(80622987,3397436)
private def rt400:Nat×Nat:=(104324090,2593638)
private def rt401:Nat×Nat:=(80136006,3419086)
private def rt402:Nat×Nat:=(80823830,3389242)
private def rt403:Nat×Nat:=(105882520,2556469)
private def rt404:Nat×Nat:=(101530972,2672637)
private def rt405:Nat×Nat:=(105409378,2567754)
private def rt406:Nat×Nat:=(104672626,2585325)
private def rt407:Nat×Nat:=(101833425,2663867)
private def rt408:Nat×Nat:=(110592569,2444133)
private def rt409:Nat×Nat:=(101623219,2669962)
private def rt410:Nat×Nat:=(97670455,2784580)
private def rt411:Nat×Nat:=(94784935,2868252)
private def rt412:Nat×Nat:=(59992582,4616840)
private def rt413:Nat×Nat:=(47036479,5924794)
private def rt414:Nat×Nat:=(69270910,3978421)
private def rt415:Nat×Nat:=(136252031,1959535)
private def rt416:Nat×Nat:=(84073185,3256680)
private def rt417:Nat×Nat:=(135438221,1971794)
private def rt418:Nat×Nat:=(73428061,3746917)
private def rt419:Nat×Nat:=(80211115,3415522)
private def rt420:Nat×Nat:=(69859223,3941792)
private def rt421:Nat×Nat:=(80489791,3402870)
private def rt422:Nat×Nat:=(73134936,3762923)
private def rt423:Nat×Nat:=(111177414,2430184)
private def rt424:Nat×Nat:=(142786641,1861102)
private def rt425:Nat×Nat:=(111022071,2433889)
private def rt426:Nat×Nat:=(63009187,4389102)
private def rt427:Nat×Nat:=(128222444,2084262)
private def rt428:Nat×Nat:=(103836478,2605785)
private def rt429:Nat×Nat:=(106856358,2533243)
private def rt430:Nat×Nat:=(143713293,1847143)
private def rt431:Nat×Nat:=(145553027,1819431)
private def rt432:Nat×Nat:=(153707671,1721212)
private def rt433:Nat×Nat:=(189016495,1376123)
private def rt434:Nat×Nat:=(146180853,1809974)
private def rt435:Nat×Nat:=(143563907,1849394)
private def rt436:Nat×Nat:=(148580743,1779777)
private def rt437:Nat×Nat:=(101226292,2681472)
private def rt438:Nat×Nat:=(145223230,1824399)
private def rt439:Nat×Nat:=(153482045,1723789)
private def rt440:Nat×Nat:=(204206052,1253658)
private def rt441:Nat×Nat:=(146962540,1798262)
private def rt442:Nat×Nat:=(154671968,1710197)
private def rt443:Nat×Nat:=(137690064,1937873)
private def rt444:Nat×Nat:=(148860051,1776587)
private def rt445:Nat×Nat:=(134487559,1986114)
private def rt446:Nat×Nat:=(269144973,926257)
private def rt447:Nat×Nat:=(269144984,926257)
private def rt448:Nat×Nat:=(125934587,2128202)
private def rt449:Nat×Nat:=(126260386,2121945)
private def rt450:Nat×Nat:=(114397835,2353376)
private def rt451:Nat×Nat:=(114239772,2357146)
private def rt452:Nat×Nat:=(125315798,2140087)
private def rt453:Nat×Nat:=(154058306,1717207)
private def rt454:Nat×Nat:=(113936322,2364383)
private def rt455:Nat×Nat:=(89792485,3040728)
private def rt456:Nat×Nat:=(153629236,1722108)
private def rt457:Nat×Nat:=(87271326,3128075)
private def rt458:Nat×Nat:=(170865788,1526499)
private def rt459:Nat×Nat:=(133950966,1994197)
private def rt460:Nat×Nat:=(89258155,3059240)
private def rt461:Nat×Nat:=(86559865,3155232)
private def rt462:Nat×Nat:=(166562581,1574370)
private def rt463:Nat×Nat:=(134291767,1989063)
private def rt464:Nat×Nat:=(125838121,2130055)
private def rt465:Nat×Nat:=(55834012,4968999)
private def rt466:Nat×Nat:=(137113629,1946556)
private def rt467:Nat×Nat:=(148465693,1781091)
private def rt468:Nat×Nat:=(113269208,2380294)
private def rt469:Nat×Nat:=(101616589,2670154)
private def rt470:Nat×Nat:=(87446701,3121999)
private def rt471:Nat×Nat:=(132731919,2012560)
private def rt472:Nat×Nat:=(211141553,1214481)
private def rt473:Nat×Nat:=(141407270,1881880)
private def rt474:Nat×Nat:=(151134808,1750602)
private def rt475:Nat×Nat:=(142023430,1872598)
private def rt476:Nat×Nat:=(167981390,1558163)
private def rt477:Nat×Nat:=(145170863,1825188)
private def rt478:Nat×Nat:=(87039587,3136104)
private def rt479:Nat×Nat:=(101616015,2670171)
private def rt480:Nat×Nat:=(124996991,2146210)
private def rt481:Nat×Nat:=(153856721,1719509)
private def rt482:Nat×Nat:=(115100381,2336620)
private def rt483:Nat×Nat:=(135233633,1974876)
private def rt484:Nat×Nat:=(113681972,2370450)
private def rt485:Nat×Nat:=(135298934,1973892)
private def rt486:Nat×Nat:=(200624004,1279957)
private def rt487:Nat×Nat:=(63502529,4354360)
private def rt488:Nat×Nat:=(128826157,2072668)
private def rt489:Nat×Nat:=(123854277,2168156)
private def rt490:Nat×Nat:=(112648147,2395107)
private def rt491:Nat×Nat:=(121232817,2218503)
private def rt492:Nat×Nat:=(89405143,3054147)
private def rt493:Nat×Nat:=(150950388,1752709)
private def rt494:Nat×Nat:=(76061476,3612421)
private def rt495:Nat×Nat:=(128078597,2087025)
private def rt496:Nat×Nat:=(178325587,1464695)
private def rt497:Nat×Nat:=(128658538,2075887)
private def rt498:Nat×Nat:=(98543788,2759256)
private def rt499:Nat×Nat:=(133259689,2004610)
private def rt500:Nat×Nat:=(119637791,2249137)
private def rt501:Nat×Nat:=(142351975,1867649)
private def rt502:Nat×Nat:=(128683165,2075414)
private def rt503:Nat×Nat:=(108483826,2494427)
private def rt504:Nat×Nat:=(96621020,2815011)
private def rt505:Nat×Nat:=(124721698,2151497)
private def rt506:Nat×Nat:=(142586006,1864124)
private def rt507:Nat×Nat:=(148677087,1778677)
private def rt508:Nat×Nat:=(199435159,1289806)
private def rt509:Nat×Nat:=(95296541,2853417)
private def rt510:Nat×Nat:=(79885930,3430952)
private def rt511:Nat×Nat:=(81934533,3343930)
private def rt512:Nat×Nat:=(129959365,2054324)
private def rt513:Nat×Nat:=(65676681,4202205)
private def rt514:Nat×Nat:=(108906094,2484356)
private def rt515:Nat×Nat:=(59980802,4617771)
private def rt516:Nat×Nat:=(115291398,2332613)
private def rt517:Nat×Nat:=(149026431,1774686)
private def rt518:Nat×Nat:=(140782937,1891284)
private def rt519:Nat×Nat:=(209962784,1221140)
private def rt520:Nat×Nat:=(132297433,2019105)
private def rt521:Nat×Nat:=(104331906,2593452)
private def rt522:Nat×Nat:=(81746179,3351614)
private def rt523:Nat×Nat:=(130853952,2040848)
private def rt524:Nat×Nat:=(125138845,2143485)
private def rt525:Nat×Nat:=(147068732,1797049)
private def rt526:Nat×Nat:=(99232559,2739284)
private def rt527:Nat×Nat:=(82299721,3329031)
private def rt528:Nat×Nat:=(150364200,1759405)
private def rt529:Nat×Nat:=(156556590,1688669)
private def rt530:Nat×Nat:=(157544243,1677387)
private def rt531:Nat×Nat:=(152498723,1735022)
private def rt532:Nat×Nat:=(158016890,1671988)
private def rt533:Nat×Nat:=(151426451,1747270)
private def rt534:Nat×Nat:=(157283312,1680367)
private def rt535:Nat×Nat:=(171005112,1525344)
private def rt536:Nat×Nat:=(150357647,1759479)
private def rt537:Nat×Nat:=(156552106,1688720)
private def rt538:Nat×Nat:=(150694708,1755629)
private def rt539:Nat×Nat:=(156782701,1686086)
private def rt540:Nat×Nat:=(126493002,2117478)
private def rt541:Nat×Nat:=(161732440,1629545)
private def rt542:Nat×Nat:=(153138996,1727708)
private def rt543:Nat×Nat:=(158454923,1666984)
private def rt544:Nat×Nat:=(84596464,3235332)
private def rt545:Nat×Nat:=(105969493,2554395)
private def rt546:Nat×Nat:=(120013207,2241927)
private def rt547:Nat×Nat:=(132478235,2016381)
private def rt548:Nat×Nat:=(171761278,1519080)
private def rt549:Nat×Nat:=(108019914,2505492)
private def rt550:Nat×Nat:=(156413594,1690302)
private def rt551:Nat×Nat:=(151180523,1750080)
private def rt552:Nat×Nat:=(157138291,1682024)
private def rt553:Nat×Nat:=(101616626,2670153)
private def rt554:Nat×Nat:=(134556105,1985081)
private def rt555:Nat×Nat:=(132525546,2015668)
private def rt556:Nat×Nat:=(86775679,3146428)
private def rt557:Nat×Nat:=(108227838,2500532)
private def rt558:Nat×Nat:=(124121083,2163032)
private def rt559:Nat×Nat:=(113226880,2381304)
private def rt560:Nat×Nat:=(101616553,2670156)
private def rt561:Nat×Nat:=(123493152,2175092)
private def rt562:Nat×Nat:=(104377649,2592361)
private def rt563:Nat×Nat:=(124260449,2160355)
private def rt564:Nat×Nat:=(134630340,1983963)
private def rt565:Nat×Nat:=(125669615,2133291)
private def rt566:Nat×Nat:=(192166866,1350023)
private def rt567:Nat×Nat:=(138881522,1919926)
private def rt568:Nat×Nat:=(145796340,1815766)
private def rt569:Nat×Nat:=(210648963,1217264)
private def rt570:Nat×Nat:=(304121480,803322)
private def rt571:Nat×Nat:=(154715499,1709700)
private def rt572:Nat×Nat:=(134497596,1985963)
private def rt573:Nat×Nat:=(162974453,1615357)
private def rt574:Nat×Nat:=(182230701,1432342)
private def rt575:Nat×Nat:=(154133869,1716343)
private def rt576:Nat×Nat:=(218505778,1172883)
private def rt577:Nat×Nat:=(141483030,1880739)
private def rt578:Nat×Nat:=(204641874,1251197)
private def rt579:Nat×Nat:=(114703909,2346076)
private def rt580:Nat×Nat:=(147897260,1787585)
private def rt581:Nat×Nat:=(109669481,2466149)
private def rt582:Nat×Nat:=(58816545,4709844)
private def rt583:Nat×Nat:=(114823751,2343218)
private def rt584:Nat×Nat:=(146086399,1811397)
private def rt585:Nat×Nat:=(98986280,2746425)
private def rt586:Nat×Nat:=(144929845,1828818)
private def rt587:Nat×Nat:=(142011626,1872776)
private def rt588:Nat×Nat:=(173565768,1504130)
private def rt589:Nat×Nat:=(170096628,1534000)
private def rt590:Nat×Nat:=(84678240,3231996)
private def rt591:Nat×Nat:=(109901268,2460621)
private def rt592:Nat×Nat:=(97061202,2802247)
private def rt593:Nat×Nat:=(84595201,3235384)
private def rt594:Nat×Nat:=(125281094,2140753)
private def rt595:Nat×Nat:=(88256918,3093928)
private def rt596:Nat×Nat:=(162691407,1618590)
private def rt597:Nat×Nat:=(224795765,1137352)
private def rt598:Nat×Nat:=(146336500,1807629)
private def rt599:Nat×Nat:=(154243672,1715089)
private def rt600:Nat×Nat:=(178307924,1464842)
private def rt601:Nat×Nat:=(98364259,2764462)
private def rt602:Nat×Nat:=(103394937,2618588)
private def rt603:Nat×Nat:=(140292927,1898666)
private def rt604:Nat×Nat:=(102615532,2641188)
private def rt605:Nat×Nat:=(139513522,1910406)
private def rt606:Nat×Nat:=(217296431,1179714)
private def rt607:Nat×Nat:=(106726021,2536351)
private def rt608:Nat×Nat:=(143624011,1848488)
private def rt609:Nat×Nat:=(221164842,1157862)
private def rt610:Nat×Nat:=(212009699,1209578)
private def rt611:Nat×Nat:=(150464333,1758261)
private def rt612:Nat×Nat:=(156625094,1687886)
private def rt613:Nat×Nat:=(152589935,1733980)
private def rt614:Nat×Nat:=(158079291,1671275)
private def rt615:Nat×Nat:=(151523623,1746160)
private def rt616:Nat×Nat:=(157349791,1679608)
private def rt617:Nat×Nat:=(152260138,1737747)
private def rt618:Nat×Nat:=(157853665,1673852)
private def rt619:Nat×Nat:=(153999448,1717879)
private def rt620:Nat×Nat:=(159043588,1660260)
private def rt621:Nat×Nat:=(145235258,1824218)
private def rt622:Nat×Nat:=(198642022,1296377)
private def rt623:Nat×Nat:=(136940982,1949157)
private def rt624:Nat×Nat:=(148347579,1782441)
private def rt625:Nat×Nat:=(146070822,1811631)
private def rt626:Nat×Nat:=(136728049,1952365)
private def rt627:Nat×Nat:=(137916236,1934467)
private def rt628:Nat×Nat:=(149014783,1774819)
private def rt629:Nat×Nat:=(125200339,2142304)
private def rt630:Nat×Nat:=(136798033,1951310)
private def rt631:Nat×Nat:=(148249782,1783558)
private def rt632:Nat×Nat:=(143106380,1856286)
private def rt633:Nat×Nat:=(111030450,2433689)
private def rt634:Nat×Nat:=(131227031,2035228)
private def rt635:Nat×Nat:=(139555870,1909768)
private def rt636:Nat×Nat:=(144534520,1834773)
private def rt637:Nat×Nat:=(214874855,1193393)
private def rt638:Nat×Nat:=(128383491,2081169)
private def rt639:Nat×Nat:=(61270793,4515756)
private def rt640:Nat×Nat:=(124298684,2159621)
private def rt641:Nat×Nat:=(164678840,1595888)
private def rt642:Nat×Nat:=(121971579,2204315)
private def rt643:Nat×Nat:=(54175953,5126597)
private def rt644:Nat×Nat:=(109905542,2460519)
private def rt645:Nat×Nat:=(143567885,1849334)
private def rt646:Nat×Nat:=(141059547,1887118)
private def rt647:Nat×Nat:=(150896918,1753319)
private def rt648:Nat×Nat:=(142440139,1866321)
private def rt649:Nat×Nat:=(110623336,2443399)
private def rt650:Nat×Nat:=(153674594,1721590)
private def rt651:Nat×Nat:=(146367254,1807166)
private def rt652:Nat×Nat:=(154264712,1714849)
private def rt653:Nat×Nat:=(146842890,1800001)
private def rt654:Nat×Nat:=(154590111,1711132)
private def rt655:Nat×Nat:=(169871933,1536567)
private def rt656:Nat×Nat:=(195431762,1322973)
private def rt657:Nat×Nat:=(149440730,1769953)
private def rt658:Nat×Nat:=(138360371,1927776)
private def rt659:Nat×Nat:=(149318632,1771348)
private def rt660:Nat×Nat:=(141053867,1887203)
private def rt661:Nat×Nat:=(150893032,1753364)
private def rt662:Nat×Nat:=(142322338,1868096)
private def rt663:Nat×Nat:=(110551352,2445116)
private def rt664:Nat×Nat:=(141246223,1884306)
private def rt665:Nat×Nat:=(151024629,1751860)
private def rt666:Nat×Nat:=(146311369,1808008)
private def rt667:Nat×Nat:=(112988893,2386980)
private def rt668:Nat×Nat:=(140193221,1900168)
private def rt669:Nat×Nat:=(124474479,2156245)
private def rt670:Nat×Nat:=(99645225,2727318)
private def rt671:Nat×Nat:=(151215485,1749680)
private def rt672:Nat×Nat:=(192570092,1346682)
private def rt673:Nat×Nat:=(109370408,2473282)
private def rt674:Nat×Nat:=(122054435,2202724)
private def rt675:Nat×Nat:=(161123947,1636496)
private def rt676:Nat×Nat:=(116358556,2312117)
private def rt677:Nat×Nat:=(110760603,2440125)
private def rt678:Nat×Nat:=(111725026,2417124)
private def rt679:Nat×Nat:=(188675187,1378951)
private def rt680:Nat×Nat:=(140016236,1902834)
private def rt681:Nat×Nat:=(209340243,1224657)
private def rt682:Nat×Nat:=(157461203,1678335)
private def rt683:Nat×Nat:=(152350146,1736719)
private def rt684:Nat×Nat:=(154036777,1717453)
private def rt685:Nat×Nat:=(159069126,1659968)
private def rt686:Nat×Nat:=(210699019,1216981)
private def rt687:Nat×Nat:=(152258501,1737766)
private def rt688:Nat×Nat:=(157875773,1673600)
private def rt689:Nat×Nat:=(153061111,1728598)
private def rt690:Nat×Nat:=(158424865,1667327)
private def rt691:Nat×Nat:=(166295440,1577421)
private def rt692:Nat×Nat:=(163845278,1605410)
private def rt693:Nat×Nat:=(143567869,1849334)
private def rt694:Nat×Nat:=(151889952,1741976)
private def rt695:Nat×Nat:=(157623635,1676480)
private def rt696:Nat×Nat:=(142008255,1872827)
private def rt697:Nat×Nat:=(153582828,1722638)
private def rt698:Nat×Nat:=(158781790,1663250)
private def rt699:Nat×Nat:=(177114677,1474728)
private def rt700:Nat×Nat:=(142209874,1869790)
private def rt701:Nat×Nat:=(151683896,1744330)
private def rt702:Nat×Nat:=(125200303,2142305)
private def rt703:Nat×Nat:=(145259129,1823858)
private def rt704:Nat×Nat:=(72289746,3809074)
private def rt705:Nat×Nat:=(79503725,3449088)
private def rt706:Nat×Nat:=(126980762,2108110)

namespace p_27_11_9_0_0_v
private def lg : Ledger := ⟨vx1,vx8,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![372382353937,76989966246,22717315836,481633385],
vx0,
vx0,
![0,0,0,516936234],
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
![0,197521809003,165979320606,509244035],
![16364030891931,562575593838,0,792772342],
![28139869460640,0,0,0],
![0,544957390421,0,0],
![26707074473191,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx10
  | some i => match i.val with
    | 1 => ![720380592706,55813534866,13372966611,223248427]
    | 3 => ![1388992477706,70349740968,21597716979,179473247]
    | 4 => ![1048627921592,69665670846,17410815194,201757227]
    | 5 => ![1200800420027,92901069150,14771335846,497108690]
    | 7 => vx10
    | 9 => ![1297865208577,94911259800,17060285931,489960987]
    | 10 => vx10
    | 12 => ![2095358149486,109061262774,23910613256,437747007]
    | 13 => vx10
    | 15 => ![1932954898687,102412883244,21028494334,448380187]
    | 16 => ![2380115102866,123407541234,29278356810,419104267]
    | 17 => ![1509695100307,96329267265,17524456404,476090987]
    | 18 => vx10
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt5,rt4,rt4,rt1,rt2,rt589,rt0,rt566,rt0,rt2,rt423,rt0,(177808207,1468982),rt1,rt0,rt1,rt0,rt2,rt2,(102782763,2636339),(41101787,6799224),rt31,rt1,(139169869,1915583),(149604125,1768087)] [rt75,rt75,rt75,rt75,rt75,rt75,rt125,rt125,rt198,rt198,rt125,rt164,rt164,rt164,rt590,rt164,rt164,rt164,rt590,rt164,(83382273,3284867),(139169869,1915583),(139380078,1912416),(139169869,1915583),(149604125,1768087)],
quote90 11901 70348959484 6410844165 170456489 1529890 174628827 1495322 [rt1,rt1,rt2,rt0,rt2,rt12,rt1,rt0,rt0,rt10,(158362454,1668040),rt12,rt2,rt10,rt2,rt1,rt0,rt1,rt4,(125316326,2140077),(53344737,5207983),rt1,rt0,(141160319,1885600),(150965860,1752532)] [rt126,rt126,rt126,rt126,rt126,rt126,rt244,rt244,(168316530,1554334),rt2,rt244,rt165,rt165,rt165,rt591,rt165,rt165,rt165,rt591,rt165,(108219272,2500737),(144170258,1840260),(145013469,1827558),(141160319,1885600),(150965860,1752532)],
quote90 11901 69664889316 6437163232 202924386 1260898 172384249 1513918 [rt0,rt0,rt0,rt1,rt0,rt1,rt1,rt1,rt2,rt0,(134342378,1988301),rt1,rt2,rt0,rt1,rt2,rt0,(185233862,1407461),rt31,(113845362,2366553),(47112325,5914940),rt5,rt1,(140147058,1900863),(150272653,1760450)] [rt127,rt127,rt127,rt127,rt127,rt127,rt245,rt245,rt424,rt424,rt245,rt166,rt166,rt166,rt592,rt166,rt166,rt166,rt592,rt166,(95575718,2845321),(141624754,1878604),(142145728,1870756),(140147058,1900863),(150272653,1760450)],
quote90 11901 92900276882 5421386901 135516770 1970611 0 0 [rt1,rt2,rt1,rt0,rt2,rt10,rt4,rt2,rt10,rt4,rt425,rt10,rt0,rt10,rt2,rt0,rt0,rt2,rt0,(102708578,2638490),(41061480,6805934),rt1,(210847553,1216142),(139163316,1915681),(149599641,1768138)] [rt76,rt76,rt76,rt76,rt76,rt76,rt128,rt128,rt199,rt199,rt128,rt167,rt167,rt167,rt593,rt167,rt167,rt167,rt593,rt167,(83300505,3288203),(139153407,1915831),(139361532,1912696),(139163316,1915681),(149599641,1768138)],
quote90 11901 92503130820 5323931673 131413989 2032412 0 0 [rt1,rt1,rt2,rt5,rt2,rt129,rt1,rt246,rt0,rt2,rt79,rt2,rt271,rt0,rt0,rt4,rt1,rt272,rt1,rt237,rt238,rt5,rt87,rt24,rt22] [rt13,rt13,rt13,rt13,rt13,rt13,rt30,rt30,rt43,rt43,rt30,rt32,rt32,rt32,rt119,rt32,rt32,rt32,rt119,rt32,rt32,rt567,rt120,rt24,rt22],
quote90 11901 94910452274 5314035763 156516312 1689129 0 0 [rt0,rt1,rt1,rt4,rt0,rt0,rt2,rt0,rt5,(191322743,1357016),(117872092,2283049),rt1,rt2,rt1,rt1,rt4,rt5,(168431562,1553020),rt5,(108979674,2482601),(42838833,6518291),rt5,(213219522,1202744),(139452277,1911329),(149797329,1765880)] [rt200,rt200,rt200,rt200,rt200,rt200,rt426,rt426,rt594,rt594,rt426,rt140,rt140,rt140,rt595,rt140,rt140,rt140,rt595,rt140,rt140,(139879331,1904896),(140929306,1889080),(139452277,1911329),(149797329,1765880)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt4,rt2,rt1,rt1,rt129,rt0,rt0,rt1,rt168,rt79,rt2,rt271,rt5,rt1,rt2,rt2,rt272,rt1,rt237,rt238,rt31,rt87,rt24,rt22] [rt13,rt13,rt13,rt13,rt13,rt13,rt30,rt30,rt43,rt43,rt30,rt32,rt32,rt32,rt119,rt32,rt32,rt32,rt119,rt32,rt32,rt567,rt120,rt24,rt22],
quote90 11901 109060472132 4309671036 202924386 1260898 0 0 [rt4,rt1,rt5,rt1,rt0,rt12,rt0,rt0,rt4,rt10,rt0,rt2,rt10,rt0,rt10,rt2,rt2,rt1,rt12,(127747695,2093380),(57441720,4827125),rt0,rt0,(141826404,1875566),(151421551,1747326)] [rt568,rt568,rt4,rt568,rt568,rt568,(93094175,2926338),(93094175,2926338),rt0,rt0,(93094175,2926338),rt343,rt343,rt343,(118341906,2274026),rt343,rt343,rt343,(118341906,2274026),rt343,(116530730,2308811),(145621311,1818402),(145621311,1818402),(141826404,1875566),(151421551,1747326)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt2,rt1,rt0,rt1,rt569,rt129,rt5,rt2,rt0,rt168,rt79,rt1,rt0,rt0,rt1,rt5,rt0,rt2,rt2,rt237,rt238,rt5,rt87,rt24,rt22] [rt13,rt13,rt13,rt13,rt13,rt13,rt30,rt30,rt43,rt43,rt30,rt32,rt32,rt32,rt119,rt32,rt32,rt32,rt119,rt32,rt32,rt567,rt120,rt24,rt22],
quote90 11901 102412060449 4182746476 192921897 1343767 0 0 [rt1,rt2,rt1,rt4,rt0,rt4,rt4,rt0,rt2,rt10,rt596,rt4,rt1,rt10,rt0,rt4,rt2,rt2,rt0,(119851479,2245033),(54467956,5098007),rt1,(217331655,1179515),(141342931,1882849),rt22] [rt427,rt427,rt427,rt427,rt427,rt427,rt59,rt59,rt0,rt2,rt59,rt344,rt344,rt344,(112215334,2405430),rt344,rt344,rt344,(112215334,2405430),rt344,(110497922,2446390),(143647257,1848138),(143647257,1848138),(141342931,1882849),rt22],
quote90 0 123406753364 0 250671290 991188 0 0 [rt1,rt0,rt5,rt0,rt5,rt1,rt2,rt5,rt0,rt2,(194248227,1332779),rt2,rt5,rt2,rt2,rt2,rt0,rt1,rt0,(142453840,1866115),(62655903,4413981),rt31,(225880735,1131223),(142674122,1862797),(152001504,1740702)] [rt201,rt201,rt201,rt201,rt201,rt201,rt428,rt428,rt1,(206457950,1240938),rt428,rt345,rt345,rt345,(129084209,2067711),rt345,rt345,rt345,(129084209,2067711),rt345,(127108626,2105654),(147973219,1786717),(149297848,1771586),(142674122,1862797),(152001504,1740702)],
quote90 11901 96328481046 5169107075 160774758 1640484 0 0 [rt2,rt4,rt12,rt0,rt0,rt0,rt0,rt12,rt0,rt2,(132821272,2011214),rt0,rt10,rt0,rt4,rt1,rt20,rt20,rt4,(110251374,2452271),(46717649,5966217),rt1,rt1,(140082892,1901829),rt22] [rt429,rt429,rt429,rt429,rt429,rt429,(71000355,3879481),(71000355,3879481),(141169924,1885455),(141169924,1885455),(71000355,3879481),rt346,rt346,rt346,(96248086,2825825),rt346,rt346,rt346,(96248086,2825825),rt346,(94775047,2868538),(141247231,1884291),(141247231,1884291),(140082892,1901829),rt22],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt2,rt1,rt2,rt5,rt2,rt129,rt31,rt0,rt0,rt168,rt79,rt1,rt271,rt5,rt1,rt5,rt0,rt272,rt0,rt237,rt238,rt5,rt87,rt24,rt22] [rt13,rt13,rt13,rt13,rt13,rt13,rt30,rt30,rt43,rt43,rt30,rt32,rt32,rt32,rt119,rt32,rt32,rt32,rt119,rt32,rt32,rt567,rt120,rt24,rt22],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt0,rt0,rt1,rt1,rt2,rt0,rt246,rt1,rt2,rt79,rt2,rt271,rt4,rt4,rt2,rt0,rt272,rt2,rt237,rt238,rt5,rt87,rt24,rt22] [rt13,rt13,rt13,rt13,rt13,rt13,rt30,rt30,rt43,rt43,rt30,rt32,rt32,rt32,rt119,rt32,rt32,rt32,rt119,rt32,rt32,rt567,rt120,rt24,rt22]]
private theorem success : checkAll p_27_11_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨11228562099794454,29808445823118776,27821872928919312,40493113498133992,23494527632923656,35639339827365576,36918164811599712,43154333851931984⟩,⟨11228557964297302,24232932108136936,23296420385479012,33293115221067864,20305372458812912,29976775390502880,30667374151753084,37331097775192280⟩,⟨11228557813963986,20526221988063104,18016730425878700,26104803856799172,16380263337878250,24325439161717496,22623828386215856,29359413466876452⟩,⟨11228557649324306,18363974341074796,18016730261239020,24223856382643100,16380263173238570,22477723689208224,22623828221576176,27792998167199424⟩,⟨10843146996515962,17854301435896632,17262488575576320,23122024556677756,15984754610872318,21743055576944772,21596697779433064,26561261343662248⟩,⟨6214943296415814,17854301214108856,16460070656405998,22463558944792340,12676658678705390,21244497131945700,20326597737835556,25510853804080628⟩,⟨4289892454256155,14934094972023632,13532886275204198,21146623029106740,9354697585094390,20004502610122036,17056658209930670,23551826892278976⟩,⟨1639936083164020,12378492510488020,12540774379259012,19318614911809096,9354696194258194,17447555024465684,17056656819094474,21992379407545632⟩,⟨60779863697041,9159468142093372,10360601370886146,17930585082391012,6550191651665991,15657382306675160,14524786657648888,20477096854971012⟩,⟨60778082320525,8043062890974976,10360599589509630,17001750943774632,6550189870289475,14539933819162550,14524784876272372,19746750264107116⟩,⟨60777916636933,8043062725291384,10360599423826038,17001750778091040,6550189704605883,14539933653478958,14524784710588780,19746750098423524⟩,⟨6379595466,6898748634404534,6732485943233729,16049697077518762,6550189170204461,13394550245288040,13282668733842726,18998146134297544⟩,⟨3953711336,6898746208520404,5772521392916300,12671263647725366,6046105181547896,13085223933171364,11818622620752860,18857741372376328⟩]
private theorem credit : claim92 p_27_11_9_0_0 mn introIndices startCap (flat92 45177173583919264) qs92 = true := by decide +kernel
private theorem amount : price p_27_11_9_0_0 lg 45177173583919264 ≤ 83584508163733363 := by decide +kernel
theorem cert : Cert p_27_11_9_0_0 vx1 83584508163733363 := approve _ lg mn tickets _ success 45177173583919264 qs92 credit amount
theorem total : totalFee p_27_11_9_0_0 83584508163733363 ≤ 86982840980554123 := by decide +kernel
end p_27_11_9_0_0_v
namespace p_27_16_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,0,2200507617,0],
vx31,
vx39,
![2590319191608,0,25848865798,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,553572857797,111660000994,2444625536],
![7489289272632,0,0,0],
![36392978937528,133946748633,54039964812,0],
![0,569377675927,0,0],
vx40] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx11
  | some i => match i.val with
    | 1 => ![720380497284,55813585964,13372966673,223247927]
    | 3 => ![1434391316025,71749985565,20717756553,147183512]
    | 4 => ![1076206724284,68395936109,16975603501,157266645]
    | 5 => vx11
    | 7 => ![1515229169410,101591000125,15854077506,477363124]
    | 9 => ![1515229169410,101591041978,23178657895,477363124]
    | 10 => vx11
    | 12 => ![2564607635344,116755066834,24967201192,285030942]
    | 13 => vx11
    | 15 => ![2190649109644,112836804258,22279040441,323859746]
    | 16 => ![2774900955173,124369615444,28280354027,249741094]
    | 17 => ![2178592076206,110446295012,22155194397,339678932]
    | 18 => vx11
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt0,rt0,rt1,rt2,rt232,rt0,rt81,rt0,rt4,rt92,rt0,rt1,rt1,rt0,rt4,rt2,rt5,rt2,rt273,rt274,rt5,rt1,rt202,rt203] [rt15,rt15,rt15,rt15,rt15,rt15,rt33,rt33,rt60,rt60,rt33,rt45,rt45,rt45,rt141,rt45,rt45,rt45,rt141,rt45,rt275,(106699619,2536981),rt430,rt202,rt203],
quote90 11901 71749200679 6356970976 250671290 991188 179223312 1457258 [rt0,rt1,rt4,rt1,rt2,rt59,rt2,rt276,rt2,rt4,rt0,rt4,rt0,rt10,rt12,rt0,rt2,rt0,rt10,rt277,rt278,rt0,rt0,rt431,rt432] [rt56,rt56,rt56,rt56,rt56,rt56,rt95,rt95,rt233,rt2,rt95,rt35,rt35,rt35,rt433,rt35,rt35,rt35,rt433,rt35,rt35,(111730297,2416998),(148743971,1777913),rt431,rt432],
quote90 11901 68395151855 6486015392 223363142 1145445 168075218 1557091 [rt1,rt2,rt0,rt0,rt2,rt124,rt0,rt93,rt2,rt2,rt109,rt2,rt1,rt0,rt1,rt1,rt0,rt2,rt5,rt279,rt280,rt5,rt1,rt204,rt205] [rt18,rt18,rt18,rt18,rt18,rt18,rt34,rt34,rt61,rt61,rt34,rt46,rt46,rt46,rt142,rt46,rt46,rt46,rt142,rt46,rt281,(109167178,2478129),rt434,rt204,rt205],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt1,rt4,rt4,rt2,rt1,rt4,rt4,rt19,rt4,rt20,rt14,rt12,rt2,rt10,rt0,rt2,rt4,rt2,rt0,rt70,rt47,rt1,rt0,rt28,rt25] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt2,rt8,rt8,rt111,rt74,rt28,rt25],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt2,rt2,rt0,rt5,rt0,rt2,rt143,rt90,rt2,rt73,rt14,rt1,rt5,rt2,rt0,rt4,rt2,rt5,rt1,rt282,rt47,rt5,(217205526,1180228),rt28,rt25] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt111,rt435,rt28,rt25],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt0,rt0,rt0,rt1,rt2,rt1,rt0,rt91,rt31,rt0,rt14,rt2,rt5,rt1,rt1,rt4,rt1,rt5,rt31,rt283,rt47,rt5,rt597,rt28,rt25] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt111,rt436,rt28,rt25],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt0,rt1,rt0,rt0,rt2,rt0,rt19,rt5,rt73,rt14,rt1,rt5,rt5,rt31,rt1,rt1,rt570,rt0,rt70,rt47,rt5,rt1,rt28,rt25] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt111,rt74,rt28,rt25],
quote90 11901 116754221504 3972265928 229056818 1113283 0 0 [rt2,rt0,rt0,rt2,rt0,rt20,rt2,rt0,rt4,rt4,rt0,rt4,rt4,rt10,rt10,rt2,rt1,rt2,rt4,(145250832,1823983),(96565328,2816626),rt1,(226649178,1126883),rt598,rt599] [rt206,rt206,rt206,rt206,rt206,rt206,rt437,rt437,(165656659,1584718),rt4,rt437,rt169,rt169,rt169,rt0,rt169,rt169,rt169,(198944686,1293869),rt169,(119844235,2245172),(112486048,2398973),(149805773,1765784),rt598,rt599],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt5,rt2,rt1,rt121,rt0,rt1,rt19,rt0,rt0,rt14,rt1,rt0,rt1,rt0,rt5,rt0,rt5,rt0,rt70,rt47,rt5,rt130,rt28,rt25] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt111,rt74,rt28,rt25],
quote90 11901 112835951300 3684866649 204394795 1252592 0 0 [rt1,rt4,rt2,rt0,rt1,rt4,rt4,rt571,rt4,rt2,rt2,rt0,rt0,rt10,rt1,rt2,rt4,rt0,rt0,rt284,rt285,rt2,(223863519,1142618),rt438,rt439] [rt54,rt54,rt54,rt54,rt54,rt54,rt96,rt96,rt158,rt158,rt96,rt36,rt36,rt36,(184837301,1410747),rt36,rt36,rt36,rt2,rt36,rt36,(110950892,2435587),(147964567,1786816),rt438,rt439],
quote90 0 124368834049 0 202924386 1260898 0 0 [rt5,rt2,rt1,rt0,rt5,rt2,rt0,rt247,rt1,rt0,rt440,rt1,rt5,rt0,rt0,rt1,rt0,rt1,rt1,rt286,rt287,rt5,(230082497,1107489),rt441,rt442] [rt48,rt48,rt48,rt48,rt48,rt48,rt97,rt97,rt144,rt144,rt97,rt37,rt37,rt37,rt1,rt37,rt37,rt37,rt248,rt37,rt37,(115061381,2337550),(152075055,1739861),rt441,rt442],
quote90 11901 110445435854 4592108328 203258591 1259010 0 0 [rt4,rt4,rt10,rt1,rt0,rt1,rt1,rt12,rt1,rt0,rt10,rt1,rt12,rt0,rt10,rt2,rt10,rt20,rt10,(137546704,1940033),(89497001,3050965),rt5,(223735181,1143343),(145187336,1824939),rt25] [rt572,rt572,rt572,rt572,rt4,rt572,(86664066,3150981),(86664066,3150981),(141825600,1875578),(141825600,1875578),(86664066,3150981),rt288,rt288,rt288,(184382460,1414515),rt288,rt288,rt288,(184382460,1414515),rt288,rt288,(110014302,2457925),(147879741,1787785),(145187336,1824939),rt25],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt0,rt2,rt1,rt1,rt88,rt69,rt19,rt2,rt4,rt14,rt1,rt5,rt5,rt5,rt5,rt0,rt5,rt2,rt70,rt47,rt5,rt130,rt28,rt25] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt111,rt74,rt28,rt25],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt1,rt0,rt2,rt0,rt88,rt0,rt19,rt0,rt2,rt14,rt1,rt5,rt0,rt0,rt1,rt2,rt1,rt2,rt70,rt47,(252525400,984671),rt1,rt28,rt25] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt111,rt74,rt28,rt25]]
private theorem success : checkAll p_27_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨19400506577118172,37980390300442488,35993817406243028,48665057975457704,31666472110247372,43811284304689288,45090109288923424,51326278329255712⟩,⟨19400504465718864,32404878609558492,31468366886900576,41465061722489424,28477318960234468,38148721891924432,38839320653174656,45503044276613840⟩,⟨19400503788629268,28416293226598868,26188676400543984,34276749831464444,24552209312543528,32497385136382776,30795774360881132,37531359441541728⟩,⟨17894649172267878,26319597306161268,26188675698238852,32395801819642928,24552208610238396,30649669126208052,30795773658576000,35964943604199252⟩,⟨16236457748958176,25695722374545724,25267116699291556,31259699575217256,23803498671282372,29891391924605528,29743772836989080,34730758697029460⟩,⟨14198130781561032,25207889155817904,23502744800173356,30564199287041336,19570936005699772,28588042456848284,28377779756930444,33669214786058444⟩,⟨9892485829635736,20844087801921000,20844282679201996,29033823991038228,15844216817680578,27160392328815404,24681007116318112,31468361749550008⟩,⟨7169738515675361,18214677941698096,19816732074056420,27067566224116608,15844212559195162,24443450826397852,24681002857832696,29838759525510080⟩,⟨2222705484,10638722579540036,17287332974006590,25296988179259288,12359013652237298,19407242859410628,21831661441322924,28093791778457336⟩,⟨1978938816,9333357874812074,17287332730239922,24314208155707008,12359013408470630,18542429215990792,21831661197556256,27325431984122024⟩,⟨1710879000,9333357606752258,17287332462180106,24314207887647192,12359013140410814,18542428947930976,21831660929496440,27325431716062208⟩,⟨1133119908,7995358456507838,9188042030641696,23306858035607860,9502775673371756,17655994635527386,18690816570893544,26537862598970264⟩,⟨1027018028,7995358350405958,9188041924539816,17183399247927746,9050262493924550,17195964235186480,18238303391446340,26384005132708268⟩]
private theorem credit : claim92 p_27_16_0_0_0 mn introIndices startCap (flat92 53349123971342128) qs92 = true := by decide +kernel
private theorem amount : price p_27_16_0_0_0 lg 53349123971342128 ≤ 98182124997599010 := by decide +kernel
theorem cert : Cert p_27_16_0_0_0 vx1 98182124997599010 := approve _ lg mn tickets _ success 53349123971342128 qs92 credit amount
theorem total : totalFee p_27_16_0_0_0 98182124997599010 ≤ 101618397474481470 := by decide +kernel
end p_27_16_0_0_0_v
namespace p_27_16_16_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,0,1201792707,0],
vx39,
vx0,
![2590319191608,0,26847580708,348415397],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,7729287,144696724,0],
![3814075801913,457606434059,99345650511,2776748007],
![8862669087436,145952396402,53871065132,0],
![28366726412573,481791330829,0,0],
vx9] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx12
  | some i => match i.val with
    | 1 => ![720380497283,55813558953,13372966940,223247716]
    | 3 => ![1434391316023,71749985565,20717756820,147183512]
    | 4 => ![1076206724283,68395936109,16975603165,157266645]
    | 5 => vx12
    | 7 => ![1515229184481,101591102563,15854077796,477363124]
    | 9 => ![1515229184481,101591102563,23178658356,477363124]
    | 10 => vx12
    | 12 => ![2498980274014,117564122809,25301458936,281212858]
    | 13 => vx12
    | 15 => ![2190649109642,113894852847,22279040441,323859746]
    | 16 => ![2774900955172,126588415828,28280353876,249741094]
    | 17 => ![2178429736172,110546557491,22153524109,325724041]
    | 18 => vx12
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt0,rt2,rt0,rt2,rt0,rt0,rt81,rt2,rt0,rt92,rt1,rt5,rt0,rt0,rt2,rt0,rt5,rt1,rt273,rt274,rt600,rt249,rt122,rt123] [rt15,rt15,rt15,rt15,rt15,rt15,rt33,rt33,rt60,rt60,rt33,rt45,rt45,rt45,rt141,rt45,rt45,rt45,rt141,rt45,rt275,rt601,rt239,rt122,rt123],
quote90 11901 71749200679 6356970976 202924386 1260898 179223312 1457258 [rt2,rt1,rt0,rt1,rt2,rt4,rt4,rt276,rt2,rt12,rt0,rt4,rt2,rt20,rt12,rt0,rt2,rt0,rt2,rt277,rt278,rt0,(212256656,1208183),rt289,rt290] [rt56,rt56,rt56,rt56,rt4,rt56,rt95,rt95,rt233,rt233,rt95,rt35,rt35,rt35,rt0,rt35,rt35,rt35,rt433,rt35,rt35,rt602,rt603,rt289,rt290],
quote90 11901 68395151855 6486015392 223363142 1145445 168075218 1557091 [rt2,rt1,rt2,rt2,rt0,rt1,rt0,rt93,rt0,rt2,rt109,rt2,rt4,rt2,rt0,rt0,rt1,rt1,rt1,rt279,rt280,(186130688,1400031),rt1,rt145,rt146] [rt18,rt18,rt18,rt18,rt18,rt18,rt34,rt34,rt61,rt61,rt34,rt46,rt46,rt46,rt142,rt46,rt46,rt46,rt142,rt46,rt281,(100831818,2692910),rt291,rt145,rt146],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt0,rt4,rt2,rt2,rt2,rt4,rt2,rt19,rt2,rt4,rt14,rt4,rt0,rt10,rt0,rt0,rt0,rt1,rt2,rt70,rt47,rt0,rt78,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt82,rt49,rt16,rt17],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt1,rt4,rt1,rt5,rt2,rt2,rt143,rt90,rt1,rt2,rt14,rt4,rt5,rt0,rt0,rt4,rt4,rt5,rt1,rt282,rt47,rt107,rt347,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt82,rt250,rt16,rt17],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt2,rt0,rt0,rt0,rt2,rt170,rt4,rt91,rt1,rt0,rt14,rt0,rt31,rt1,rt0,rt1,rt1,rt1,rt5,rt283,rt47,rt107,rt347,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt82,rt251,rt16,rt17],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt0,rt0,rt0,rt0,rt0,rt2,rt19,rt5,rt2,rt14,rt1,rt5,rt1,rt1,rt0,rt0,rt5,rt0,rt70,rt47,rt107,rt1,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt82,rt49,rt16,rt17],
quote90 11901 117563308227 3936783879 232123404 1095960 0 0 [rt1,rt0,rt0,rt0,rt1,rt10,rt1,rt2,rt1,rt2,rt4,rt2,rt12,rt4,rt10,rt2,rt2,rt0,rt4,(146166607,1810188),(95363627,2851471),rt0,rt2,rt443,rt444] [rt98,rt98,rt98,rt98,rt98,rt98,rt207,rt207,rt348,rt348,rt207,rt112,rt112,rt112,rt0,rt112,rt112,rt112,rt0,rt112,(118352841,2273816),(103925398,2603206),(141583672,1879223),rt443,rt444],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt5,rt0,rt1,rt121,rt88,rt1,rt19,rt0,rt0,rt14,rt1,rt1,rt0,rt1,rt31,rt1,rt5,rt4,rt70,rt47,rt107,rt78,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt82,rt49,rt16,rt17],
quote90 11901 113894048353 3634328401 204394795 1252592 0 0 [rt1,rt4,rt0,rt0,rt2,rt4,rt12,rt2,rt12,rt20,rt573,rt0,rt2,rt4,rt1,rt4,rt0,rt0,rt0,rt284,rt285,rt2,(211077453,1214844),rt292,rt293] [rt54,rt54,rt54,rt54,rt54,rt54,rt96,rt96,rt158,rt158,rt96,rt36,rt36,rt36,rt0,rt36,rt36,rt36,rt0,rt36,rt36,rt604,rt605,rt292,rt293],
quote90 0 126587615283 0 202924386 1260898 0 0 [rt5,rt2,rt5,rt4,rt5,rt2,rt1,rt247,rt0,rt1,rt440,rt0,rt5,rt2,rt1,rt2,rt1,rt5,rt1,rt286,rt287,(204414429,1252481),rt606,rt294,rt295] [rt48,rt48,rt48,rt48,rt48,rt48,rt97,rt97,rt144,rt144,rt97,rt37,rt37,rt37,rt1,rt37,rt37,rt37,rt248,rt37,rt37,rt607,rt608,rt294,rt295],
quote90 11901 110545735420 4588008809 202924386 1260898 0 0 [rt4,rt12,rt4,rt0,rt0,rt1,rt2,rt12,rt0,rt1,rt12,rt0,rt2,rt0,rt10,rt4,rt10,rt4,rt2,(137542129,1940102),(89494024,3051068),(191301136,1357195),rt0,(136735788,1952248),(148207199,1784044)] [rt445,rt445,rt445,rt445,rt445,rt445,(86657933,3151231),(86657933,3151231),(141815564,1875730),(141815564,1875730),(86657933,3151231),rt296,rt296,rt296,(184376327,1414566),rt296,rt296,rt296,(184376327,1414566),rt296,rt296,(101420240,2675848),(139427552,1911701),(136735788,1952248),(148207199,1784044)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt1,rt2,rt446,rt0,rt0,rt69,rt19,rt1,rt2,rt14,rt5,rt5,rt1,rt1,rt5,rt0,rt1,rt1,rt70,rt47,rt107,rt1,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt82,rt49,rt16,rt17],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt0,rt1,rt2,rt2,rt2,rt2,rt19,rt2,rt0,rt14,rt1,rt5,rt2,rt4,rt2,rt2,rt0,rt2,rt70,rt47,rt107,rt78,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt82,rt49,rt16,rt17]]
private theorem success : checkAll p_27_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨19400537644400284,37980421367724600,35993848473525140,48665089042739816,31666503177529484,43811315371971400,45090140356205536,51326309396537824⟩,⟨19400535394214164,32404909538053792,31468397815395876,41465092650984728,28477349888729768,38148752820419736,38839351581669952,45503075205109136⟩,⟨19400534806937556,28416324244907156,26188707418852264,34276780849772748,24552240330851816,32497416154691064,30795805379189420,37531390459850016⟩,⟨17894673563994810,26319621697888200,26188700089965776,32395826211369868,24552233001965328,30649693517934984,30795798050302932,35964967995926184⟩,⟨16236475453556938,25695740079144400,25267134403890228,31259717279815940,23803516375881052,29891409629204204,29743790541587756,34730776401628144⟩,⟨12609310038861088,25207909393704332,24138301430294336,30564219524927768,19570956243586212,28588062694734680,28377799994816868,33669235023944856⟩,⟨9892496956941176,20844098929227412,20844293806507452,29033835118343688,15844227944986044,27160403456120620,24681018243623568,31468372876855448⟩,⟨7302466267503451,18214690935736468,19783566378646460,27067579218154256,15844225553232820,24443463820435316,24681015851870344,29838772519547716⟩,⟨168969908421750,10582875546825266,17287344813049230,25297000018302072,9502788601999968,20351561588378480,21831673280365560,28093803617499968⟩,⟨168969664657514,9305095470128084,17287344569284994,24314219994752212,9502788358235732,19020423554874548,21831673036601324,27325443823167088⟩,⟨168969401475310,9305095206945880,17287344306102790,24314219731570008,9502788095053528,19020423291692344,21831672773419120,27325443559984884⟩,⟨10727082036,7995368050469966,9188051624603824,23306867629570100,9502785267333884,17656004229489514,18690826164855672,26537872192932384⟩,⟨10624661796,7995367948049726,9188051522183584,17183408845571514,9050272091568318,17195973832830248,18238312989090108,26384014730352036⟩]
private theorem credit : claim92 p_27_16_16_0_0 mn introIndices startCap (flat92 53349148945224016) qs92 = true := by decide +kernel
private theorem amount : price p_27_16_16_0_0 lg 53349148945224016 ≤ 96196834721750605 := by decide +kernel
theorem cert : Cert p_27_16_16_0_0 vx1 96196834721750605 := approve _ lg mn tickets _ success 53349148945224016 qs92 credit amount
theorem total : totalFee p_27_16_16_0_0 96196834721750605 ≤ 99633107198633065 := by decide +kernel
end p_27_16_16_0_0_v
namespace p_27_17_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,114458924817,2342849668,0],
![0,0,25706523747,0],
vx31,
vx41,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,7729287,111660000994,0],
![7489289272632,553565128511,0,2444625536],
![6200646070829,133946748633,54039964812,0],
![30192332866700,398878369125,0,0],
vx42] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1515229179137,101591203386,15341267817,477363124]
  | some i => match i.val with
    | 1 => ![720380497283,55813585963,13372967071,223247927]
    | 3 => ![1434391316024,69078160550,20717756553,154519344]
    | 4 => ![1076206724283,68395936109,16975603501,157266645]
    | 5 => vx32
    | 7 => ![1515229169410,101591203386,15854077506,477363124]
    | 9 => ![1515229179137,101591203386,23178657895,477363124]
    | 10 => vx32
    | 12 => ![2498980274014,117564105400,25301458673,281212858]
    | 13 => vx32
    | 15 => ![2190649109643,112836804257,22279040441,323859746]
    | 16 => ![2774900955172,124369615444,28280354027,249741094]
    | 17 => ![2152588897172,107766628891,20653288678,376237332]
    | 18 => vx32
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt0,rt1,rt0,rt0,rt0,rt81,rt0,rt2,rt92,rt0,rt1,rt0,rt0,rt2,rt4,rt1,rt2,rt273,rt274,rt5,(217431541,1178951),rt202,rt203] [rt15,rt15,rt15,rt15,rt15,rt15,rt33,rt33,rt60,rt60,rt33,rt45,rt45,rt45,rt141,rt45,rt45,rt45,rt141,rt45,rt275,(106699619,2536981),rt430,rt202,rt203],
quote90 11901 69077374201 6459767419 245868008 1018320 170456489 1529890 [rt2,rt1,rt0,rt0,rt1,rt2,rt2,rt276,rt2,rt4,rt0,rt20,rt1,rt2,rt10,rt1,rt1,rt0,rt4,rt277,rt278,rt0,rt1,rt431,rt432] [rt56,rt56,rt56,rt56,rt56,rt56,rt95,rt95,rt2,rt233,rt95,rt35,rt35,rt35,rt4,rt35,rt35,rt35,rt2,rt35,rt35,(111730297,2416998),(148743971,1777913),rt431,rt432],
quote90 11901 68395151855 6486015392 223363142 1145445 168075218 1557091 [rt1,rt0,rt0,rt0,rt0,rt124,rt1,rt93,rt2,rt0,rt109,rt2,rt1,rt2,rt0,rt0,rt1,rt2,rt5,rt279,rt280,rt5,rt609,rt204,rt205] [rt18,rt18,rt18,rt18,rt18,rt18,rt34,rt34,rt61,rt61,rt34,rt46,rt46,rt46,rt142,rt46,rt46,rt46,rt142,rt46,rt281,(109167178,2478129),rt434,rt204,rt205],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt1,rt1,rt1,rt2,rt0,rt12,rt4,rt19,rt2,rt12,rt14,rt4,rt0,rt12,rt0,rt0,rt4,rt4,rt0,rt70,rt47,rt2,rt0,rt28,rt25] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt111,rt74,rt28,rt25],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt0,rt0,rt1,(278141646,894635),rt0,rt574,rt143,rt90,rt0,rt0,rt14,rt0,rt31,rt2,rt0,rt1,rt0,rt1,rt0,rt282,rt47,rt5,rt1,rt28,rt25] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt111,rt435,rt28,rt25],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt1,rt0,rt4,rt2,rt1,rt1,rt0,rt91,rt5,rt0,rt14,rt0,rt5,rt1,rt1,rt0,rt5,rt5,rt5,rt283,rt47,rt5,rt130,rt28,rt25] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt111,rt436,rt28,rt25],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt0,rt2,rt0,rt1,rt88,rt0,rt19,rt1,rt73,rt14,rt2,rt5,rt1,rt5,rt4,rt2,rt5,rt1,rt70,rt47,rt5,rt0,rt28,rt25] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt111,rt74,rt28,rt25],
quote90 11901 117563308227 3936783879 232123404 1095960 0 0 [rt2,rt2,rt2,rt1,rt0,rt10,rt0,(175704516,1486411),rt2,rt4,rt0,rt12,rt4,rt12,rt4,rt2,rt2,rt0,rt10,(146166607,1810188),(95363627,2851471),rt2,rt0,(146141128,1810572),(154110011,1716616)] [rt98,rt98,rt98,rt98,rt98,rt98,rt207,rt207,rt348,rt348,rt207,rt112,rt112,rt112,rt2,rt112,rt112,rt112,rt0,rt112,(118352841,2273816),(112803044,2391412),(150034716,1763168),(146141128,1810572),(154110011,1716616)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt447,rt1,rt1,rt121,rt88,rt69,rt19,rt2,rt2,rt14,rt5,rt5,rt1,rt4,rt5,rt1,rt570,rt1,rt70,rt47,rt1,rt1,rt28,rt25] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt111,rt74,rt28,rt25],
quote90 11901 112835951300 3684866649 202924386 1260898 0 0 [rt1,rt0,rt5,rt2,rt0,rt20,rt20,rt4,rt12,rt4,rt573,rt0,rt0,rt4,rt2,rt0,rt1,rt0,rt0,rt284,rt285,rt0,(223863519,1142618),rt438,rt439] [rt54,rt54,rt54,rt54,rt54,rt54,rt96,rt96,rt4,rt158,rt96,rt36,rt36,rt36,rt2,rt36,rt36,rt36,rt0,rt36,rt36,(110950892,2435587),(147964567,1786816),rt438,rt439],
quote90 0 124368834049 0 250671290 991188 0 0 [rt1,rt0,rt5,rt2,rt5,rt0,rt0,rt247,rt1,rt1,rt1,rt2,rt1,rt1,rt0,rt1,rt1,rt5,rt0,rt286,rt287,rt5,(230082497,1107489),rt441,rt442] [rt48,rt48,rt48,rt48,rt48,rt48,rt97,rt97,rt144,rt144,rt97,rt37,rt37,rt37,rt248,rt37,rt37,rt37,rt248,rt37,rt37,(115061381,2337550),(152075055,1739861),rt441,rt442],
quote90 11901 107765762923 4701633927 189479643 1372286 0 0 [rt10,rt2,rt12,rt0,rt0,rt2,rt1,rt4,rt2,rt1,rt12,rt1,rt2,rt1,rt4,rt1,rt10,rt2,rt10,(133431895,2002016),(89020854,3067461),rt5,(222178802,1152135),(145109925,1826106),(153404530,1724675)] [rt448,rt448,rt448,rt448,rt448,rt448,(85683103,3191001),(85683103,3191001),(140220256,1899760),(140220256,1899760),(85683103,3191001),rt349,rt349,rt349,(183401497,1422642),rt349,rt349,rt349,(183401497,1422642),rt349,(110481022,2446793),(108964422,2482965),(146851038,1799879),(145109925,1826106),(153404530,1724675)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt1,rt0,rt1,rt0,rt0,rt69,rt19,rt1,rt2,rt14,rt5,rt1,rt5,rt5,rt5,rt0,rt5,rt2,rt70,rt47,rt1,rt1,rt28,rt25] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt111,rt74,rt28,rt25],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt1,rt2,rt0,rt0,rt4,rt4,rt19,rt0,rt73,rt14,rt2,rt0,rt2,rt2,rt0,rt0,rt5,rt0,rt70,rt47,rt1,rt130,rt28,rt25] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt111,rt74,rt28,rt25]]
private theorem success : checkAll p_27_17_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17227255029159474,35807138752483796,33820565858284336,46491806427499008,29493220562288680,41638032756730600,42916857740964728,49153026781297008⟩,⟨17227254157172682,30231628301012316,29295116578354392,39291811413943248,26304068651688292,35975471583378256,36666070344628472,43329793968067664⟩,⟨17227253480087310,26243042918056900,24015426092002024,32103499522922496,22378959004001572,30324134827840816,28622524052339176,35358109132999776⟩,⟨15721385464760808,24146333598654188,24015411990731776,30222538112135860,22378944902731324,28476405418700976,28622509951068928,33791679896692184⟩,⟨14063181095758014,23522445721346024,23093840046091860,29086422922017564,21630222018082664,27718115271405832,27570496183789384,32557482043829772⟩,⟨10436015233140756,23034614587983828,21965006624573788,28390924719207288,17397661437865726,26414767889014224,26204505189096384,31495940218224392⟩,⟨7719192823793111,18670794796077196,18670989673359364,26860530985195600,13670923811837962,24987099322973044,22507714110475480,29295068743707376⟩,⟨5129163212785427,16041387881016834,17610263323928438,24894276163436232,13670922498514802,22270160765717688,22507712797152320,27665469464829704⟩,⟨24707147864,10231330943351890,15114040347359350,23123695552611872,8817228701894273,19048534938098304,19658368814675680,25920499151810096⟩,⟨24463382412,8975955701279197,15114040103593898,22140915529060836,8817228458128821,17793159696025610,19658368570910228,25152139357476008⟩,⟨24195323506,8975955433220291,15114039835534992,22140915261001928,8817228190069915,17793159427966704,19658368302851320,25152139089417104⟩,⟨18384334656,7689190248966518,8124198376449690,21133560175732880,8659360740313363,16506394243712928,16783540732428400,24364564739095396⟩,⟨18278232780,7689190142864642,8124198270347814,15813370134979676,8247010998212500,16086527280718366,16371190990327536,24210707272833400⟩]
private theorem credit : claim92 p_27_17_0_0_0 mn introIndices startCap (flat92 51175872772418040) qs92 = true := by decide +kernel
private theorem amount : price p_27_17_0_0_0 lg 51175872772418040 ≤ 96008873798682006 := by decide +kernel
theorem cert : Cert p_27_17_0_0_0 vx1 96008873798682006 := approve _ lg mn tickets _ success 51175872772418040 qs92 credit amount
theorem total : totalFee p_27_17_0_0_0 96008873798682006 ≤ 99407206615502766 := by decide +kernel
end p_27_17_0_0_0_v
namespace p_27_17_16_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,0,4982393018,0],
vx39,
vx31,
![2590319191608,0,23066980397,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,457614163345,99490347234,0],
![3814075801913,0,0,2776748007],
![9490214846656,145952396402,53871065132,0],
![27739180653353,481791330829,0,0],
vx9] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx13
  | some i => match i.val with
    | 1 => ![720380497283,55813558954,13372966941,223247716]
    | 3 => ![1434391316023,71749985565,20717756821,147183512]
    | 4 => ![1076206724283,68395936109,16975603251,157266645]
    | 5 => vx13
    | 7 => ![1515229169410,101591102564,15854077797,477363124]
    | 9 => ![1515229169410,101591102564,23178658357,477363124]
    | 10 => vx13
    | 12 => ![2569599616172,116585075927,24896976790,294948022]
    | 13 => vx13
    | 15 => ![2190649109642,113894852848,22279040441,323859746]
    | 16 => ![2774900955172,126588415829,28280353877,249741094]
    | 17 => ![2150818280141,107854839435,20706719666,366404021]
    | 18 => vx13
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt1,rt0,rt2,rt0,rt232,rt1,rt81,rt0,rt4,rt92,rt2,rt5,rt2,rt1,rt0,rt0,rt5,rt0,rt273,rt274,rt600,rt249,rt122,rt123] [rt15,rt15,rt15,rt15,rt15,rt15,rt33,rt33,rt60,rt60,rt33,rt45,rt45,rt45,rt141,rt45,rt45,rt45,rt141,rt45,rt275,rt601,rt239,rt122,rt123],
quote90 11901 71749200679 6356970976 250671290 991188 179223312 1457258 [rt2,rt0,rt2,rt0,rt0,rt2,rt2,rt276,rt1,rt10,rt2,rt10,rt0,rt20,rt20,rt0,rt2,rt0,rt20,rt277,rt278,rt0,(212256656,1208183),rt289,rt290] [rt56,rt56,rt56,rt56,rt56,rt56,rt95,rt95,rt233,rt4,rt95,rt35,rt35,rt35,rt433,rt35,rt35,rt35,rt0,rt35,rt35,rt602,rt603,rt289,rt290],
quote90 11901 68395151855 6486015392 223363142 1145445 168075218 1557091 [rt4,rt0,rt0,rt0,rt0,rt124,rt4,rt93,rt2,rt2,rt109,rt5,rt1,rt0,rt4,rt10,rt1,rt2,rt5,rt279,rt280,(186130688,1400031),rt350,rt145,rt146] [rt18,rt18,rt18,rt18,rt18,rt18,rt34,rt34,rt61,rt61,rt34,rt46,rt46,rt46,rt142,rt46,rt46,rt46,rt142,rt46,rt281,(100831818,2692910),rt291,rt145,rt146],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt5,rt1,rt1,rt1,rt4,rt59,rt4,rt19,rt12,rt10,rt14,rt10,rt1,rt12,rt4,rt0,rt0,rt0,rt0,rt70,rt47,rt0,rt78,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt82,rt49,rt16,rt17],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt0,rt2,rt2,rt5,rt1,rt2,rt1,rt90,rt0,rt2,rt14,rt0,rt5,rt2,rt1,rt0,rt1,rt0,rt0,rt282,rt47,rt107,rt1,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt82,rt250,rt16,rt17],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt0,rt1,rt1,rt0,rt0,rt170,rt1,rt91,rt5,rt0,rt14,rt2,rt5,rt31,rt4,rt0,rt5,rt0,rt5,rt283,rt47,rt107,rt610,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt82,rt251,rt16,rt17],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt2,rt0,rt1,rt0,rt88,rt4,rt19,rt31,rt0,rt14,rt2,rt1,rt1,rt1,rt0,rt0,rt570,rt0,rt70,rt47,rt107,rt78,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt82,rt49,rt16,rt17],
quote90 11901 116584240934 3979720332 202924386 1260898 0 0 [rt0,rt0,rt0,rt2,rt1,rt20,rt1,rt4,rt2,rt10,rt2,rt20,rt10,rt12,rt2,rt0,rt4,rt0,rt12,(145058438,1826881),(96656735,2813975),rt2,rt0,(137900297,1934707),(149003879,1774944)] [(151810734,1742881),(151810734,1742881),rt2,rt2,rt2,(151810734,1742881),(101414609,2676011),(101414609,2676011),(165964839,1581198),(165964839,1581198),(101414609,2676011),rt351,rt351,rt351,rt0,rt351,rt351,rt351,rt0,rt351,(119957677,2242993),(103575887,2613341),(141306629,1883396),(137900297,1934707),(149003879,1774944)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt447,rt0,rt5,rt1,rt2,rt69,rt19,rt1,rt0,rt14,rt5,rt1,rt2,rt4,rt31,rt2,rt5,rt0,rt70,rt47,rt107,rt78,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt82,rt49,rt16,rt17],
quote90 11901 113894048353 3634328401 204394795 1252592 0 0 [rt2,rt0,rt0,rt1,rt2,rt4,rt4,rt571,rt2,rt12,rt573,rt1,rt2,rt10,rt2,rt2,rt0,rt2,rt0,rt284,rt285,rt0,(211077453,1214844),rt292,rt293] [rt54,rt54,rt54,rt54,rt54,rt54,rt96,rt96,rt158,rt158,rt96,rt36,rt36,rt36,rt0,rt36,rt36,rt36,rt0,rt36,rt36,rt604,rt605,rt292,rt293],
quote90 0 126587615283 0 202924386 1260898 0 0 [rt5,rt2,rt5,rt0,rt31,rt0,rt5,rt247,rt2,rt2,rt1,rt0,rt5,rt2,rt0,rt2,rt0,rt5,rt2,rt286,rt287,(204414429,1252481),rt606,rt294,rt295] [rt48,rt48,rt48,rt48,rt48,rt48,rt97,rt97,rt144,rt144,rt97,rt37,rt37,rt37,rt1,rt37,rt37,rt37,rt1,rt37,rt37,rt607,rt608,rt294,rt295],
quote90 11901 107854023330 4698026481 189969835 1368225 0 0 [rt10,rt4,rt4,rt2,rt0,rt0,rt0,rt20,rt2,rt1,rt4,rt2,rt4,rt2,rt2,rt0,rt10,rt20,rt4,(133578281,1999811),(88988435,3068585),(190694109,1362224),rt0,(136653590,1953486),rt2] [rt449,rt449,rt449,rt449,rt449,rt449,(85616314,3193726),(85616314,3193726),rt4,(140110956,1901407),(85616314,3193726),rt352,rt352,rt352,(183334708,1423196),rt352,rt352,rt352,(183334708,1423196),rt352,(110440788,2447753),(100459343,2703711),(138436590,1926628),(136653590,1953486),rt2],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt4,rt0,rt2,rt1,rt0,rt2,rt1,rt19,rt0,rt2,rt14,rt1,rt5,rt5,rt1,rt31,rt1,rt1,rt2,rt70,rt47,rt107,rt0,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt82,rt49,rt16,rt17],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt4,rt0,rt0,rt1,rt0,rt0,rt0,rt19,rt2,rt73,rt14,rt2,rt5,rt1,rt0,rt0,rt5,rt5,rt2,rt70,rt47,rt107,rt78,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt82,rt49,rt16,rt17]]
private theorem success : checkAll p_27_17_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17227228962376904,35807112685701228,33820539791501764,46491780360716440,29493194495506108,41638006689948024,42916831674182160,49153000714514440⟩,⟨17227226711670912,30231600855510544,29295089132852624,39291783968441480,26304041206186520,35975444137876492,36666042899126696,43329766522565888⟩,⟨17227226101407540,26243015539377148,24015398713322260,32103472144242728,22378931625321812,30324107449161060,28622496673659416,35358081754320016⟩,⟨15721364858099286,24146312991992676,24015391384070256,30222517505474336,22378924296069808,28476384812039464,28622489344407412,33791659290030664⟩,⟨14063166825751218,23522431451338680,23093825776084508,29086408652010212,21630207748075332,27718101001398484,27570481913782032,32557467773822424⟩,⟨12024835899250964,23034594273507840,21329449917863304,28390904404731272,17397641123389732,26414747574538208,26204484874620384,31495919903748384⟩,⟨7719181836222466,18670783808508280,18670978685788732,26860519997624956,13670912824267330,24987088335401996,22507703122904848,29295057756136736⟩,⟨4989944040498078,16041374306099948,17645051148352542,24894262588518040,13670908923596618,22270147190799188,22507699222234136,27665455889911516⟩,⟨12542860684,10231318779064710,15114028183072170,23123683388324944,8817216537607094,19048522773811124,19658356650388500,25920486987522912⟩,⟨12299096448,8975943536993233,15114027939307934,22140903364775088,8817216293842858,17793147531739646,19658356406624264,25152127193190040⟩,⟨12035882026,8975943273778811,15114027676093512,22140903101560664,8817216030628436,17793147268525224,19658356143409840,25152126929975616⟩,⟨9570424340,7689181435056202,8124189562539374,21133551361822728,8659351926403047,16506385429802612,16783531918518084,24364555925185072⟩,⟨9467995356,7689181332627218,8124189460110390,15813361324742252,8247002187975076,16086518470480942,16371182180090112,24210698462595976⟩]
private theorem credit : claim92 p_27_17_16_0_0 mn introIndices startCap (flat92 51175840264271072) qs92 = true := by decide +kernel
private theorem amount : price p_27_17_16_0_0 lg 51175840264271072 ≤ 94023526040764611 := by decide +kernel
theorem cert : Cert p_27_17_16_0_0 vx1 94023526040764611 := approve _ lg mn tickets _ success 51175840264271072 qs92 credit amount
theorem total : totalFee p_27_17_16_0_0 94023526040764611 ≤ 97421858857585371 := by decide +kernel
end p_27_17_16_0_0_v
namespace p_27_17_17_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,0,28049373414,0],
vx0,
![0,114458924817,0,348415397],
vx41,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,7729287,395553574,0],
![3814075801913,457606434059,99094793661,2776748007],
![37229395500008,145952396402,53871065132,0],
![0,653330722610,0,0],
![26838815956500,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx14
  | some i => match i.val with
    | 1 => ![720380497284,55813558953,13372966941,223247716]
    | 3 => ![1434391316024,71749985565,20717756821,147183512]
    | 4 => ![1076206724284,68395936109,16975603251,157266645]
    | 5 => vx14
    | 7 => ![1515229169410,101591000125,15854077797,477363124]
    | 9 => ![1515229169410,101591007174,23178658357,477363124]
    | 10 => vx14
    | 12 => ![2498980274014,117564122809,25301458937,281212858]
    | 13 => vx14
    | 15 => ![2190649109643,113894852847,22279040442,323859746]
    | 16 => ![2774900955173,126588415828,28280353877,249741094]
    | 17 => ![1886687946527,104699577335,18761261917,414090541]
    | 18 => vx14
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt0,rt0,rt2,rt2,rt2,rt2,rt81,rt1,rt0,rt92,rt1,rt5,rt2,rt1,rt2,rt2,rt5,rt4,rt273,rt274,rt600,rt249,rt122,rt123] [rt15,rt15,rt15,rt15,rt15,rt15,rt33,rt33,rt60,rt60,rt33,rt45,rt45,rt45,rt141,rt45,rt45,rt45,rt141,rt45,rt275,rt601,rt239,rt122,rt123],
quote90 11901 71749200679 6356970976 202924386 1260898 179223312 1457258 [rt0,rt1,rt1,rt4,rt0,rt20,rt4,rt276,rt1,rt2,(170792524,1527106),rt2,rt1,rt10,rt10,rt1,rt0,rt1,rt4,rt277,rt278,rt2,(212256656,1208183),rt289,rt290] [rt56,rt56,rt56,rt56,rt4,rt56,rt95,rt95,rt233,rt233,rt95,rt35,rt35,rt35,rt2,rt35,rt35,rt35,rt0,rt35,rt35,rt602,rt603,rt289,rt290],
quote90 11901 68395151855 6486015392 223363142 1145445 168075218 1557091 [rt2,rt0,rt2,rt2,rt1,rt124,rt1,rt93,rt2,rt0,rt4,rt2,rt1,rt1,rt5,rt4,rt1,rt0,rt5,rt279,rt280,(186130688,1400031),rt350,rt145,rt146] [rt18,rt18,rt18,rt18,rt18,rt18,rt34,rt34,rt61,rt61,rt34,rt46,rt46,rt46,rt142,rt46,rt46,rt46,rt142,rt46,rt281,(100831818,2692910),rt291,rt145,rt146],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt4,rt0,rt2,rt1,rt0,rt59,rt10,rt19,rt10,rt4,rt14,rt10,rt1,rt2,rt0,rt2,rt1,rt0,rt1,rt70,rt47,rt2,rt78,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt82,rt49,rt16,rt17],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt2,rt0,rt1,rt5,(233148156,1090172),rt0,rt143,rt90,rt0,rt73,rt14,rt1,rt31,rt0,rt0,rt2,rt1,rt1,rt1,rt282,rt47,rt107,rt347,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt82,rt250,rt16,rt17],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt4,rt2,rt0,rt4,rt0,rt1,rt0,rt91,rt5,rt0,rt14,rt1,rt1,rt5,rt2,rt0,rt5,rt570,rt5,rt283,rt47,rt0,rt1,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt82,rt251,rt16,rt17],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt2,rt2,rt0,rt0,rt88,rt4,rt19,rt5,rt0,rt14,rt0,rt5,rt5,rt5,rt1,rt0,rt5,rt0,rt70,rt47,rt107,rt1,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt82,rt49,rt16,rt17],
quote90 11901 117563308227 3936783879 232123404 1095960 0 0 [rt0,rt1,rt1,rt0,rt1,rt12,rt0,rt0,rt0,rt4,(184733893,1411604),rt20,rt10,rt10,rt20,rt1,rt2,rt0,rt12,(146166607,1810188),(95363627,2851471),(198348376,1298810),rt0,rt443,rt444] [rt98,rt98,rt98,rt98,rt98,rt98,rt207,rt207,rt4,rt348,rt207,rt112,rt112,rt112,rt2,rt112,rt112,rt112,rt0,rt112,(118352841,2273816),(103925398,2603206),(141583672,1879223),rt443,rt444],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt5,rt0,rt446,rt121,rt0,rt69,rt19,rt0,rt0,rt14,rt5,rt1,rt1,rt4,rt5,rt1,rt5,rt2,rt70,rt47,rt107,rt78,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt82,rt49,rt16,rt17],
quote90 11901 113894048353 3634328401 202924386 1260898 0 0 [rt1,rt1,rt2,rt1,rt0,rt10,rt2,rt2,rt10,rt10,rt2,rt0,rt4,rt10,rt2,rt4,rt0,rt0,rt0,rt284,rt285,rt2,(211077453,1214844),rt292,rt293] [rt54,rt54,rt54,rt54,rt54,rt54,rt96,rt96,rt158,rt158,rt96,rt36,rt36,rt36,rt0,rt36,rt36,rt36,rt4,rt36,rt36,rt604,rt605,rt292,rt293],
quote90 0 126587615283 0 202924386 1260898 0 0 [rt5,rt0,rt5,rt2,rt1,rt2,rt4,rt247,rt0,rt0,rt440,rt0,rt5,rt2,rt0,rt1,rt0,rt5,rt1,rt286,rt287,(204414429,1252481),rt606,rt294,rt295] [rt48,rt48,rt48,rt48,rt48,rt48,rt97,rt97,rt144,rt144,rt97,rt37,rt37,rt37,rt248,rt37,rt37,rt37,rt1,rt37,rt37,rt607,rt608,rt294,rt295],
quote90 11901 104698739509 4826991604 172121594 1516094 0 0 [rt2,rt10,rt2,rt0,rt2,rt0,rt1,rt4,rt0,rt0,(141523425,1880130),rt2,rt10,rt2,rt4,rt0,rt2,rt10,rt10,(128248259,2083767),(84151946,3253467),(184887260,1410333),rt1,(135867277,1965331),(147613020,1790831)] [rt450,rt450,rt450,rt450,rt450,rt450,(75652140,3631844),(75652140,3631844),(123804601,2169110),(123804601,2169110),(75652140,3631844),rt353,rt353,rt353,(173370534,1505747),rt353,rt353,rt353,(173370534,1505747),rt353,(104438371,2590912),(99332958,2736373),(137104085,1946700),(135867277,1965331),(147613020,1790831)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt0,rt0,rt1,rt1,rt0,rt69,rt19,rt2,rt0,rt14,rt5,rt1,rt5,rt0,rt5,rt2,rt1,rt2,rt70,rt47,rt107,rt78,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt82,rt49,rt16,rt17],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt4,rt0,rt1,rt0,rt88,rt2,rt19,rt0,rt0,rt14,rt0,rt0,rt0,rt0,rt2,rt0,rt5,rt0,rt70,rt47,rt107,rt78,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt82,rt49,rt16,rt17]]
private theorem success : checkAll p_27_17_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨14595636492129626,33175520215453944,31188947321254480,43860187890469160,26861602025258828,39006414219700744,40285239203934880,46521408244267160⟩,⟨14595634241414926,27600008385254556,26663496662596636,36660191498185488,23672448735930536,33343851667620500,34034450428870712,40698174052309888⟩,⟨14595633631147338,23611423069116936,21383806243062048,29471879673982524,19747339155061604,27692514978900848,25990904203399200,32726489284059804⟩,⟨13089779140617956,21514727274511348,21383805666588924,27590931787993012,19747338578588480,25844799094558136,25990903626926076,31160073572549328⟩,⟨11431587632609794,20890852258197552,20462246582943380,26454829458869088,18998628554934192,25086521808257360,24938902720640904,29925888580681296⟩,⟨9393262723120254,20403021097377108,18697876741732552,25759331228600540,14766067947258994,23783174398407464,23572911698489640,28864346727617632⟩,⟨5087617952435846,16039219924721624,16039414802002116,24228956113838356,11039348940480708,22355524451615384,19876139239118232,26663493872350120⟩,⟨2497587262726749,13409811930959408,14978687373869740,22262700213377544,11039346548456104,19638584815658680,19876136847093628,25033893514771008⟩,⟨5663413598,9737995336440098,12482467101121600,20492122306374376,7795941505315901,17533931178342404,17026795568437932,23288925905572344⟩,⟨5419563936,8543149733936879,12482466857271938,19509342282739096,7795941261466239,16339085575839182,17026795324588270,22520566111154040⟩,⟨5156348742,8543149470721685,12482466594056744,19509342019523904,7795940998251045,16339085312623988,17026795061373076,22520565847938848⟩,⟨1006749164,7318428828502210,7717230213399152,18501988595644068,7638075209883771,15114364670404514,15355304416533758,21732993159006412⟩,⟨642701272,7318428464454318,6836006811233643,14154434632986690,7274357026638992,14743129266266038,14110363195171366,21579135434798408⟩]
private theorem credit : claim92 p_27_17_17_0_0 mn introIndices startCap (flat92 48544247793845096) qs92 = true := by decide +kernel
private theorem amount : price p_27_17_17_0_0 lg 48544247793845096 ≤ 91391933570294223 := by decide +kernel
theorem cert : Cert p_27_17_17_0_0 vx1 91391933570294223 := approve _ lg mn tickets _ success 48544247793845096 qs92 credit amount
theorem total : totalFee p_27_17_17_0_0 91391933570294223 ≤ 94790266387114983 := by decide +kernel
end p_27_17_17_0_0_v
namespace p_27_17_1_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,114458924817,1577328583,348415397],
![0,0,623179034,0],
![0,0,25848865798,0],
vx41,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,553572857797,111660000994,0],
![7489289272632,0,0,2444625536],
![36392978937528,133946748633,54039964812,0],
![0,398878369125,0,0],
vx42] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx15
  | some i => match i.val with
    | 1 => ![720380497284,55813585964,13372967071,223247927]
    | 3 => ![1434391316025,71749985565,20717756553,147183512]
    | 4 => ![1076206724284,68395936109,16975603501,157266645]
    | 5 => vx15
    | 7 => ![1515229169410,101591203387,15854077506,477363124]
    | 9 => ![1515229169410,101591203387,23178657895,477363124]
    | 10 => vx15
    | 12 => ![2564607635344,116755066834,24967201117,285030942]
    | 13 => vx15
    | 15 => ![2190649109644,112836804258,22279040441,323859746]
    | 16 => ![2774900955173,124369615444,28280354027,249741094]
    | 17 => ![1887546878554,104668617316,18735338970,418501412]
    | 18 => vx15
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt2,rt4,rt0,rt2,rt232,rt1,rt81,rt0,rt0,rt92,rt1,rt31,rt1,rt0,rt0,rt0,(309318824,785054),rt0,rt273,rt274,rt0,(217431541,1178951),rt202,rt203] [rt15,rt15,rt15,rt15,rt15,rt15,rt33,rt33,rt60,rt60,rt33,rt45,rt45,rt45,rt141,rt45,rt45,rt45,rt141,rt45,rt275,(106699619,2536981),rt430,rt202,rt203],
quote90 11901 71749200679 6356970976 250671290 991188 179223312 1457258 [rt2,rt2,rt0,rt2,rt2,rt10,rt1,rt276,rt2,rt4,(170792524,1527106),rt12,rt0,rt2,rt4,rt0,rt0,rt1,rt2,rt277,rt278,rt2,rt1,rt431,rt432] [rt56,rt56,rt56,rt4,rt56,rt56,rt95,rt95,rt233,rt233,rt95,rt35,rt35,rt35,rt2,rt35,rt35,rt35,rt0,rt35,rt35,(111730297,2416998),(148743971,1777913),rt431,rt432],
quote90 11901 68395151855 6486015392 202924386 1260898 168075218 1557091 [rt0,rt1,rt0,rt2,rt0,rt1,rt0,rt93,rt1,rt2,rt109,rt2,rt1,rt0,rt0,rt0,rt2,rt0,rt5,rt279,rt280,rt5,rt609,rt204,rt205] [rt18,rt18,rt18,rt18,rt18,rt18,rt34,rt34,rt61,rt61,rt34,rt46,rt46,rt46,rt142,rt46,rt46,rt46,rt142,rt46,rt281,(109167178,2478129),rt434,rt204,rt205],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt0,rt2,rt2,rt0,rt1,rt4,rt20,rt19,rt20,rt20,rt14,rt4,rt1,rt2,rt1,rt1,rt0,rt2,rt1,rt70,rt47,rt0,rt2,rt28,rt25] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt4,rt8,rt8,rt8,rt27,rt8,rt8,rt111,rt74,rt28,rt25],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt0,rt0,rt2,rt5,rt2,rt2,rt143,rt90,rt0,rt73,rt14,rt2,rt5,rt2,rt4,rt2,rt0,rt5,rt1,rt282,rt47,rt1,(217205526,1180228),rt28,rt25] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt111,rt435,rt28,rt25],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt0,rt1,rt0,rt4,rt2,rt1,rt2,rt91,rt5,rt0,rt14,rt1,rt5,rt5,rt0,rt0,rt5,rt5,rt5,rt283,rt47,rt1,rt597,rt28,rt25] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt111,rt436,rt28,rt25],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt1,rt1,rt4,rt1,rt0,rt2,rt19,rt5,rt73,rt14,rt2,rt5,rt0,rt5,rt0,rt0,rt1,rt4,rt70,rt47,rt5,rt0,rt28,rt25] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt111,rt74,rt28,rt25],
quote90 11901 116754221504 3972265928 229056818 1113283 0 0 [rt0,rt0,rt2,rt0,rt0,rt4,rt2,(173383281,1505642),rt4,rt2,rt2,rt10,rt10,rt10,rt2,rt2,rt0,rt1,rt10,(145250832,1823983),(96565328,2816626),rt2,rt0,rt598,rt599] [rt206,rt206,rt206,rt206,rt206,rt206,rt437,rt437,(161856786,1628124),(165656659,1584718),rt437,rt169,rt169,rt169,(198944686,1293869),rt169,rt169,rt169,rt0,rt169,(119844235,2245172),(112486048,2398973),(149805773,1765784),rt598,rt599],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt4,rt1,rt1,rt5,rt121,rt0,rt69,rt19,rt2,rt0,rt14,rt1,rt0,rt1,rt1,rt1,rt2,rt5,rt0,rt70,rt47,rt5,rt1,rt28,rt25] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt111,rt74,rt28,rt25],
quote90 11901 112835951300 3684866649 202924386 1260898 0 0 [rt1,rt2,rt1,rt0,rt0,rt4,rt2,rt571,rt4,rt12,rt573,rt1,rt4,rt2,rt2,rt4,rt0,rt2,rt2,rt284,rt285,rt0,(223863519,1142618),rt438,rt439] [rt54,rt54,rt54,rt54,rt54,rt54,rt96,rt96,rt158,rt158,rt96,rt36,rt36,rt36,rt4,rt36,rt36,rt36,(184837301,1410747),rt36,rt36,(110950892,2435587),(147964567,1786816),rt438,rt439],
quote90 0 124368834049 0 202924386 1260898 0 0 [rt5,rt0,rt5,rt0,rt5,rt2,rt0,rt247,rt2,rt0,rt440,rt0,rt1,rt2,rt2,rt0,rt1,rt31,rt1,rt286,rt287,(273598830,910602),(230082497,1107489),rt441,rt442] [rt48,rt48,rt48,rt48,rt48,rt48,rt97,rt97,rt144,rt144,rt97,rt37,rt37,rt37,rt248,rt37,rt37,rt37,rt248,rt37,rt37,(115061381,2337550),(152075055,1739861),rt441,rt442],
quote90 11901 104667810768 4828255747 171883774 1518065 0 0 [rt10,rt2,rt2,rt4,rt0,rt0,rt2,rt4,rt2,rt2,rt12,rt4,rt10,rt0,rt12,rt1,rt4,rt4,rt4,(128177238,2085131),(84167674,3252825),rt1,rt0,(144320898,1837991),rt25] [rt451,rt451,rt451,rt451,rt451,rt451,(75684543,3630306),(75684543,3630306),(123857629,2168092),(123857629,2168092),(75684543,3630306),rt354,rt354,rt354,(173402937,1505479),rt354,rt354,rt354,(173402937,1505479),rt354,(104457891,2590447),(107750662,2511913),(145537374,1819667),(144320898,1837991),rt25],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt1,rt0,rt1,rt1,rt4,rt69,rt19,rt1,rt2,rt14,rt5,rt5,rt5,rt5,rt1,rt1,rt1,rt1,rt70,rt47,rt5,rt1,rt28,rt25] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt111,rt74,rt28,rt25],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt1,rt0,rt2,rt1,rt0,rt0,rt19,rt2,rt2,rt14,rt1,rt1,rt0,rt1,rt0,rt2,rt0,rt0,rt70,rt47,rt1,rt130,rt28,rt25] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt111,rt74,rt28,rt25]]
private theorem success : checkAll p_27_17_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨14595709612276282,33175593335600600,31189020441401132,43860261010615816,26861675145405480,39006487339847400,40285312324081544,46521481364413816⟩,⟨14595707500876962,27600081644716592,26663569922058676,36660264757647520,23672521995392568,33343924927082540,34034523688332744,40698247311771928⟩,⟨14595706823787366,23611496261756956,21383879435702080,29471952866622556,19747412347701628,27692588171540876,25990977396039232,32726562476699828⟩,⟨13089838808394940,21514786942288328,21383865334365912,27590991455769996,19747398246365460,25844858762335116,25990963294703064,31160133240326316⟩,⟨11431634439328460,20890899064916204,20462293389662036,26454876265587740,18998675361652848,25086568614976008,24938949527359560,29925935387399952⟩,⟨7804468579108875,20403067933952028,19333459970542004,25759378065175468,14766114783833916,23783221234982400,23572958535064568,28864393564192580⟩,⟨5087646169670592,16039248141956408,16039443019236844,24228984331073076,11039377157715428,22355552668850120,19876167456352960,26663522089584856⟩,⟨2364898876063330,13409838302086492,15011892434444386,22262726584504572,11039372919583132,19638611186785720,19876163218220664,25033919885898048⟩,⟨29330707070,9738019003733570,12482490768415066,20492145973667848,7795965172609373,17533954845635876,17026819235731398,23288949572865816⟩,⟨29086940400,8543173401313343,12482490524648396,19509365950115560,7795964928842703,16339109243215646,17026818991964728,22520589778530504⟩,⟨28818880514,8543173133253457,12482490256588510,19509365682055672,7795964660782817,16339108975155760,17026818723904842,22520589510470616⟩,⟨27179893312,7318455001646358,7717256386543300,18502014768788216,7638101383027919,15114390843548662,15355330589677906,21733019332150560⟩,⟨15522608700,7318443344361746,6836021691141071,14154449512894118,7274371906546420,14743144146173466,14110378075078794,21579150314705836⟩]
private theorem credit : claim92 p_27_17_1_0_0 mn introIndices startCap (flat92 48544327355742048) qs92 = true := by decide +kernel
private theorem amount : price p_27_17_1_0_0 lg 48544327355742048 ≤ 93377328381998930 := by decide +kernel
theorem cert : Cert p_27_17_1_0_0 vx1 93377328381998930 := approve _ lg mn tickets _ success 48544327355742048 qs92 credit amount
theorem total : totalFee p_27_17_1_0_0 93377328381998930 ≤ 96775661198819690 := by decide +kernel
end p_27_17_1_0_0_v
namespace p_27_1_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,114458924817,1201792707,0],
vx0,
vx31,
![2590319191608,0,26847580708,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,629869656312,124031612054,0],
![11103615158175,0,0,2149559504],
![5480082863733,461434751925,51942239433,0],
![29662337954534,0,0,0],
![26360447061981,165592874120,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx16
  | some i => match i.val with
    | 1 => ![720380497282,55813600653,13372966602,223247959]
    | 3 => ![1434391316023,69078160550,20717756406,154519344]
    | 4 => ![1076206724282,68395936109,16975603554,157266645]
    | 5 => vx16
    | 7 => ![1515229169410,101591266259,15854077506,477363124]
    | 9 => ![1515229169410,101591266259,23178657976,477363124]
    | 10 => vx16
    | 12 => ![2496660584171,117507344761,25277971086,288665104]
    | 13 => vx16
    | 15 => ![2190649109642,113102928454,22279040883,335893184]
    | 16 => ![2774900955171,124369615444,28280353526,249741094]
    | 17 => ![2155951299850,107598960223,20551807850,394912224]
    | 18 => vx16
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt0,rt4,rt1,rt1,rt0,rt1,rt81,rt0,rt0,rt92,rt2,rt31,rt2,rt2,rt1,rt0,rt1,rt0,rt273,rt274,rt5,(228078054,1118811),rt611,rt612] [rt15,rt15,rt15,rt15,rt15,rt15,rt33,rt33,rt60,rt60,rt33,rt45,rt45,rt45,rt141,rt45,rt45,rt45,rt141,rt45,rt275,rt10,(150750185,1754995),rt611,rt612],
quote90 11901 69077374201 6459767419 202924386 1260898 170456489 1529890 [rt2,rt1,rt2,rt2,rt1,rt10,rt0,rt276,rt1,rt4,rt4,rt4,rt0,rt4,rt10,rt4,rt1,rt0,rt4,rt277,rt278,rt2,rt1,rt613,rt614] [rt56,rt56,rt56,rt56,rt4,rt56,rt95,rt95,rt2,rt233,rt95,rt35,rt35,rt35,rt433,rt35,rt35,rt35,rt4,rt35,rt35,(120203987,2238263),(155780863,1697530),rt613,rt614],
quote90 11901 68395151855 6486015392 223363142 1145445 168075218 1557091 [rt4,rt1,rt0,rt0,rt0,rt124,rt0,rt93,rt2,rt2,rt109,rt1,rt5,rt0,rt0,rt2,rt4,rt5,rt5,rt279,rt280,rt1,rt1,rt615,rt616] [rt18,rt18,rt18,rt18,rt18,rt18,rt34,rt34,rt61,rt61,rt34,rt46,rt46,rt46,rt142,rt46,rt46,rt46,rt142,rt46,rt281,rt297,(153217745,1726808),rt615,rt616],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt0,rt2,rt0,rt2,rt1,rt10,rt10,rt19,rt2,rt12,rt14,rt10,rt0,rt4,rt2,rt1,rt1,rt0,rt1,rt70,rt47,rt0,rt0,rt44,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt2,rt8,rt8,rt171,rt94,rt44,rt38],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt0,rt2,rt0,rt5,rt4,rt2,rt143,rt90,rt0,rt2,rt14,rt1,rt5,rt1,rt0,rt4,rt4,rt1,rt0,rt282,rt47,rt5,(227852040,1120088),rt44,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt171,(150600799,1756702),rt44,rt38],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt0,rt0,rt1,rt0,rt0,rt170,rt0,rt91,rt0,rt2,rt14,rt0,rt31,rt31,rt1,rt0,rt1,rt1,rt5,rt283,rt47,(285439083,868986),(235442279,1077213),rt44,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt171,(155617635,1699394),rt44,rt38],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt0,rt0,rt0,rt0,rt0,rt0,rt19,rt5,rt0,rt14,rt0,rt5,rt0,rt5,rt2,rt2,rt5,rt5,rt70,rt47,rt1,rt0,rt44,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt171,rt94,rt44,rt38],
quote90 11901 117506455048 3939277143 202924386 1260898 0 0 [rt1,rt2,rt2,rt2,rt0,rt20,rt0,(175541406,1487762),rt1,rt4,(184570178,1412960),rt20,rt59,rt4,rt4,rt2,rt0,rt2,rt10,(146102257,1811158),(95321149,2852703),rt4,(237617733,1064924),(153171130,1727341),(158476907,1666733)] [rt575,rt575,rt575,rt575,rt575,(150299672,1760142),(98663023,2755799),(98663023,2755799),rt2,(161461873,1632635),(98663023,2755799),rt355,rt355,rt355,rt0,rt355,rt355,rt355,rt0,rt355,(118300122,2274828),(121108884,2220884),(157055521,1682969),(153171130,1727341),(158476907,1666733)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt5,rt2,rt5,rt121,rt4,rt69,rt19,rt2,rt2,rt14,rt5,rt1,rt2,rt2,rt5,rt2,rt5,rt0,rt70,rt47,rt5,rt137,rt44,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt171,rt94,rt44,rt38],
quote90 11901 113102075423 3672155673 170456489 1529890 0 0 [rt0,rt4,rt1,rt1,rt1,rt2,rt2,rt571,rt2,rt4,rt573,rt0,rt0,rt4,rt0,rt4,rt0,rt1,rt2,rt284,rt285,rt4,(234510033,1082479),rt617,rt618] [rt54,rt54,rt54,rt54,rt54,rt54,rt96,rt96,rt158,rt158,rt96,rt36,rt36,rt36,rt2,rt36,rt36,rt36,rt2,rt36,rt36,(119424583,2253232),(155001459,1706433),rt617,rt618],
quote90 0 124368834049 0 202924386 1260898 0 0 [rt1,rt0,rt5,rt0,rt31,rt1,rt0,rt247,rt2,rt0,rt440,rt0,rt31,rt4,rt1,rt5,rt0,rt1,rt2,rt286,rt287,rt1,(240729010,1047349),rt619,rt620] [rt48,rt48,rt48,rt48,rt48,rt48,rt97,rt97,rt144,rt144,rt97,rt37,rt37,rt37,rt248,rt37,rt37,rt37,rt248,rt37,rt37,(123535071,2174287),(159111947,1659479),rt619,rt620],
quote90 11901 107598129912 4708485549 188548622 1379999 0 0 [rt10,rt20,rt4,rt4,rt0,rt0,rt2,rt10,rt0,rt0,rt20,rt1,rt20,rt1,rt20,rt2,rt10,rt20,rt20,(133153864,2006204),(89082426,3065328),rt5,(232720154,1092589),(152156843,1738927),(157782998,1674659)] [rt452,rt452,rt452,rt452,rt452,rt452,(85809955,3185826),(85809955,3185826),rt4,rt4,(85809955,3185826),rt356,rt356,rt356,(183528349,1421591),rt356,rt356,rt356,(183528349,1421591),rt356,(110557437,2444971),(117319790,2293656),(153818423,1719947),(152156843,1738927),(157782998,1674659)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt0,rt2,rt5,rt0,rt0,rt69,rt19,rt1,rt0,rt14,rt1,rt1,rt5,rt5,rt5,rt0,rt1,rt1,rt70,rt47,rt1,rt137,rt44,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt171,rt94,rt44,rt38],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt0,rt2,rt0,rt2,rt2,rt2,rt19,rt0,rt0,rt14,rt2,rt5,rt0,rt0,rt1,rt2,rt5,rt1,rt70,rt47,rt1,rt137,rt44,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt171,rt94,rt44,rt38]]
private theorem success : checkAll p_27_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17227279370804314,35807163094128632,33820590199929168,46491830769143840,29493244903933512,41638057098375424,42916882082609568,49153051122941840⟩,⟨17227278535984010,30231652679823636,29295140957165720,39291835792754576,26304093030499616,35975495962189584,36666094723439792,43329818346878976⟩,⟨17227277844736590,26243067282706188,24015450456651300,32103523887571776,22378983368650852,30324159192490100,28622548416988452,35358133497649056⟩,⟨15721405839715128,24146353973608516,24015432365686096,30222558487090184,22378965277685648,28476425793655300,28622530326023248,33791700271646504⟩,⟨14063197466330968,23522462091918464,23093856416664296,29086439292590004,21630238388655116,27718131641978268,27570512554361816,32557498414402212⟩,⟨10436031317567930,23034630672411172,21965022709001168,28390940803634604,17397677522293054,26414783973441528,26204521273523704,31495956302651696⟩,⟨7719203428046657,18670805400332432,18671000277612928,26860541589449164,13670934416091524,24987109927226196,22507724714729044,29295079347960932⟩,⟨5136697625745887,16041390860114792,17608383444559192,24894279142532928,13670925477611496,22270163744814068,22507715776249016,27665472443926396⟩,⟨27062227616,10231333298431642,15114042702439102,23123697907691876,8817231056974025,19048537293178056,19658371169755432,25920501506889844⟩,⟨26781242560,8975958019139345,15114042421454046,22140917846921200,8817230775988969,17793162013885758,19658370888770376,25152141675336152⟩,⟨26529365486,8975957767262271,15114042169576972,22140917595044128,8817230524111895,17793161762008684,19658370636893304,25152141423459080⟩,⟨23468157684,7689195332789546,8124203460272718,21133565259556072,8659365824136391,16506399327535956,16783545816251428,24364569822918416⟩,⟨23366576968,7689195231208830,8124203358692002,15813375223323864,8247016086556688,16086532369062554,16371196078671724,24210712361177588⟩]
private theorem credit : claim92 p_27_1_0_0_0 mn introIndices startCap (flat92 51175899706198184) qs92 = true := by decide +kernel
private theorem amount : price p_27_1_0_0_0 lg 51175899706198184 ≤ 97390581059580922 := by decide +kernel
theorem cert : Cert p_27_1_0_0_0 vx1 97390581059580922 := approve _ lg mn tickets _ success 51175899706198184 qs92 credit amount
theorem total : totalFee p_27_1_0_0_0 97390581059580922 ≤ 100788913876401682 := by decide +kernel
end p_27_1_0_0_0_v
namespace p_27_1_1_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,0,1643790047,0],
vx0,
![0,114458924817,0,348415397],
![2590319191608,0,26405583368,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,7729287,124031612054,0],
![11103615158175,629861927026,0,2149559504],
![35142420818266,125045720342,51942239433,0],
![0,336389031584,0,0],
![26360447061980,165592874120,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx17
  | some i => match i.val with
    | 1 => ![720380497284,55813600652,13372966602,223247959]
    | 3 => ![1434391316024,71749985565,20717756365,147183512]
    | 4 => ![1076206724284,68395936109,16975603554,157266645]
    | 5 => vx17
    | 7 => ![1515229169410,101591266257,15854077506,477363124]
    | 9 => ![1515229169410,101591266257,23178657976,477363124]
    | 10 => vx17
    | 12 => ![2495436521173,118163975646,25265578610,281623524]
    | 13 => vx17
    | 15 => ![2190649109643,113102928453,22279040883,335893184]
    | 16 => ![2774900955173,124369615444,28280353603,249741094]
    | 17 => ![1889195888218,104609258503,18685573230,426970904]
    | 18 => vx17
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt1,rt0,rt0,rt0,rt2,rt0,rt81,rt1,rt0,rt92,rt2,rt31,rt1,rt4,rt0,rt1,rt1,rt1,rt273,rt274,rt1,(228078054,1118811),rt611,rt612] [rt15,rt15,rt15,rt15,rt15,rt15,rt33,rt33,rt60,rt60,rt33,rt45,rt45,rt45,rt141,rt45,rt45,rt45,rt141,rt45,rt275,rt10,(150750185,1754995),rt611,rt612],
quote90 11901 71749200679 6356970976 256740109 969857 179223312 1457258 [rt2,rt0,rt0,rt0,rt1,rt10,rt4,rt4,rt1,rt4,rt4,rt10,rt0,rt10,rt10,rt4,rt4,rt0,rt4,rt277,rt278,rt2,(235689235,1075818),rt613,rt614] [rt56,rt56,rt56,rt56,rt56,rt56,rt95,rt95,rt4,rt233,rt95,rt35,rt35,rt35,rt433,rt35,rt35,rt35,rt2,rt35,rt35,(120203987,2238263),(155780863,1697530),rt613,rt614],
quote90 11901 68395151855 6486015392 223363142 1145445 168075218 1557091 [rt2,rt2,rt0,rt0,rt1,rt1,rt1,rt93,rt0,rt0,rt4,rt0,rt0,rt2,rt1,rt0,rt4,rt2,rt5,rt279,rt280,rt5,(231811356,1097723),rt615,rt616] [rt18,rt18,rt18,rt18,rt18,rt18,rt34,rt34,rt61,rt61,rt34,rt46,rt46,rt46,rt142,rt46,rt46,rt46,rt142,rt46,rt281,rt297,(153217745,1726808),rt615,rt616],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt1,rt1,rt1,rt2,rt2,rt10,rt12,rt19,rt10,rt2,rt14,rt12,rt0,rt2,rt2,rt0,rt1,rt0,rt0,rt70,rt47,rt1,rt2,rt44,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt171,rt94,rt44,rt38],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt0,rt0,rt1,rt1,rt0,rt0,rt1,rt90,rt0,rt2,rt14,rt2,rt1,rt2,rt1,rt0,rt1,rt5,rt0,rt282,rt47,rt1,rt1,rt44,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt171,(150600799,1756702),rt44,rt38],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt1,rt0,rt1,rt4,rt4,rt1,rt1,rt91,rt5,rt2,rt14,rt4,rt5,rt1,rt2,rt0,rt5,rt1,rt1,rt283,rt47,rt1,(235442279,1077213),rt44,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt171,(155617635,1699394),rt44,rt38],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt2,rt2,rt2,rt0,rt0,rt0,rt19,rt5,rt2,rt14,rt1,rt5,rt31,rt5,rt2,rt0,rt1,rt2,rt70,rt47,(272674603,913851),rt1,rt44,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt171,rt94,rt44,rt38],
quote90 11901 118163107920 3910479996 231794229 1097820 0 0 [rt2,rt0,rt0,rt0,rt0,rt2,rt2,rt4,rt0,rt12,(184483800,1413676),rt4,rt59,rt10,rt10,rt2,rt1,rt4,rt10,(146068306,1811669),(95298737,2853353),rt0,rt1,(153167486,1727383),(158474414,1666761)] [rt453,rt453,rt453,rt453,rt453,rt453,(98616849,2757138),(98616849,2757138),rt2,rt2,(98616849,2757138),rt357,rt357,rt357,(196335243,1315488),rt357,rt357,rt357,rt0,rt357,(118272307,2275362),(121359998,2216061),(157047033,1683066),(153167486,1727383),(158474414,1666761)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt5,rt0,rt5,rt121,rt0,rt69,rt19,rt0,rt73,rt14,rt31,rt5,rt1,rt1,rt5,rt1,rt570,rt1,rt70,rt47,rt5,rt1,rt44,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt171,rt94,rt44,rt38],
quote90 11901 113102075423 3672155673 202924386 1260898 0 0 [rt0,rt4,rt2,rt0,rt0,rt12,rt4,rt4,rt12,rt4,rt4,rt0,rt0,rt4,rt0,rt10,rt0,rt2,rt1,rt284,rt285,rt2,(234510033,1082479),rt617,rt618] [rt54,rt54,rt54,rt54,rt54,rt54,rt96,rt96,rt158,rt158,rt96,rt36,rt36,rt36,rt0,rt36,rt36,rt36,rt2,rt36,rt36,(119424583,2253232),(155001459,1706433),rt617,rt618],
quote90 0 124368834049 0 259452716 960323 0 0 [rt1,rt0,rt1,rt0,rt1,rt4,rt0,rt247,rt2,rt2,rt440,rt0,rt31,rt4,rt4,rt1,rt0,rt5,rt0,rt286,rt287,rt5,(240729010,1047349),rt619,rt620] [rt48,rt48,rt48,rt48,rt48,rt48,rt97,rt97,rt144,rt144,rt97,rt37,rt37,rt37,rt1,rt37,rt37,rt37,rt1,rt37,rt37,(123535071,2174287),(159111947,1659479),rt619,rt620],
quote90 11901 104608433775 4830682648 171427207 1521847 0 0 [rt10,rt12,rt2,rt4,rt2,rt0,rt1,rt4,rt1,rt1,rt4,rt1,rt12,rt0,rt4,rt0,rt4,rt2,rt20,(128040894,2087749),(84197869,3251593),rt1,(230786232,1103513),(151362715,1747998),(157239708,1680865)] [rt454,rt454,rt454,rt454,rt454,rt454,(75746751,3627354),(75746751,3627354),(123959432,2166137),(123959432,2166137),(75746751,3627354),rt358,rt358,rt358,(173465145,1504963),rt358,rt358,rt358,(173465145,1504963),rt358,(104495365,2589553),(116176485,2315614),(152540180,1734548),(151362715,1747998),(157239708,1680865)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt0,rt0,rt1,rt2,rt0,rt69,rt19,rt0,rt0,rt14,rt5,rt5,rt5,rt5,rt5,rt0,rt5,rt0,rt70,rt47,rt1,rt137,rt44,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt171,rt94,rt44,rt38],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt0,rt0,rt0,rt0,rt88,rt0,rt19,rt1,rt2,rt14,rt0,rt5,rt1,rt2,rt0,rt0,rt1,rt0,rt70,rt47,rt1,rt137,rt44,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt171,rt94,rt44,rt38]]
private theorem success : checkAll p_27_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨14595735505640996,33175619228965320,31189046334765856,43860286903980536,26861701038770204,39006513233212120,40285338217446256,46521507257778536⟩,⟨14595733491985200,27600107635824836,26663595913166912,36660290748755760,23672547986500808,33343950918190780,34034549679440992,40698273302880176⟩,⟨14595732800729344,23611522238698944,21383905412644056,29471978843564532,19747438324643612,27692614148482856,25991003372981212,32726588453641812⟩,⟨13089860795839724,21514808929733116,21383887321810692,27591013443214776,19747420233810248,25844880749779900,25990985282147848,31160155227771100⟩,⟨11431652422582944,20890917048170832,20462311372916664,26454894248842368,18998693344907472,25086586598230644,24938967510614192,29925953370654580⟩,⟨7804486273829538,20403085628672656,19333477665262620,25759395759896100,14766132478554556,23783238929703036,23572976229785200,28864411258913212⟩,⟨5087658384489597,16039260356775432,16039455234055848,24228996545892080,11039389372534436,22355564883669128,19876179671171968,26663534304403864⟩,⟨2486306797088467,13409847843075528,14981552380424384,22262736125493596,11039382460572156,19638620727774744,19876172759209688,25033929426887072⟩,⟨38247717024,9738027920743524,12482499685425020,20492154890677804,7795974089619327,17533963762645830,17026828152741352,23288958489875768⟩,⟨37966730752,8543182281103695,12482499404438748,19509374829905912,7795973808633055,16339118123005998,17026827871755080,22520598658320856⟩,⟨37712365214,8543182026738157,12482499150073210,19509374575540376,7795973554267517,16339117868640460,17026827617389542,22520598403955320⟩,⟨35046038596,7318462867791642,7717264252688584,18502022634933500,7638109249173203,15114398709693946,15355338455823190,21733027198295844⟩,⟨19895696784,7318447717449830,6836026064229155,14154453885982202,7274376279634504,14743148519261550,14110382448166878,21579154687793920⟩]
private theorem credit : claim92 p_27_1_1_0_0 mn introIndices startCap (flat92 48544355840870408) qs92 = true := by decide +kernel
private theorem amount : price p_27_1_1_0_0 lg 48544355840870408 ≤ 94759037194265281 := by decide +kernel
theorem cert : Cert p_27_1_1_0_0 vx1 94759037194265281 := approve _ lg mn tickets _ success 48544355840870408 qs92 credit amount
theorem total : totalFee p_27_1_1_0_0 94759037194265281 ≤ 98157370011086041 := by decide +kernel
end p_27_1_1_0_0_v
namespace p_27_24_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,0,1330968525,0],
vx0,
vx0,
![1649557094419,90339794749,24246889180,429657346],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,599319895763,126503104350,2068317555],
![9349381151942,0,0,0],
![5952797937145,112318840734,41668377167,0],
![29520851218264,569377675927,0,0],
vx40] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx18
  | some i => match i.val with
    | 1 => ![720380497282,55813587536,13372966602,223247959]
    | 3 => ![1394480306774,71235009489,21491345540,148597411]
    | 4 => ![1076206724282,68395936109,16975603500,157266645]
    | 5 => vx18
    | 7 => ![1515229174971,101591000125,15854077506,477364264]
    | 9 => ![1515229183633,101591041979,23178657878,477364264]
    | 10 => vx18
    | 12 => ![2488486416171,117306941308,25195211172,314918824]
    | 13 => vx18
    | 15 => ![2194689435122,112555201754,22220602396,358396164]
    | 16 => ![2761054264171,124303531638,28604459696,250903664]
    | 17 => ![2182496238291,110261476235,21967974786,379382204]
    | 18 => vx18
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt4,rt4,rt0,rt1,rt1,rt232,rt1,rt81,rt0,rt2,rt92,rt0,rt5,rt0,rt2,rt2,rt2,rt1,rt0,rt298,rt299,rt5,rt1,rt202,rt203] [rt15,rt15,rt15,rt15,rt15,rt15,rt33,rt33,rt60,rt60,rt33,rt50,rt50,rt50,rt147,rt50,rt50,rt50,rt147,rt50,rt300,rt10,rt430,rt202,rt203],
quote90 11901 71234212202 6376784757 250671290 991188 177533527 1471257 [rt1,rt1,rt1,rt2,rt0,rt20,rt2,(167989940,1558065),rt1,rt0,rt4,rt4,rt0,rt4,rt10,rt0,rt0,rt1,rt4,(136351773,1958033),(73789208,3727197),rt2,rt2,(145434212,1821221),(153626386,1722140)] [rt234,rt234,rt234,rt234,rt234,rt4,rt455,rt455,rt2,rt2,rt455,rt172,rt172,rt172,(152021136,1740477),rt172,rt172,rt172,rt2,rt172,(111104943,2431913),(120205370,2238236),(149273827,1771860),(145434212,1821221),(153626386,1722140)],
quote90 11901 68395151855 6486015392 223363142 1145445 168075218 1557091 [rt0,rt1,rt1,rt0,rt0,rt124,rt0,rt93,rt0,rt0,rt109,rt2,rt2,rt1,rt0,rt0,rt1,rt0,rt5,rt301,rt302,rt5,rt609,rt204,rt205] [rt18,rt18,rt18,rt18,rt18,rt18,rt34,rt34,rt61,rt61,rt34,rt51,rt51,rt51,rt148,rt51,rt51,rt51,rt148,rt51,rt303,rt297,rt434,rt204,rt205],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt1,rt1,rt2,rt1,rt4,rt4,rt10,rt19,rt20,rt59,rt14,rt2,rt0,rt59,rt2,rt0,rt0,rt2,rt0,rt71,rt52,rt0,rt2,rt28,rt25] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt62,rt74,rt28,rt25],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt1,rt2,rt0,rt1,rt0,rt574,rt1,rt90,rt1,rt2,rt14,rt1,rt1,rt0,rt2,rt0,rt2,rt1,rt0,rt304,rt52,rt1,(217205526,1180228),rt28,rt25] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt62,rt435,rt28,rt25],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt0,rt0,rt2,rt4,rt1,rt170,rt2,rt91,rt5,rt0,rt14,rt0,rt5,rt1,rt1,rt4,rt1,rt0,rt5,rt305,rt52,(277730871,896079),rt597,rt28,rt25] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt62,rt436,rt28,rt25],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt1,rt1,rt4,rt1,rt2,rt0,rt19,rt1,rt2,rt14,rt0,rt5,rt5,rt5,rt0,rt2,rt0,rt0,rt71,rt52,rt5,rt130,rt28,rt25] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt62,rt74,rt28,rt25],
quote90 11901 117306131240 3948062233 231148657 1101466 0 0 [rt0,rt0,rt0,rt4,rt2,rt12,rt0,(174966686,1492523),rt1,rt4,(183993323,1417739),rt59,rt2,rt4,rt4,rt0,rt0,rt1,rt10,(139104242,1916571),(77945185,3523040),rt2,rt1,(146109888,1811043),(154088639,1716860)] [rt456,rt456,rt456,rt456,rt456,rt456,(98354662,2764740),(98354662,2764740),rt4,(160957241,1638400),(98354662,2764740),rt359,rt359,rt359,(160583313,1642671),rt359,rt359,rt359,rt4,rt359,(117362626,2292833),(120172574,2238866),(149961944,1764000),(146109888,1811043),(154088639,1716860)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt1,rt4,rt5,rt121,rt2,rt69,rt19,rt0,rt0,rt14,rt5,rt1,rt4,rt2,rt5,rt2,rt1,rt1,rt71,rt52,rt5,rt1,rt28,rt25] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt62,rt74,rt28,rt25],
quote90 11901 112554365335 3698316135 202924386 1260898 0 0 [rt2,rt0,rt1,rt1,rt0,rt4,rt12,(154309677,1714335),rt12,rt2,(163259584,1612100),rt1,rt1,rt12,rt1,rt2,rt0,rt2,rt0,(130954628,2039332),(72565468,3794019),rt1,(223802961,1142960),rt621,rt25] [rt208,rt208,rt208,rt208,rt208,rt208,rt457,rt457,(142819380,1860609),(142819380,1860609),rt457,rt173,rt173,rt173,rt4,rt173,rt173,rt173,rt2,rt173,(109262349,2475859),(118622062,2268645),(147924541,1787273),rt621,rt25],
quote90 0 124302665867 0 250671290 991188 0 0 [rt1,rt0,rt31,rt2,rt5,rt1,rt0,rt622,rt4,rt0,(203228880,1259178),rt1,rt1,rt0,rt0,rt0,rt0,(326084257,726128),rt0,(148444649,1781332),(82936173,3303066),rt5,rt1,(146921319,1798820),(154643767,1710519)] [rt0,rt0,rt0,rt0,rt0,rt0,rt209,rt209,rt306,rt306,rt209,rt113,rt113,rt113,rt458,rt113,rt113,rt113,rt458,rt113,(124877593,2148503),(122455560,2195020),(152297046,1737326),(146921319,1798820),(154643767,1710519)],
quote90 11901 110260672653 4599660108 201540983 1272360 0 0 [rt2,rt2,rt12,rt1,rt0,rt0,rt2,rt12,rt0,rt0,rt12,rt1,rt4,rt2,rt10,rt2,rt4,rt2,rt4,(130262499,2049757),(72342201,3806210),rt0,(223541171,1144439),(145198959,1824764),rt25] [rt459,rt459,rt459,rt459,rt459,rt459,(86811348,3144972),(86811348,3144972),rt4,(142066627,1871948),(86811348,3144972),rt360,rt360,rt360,(149040000,1774531),rt360,rt360,rt360,(149040000,1774531),rt360,(108926173,2483877),(117873625,2283019),(147751508,1789249),(145198959,1824764),rt25],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt4,rt2,rt0,rt1,rt1,rt0,rt1,rt19,rt2,rt2,rt14,rt1,rt5,rt0,rt5,rt5,rt0,rt2,rt0,rt71,rt52,rt5,rt130,rt28,rt25] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt62,rt74,rt28,rt25],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt2,rt1,rt0,rt2,rt88,rt1,rt19,rt1,rt2,rt14,rt2,rt1,rt0,rt0,rt0,rt0,rt1,rt0,rt71,rt52,rt0,rt1,rt28,rt25] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt62,rt74,rt28,rt25]]
private theorem success : checkAll p_27_24_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨19400517251035848,37980400974360168,35993828080160708,48665068649375384,31666482784165052,43811294978606968,45090119962841104,51326289003173392⟩,⟨19400515051038372,32404889194878004,31468377472220084,41465072307808944,28477329545553980,38148732477243952,38839331238494160,45503054861933344⟩,⟨19400514374224504,28416303812194092,26188686986139212,34276760417059692,24552219898138768,32497395721978008,30795784946476372,37531370027136968⟩,⟨17894657825355658,26319605959249040,26188684351326620,32395810472730708,24552217263326176,30649677779295828,30795782311663780,35964952257287032⟩,⟨16236464565535194,25695729191122832,25267123515868656,31259706391794364,23803505487859480,29891398741182636,29743779653566192,34730765513606580⟩,⟨12609299438210470,25207898793053652,24138290829643640,30564208924277088,19570945642935524,28588052094084016,28377789394166200,33669224423294200⟩,⟨9892491175225998,20844093147511324,20844288024792256,29033829336628484,15844222163270822,27160397674405664,24681012461908372,31468367095140264⟩,⟨7336529015127462,18214685026019400,19775043304594952,27067573308437856,15844219643516398,24443457910719096,24681009942153944,29838766609831332⟩,⟨9303406648,10638729660241200,17287340054707748,25296995259960456,12376598091153370,19401438650252988,21831668522024076,28093798859158500⟩,⟨6935161796,9333362831035054,17287337686462896,24314213111930000,12376595722908518,18539492655124748,21831666153779224,27325436940345004⟩,⟨6800602118,9333362696475376,17287337551903218,24314212977370320,12376595588348840,18539492520565072,21831666019219544,27325436805785328⟩,⟨5357445552,7995362680833482,9188046254967340,23306862259933504,9502779897697400,17655998859853030,18690820795219188,26537866823295908⟩,⟨5251280124,7995362574668054,9188046148801912,17183403472189842,9050266718186646,17195968459448576,18238307615708436,26384009356970364⟩]
private theorem credit : claim92 p_27_24_0_0_0 mn introIndices startCap (flat92 53349135055478336) qs92 = true := by decide +kernel
private theorem amount : price p_27_24_0_0_0 lg 53349135055478336 ≤ 96444419587949314 := by decide +kernel
theorem cert : Cert p_27_24_0_0_0 vx1 96444419587949314 := approve _ lg mn tickets _ success 53349135055478336 qs92 credit amount
theorem total : totalFee p_27_24_0_0_0 96444419587949314 ≤ 99880692064831774 := by decide +kernel
end p_27_24_0_0_0_v
namespace p_27_24_16_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,0,1201792707,0],
vx43,
![0,0,24376064998,0],
![1649557094419,90339794749,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,458550468054,2299403240,0],
![4004878943552,0,86331966205,3130174236],
![37979354455558,169135221761,67201558633,0],
vx33,
vx44] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx19
  | some i => match i.val with
    | 1 => ![720380497283,55813563436,13372966939,223247818]
    | 3 => ![1380316412283,70235145495,21765885444,151342692]
    | 4 => ![1076206724283,68395936109,16975603249,157266645]
    | 5 => vx19
    | 7 => ![1515229174971,101591102564,15854077795,477364123]
    | 9 => ![1515229174971,101591102564,23178658355,477364123]
    | 10 => vx19
    | 12 => ![2498980274014,117564105400,25301458935,281212858]
    | 13 => vx19
    | 15 => ![2175829926927,112406921365,22493381315,326119830]
    | 16 => ![2697980895172,126469919093,30080823195,258197426]
    | 17 => ![2175258069067,110376714511,22338372020,326207078]
    | 18 => vx19
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt1,rt1,rt2,rt1,rt4,rt0,rt81,rt0,rt4,rt92,rt0,(265817203,937953),rt0,rt4,rt2,rt0,rt1,rt2,rt298,rt299,(161820237,1628542),rt249,rt122,rt123] [rt15,rt15,rt15,rt15,rt15,rt15,rt33,rt33,rt60,rt60,rt33,rt50,rt50,rt50,rt147,rt50,rt50,rt50,rt147,rt50,rt300,(89173292,3062180),rt239,rt122,rt123],
quote90 11901 70234359828 6415253298 250671290 991188 174252802 1498438 [rt2,rt0,rt0,rt0,rt0,rt12,rt1,rt2,rt0,rt10,(166976371,1569643),rt2,rt5,rt10,rt20,rt0,rt4,rt2,rt2,(137103937,1946702),(73529851,3741359),rt0,(213342800,1202047),rt623,rt624] [rt210,rt210,rt210,rt210,rt210,rt210,rt460,rt460,rt625,rt625,rt460,rt149,rt149,rt149,rt2,rt149,rt149,rt149,(151486806,1746581),rt149,rt149,(94982358,2862527),(141010823,1887852),rt623,rt624],
quote90 11901 68395151855 6486015392 202924386 1260898 168075218 1557091 [rt0,rt0,rt2,rt4,rt1,rt124,rt2,rt93,rt0,rt0,rt109,rt0,rt0,rt2,rt1,rt4,rt2,rt0,rt5,rt301,rt302,(169643001,1539182),rt350,rt145,rt146] [rt18,rt18,rt18,rt18,rt18,rt18,rt34,rt34,rt61,rt61,rt34,rt51,rt51,rt51,rt148,rt51,rt51,rt51,rt148,rt51,rt303,(91701343,2974594),rt291,rt145,rt146],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt2,rt1,rt1,rt4,rt1,rt12,rt4,rt19,rt12,rt12,rt14,rt4,rt0,rt4,rt0,rt0,rt2,rt0,rt0,rt71,rt52,rt174,rt78,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt138,rt49,rt16,rt17],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt0,rt0,rt0,rt1,rt2,rt2,rt143,rt90,rt1,rt73,rt14,rt4,rt252,rt0,rt0,rt0,rt0,rt211,rt0,rt304,rt52,rt174,rt347,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt138,rt250,rt16,rt17],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt2,rt2,rt4,rt0,rt0,rt1,rt1,rt91,rt5,rt0,rt14,rt0,rt1,rt0,rt2,rt0,rt1,rt4,rt5,rt305,rt52,rt174,rt1,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt138,rt251,rt16,rt17],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt0,rt1,rt1,rt0,rt0,rt2,rt19,rt1,rt73,rt14,rt1,rt5,rt1,rt5,rt1,rt0,rt2,rt0,rt71,rt52,rt174,rt78,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt138,rt49,rt16,rt17],
quote90 11901 117563308227 3936783879 232123404 1095960 0 0 [rt2,rt0,rt1,rt2,rt0,rt2,rt0,rt2,rt4,rt10,rt0,rt2,rt10,rt10,rt4,rt0,rt0,rt1,rt10,(139395331,1912186),(78137338,3513922),rt0,rt2,rt443,rt444] [rt98,rt98,rt98,rt98,rt98,rt98,rt207,rt207,rt348,rt348,rt207,rt361,rt361,rt361,(160979189,1638149),rt361,rt361,rt361,(160979189,1638149),rt361,(117651953,2287277),(95555207,2845916),(141583672,1879223),rt443,rt444],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt447,rt2,rt446,rt121,rt0,rt1,rt19,rt0,rt0,rt14,rt31,rt5,rt2,rt0,rt1,rt0,rt211,rt0,rt71,rt52,rt174,rt78,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt138,rt49,rt16,rt17],
quote90 11901 112406071710 3705399134 206361226 1241484 0 0 [rt4,rt2,rt0,rt2,rt1,rt10,rt12,rt4,rt12,rt12,rt4,rt0,rt0,rt20,rt0,rt2,rt0,rt2,rt0,(131701969,2028074),(72220134,3812875),(174756297,1494266),(211299568,1213589),rt626,(148201904,1784105)] [rt212,rt212,rt212,rt212,rt212,rt212,rt461,rt461,(141655076,1878147),(141655076,1878147),rt461,rt175,rt175,rt175,(148788517,1777404),rt175,rt175,rt175,rt2,rt175,(108742376,2488261),(93631866,2907710),(139660331,1908195),rt626,(148201904,1784105)],
quote90 0 126469135488 0 202924386 1260898 0 0 [rt5,rt2,rt5,rt0,rt1,rt1,rt1,rt1,rt1,rt2,(198777678,1295253),rt2,rt1,rt0,rt0,rt0,rt0,rt1,rt0,(152489481,1735127),(81781234,3350184),rt0,rt1,(138282486,1928950),(149265348,1771957)] [rt462,rt462,rt462,rt462,rt462,rt462,(106257722,2547520),(106257722,2547520),(173890585,1501439),(173890585,1501439),(106257722,2547520),rt307,rt307,rt307,(168486373,1552394),rt307,rt307,rt307,(168486373,1552394),rt307,rt307,(98828744,2750993),(144857209,1829912),(138282486,1928950),(149265348,1771957)],
quote90 11901 110375864714 4594951892 202924386 1260898 0 0 [rt12,rt4,rt10,rt2,rt0,rt0,rt1,rt10,rt4,rt0,rt20,rt1,rt12,rt2,rt4,rt1,rt2,rt12,rt10,(131277286,2034471),(72209663,3813447),(174743725,1494371),rt1,(136726347,1952390),rt2] [rt463,rt463,rt463,rt463,rt463,rt463,(86538292,3156112),(86538292,3156112),(141619771,1878679),rt4,(86538292,3156112),rt362,rt362,rt362,(148766943,1777650),rt362,rt362,rt362,(148766943,1777650),rt362,(108726609,2488637),(92763244,2937804),(139554160,1909794),(136726347,1952390),rt2],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt0,rt5,rt5,rt1,rt2,rt1,rt19,rt0,rt2,rt14,rt31,rt5,rt5,rt1,rt1,rt2,rt1,rt4,rt71,rt52,rt174,rt78,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt138,rt49,rt16,rt17],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt0,rt2,rt1,rt1,rt2,rt2,rt19,rt0,rt0,rt14,rt2,rt5,rt4,rt5,rt0,rt0,rt211,rt4,rt71,rt52,rt174,rt78,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt138,rt49,rt16,rt17]]
private theorem success : checkAll p_27_24_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨19400547442454912,37980431165779232,35993858271579768,48665098840794448,31666512975584112,43811325170026032,45090150154260160,51326319194592448⟩,⟨19400546615154212,32404920758993840,31468409036335924,41465103871924776,28477361109669824,38148764041359784,38839362802610000,45503086426049184⟩,⟨19400546005425420,28416335443395008,26188718617340128,34276792048260612,24552251529339684,32497427353178928,30795816577677288,37531401658337888⟩,⟨17894683065541736,26319631199435128,26188709591512708,32395835712916800,24552242503512264,30649703019481916,30795807551849868,35964977497473120⟩,⟨16236483420832374,25695748046420388,25267142371166216,31259725247091928,23803524343157028,29891417596480192,29743798508863748,34730784368904136⟩,⟨12609318008504456,25207917363347528,24138309399937476,30564227494570980,19570964213229408,28588070664377924,28377807964460072,33669242993588080⟩,⟨9892501162917166,20844103135202432,20844298012483428,29033839324319660,15844232150962038,27160407662096832,24681022449599540,31468377082831440⟩,⟨7302471480809243,18214696149041532,19783571591952244,27067584431460044,15844230766538626,24443469033741288,24681021065176128,29838777732853516⟩,⟨19271421196,10638739628255748,17287350022722302,25297005227975000,12350885448435760,19409952828346332,21831678490038624,28093808827173048⟩,⟨17798006344,9333373693879602,17287348549307450,24314223974774536,12350883975020908,18543808118132636,21831677016623772,27325447803189552⟩,⟨17542119218,9333373437992476,17287348293420324,24314223718887408,12350883719133782,18543807862245512,21831676760736648,27325447547302424⟩,⟨14432464676,7995371755852606,9188055329986464,23306871334952628,9502788972716524,17656007934872154,18690829870238312,26537875898315032⟩,⟨14329980892,7995371653368822,9188055227502680,17183412550890610,9050275796887414,17195977538149344,18238316694409204,26384018435671132⟩]
private theorem credit : claim92 p_27_24_16_0_0 mn introIndices startCap (flat92 53349160146820544) qs92 = true := by decide +kernel
private theorem amount : price p_27_24_16_0_0 lg 53349160146820544 ≤ 94537624458385863 := by decide +kernel
theorem cert : Cert p_27_24_16_0_0 vx1 94537624458385863 := approve _ lg mn tickets _ success 53349160146820544 qs92 credit amount
theorem total : totalFee p_27_24_16_0_0 94537624458385863 ≤ 97973896935268323 := by decide +kernel
end p_27_24_16_0_0_v
namespace p_27_24_24_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,0,2895660539,0],
vx0,
![0,0,19694264416,0],
![625158032468,58324492804,0,541653093],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,188446864257,8757761302,1956321808],
![7148503976310,377138100269,120733247638,0],
![8120947831398,94116027234,29329851887,0],
![27739180653353,481791330829,0,0],
vx9] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx4
  | some i => match i.val with
    | 1 => ![720380497284,55813571758,13372966940,223247959]
    | 3 => ![1438310386284,71800608880,20641795129,147044637]
    | 4 => ![1076206724284,68395936109,16975603250,157266645]
    | 5 => vx4
    | 7 => ![1515229174706,101591102564,15854077796,477364264]
    | 9 => ![1515229174706,101591102564,23178658356,477364264]
    | 10 => vx4
    | 12 => ![2574953663343,121400115106,24376798596,304113364]
    | 13 => vx4
    | 15 => ![2199338162818,111654666528,22153361960,379904884]
    | 16 => ![2734709168173,127850223297,29221120125,253950684]
    | 17 => ![2184936468173,110951917058,21768051616,385371124]
    | 18 => vx4
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt4,rt2,rt1,rt0,rt0,rt2,rt81,rt5,rt0,rt92,rt1,rt308,rt5,rt0,rt0,rt1,rt363,rt0,rt253,rt254,rt1,rt249,rt122,rt123] [rt15,rt15,rt15,rt15,rt15,rt15,rt33,rt33,rt60,rt60,rt33,rt39,rt39,rt39,rt131,rt39,rt39,rt39,rt131,rt39,rt255,rt10,rt239,rt122,rt123],
quote90 11901 71799769135 6355025394 256942699 969145 179389238 1455883 [rt1,rt1,rt2,rt0,rt4,rt10,rt2,rt2,rt1,rt10,rt0,rt12,rt2,rt12,rt2,rt4,rt4,rt2,rt2,rt464,rt465,rt0,(212177939,1208627),rt466,rt467] [rt57,rt57,rt4,rt57,rt57,rt57,rt89,rt89,rt235,rt235,rt89,rt66,rt66,rt66,rt213,rt66,rt66,rt66,rt213,rt66,rt468,(119607403,2249721),(140240898,1899449),rt466,rt467],
quote90 11901 68395151855 6486015392 202924386 1260898 168075218 1557091 [rt1,rt2,rt0,rt0,rt2,rt124,rt0,rt93,rt2,rt0,rt109,rt1,rt2,rt4,rt0,rt0,rt1,rt0,rt31,rt256,rt257,(216233731,1185717),rt350,rt145,rt146] [rt18,rt18,rt18,rt18,rt18,rt18,rt34,rt34,rt61,rt61,rt34,rt40,rt40,rt40,rt132,rt40,rt40,rt40,rt132,rt40,rt258,rt297,rt291,rt145,rt146],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt0,rt0,rt2,rt0,rt0,rt10,rt20,rt19,rt10,rt4,rt14,rt4,rt0,rt12,rt0,rt1,rt2,rt64,rt4,rt65,rt41,rt1,rt1,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt62,rt49,rt16,rt17],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt2,rt1,rt0,rt1,rt0,rt574,rt143,rt90,rt2,rt0,rt14,rt2,rt55,rt2,rt0,rt2,rt2,rt64,rt2,rt259,rt41,rt214,rt1,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt62,rt250,rt16,rt17],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt2,rt1,rt4,rt2,rt4,rt170,rt4,rt91,rt31,rt4,rt14,rt0,rt55,rt1,rt0,rt1,rt5,rt2,rt1,rt260,rt41,rt0,rt610,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt62,rt251,rt16,rt17],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt1,rt0,rt1,rt1,rt2,rt0,rt19,rt5,rt0,rt14,rt2,rt55,rt5,rt5,rt2,rt0,rt2,rt0,rt65,rt41,rt214,rt78,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt62,rt49,rt16,rt17],
quote90 11901 121399302277 3768558489 202924386 1260898 0 0 [rt0,rt0,rt0,rt1,rt1,rt10,rt1,(169283262,1543291),rt1,rt4,rt2,rt2,rt10,rt10,rt2,rt4,rt1,rt1,rt4,(128675898,2075553),(60770720,4555303),rt4,rt0,rt627,rt628] [rt240,rt240,rt2,rt240,rt2,rt240,rt469,rt469,rt2,(166295379,1577422),rt469,rt176,rt176,rt176,rt629,rt176,rt176,rt176,rt629,rt176,(123284197,2179105),(120557932,2231465),(140950343,1888763),rt627,rt628],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt447,rt0,rt5,rt0,rt88,rt69,rt19,rt0,rt2,rt14,rt1,rt55,rt2,rt0,rt31,rt1,rt64,rt2,rt65,rt41,rt1,rt1,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt62,rt49,rt16,rt17],
quote90 11901 111653863336 3741327117 203241782 1259105 0 0 [rt0,rt2,rt2,rt1,rt0,rt10,rt12,(153842733,1719669),rt2,rt2,rt2,rt2,rt0,rt4,rt0,rt20,rt0,rt0,rt2,(122584292,2192547),(53892828,5154318),rt0,rt1,rt630,rt631] [rt215,rt215,rt215,rt215,rt215,rt215,rt470,rt470,rt632,rt632,rt470,rt177,rt177,rt177,rt633,rt177,rt177,rt177,rt633,rt177,(109331173,2474218),(117854977,2283377),(139427441,1911703),rt630,rt631],
quote90 0 127849377236 0 250671290 991188 0 0 [rt5,rt2,rt1,rt0,rt5,rt1,rt2,rt1,rt0,rt1,(201369663,1273779),rt0,rt1,rt1,rt0,rt1,rt1,rt1,rt2,(141948013,1873734),(63696003,4340736),(233633868,1087428),(218271318,1174207),(138391826,1927303),(149340151,1771102)] [rt99,rt99,rt99,rt99,rt99,rt99,rt216,rt216,rt309,rt309,rt216,rt178,rt178,rt178,rt634,rt178,rt178,rt178,rt634,rt178,(129218653,2065481),(122346897,2197107),(144268371,1838782),(138391826,1927303),(149340151,1771102)],
quote90 11901 110951095262 4571440638 170456489 1529890 0 0 [rt4,rt4,rt4,rt2,rt1,rt0,rt2,rt20,rt2,rt2,rt4,rt0,rt20,rt1,rt10,rt1,rt10,rt10,rt4,(121528646,2212822),(53629117,5180139),rt1,rt0,(136755159,1951956),(148220451,1783893)] [rt471,rt471,rt471,rt471,rt471,rt471,(86903399,3141217),(86903399,3141217),(142217269,1869679),(142217269,1869679),(86903399,3141217),rt364,rt364,rt364,(110487149,2446647),rt364,rt364,rt364,(110487149,2446647),rt364,(108796187,2486977),(117660060,2287121),(139163530,1915678),(136755159,1951956),(148220451,1783893)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt1,rt0,rt5,rt2,rt88,rt69,rt19,rt1,rt73,rt14,rt31,rt55,rt1,rt5,rt1,rt0,rt64,rt0,rt65,rt41,rt1,rt78,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt62,rt49,rt16,rt17],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt0,rt1,rt1,rt1,rt0,rt0,rt19,rt4,rt2,rt14,rt2,rt55,rt0,rt1,rt0,rt2,rt64,rt0,rt65,rt41,rt1,rt1,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt62,rt49,rt16,rt17]]
private theorem success : checkAll p_27_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨19400558005066380,37980441728390696,35993868834191236,48665109403405912,31666523538195580,43811335732637496,45090160716871632,51326329757203920⟩,⟨19400549015233052,32404923159072680,31468411436414764,41465106272003616,28477363509748656,38148766441438624,38839365202688840,45503088826128024⟩,⟨19400548405232744,28416337843202348,26188721017147456,34276794448067932,24552253929147008,32497429752986260,30795818977484612,37531404058145208⟩,⟨17894685230736722,26319633364630116,26188711756707692,32395837878111776,24552244668707244,30649705184676908,30795809717044848,35964979662668100⟩,⟨16236485363548276,25695749989135804,25267144313881624,31259727189807328,23803526285872452,29891419539195608,29743800451579152,34730786311619548⟩,⟨12609319951262372,25207919306105596,24138311342695588,30564229437329020,19570966155987472,28588072607135956,28377809907218128,33669244936346136⟩,⟨9892502578250890,20844104550536220,20844299427817144,29033840739653380,15844233566295748,27160409077431248,24681023864933252,31468378498165156⟩,⟨6990210831663227,18214695630879432,19861636106536048,27067583913297888,15844230248376464,24443468515579664,24681020547013968,29838777214691356⟩,⟨18753118964,10638739109953516,17287349504420070,25297004709672784,12363224500232270,19405872697072676,21831677971736384,28093808308870816⟩,⟨18095762760,9333373991636018,17287348847063866,24314224272530972,12363223842876066,18541743426607220,21831677314380180,27325448100945968⟩,⟨17955241714,9333373851114972,17287348706542820,24314224132009928,12363223702355020,18541743286086176,21831677173859136,27325447960424920⟩,⟨14950632684,7995372274020614,9188055848154472,23306871853120636,9502789490884532,17656008453040162,18690830388406320,26537876416483040⟩,⟨14848143600,7995372171531530,9188055745665388,17183413069053318,9050276315050122,17195978056312052,18238317212571912,26384018953833840⟩]
private theorem credit : claim92 p_27_24_24_0_0 mn introIndices startCap (flat92 53349173061733000) qs92 = true := by decide +kernel
private theorem amount : price p_27_24_24_0_0 lg 53349173061733000 ≤ 92564788375191051 := by decide +kernel
theorem cert : Cert p_27_24_24_0_0 vx1 92564788375191051 := approve _ lg mn tickets _ success 53349173061733000 qs92 credit amount
theorem total : totalFee p_27_24_24_0_0 92564788375191051 ≤ 96001060852073511 := by decide +kernel
end p_27_24_24_0_0_v
namespace p_27_24_8_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,0,3278894710,0],
vx45,
![0,0,19311030245,0],
vx20,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,728356814030,9323038076,497654107],
![13029925474470,0,155766538611,844289989],
![31420983934901,0,0,0],
![0,584674900340,0,0],
![26707074473190,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx21
  | some i => match i.val with
    | 1 => ![720380497284,55813553271,13372966602,223247593]
    | 3 => ![1438310386284,71025446185,20641795129,176244211]
    | 4 => ![1076206724284,68395936109,16975603500,199951691]
    | 5 => vx21
    | 7 => ![1515229174706,101591000125,15854077506,477363166]
    | 9 => ![1515229174706,101591040940,23178657878,477363166]
    | 10 => vx21
    | 12 => ![2602263566252,115515331998,24270070096,388657076]
    | 13 => vx21
    | 15 => ![2214800173186,111246767473,21929722216,414024576]
    | 16 => ![2734709168173,126026507573,29221120125,379986136]
    | 17 => ![2188546384906,110659126533,21607534487,415744456]
    | 18 => vx21
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt4,rt2,rt0,rt2,rt232,rt0,rt81,rt4,rt2,rt92,rt4,rt308,rt0,rt4,rt0,rt1,rt363,rt2,rt253,rt254,rt5,rt472,rt114,rt179] [rt15,rt15,rt15,rt15,rt15,rt15,rt33,rt33,rt60,rt60,rt33,rt39,rt39,rt39,rt131,rt39,rt39,rt39,rt131,rt39,rt255,rt114,rt635,rt114,rt179],
quote90 11901 71024661879 6384847042 250671290 991188 176845948 1476954 [rt2,rt2,rt2,rt1,rt1,rt4,rt2,rt2,rt4,rt10,(171069094,1524814),rt10,rt0,rt4,rt10,rt2,rt0,rt2,rt2,rt464,rt465,rt2,rt2,rt473,rt474] [rt57,rt57,rt57,rt57,rt57,rt57,rt89,rt89,rt235,rt2,rt89,rt66,rt66,rt66,rt213,rt66,rt66,rt66,rt213,rt66,rt468,rt636,rt636,rt473,rt474],
quote90 11901 68395151855 6486015392 223363142 1145445 168075218 1557091 [rt2,rt0,rt0,rt2,rt0,rt124,rt1,rt93,rt4,rt0,rt109,rt1,rt2,rt2,rt1,rt1,rt1,rt2,rt5,rt256,rt257,rt5,rt637,rt217,rt218] [rt18,rt18,rt18,rt18,rt18,rt18,rt34,rt34,rt61,rt61,rt34,rt40,rt40,rt40,rt132,rt40,rt40,rt40,rt132,rt40,rt258,rt475,rt475,rt217,rt218],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt0,rt0,rt5,rt1,rt1,rt12,rt10,rt19,rt10,rt12,rt14,rt2,rt0,rt4,rt2,rt2,rt2,rt64,rt4,rt65,rt41,rt1,rt87,rt24,rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt83,rt108,rt24,rt22],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt0,rt0,rt2,rt5,rt1,rt2,rt1,rt90,rt0,rt0,rt14,rt2,rt55,rt4,rt5,rt0,rt0,rt64,rt4,rt259,rt41,rt5,(210915539,1215758),rt24,rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt83,(139406484,1912018),rt24,rt22],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt0,rt0,rt2,rt1,rt2,rt1,rt0,rt91,rt1,rt2,rt14,rt4,rt55,rt1,rt0,rt4,rt5,rt2,rt0,rt260,rt41,rt5,rt576,rt24,rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt83,(144423320,1836448),rt24,rt22],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt2,rt2,rt0,rt0,rt0,rt2,rt19,rt5,rt4,rt14,rt2,rt55,rt5,rt0,rt0,rt1,rt2,rt2,rt65,rt41,rt1,rt87,rt24,rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt83,rt108,rt24,rt22],
quote90 11901 115514524943 4026632133 202924386 1260898 0 0 [rt0,rt0,rt2,rt0,rt0,rt10,rt0,rt4,rt1,rt2,(192022764,1351216),rt4,rt2,rt0,rt2,rt2,rt2,rt2,rt12,rt638,rt639,rt2,rt2,rt310,rt311] [rt150,rt150,rt150,rt2,rt150,rt4,rt219,rt219,rt476,rt4,rt219,rt84,rt84,rt84,rt312,rt84,rt84,rt84,rt312,rt84,rt640,rt477,rt477,rt310,rt311],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt4,rt5,rt1,rt5,rt121,rt0,rt69,rt19,rt2,rt2,rt14,rt5,rt55,rt4,rt1,rt1,rt2,rt2,rt0,rt65,rt41,rt5,rt1,rt24,rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt83,rt108,rt24,rt22],
quote90 11901 111245966357 3760809638 201190038 1275267 0 0 [rt0,rt1,rt0,rt2,rt0,rt12,rt12,(152289676,1737410),rt12,rt4,rt641,rt2,rt2,rt4,rt2,rt10,rt4,rt4,rt1,rt642,rt643,rt0,rt0,rt313,rt22] [rt100,rt100,rt100,rt100,rt100,rt100,rt220,rt220,rt365,rt365,rt220,rt85,rt85,rt85,rt314,rt85,rt85,rt85,rt314,rt85,rt644,rt645,rt645,rt313,rt22],
quote90 0 126025712044 0 250671290 991188 0 0 [rt1,rt0,rt5,rt0,rt5,rt0,rt0,rt1,rt0,rt1,(201369663,1273779),rt1,(275551818,903738),rt0,rt2,rt1,rt0,rt2,rt1,(141948013,1873734),(63696003,4340736),rt1,(224767397,1137512),(142685467,1862626),(152009266,1740613)] [rt99,rt99,rt99,rt99,rt99,rt99,rt216,rt216,rt309,rt309,rt216,rt178,rt178,rt178,rt634,rt178,rt178,rt178,rt634,rt178,(129218653,2065481),(148561993,1779991),(148561993,1779991),(142685467,1862626),(152009266,1740613)],
quote90 11901 110658329378 4583406785 198234192 1299756 0 0 [rt20,rt12,rt12,rt0,rt0,rt1,rt0,rt4,rt5,rt1,rt12,rt0,rt2,rt1,rt12,rt0,rt12,rt2,rt4,(121088874,2221268),(53695220,5173666),rt0,rt1,rt646,rt647] [rt221,rt221,rt221,rt221,rt221,rt221,rt478,rt478,rt648,rt648,rt478,rt180,rt180,rt180,rt649,rt180,rt180,rt180,rt649,rt180,(108930289,2483779),(143347208,1852658),(143347208,1852658),rt646,rt647],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt4,rt0,rt5,rt1,rt0,rt69,rt19,rt0,rt2,rt14,rt5,rt55,rt1,rt5,rt1,rt2,rt64,rt0,rt65,rt41,rt1,rt87,rt24,rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt83,rt108,rt24,rt22],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt1,rt1,rt4,rt0,rt2,rt1,rt19,rt0,rt73,rt14,rt0,rt55,rt0,rt2,rt0,rt2,rt64,rt2,rt65,rt41,rt5,rt87,rt24,rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt83,rt108,rt24,rt22]]
private theorem success : checkAll p_27_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨19400510419652308,37980394142976632,35993821248777172,48665061817991848,31666475952781516,43811288147223432,45090113131457568,51326282171789856⟩,⟨19400505116390656,32404879260230292,31468367537572372,41465062373161232,28477319610906268,38148722542596240,38839321303846448,45503044927285632⟩,⟨19400504439568356,28416293877537960,26188677051483068,34276750482403548,24552209963482624,32497385787321872,30795775011820216,37531360092480824⟩,⟨17894649726944114,26319597860837504,26188676252915080,32395802374319168,24552209164914636,30649669680884292,30795774213252228,35964944158875488⟩,⟨16236458209474204,25695722835061968,25267117159807792,31259700035733504,23803499131798604,29891392385121776,29743773297505320,34730759157545752⟩,⟨14198131208448646,25207889582705548,23502745227061020,30564199713928992,19570936432587436,28588042883735904,28377780183818088,33669215212946132⟩,⟨9892486078150756,20844088050435880,20844282927716976,29033824239553216,15844217066195574,27247277577813484,24681007364833092,31468361998065008⟩,⟨7119363921493286,18214680200280208,19829328545829668,27067568482698796,15844214817777358,24443453084980080,24681005116414876,29838761784092272⟩,⟨4477855732,10638724834690284,17287335229156832,25296990434409516,9502779018107580,20351552004486092,21831663696473164,28093794033607588⟩,⟨3759092840,9333359654966098,17287334510393940,24314209935861020,9502778299344688,19020413495983504,21831662977710272,27325433764276056⟩,⟨3618571838,9333359514445096,17287334369872938,24314209795340016,9502778158823686,19020413355462504,21831662837189272,27325433623755056⟩,⟨1314220652,7995358637608582,9188042211742440,23306858216708592,9502775854472500,17655994816628130,18690816751994288,26537862780071008⟩,⟨1208058672,7995358531446602,9188042105580460,17183399428968390,9050262674965194,17195964416227124,18238303572486984,26384005313748912⟩]
private theorem credit : claim92 p_27_24_8_0_0 mn introIndices startCap (flat92 53349119677073000) qs92 = true := by decide +kernel
private theorem amount : price p_27_24_8_0_0 lg 53349119677073000 ≤ 93420379991456093 := by decide +kernel
theorem cert : Cert p_27_24_8_0_0 vx1 93420379991456093 := approve _ lg mn tickets _ success 53349119677073000 qs92 credit amount
theorem total : totalFee p_27_24_8_0_0 93420379991456093 ≤ 96856652468338553 := by decide +kernel
end p_27_24_8_0_0_v
namespace p_27_25_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,90339794749,2548201330,0],
vx0,
vx0,
![1649557094419,0,23029656375,429657346],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,58253330455,3817070794,2068317555],
![9349381151942,541066565308,122686033557,0],
![5281316288709,112318840734,41668377167,0],
![30192332866700,398878369125,0,0],
vx42] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1515229174971,101591203388,15341267815,477364264]
  | some i => match i.val with
    | 1 => ![720380497282,55813587536,13372967069,223247959]
    | 3 => ![1438310386282,71071346024,20641795426,154519344]
    | 4 => ![1076206724282,68395936109,16975603499,157266645]
    | 5 => ![1515229174971,101591203388,15341267815,477364264]
    | 7 => ![1515229174971,101591203388,15854077506,477364264]
    | 9 => ![1515229174971,101591203388,23178657878,477364264]
    | 10 => vx46
    | 12 => ![2574938351127,116181812533,24730387655,325213284]
    | 13 => vx46
    | 15 => ![2194689435122,112555201754,22220602395,358396164]
    | 16 => ![2734709168171,123970523235,29221120080,253950684]
    | 17 => ![2157684004171,107512558924,20499523320,404533624]
    | 18 => vx46
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt1,rt0,rt4,rt2,rt0,rt0,rt81,rt5,rt0,rt92,rt2,rt5,rt1,rt1,rt0,rt0,(241589372,1042489),rt1,rt298,rt299,(273864979,909667),(217431541,1178951),rt202,rt203] [rt15,rt15,rt15,rt15,rt15,rt15,rt33,rt33,rt60,rt60,rt33,rt50,rt50,rt50,rt147,rt50,rt50,rt50,rt147,rt50,rt300,rt10,rt430,rt202,rt203],
quote90 11901 71070526374 6383082441 250671290 991188 170456489 1529890 [rt2,rt0,rt1,rt2,rt0,rt2,rt0,rt2,rt0,rt10,rt2,rt2,rt2,rt10,rt10,rt0,rt2,rt0,rt0,(134024238,1993093),(74591777,3683373),rt1,rt4,(145564693,1819255),(153715653,1721121)] [rt57,rt57,rt57,rt57,rt57,rt57,rt89,rt89,rt10,rt235,rt89,rt115,rt115,rt115,rt650,rt115,rt115,rt115,rt650,rt115,(112313375,2403091),(120151959,2239262),(148691943,1778507),(145564693,1819255),(153715653,1721121)],
quote90 11901 68395151855 6486015392 223363142 1145445 168075218 1557091 [rt0,rt2,rt0,rt2,rt0,rt124,rt2,rt93,rt0,rt0,rt109,rt0,rt4,rt0,rt0,rt0,rt2,rt0,rt31,rt301,rt302,rt5,rt1,rt204,rt205] [rt18,rt18,rt18,rt18,rt18,rt18,rt34,rt34,rt61,rt61,rt34,rt51,rt51,rt51,rt148,rt51,rt51,rt51,rt148,rt51,rt303,rt297,rt434,rt204,rt205],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt2,rt0,rt2,rt0,rt0,rt10,rt12,rt19,rt10,rt4,rt14,rt4,rt0,rt4,rt2,rt2,rt2,rt1,rt0,rt71,rt52,rt1,rt2,rt28,rt25] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt62,rt74,rt28,rt25],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt0,rt0,rt0,(278141646,894635),rt2,rt0,rt143,rt90,rt0,rt0,rt14,rt0,rt5,rt1,rt0,rt1,rt1,rt1,rt1,rt304,rt52,rt5,rt1,rt28,rt25] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt62,rt435,rt28,rt25],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt1,rt5,rt0,rt2,rt2,rt1,rt2,rt91,rt5,rt0,rt14,rt0,rt252,rt1,rt1,rt0,rt31,rt2,rt5,rt305,rt52,rt1,rt1,rt28,rt25] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt62,rt436,rt28,rt25],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt4,rt2,rt0,rt2,rt2,rt0,rt2,rt19,rt5,rt4,rt14,rt2,rt5,rt5,rt1,rt0,rt1,rt2,rt0,rt71,rt52,rt1,rt130,rt28,rt25] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt62,rt74,rt28,rt25],
quote90 11901 116181003912 3997404067 202924386 1260898 0 0 [rt0,rt1,rt0,rt2,rt1,rt12,rt2,rt4,rt1,rt12,(190094379,1367193),rt4,rt10,rt12,rt10,rt1,rt2,rt0,rt4,(137830753,1935754),(79528206,3447926),rt0,rt2,rt651,rt652] [rt241,rt241,rt241,rt241,rt241,rt241,rt479,rt479,rt2,rt2,rt479,rt181,rt181,rt181,rt2,rt181,rt181,rt181,(163844667,1605417),rt181,(119746193,2247055),(119805443,2245917),(149643572,1767636),rt651,rt652],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt447,rt2,rt5,rt121,rt2,rt69,rt19,rt1,rt0,rt14,rt5,rt5,rt0,rt0,rt5,rt0,rt1,rt0,rt71,rt52,rt1,rt130,rt28,rt25] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt62,rt74,rt28,rt25],
quote90 11901 112554365335 3698316135 203858664 1255621 0 0 [rt1,rt4,rt2,rt4,rt0,rt4,rt12,(154309677,1714335),rt10,rt10,(163259584,1612100),rt2,rt2,rt59,rt0,rt2,rt2,rt0,rt0,(130954628,2039332),(72565468,3794019),rt0,(223802961,1142960),rt621,(153490274,1723695)] [rt208,rt208,rt208,rt208,rt208,rt208,rt457,rt457,rt4,rt4,rt457,rt173,rt173,rt173,rt4,rt173,rt173,rt173,(149499977,1769277),rt173,(109262349,2475859),(118622062,2268645),(147924541,1787273),rt621,(153490274,1723695)],
quote90 0 123969654264 0 250671290 991188 0 0 [rt1,rt2,rt31,rt1,rt1,rt1,rt2,rt1,rt0,rt0,rt0,rt1,rt1,rt2,rt2,rt0,rt2,rt5,rt0,(150134130,1762033),(82453768,3322747),rt5,rt0,rt653,rt654] [rt99,rt99,rt99,rt99,rt99,rt99,rt216,rt216,rt309,rt309,rt216,rt182,rt182,rt182,rt655,rt182,rt182,rt182,rt655,rt182,(124151232,2162453),(122346897,2197107),(152719416,1732501),rt653,rt654],
quote90 11901 107511763414 4712015585 188068948 1383973 0 0 [rt4,rt4,rt12,rt2,rt2,rt0,rt1,rt12,rt1,rt1,rt12,rt2,rt4,rt2,rt10,rt10,rt12,rt10,rt4,(126239343,2122349),(71887860,3831019),rt2,(222019460,1153035),(145125093,1825877),(153414907,1724556)] [rt480,rt480,rt480,rt480,rt480,rt480,(85875311,3183159),(85875311,3183159),(140534804,1895022),(140534804,1895022),(85875311,3183159),rt366,rt366,rt366,(148103963,1785223),rt366,rt366,rt366,(148103963,1785223),rt366,(108242069,2500193),(116976649,2300246),(146745719,1801465),(145125093,1825877),(153414907,1724556)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt2,rt1,rt5,rt2,rt0,rt69,rt19,rt0,rt73,rt14,rt1,rt252,rt31,rt1,rt31,rt0,rt0,rt1,rt71,rt52,rt5,rt130,rt28,rt25] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt62,rt74,rt28,rt25],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt0,rt2,rt0,rt2,rt0,rt1,rt19,rt1,rt0,rt14,rt0,rt252,rt0,rt1,rt0,rt1,rt1,rt2,rt71,rt52,rt5,rt0,rt28,rt25] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt62,rt74,rt28,rt25]]
private theorem success : checkAll p_27_25_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17227246151617744,35807129874942072,33820556980742608,46491797549957280,29493211684746952,41638023879188864,42916848863423008,49153017903755280⟩,⟨17227244808272352,30231618952111988,29295107229454068,39291802065042928,26304059302787960,35975462234477936,36666060995728144,43329784619167328⟩,⟨17227244131725774,26243033569695372,24015416743640492,32103490174560960,22378949655640040,30324125479479284,28622514703977640,35358099784638240⟩,⟨15721374184059572,24146322317952960,24015400710030544,30222526831434624,22378933622030092,28476394137999748,28622498670367692,33791668615990940⟩,⟨14063167978418628,23522432604006216,23093826928752048,29086409804677752,21630208900742864,27718102154066020,27570483066449568,32557468926489956⟩,⟨10436002117208302,23034601472051512,21964993508641512,28390911603274948,17397648321933400,26414754773081892,26204492073164052,31495927102292064⟩,⟨4990379095012988,19532969096309888,18670992022569016,26860533334405244,13670926161047606,24987101672182304,22507716459685128,29295071092917028⟩,⟨4990376824284156,16041389272822128,17644961660808726,24894277555240208,13670923890318774,22270162157521368,22507714188956296,27665470856633688⟩,⟨26092677580,10231332328881606,15114041732889062,23123696938141840,8817230087423989,19048536323628020,19658370200205392,25920500537339812⟩,⟨23724681892,8975954962578677,15114039364893374,22140914790360532,8817227719428301,17793158957325090,19658367832209704,25152138618775484⟩,⟨23585615730,8975954823512515,15114039225827212,22140914651294368,8817227580362139,17793158818258928,19658367693143544,25152138479709320⟩,⟨21827889892,7689193692521754,8124201820004926,21133563619288280,8659364183868599,16506397687268164,16783544175983636,24364568182650624⟩,⟨21721679060,7689193586310922,8124201713794094,15813373578425956,8247014441658780,16086530724164646,16371194433773816,24210710716279680⟩]
private theorem credit : claim92 p_27_25_0_0_0 mn introIndices startCap (flat92 51175864365848992) qs92 = true := by decide +kernel
private theorem amount : price p_27_25_0_0_0 lg 51175864365848992 ≤ 94271148898343113 := by decide +kernel
theorem cert : Cert p_27_25_0_0_0 vx1 94271148898343113 := approve _ lg mn tickets _ success 51175864365848992 qs92 credit amount
theorem total : totalFee p_27_25_0_0_0 94271148898343113 ≤ 97669481715163873 := by decide +kernel
end p_27_25_0_0_0_v
namespace p_27_25_17_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,90339794749,25577857704,0],
vx43,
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
![0,58253330455,88631369444,3130174236],
![4004878943553,400297137599,0,0],
![37979354455558,169135221761,67201558633,0],
vx33,
vx44] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx22
  | some i => match i.val with
    | 1 => ![720380497282,55813563436,13372966941,223247818]
    | 3 => ![1380316412282,71052232586,21765885446,149099280]
    | 4 => ![1076206724282,68395936109,16975603251,157266645]
    | 5 => vx22
    | 7 => ![1515229174971,101591102564,15854077797,477364123]
    | 9 => ![1515229174971,101591102564,23178658357,477364123]
    | 10 => vx22
    | 12 => ![2492171371171,117397270369,25352168850,282000222]
    | 13 => vx22
    | 15 => ![2175829926927,112406921365,22493381316,326119830]
    | 16 => ![2761054264171,123986835400,28604459642,250902706]
    | 17 => ![1882870322171,104963907914,18876479277,390654723]
    | 18 => vx22
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt1,rt0,rt1,rt1,rt232,rt1,rt81,rt0,rt2,rt92,rt2,(265817203,937953),rt0,rt0,rt0,rt0,rt1,rt0,rt298,rt299,(161820237,1628542),rt249,rt122,rt123] [rt15,rt15,rt15,rt15,rt15,rt15,rt33,rt33,rt60,rt60,rt33,rt50,rt50,rt50,rt147,rt50,rt50,rt50,rt147,rt50,rt300,(89173292,3062180),rt239,rt122,rt123],
quote90 11901 71051447201 6383816498 250671290 991188 176933837 1476226 [rt2,rt0,rt0,rt0,rt1,rt12,rt0,(169896468,1536287),rt2,rt12,(166976371,1569643),rt10,rt0,rt12,rt4,rt4,rt2,rt0,rt10,(137103937,1946702),(73529851,3741359),rt0,(213342800,1202047),rt623,rt624] [rt210,rt210,rt210,rt210,rt210,rt210,rt460,rt460,rt625,rt625,rt460,rt149,rt149,rt149,rt4,rt149,rt149,rt149,(151486806,1746581),rt149,rt149,(94982358,2862527),(141010823,1887852),rt623,rt624],
quote90 11901 68395151855 6486015392 202924386 1260898 168075218 1557091 [rt4,rt1,rt0,rt1,rt0,rt124,rt0,rt93,rt1,rt0,rt109,rt0,rt0,rt0,rt1,rt2,rt1,rt0,rt5,rt301,rt302,(169643001,1539182),rt350,rt145,rt146] [rt18,rt18,rt18,rt18,rt18,rt18,rt34,rt34,rt61,rt61,rt34,rt51,rt51,rt51,rt148,rt51,rt51,rt51,rt148,rt51,rt303,(91701343,2974594),rt291,rt145,rt146],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt0,rt0,rt1,rt1,rt4,rt10,rt10,rt19,rt2,rt12,rt14,rt12,rt2,rt2,rt1,rt0,rt0,rt0,rt0,rt71,rt52,rt174,rt1,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt138,rt49,rt16,rt17],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt0,rt0,rt0,rt5,rt0,rt2,rt143,rt90,rt0,rt73,rt14,rt2,rt252,rt0,rt0,rt1,rt1,rt1,rt0,rt304,rt52,rt174,rt1,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt138,rt250,rt16,rt17],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt2,rt0,rt0,rt2,rt0,rt1,rt0,rt91,rt5,rt0,rt14,rt0,rt252,rt1,rt2,rt1,rt5,rt2,rt5,rt305,rt52,rt174,rt610,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt138,rt251,rt16,rt17],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt0,rt0,rt0,rt0,rt88,rt2,rt19,rt31,rt0,rt14,rt1,rt5,rt1,rt5,rt1,rt0,rt2,rt1,rt71,rt52,rt174,rt1,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt138,rt49,rt16,rt17],
quote90 11901 117396435876 3944101973 232588631 1093332 0 0 [rt1,rt0,rt0,rt1,rt2,rt10,rt2,rt0,rt0,rt2,rt2,rt10,rt4,rt4,rt12,rt1,rt0,rt1,rt12,(139534262,1910094),(78012657,3519838),rt0,rt0,(137669794,1938179),(148846184,1776745)] [rt481,rt481,rt481,rt481,rt481,rt481,(98493669,2760710),(98493669,2760710),(161184726,1635801),(161184726,1635801),(98493669,2760710),rt367,rt367,rt367,(160722320,1641083),rt367,rt367,rt367,(160722320,1641083),rt367,(117464220,2290882),(95589940,2844909),(141618404,1878699),(137669794,1938179),(148846184,1776745)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt5,rt1,rt0,rt5,rt121,rt2,rt69,rt19,rt0,rt2,rt14,rt1,rt5,rt1,rt1,rt5,rt1,rt211,rt1,rt71,rt52,rt174,rt1,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt138,rt49,rt16,rt17],
quote90 11901 112406071710 3705399134 202924386 1260898 0 0 [rt0,rt0,rt0,rt0,rt0,rt20,rt4,(156203978,1692697),rt12,rt10,(161928646,1627303),rt0,rt4,rt10,rt2,rt4,rt2,rt2,rt0,(131701969,2028074),(72220134,3812875),rt2,(211299568,1213589),rt626,rt2] [rt212,rt212,rt212,rt212,rt212,rt212,rt461,rt461,rt4,(141655076,1878147),rt461,rt175,rt175,rt175,(148788517,1777404),rt175,rt175,rt175,(148788517,1777404),rt175,(108742376,2488261),(93631866,2907710),(139660331,1908195),rt626,rt2],
quote90 0 123986039673 0 202924386 1260898 0 0 [rt1,rt1,rt31,rt1,rt1,rt2,rt4,rt622,rt1,rt0,(203228880,1259178),rt0,rt5,rt2,rt0,rt2,rt1,rt1,rt0,(148444649,1781332),(82936173,3303066),(187622329,1387673),(217632292,1177817),(138470255,1926121),(149393807,1770489)] [rt0,rt0,rt0,rt0,rt0,rt0,rt209,rt209,rt306,rt306,rt209,rt113,rt113,rt113,rt458,rt113,rt113,rt113,rt458,rt113,(124877593,2148503),(97817536,2780315),(143846001,1845144),(138470255,1926121),(149393807,1770489)],
quote90 11901 104963050219 4816188499 173178635 1507337 0 0 [rt12,rt4,rt20,rt2,rt1,rt0,rt0,rt12,rt4,(229274822,1112051),rt4,rt0,rt4,rt0,rt0,rt0,rt10,rt2,rt4,(121792647,2207751),(66855750,4128794),rt2,rt2,(135855912,1965502),(147605245,1790920)] [rt482,rt482,rt482,rt482,rt482,rt482,(75508117,3638678),(75508117,3638678),(123568909,2173637),(123568909,2173637),(75508117,3638678),rt368,rt368,rt368,(137736769,1937170),rt368,rt368,rt368,(137736769,1937170),rt368,(100665185,2697742),(90447375,3018039),(137183001,1945512),(135855912,1965502),(147605245,1790920)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt0,rt2,rt5,rt4,rt0,rt69,rt19,rt0,rt2,rt14,rt5,rt5,rt5,rt5,rt5,rt0,rt4,rt0,rt71,rt52,rt174,rt1,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt138,rt49,rt16,rt17],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt2,rt1,rt2,rt0,rt0,rt2,rt19,rt0,rt2,rt14,rt0,rt5,rt1,rt2,rt4,rt0,rt211,rt1,rt71,rt52,rt174,rt78,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt138,rt49,rt16,rt17]]
private theorem success : checkAll p_27_25_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨14595686740698460,33175570464022784,31188997569823320,43860238139038000,26861652273827668,39006464468269584,40285289452503720,46521458492836000⟩,⟨14595684637741228,27600058781580864,26663547058922940,36660241894511792,23672499132256836,33343902063946808,34034500825197020,40698224448636200⟩,⟨14595684027482072,23611473465451668,21383856639396780,29471930070317256,19747389551396336,27692565375235580,25990954599733936,32726539680394536⟩,⟨13089821086999178,21514769220892568,21383847612970144,27590973734374228,19747380524969700,25844841040939352,25990945573307300,31160115518930552⟩,⟨11431621441707682,20890886067295844,20462280392041672,26454863267967376,18998662364032476,25086555617355652,24938936529739200,29925922389779588⟩,⟨7804456029334340,20403055384177376,19333447420767316,25759365515400828,14766102234059272,23783208685207764,23572945985289924,28864381014417940⟩,⟨5087639182883973,16039241155169826,16039436032450222,24228977344286456,11039370170928826,22355545682063492,19876160469566336,26663515102798240⟩,⟨2519712637112739,13409831451218674,14973180430597228,22262719733636728,11039366068715302,19638604335917872,19876156367352812,25033913035030208⟩,⟨23886534544,9738013559561044,12482485324242538,20492140529495324,7795959728436847,17533949401463350,17026813791558866,23288944128693292⟩,⟨22412870536,8543166727243479,12482483850578530,19509359276045700,7795958254772839,16339102569145782,17026812317894858,22520583104460640⟩,⟨22280054886,8543166594427829,12482483717762880,19509359143230048,7795958121957189,16339102436330132,17026812185079208,22520582971644992⟩,⟨16418980916,7318444240733962,7717245625630904,18502004007875820,7638090622115523,15114380082636266,15355319828765510,21733008571238164⟩,⟨10355814736,7318438177567782,6836016524347107,14154444346100154,7274366739752456,14743138979379502,14110372908284830,21579145147911872⟩]
private theorem credit : claim92 p_27_25_17_0_0 mn introIndices startCap (flat92 48544299446804824) qs92 = true := by decide +kernel
private theorem amount : price p_27_25_17_0_0 lg 48544299446804824 ≤ 89732763758270123 := by decide +kernel
theorem cert : Cert p_27_25_17_0_0 vx1 89732763758270123 := approve _ lg mn tickets _ success 48544299446804824 qs92 credit amount
theorem total : totalFee p_27_25_17_0_0 89732763758270123 ≤ 93131096575090883 := by decide +kernel
end p_27_25_17_0_0_v
namespace p_27_25_1_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,0,25577857704,0],
vx0,
![0,90339794749,0,0],
![1649557094419,0,0,429657346],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,58253330455,3817070794,2068317555],
![9349381151942,541066565308,122686033557,0],
![5952797937145,112318840734,41668377167,0],
![29520851218264,569377675927,0,0],
vx40] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx23
  | some i => match i.val with
    | 1 => ![720380497282,55813587536,13372966602,223247959]
    | 3 => ![1424702327983,71624962378,20905556490,147526710]
    | 4 => ![1076206724282,68395936109,16975603500,157266645]
    | 5 => vx23
    | 7 => ![1515229174971,101591042345,15854077506,477364264]
    | 9 => ![1515229174971,101591042345,23178657878,477364264]
    | 10 => vx23
    | 12 => ![2574938351127,116181812533,24730387656,325213284]
    | 13 => vx23
    | 15 => ![2190514415859,114803271716,22178332476,337827684]
    | 16 => ![2734709168171,129586503732,29221120423,253949662]
    | 17 => ![1890578070783,104679104830,18643859822,430458844]
    | 18 => vx23
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt2,rt0,rt0,rt2,rt4,rt2,rt81,rt2,rt0,rt92,rt0,rt5,rt0,rt1,rt0,rt0,rt1,rt1,rt298,rt299,rt5,rt1,rt202,rt203] [rt15,rt15,rt15,rt15,rt15,rt15,rt33,rt33,rt60,rt60,rt33,rt50,rt50,rt50,rt147,rt50,rt50,rt50,rt147,rt50,rt300,rt10,rt430,rt202,rt203],
quote90 11901 71624179745 6361781059 256239245 971617 178813092 1460656 [rt0,rt2,rt1,rt2,rt4,rt12,rt0,(163921961,1604534),rt1,rt4,rt2,rt12,rt0,rt10,rt10,rt0,rt1,rt2,rt20,(134746871,1982208),(74342602,3696979),rt1,rt0,(145524183,1819865),(153687938,1721437)] [rt577,rt577,rt577,rt4,rt577,rt577,(90932591,3001228),(90932591,3001228),rt4,(148811034,1777146),(90932591,3001228),rt369,rt369,rt369,(153161242,1727454),rt369,rt369,rt369,rt2,rt369,(111938191,2412039),(120332617,2235792),(148872601,1776443),(145524183,1819865),(153687938,1721437)],
quote90 11901 68395151855 6486015392 202924386 1260898 168075218 1557091 [rt0,rt2,rt1,rt4,rt0,rt124,rt1,rt93,rt2,rt1,rt109,rt1,rt0,rt0,rt2,rt1,rt1,rt4,rt5,rt301,rt302,rt1,rt609,rt204,rt205] [rt18,rt18,rt18,rt18,rt18,rt18,rt34,rt34,rt61,rt61,rt34,rt51,rt51,rt51,rt148,rt51,rt51,rt51,rt148,rt51,rt303,rt297,rt434,rt204,rt205],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt1,rt0,rt1,rt1,rt1,rt2,rt4,rt19,rt12,rt2,rt14,rt2,rt0,rt10,rt0,rt0,rt2,rt0,rt0,rt71,rt52,rt1,rt4,rt28,rt25] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt62,rt74,rt28,rt25],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt0,rt0,rt0,rt1,rt1,rt0,rt143,rt90,rt0,rt73,rt14,rt0,rt1,rt0,rt4,rt2,rt1,rt211,rt0,rt304,rt52,rt5,rt1,rt28,rt25] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt62,rt435,rt28,rt25],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt4,rt1,rt0,rt1,rt0,rt170,rt0,rt91,rt5,rt0,rt14,rt0,rt5,rt5,rt1,rt2,rt5,rt0,rt5,rt305,rt52,rt5,rt597,rt28,rt25] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt62,rt436,rt28,rt25],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt0,rt1,rt1,rt4,rt0,rt0,rt19,rt31,rt2,rt14,rt2,rt1,rt31,rt5,rt0,rt0,rt0,rt0,rt71,rt52,rt5,rt1,rt28,rt25] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt62,rt74,rt28,rt25],
quote90 11901 116181003912 3997404067 226884219 1125555 0 0 [rt0,rt0,rt0,rt1,rt0,rt12,rt1,rt4,rt0,rt4,rt0,rt12,rt2,rt10,rt10,rt1,rt1,rt4,rt4,(137830753,1935754),(79528206,3447926),rt1,rt2,rt651,rt652] [rt241,rt241,rt2,rt2,rt241,rt241,rt479,rt479,(166294440,1577433),rt4,rt479,rt181,rt181,rt181,(163844667,1605417),rt181,rt181,rt181,(163844667,1605417),rt181,(119746193,2247055),(119805443,2245917),(149643572,1767636),rt651,rt652],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt5,rt0,rt1,rt121,rt4,rt69,rt19,rt1,rt0,rt14,rt5,rt252,rt2,rt2,rt31,rt0,rt1,rt1,rt71,rt52,rt1,rt130,rt28,rt25] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt62,rt74,rt28,rt25],
quote90 11901 114802410801 3590941978 203470868 1257811 0 0 [rt0,rt0,rt0,rt0,rt0,rt4,rt10,(154016138,1717688),rt2,rt4,(162964954,1615466),rt1,rt1,rt20,rt0,rt2,rt0,rt2,rt1,(130838821,2041076),(72489022,3798193),rt1,rt1,(145222829,1824405),(153481771,1723792)] [rt483,rt483,rt483,rt483,rt483,rt483,(87113829,3133532),(87113829,3133532),(142561637,1864491),(142561637,1864491),(87113829,3133532),rt370,rt370,rt370,(149342481,1771076),rt370,rt370,rt370,(149342481,1771076),rt370,(109147242,2478604),(119355604,2254557),(147895589,1787604),(145222829,1824405),(153481771,1723792)],
quote90 0 129585716755 0 250671290 991188 0 0 [rt5,rt0,rt5,rt1,rt1,rt2,rt2,rt1,rt0,rt1,(201369663,1273779),rt0,rt5,rt0,rt2,rt1,rt0,rt5,rt2,(150134130,1762033),(82453768,3322747),rt5,(231057384,1101982),rt653,rt654] [rt99,rt99,rt99,rt99,rt99,rt99,rt216,rt216,rt309,rt309,rt216,rt182,rt182,rt182,rt655,rt182,rt182,rt182,rt655,rt182,(124151232,2162453),(124179432,2161911),(152719416,1732501),rt653,rt654],
quote90 11901 104678307464 4827826718 171044515 1525018 0 0 [rt0,rt12,rt10,rt0,rt0,rt2,rt0,rt59,rt0,rt2,rt12,rt2,rt4,rt1,rt2,rt0,rt2,rt4,rt2,(121155334,2219992),(66996889,4120006),rt2,rt1,(144329922,1837855),rt25] [rt484,rt484,rt484,rt484,rt484,rt484,(75798893,3624880),(75798893,3624880),(124044762,2164498),(124044762,2164498),(75798893,3624880),rt371,rt371,rt371,(138027544,1932790),rt371,rt371,rt371,(138027544,1932790),rt371,(100877699,2691580),(116052086,2318003),(145474717,1820611),(144329922,1837855),rt25],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt0,rt0,rt5,rt0,rt4,rt69,rt19,rt2,rt0,rt14,rt5,rt1,rt5,rt1,rt5,rt2,rt2,rt0,rt71,rt52,rt1,rt130,rt28,rt25] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt62,rt74,rt28,rt25],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt1,rt1,rt1,rt2,rt2,rt4,rt19,rt1,rt0,rt14,rt0,rt5,rt2,rt0,rt2,rt1,rt1,rt0,rt71,rt52,rt5,rt130,rt28,rt25] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt62,rt74,rt28,rt25]]
private theorem success : checkAll p_27_25_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨14595660908469018,33175544631793336,31188971737593872,43860212306808552,26861626441598220,39006438636040136,40285263620274272,46521432660606552⟩,⟨14595659628020758,27600033771860388,26663522049202468,36660216884791328,23672474122536368,33343877054226332,34034475815476544,40698199438915728⟩,⟨14595658951206894,23611448389176492,21383831563121604,29471904994042080,19747364475121160,27692540298960404,25990929523458756,32726514604119360⟩,⟨13089799619195652,21514747753089040,21383826145166616,27590952266570704,19747359057166172,25844819573135828,25990924105503768,31160094051127020⟩,⟨11431603670383380,20890868295971820,20462262620717648,26454845496643356,18998644592708436,25086537846031628,24938918758415172,29925904618455564⟩,⟨7804438543530206,20403037898373192,19333429934963104,25759348029596652,14766084748255078,23783191199403584,23572928499485736,28864363528613756⟩,⟨5087626450727133,16039228423012982,16039423300293376,24228964612129620,11039357438772008,22355532949906652,19876147737409496,26663502370641400⟩,⟨2358808101737153,13409820550275116,15013392938261678,22262708832693172,11039355167771768,19638593434974320,19876145466409256,25033902134086652⟩,⟨13608269788,9738003281296288,12482475045977782,20492130251230572,7795949450172094,17533939123198590,17026803513294110,23288933850428536⟩,⟨10484697296,8543154799070239,12482471922405290,19509347347872460,7795946326599602,16339090640972542,17026800389721618,22520571176287400⟩,⟨10334552906,8543154648925849,12482471772260900,19509347197728072,7795946176455212,16339090490828152,17026800239577228,22520571026143008⟩,⟨9176599828,7318436998352874,7717238383249816,18501996765494732,7638083379734435,15114372840255178,15355312586384422,21733001328857076⟩,⟨6459201288,7318434280954334,6836012627733659,14154440449486706,7274362843139008,14743135082766054,14110369011671382,21579141251298424⟩]
private theorem credit : claim92 p_27_25_1_0_0 mn introIndices startCap (flat92 48544278712911504) qs92 = true := by decide +kernel
private theorem amount : price p_27_25_1_0_0 lg 48544278712911504 ≤ 91639563245328452 := by decide +kernel
theorem cert : Cert p_27_25_1_0_0 vx1 91639563245328452 := approve _ lg mn tickets _ success 48544278712911504 qs92 credit amount
theorem total : totalFee p_27_25_1_0_0 91639563245328452 ≤ 95037896062149212 := by decide +kernel
end p_27_25_1_0_0_v
namespace p_27_25_24_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,0,2971667915,0],
vx45,
![0,0,19618257040,0],
vx20,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,565584964526,8970383631,1956321808],
![7148503976310,0,120520625309,0],
![35860128484751,94116027234,29329851887,0],
vx33,
vx9] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx4
  | some i => match i.val with
    | 1 => ![720380497284,55813571758,13372966940,223247959]
    | 3 => ![1438310386284,71800608880,20641795129,147044637]
    | 4 => ![1076206724284,68395936109,16975603250,157266645]
    | 5 => vx4
    | 7 => ![1515229174706,101591102564,15854077796,477364264]
    | 9 => ![1515229174706,101591102564,23178658356,477364264]
    | 10 => vx4
    | 12 => ![2595448540173,115986240029,24508296416,346218304]
    | 13 => vx4
    | 15 => ![2191572190323,111719775416,22189041538,379399724]
    | 16 => ![2724143339173,127693097663,29468438285,255172704]
    | 17 => ![2163893681173,108296422555,20312117790,406022824]
    | 18 => vx4
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt5,rt0,rt2,rt0,rt1,rt232,rt0,rt81,rt2,rt656,rt92,rt2,rt0,rt0,rt0,rt2,rt4,rt363,rt0,rt253,rt254,(208410967,1229906),rt1,rt122,rt123] [rt15,rt15,rt15,rt15,rt15,rt15,rt33,rt33,rt60,rt60,rt33,rt39,rt39,rt39,rt131,rt39,rt39,rt39,rt131,rt39,rt255,rt10,rt239,rt122,rt123],
quote90 11901 71799769135 6355025394 202924386 1260898 179389238 1455883 [rt0,rt0,rt1,rt1,rt0,rt10,rt1,rt2,rt0,rt20,(171069094,1524814),rt4,rt0,rt59,rt10,rt1,rt1,rt2,rt10,rt464,rt465,rt4,(212177939,1208627),rt466,rt467] [rt57,rt57,rt57,rt57,rt57,rt57,rt89,rt89,rt235,rt235,rt89,rt66,rt66,rt66,rt213,rt66,rt66,rt66,rt213,rt66,rt468,(119607403,2249721),(140240898,1899449),rt466,rt467],
quote90 11901 68395151855 6486015392 202924386 1260898 168075218 1557091 [rt2,rt0,rt0,rt0,rt0,rt1,rt2,rt93,rt4,rt1,rt109,rt1,rt0,rt0,rt1,rt0,rt1,rt4,rt1,rt256,rt257,(216233731,1185717),rt350,rt145,rt146] [rt18,rt18,rt18,rt18,rt18,rt18,rt34,rt34,rt61,rt61,rt34,rt40,rt40,rt40,rt132,rt40,rt40,rt40,rt132,rt40,rt258,rt297,rt291,rt145,rt146],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt1,rt1,rt0,rt1,rt1,rt4,rt4,rt19,rt4,rt4,rt14,rt2,rt0,rt10,rt1,rt0,rt2,rt64,rt2,rt65,rt41,rt0,rt1,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt62,rt49,rt16,rt17],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt4,rt1,rt1,rt1,rt2,rt0,rt1,rt90,rt0,rt4,rt14,rt0,rt55,rt0,rt1,rt0,rt2,rt64,rt0,rt259,rt41,rt214,rt347,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt62,rt250,rt16,rt17],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt4,rt1,rt1,rt1,rt2,rt170,rt2,rt91,rt5,rt4,rt14,rt1,rt55,rt31,rt0,rt1,rt1,rt64,rt31,rt260,rt41,rt1,rt1,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt62,rt251,rt16,rt17],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt4,rt0,rt4,rt1,rt0,rt1,rt19,rt5,rt0,rt14,rt0,rt55,rt5,rt1,rt2,rt0,rt64,rt0,rt65,rt41,rt214,rt1,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt62,rt49,rt16,rt17],
quote90 11901 115985415941 4005981469 224846684 1137065 0 0 [rt0,rt0,rt0,rt1,rt2,rt12,rt2,(170196443,1532860),rt4,rt12,rt2,rt4,rt2,rt10,rt2,rt1,rt2,rt0,rt4,(129036166,2068634),(61146003,4525624),rt0,rt1,(137977249,1933547),(149056524,1774342)] [rt657,rt657,rt2,rt657,rt657,rt2,(102389750,2647735),(102389750,2647735),(167560656,1562969),(167560656,1562969),(102389750,2647735),rt372,rt372,rt372,(125973500,2127455),rt372,rt372,rt372,(125973500,2127455),rt372,(124045525,2164483),(119056359,2260304),(141040410,1887406),(137977249,1933547),(149056524,1774342)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt4,rt5,rt2,rt5,rt0,rt2,rt1,rt19,rt2,rt73,rt14,rt5,rt55,rt1,rt4,rt5,rt1,rt64,rt1,rt65,rt41,rt214,rt78,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt62,rt49,rt16,rt17],
quote90 11901 111718939410 3738218866 202924386 1260898 0 0 [rt1,rt0,rt0,rt2,rt2,rt4,rt12,rt2,rt20,rt10,(163039601,1614613),rt0,rt2,rt10,rt1,rt4,rt1,rt0,rt0,(122682044,2190670),(53750625,5168242),rt0,rt1,(136774914,1951659),rt2] [rt485,rt485,rt485,rt485,rt485,rt485,(87153732,3132149),(87153732,3132149),(142626938,1863508),(142626938,1863508),(87153732,3132149),rt373,rt373,rt373,(110737482,2440677),rt373,rt373,rt373,(110737482,2440677),rt373,(109042688,2481098),(117873026,2283031),(139451879,1911335),(136774914,1951659),rt2],
quote90 0 127692249738 0 170456489 1529890 0 0 [rt5,rt1,rt5,rt1,rt5,rt1,rt4,rt1,rt2,rt1,rt486,rt0,rt5,rt2,rt4,rt0,rt0,rt1,rt0,rt374,rt487,(233401577,1088740),rt1,rt658,rt659] [rt77,rt77,rt77,rt77,rt77,rt77,rt133,rt133,rt222,rt222,rt133,rt10,rt10,rt10,rt223,rt10,rt10,rt10,rt223,rt10,rt488,(122303317,2197944),(144437767,1836230),rt658,rt659],
quote90 11901 108295619894 4679977216 186349635 1398217 0 0 [rt59,rt2,rt12,rt2,rt0,rt0,rt0,rt10,rt0,rt0,rt12,rt1,rt12,rt0,rt10,rt1,rt2,rt20,rt12,(117539787,2289431),(53243801,5217866),rt2,rt0,(136692515,1952900),(148177594,1784382)] [rt489,rt489,rt489,rt489,rt489,rt489,(86109569,3173602),(86109569,3173602),(140918166,1889247),(140918166,1889247),(86109569,3173602),rt375,rt375,rt375,(109693318,2465580),rt375,rt375,rt375,(109693318,2465580),rt375,(108014505,2505621),(116923549,2301266),(138166315,1930700),(136692515,1952900),(148177594,1784382)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt0,rt0,rt5,rt0,rt0,rt0,rt19,rt2,rt73,rt14,rt5,rt55,rt1,rt31,rt1,rt2,rt2,rt0,rt65,rt41,rt214,rt1,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt62,rt49,rt16,rt17],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt2,rt0,rt2,rt1,rt88,rt1,rt19,rt0,rt0,rt14,rt0,rt55,rt2,rt1,rt0,rt0,rt64,rt0,rt65,rt41,rt214,rt1,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt62,rt49,rt16,rt17]]
private theorem success : checkAll p_27_25_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17227242823411392,35807126546735716,33820553652536252,46491794221750928,29493208356540596,41638020550982512,42916845535216648,49153014575548928⟩,⟨17227233833578068,30231607977417700,29295096254759780,39291791090348640,26304048328093676,35975451259783648,36666050021033856,43329773644473040⟩,⟨17227233223577764,26243022661547364,24015405835492476,32103479266412944,22378938747492028,30324114571331276,28622503795829632,35358088876490232⟩,⟨15721370049081742,24146318182975132,24015396575052712,30222522696456792,22378929487052264,28476390003021920,28622494535389868,33791664481013120⟩,⟨14063170181893298,23522434807480760,23093829132226588,29086412008152292,21630211104217412,27718104357540564,27570485269924112,32557471129964504⟩,⟨10436004769607302,23034604124450544,21964996161040556,28390914255673976,17397650974332430,26414757425480912,26204494725563088,31495929754691088⟩,⟨7719187396595838,18670789368881668,18670984246162104,26860525557998328,13670918384640702,25052326219241044,22507708683278220,29295063316510108⟩,⟨4946987257670261,16041379867791898,17655797296174418,24894268150209976,13670914485288554,22270152752491124,22507704783926072,27665461451603452⟩,⟨18101120684,10231324337324710,15114033741332170,23123688946584944,8817222095867094,19048528332071124,19658362208648500,25920492545782912⟩,⟨15557138736,8975946795035521,15114031197350222,22140906622817380,8817219551885146,17793150789781934,19658359664666552,25152130451232328⟩,⟨15301409962,8975946539306747,15114030941621448,22140906367088608,8817219296156372,17793150534053160,19658359408937776,25152130195503552⟩,⟨13062245300,7689184926877162,8124193054360334,21133554853643688,8659355418224007,16506388921623572,16783535410339044,24364559417006032⟩,⟨12959756212,7689184824388074,8124192951871246,15813364816503108,8247005679735932,16086521962241798,16371185671850968,24210701954356832⟩]
private theorem credit : claim92 p_27_25_24_0_0 mn introIndices startCap (flat92 51175857880078016) qs92 = true := by decide +kernel
private theorem amount : price p_27_25_24_0_0 lg 51175857880078016 ≤ 90391473193536067 := by decide +kernel
theorem cert : Cert p_27_25_24_0_0 vx1 90391473193536067 := approve _ lg mn tickets _ success 51175857880078016 qs92 credit amount
theorem total : totalFee p_27_25_24_0_0 90391473193536067 ≤ 93789806010356827 := by decide +kernel
end p_27_25_24_0_0_v
namespace p_27_25_25_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,0,2895660539,0],
![0,0,0,541653093],
![0,58324492804,0,0],
![625158032468,0,19694264416,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,188446864257,8757761302,497654107],
![7148503976310,377138100269,120733247638,1458667702],
![7493402072179,94116027234,29329851887,0],
![28366726412573,481791330829,0,0],
vx44] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx24
  | some i => match i.val with
    | 1 => ![720380497282,55813571758,13372966940,223247958]
    | 3 => ![1438310386282,71800608880,20641795129,147044637]
    | 4 => ![1076206724282,68395936109,16975603250,157266645]
    | 5 => vx24
    | 7 => ![1515229184481,101591102564,15854077796,477364263]
    | 9 => ![1515229174706,101591102564,23178658356,477364263]
    | 10 => vx24
    | 12 => ![2574953663342,121400115106,24376798596,304113363]
    | 13 => vx24
    | 15 => ![2199338162818,111654666528,22153362266,379904883]
    | 16 => ![2724143339171,127693097663,29468438616,255172703]
    | 17 => ![1896196114112,105529651435,18474312705,427541763]
    | 18 => vx24
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt1,rt0,rt4,rt0,rt2,rt81,rt2,rt2,rt92,rt1,rt308,rt2,rt0,rt5,rt1,rt363,rt1,rt253,rt254,(208410967,1229906),rt249,rt122,rt123] [rt15,rt15,rt15,rt15,rt15,rt15,rt33,rt33,rt60,rt60,rt33,rt39,rt39,rt39,rt131,rt39,rt39,rt39,rt131,rt39,rt255,rt10,rt239,rt122,rt123],
quote90 11901 71799769135 6355025394 202924386 1260898 179389238 1455883 [rt0,rt4,rt0,rt1,rt1,rt10,rt2,(162090286,1625457),rt0,rt10,rt0,rt4,rt0,rt4,rt20,rt0,rt0,rt0,rt10,rt464,rt465,rt0,rt1,rt466,rt467] [rt57,rt57,rt4,rt57,rt57,rt57,rt89,rt89,rt235,rt2,rt89,rt66,rt66,rt66,rt213,rt66,rt66,rt66,rt213,rt66,rt468,(119607403,2249721),(140240898,1899449),rt466,rt467],
quote90 11901 68395151855 6486015392 223363142 1145445 168075218 1557091 [rt2,rt2,rt0,rt0,rt0,rt124,rt2,rt93,rt4,(236190782,1072984),rt109,rt0,rt1,rt4,rt0,rt2,rt0,(193455980,1339342),rt5,rt256,rt257,(216233731,1185717),rt350,rt145,rt146] [rt18,rt18,rt18,rt18,rt18,rt18,rt34,rt34,rt61,rt61,rt34,rt40,rt40,rt40,rt132,rt40,rt40,rt40,rt132,rt40,rt258,rt297,rt291,rt145,rt146],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt4,rt0,rt4,rt2,rt2,rt20,rt20,rt19,rt12,rt4,rt14,rt4,rt2,rt59,rt2,rt2,rt1,rt64,rt2,rt65,rt41,rt0,rt78,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt62,rt49,rt16,rt17],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt0,rt2,rt0,rt5,rt4,rt0,rt1,rt90,rt1,rt4,rt14,rt1,rt55,rt2,rt0,rt0,rt0,rt64,rt0,rt259,rt41,rt214,rt347,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt62,rt250,rt16,rt17],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt2,rt0,rt4,rt1,rt1,rt170,rt0,rt91,rt31,rt73,rt14,rt2,rt55,rt1,rt0,rt1,rt1,rt2,rt1,rt260,rt41,rt1,rt1,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt62,rt251,rt16,rt17],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt0,rt5,rt2,rt2,rt4,rt0,rt19,rt0,rt73,rt14,rt2,rt55,rt5,rt5,rt1,rt0,rt2,rt1,rt65,rt41,rt214,rt78,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt62,rt49,rt16,rt17],
quote90 11901 121399302278 3768558489 223640279 1143879 0 0 [rt2,rt2,rt0,rt2,rt0,rt4,rt2,rt2,rt0,rt12,rt0,rt59,rt59,rt4,rt20,rt0,rt0,rt4,rt2,(128675898,2075553),(60770720,4555303),rt2,rt0,rt627,rt628] [rt240,rt240,rt240,rt240,rt240,rt240,rt469,rt469,rt2,(166295379,1577422),rt469,rt176,rt176,rt176,rt629,rt176,rt176,rt176,rt629,rt176,(123284197,2179105),(120557932,2231465),(140950343,1888763),rt627,rt628],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt5,rt0,rt5,rt121,rt0,rt69,rt19,rt0,rt2,rt14,rt5,rt55,rt1,rt0,rt1,rt2,rt64,rt2,rt65,rt41,rt0,rt78,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt62,rt49,rt16,rt17],
quote90 11901 111653863336 3741327117 202924386 1260898 0 0 [rt1,rt0,rt1,rt5,rt1,rt12,rt10,(153842733,1719669),rt2,rt12,(163587661,1608352),rt2,rt1,rt4,rt2,rt4,rt0,rt0,rt1,(122584292,2192547),(53892828,5154318),rt0,(210947217,1215579),rt630,rt631] [rt215,rt215,rt215,rt215,rt215,rt215,rt470,rt470,rt632,rt632,rt470,rt177,rt177,rt177,rt633,rt177,rt177,rt177,rt633,rt177,(109331173,2474218),(117854977,2283377),(139427441,1911703),rt630,rt631],
quote90 0 127692249738 0 202924386 1260898 0 0 [rt5,rt0,rt1,rt0,rt1,rt1,rt0,rt578,rt2,rt1,rt486,rt2,(274714843,906680),rt0,rt2,rt2,rt2,rt1,rt0,rt374,rt487,(233401577,1088740),(218527607,1172759),rt658,rt659] [rt77,rt77,rt77,rt77,rt77,rt77,rt133,rt133,rt222,rt222,rt133,rt10,rt10,rt10,rt223,rt10,rt10,rt10,rt223,rt10,rt488,(122303317,2197944),(144437767,1836230),rt658,rt659],
quote90 11901 105528797627 4793064847 169489037 1540941 0 0 [rt10,rt2,rt2,rt0,rt1,rt1,rt0,(128293779,2082892),rt0,rt2,rt10,rt2,rt10,rt2,rt12,rt2,rt10,rt4,rt20,(112504705,2398528),(48341995,5760330),rt1,rt1,(135895583,1964904),(147632385,1790610)] [rt490,rt490,rt490,rt490,rt490,rt490,(76010827,3614824),(76010827,3614824),(124391593,2157837),(124391593,2157837),(76010827,3614824),rt376,rt376,rt376,(99594577,2728787),rt376,rt376,rt376,(99594577,2728787),rt376,(98070321,2772985),(116156155,2316005),(136907544,1949661),(135895583,1964904),(147632385,1790610)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt4,rt1,rt0,rt0,rt0,rt88,rt69,rt19,rt2,rt73,rt14,rt1,rt55,rt1,rt5,rt5,rt1,rt64,rt2,rt65,rt41,rt214,rt78,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt62,rt49,rt16,rt17],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt0,rt2,rt2,rt0,rt0,rt1,rt19,rt0,rt4,rt14,rt1,rt55,rt0,rt2,rt2,rt1,rt64,rt0,rt65,rt41,rt1,rt1,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt62,rt49,rt16,rt17]]
private theorem success : checkAll p_27_25_25_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨14595692978826542,33175576702150860,31189003807951396,43860244377166072,26861658511955744,39006470706397664,40285295690631792,46521464730964072⟩,⟨14595683989010614,27600058132850244,26663546410192324,36660241245781176,23672498483526224,33343901415216188,34034500176466392,40698223799905584⟩,⟨14595683379018750,23611472816988344,21383855990933464,29471929421853936,19747388902933016,27692564726772256,25990953951270612,32726539031931216⟩,⟨13089820206193878,21514768340087264,21383846732164848,27590972853568932,19747379644164400,25844840160134048,25990944692501996,31160114638125256⟩,⟨11431620289712138,20890884915299820,20462279240045652,26454862115971356,18998661212036464,25086554465359624,24938935377743176,29925921237783576⟩,⟨7804454877426432,20403054232269608,19333446268859604,25759364363493056,14766101082151484,23783207533300000,23572944833382156,28864379862510172⟩,⟨5087637508160097,16039239480446468,16039434357726346,24228975669562576,11039368496204936,22355544007339572,19876158794842460,26663513428074364⟩,⟨2185345763116577,13409830562337464,15056771037994256,22262718844755116,11039365179833684,19638603447036228,19876155478471208,25033912146148604⟩,⟨22998169320,9738012671195820,12482484435877308,20492139641130172,7795958840071618,17533948513098128,17026812903193640,23288943240328068⟩,⟨22265875596,8543166580248539,12482483703583584,19509359129050824,7795958107777894,16339102422150844,17026812170899916,22520582957465704⟩,⟨21999457632,8543166313830575,12482483437165620,19509358862632860,7795957841359930,16339102155732880,17026811904481952,22520582691047740⟩,⟨16733746772,7318444555499818,7717245940396760,18502004322641676,7638090936881379,15114380397402122,15355320143531366,21733008886004020⟩,⟨10670943112,7318438492696158,6836016839475483,14154444661228530,7274367054880832,14743139294507878,14110373223413206,21579145463040248⟩]
private theorem credit : claim92 p_27_25_25_0_0 mn introIndices startCap (flat92 48544308030176280) qs92 = true := by decide +kernel
private theorem amount : price p_27_25_25_0_0 lg 48544308030176280 ≤ 87759923343758835 := by decide +kernel
theorem cert : Cert p_27_25_25_0_0 vx1 87759923343758835 := approve _ lg mn tickets _ success 48544308030176280 qs92 credit amount
theorem total : totalFee p_27_25_25_0_0 87759923343758835 ≤ 91158256160579595 := by decide +kernel
end p_27_25_25_0_0_v
namespace p_27_25_8_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
vx47,
vx0,
vx0,
![625158032468,58324492804,0,541653093],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,188446864257,165089576686,1341944095],
![13029925474470,539909949773,0,0],
![2776609120672,0,0,0],
![28644374814230,413663933324,0,0],
vx25] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx26
  | some i => match i.val with
    | 1 => vx34
    | 3 => ![1438310386283,71025446185,20641795130,176244212]
    | 4 => ![1076206724283,68395936109,16975603502,199951692]
    | 5 => vx26
    | 7 => ![1515229174706,101591303942,15854077506,477363166]
    | 9 => ![1515229174706,101591303942,23178657878,477363166]
    | 10 => vx26
    | 12 => ![2602263565994,115515331998,24270070098,388657077]
    | 13 => vx26
    | 15 => ![2186638344242,111451818003,22042151330,415868557]
    | 16 => vx48
    | 17 => ![2204943245172,107623772878,19882198473,414669897]
    | 18 => vx26
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt2,rt1,rt0,rt2,rt0,rt81,rt0,rt0,rt92,rt1,rt308,rt1,rt1,rt2,rt1,rt363,rt0,rt253,rt254,rt5,rt472,rt114,rt179] [rt15,rt15,rt15,rt15,rt15,rt15,rt33,rt33,rt60,rt60,rt33,rt39,rt39,rt39,rt131,rt39,rt39,rt39,rt131,rt39,rt255,rt114,rt635,rt114,rt179],
quote90 11901 71024661879 6384847042 250671290 991188 176845948 1476954 [rt1,rt1,rt2,rt4,rt0,rt12,rt0,(162090286,1625457),rt4,rt10,rt0,rt0,rt4,rt10,rt4,rt0,rt0,rt0,rt2,rt464,rt465,rt1,rt1,rt473,rt474] [rt57,rt57,rt57,rt57,rt57,rt57,rt89,rt89,rt235,rt235,rt89,rt66,rt66,rt66,rt213,rt66,rt66,rt66,rt213,rt66,rt468,rt636,rt636,rt473,rt474],
quote90 11901 68395151855 6486015392 223363142 1145445 168075218 1557091 [rt2,rt1,rt0,rt1,rt0,rt1,rt4,rt93,rt1,rt1,rt4,rt0,rt0,rt0,rt0,rt4,rt0,rt0,rt1,rt256,rt257,rt1,rt637,rt217,rt218] [rt18,rt18,rt18,rt18,rt18,rt18,rt34,rt34,rt61,rt61,rt34,rt40,rt40,rt40,rt132,rt40,rt40,rt40,rt132,rt40,rt258,rt475,rt475,rt217,rt218],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt2,rt2,rt2,rt0,rt0,rt2,rt2,rt19,rt10,rt4,rt14,rt10,rt4,rt2,rt0,rt0,rt4,rt64,rt1,rt65,rt41,rt0,rt87,rt24,rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt83,rt108,rt24,rt22],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt0,rt0,rt1,rt1,rt1,rt574,rt143,rt90,rt0,rt0,rt14,rt0,rt55,rt4,rt4,rt1,rt0,rt64,rt2,rt259,rt41,rt1,(210915539,1215758),rt24,rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt83,(139406484,1912018),rt24,rt22],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt0,rt1,rt0,rt1,rt2,rt1,rt1,rt91,rt5,rt73,rt14,rt4,rt55,rt5,rt1,rt2,rt5,rt64,rt1,rt260,rt41,rt5,rt576,rt24,rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt83,(144423320,1836448),rt24,rt22],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt2,rt0,rt0,rt0,rt2,rt0,rt19,rt5,rt2,rt14,rt1,rt55,rt5,rt5,rt0,rt0,rt64,rt1,rt65,rt41,rt5,rt1,rt24,rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt83,rt108,rt24,rt22],
quote90 11901 115514524943 4026632133 222661120 1149410 0 0 [rt1,rt1,rt0,rt1,rt0,rt4,rt1,(168542093,1551758),rt0,rt4,rt4,rt20,rt10,rt20,rt10,rt0,rt0,rt2,rt59,rt638,rt639,rt0,rt1,rt310,rt311] [rt150,rt150,rt150,rt4,rt150,rt150,rt219,rt219,rt476,rt2,rt219,rt84,rt84,rt84,rt312,rt84,rt84,rt84,rt312,rt84,rt640,rt477,rt477,rt310,rt311],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt1,rt1,rt5,rt121,rt88,rt0,rt19,rt1,rt73,rt14,rt5,rt55,rt4,rt0,rt5,rt1,rt64,rt1,rt65,rt41,rt5,rt87,rt24,rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt83,rt108,rt24,rt22],
quote90 11901 111451026584 3751015277 202221502 1266722 0 0 [rt1,rt2,rt2,rt0,rt0,rt4,rt12,(153070437,1728491),rt2,rt12,rt596,rt0,rt1,rt2,rt0,rt4,rt0,rt2,rt1,(122279605,2198399),(53660280,5177087),rt1,(217328051,1179535),rt660,rt661] [rt224,rt224,rt224,rt224,rt224,rt224,rt59,rt59,rt662,rt662,rt59,rt183,rt183,rt183,rt663,rt183,rt183,rt183,rt663,rt183,(108859408,2485469),(143644891,1848174),(143644891,1848174),rt660,rt661],
quote90 0 126552603763 0 250671290 991188 0 0 [rt5,rt1,rt5,rt1,rt0,rt0,rt0,rt578,rt2,rt2,rt486,rt2,(274714843,906680),rt2,rt0,rt1,rt1,rt2,rt2,rt374,rt487,rt1,(225023685,1136065),rt315,rt316] [rt77,rt77,rt77,rt77,rt77,rt77,rt133,rt133,rt222,rt222,rt133,rt10,rt10,rt10,rt223,rt10,rt10,rt10,rt223,rt10,rt488,(148731389,1778056),(148731389,1778056),rt315,rt316],
quote90 11901 107622990313 4707469436 182405420 1430895 0 0 [rt10,rt4,rt2,rt2,rt0,rt2,rt0,rt20,rt2,rt1,rt4,rt4,rt20,rt0,rt2,rt0,rt12,rt12,rt2,(116361926,2312053),(53995459,5144270),rt1,(215089758,1192179),(141108360,1886382),(150930313,1752938)] [rt491,rt491,rt491,rt491,rt491,rt491,(87658141,3114673),(87658141,3114673),(143452402,1851073),(143452402,1851073),(87658141,3114673),rt377,rt377,rt377,(111241890,2428646),rt377,rt377,rt377,(111241890,2428646),rt377,(109539377,2469252),(142165471,1870459),(142165471,1870459),(141108360,1886382),(150930313,1752938)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt4,rt0,rt0,rt0,rt2,rt69,rt19,rt0,rt2,rt14,rt5,rt55,rt1,rt5,rt5,rt2,rt64,rt2,rt65,rt41,rt1,rt87,rt24,rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt83,rt108,rt24,rt22],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt4,rt0,rt0,rt0,rt4,rt0,rt19,rt1,rt2,rt14,rt0,rt55,rt0,rt2,rt1,rt0,rt64,rt2,rt65,rt41,rt31,rt87,rt24,rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt83,rt108,rt24,rt22]]
private theorem success : checkAll p_27_25_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17227307292417946,35807191015742268,33820618121542808,46491858690757480,29493272825547152,41638085019989072,42916910004223200,49153079044555480⟩,⟨17227301985603938,30231676129443572,29295164406785656,39291859242374504,26304116480119548,35975519411809512,36666118173059728,43329841796498920⟩,⟨17227301308251278,26243090746220872,24015473920165992,32103547351086464,22379006832165540,30324182656004792,28622571880503136,35358156961163744⟩,⟨15721426567411194,24146374701304584,24015453093382164,30222579214786248,22378986005381712,28476446521351372,28622551053719308,33791720999342572⟩,⟨14063215699836556,23522480325424968,23093874650170800,29086457526096504,21630256622161580,27718149875484776,27570530787868320,32557516647908704⟩,⟨12024872109171446,23034630483428536,21329486127784104,28390940614652004,17397677333310440,26414783784458956,26204521084541088,31495956113669104⟩,⟨7719199418466788,18670801390752608,18670996268033032,26860537579869272,13670930406511634,25073990918129516,22507720705149148,29295075338381056⟩,⟨4946077260765694,16041393539552662,17656041885101490,24894281821970744,13670928157049310,22270166424251904,22507718455686824,27665475123364220⟩,⟨581147425922690,10039210491507406,15114044732386524,23123699937639312,8900540260640524,19020996951406124,19658373199702844,25920503536837280⟩,⟨581146644171366,8878711174101517,15114043950635200,22140919376102368,8900539478889200,17779222342566994,19658372417951520,25152143204517316⟩,⟨581146388411056,8878710918341207,15114043694874890,22140919120342056,8900539223128890,17779222086806684,19658372162191208,25152142948757008⟩,⟨27052633800,7689198917265662,8124207044748834,21133568844032188,8659369408612507,16506402912012072,16783549400727544,24364573407394532⟩,⟨26946454324,7689198811086186,8124206938569358,15813378803201220,8247019666434044,16086535948939910,16371199658549080,24210715941054944⟩]
private theorem credit : claim92 p_27_25_8_0_0 mn introIndices startCap (flat92 51175916549824392) qs92 = true := by decide +kernel
private theorem amount : price p_27_25_8_0_0 lg 51175916549824392 ≤ 91247176863987247 := by decide +kernel
theorem cert : Cert p_27_25_8_0_0 vx1 91247176863987247 := approve _ lg mn tickets _ success 51175916549824392 qs92 credit amount
theorem total : totalFee p_27_25_8_0_0 91247176863987247 ≤ 94645509680808007 := by decide +kernel
end p_27_25_8_0_0_v
namespace p_27_25_9_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,58324492804,3278894710,541653093],
vx0,
![0,0,19311030245,0],
vx20,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,728356814029,165089576686,497654107],
![13029925474470,0,0,844289989],
![2776609120671,0,0,0],
![28644374814230,413663933324,0,0],
![26707074473191,171010967016,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx27
  | some i => match i.val with
    | 1 => vx34
    | 3 => ![1384212744314,70284258369,21690362521,179786171]
    | 4 => ![1076206724283,68395936109,16975603501,199951691]
    | 5 => vx27
    | 7 => ![1515229174706,101591303943,15854077506,477363166]
    | 9 => ![1515229174706,101591303943,23178657878,477363166]
    | 10 => vx27
    | 12 => ![2602263566252,115515331998,24270070097,388657076]
    | 13 => vx27
    | 15 => ![2214800173186,111246767473,21929722217,414024576]
    | 16 => ![2761054264172,124712767188,28604459697,378261876]
    | 17 => ![1897538746383,105469314708,18433794557,434797456]
    | 18 => vx27
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt0,rt0,rt0,rt0,rt0,rt4,rt81,rt0,rt2,rt92,rt1,rt308,rt4,rt0,rt2,rt0,rt2,rt2,rt253,rt254,rt5,rt1,rt114,rt179] [rt15,rt15,rt15,rt15,rt15,rt15,rt33,rt33,rt60,rt60,rt33,rt39,rt39,rt39,rt131,rt39,rt39,rt39,rt131,rt39,rt255,rt114,rt635,rt114,rt179],
quote90 11901 70283472271 6413363735 250671290 991188 174413950 1497103 [rt2,rt1,rt0,rt2,rt1,rt2,rt2,(169372002,1542278),rt2,rt10,rt2,rt10,rt0,rt10,rt10,rt0,rt4,rt0,rt2,(128710907,2074881),(54843433,5061243),rt2,rt1,rt664,rt665] [rt225,rt225,rt225,rt225,rt225,rt225,rt492,rt492,rt666,rt666,rt492,rt12,rt12,rt12,rt667,rt12,rt12,rt12,rt667,rt12,(111259642,2428223),(145252717,1823955),(145252717,1823955),rt664,rt665],
quote90 11901 68395151855 6486015392 223363142 1145445 168075218 1557091 [rt2,rt0,rt4,rt2,rt1,rt124,rt0,rt93,rt4,(236190782,1072984),rt109,rt0,rt1,rt0,rt5,rt0,rt0,(193455980,1339342),rt5,rt256,rt257,rt1,rt1,rt217,rt218] [rt18,rt18,rt18,rt18,rt18,rt18,rt34,rt34,rt61,rt61,rt34,rt40,rt40,rt40,rt132,rt40,rt40,rt40,rt132,rt40,rt258,rt475,rt475,rt217,rt218],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt1,rt0,rt2,rt0,rt4,rt10,rt4,rt19,rt10,rt12,rt14,rt4,rt0,rt10,rt0,rt0,rt0,rt4,rt0,rt65,rt41,rt0,rt1,rt24,rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt83,rt108,rt24,rt22],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt0,rt2,rt1,rt1,rt0,rt0,rt1,rt90,rt0,rt2,rt14,rt0,rt55,rt1,rt2,rt4,rt0,rt64,rt1,rt259,rt41,rt5,(210915539,1215758),rt24,rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt83,(139406484,1912018),rt24,rt22],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt0,rt1,rt0,rt0,rt2,rt170,rt0,rt91,rt1,rt73,rt14,rt0,rt55,rt5,rt0,rt2,rt5,rt64,rt1,rt260,rt41,rt5,rt576,rt24,rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt83,(144423320,1836448),rt24,rt22],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt0,rt2,rt1,rt0,rt2,rt0,rt19,rt5,rt73,rt14,rt0,rt55,rt1,rt5,rt2,rt0,rt2,rt2,rt65,rt41,rt5,rt87,rt24,rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt83,rt108,rt24,rt22],
quote90 11901 115514524943 4026632133 202924386 1260898 0 0 [rt1,rt1,rt2,rt1,rt4,rt12,rt4,(168542093,1551758),rt4,rt4,(192022764,1351216),rt59,rt2,rt10,rt10,rt0,rt0,rt1,rt4,rt638,rt639,rt4,rt4,rt310,rt311] [rt150,rt150,rt150,rt2,rt150,rt4,rt219,rt219,rt476,rt476,rt219,rt84,rt84,rt84,rt312,rt84,rt84,rt84,rt312,rt84,rt640,rt477,rt477,rt310,rt311],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt1,rt1,rt5,rt121,rt88,rt69,rt19,rt0,rt0,rt14,rt5,rt55,rt2,rt0,rt5,rt0,rt2,rt0,rt65,rt41,rt1,rt87,rt24,rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt83,rt108,rt24,rt22],
quote90 11901 111245966357 3760809638 201190038 1275267 0 0 [rt0,rt1,rt0,rt0,rt0,rt4,rt4,(152289676,1737410),rt2,rt10,rt641,rt0,rt2,rt2,rt2,rt10,rt1,rt4,rt1,rt642,rt643,rt0,rt1,rt313,rt493] [rt100,rt100,rt100,rt100,rt100,rt100,rt220,rt220,rt365,rt365,rt220,rt85,rt85,rt85,rt314,rt85,rt85,rt85,rt314,rt85,rt644,rt645,rt645,rt313,rt493],
quote90 0 124711965951 0 250671290 991188 0 0 [rt1,rt0,rt1,rt1,rt5,rt1,rt4,rt622,rt1,rt0,(203228880,1259178),rt2,rt5,rt2,rt4,rt2,rt0,rt1,rt1,(140258532,1899184),(64178408,4306764),rt1,(224128370,1141122),(142763896,1861445),(152062922,1740000)] [rt0,rt0,rt0,rt0,rt0,rt0,rt209,rt209,rt306,rt306,rt209,rt378,rt378,rt378,(132220886,2020258),rt378,rt378,rt378,(132220886,2020258),rt378,(130197297,2050740),(148139623,1784816),(148139623,1784816),(142763896,1861445),(152062922,1740000)],
quote90 11901 105468527518 4795528252 169117308 1545187 0 0 [rt20,rt10,rt4,rt2,rt2,rt1,rt0,rt10,rt2,rt0,(142289175,1868595),rt1,rt10,rt2,rt4,rt0,rt4,rt20,rt4,(112393695,2401176),(48366579,5757410),rt4,(213588821,1200657),rt668,(150304234,1760090)] [rt226,rt226,rt226,rt226,rt226,rt226,rt494,rt494,rt669,rt669,rt494,rt184,rt184,rt184,rt670,rt184,rt184,rt184,rt670,rt184,(98120194,2771539),(141173414,1885403),(141173414,1885403),rt668,(150304234,1760090)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt0,rt1,rt1,rt2,rt0,rt69,rt19,rt2,rt73,rt14,rt31,rt55,rt5,rt1,rt5,rt0,rt64,rt1,rt65,rt41,rt1,rt1,rt24,rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt83,rt108,rt24,rt22],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt1,rt0,rt0,rt0,rt2,rt1,rt19,rt2,rt4,rt14,rt2,rt55,rt0,rt4,rt1,rt2,rt64,rt0,rt65,rt41,rt5,rt1,rt24,rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt83,rt108,rt24,rt22]]
private theorem success : checkAll p_27_25_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨14595749207384340,33175632930708660,31189060036509192,43860300605723872,26861714740513540,39006526934955464,40285351919189600,46521520959521872⟩,⟨14595744386987792,27600118530827424,26663606808169504,36660301643758352,23672558881503400,33343961813193368,34034560574443580,40698284197882768⟩,⟨14595743709902416,23611533147872008,21383916321817128,29471989752737600,19747449233816680,27692625057655924,25991014282154276,32726599362814880⟩,⟨13089868969296008,21514817103189396,21383895495266976,27591021616671060,19747428407266528,25844888923236184,25990993455604124,31160163401227376⟩,⟨11431658101657670,20890922727245256,20462317051991088,26454899927916796,18998699023981904,25086592277305064,24938973189688608,29925959049728980⟩,⟨7804491781982006,20403091136825220,19333483173415204,25759401268048648,14766137986707092,23783244437855560,23572981737937748,28864416767065736⟩,⟨5087660072204238,16039262044489738,16039456921770514,24228998233606748,11039391060249112,22442451571866964,19876181358886628,26663535992118512⟩,⟨2314537915275416,13409854194062322,15024502539611484,22262742476480672,11039388811559240,19638627078761844,19876179110196756,25033935777874132⟩,⟨43949504048,9738033622530548,12482505387212056,20492160592464788,7795979791406352,17533969464432850,17026833854528388,23288964191662792⟩,⟨43230491968,8543187544864911,12482504668199976,19509380093667096,7795979072394272,16339123386767214,17026833135516308,22520603922082072⟩,⟨43095899206,8543187410272149,12482504533607214,19509379959074336,7795978937801510,16339123252174452,17026833000923546,22520603787489312⟩,⟨40183576996,7318468005330042,7717269390226984,18502027772471844,7638114386711603,15114403847232346,15355343593361590,21733032335834248⟩,⟨22932156096,7318450753909142,6836029100688467,14154456922441514,7274379316093816,14743151555720862,14110385484626190,21579157724253232⟩]
private theorem credit : claim92 p_27_25_9_0_0 mn introIndices startCap (flat92 48544358464790784) qs92 = true := by decide +kernel
private theorem amount : price p_27_25_9_0_0 lg 48544358464790784 ≤ 88615618779149898 := by decide +kernel
theorem cert : Cert p_27_25_9_0_0 vx1 88615618779149898 := approve _ lg mn tickets _ success 48544358464790784 qs92 credit amount
theorem total : totalFee p_27_25_9_0_0 88615618779149898 ≤ 92013951595970658 := by decide +kernel
end p_27_25_9_0_0_v
namespace p_27_26_24_0_0_v
private def lg : Ledger := ⟨vx1,vx8,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![372382353937,76989966246,14601528719,481633385],
vx0,
![0,52141714139,0,516936234],
vx0,
![0,0,8115787118,0],
![669266847556,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,566742749157,130637385964,509244035],
![7215454523885,0,0,1404947889],
![7509115375728,82322216303,29073218783,0],
![28337053504649,493537519614,0,0],
![26838815956501,162452308189,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx28
  | some i => match i.val with
    | 1 => ![720380592705,55813571757,13372967084,223247960]
    | 3 => ![1388992477705,71164252016,21597716978,148791836]
    | 4 => ![1048627930197,69665670846,17410815427,152906172]
    | 5 => ![1200800420027,92901069150,14771335703,497108690]
    | 7 => vx28
    | 9 => ![1297865208577,94911298542,17060285579,480150780]
    | 10 => vx28
    | 12 => ![2095343369445,109908353567,24255164216,363515760]
    | 13 => vx28
    | 15 => ![1966635971744,102366021192,21004903509,422174180]
    | 16 => ![2377436892435,125762967314,29341047403,240211460]
    | 17 => ![1951064397744,102555047733,21100014494,420703960]
    | 18 => vx28
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt2,rt0,rt1,rt0,rt589,rt2,rt566,rt4,rt2,rt423,rt2,(177808207,1468982),rt1,rt2,rt1,rt0,rt2,rt0,(102782763,2636339),(41101787,6799224),(207978396,1232349),(204379534,1252678),(134876228,1980259),(146935010,1798614)] [rt75,rt75,rt75,rt75,rt75,rt75,rt125,rt125,rt198,rt198,rt125,rt164,rt164,rt164,rt590,rt164,rt164,rt164,rt590,rt164,(83382273,3284867),rt10,(135086473,1977092),(134876228,1980259),(146935010,1798614)],
quote90 11901 71163399204 6379509231 250671290 991188 177301175 1473182 [rt0,rt0,rt2,rt0,rt0,rt12,rt0,rt2,rt2,rt2,(158362454,1668040),rt59,rt0,rt10,rt10,rt1,rt2,rt2,rt2,(125316326,2140077),(53344737,5207983),rt4,(212902591,1204534),(136866678,1950276),(148296745,1783021)] [rt126,rt126,rt126,rt126,rt126,rt126,rt244,rt244,rt2,rt2,rt244,rt165,rt165,rt165,rt591,rt165,rt165,rt165,rt591,rt165,(108219272,2500737),(119430902,2253111),(140719863,1892235),(136866678,1950276),(148296745,1783021)],
quote90 11901 69664889316 6437163232 229089618 1113097 172384249 1513918 [rt0,rt0,rt0,rt0,rt2,rt1,rt0,(232206819,1095489),rt0,rt0,(134342378,1988301),rt1,rt0,rt1,rt1,rt4,rt0,rt0,rt1,(113845362,2366553),(47112325,5914940),(215194848,1191585),rt1,(135853417,1965539),(147603538,1790940)] [rt127,rt127,rt127,rt127,rt127,rt127,rt245,rt245,rt424,rt424,rt245,rt166,rt166,rt166,rt592,rt166,rt166,rt166,rt592,rt166,(95575718,2845321),(117938959,2281765),(137852122,1935432),(135853417,1965539),(147603538,1790940)],
quote90 11901 92900276882 5421386901 135516770 1970611 0 0 [rt0,rt5,rt0,rt0,rt1,rt4,rt4,rt0,rt12,rt10,rt425,rt2,rt0,rt20,rt2,rt1,rt1,(161443456,1632846),rt0,(102708578,2638490),(41061480,6805934),rt1,rt1,(134869675,1980358),(146930526,1798681)] [rt76,rt76,rt76,rt76,rt76,rt76,rt128,rt128,rt199,rt199,rt128,rt167,rt167,rt167,rt593,rt167,rt167,rt167,rt593,rt167,(83300505,3288203),(115146510,2335520),(135067926,1977372),(134869675,1980358),(146930526,1798681)],
quote90 11901 92503130820 5323931673 131413989 2032412 0 0 [rt1,rt2,rt0,rt5,rt0,rt129,rt5,rt0,rt0,rt0,rt79,rt0,rt0,rt1,rt5,rt1,rt0,rt272,rt0,rt237,rt238,(207130760,1237137),rt78,rt16,rt17] [rt13,rt13,rt13,rt13,rt13,rt13,rt30,rt30,rt43,rt43,rt30,rt32,rt32,rt32,rt119,rt32,rt32,rt32,rt119,rt32,rt32,rt579,rt49,rt16,rt17],
quote90 11901 94910452274 5314035763 156516312 1689129 0 0 [rt0,rt0,rt2,rt0,rt0,(196095162,1317477),rt1,rt0,rt1,rt4,(117872092,2283049),rt0,rt2,rt1,rt0,rt2,rt5,(168431562,1553020),rt5,(108979674,2482601),(42838833,6518291),(210063951,1220569),rt0,(135158636,1976005),(147128214,1796369)] [rt200,rt200,rt200,rt200,rt200,rt200,rt426,rt426,rt594,rt594,rt426,rt140,rt140,rt140,rt595,rt140,rt140,rt140,rt595,rt140,rt140,(115744659,2323908),(136635700,1953756),(135158636,1976005),(147128214,1796369)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt1,rt0,rt0,rt0,rt2,rt129,rt1,rt2,rt0,rt0,rt79,rt2,rt271,rt1,(324924948,730202),rt4,rt0,rt4,rt1,rt237,rt238,(207130760,1237137),rt78,rt16,rt17] [rt13,rt13,rt13,rt13,rt13,rt13,rt30,rt30,rt43,rt43,rt30,rt32,rt32,rt32,rt119,rt32,rt32,rt32,rt119,rt32,rt32,rt579,rt49,rt16,rt17],
quote90 11901 109907494993 4272525319 222524373 1150183 0 0 [rt2,rt4,rt0,rt4,rt0,rt4,rt1,rt1,rt0,rt10,rt2,rt20,rt12,rt4,rt10,rt0,rt1,rt1,rt12,(128691670,2075250),(57441449,4827149),rt2,rt2,(137532719,1940244),(148752406,1777816)] [rt580,rt580,rt580,rt2,rt580,rt580,(93093616,2926358),(93093616,2926358),(185097929,1408588),rt0,(93093616,2926358),rt379,rt379,rt379,(118341347,2274036),rt379,rt379,rt379,(118341347,2274036),rt379,(116530179,2308821),(119904176,2244021),(141563699,1879524),(137532719,1940244),(148752406,1777816)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt1,rt1,rt5,rt1,rt2,rt5,rt0,rt0,rt168,rt79,rt5,rt271,rt1,rt2,rt5,rt0,rt272,rt0,rt237,rt238,rt1,rt78,rt16,rt17] [rt13,rt13,rt13,rt13,rt13,rt13,rt30,rt30,rt43,rt43,rt30,rt32,rt32,rt32,rt119,rt32,rt32,rt32,rt119,rt32,rt32,rt579,rt49,rt16,rt17],
quote90 11901 102365173543 4184985951 192705466 1345560 0 0 [rt10,rt2,rt0,rt1,rt1,rt4,rt4,rt0,rt12,rt2,rt4,rt2,rt2,rt2,rt2,rt4,rt2,rt1,rt1,(119786846,2246274),(55084687,5037621),rt1,(210811130,1216348),(137149558,1946015),(148490273,1780811)] [rt495,rt495,rt495,rt495,rt495,rt495,(88238196,3094577),(88238196,3094577),(175443903,1488570),rt2,(88238196,3094577),rt380,rt380,rt380,(113485927,2375126),rt380,rt380,rt380,(113485927,2375126),rt380,(111749069,2416550),(117812269,2284198),(139337493,1913058),(137149558,1946015),(148490273,1780811)],
quote90 0 125762145964 0 250671290 991188 0 0 [rt5,rt1,rt31,rt1,rt1,rt2,rt0,rt5,rt0,rt1,(194059215,1334345),rt0,rt5,rt0,rt0,rt1,rt1,rt2,rt0,rt374,(62606861,4417434),rt1,(219449621,1167551),(138372508,1927594),(149326934,1771253)] [rt496,rt496,rt496,rt496,rt496,rt496,(103735441,2608714),(103735441,2608714),(206257057,1242073),(206257057,1242073),(103735441,2608714),rt10,rt10,rt10,(128983172,2069652),rt10,rt10,rt10,(128983172,2069652),rt10,(127009135,2107565),(124301555,2159566),(145047181,1827051),(138372508,1927594),(149326934,1771253)],
quote90 11901 102554204829 4914644631 193578039 1338331 0 0 [rt10,rt2,rt12,rt0,rt2,rt1,rt1,rt4,rt1,rt1,rt12,rt0,rt10,rt1,rt10,rt1,rt12,rt4,rt4,(120047423,2241270),(54799555,5065539),rt2,rt0,(137103202,1946714),(148458559,1781173)] [rt497,rt497,rt497,rt497,rt497,rt497,(87650766,3114929),(87650766,3114929),(174275916,1498246),rt0,(87650766,3114929),rt381,rt381,rt381,(112898496,2389136),rt381,rt381,rt381,(112898496,2389136),rt381,(111170629,2430346),(117864698,2283191),(139402638,1912076),(137103202,1946714),(148458559,1781173)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt0,rt2,rt1,rt2,rt2,rt5,rt246,rt1,rt0,rt79,rt5,rt271,rt5,rt5,rt1,rt0,rt272,rt0,rt237,rt238,(207130760,1237137),rt78,rt16,rt17] [rt13,rt13,rt13,rt13,rt13,rt13,rt30,rt30,rt43,rt43,rt30,rt32,rt32,rt32,rt119,rt32,rt32,rt32,rt119,rt32,rt32,rt579,rt49,rt16,rt17],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt1,rt0,rt2,rt4,rt0,rt129,rt5,rt246,rt1,rt2,rt79,rt0,rt271,rt5,rt2,rt1,rt2,rt272,rt2,rt237,rt238,rt1,rt78,rt16,rt17] [rt13,rt13,rt13,rt13,rt13,rt13,rt30,rt30,rt43,rt43,rt30,rt32,rt32,rt32,rt119,rt32,rt32,rt32,rt119,rt32,rt32,rt579,rt49,rt16,rt17]]
private theorem success : checkAll p_27_26_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨15755298864491786,34335182587816108,32348609693616640,45019850262831320,28021264397620984,40166076592062904,41444901576297048,47681070616629320⟩,⟨15755289716561806,28759663860401436,27823152137743520,37819846973332368,24832104211077412,34503507142767384,35194105904017588,41857829527456784⟩,⟨15755289467654490,25052953641753608,22543462079569204,30631535510489680,20906994991568752,28852170815408000,27150560039906360,33886145120566956⟩,⟨15755289319687466,22890706011437952,22543461931602180,28750588053006268,20906994843601728,27004455359571384,27150559891939336,32319729837562584⟩,⟨15369878795606896,22381033234987572,21789220374667264,27648756355768704,20511486409963256,26269787376035716,26123429578524008,31087993142753172⟩,⟨12595380848028964,22381032836536308,20245319907159132,26990290567219800,17203390301132812,25771228754373156,24853329360262980,30037585426508072⟩,⟨8816617944927428,19460820462694872,18059611765875448,25673348519778024,13881423075765578,24531228100793348,21583383700601920,28078552382950256⟩,⟨6138541215784947,16905213254133676,17074524025660854,23845335655454780,13881416937903790,21974275768111372,21583377562740132,26519100151191312⟩,⟨20424786156,10146794526935924,14887325921344482,22457309632849368,8236891671873411,18383665774023176,19051511208107216,25003821405429372⟩,⟨17260318224,8901788405149002,14887322756876550,21528474111141572,8236888507405479,17138659652236254,19051508043639284,24273473431474056⟩,⟨17040947758,8901788185778536,14887322537506084,21528473891771104,8236888288035013,17138659432865788,19051507824268816,24273473212103592⟩,⟨11889113804,7625655002692617,7914179897988936,20576415573766296,8089487814545935,15862526249779870,16003655823421066,23524864630545072⟩,⟨11786712352,7625654900291165,7914179795587484,15539822909166296,7704274572838191,15470294183231404,15618442581713322,23384462192106536⟩]
private theorem credit : claim92 p_27_26_24_0_0 mn introIndices startCap (flat92 49703915412171096) qs92 = true := by decide +kernel
private theorem amount : price p_27_26_24_0_0 lg 49703915412171096 ≤ 87368192064566792 := by decide +kernel
theorem cert : Cert p_27_26_24_0_0 vx1 87368192064566792 := approve _ lg mn tickets _ success 49703915412171096 qs92 credit amount
theorem total : totalFee p_27_26_24_0_0 87368192064566792 ≤ 90804464541449252 := by decide +kernel
end p_27_26_24_0_0_v
namespace p_27_27_0_0_0_v
private def lg : Ledger := ⟨vx1,vx8,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![372382353937,76989966246,83502593,481633385],
![0,0,14518026126,0],
vx0,
![0,84499250817,0,399467792],
vx0,
![1675260808506,0,11103719868,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,600135445662,1959647977,2031660366],
![9452740975873,0,125689833397,0],
![35441685375678,100528911134,41411744063,0],
![0,410620676579,0,0],
![26577749408261,161412223210,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx29
  | some i => match i.val with
    | 1 => ![720380592706,55813587534,13372966705,223247960]
    | 3 => ![1388992477706,71164218218,21597716933,148791836]
    | 4 => ![1048627938030,69665670846,17410815427,152906172]
    | 5 => ![1200800436929,92831418588,14771335703,497108996]
    | 7 => vx29
    | 9 => ![1313785939276,94153643679,16185217481,484254840]
    | 10 => vx29
    | 12 => ![2016005039745,111334232854,24799353088,327059560]
    | 13 => vx29
    | 15 => ![1776618196397,107662696685,21854602774,360651240]
    | 16 => ![2380115102866,123407541234,29278356754,239937830]
    | 17 => ![1746702098153,99614713973,19620611514,434287800]
    | 18 => vx29
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt0,rt0,rt0,rt1,rt589,rt1,rt0,rt4,(180456354,1447042),rt423,rt0,rt1,rt2,rt1,rt4,rt0,(234027701,1085203),rt0,(110968880,2435158),(59522536,4654012),rt0,(217165599,1180453),(143327292,1852958),(152184970,1738606)] [rt75,rt75,rt75,rt75,rt75,rt75,rt125,rt125,rt198,rt198,rt125,rt382,rt382,rt382,(122628820,2191692),rt382,rt382,rt382,(122628820,2191692),rt382,(89623511,3046582),rt10,(143537517,1849791),(143327292,1852958),(152184970,1738606)],
quote90 11901 71163399204 6379509231 250671290 991188 177301175 1473182 [rt1,rt1,rt0,rt0,rt5,rt4,rt1,rt2,rt1,rt10,(158362454,1668040),rt4,rt0,rt12,rt4,rt2,rt0,rt2,rt4,(133502443,2000953),(71765486,3837701),rt0,rt0,(145317742,1822975),(153546705,1723051)] [rt126,rt126,rt126,rt126,rt126,rt126,rt244,rt244,(168316530,1554334),(168316530,1554334),rt244,rt383,rt383,rt383,(147851847,1788103),rt383,rt383,rt383,(147851847,1788103),rt383,(108057810,2504588),(120182263,2238680),(149170908,1773036),(145317742,1822975),(153546705,1723051)],
quote90 11901 69664889316 6437163232 229089618 1113097 172384249 1513918 [rt0,rt0,rt2,rt2,rt1,(216508680,1184164),rt1,(232206819,1095489),rt0,rt0,(134342378,1988301),rt1,rt0,rt1,rt0,rt2,rt1,rt1,rt1,(122031479,2203165),(65533075,4211367),rt0,(221349898,1156817),(144304481,1838238),(152853498,1730969)] [rt127,rt127,rt127,rt127,rt127,rt127,rt245,rt245,rt424,rt424,rt245,rt384,rt384,rt384,(135011781,1978217),rt384,rt384,rt384,(135011781,1978217),rt384,(98673622,2755492),(117938959,2281765),(146303167,1808131),(144304481,1838238),(152853498,1730969)],
quote90 11901 92830635241 5424153274 135516770 1970611 0 0 [rt1,rt0,rt1,rt4,rt4,rt10,rt20,rt0,rt10,rt10,rt425,rt59,rt2,rt2,rt0,rt1,rt1,rt1,rt2,(110894695,2436927),(59482230,4657200),rt2,rt4,(143320739,1853057),(152180486,1738657)] [rt76,rt76,rt76,rt76,rt76,rt76,rt128,rt128,rt199,rt199,rt128,rt385,rt385,rt385,(122545780,2193287),rt385,rt385,rt385,(122545780,2193287),rt385,(89562822,3048685),(115153352,2335357),(143518971,1850071),(143320739,1853057),(152180486,1738657)],
quote90 11901 92503130820 5323931673 131413989 2032412 0 0 [rt0,rt1,rt1,rt5,rt0,rt129,rt0,rt0,rt0,rt168,rt79,rt1,rt5,rt2,rt0,rt1,rt0,(231251923,1100883),rt0,rt581,rt582,rt5,rt130,rt28,rt25] [rt13,rt13,rt13,rt13,rt13,rt13,rt30,rt30,rt43,rt43,rt30,rt72,rt72,rt72,rt242,rt72,rt72,rt72,rt242,rt72,rt72,rt583,rt74,rt28,rt25],
quote90 11901 94152827535 5344340141 148488164 1780835 0 0 [rt0,rt1,rt2,rt0,rt0,(186036908,1400808),rt1,rt0,rt5,rt0,(118995634,2261470),rt1,rt0,rt1,rt1,rt0,rt5,rt1,rt5,(114768344,2344539),(61551104,4493588),rt0,(218602702,1172335),(143657096,1847990),(152410599,1736028)] [rt498,rt498,rt498,rt498,rt498,rt498,(63609783,4346808),(63609783,4346808),(126475258,2117818),(126475258,2117818),(63609783,4346808),rt317,rt317,rt317,(126808093,2111426),rt317,rt317,rt317,(126808093,2111426),rt317,rt317,(115598273,2326719),(144487383,1835483),(143657096,1847990),(152410599,1736028)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt1,rt2,rt2,rt0,rt2,rt129,rt2,rt0,rt5,rt168,rt79,rt2,rt1,rt5,rt1,rt1,rt2,rt0,rt1,rt581,rt582,rt5,rt130,rt28,rt25] [rt13,rt13,rt13,rt13,rt13,rt13,rt30,rt30,rt43,rt43,rt30,rt72,rt72,rt72,rt242,rt72,rt72,rt72,rt242,rt72,rt72,rt583,rt74,rt28,rt25],
quote90 11901 111333363040 4209994667 202924386 1260898 0 0 [rt2,rt2,rt1,rt0,rt4,rt20,rt0,rt1,rt0,rt12,rt2,rt2,rt20,rt4,rt4,rt0,rt2,rt2,rt4,(138368716,1927651),(74409433,3693330),rt0,rt1,(145747593,1816500),(153840781,1719691)] [rt671,rt671,rt2,rt2,rt671,rt671,(90100618,3030052),(90100618,3030052),rt2,rt2,(90100618,3030052),rt386,rt386,rt386,(153298929,1725881),rt386,rt386,rt386,rt4,rt386,(112038820,2409639),(121204322,2219051),(150387476,1759139),(145747593,1816500),(153840781,1719691)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt1,rt2,rt1,rt569,rt2,rt1,rt0,rt1,rt2,rt79,rt1,rt1,rt2,rt2,rt5,rt1,rt1,rt4,rt581,rt582,rt0,rt130,rt28,rt25] [rt13,rt13,rt13,rt13,rt13,rt13,rt30,rt30,rt43,rt43,rt30,rt72,rt72,rt72,rt242,rt72,rt72,rt72,rt242,rt72,rt72,rt583,rt74,rt28,rt25],
quote90 11901 107661901895 3931996522 200500870 1280977 0 0 [rt2,rt1,rt2,rt1,rt0,rt0,rt4,rt2,rt2,rt10,(151658470,1744620),rt2,rt0,rt4,rt1,rt10,rt0,rt0,rt0,(130300906,2049179),(70026025,3932684),rt2,(224477713,1139149),(145034942,1827235),rt25] [rt499,rt499,rt499,rt499,rt499,rt499,(81069885,3379204),(81069885,3379204),rt2,(161191158,1635728),(81069885,3379204),rt387,rt387,rt387,(144268195,1838785),rt387,rt387,rt387,(144268195,1838785),rt387,(105438691,2567054),(120006315,2242059),(148370524,1782178),(145034942,1827235),rt25],
quote90 0 123406753364 0 250671290 991188 0 0 [rt31,rt0,rt1,rt4,rt5,rt0,rt2,rt0,rt1,rt1,(194248227,1332779),rt1,rt5,rt0,rt1,rt0,rt0,rt5,rt1,(150639957,1756255),(81076653,3378928),rt1,rt1,(146831545,1800172),(154582349,1711220)] [rt201,rt201,rt201,rt201,rt201,rt201,rt428,rt428,(206457950,1240938),rt1,rt428,rt388,rt388,rt388,(167034789,1568976),rt388,rt388,rt388,(167034789,1568976),rt388,(122077700,2202277),(125091078,2144403),(153455287,1724095),(146831545,1800172),(154582349,1711220)],
quote90 11901 99613903564 5034822826 180005538 1450777 0 0 [rt4,rt12,rt20,rt0,rt1,rt1,rt1,rt10,rt1,rt1,rt20,rt0,rt2,rt4,rt12,rt0,rt4,rt4,rt4,(124180382,2161893),(69478232,3965513),rt4,rt1,(144945882,1828577),rt25] [rt500,rt500,rt500,rt500,rt500,rt500,(79941316,3428324),(79941316,3428324),rt2,rt2,(79941316,3428324),rt389,rt389,rt389,(143139627,1855785),rt389,rt389,rt389,(143139627,1855785),rt389,(104613874,2586727),(117380235,2292495),(146840393,1800039),(144945882,1828577),rt25],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt2,rt2,rt0,rt1,rt0,rt2,rt1,rt246,rt0,rt168,rt79,rt5,rt1,rt5,rt0,rt5,rt0,rt0,rt0,rt581,rt582,rt1,rt1,rt28,rt25] [rt13,rt13,rt13,rt13,rt13,rt13,rt30,rt30,rt43,rt43,rt30,rt72,rt72,rt72,rt242,rt72,rt72,rt72,rt242,rt72,rt72,rt583,rt74,rt28,rt25],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt2,rt0,rt5,rt1,rt129,rt0,rt246,rt2,rt168,rt79,rt0,rt5,rt2,rt0,rt1,rt0,rt1,rt2,rt581,rt582,rt5,rt130,rt28,rt25] [rt13,rt13,rt13,rt13,rt13,rt13,rt30,rt30,rt43,rt43,rt30,rt72,rt72,rt72,rt242,rt72,rt72,rt72,rt242,rt72,rt72,rt583,rt74,rt28,rt25]]
private theorem success : checkAll p_27_27_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨13707791664278660,32287675387602976,30301102493403516,42972343062618192,25973757197407860,38118569391849776,39397394376083912,45633563416416192⟩,⟨13707786411734220,26712160555573848,25775648832915932,35772343668504784,22784600906249828,32456003837939796,33146602599190004,39810326222629192⟩,⟨13707786129787312,23005450303886432,20495958741702024,28584032172622496,18859491653701576,26804667477540824,25103056702039168,31838641782699780⟩,⟨13707785933548176,20843202625298660,20495958545462888,26703084666866968,18859491457462440,24956951973432096,25103056505800032,30272226451423292⟩,⟨13322375353960740,20333529793341412,19741716933021100,25601252914122528,18463982968317096,24222283934389552,24075926136877836,29040489701107036⟩,⟨8694171428102961,20333529345796032,18939298788093172,24942787076479508,15155886810392554,23723725263632872,22805825869522724,27990081935767804⟩,⟨4236611999587029,18213473100981660,16012115606694608,23625852360597156,11833926916584740,22483731941612488,19535887541421080,26031056223769396⟩,⟨4236604312563597,14857715545791216,14990636116038084,21797837947112272,11833919229561308,19926778059768876,19535879854397648,24471602442848816⟩,⟨22101617896,9709306519175688,12839826803556844,20409810515061716,7449381201576361,17158665619134154,17004012090319588,22956322287641720⟩,⟨21358782360,8517982534922017,12839826060721308,19480977414986320,7449380458740825,15967341634880486,17004011347484052,22225976735318804⟩,⟨21194907454,8517982371047111,12839825896846402,19480977251111416,7449380294865919,15967341471005580,17004011183609146,22225976571443896⟩,⟨19192979304,7296874046665374,6945486235821868,18528922083012408,7301982971282651,14746233146623842,14247450014125216,21477371139791184⟩,⟨19086926896,7296873940612966,6945486129769460,14242340983455532,6954270304358655,14391501654859124,13899737347201220,21336968697701692⟩]
private theorem credit : claim92 p_27_27_0_0_0 mn introIndices startCap (flat92 47656410923606456) qs92 = true := by decide +kernel
private theorem amount : price p_27_27_0_0_0 lg 47656410923606456 ≤ 89189809540025092 := by decide +kernel
theorem cert : Cert p_27_27_0_0_0 vx1 89189809540025092 := approve _ lg mn tickets _ success 47656410923606456 qs92 credit amount
theorem total : totalFee p_27_27_0_0_0 89189809540025092 ≤ 92588142356845852 := by decide +kernel
end p_27_27_0_0_0_v
namespace p_27_27_11_0_0_v
private def lg : Ledger := ⟨vx1,vx49,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![606934013800,97586973766,20047310753,534748284],
vx0,
![0,40772173886,0,0],
vx0,
![0,0,0,605766587],
![569129253180,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,733360673199,169878688898,1103082568],
![13363639875199,0,0,0],
![2256363402305,0,0,0],
![29116133788388,412700969167,0,0],
![26707074473190,149765683629,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![876597099560,80683800028,13437274127,550525084]
  | some i => match i.val with
    | 1 => ![720380380651,55813542330,13372966967,223248482]
    | 3 => ![1414461615541,70698701022,21104049487,177805982]
    | 4 => ![1167781083901,64296752550,15530491351,193956502]
    | 5 => ![1077512583938,87752592950,17791357857,537370484]
    | 7 => ![961643457938,84011962770,15845858027,544956644]
    | 9 => ![1236114912938,93819001214,20454368962,526986964]
    | 10 => ![834646798938,80346020555,13094769807,562986998]
    | 12 => ![1917544062320,101380231706,23384115427,482372284]
    | 13 => ![860211695938,80346020555,13094769807,562986998]
    | 15 => ![1642439972208,95550616768,22756238047,500384304]
    | 16 => ![2877495015938,128799089872,39699700203,419523664]
    | 17 => ![1298604175758,83620106400,15628642877,522896044]
    | 18 => ![895455675938,80350246178,13101302619,562676874]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt4,rt2,rt1,rt4,(196661232,1312787),(124694479,2152020),rt0,(171350243,1522485),rt2,rt2,(99134036,2742141),rt1,rt4,rt1,rt0,rt0,rt0,(142106446,1871348),rt1,(91562348,2979410),(36143311,7749842),rt5,(210672417,1217131),rt24,rt22] [rt134,rt134,rt134,rt134,rt134,rt134,rt261,rt261,rt501,rt501,rt261,rt110,rt110,rt110,(74462748,3690418),rt110,rt110,rt110,(74462748,3690418),rt110,rt110,rt24,(139245791,1914439),rt24,rt22],
quote90 11901 70697913209 6397418443 250671290 991188 175773817 1485836 [rt0,rt1,rt4,rt1,rt0,rt4,rt0,rt2,rt2,rt4,(148116480,1785080),rt59,rt1,rt10,rt12,rt0,rt2,rt0,rt4,(112743396,2392835),(48852628,5699692),rt4,rt1,(141121361,1886187),(150939207,1752836)] [rt502,rt502,rt502,rt502,rt502,rt502,(79176494,3464615),(79176494,3464615),rt0,rt2,(79176494,3464615),rt390,rt390,rt390,(100646588,2698282),rt390,rt390,rt390,(100646588,2698282),rt390,(99106232,2742947),(144541053,1834675),(144541053,1834675),(141121361,1886187),(150939207,1752836)],
quote90 11901 64295969572 6643728238 204348513 1252854 153767181 1720532 [rt1,rt1,rt0,rt0,rt0,(178511318,1463157),rt2,rt1,rt2,rt2,(130707832,2043049),rt2,rt4,rt2,rt0,rt0,rt1,(174316720,1497908),rt1,(97473374,2790295),(44335662,6293035),rt1,rt0,(140386996,1897249),(150436803,1758575)] [rt20,rt20,rt20,rt20,rt20,rt20,(69870604,3941171),(69870604,3941171),rt0,rt4,(69870604,3941171),rt391,rt391,rt391,(91340698,2987089),rt391,rt391,rt391,(91340698,2987089),rt391,(89942765,3035521),(140723547,1892179),(140723547,1892179),(140386996,1897249),(150436803,1758575)],
quote90 11901 87751807892 5625899349 144632543 1833296 0 0 [rt4,rt0,rt0,rt4,rt1,rt4,rt4,rt0,rt2,rt2,(118874132,2263804),rt2,(178515186,1463125),rt10,rt2,rt0,rt1,(162244471,1623696),rt0,(103667529,2610684),(41265210,6772023),rt0,(215251061,1191268),(139887805,1904768),(150095289,1762476)] [rt503,rt503,rt503,rt503,rt503,rt503,(63544833,4351381),(63544833,4351381),(170697857,1527890),(170697857,1527890),(63544833,4351381),rt318,rt318,rt318,(85014927,3218260),rt318,rt318,rt318,(85014927,3218260),rt318,rt318,(141591103,1879111),(142272086,1868853),(139887805,1904768),(150095289,1762476)],
quote90 11901 84011173754 5671154861 129079634 2067799 0 0 [rt4,rt2,rt1,(266235680,936482),rt1,(150303732,1760095),rt31,(191336581,1356901),rt1,(179676665,1453502),(110697056,2441641),rt1,(169336703,1542681),rt0,rt0,rt0,rt1,(153902558,1718986),rt2,(98337391,2765241),(39143531,7144174),rt5,(213234998,1202656),(139542864,1909964),(149859303,1765172)] [rt504,rt504,rt504,rt504,rt504,rt504,(59173731,4681597),(59173731,4681597),(158955947,1661261),(158955947,1661261),(59173731,4681597),rt319,rt319,rt319,(80643825,3396586),rt319,rt319,rt319,(80643825,3396586),rt319,rt319,(140540593,1894935),(140939552,1888925),(139542864,1909964),(149859303,1765172)],
quote90 11901 93818213444 5357724435 165921447 1581694 0 0 [rt0,rt1,rt0,rt0,rt2,rt0,rt1,rt2,rt5,rt1,(130066958,2052703),rt1,rt0,rt5,rt0,rt1,rt5,rt2,rt1,(110963449,2435287),(44169377,6316581),rt5,(218010658,1175680),(140359962,1897656),(150418308,1758786)] [rt505,rt505,rt505,rt505,rt505,rt505,(69528021,3962413),(69528021,3962413),rt2,rt0,(69528021,3962413),rt320,rt320,rt320,(90998115,2998958),rt320,rt320,rt320,(90998115,2998958),rt320,rt320,(143029047,1857450),(144096066,1841378),(140359962,1897656),(150418308,1758786)],
quote90 11901 80344931026 6026267517 112033097 2409776 0 0 [rt0,rt1,rt4,rt2,rt0,rt4,rt0,rt4,rt1,(165129506,1590740),(101734692,2666730),rt2,(159276761,1657596),rt1,rt5,rt2,rt0,(144759527,1831384),rt0,(90800163,3005816),(36818095,7605728),rt5,rt0,rt24,(149600654,1768127)] [rt67,rt67,rt67,rt67,rt67,rt67,rt262,rt262,rt584,rt584,rt262,rt110,rt110,rt110,(75852943,3622316),rt110,rt110,rt110,(75852943,3622316),rt110,(74692044,3677898),rt108,rt108,rt24,(149600654,1768127)],
quote90 11901 101379447433 4646518111 214533096 1195323 0 0 [rt2,rt0,rt1,rt2,rt2,rt4,rt0,rt1,rt0,rt12,rt0,rt4,rt4,rt10,rt10,rt4,rt1,rt0,rt10,(118990152,2261576),(56647024,4897254),rt2,rt0,(142388568,1867098),(151806147,1742933)] [rt506,rt506,rt506,rt506,rt506,rt506,(95234572,2855213),(95234572,2855213),rt0,rt2,(95234572,2855213),rt392,rt392,rt392,(116704666,2305470),rt392,rt392,rt392,(116704666,2305470),rt392,(114918547,2340957),(146102742,1811150),(146102742,1811150),(142388568,1867098),(151806147,1742933)],
quote90 11901 80344931026 6026267517 115464628 2329286 0 0 [rt1,(229732738,1109464),rt1,(229732727,1109464),rt672,(134450059,1986679),rt1,(178963832,1459408),rt4,(168057903,1557289),(103538849,2614415),rt1,(161301865,1634463),rt0,rt0,rt31,rt4,(146600053,1803659),rt1,(90800163,3005816),(37286214,7508594),rt31,rt87,rt24,(149652721,1767532)] [rt67,rt67,rt67,rt67,rt67,rt67,rt263,rt263,rt507,rt507,rt263,rt110,rt110,rt110,(76817366,3576554),rt110,rt110,rt110,(76817366,3576554),rt110,(75641706,3632339),rt108,rt108,rt24,(149652721,1767532)],
quote90 11901 95549828326 4510509592 202924386 1260898 0 0 [rt4,rt1,rt0,rt1,rt0,rt0,rt12,rt5,rt10,rt4,(158741979,1663705),rt4,rt2,rt20,rt1,rt4,rt0,rt2,rt2,(117269941,2294614),(51609592,5388046),rt0,(220396014,1162205),(141569587,1879435),rt22] [rt4,rt4,rt4,rt4,rt4,rt4,(84856414,3224727),(84856414,3224727),rt2,rt1,(84856414,3224727),rt20,rt20,rt20,(106326509,2545880),rt20,rt20,rt20,(106326509,2545880),rt20,(104699223,2584691),(145672689,1817628),(145672689,1817628),(141569587,1879435),rt22],
quote90 0 128798281835 0 250671290 991188 0 0 [rt5,rt2,rt1,rt2,rt31,rt0,rt4,rt5,rt1,rt0,(245901826,1018129),rt1,rt2,rt0,rt2,rt1,rt4,rt1,rt1,(163690385,1607179),(74224678,3703418),rt1,(237954006,1063024),(145246330,1824051),(153761241,1720600)] [rt508,rt508,rt508,rt508,rt508,rt508,(131448199,2031897),(131448199,2031897),rt5,rt5,(131448199,2031897),rt393,rt393,rt393,(152918293,1730229),rt393,rt393,rt393,(152918293,1730229),rt393,(150577939,1756963),(157277800,1680430),(157277800,1680430),(145246330,1824051),(153761241,1720600)],
quote90 11901 83619315794 5688565593 143381975 1852134 0 0 [rt4,rt1,rt4,rt2,rt0,rt10,rt2,rt0,rt2,rt0,rt4,rt0,rt4,rt0,rt2,rt0,rt2,rt4,rt12,(97742283,2782498),(45313618,6154561),rt2,(213009905,1203928),(140545992,1894854),rt22] [rt509,rt509,rt509,rt509,rt509,rt509,(71885397,3831154),(71885397,3831154),rt0,(193102769,1342269),(71885397,3831154),rt394,rt394,rt394,(93355491,2917285),rt394,rt394,rt394,(93355491,2917285),rt394,(91926722,2966786),(140790774,1891166),(140790774,1891166),(140545992,1894854),rt22],
quote90 11901 80349463282 6026093142 120195366 2238428 0 0 [rt1,rt0,rt1,rt0,(192666171,1345886),(139958656,1903701),rt5,rt2,rt5,rt0,(106026075,2553045),rt5,(164093690,1602572),rt31,rt5,rt1,rt1,(149137418,1773418),rt0,(90818063,3005196),(37931566,7377805),rt5,(210390900,1218722),(139059565,1917244),(149724501,1766712)] [rt510,rt510,rt510,rt510,rt510,rt510,(56676832,4894624),(56676832,4894624),(152248631,1737879),(152248631,1737879),(56676832,4894624),rt395,rt395,rt395,(78146927,3513467),rt395,rt395,rt395,(78146927,3513467),rt395,(76950919,3570217),(139059719,1917242),(139059719,1917242),(139059565,1917244),(149724501,1766712)],
quote90 11901 80683009981 6013260234 117664038 2287045 0 0 [rt0,rt0,rt5,rt1,rt0,(137011110,1948101),rt2,(180962563,1442848),rt2,(169934833,1535848),(104695207,2584787),rt0,(162599837,1619636),rt2,rt0,rt1,rt1,(147779722,1788927),rt1,(91738531,2973306),(37586250,7446338),rt5,(210739056,1216755),(139289682,1913778),(149686092,1767151)] [rt511,rt511,rt511,rt511,rt511,rt511,(55965409,4957404),(55965409,4957404),(150337565,1759709),(150337565,1759709),(55965409,4957404),rt396,rt396,rt396,(77435504,3547224),rt396,rt396,rt396,(77435504,3547224),rt396,(76250384,3603457),(139289837,1913776),(139289837,1913776),(139289682,1913778),(149686092,1767151)]]
private theorem success : checkAll p_27_27_11_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨8353986702187400,26933870425511724,24947297531312256,37618538100526936,20619952235316604,32764764429758524,34043589413992656,40279758454324936⟩,⟨8353981746070175,21358355889909816,20421844167251896,30418539002840744,17430796240585792,27102199172275760,27792797933525968,34456521556965152⟩,⟨8353981556465285,17651645730564410,15142154168380000,23230227599300476,13505687080379552,21450862904218804,19749252128717152,26484837209377760⟩,⟨8353981045389281,15489397737139772,15142153657303996,21349279778708084,13505686569303548,19603147085273208,19749251617641148,24918421563264404⟩,⟨8353980318288545,14979724389199716,14387911528879404,20247447509980840,13137706876208936,18868478530247856,18722120732736144,23686684296965336⟩,⟨5517226059956010,14979721362726072,13633667101081902,19588979093409556,11327163332395956,18369917280562912,17461194323797290,22636273952697844⟩,⟨4199289680610880,12408075333291340,11314654146248196,18272018512987968,9744555580790834,17533918864218686,14674718335827512,20677222376160208⟩,⟨41827324904,10437200330267130,10041217298183882,16601601301226906,9082532724421798,15663744336795918,14674717277386262,19236060674002712⟩,⟨11368945754,8525029134374641,5689254055974078,12955041328656458,6818640190090665,13807267125670078,12494077184802434,17915244582888662⟩,⟨9104010052,7479012419693063,5689251791038376,12063531422900832,6818637925154963,12859548242928814,12494074919866732,17250068404077348⟩,⟨6751301546,7479010066984557,5689249438329870,12063529070192326,5645568506849115,12859545890220308,12494072567158226,17250066051368842⟩,⟨4235347464,6406842740040953,5689246922375788,11149731222397820,5645565990895033,11825371791335392,11334808677923356,16568260273692262⟩,⟨3218865166,6406841723558655,4742891701222035,11149730205915522,5028821797373108,11567345581934312,9771710279729978,16310234064291180⟩]
private theorem credit : claim92 p_27_27_11_0_0 mn introIndices startCap (flat92 42302597208394784) qs92 = true := by decide +kernel
private theorem amount : price p_27_27_11_0_0 lg 42302597208394784 ≤ 78499328676446101 := by decide +kernel
theorem cert : Cert p_27_27_11_0_0 vx1 78499328676446101 := approve _ lg mn tickets _ success 42302597208394784 qs92 credit amount
theorem total : totalFee p_27_27_11_0_0 78499328676446101 ≤ 81897661493266861 := by decide +kernel
end p_27_27_11_0_0_v
namespace p_27_27_19_0_0_v
private def lg : Ledger := ⟨vx1,vx49,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![606934013800,97586973766,23035243503,994087046],
vx0,
![0,74719329464,0,0],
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
![0,87256212493,93420481656,0],
![4401033043766,372964109876,0,2935978048],
![37967494824215,167014270121,67201558633,0],
![0,484351469533,0,0],
![26838815956500,150294108395,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![868927682510,80650018612,13406383402,552191189]
  | some i => match i.val with
    | 1 => ![720380403163,55813551509,13372966602,223247553]
    | 3 => ![1394351034100,71233333302,21493851651,148602057]
    | 4 => ![1056608563069,69285650579,17284874862,153949603]
    | 5 => ![1074685405939,87898972298,17860609448,415163775]
    | 7 => ![983037309939,83846777117,15403270019,483007629]
    | 9 => ![1264252376780,90117819302,18907799304,382549278]
    | 10 => ![834646798939,80345819177,13094769386,562987889]
    | 12 => ![1878380468929,104245984872,24440344752,291049250]
    | 13 => ![860211695939,80345819177,13094769386,562987889]
    | 15 => ![1599718938409,100598860428,23088412179,310171322]
    | 16 => ![2900006395100,134248610541,39292713006,200267706]
    | 17 => ![1154561094192,86313417768,17110442616,429627109]
    | 18 => ![881325677939,80345819177,13094769386,562987889]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt2,rt1,rt0,rt4,(124694479,2152020),rt2,(171350243,1522485),rt0,(160908281,1638959),(99134036,2742141),rt0,rt4,rt0,rt1,rt0,rt1,rt2,rt2,(99748465,2724324),(53087064,5233212),(160493862,1643693),rt0,rt16,rt17] [rt134,rt134,rt134,rt134,rt134,rt134,rt261,rt261,rt501,rt501,rt261,rt58,rt58,rt58,rt673,rt58,rt58,rt58,rt673,rt58,rt58,(88877545,3072426),(134952169,1979115),rt16,rt17],
quote90 11901 71232543739 6376848949 250671290 991188 177528052 1471303 [rt2,rt2,rt5,rt2,rt0,rt10,rt4,rt0,rt0,rt20,(146697241,1802195),rt20,rt4,rt4,rt12,rt2,rt0,rt4,rt2,(121997465,2203818),(65428136,4218757),(175310962,1489671),(212591763,1206290),(136767851,1951765),(148229134,1783794)] [rt512,rt512,rt512,rt512,rt512,rt512,(78417832,3500613),(78417832,3500613),rt2,rt2,(78417832,3500613),rt321,rt321,rt321,(134795586,1981474),rt321,rt321,rt321,(134795586,1981474),rt321,rt321,(94485954,2878119),(140514419,1895329),(136767851,1951765),(148229134,1783794)],
quote90 11901 69284866871 6451784300 227432509 1122458 171137316 1524249 [rt0,rt2,rt0,rt1,rt0,(177246554,1473635),rt0,rt1,rt2,rt0,(122862206,2187210),rt0,rt10,rt1,rt1,rt0,rt1,rt0,rt5,(110466022,2447151),(59243736,4676061),(167885766,1559255),rt1,(135762396,1966911),(147541267,1791651)] [rt227,rt227,rt227,rt227,rt227,rt227,rt513,rt513,rt0,rt0,rt513,rt151,rt151,rt151,rt674,rt151,rt151,rt151,rt674,rt151,rt151,(91603093,2977998),(137631558,1938755),(135762396,1966911),(147541267,1791651)],
quote90 11901 87898185025 5620084816 144253066 1839013 0 0 [rt1,rt0,rt2,rt0,rt2,rt59,rt12,rt0,rt4,rt4,(118674619,2267636),rt12,rt1,rt10,rt2,rt0,rt2,rt2,rt5,(112043377,2409531),(58157196,4763987),rt2,rt1,(135585747,1969571),(147420416,1793032)] [rt514,rt514,rt514,rt514,rt514,rt514,(63438182,4358892),(63438182,4358892),(170411365,1530405),(170411365,1530405),(63438182,4358892),rt322,rt322,rt322,(119815936,2245716),rt322,rt322,rt322,(119815936,2245716),rt322,rt322,(91997432,2964336),(138025897,1932815),(135585747,1969571),(147420416,1793032)],
quote90 11901 83845973090 5677909665 131951289 2024319 0 0 [rt1,rt2,rt0,(270232732,922433),rt1,(153647562,1721899),rt1,(193946220,1335281),rt0,rt0,(112206853,2405632),rt0,(244330847,1027003),rt0,rt0,rt2,rt2,(222061383,1152798),rt2,(105310939,2570101),(56479026,4912079),(164566364,1597173),(206280279,1241942),(135312912,1973681),(147233760,1795164)] [rt228,rt228,rt228,rt228,rt228,rt228,rt515,rt515,rt675,rt675,rt515,rt152,rt152,rt152,rt676,rt152,rt152,rt152,rt676,rt152,rt152,(90314323,3022648),(136342787,1958168),(135312912,1973681),(147233760,1795164)],
quote90 11901 90117032669 5505768680 169698304 1538550 0 0 [rt2,rt0,rt2,rt2,rt5,(197601183,1305000),rt1,rt0,rt31,rt4,(132052673,2022791),rt0,rt0,rt5,rt0,rt2,rt5,rt2,rt5,(114912390,2341104),(61628357,4487479),(170748821,1527468),(209911916,1221427),(136150086,1961071),(147806499,1788621)] [rt516,rt516,rt516,rt516,rt516,rt516,(70589496,3901916),(70589496,3901916),rt0,rt2,(70589496,3901916),rt323,rt323,rt323,(126967250,2108369),rt323,rt323,rt323,(126967250,2108369),rt323,rt323,(92714685,2939486),(138743150,1922010),(136150086,1961071),(147806499,1788621)],
quote90 11901 80344931026 6026267517 112033097 2409776 0 0 [rt2,rt0,rt0,rt0,rt672,(130454294,2046868),rt0,rt4,rt5,(165129506,1590740),(101734692,2666730),rt0,rt0,rt5,rt1,rt0,rt0,rt2,rt0,rt585,(53761848,5167143),(161304030,1634438),rt1,rt16,(146931539,1798666)] [rt67,rt67,rt67,rt67,rt67,rt67,rt262,rt262,rt4,rt584,rt262,rt58,rt58,rt58,rt677,rt58,rt58,rt58,rt677,rt58,(80949602,3384111),rt138,rt49,rt16,(146931539,1798666)],
quote90 11901 104245198461 4520842190 224223277 1140586 0 0 [rt2,rt1,rt1,rt0,rt2,rt4,rt2,rt0,rt1,rt4,rt2,rt2,rt10,rt12,rt2,rt1,rt1,rt0,rt20,(130070049,2052656),(72873651,3777190),rt2,rt4,(137978338,1933531),(149057269,1774334)] [rt517,rt517,rt517,rt517,rt517,rt517,(93757142,2903369),(93757142,2903369),rt1,rt0,(93757142,2903369),rt397,rt397,rt397,(150134896,1762024),rt397,rt397,rt397,(150134896,1762024),rt397,(109726381,2464792),(96504100,2818401),(142532565,1864929),(137978338,1933531),(149057269,1774334)],
quote90 11901 80344931026 6026267517 115464628 2329286 0 0 [rt0,(229732738,1109464),rt0,rt1,rt672,(134450059,1986679),rt5,rt0,rt1,(168057903,1557289),(103538849,2614415),rt5,rt2,rt0,rt0,rt5,rt2,rt10,rt1,rt585,(54229967,5121308),(161866069,1628018),rt78,rt16,(146983606,1798021)] [rt67,rt67,rt67,rt67,rt67,rt67,rt263,rt263,rt507,rt507,rt263,rt58,rt58,rt58,rt678,rt58,rt58,rt58,rt678,rt58,(81654452,3355356),rt138,rt49,rt16,(146983606,1798021)],
quote90 11901 100598078574 4269388307 211820222 1210648 0 0 [rt0,rt4,rt1,rt1,rt0,rt0,rt20,rt5,rt12,rt12,rt4,rt2,rt0,rt20,rt1,rt10,rt2,rt4,rt0,(126366123,2119914),(67771080,4071804),rt4,(214244157,1196956),(137148766,1946027),rt2] [rt518,rt518,rt518,rt518,rt518,rt518,(83244785,3290476),(83244785,3290476),rt4,rt2,(83244785,3290476),rt324,rt324,rt324,(139622539,1908764),rt324,rt324,rt324,rt4,rt324,rt324,(95578119,2845252),(141606583,1878878),(137148766,1946027),rt2],
quote90 0 134247764651 0 170456489 1529890 0 0 [rt1,rt1,rt1,rt4,rt1,rt1,rt1,rt5,rt0,rt1,(247490499,1009155),rt4,rt0,rt1,rt1,rt5,rt0,rt1,rt2,(170761468,1527363),(91580639,2978776),rt0,rt1,(141019706,1887718),(151137974,1750566)] [rt519,rt519,rt519,rt519,rt519,rt519,rt520,rt520,rt5,rt5,rt520,rt153,rt153,rt153,rt679,rt153,rt153,rt153,rt679,rt153,rt153,(106676955,2537522),(152705420,1732661),(141019706,1887718),(151137974,1750566)],
quote90 11901 86312564381 5578485121 154974640 1706739 0 0 [rt12,rt2,rt10,rt2,rt0,rt0,rt0,rt1,rt1,(201774923,1270421),(124311579,2159373),rt1,rt10,rt1,rt10,rt1,rt10,rt10,rt4,(109988125,2458549),(59619800,4646320),(168337282,1554097),rt1,(135823536,1965990),rt2] [rt521,rt521,rt521,rt521,rt521,rt521,(66451451,4153966),(66451451,4153966),rt2,rt0,(66451451,4153966),rt398,rt398,rt398,(122829205,2187844),rt398,rt398,rt398,(122829205,2187844),rt398,(89769963,3041508),(91369652,2986086),(137512084,1940554),(135823536,1965990),rt2],
quote90 11901 80344931026 6026267517 118298744 2274855 0 0 [rt0,rt0,rt0,(229732727,1109464),rt4,(137750179,1936968),rt5,rt2,rt1,rt0,(105028910,2576828),rt1,rt0,rt5,rt5,rt1,rt2,rt4,rt0,rt585,(54616588,5083454),(162330259,1622716),rt78,rt16,(147026608,1797530)] [rt67,rt67,rt67,rt67,rt67,rt67,(56143792,4941662),(56143792,4941662),(150816747,1754235),(150816747,1754235),(56143792,4941662),rt58,rt58,rt58,(112521546,2398126),rt58,rt58,rt58,(112521546,2398126),rt58,(82236590,3331607),rt138,rt49,rt16,(147026608,1797530)],
quote90 11901 80649215543 6014560445 116634586 2306816 0 0 [rt1,rt0,rt5,rt0,rt0,(135812389,1966158),rt0,(180027040,1450599),rt4,(169056320,1545884),(104153964,2597696),rt0,rt0,rt1,rt2,rt1,rt1,rt0,rt0,(99840018,2721670),(54389569,5105682),(162057692,1625829),(204210967,1253631),(134973209,1978798),(147001357,1797818)] [rt522,rt522,rt522,rt522,rt522,rt522,(55676085,4982936),(55676085,4982936),(149560364,1768587),(149560364,1768587),(55676085,4982936),rt399,rt399,rt399,(112053839,2409281),rt399,rt399,rt399,(112053839,2409281),rt399,(81894766,3345552),(88946592,3070034),(134975057,1978771),(134973209,1978798),(147001357,1797818)]]
private theorem success : checkAll p_27_27_19_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨8353954405006667,26933838128330984,24947265234131520,37618505803346200,20619919938135864,32764732132577784,34043557116811916,40279726157144200⟩,⟨8353952710678317,21358326854517944,20421815131860024,30418509967448880,17430767205193920,27102170136883888,27792768898134104,34456492521573288⟩,⟨8353952554054621,17651616728153740,15142125165969332,23230198596889808,13505658077968880,21450833901808128,19749223126306512,26484808206967080⟩,⟨8353952281845881,15489368973596366,15142124893760592,21349251015164680,13505657805760140,19603118321729792,19749222854097776,24918392799721000⟩,⟨8353951493903307,14979695564814472,14387882704494160,20247418685595600,13137678051823690,18868449705862608,18722091908350924,23686655472580092⟩,⟨6190971831481135,14979695451827000,13633641190182832,19588953182510488,11119823057674098,18369891369663840,17461168412898244,22636248041798776⟩,⟨39620854124,11214070268563094,11507157076314500,18272015248075928,9744552315878822,17533915599306644,14674715070915496,20677219111248168⟩,⟨38578020072,8521656273015699,10041214048879060,16647817488012442,9082529475116982,15663741087491086,14674714028081444,19236057424697880⟩,⟨23332443686,8521641027439313,5669684592738085,12935079155422624,6818652153588597,13726727836133774,12494089148300380,17848692582402552⟩,⟨22406824348,7476042838630328,5669683667118747,12043618774259172,6818651227969259,12826520474534192,12494088222681042,17191685100451658⟩,⟨20018317862,7476040450123842,5669681278612261,12043616385752686,5614893576824365,12826518086027706,12494085834174556,17191682711945172⟩,⟨15036643818,6404298273680409,5669676296938217,11129865462145924,5614888595150321,11792678821565770,11284549855444718,16518246010031286⟩,⟨2731258446,6404285968295037,4725569919723963,11129853156760552,5000411172324992,11536076966281094,9725978360790510,16261644154746612⟩]
private theorem credit : claim92 p_27_27_19_0_0 mn introIndices startCap (flat92 42302561769874408) qs92 = true := by decide +kernel
private theorem amount : price p_27_27_19_0_0 lg 42302561769874408 ≤ 79522537625277752 := by decide +kernel
theorem cert : Cert p_27_27_19_0_0 vx1 79522537625277752 := approve _ lg mn tickets _ success 42302561769874408 qs92 credit amount
theorem total : totalFee p_27_27_19_0_0 79522537625277752 ≤ 82920870442098512 := by decide +kernel
end p_27_27_19_0_0_v
namespace p_27_27_3_0_0_v
private def lg : Ledger := ⟨vx1,vx49,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![606934013800,97586973766,12773201563,534748284],
vx0,
![0,0,10262041940,0],
![0,74719329464,0,0],
vx0,
![1494461502780,0,0,459338763],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,601680992561,2598298227,0],
![9804194957935,0,129146634741,1859161655],
![5234631989323,107826899724,41215660761,0],
![30168497828963,552372278132,0,0],
![26577749408260,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![860091476300,80749349806,13497164786,553298561]
  | some i => match i.val with
    | 1 => ![720380380651,55813587535,13372966966,223247959]
    | 3 => ![1391639405400,71621018208,21460058806,147537618]
    | 4 => ![1056608563069,69285650579,17284874906,153949603]
    | 5 => ![1107954583939,88197911755,17045660667,485147221]
    | 7 => ![983037309939,84750408587,15403269567,516690521]
    | 9 => ![1234870291909,93982718352,20522781146,444569441]
    | 10 => ![834646798939,80345745090,13094769806,562986998]
    | 12 => ![1890935589939,103327282138,24119282366,349292761]
    | 13 => ![860211695939,80345745090,13094769806,562986998]
    | 15 => ![1589629209739,100266713284,22962673286,374723041]
    | 16 => ![2900006395100,133920967532,39292712652,206788018]
    | 17 => ![1218611576089,84784604432,16274149991,516376621]
    | 18 => ![870952540736,80409194144,13186268006,560137201]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt1,rt1,rt2,rt0,(124694479,2152020),rt0,rt0,rt0,(160908281,1638959),(99134036,2742141),rt0,rt1,rt0,rt2,rt2,rt0,rt0,rt0,(99748465,2724324),(53087064,5233212),rt5,(216962404,1181601),rt28,rt25] [rt134,rt134,rt134,rt134,rt134,rt134,rt261,rt261,rt501,rt501,rt261,rt58,rt58,rt58,rt673,rt58,rt58,rt58,rt673,rt58,rt58,rt10,(143403214,1851814),rt28,rt25],
quote90 11901 71620217339 6361933509 250671290 991188 178800091 1460764 [rt4,rt0,rt1,rt0,rt2,rt12,rt1,rt0,rt0,rt0,(146505872,1805078),rt20,rt4,rt4,rt59,rt0,rt1,rt0,rt0,(121904880,2205596),(65378482,4222254),rt0,rt1,(145210843,1824585),(153473571,1723886)] [rt523,rt523,rt523,rt523,rt523,rt523,(78315535,3505467),(78315535,3505467),rt4,rt2,(78315535,3505467),rt325,rt325,rt325,(134693289,1983015),rt325,rt325,rt325,(134693289,1983015),rt325,rt325,(120331324,2235817),(148942318,1775647),(145210843,1824585),(153473571,1723886)],
quote90 11901 69284866871 6451784300 227432509 1122458 171137316 1524249 [rt2,rt0,rt2,rt1,rt2,(177246554,1473635),rt0,rt2,rt2,(199422390,1289912),(122862206,2187210),rt1,rt0,rt0,rt1,rt2,rt0,rt0,rt31,(110466022,2447151),(59243736,4676061),rt1,rt1,(144213460,1839609),(152791227,1731681)] [rt227,rt227,rt227,rt227,rt227,rt227,rt513,rt513,rt0,(176424550,1480445),rt513,rt151,rt151,rt151,rt674,rt151,rt151,rt151,rt674,rt151,rt151,(117852698,2283421),(146082603,1811454),(144213460,1839609),(152791227,1731681)],
quote90 11901 88197073296 5608212088 148718719 1778201 0 0 [rt2,rt2,rt0,rt4,rt0,rt12,rt4,rt0,rt10,rt10,(121022474,2222543),rt20,rt0,rt2,rt0,rt1,rt2,rt2,rt2,(109810639,2462782),(58766387,4713810),rt4,rt1,(144135853,1840778),(152738134,1732287)] [rt12,rt12,rt12,rt12,rt12,rt12,(64693242,4270509),(64693242,4270509),rt2,(173782779,1502332),(64693242,4270509),rt326,rt326,rt326,(121070996,2221611),rt326,rt326,rt326,(121070996,2221611),rt326,rt326,(117688853,2286568),(145918757,1813922),(144135853,1840778),(152738134,1732287)],
quote90 11901 84749580224 5640962545 131951289 2024319 0 0 [rt0,rt0,rt2,rt5,rt2,rt2,rt1,(193946220,1335281),rt2,rt2,(112206853,2405632),rt1,(244330847,1027003),rt1,rt0,rt1,rt0,(222061383,1152798),rt0,(105310939,2570101),(56479026,4912079),rt5,rt1,(143763976,1846380),(152483720,1735193)] [rt228,rt228,rt228,rt228,rt228,rt228,rt515,rt515,rt675,rt675,rt515,rt152,rt152,rt152,rt676,rt152,rt152,rt152,rt676,rt152,rt152,(116563927,2308173),(144793832,1830867),(143763976,1846380),(152483720,1735193)],
quote90 11901 93981934159 5351175738 165754379 1583602 0 0 [rt1,rt2,rt0,rt1,rt0,rt0,rt0,rt1,rt1,rt0,(129979120,2054026),rt0,rt4,rt31,rt1,rt0,rt5,rt0,rt5,(119336997,2254914),(61090339,4530026),rt0,rt1,(144513680,1835087),(152996618,1729334)] [rt524,rt524,rt524,rt524,rt524,rt524,(69481067,3965337),(69481067,3965337),rt0,rt0,(69481067,3965337),rt327,rt327,rt327,(125858821,2129658),rt327,rt327,rt327,(125858821,2129658),rt327,rt327,(119135982,2258775),(148300347,1782980),(144513680,1835087),(152996618,1729334)],
quote90 11901 80344931026 6026267517 112033097 2409776 0 0 [rt1,rt0,rt2,rt0,rt2,rt4,rt2,rt0,rt5,(165129506,1590740),(101734692,2666730),rt2,rt1,rt5,rt1,rt0,rt2,rt2,rt5,rt585,(53761848,5167143),rt1,rt1,rt28,(152181499,1738645)] [rt67,rt67,rt67,rt67,rt67,rt67,rt262,rt262,rt584,rt584,rt262,rt58,rt58,rt58,rt677,rt58,rt58,rt58,rt677,rt58,(80949602,3384111),(114982763,2339426),rt74,rt28,(152181499,1738645)],
quote90 11901 103326494298 4561131452 202924386 1260898 0 0 [rt1,rt2,rt0,rt1,rt1,rt4,rt2,rt0,rt0,rt10,rt0,rt4,rt4,rt10,rt4,rt2,rt2,rt0,rt10,(129190425,2065906),(73103547,3764637),rt0,rt1,(146466778,1805667),(154332800,1714071)] [rt525,rt525,rt525,rt525,rt525,rt525,(94230778,2886960),(94230778,2886960),rt0,rt2,(94230778,2886960),rt400,rt400,rt400,(150608532,1756614),rt400,rt400,rt400,rt2,rt400,(110072538,2456536),(122533799,2193517),(150763704,1754841),(146466778,1805667),(154332800,1714071)],
quote90 11901 80344931026 6026267517 115464628 2329286 0 0 [rt2,(229732738,1109464),rt2,rt1,rt672,(134450059,1986679),rt31,(178963832,1459408),rt1,rt4,(103538849,2614415),rt5,rt0,rt1,rt0,rt1,rt0,rt2,rt0,rt585,(54229967,5121308),rt1,rt130,rt28,(152233566,1738051)] [rt67,rt67,rt67,rt67,rt67,rt67,rt263,rt263,rt507,rt507,rt263,rt58,rt58,rt58,rt678,rt58,rt58,rt58,rt678,rt58,(81654452,3355356),(114982763,2339426),rt74,rt28,(152233566,1738051)],
quote90 11901 100265824921 4285257850 210666653 1217164 0 0 [rt2,rt0,rt0,rt0,rt1,rt1,rt10,rt4,rt10,rt0,(155015036,1706278),rt0,rt0,rt10,rt2,rt4,rt0,rt2,rt0,(126021633,2126531),(67586328,4083307),rt2,rt1,(145569793,1819178),(153719141,1721081)] [rt680,rt680,rt680,rt680,rt4,rt4,(82864156,3306004),(82864156,3306004),rt4,rt2,(82864156,3306004),rt328,rt328,rt328,(139241910,1914497),rt328,rt328,rt328,(139241910,1914497),rt328,rt328,(121626914,2210935),(149971506,1763890),(145569793,1819178),(153719141,1721081)],
quote90 0 133920147414 0 327800896 720094 0 0 [rt1,rt1,rt31,rt0,rt1,rt1,rt2,rt5,rt1,rt0,rt1,rt1,rt2,rt2,rt1,rt5,rt1,rt0,rt4,(170761468,1527363),(91580639,2978776),rt1,rt1,(149470770,1769610),(156387934,1690595)] [rt681,rt681,rt681,rt1,rt1,rt681,rt520,rt520,rt5,rt5,rt520,rt153,rt153,rt153,rt679,rt153,rt153,rt153,rt679,rt153,rt153,(132157577,2021211),(161156464,1636124),(149470770,1769610),(156387934,1690595)],
quote90 11901 84783819033 5640969145 149304057 1771515 0 0 [rt10,rt0,rt10,rt2,rt2,rt4,rt0,rt4,rt1,rt0,rt12,rt0,rt20,rt0,rt4,rt0,rt12,rt59,rt4,(107696912,2513195),(60792628,4553570),rt1,(219968812,1164618),(144465278,1835816),rt25] [rt526,rt526,rt526,rt526,rt526,rt526,(68867719,4003525),(68867719,4003525),rt0,rt0,(68867719,4003525),rt59,rt59,rt59,(125245473,2141437),rt59,rt59,rt59,(125245473,2141437),rt59,(91535897,2980326),(116575100,2307958),(145390325,1821882),(144465278,1835816),rt25],
quote90 11901 80408404319 6023825439 116906379 2301596 0 0 [rt0,rt4,rt1,(231337967,1100397),rt0,(136128872,1961390),rt1,(180274035,1448553),rt1,rt2,(104296862,2594287),rt1,rt0,rt0,rt5,rt5,rt2,rt4,rt0,(99236962,2739156),(54426646,5102051),rt1,(216768934,1182694),(143275183,1853743),(152255441,1737801)] [rt196,rt196,rt196,rt196,rt196,rt196,(55752472,4976195),(55752472,4976195),(149765559,1766243),(149765559,1766243),(55752472,4976195),rt401,rt401,rt401,(112130226,2407459),rt401,rt401,rt401,(112130226,2407459),rt401,(81950593,3343274),(115045433,2337931),(143275338,1853741),(143275183,1853743),(152255441,1737801)],
quote90 11901 80748531893 6010739338 115448517 2329595 0 0 [rt4,rt1,rt1,rt4,rt2,(134431300,1986961),rt1,(178949191,1459529),rt0,(168044154,1557446),(103530378,2614660),rt4,rt0,rt1,rt1,rt1,rt0,rt1,rt2,(100088733,2714458),(54227769,5121524),rt0,rt1,(143397968,1851893),(152233321,1738054)] [rt527,rt527,rt527,rt527,rt527,rt527,(55342744,5012355),(55342744,5012355),(148664923,1778815),(148664923,1778815),(55342744,5012355),rt402,rt402,rt402,(111720498,2417232),rt402,rt402,rt402,(111720498,2417232),rt402,(81651143,3355491),(115258376,2333247),(143488281,1850533),(143397968,1851893),(152233321,1738054)]]
private theorem success : checkAll p_27_27_3_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨8353941317496803,26933825040821120,24947252146621656,37618492715836336,20619906850626000,32764719045067920,34043544029302052,40279713069634336⟩,⟨8353937622759125,21358311766598752,20421800043940832,30418494879529688,17430752117274728,27102155048964696,27792753810214912,34456477433654096⟩,⟨8353937454374757,17651601628473876,15142110066289468,23230183497209944,13505642978289016,21450818802128264,19749208026626648,26484793107287216⟩,⟨8353936918072369,15489353609822854,15142109529987080,21349235651391168,13505642441986628,19603102957956280,19749207490324264,24918377435947488⟩,⟨8353936195282883,14979680266194048,14387867405873736,20247403386975176,13137662753203266,18868434407242184,18722076609730500,23686640173959684⟩,⟨5652898852749876,14979677094770010,13633622833125842,19588934825453496,11285359968824538,18369873012606848,17461150055841232,22636229684741792⟩,⟨25761920904,11251002725861772,11353413325474344,18272001389142708,9744538456945578,17533901740373424,14674701211982256,20677205252314952⟩,⟨23779986816,8549717230440715,10041199250845794,16610893182132066,9082514677083710,15663726289457824,14674699230048174,19236042626664624⟩,⟨18881361398,8549712331815297,5659016288469922,12946738392998216,6818647702506309,13743274862035400,12494084697218078,17844089582246022⟩,⟨10445141032,7500661754434943,5659007852249556,12052530925547384,6818639266285943,12839035215664068,12494076260997712,17187638828844308⟩,⟨8980046796,7500660289340707,5659006387155320,12052529460453148,5620441737736683,12839033750569832,12494074795903476,17187637363750072⟩,⟨8402984248,6425391517589172,5659005810092772,11135974876379374,5620441160674135,11804200052786448,11279438567782660,16514783411576650⟩,⟨4112979250,6425387227584174,4710587471769451,11135970586374376,4990406698037013,11548062023010152,9700990056827216,16258645381800352⟩]
private theorem credit : claim92 p_27_27_3_0_0 mn introIndices startCap (flat92 42302557779394936) qs92 = true := by decide +kernel
private theorem amount : price p_27_27_3_0_0 lg 42302557779394936 ≤ 81411799590028845 := by decide +kernel
theorem cert : Cert p_27_27_3_0_0 vx1 81411799590028845 := approve _ lg mn tickets _ success 42302557779394936 qs92 credit amount
theorem total : totalFee p_27_27_3_0_0 81411799590028845 ≤ 84810132406849605 := by decide +kernel
end p_27_27_3_0_0_v
namespace p_27_2_0_0_0_v
private def lg : Ledger := ⟨vx1,vx8,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![372382353937,76989966246,83502593,481633385],
![0,0,28093261704,0],
![0,108768006428,0,0],
vx0,
vx0,
![2600798836056,0,0,317078975],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,125177989078,2114049183],
![11223870831439,630535580666,0,0],
![4748348831320,617892920306,51685606329,0],
![30360436427522,0,0,0],
![26360447061980,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx6
  | some i => match i.val with
    | 1 => ![720380592707,55813600653,13372966602,223247960]
    | 3 => vx50
    | 4 => vx51
    | 5 => vx52
    | 7 => vx6
    | 9 => ![1314022419916,94142373820,16172214969,482326180]
    | 10 => vx6
    | 12 => vx53
    | 13 => ![1164446067851,92503921381,14324132547,512602426]
    | 15 => ![1870100741279,104984151520,21572471367,366070760]
    | 16 => ![2436657014746,119602170660,27954877763,250902706]
    | 17 => ![1831691708603,102709996799,21177941931,390457140]
    | 18 => vx6
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt1,rt4,rt0,rt0,rt2,rt1,rt566,rt2,rt2,rt423,rt0,rt5,rt2,rt1,rt1,rt0,rt5,rt0,(117740156,2285583),(76470057,3593034),rt0,rt1,rt528,rt529] [rt75,rt75,rt75,rt75,rt75,rt75,rt125,rt125,rt198,rt198,rt125,rt101,rt101,rt101,rt530,rt101,rt101,rt101,rt530,rt101,rt101,rt10,(150574409,1757003),rt528,rt529],
quote90 11901 71787867688 6355483293 202924386 1260898 179350187 1456207 [rt4,rt1,rt1,rt0,rt0,rt20,rt4,rt2,rt4,rt4,(161777798,1629027),rt4,rt0,rt10,rt4,rt2,rt0,rt1,rt4,(137703735,1937668),(89599176,3047425),rt1,rt1,rt531,rt532] [rt139,rt139,rt139,rt4,rt139,rt139,rt264,rt264,rt0,(171946549,1517545),rt264,rt102,rt102,rt102,(184592961,1412771),rt102,rt102,rt102,(184592961,1412771),rt102,rt102,(120164204,2239027),(155565304,1699992),rt531,rt532],
quote90 11901 68350635511 6487728124 223156647 1146611 167919836 1558866 [rt0,rt2,rt1,rt0,rt0,(211325855,1213440),rt2,rt1,rt0,rt1,(136358835,1957926),rt0,rt1,rt0,rt2,rt4,rt0,rt0,rt31,(127567397,2096843),(83003799,3300307),rt5,(231529152,1099317),rt533,rt534] [rt135,rt135,rt135,rt135,rt135,rt135,rt265,rt265,rt586,rt586,rt265,rt103,rt103,rt103,rt535,rt103,rt103,rt103,rt535,rt103,rt103,(117630119,2287696),(153031219,1728939),rt533,rt534],
quote90 11901 92830635241 5424153274 135516770 1970611 0 0 [rt0,rt1,rt2,rt1,rt0,rt4,rt4,(191898360,1352247),rt2,rt12,rt425,rt10,rt0,rt12,rt2,rt0,rt0,rt2,rt1,(117665971,2287007),(76429751,3594946),rt0,rt2,rt536,rt537] [rt76,rt76,rt76,rt76,rt76,rt76,rt128,rt128,rt199,rt199,rt128,rt104,rt104,rt104,rt682,rt104,rt104,rt104,rt2,rt104,rt104,(115154763,2335323),(150555863,1757215),rt536,rt537],
quote90 11901 92503130820 5323931673 131413989 2032412 0 0 [rt1,rt0,rt1,rt1,rt2,rt2,rt1,rt4,rt2,rt0,rt79,rt1,rt5,rt2,rt4,rt2,rt2,rt0,rt2,rt159,rt160,rt5,rt137,rt44,rt38] [rt13,rt13,rt13,rt13,rt13,rt13,rt30,rt30,rt43,rt43,rt30,rt23,rt23,rt23,rt80,rt23,rt23,rt23,rt80,rt23,rt23,rt161,rt94,rt44,rt38],
quote90 11901 94141569991 5344790434 148368874 1782197 0 0 [rt2,rt2,rt0,rt2,rt0,rt2,rt1,rt0,rt1,(193173506,1341683),(119012329,2261150),rt2,rt1,rt31,rt2,rt1,rt1,rt5,rt1,(121503997,2213295),(78502957,3496574),rt5,(229235742,1112272),rt538,rt539] [rt136,rt136,rt136,rt136,rt136,rt136,rt266,rt266,rt540,rt540,rt266,rt105,rt105,rt105,rt541,rt105,rt105,rt105,rt541,rt105,rt105,(115667047,2325398),(151515369,1746255),rt538,rt539],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt1,rt2,rt0,rt2,rt2,rt129,rt0,rt2,rt5,rt0,rt79,rt0,rt5,rt5,rt5,rt4,rt0,rt1,rt1,rt159,rt160,rt5,rt137,rt44,rt38] [rt13,rt13,rt13,rt13,rt13,rt13,rt30,rt30,rt43,rt43,rt30,rt23,rt23,rt23,rt80,rt23,rt23,rt23,rt80,rt23,rt23,rt161,rt94,rt44,rt38],
quote90 11901 110010083995 4268026335 202924386 1260898 0 0 [rt0,rt1,rt0,rt0,rt1,rt12,rt2,rt0,rt0,rt0,(176955939,1476043),rt4,rt12,rt10,rt20,rt0,rt2,rt2,rt2,(143756333,1846495),(93537399,2910983),rt2,rt1,rt542,rt543] [rt154,rt154,rt154,rt154,rt154,rt154,rt267,rt267,(188078732,1383892),rt0,rt267,rt106,rt106,rt106,(192706522,1345552),rt106,rt106,rt106,(192706522,1345552),rt106,rt106,(121677353,2209966),(157078454,1682707),rt542,rt543],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt0,rt0,rt5,rt569,rt129,rt1,rt0,rt0,rt2,rt79,rt31,rt1,rt2,rt0,rt5,rt0,rt5,rt2,rt159,rt160,(273092573,912382),rt137,rt44,rt38] [rt13,rt13,rt13,rt13,rt13,rt13,rt30,rt30,rt43,rt43,rt30,rt23,rt23,rt23,rt80,rt23,rt23,rt23,rt80,rt23,rt23,rt161,rt94,rt44,rt38],
quote90 11901 104983261496 4059937330 197912512 1302421 0 0 [rt0,rt0,rt1,rt0,rt1,rt1,rt10,rt0,rt10,rt12,(158255686,1669260),rt2,rt4,rt10,rt4,rt12,rt2,rt4,rt4,(136299220,1958824),(88685305,3079087),rt0,rt0,rt683,rt38] [rt229,rt229,rt229,rt229,rt229,rt229,rt544,rt544,(168203051,1555631),(168203051,1555631),rt544,rt155,rt155,rt155,rt0,rt155,rt155,rt155,rt0,rt155,rt155,(119813075,2245771),(155214175,1704003),rt683,rt38],
quote90 3310 119601377538 27356140 202924386 1260898 0 0 [rt5,rt1,rt1,rt0,rt0,rt0,rt0,rt5,rt2,rt2,(198238484,1299720),rt0,rt5,rt2,rt0,rt0,rt4,rt5,rt2,(153785265,1720326),(99059513,2744302),rt0,(241445755,1043300),rt684,rt685] [rt0,rt0,rt0,rt0,rt0,rt0,rt545,rt545,rt686,rt686,rt545,rt156,rt156,rt156,(204083226,1254352),rt156,rt156,rt156,rt1,rt156,rt156,(124184586,2161812),(159585686,1654067),rt684,rt685],
quote90 11901 102709085939 4908314215 194292974 1332408 0 0 [rt10,rt12,rt12,rt0,rt2,rt1,rt0,rt10,rt0,rt2,rt4,rt0,rt10,rt0,rt20,rt1,rt2,rt2,rt4,(135218317,1975106),(87981997,3103453),(284255129,873148),rt1,(152235803,1738025),(157837017,1674042)] [rt4,rt4,rt4,rt4,rt4,rt4,(83147504,3294445),(83147504,3294445),(165322085,1588540),(165322085,1588540),(83147504,3294445),rt329,rt329,rt329,(181261237,1440374),rt329,rt329,rt329,(181261237,1440374),rt329,rt329,(118943396,2262474),(154943949,1707090),(152235803,1738025),(157837017,1674042)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt1,rt0,rt1,rt2,rt4,rt1,rt4,rt1,rt168,rt79,rt5,rt5,rt5,rt31,rt1,rt2,rt1,rt0,rt159,rt160,rt5,rt1,rt44,rt38] [rt13,rt13,rt13,rt13,rt13,rt13,rt30,rt30,rt43,rt43,rt30,rt23,rt23,rt23,rt80,rt23,rt23,rt23,rt80,rt23,rt23,rt161,rt94,rt44,rt38],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt2,rt0,rt2,rt0,rt4,rt1,rt246,rt1,rt0,rt79,rt0,rt1,rt2,rt0,rt2,rt0,rt5,rt2,rt159,rt160,rt1,rt137,rt44,rt38] [rt13,rt13,rt13,rt13,rt13,rt13,rt30,rt30,rt43,rt43,rt30,rt23,rt23,rt23,rt80,rt23,rt23,rt23,rt80,rt23,rt23,rt161,rt94,rt44,rt38]]
private theorem success : checkAll p_27_2_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨15755268556707324,34335152280031640,32348579385832180,45019819955046856,28021234089836524,40166046284278440,41444871268512576,47681040308844856⟩,⟨15755266755078672,28759640898918300,27823129176260384,37819824011849232,24832081249594280,34503484181284248,35194082942534456,41857806565973648⟩,⟨15755266596183256,25052930770282372,22543439208097968,30631512639018444,20906972120097520,28852147943936764,27150537168435124,33886122249095716⟩,⟨15755266421869800,22890683113620284,22543439033784512,28750565155188596,20906971945784064,27004432461753716,27150536994121668,32319706939744916⟩,⟨15369855936552540,22381010375933208,21789197515612900,27648733496714340,20511463550908896,26269764516981348,26123406719469644,31087970283698836⟩,⟨10741652207015124,22381010124708212,20986779567005356,26990267855391704,17203367589304738,25771206042545052,24853306648434896,30037562714679992⟩,⟨8816605152181407,19460807669948912,18059598973129424,25673335727031988,13881410283019560,24657672341195068,21583370907855896,28078539590204228⟩,⟨6038475027616505,16905204557336904,17099529701706938,23845326958657948,13881408241106976,21974267071314544,21583368865943312,26519091454394488⟩,⟨12976590504,10146787078740272,14887318473148830,22457302184653716,10532631804593312,17624656064381974,19051503759911560,25003813957233712⟩,⟨9258509880,8901780403340658,14887314755068206,21528466109333228,10532628086512688,16754465320560410,19051500041830936,24273465429665712⟩,⟨9133705010,8901780278535788,14887314630263336,21528465984528360,10532627961707818,16754465195755540,19051499917026064,24273465304860840⟩,⟨1494012052,7625644607590865,7914169502887184,20576405178664544,8089477419444183,15862515854678118,16003645428319314,23524854235443320⟩,⟨1393678872,7625644507257685,7914169402554004,15539812516132816,7704264179804711,15470283790197924,15618432188679842,23384451799073056⟩]
private theorem credit : claim92 p_27_2_0_0_0 mn introIndices startCap (flat92 49703890257004976) qs92 = true := by decide +kernel
private theorem amount : price p_27_2_0_0_0 lg 49703890257004976 ≤ 94346219812810456 := by decide +kernel
theorem cert : Cert p_27_2_0_0_0 vx1 94346219812810456 := approve _ lg mn tickets _ success 49703890257004976 qs92 credit amount
theorem total : totalFee p_27_2_0_0_0 94346219812810456 ≤ 97782492289692916 := by decide +kernel
end p_27_2_0_0_0_v
namespace p_27_3_0_0_0_v
private def lg : Ledger := ⟨vx1,vx8,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![372382353937,76989966246,3473532769,481633385],
![0,0,24703231528,0],
vx0,
vx0,
vx0,
![2600798836056,108768006428,0,317078975],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,601811338,0],
![11223870831439,630535580666,124576177740,2114049183],
![4748348831320,617892920306,51685606329,0],
![30360436427522,0,0,0],
![26360447061980,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx6
  | some i => match i.val with
    | 1 => ![720380592707,55813600653,13372966602,223247960]
    | 3 => vx50
    | 4 => vx51
    | 5 => vx52
    | 7 => vx6
    | 9 => ![1314022419916,94142373820,16172214969,482326180]
    | 10 => vx6
    | 12 => vx53
    | 13 => vx6
    | 15 => ![1870100952746,104984151520,21572471367,366070760]
    | 16 => ![2436657014746,119602170660,27954877763,250902706]
    | 17 => ![1744662236746,99737171057,19682179768,422334780]
    | 18 => vx6
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt2,rt0,rt0,rt1,rt2,rt0,rt566,rt0,(180456354,1447042),rt423,rt0,rt5,rt2,rt0,rt2,rt1,rt5,rt2,(117740156,2285583),(76470057,3593034),rt5,(227812113,1120314),rt528,rt529] [rt75,rt75,rt75,rt75,rt75,rt75,rt125,rt125,rt198,rt198,rt125,rt101,rt101,rt101,rt530,rt101,rt101,rt101,rt530,rt101,rt101,rt10,(150574409,1757003),rt528,rt529],
quote90 11901 71787867688 6355483293 250671290 991188 179350187 1456207 [rt2,rt0,rt0,rt1,rt2,rt4,rt2,rt1,rt0,rt10,(161777798,1629027),rt2,rt0,rt4,rt4,rt2,rt4,rt4,rt12,(137703735,1937668),(89599176,3047425),rt1,rt0,rt531,rt532] [rt139,rt139,rt139,rt139,rt139,rt139,rt264,rt264,rt2,rt2,rt264,rt102,rt102,rt102,rt0,rt102,rt102,rt102,rt2,rt102,rt102,(120164204,2239027),(155565304,1699992),rt531,rt532],
quote90 11901 68350635511 6487728124 223156647 1146611 167919836 1558866 [rt0,rt0,rt1,rt2,rt0,(211325855,1213440),rt0,rt1,rt2,rt1,(136358835,1957926),rt2,rt1,rt2,rt1,rt0,rt0,rt4,rt5,(127567397,2096843),(83003799,3300307),rt1,(231529152,1099317),rt533,rt534] [rt135,rt135,rt135,rt135,rt135,rt135,rt265,rt265,rt4,rt586,rt265,rt103,rt103,rt103,rt535,rt103,rt103,rt103,rt535,rt103,rt103,(117630119,2287696),(153031219,1728939),rt533,rt534],
quote90 11901 92830635241 5424153274 135516770 1970611 0 0 [rt4,rt0,rt2,rt4,rt0,rt12,rt20,rt0,rt4,rt12,rt425,rt12,rt0,rt4,rt2,rt1,rt1,rt2,rt2,(117665971,2287007),(76429751,3594946),rt2,rt10,rt536,rt537] [rt76,rt76,rt76,rt76,rt76,rt76,rt128,rt128,rt199,rt199,rt128,rt104,rt104,rt104,rt682,rt104,rt104,rt104,rt682,rt104,rt104,(115154763,2335323),(150555863,1757215),rt536,rt537],
quote90 11901 92503130820 5323931673 131413989 2032412 0 0 [rt4,rt0,rt0,rt5,rt0,rt129,rt5,rt0,rt2,rt168,rt79,rt2,rt5,rt1,rt0,rt0,rt5,rt5,rt2,rt159,rt160,rt1,rt137,rt44,rt38] [rt13,rt13,rt13,rt13,rt13,rt13,rt30,rt30,rt43,rt43,rt30,rt23,rt23,rt23,rt80,rt23,rt23,rt23,rt80,rt23,rt23,rt161,rt94,rt44,rt38],
quote90 11901 94141569991 5344790434 148368874 1782197 0 0 [rt0,rt5,rt0,rt4,rt2,rt2,rt0,rt1,rt5,rt2,(119012329,2261150),rt2,rt0,rt31,rt0,rt1,rt5,rt1,rt5,(121503997,2213295),(78502957,3496574),(276102479,901803),(229235742,1112272),rt538,rt539] [rt136,rt136,rt136,rt136,rt136,rt136,rt266,rt266,rt540,rt540,rt266,rt105,rt105,rt105,rt541,rt105,rt105,rt105,rt541,rt105,rt105,(115667047,2325398),(151515369,1746255),rt538,rt539],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt1,rt2,rt1,rt1,rt1,rt129,rt0,rt2,rt31,rt0,rt79,rt0,rt1,rt0,rt5,rt1,rt1,rt1,rt0,rt159,rt160,rt5,rt1,rt44,rt38] [rt13,rt13,rt13,rt13,rt13,rt13,rt30,rt30,rt43,rt43,rt30,rt23,rt23,rt23,rt80,rt23,rt23,rt23,rt80,rt23,rt23,rt161,rt94,rt44,rt38],
quote90 11901 110010083995 4268026335 222883580 1148154 0 0 [rt2,rt4,rt0,rt0,rt0,rt12,rt0,rt2,rt2,rt12,rt0,rt4,rt2,rt2,rt10,rt0,rt1,rt2,rt10,(143756333,1846495),(93537399,2910983),rt0,rt1,rt542,rt543] [rt154,rt154,rt154,(139316319,1913377),rt154,rt154,rt267,rt267,rt0,rt0,rt267,rt106,rt106,rt106,rt2,rt106,rt106,rt106,rt0,rt106,rt106,(121677353,2209966),(157078454,1682707),rt542,rt543],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt1,rt5,rt1,rt1,rt569,rt2,rt5,rt0,rt0,rt168,rt79,rt5,(327758812,720242),rt1,rt0,rt5,rt0,(297885330,825241),rt0,rt159,rt160,rt1,rt137,rt44,rt38] [rt13,rt13,rt13,rt13,rt13,rt13,rt30,rt30,rt43,rt43,rt30,rt23,rt23,rt23,rt80,rt23,rt23,rt23,rt80,rt23,rt23,rt161,rt94,rt44,rt38],
quote90 11901 104983261496 4059937330 197912512 1302421 0 0 [rt1,rt0,rt1,rt4,rt4,rt1,rt2,rt0,rt4,rt10,(158255686,1669260),rt2,rt2,rt4,rt0,rt4,rt1,rt0,rt4,(136299220,1958824),(88685305,3079087),rt1,rt1,rt683,(157915244,1673149)] [rt229,rt229,rt229,rt229,rt229,rt229,rt544,rt544,rt2,rt4,rt544,rt155,rt155,rt155,(182710197,1428370),rt155,rt155,rt155,rt0,rt155,rt155,(119813075,2245771),(155214175,1704003),rt683,(157915244,1673149)],
quote90 3310 119601377538 27356140 256466699 970818 0 0 [rt5,rt0,rt1,rt0,rt1,rt0,rt2,rt5,rt2,rt0,(198238484,1299720),rt0,rt1,rt0,rt0,rt0,rt2,rt1,rt1,(153785265,1720326),(99059513,2744302),rt5,(241445755,1043300),rt684,rt685] [rt0,rt0,rt0,rt0,rt0,rt0,rt545,rt545,rt686,rt686,rt545,rt156,rt156,rt156,rt1,rt156,rt156,rt156,(204083226,1254352),rt156,rt156,(124184586,2161812),(159585686,1654067),rt684,rt685],
quote90 11901 99736269865 5029821379 180570384 1446098 0 0 [rt4,rt10,rt12,rt0,rt0,rt2,rt0,rt2,rt1,rt0,rt2,rt0,rt4,rt1,rt4,rt0,rt4,rt59,rt20,(131120338,2036835),(86388397,3162227),rt5,(232873011,1091726),(151976717,1740985),(157659768,1676067)] [rt546,rt546,rt546,rt546,rt546,rt546,(79864356,3431976),(79864356,3431976),rt2,(158794206,1663108),(79864356,3431976),rt403,rt403,rt403,(177978089,1467574),rt403,rt403,rt403,(177978089,1467574),rt403,(107213961,2524714),(117806546,2284308),(153919455,1718793),(151976717,1740985),(157659768,1676067)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt1,rt4,rt5,rt1,rt129,rt5,rt2,rt0,rt168,rt79,rt5,rt5,rt0,rt5,rt5,rt1,rt5,rt0,rt159,rt160,rt5,rt137,rt44,rt38] [rt13,rt13,rt13,rt13,rt13,rt13,rt30,rt30,rt43,rt43,rt30,rt23,rt23,rt23,rt80,rt23,rt23,rt23,rt80,rt23,rt23,rt161,rt94,rt44,rt38],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt2,rt2,rt0,rt1,rt0,rt4,rt4,rt246,rt2,rt2,rt79,rt0,rt5,rt2,rt0,rt1,rt2,rt5,rt0,rt159,rt160,rt5,rt137,rt44,rt38] [rt13,rt13,rt13,rt13,rt13,rt13,rt30,rt30,rt43,rt43,rt30,rt23,rt23,rt23,rt80,rt23,rt23,rt23,rt80,rt23,rt23,rt161,rt94,rt44,rt38]]
private theorem success : checkAll p_27_3_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨13707767947368764,32287651670693080,30301078776493620,42972319345708296,25973733480497964,38118545674939880,39397370659174016,45633539699506296⟩,⟨13707766145740112,26712140289579740,25775628566921824,35772323402510676,22784580640255720,32455983571945688,33146582333195896,39810305956635088⟩,⟨13707765986844696,23005430160943816,20495938598759408,28584012029679880,18859471510758960,26804647334598208,25103036559096552,31838621639757164⟩,⟨13707765812531240,20843182504281724,20495938424445952,26703064545850032,18859471336445504,24956931852415160,25103036384783096,30272206330406356⟩,⟨13322355327213984,20333509766594656,19741696906274344,25601232887375772,18463962941570340,24222263907642796,24075906110131080,29040469674360280⟩,⟨8694151597676580,20333509515369660,18939278957666804,24942767246053136,15155866979966202,23723705433206500,22805806039096348,27990062105341432⟩,⟨6769104542842850,17413307060610370,16012098363790900,23625835117693448,11833909673681032,22610171731856492,19535870298517376,26031038980865688⟩,⟨3990974418277965,14857703947998316,15052029092368372,21797826349319372,11833907631768408,19926766461975968,19535868256604752,24471590845055920⟩,⟨13223249208,9709297640807000,12839817925188158,20409801636693028,7449372323207674,17158656740765466,17004003211950892,22956313409273032⟩,⟨9247601772,8517970423741429,12839813949540722,19480965303805732,7449368347560238,15967329523699898,17003999236303456,22225964624138216⟩,⟨9122796902,8517970298936559,12839813824735852,19480965179000864,7449368222755368,15967329398895028,17003999111498586,22225964499333344⟩,⟨1331499348,7296856185185418,6945468374341912,18528904221532452,7301965109802695,14746215285143886,14247432152645260,21477353278311228⟩,⟨1231166168,7296856084852238,6945468274008732,14242323127694804,6954252448597927,14391483799098396,13899719491440492,21336950841940964⟩]
private theorem credit : claim92 p_27_3_0_0_0 mn introIndices startCap (flat92 47656389647666416) qs92 = true := by decide +kernel
private theorem amount : price p_27_3_0_0_0 lg 47656389647666416 ≤ 92298719203471896 := by decide +kernel
theorem cert : Cert p_27_3_0_0_0 vx1 92298719203471896 := approve _ lg mn tickets _ success 47656389647666416 qs92 credit amount
theorem total : totalFee p_27_3_0_0_0 92298719203471896 ≤ 95697052020292656 := by decide +kernel
end p_27_3_0_0_0_v
namespace p_27_3_1_0_0_v
private def lg : Ledger := ⟨vx1,vx8,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![372382353937,76989966246,15554329943,798712360],
vx0,
vx0,
vx0,
![0,108768006428,0,0],
![2600798836056,0,12622434354,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,56620710,2114049183],
![11223870831439,630535580666,125121368368,0],
![35108785258842,461387129779,51685606329,0],
vx0,
![26360447061980,156505790528,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx35
  | some i => match i.val with
    | 1 => ![720380592707,55813600653,13372966611,223247960]
    | 3 => vx50
    | 4 => vx51
    | 5 => vx52
    | 7 => vx35
    | 9 => ![1314022419916,94142373820,16172214943,482326180]
    | 10 => ![1164446067851,92504182667,14324132547,512602426]
    | 12 => vx53
    | 13 => vx35
    | 15 => ![1837495494346,105259855371,21726444357,363112800]
    | 16 => ![2427515108504,120217438938,28168863717,249129866]
    | 17 => ![1500100100326,96270890686,17715279503,459503460]
    | 18 => vx35
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt1,rt1,rt2,rt1,rt589,rt0,rt566,rt2,rt0,rt423,rt2,rt5,rt4,rt0,rt2,rt1,rt5,rt0,(117740156,2285583),(76470057,3593034),rt1,rt1,rt528,rt529] [rt75,rt75,rt75,rt75,rt75,rt75,rt125,rt125,rt198,rt198,rt125,rt101,rt101,rt101,rt530,rt101,rt101,rt101,rt530,rt101,rt101,rt10,(150574409,1757003),rt528,rt529],
quote90 11901 71787867688 6355483293 250671290 991188 179350187 1456207 [rt2,rt1,rt4,rt1,rt2,rt2,rt2,rt0,rt1,rt4,(161777798,1629027),rt4,rt2,rt4,rt12,rt1,rt0,rt1,rt4,(137703735,1937668),(89599176,3047425),rt1,(235363104,1077660),rt531,rt532] [rt139,rt139,rt139,rt139,rt139,rt139,rt264,rt264,rt0,rt0,rt264,rt102,rt102,rt102,rt0,rt102,rt102,rt102,(184592961,1412771),rt102,rt102,(120164204,2239027),(155565304,1699992),rt531,rt532],
quote90 11901 68350635511 6487728124 223156647 1146611 167919836 1558866 [rt1,rt0,rt1,rt0,rt0,(211325855,1213440),rt1,(235692205,1075801),rt0,rt0,(136358835,1957926),rt2,rt2,rt2,rt0,rt0,rt1,rt2,rt5,(127567397,2096843),(83003799,3300307),rt1,(231529152,1099317),rt533,rt534] [rt135,rt135,rt135,rt135,rt135,rt135,rt265,rt265,rt586,rt586,rt265,rt103,rt103,rt103,rt535,rt103,rt103,rt103,rt535,rt103,rt103,(117630119,2287696),(153031219,1728939),rt533,rt534],
quote90 11901 92830635241 5424153274 135516770 1970611 0 0 [rt1,rt0,rt0,rt2,rt1,rt10,rt4,(191898360,1352247),rt12,rt10,rt425,rt4,rt2,rt10,rt4,rt0,rt2,rt2,rt2,(117665971,2287007),(76429751,3594946),rt1,rt0,rt536,rt537] [rt76,rt76,rt76,rt76,rt76,rt76,rt128,rt128,rt199,rt199,rt128,rt104,rt104,rt104,rt682,rt104,rt104,rt104,rt2,rt104,rt104,(115154763,2335323),(150555863,1757215),rt536,rt537],
quote90 11901 92503130820 5323931673 131413989 2032412 0 0 [rt0,rt4,rt0,(251300503,988976),rt0,rt129,rt1,rt0,rt0,rt0,rt79,rt0,rt0,rt0,rt0,rt2,rt0,rt5,rt0,rt159,rt160,rt1,rt137,rt44,rt38] [rt13,rt13,rt13,rt13,rt13,rt13,rt30,rt30,rt43,rt43,rt30,rt23,rt23,rt23,rt80,rt23,rt23,rt23,rt80,rt23,rt23,rt161,rt94,rt44,rt38],
quote90 11901 94141569991 5344790434 148368874 1782197 0 0 [rt4,rt0,rt1,rt0,rt0,rt2,rt2,rt2,rt5,(193173506,1341683),(119012329,2261150),rt2,rt2,rt1,rt0,rt1,rt5,rt5,rt5,(121503997,2213295),(78502957,3496574),rt5,rt1,rt538,rt539] [rt136,rt136,rt136,rt136,rt136,rt136,rt266,rt266,rt540,rt540,rt266,rt105,rt105,rt105,rt541,rt105,rt105,rt105,rt541,rt105,rt105,(115667047,2325398),(151515369,1746255),rt538,rt539],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt1,rt0,rt4,rt2,rt1,rt2,rt1,rt2,rt5,rt4,rt79,rt1,rt5,rt5,rt1,rt4,rt5,rt5,rt0,rt159,rt160,(273092573,912382),rt137,rt44,rt38] [rt13,rt13,rt13,rt13,rt13,rt13,rt30,rt30,rt43,rt43,rt30,rt23,rt23,rt23,rt80,rt23,rt23,rt23,rt80,rt23,rt23,rt161,rt94,rt44,rt38],
quote90 11901 110010083995 4268026335 222883580 1148154 0 0 [rt5,rt1,rt1,rt1,rt2,rt4,rt0,rt1,rt0,rt12,rt0,rt20,rt10,rt4,rt2,rt0,rt2,rt1,rt4,(143756333,1846495),(93537399,2910983),rt0,(237652429,1064728),rt542,rt543] [rt154,rt154,rt154,rt2,rt154,rt154,rt267,rt267,(188078732,1383892),(188078732,1383892),rt267,rt106,rt106,rt106,rt2,rt106,rt106,rt106,rt0,rt106,rt106,(121677353,2209966),(157078454,1682707),rt542,rt543],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt4,rt1,rt1,rt5,rt569,rt129,rt5,rt0,rt2,rt168,rt79,rt5,rt5,rt2,rt1,rt5,rt2,rt1,rt0,rt159,rt160,rt1,rt1,rt44,rt38] [rt13,rt13,rt13,rt13,rt13,rt13,rt30,rt30,rt43,rt43,rt30,rt23,rt23,rt23,rt80,rt23,rt23,rt23,rt80,rt23,rt23,rt161,rt94,rt44,rt38],
quote90 11901 105259036956 4046765374 199325105 1290718 0 0 [rt0,rt2,rt0,rt1,rt0,rt0,rt12,rt0,rt2,rt10,(155954673,1695544),rt2,rt0,rt10,rt0,rt20,rt1,rt0,rt0,(136721063,1952470),(88088268,3099771),rt0,rt1,(152253081,1737828),rt38] [rt547,rt547,rt547,rt547,rt547,rt547,(83366444,3285513),(83366444,3285513),(165757404,1583567),rt2,(83366444,3285513),rt330,rt330,rt330,rt2,rt330,rt330,rt330,rt2,rt330,rt330,(119918536,2243745),(155319636,1702798),(152253081,1737828),rt38],
quote90 2522 120216646172 15895424 250671290 991188 0 0 [rt1,rt2,rt5,rt5,rt1,rt0,rt4,rt5,rt0,rt2,(197593323,1305065),rt0,rt1,rt1,rt1,rt1,rt1,rt1,rt0,(154371526,1713629),(98892115,2749156),rt5,rt1,(154009562,1717763),(159050507,1660181)] [rt548,rt548,rt548,rt548,rt548,rt548,(105624618,2562620),(105624618,2562620),(210013306,1220855),(210013306,1220855),(105624618,2562620),rt331,rt331,rt331,rt0,rt331,rt331,rt331,(203738351,1256300),rt331,rt331,(124331152,2158998),(159732252,1652393),(154009562,1717763),(159050507,1660181)],
quote90 11901 96270015835 5171496709 162525430 1620486 0 0 [rt10,rt10,rt10,rt0,rt0,rt4,rt2,rt2,rt1,rt2,(132144130,2021414),rt4,rt12,rt4,rt10,rt4,rt4,rt2,rt59,(125731571,2132101),(81910223,3344921),rt5,rt1,(151248659,1749301),rt38] [rt549,rt549,rt549,rt549,rt549,rt549,(70638385,3899246),(70638385,3899246),(140450219,1896296),(140450219,1896296),(70638385,3899246),rt404,rt404,rt404,(168752118,1549359),rt404,rt404,rt404,(168752118,1549359),rt404,(101656239,2669005),(116480997,2309766),(152572263,1734182),(151248659,1749301),rt38],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt1,rt2,rt1,rt2,rt2,rt5,rt2,rt4,rt168,rt79,rt5,rt5,rt5,rt1,rt5,rt0,rt5,rt0,rt159,rt160,rt5,rt137,rt44,rt38] [rt13,rt13,rt13,rt13,rt13,rt13,rt30,rt30,rt43,rt43,rt30,rt23,rt23,rt23,rt80,rt23,rt23,rt23,rt80,rt23,rt23,rt161,rt94,rt44,rt38],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt1,rt0,rt2,rt1,rt129,rt1,rt246,rt1,rt0,rt79,rt0,rt5,rt1,rt0,rt1,rt0,rt5,rt0,rt159,rt160,rt1,rt137,rt44,rt38] [rt13,rt13,rt13,rt13,rt13,rt13,rt30,rt30,rt43,rt43,rt30,rt23,rt23,rt23,rt80,rt23,rt23,rt23,rt80,rt23,rt23,rt161,rt94,rt44,rt38]]
private theorem success : checkAll p_27_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨11228612372504526,29808496095828848,27821923201629384,40493163770844064,23494577905633728,35639390100075648,36918215084309784,43154384124642056⟩,⟨11228610570875874,24232984714715508,23296472992057584,33293167827646436,20305425065391484,29976827997081452,30667426758331656,37331150381770848⟩,⟨11228610411980460,20526274586079576,18016783023895176,26104856454815648,16380315935894724,24325491759733968,22623880984232336,29359466064892928⟩,⟨11228610237667004,18364026929417496,18016782849581720,24223908970985800,16380315761581268,22477776277550920,22623880809918880,27793050755542120⟩,⟨10843199752349746,17854354191730416,17262541331410104,23122077312511540,15984807366706102,21743108332778556,21596750535266852,26561314099496032⟩,⟨8068701953141895,17854353941649212,15718641012272062,22463611672332696,12676711406245746,21244549859486056,20326650465375908,25510906531620984⟩,⟨4289925186912697,14934127704680166,13532919007860736,21146655761763280,9354730317750866,20130992375926300,17056690942587208,23551859624935520⟩,⟨1511795062347798,12378524592068128,12572849736438208,19318646993389208,9354728275838244,17447587106045792,17056688900674586,21992411489125752⟩,⟨42760954380,9179593679598282,10360635270783528,17930618982288396,6550225551563375,15657416206572544,14524820557546262,20477130754868400⟩,⟨41213986692,8053266866539318,10360633723815840,17001785078080846,6550224004595687,14539967953468762,14524819010578574,19746784398413328⟩,⟨41051958486,8053266704511112,10360633561787634,17001784916052640,6550223842567481,14539967791440556,14524818848550368,19746784236385120⟩,⟨35134420584,6898777389229652,6732514698058847,16049725832343880,6550217925029579,13394579000113158,13282697488667844,18998174889122660⟩,⟨19970568268,6898762225377336,5772537409773232,12671279664582298,6046121198404828,13085239950028296,11818638637609792,18857757389233260⟩]
private theorem credit : claim92 p_27_3_1_0_0 mn introIndices startCap (flat92 45177234080699608) qs92 = true := by decide +kernel
private theorem amount : price p_27_3_1_0_0 lg 45177234080699608 ≤ 89819563636510965 := by decide +kernel
theorem cert : Cert p_27_3_1_0_0 vx1 89819563636510965 := approve _ lg mn tickets _ success 45177234080699608 qs92 credit amount
theorem total : totalFee p_27_3_1_0_0 89819563636510965 ≤ 93217896453331725 := by decide +kernel
end p_27_3_1_0_0_v
namespace p_27_8_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,0,2918437660,0],
vx0,
vx0,
![1649557094419,90339794749,22659420045,429657346],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,58253330455,177944441196,1232174168],
![16717334064109,700293556365,0,0],
![30354213288522,522469525604,0,0],
vx0,
![26371851282980,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx30
  | some i => match i.val with
    | 1 => ![720380497283,55813594193,13372966726,223247886]
    | 3 => ![1438310386283,70723965148,20641795451,187603446]
    | 4 => ![1076206724283,68395936109,16975603555,205581886]
    | 5 => vx30
    | 7 => ![1515229174971,101591042345,15854077632,477363257]
    | 9 => ![1515229174971,101591042345,23178657878,477363257]
    | 10 => vx30
    | 12 => ![2574954671072,115270799899,24354031162,406070931]
    | 13 => vx30
    | 15 => ![2186638344242,110466121418,22067217873,425350231]
    | 16 => ![2761054264172,123986939015,28604459751,396830591]
    | 17 => ![2187861846172,109779696879,21734206371,425288911]
    | 18 => vx30
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt2,rt0,rt0,rt0,rt0,rt81,rt1,rt2,rt92,rt0,rt1,rt0,rt0,rt2,rt2,rt1,rt2,rt298,rt299,rt5,(227558960,1121744),rt268,rt550] [rt15,rt15,rt15,rt15,rt15,rt15,rt33,rt33,rt60,rt60,rt33,rt50,rt50,rt50,rt147,rt50,rt50,rt50,rt147,rt50,rt300,rt268,(150407085,1758915),rt268,rt550],
quote90 11901 70723119501 6396448650 250671290 991188 175856525 1485151 [rt2,rt1,rt2,rt2,rt0,rt20,rt2,(162090286,1625457),rt2,rt4,rt2,rt10,rt0,rt2,rt4,rt4,rt0,rt4,rt20,(134024238,1993093),(74591777,3683373),rt1,(235091425,1079194),rt687,rt688] [rt57,rt57,rt57,rt57,rt57,rt57,rt89,rt89,rt4,rt4,rt89,rt115,rt115,rt115,rt2,rt115,rt115,rt115,rt2,rt115,(112313375,2403091),(154200006,1715588),(155385735,1702043),rt687,rt688],
quote90 11901 68395151855 6486015392 223363142 1145445 168075218 1557091 [rt0,rt2,rt1,rt0,rt1,rt124,rt2,rt93,rt2,rt0,rt109,rt0,rt2,rt0,rt2,rt2,rt1,rt1,rt31,rt301,rt302,rt5,rt1,rt551,rt552] [rt18,rt18,rt18,rt18,rt18,rt18,rt34,rt34,rt61,rt61,rt34,rt51,rt51,rt51,rt148,rt51,rt51,rt51,rt148,rt51,rt303,(152782372,1731782),(152874645,1730728),rt551,rt552],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt0,rt0,rt1,rt1,rt2,rt12,rt10,rt19,rt10,rt10,rt14,rt12,rt4,rt10,rt2,rt1,rt0,rt4,rt2,rt71,rt52,rt1,rt4,rt68,rt63] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt116,rt162,rt68,rt63],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt0,rt0,rt0,rt5,rt2,rt2,rt143,rt90,rt0,rt73,rt14,rt0,rt1,rt0,rt1,rt0,rt5,rt211,rt1,rt304,rt52,rt31,(227332946,1123020),rt68,rt63] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt116,(150257699,1760621),rt68,rt63],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt0,rt4,rt4,rt0,rt1,rt170,rt4,rt91,rt5,rt0,rt14,rt0,rt1,rt1,rt0,rt4,rt5,rt0,rt5,rt305,rt52,rt5,rt1,rt68,rt63] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt116,(155274535,1703314),rt68,rt63],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt1,rt2,rt2,rt1,rt2,rt0,rt19,rt5,rt4,rt14,rt0,rt5,rt1,rt1,rt0,rt0,rt1,rt4,rt71,rt52,rt5,rt269,rt68,rt63] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt116,rt162,rt68,rt63],
quote90 11901 115270015152 4037354974 223431406 1145059 0 0 [rt2,rt0,rt0,rt0,rt0,rt10,rt2,(169125156,1545097),rt4,rt12,rt0,rt2,rt4,rt4,rt2,rt0,rt1,rt2,rt4,(136799639,1951286),(79528503,3447912),rt1,(236141188,1073265),rt689,rt690] [rt236,rt236,rt236,rt236,rt236,rt236,rt553,rt553,rt691,rt691,rt553,rt185,rt185,rt185,rt692,rt185,rt185,rt185,rt692,rt185,(119746639,2247047),(153755338,1720667),(156079585,1694118),rt689,rt690],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt1,rt2,rt5,rt121,rt0,rt69,rt19,rt0,rt2,rt14,rt5,rt1,rt0,rt0,rt31,rt0,rt211,rt1,rt71,rt52,rt5,rt269,rt68,rt63] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt116,rt162,rt68,rt63],
quote90 11901 110465212305 3798101058 202451469 1264816 0 0 [rt1,rt1,rt1,rt1,rt4,rt2,rt4,(153244509,1726503),rt4,rt10,rt596,rt0,rt1,rt4,rt2,rt2,rt0,rt0,rt1,(130534397,2045662),(72418045,3802069),rt0,rt1,(151905098,1741803),(157633997,1676361)] [rt554,rt554,rt554,rt554,rt554,rt554,rt59,rt59,rt662,rt662,rt59,rt405,rt405,rt405,rt2,rt405,rt405,rt405,rt2,rt405,(109040372,2481153),(152440971,1735682),(154513275,1712010),(151905098,1741803),(157633997,1676361)],
quote90 0 123986039673 0 202924386 1260898 0 0 [rt5,rt0,rt5,rt0,rt5,rt2,rt4,rt622,rt0,rt2,rt1,rt1,rt5,rt0,rt0,rt2,rt2,rt1,rt4,(148444649,1781332),(82936173,3303066),rt5,(240545777,1048384),(153615127,1722269),(158803887,1662998)] [rt0,rt0,rt0,rt0,rt0,rt0,rt209,rt209,rt306,rt306,rt209,rt113,rt113,rt113,rt458,rt113,rt113,rt113,rt458,rt113,(124877593,2148503),(156139630,1693432),(158990838,1660862),(153615127,1722269),(158803887,1662998)],
quote90 11901 109778875244 4619352493 199396315 1290128 0 0 [rt4,rt12,rt2,rt0,rt1,rt1,rt2,rt2,rt1,rt0,rt10,rt0,rt2,rt0,rt2,rt0,rt10,rt4,rt2,(129622036,2059405),(72440449,3800845),rt0,(233426343,1088600),(151908740,1741761),(157636489,1676333)] [rt555,rt555,rt555,rt555,rt555,rt555,(87013760,3136999),(87013760,3136999),(142397874,1866958),(142397874,1866958),(87013760,3136999),rt406,rt406,rt406,(149242411,1772219),rt406,rt406,rt406,(149242411,1772219),rt406,(109074106,2480349),(152253222,1737826),(154285185,1714615),(151908740,1741761),(157636489,1676333)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt4,rt0,rt5,rt1,rt2,rt69,rt19,rt0,rt0,rt14,rt5,rt252,rt5,rt5,rt1,rt1,rt0,rt0,rt71,rt52,rt5,rt269,rt68,rt63] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt116,rt162,rt68,rt63],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt0,rt0,rt2,rt1,rt88,rt2,rt19,rt2,rt0,rt14,rt0,rt5,rt4,rt0,rt1,rt0,rt211,rt2,rt71,rt52,rt5,rt269,rt68,rt63] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt116,rt162,rt68,rt63]]
private theorem success : checkAll p_27_8_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨19400532737838284,37980416461162608,35993843566963148,48665084136177824,31666498270967492,43811310465409408,45090135449643544,51326304489975832⟩,⟨19400520315496080,32404894459335716,31468382736677796,41465077572266656,28477334810011688,38148737741701664,38839336502951872,45503060126391056⟩,⟨19400519623977156,28416309061946748,26188692235891868,34276765666812340,24552225147891420,32497400971730664,30795790196229020,37531375276889624⟩,⟨17894662138397582,26319610272290972,26188688664368552,32395814785772636,24552221576368104,30649682092337760,30795786624705704,35964956570328960⟩,⟨16236467749594848,25695732375182764,25267126699928588,31259709575854296,23803508671919404,29891401925242568,29743782837626116,34730768697666512⟩,⟨12609302622741032,25207901977584140,24138294014174096,30564212108807580,19570948827466028,28588055278614508,28377792578696680,33669227607824692⟩,⟨9892494536937452,20844096509223064,20844291386503704,29033832698339940,15844225524982308,27160401036117028,24681015823619820,31468370456851720⟩,⟨7193913871886092,18214688065699516,19810700890005172,27067576348117756,15844222683196328,24443460950398936,24681012981833840,29838769649511224⟩,⟨11989311568,10638732346146120,17287342740612668,25296997945865420,9502786529563416,20351559515941928,21831671207929000,28093801545063416⟩,⟨8015183040,9333363911056298,17287338766484140,24314214191951280,9502782555434888,19020417752073704,21831667233800472,27325438020366248⟩,⟨7878846178,9333363774719436,17287338630147278,24314214055614416,9502782419098026,19020417615736840,21831667097463608,27325437884029384⟩,⟨5426289792,7995362749677722,9188046323811580,23306862328777744,9502779966541640,17655998928697270,18690820864063428,26537866892140148⟩,⟨5324899136,7995362648287066,9188046222420924,17183403545808854,9050266791805658,17195968533067588,18238307689327448,26384009430589376⟩]
private theorem credit : claim92 p_27_8_0_0_0 mn introIndices startCap (flat92 53349151549533168) qs92 = true := by decide +kernel
private theorem amount : price p_27_8_0_0_0 lg 53349151549533168 ≤ 97586079900881260 := by decide +kernel
theorem cert : Cert p_27_8_0_0_0 vx1 97586079900881260 := approve _ lg mn tickets _ success 53349151549533168 qs92 credit amount
theorem total : totalFee p_27_8_0_0_0 97586079900881260 ≤ 101022352377763720 := by decide +kernel
end p_27_8_0_0_0_v
namespace p_27_8_8_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
vx47,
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
![0,1142020747353,165089576686,1341944095],
![16290793326587,0,0,0],
![761249467789,0,0,0],
![27398866614996,0,0,0],
vx25] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1515229174706,101591303943,15341267168,477363166]
  | some i => match i.val with
    | 1 => vx34
    | 3 => ![1433264433613,69078160550,20739596150,176574172]
    | 4 => ![1076206724283,68395936109,16975603556,199951692]
    | 5 => vx54
    | 7 => ![1515229174706,101591303943,15854077506,477363166]
    | 9 => ![1515229174706,101591303943,23178657878,477363166]
    | 10 => ![1515229174706,101591303943,15341267168,477363166]
    | 12 => ![2602263565994,115515331998,24270070152,388657077]
    | 13 => vx54
    | 15 => ![2214800173186,111246767473,21929722272,414024577]
    | 16 => vx48
    | 17 => ![2188546384906,110659126533,21607534518,415744457]
    | 18 => vx54
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt0,rt2,rt0,rt1,rt0,rt0,rt81,rt0,rt656,rt92,rt1,rt308,rt0,rt0,rt0,rt0,rt363,rt4,rt253,rt254,rt1,rt472,rt114,rt179] [rt15,rt15,rt15,rt15,rt15,rt15,rt33,rt33,rt60,rt60,rt33,rt39,rt39,rt39,rt131,rt39,rt39,rt39,rt131,rt39,rt255,rt114,(139555854,1909768),rt114,rt179],
quote90 11901 69077374201 6459767419 245868008 1018320 170456489 1529890 [rt4,rt0,rt2,rt0,rt2,rt10,rt0,rt2,rt0,rt12,(170713008,1527764),rt10,rt2,rt2,rt4,rt2,rt1,rt1,rt10,(126106069,2124909),(55741619,4977153),rt0,rt2,(141392249,1882106),(151124531,1750719)] [rt587,rt587,rt587,rt587,rt587,rt4,(91255595,2990037),(91255595,2990037),(149339630,1771108),(149339630,1771108),(91255595,2990037),rt407,rt407,rt407,(114839345,2342846),rt407,rt407,rt407,(114839345,2342846),rt407,(113081774,2384765),(144601491,1833764),(144601491,1833764),(141392249,1882106),(151124531,1750719)],
quote90 11901 68395151855 6486015392 223363142 1145445 168075218 1557091 [rt0,rt0,rt0,rt4,rt0,rt124,rt0,rt93,rt2,rt1,rt109,rt1,rt2,rt0,rt4,rt2,rt1,rt0,rt5,rt256,rt257,rt31,rt637,rt217,rt218] [rt18,rt18,rt18,rt18,rt18,rt18,rt34,rt34,rt61,rt61,rt34,rt40,rt40,rt40,rt132,rt40,rt40,rt40,rt132,rt40,rt258,(141931141,1873989),(142023414,1872599),rt217,rt218],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt1,rt1,rt1,rt2,rt0,rt0,rt2,rt19,rt4,rt12,rt14,rt4,rt55,rt10,rt2,rt0,rt4,rt64,rt1,rt65,rt41,rt2,rt87,rt24,rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt117,rt120,rt24,rt22],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt2,rt2,rt2,rt5,rt4,rt4,rt1,rt90,rt0,rt73,rt14,rt0,rt55,rt2,rt1,rt2,rt0,rt64,rt2,rt259,rt41,rt1,rt1,rt24,rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt117,(139406468,1912019),rt24,rt22],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt5,rt0,rt0,rt1,rt4,rt170,rt2,rt91,rt5,rt0,rt14,rt2,rt55,rt5,rt0,rt0,rt1,rt64,rt5,rt260,rt41,rt5,rt576,rt24,rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt117,(144423304,1836448),rt24,rt22],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt4,rt1,rt2,rt4,rt2,rt2,rt19,rt31,rt2,rt14,rt4,rt55,rt5,rt1,rt1,rt0,rt2,rt1,rt65,rt41,rt5,rt1,rt24,rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt117,rt120,rt24,rt22],
quote90 11901 115514524943 4026632133 222661120 1149410 0 0 [rt4,rt0,rt1,rt2,rt2,rt10,rt0,rt2,rt0,rt4,rt4,rt12,rt2,rt2,rt12,rt1,rt4,rt2,rt20,rt638,rt639,rt0,rt1,rt310,rt311] [rt150,rt150,rt2,rt150,rt2,rt2,rt219,rt219,rt476,rt476,rt219,rt84,rt84,rt84,rt312,rt84,rt84,rt84,rt312,rt84,rt640,(145170847,1825188),(145170847,1825188),rt310,rt311],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt1,rt2,rt1,rt1,rt0,rt69,rt19,rt2,rt2,rt14,rt5,rt55,rt4,rt1,rt5,rt0,rt64,rt1,rt65,rt41,rt5,rt87,rt24,rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt117,rt120,rt24,rt22],
quote90 11901 111245966357 3760809638 201190038 1275267 0 0 [rt1,rt2,rt2,rt2,rt0,rt10,rt2,(152289676,1737410),rt12,rt4,rt641,rt1,rt0,rt2,rt0,rt10,rt0,rt1,rt1,rt642,rt643,rt0,(217211544,1180194),rt313,rt493] [rt100,rt100,rt100,rt100,rt100,rt100,rt220,rt220,rt4,rt365,rt220,rt85,rt85,rt85,rt314,rt85,rt85,rt85,rt314,rt85,rt644,rt693,rt693,rt313,rt493],
quote90 0 126552603763 0 202924386 1260898 0 0 [rt1,rt0,rt0,rt4,rt5,rt2,rt0,rt578,rt4,rt1,rt486,rt1,rt1,rt0,rt2,rt1,rt0,rt1,rt4,rt374,rt487,rt5,(225023685,1136065),rt315,rt316] [rt77,rt77,rt77,rt77,rt77,rt77,rt133,rt133,rt222,rt222,rt133,rt10,rt10,rt10,rt223,rt10,rt10,rt10,rt223,rt10,rt488,(147771280,1789024),(148731373,1778056),rt315,rt316],
quote90 11901 110658329378 4583406785 198234192 1299756 0 0 [rt12,rt4,rt10,rt2,rt1,rt0,rt2,rt10,rt0,rt2,rt2,rt0,rt20,rt0,rt4,rt2,rt12,rt2,rt4,(121088874,2221268),(53695220,5173666),rt0,(216877671,1182080),rt646,rt647] [rt221,rt221,rt221,rt221,rt221,rt221,rt478,rt478,rt648,rt648,rt478,rt180,rt180,rt180,rt649,rt180,rt180,rt180,rt649,rt180,(108930289,2483779),(143347192,1852658),(143347192,1852658),rt646,rt647],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt0,rt2,rt446,rt0,rt2,rt69,rt19,rt0,rt73,rt14,rt31,rt55,rt5,rt5,rt1,rt2,rt64,rt0,rt65,rt41,rt5,rt87,rt24,rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt117,rt120,rt24,rt22],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt2,rt2,rt1,rt0,rt2,rt2,rt19,rt1,rt0,rt14,rt0,rt55,rt1,rt0,rt0,rt0,rt2,rt1,rt65,rt41,rt0,rt1,rt24,rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt117,rt120,rt24,rt22]]
private theorem success : checkAll p_27_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨19400582262132104,37980465985456432,35993893091256968,48665133660471648,31666547795261312,43811359989703232,45090184973937360,51326354014269648⟩,⟨19400582063837612,32404956207677248,31468444485019328,41465139320608184,28477396558353224,38148799490043192,38839398251293408,45503121874732592⟩,⟨19400581372051404,28416370810021008,26188753983966116,34276827414886588,24552286895965672,32497462719804920,30795851944303264,37531437024963872⟩,⟨17894706740499402,26319654874392792,26188733266470368,32395859387874452,24552266178469924,30649726694439580,30795831226807516,35965001172430776⟩,⟨16236495872861072,25695760498448876,25267154823194696,31259737699120404,23803536795185504,29891430048508680,29743810960892224,34730796820932628⟩,⟨12609329553185678,25207928908028820,24138320944618788,30564239039252260,19570975757910696,28588082209059216,28377819509141360,33669254538269380⟩,⟨7119398784276023,21720290451759416,20844315542081404,29033856853917640,15844249680559980,27247310192177888,24681039979197516,31468394612429428⟩,⟨7119396520159819,18214712798946732,19829361144496076,27067601081365232,15844247416443776,24443485683646468,24681037715081312,29838794382758712⟩,⟨33360269052,10638753717103604,17287364111570146,25297019316822848,12383184749236424,19399293030793464,21831692578886480,28093822916020904⟩,⟨32626245604,9333388522118862,17287363377546698,24314238803013800,12383184015212976,18538420114983872,21831691844863032,27325462631428812⟩,⟨32370485354,9333388266358612,17287363121786448,24314238547253552,12383183759452726,18538419859223624,21831691589102784,27325462375668560⟩,⟨30058897796,7995387382285726,9188070956419584,23306886961385748,9502804599149644,17656023561305274,18690845496671432,26537891524748152⟩,⟨29955910248,7995387279298178,9188070853432036,17183428176819966,9050291422816770,17195993164078700,18238332320338560,26384034061600488⟩]
private theorem credit : claim92 p_27_8_8_0_0 mn introIndices startCap (flat92 53349191519538544) qs92 = true := by decide +kernel
private theorem amount : price p_27_8_8_0_0 lg 53349191519538544 ≤ 93311905147170877 := by decide +kernel
theorem cert : Cert p_27_8_8_0_0 vx1 93311905147170877 := approve _ lg mn tickets _ success 53349191519538544 qs92 credit amount
theorem total : totalFee p_27_8_8_0_0 93311905147170877 ≤ 96748177624053337 := by decide +kernel
end p_27_8_8_0_0_v
namespace p_27_9_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,0,4982393018,0],
vx0,
![0,0,20595464687,0],
![1649557094419,90339794749,0,429657346],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,58253330455,4137609745,1232174168],
![16717334064109,700293556365,173806831452,0],
![30354213288522,19233382588,0,0],
![0,337181494932,0,0],
![26371851282980,166054648085,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx5
  | some i => match i.val with
    | 1 => ![720380497283,55813594193,13372966725,223247886]
    | 3 => ![1394480306774,70141867088,21491345594,189778846]
    | 4 => ![1076206724283,68395936109,16975603554,205581886]
    | 5 => vx5
    | 7 => ![1515229174971,101591184214,15854077506,477363257]
    | 9 => ![1515229174971,101591184214,23178657878,477363257]
    | 10 => vx5
    | 12 => ![2574952149303,114653617078,24410020461,406070931]
    | 13 => vx5
    | 15 => ![2181550736403,110507967091,22087577600,425602811]
    | 16 => ![2750204637172,133775797851,28858418596,397369331]
    | 17 => ![2162443598991,107275331436,20355874390,430969771]
    | 18 => vx5
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt0,rt0,rt0,rt232,rt2,rt81,rt1,rt0,rt92,rt0,rt5,rt0,rt1,rt1,rt2,(241589372,1042489),rt1,rt298,rt299,rt1,(227558960,1121744),rt268,rt550] [rt15,rt15,rt15,rt15,rt15,rt15,rt33,rt33,rt60,rt60,rt33,rt50,rt50,rt50,rt147,rt50,rt50,rt50,rt147,rt50,rt300,rt268,(150407085,1758915),rt268,rt550],
quote90 11901 70141016145 6418844623 250283769 993377 173946521 1500975 [rt2,rt1,rt0,rt2,rt0,rt4,rt1,(167989940,1558065),rt0,rt2,(167975949,1558225),rt10,rt4,rt12,rt2,rt0,rt1,rt5,rt2,(136351773,1958033),(73789208,3727197),rt2,(235971787,1074222),(152128020,1739256),(157786506,1674619)] [rt234,rt234,rt234,rt234,rt234,rt234,rt455,rt455,rt2,rt2,rt455,rt172,rt172,rt172,(152021136,1740477),rt172,rt172,rt172,(152021136,1740477),rt172,(111104943,2431913),(154040770,1717407),(155967619,1695397),(152128020,1739256),(157786506,1674619)],
quote90 11901 68395151855 6486015392 223363142 1145445 168075218 1557091 [rt5,rt0,rt4,rt2,rt0,rt124,rt1,rt93,rt0,rt1,rt109,rt0,rt1,rt1,rt0,rt0,rt0,rt2,rt5,rt301,rt302,rt5,(231292262,1100655),rt551,rt552] [rt18,rt18,rt18,rt18,rt18,rt18,rt34,rt34,rt61,rt61,rt34,rt51,rt51,rt51,rt148,rt51,rt51,rt51,rt148,rt51,rt303,(152782372,1731782),(152874645,1730728),rt551,rt552],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt4,rt10,rt1,rt2,rt0,rt10,rt2,rt19,rt10,rt20,rt14,rt2,rt2,rt4,rt2,rt0,rt0,rt0,rt0,rt71,rt52,rt1,rt0,rt68,rt63] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt116,rt162,rt68,rt63],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt4,rt0,rt0,rt5,rt0,rt4,rt143,rt90,rt0,rt2,rt14,rt1,rt5,rt0,rt0,rt2,rt1,rt1,rt4,rt304,rt52,rt5,rt1,rt68,rt63] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt116,(150257699,1760621),rt68,rt63],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt1,rt0,rt1,rt4,rt0,rt170,rt0,rt91,rt1,rt2,rt14,rt0,rt1,rt5,rt1,rt2,rt5,rt0,rt1,rt305,rt52,rt5,rt1,rt68,rt63] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt116,(155274535,1703314),rt68,rt63],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt4,rt0,rt0,rt4,rt0,rt0,rt1,rt19,rt31,rt73,rt14,rt1,rt5,rt5,rt5,rt2,rt2,rt1,rt1,rt71,rt52,rt1,rt269,rt68,rt63] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt116,rt162,rt68,rt63],
quote90 11901 114652792563 4064422928 223945070 1142158 0 0 [rt2,rt0,rt0,rt1,rt0,rt2,rt2,(169513971,1540656),rt0,rt0,rt2,rt4,rt20,rt20,rt20,rt2,rt0,rt1,rt10,(136953034,1948976),(79528459,3447914),rt2,(236199208,1072937),(153061103,1728598),(158424860,1667327)] [rt2,rt2,rt2,rt2,rt4,rt2,(101616535,2670156),(101616535,2670156),(166295291,1577423),rt2,(101616535,2670156),rt408,rt408,rt408,(163845187,1605411),rt408,rt408,rt408,rt2,rt408,(119746573,2247048),(153586495,1722596),(156117934,1693679),(153061103,1728598),(158424860,1667327)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt5,rt4,rt5,rt1,rt88,rt69,rt19,rt0,rt73,rt14,rt5,rt5,rt0,rt2,rt5,rt1,rt1,rt2,rt71,rt52,rt5,rt269,rt68,rt63] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt116,rt162,rt68,rt63],
quote90 11901 110507173913 3796096832 202638256 1263269 0 0 [rt4,rt1,rt2,rt1,rt0,rt10,rt12,(153385897,1724888),rt2,rt12,(162332372,1622692),rt0,rt2,rt2,rt0,rt12,rt1,rt2,rt1,(130590178,2044821),(72324888,3807155),rt0,(233792531,1086532),rt694,rt695] [rt230,rt230,rt230,rt230,rt230,rt230,rt556,rt556,rt696,rt696,rt556,rt186,rt186,rt186,rt2,rt186,rt186,rt186,(149004331,1774938),rt186,(108900105,2484499),(152452450,1735550),(154527220,1711850),rt694,rt695],
quote90 0 133774968108 0 264756064 941683 0 0 [rt1,rt1,rt5,rt2,rt5,rt1,rt0,(200405626,1281766),rt1,rt0,(202463199,1264719),rt0,rt5,rt1,rt2,rt1,rt2,rt5,rt0,(149140427,1773384),(82737504,3311171),rt5,(240808947,1046898),rt697,rt698] [rt231,rt231,rt231,rt231,rt231,rt231,rt557,rt557,rt699,rt699,rt557,rt187,rt187,rt187,rt0,rt187,rt187,rt187,rt0,rt187,(124578456,2154248),(158817418,1662843),(159164782,1658875),rt697,rt698],
quote90 11901 107274475554 4721714192 186751068 1394892 0 0 [rt10,rt10,rt10,rt0,rt2,rt2,rt10,rt10,rt1,rt2,rt10,rt0,rt20,rt4,rt4,rt0,rt2,rt10,rt12,(125845785,2129908),(71975017,3826260),rt2,(231998020,1096668),(151833070,1742626),rt63] [rt558,rt558,rt558,rt558,rt558,rt558,(86054873,3175834),(86054873,3175834),(140828657,1890596),(140828657,1890596),(86054873,3175834),rt409,rt409,rt409,(148283525,1783172),rt409,rt409,rt409,(148283525,1783172),rt409,(108373302,2497063),(151568137,1745652),(153341122,1725399),(151833070,1742626),rt63],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt0,rt0,rt0,rt1,rt4,rt1,rt19,rt0,rt2,rt14,rt5,rt1,rt5,rt5,rt0,rt1,rt4,rt4,rt71,rt52,rt5,rt269,rt68,rt63] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt116,rt162,rt68,rt63],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt1,rt1,rt2,rt2,rt88,rt2,rt19,rt10,rt2,rt14,rt0,rt5,rt1,rt2,rt1,rt2,rt211,rt0,rt71,rt52,rt1,rt269,rt68,rt63] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt116,rt162,rt68,rt63]]
private theorem success : checkAll p_27_9_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17227257527603486,35807141250927804,33820568356728340,46491808925943016,29493223060732684,41638035255174600,42916860239408736,49153029279741016⟩,⟨17227248651199962,30231622795039588,29295111072381672,39291805907970528,26304063145715568,35975466077405536,36666064838655744,43329788462094928⟩,⟨17227247959948324,26243037397917932,24015420571863044,32103494002783520,22378953483862596,30324129307701844,28622518532200196,35358103612860800⟩,⟨15721381122364278,24146329256257664,24015407648335244,30222533769739332,22378940560334796,28476401076304448,28622505608672396,33791675554295652⟩,⟨14063177734598488,23522442360185828,23093836684931660,29086419560857368,21630218656922484,27718111910245632,27570492822629180,32557478682669576⟩,⟨12024841517016450,23034599891273260,21329455535628684,28390910022496692,17397646741155130,26414753192303616,26204490492385796,31495925521513784⟩,⟨5041136135384245,19516930940260564,18670990941651040,26860532253487272,13670925080129620,24987100591264324,22507715378767152,29295070011999040⟩,⟨5041131663349205,16041385990597876,17632268848262234,24894274273016028,13670920608094580,22270158875297176,22507710906732112,27665467574409492⟩,⟨23234345200,10231329470549226,15114038874556686,23123694079809460,8817227229091611,19048533465295640,19658367341873020,25920497679007428⟩,⟨21609111000,8975952847007785,15114037249322486,22140912674789640,8817225603857411,17793156841754196,19658365716638820,25152136503204592⟩,⟨21428010312,8975952665907097,15114037068221798,22140912493688952,8817225422756723,17793156660653508,19658365535538132,25152136322103904⟩,⟨16901583968,7689188766215830,8124196893699002,21133558692982356,8659359257562675,16506392760962240,16783539249677712,24364563256344700⟩,⟨16800193308,7689188664825170,8124196792308342,15813368656940204,8247009520173028,16086525802678894,16371189512288064,24210705794793928⟩]
private theorem credit : claim92 p_27_9_0_0_0 mn introIndices startCap (flat92 51175876338420872) qs92 = true := by decide +kernel
private theorem amount : price p_27_9_0_0_0 lg 51175876338420872 ≤ 95412804689797984 := by decide +kernel
theorem cert : Cert p_27_9_0_0_0 vx1 95412804689797984 := approve _ lg mn tickets _ success 51175876338420872 qs92 credit amount
theorem total : totalFee p_27_9_0_0_0 95412804689797984 ≤ 98811137506618744 := by decide +kernel
end p_27_9_0_0_0_v
namespace p_27_9_1_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,0,2918437660,0],
vx43,
![0,90339794749,22659420045,0],
![1649557094419,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,58253330455,177944441196,1232174168],
![16717334064109,700293556365,0,0],
![761249467789,356414877520,0,0],
![29592963820734,0,0,0],
![26371851282980,166054648085,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx5
  | some i => match i.val with
    | 1 => ![720380497282,55813594193,13372966726,223247886]
    | 3 => ![1438310386282,70723965148,20641795102,187603446]
    | 4 => ![1076206724282,68395936109,16975603555,205581886]
    | 5 => vx5
    | 7 => ![1515229174971,101591184214,15854077632,477363257]
    | 9 => ![1515229174971,101591184214,23178657878,477363257]
    | 10 => vx5
    | 12 => ![2574954671071,115270799899,24354031162,406070931]
    | 13 => vx5
    | 15 => ![2181550736403,110507967091,22087577600,425602811]
    | 16 => ![2750204637171,133775797851,28858418486,397369331]
    | 17 => ![1834049069101,104587801689,18569224792,443230851]
    | 18 => vx5
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt1,rt2,rt0,rt2,rt232,rt1,rt81,rt0,rt656,rt92,rt2,rt5,rt2,rt0,rt0,rt1,rt1,rt0,rt298,rt299,rt5,(227558960,1121744),rt268,rt550] [rt15,rt15,rt15,rt15,rt15,rt15,rt33,rt33,rt60,rt60,rt33,rt50,rt50,rt50,rt147,rt50,rt50,rt50,rt147,rt50,rt300,rt268,(150407085,1758915),rt268,rt550],
quote90 11901 70723119501 6396448650 202924386 1260898 175856525 1485151 [rt0,rt1,rt1,rt0,rt1,rt10,rt1,rt4,rt4,rt10,(171069094,1524814),rt4,rt1,rt12,rt4,rt4,rt0,rt2,rt12,(134024238,1993093),(74591777,3683373),rt2,rt1,rt687,rt688] [rt57,rt57,rt57,rt57,rt57,rt57,rt89,rt89,rt2,rt2,rt89,rt115,rt115,rt115,rt650,rt115,rt115,rt115,rt650,rt115,(112313375,2403091),(154200006,1715588),(155385735,1702043),rt687,rt688],
quote90 11901 68395151855 6486015392 223363142 1145445 168075218 1557091 [rt2,rt0,rt1,rt0,rt0,rt124,rt1,rt93,rt0,rt2,rt109,rt2,rt2,rt0,rt2,rt0,rt1,rt0,rt1,rt301,rt302,rt0,rt1,rt551,rt552] [rt18,rt18,rt18,rt18,rt18,rt18,rt34,rt34,rt61,rt61,rt34,rt51,rt51,rt51,rt148,rt51,rt51,rt51,rt148,rt51,rt303,(152782372,1731782),(152874645,1730728),rt551,rt552],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt5,rt4,rt1,rt0,rt1,rt10,rt10,rt19,rt2,rt4,rt14,rt12,rt2,rt10,rt0,rt1,rt0,rt1,rt1,rt71,rt52,rt0,rt0,rt68,rt63] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt116,rt162,rt68,rt63],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt0,rt2,rt1,rt5,rt1,rt0,rt143,rt90,rt1,rt73,rt14,rt1,rt5,rt2,rt2,rt0,rt1,rt211,rt2,rt304,rt52,rt5,(227332946,1123020),rt68,rt63] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt116,(150257699,1760621),rt68,rt63],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt0,rt2,rt1,rt2,rt1,rt170,rt0,rt91,rt5,rt2,rt14,rt0,rt5,rt1,rt1,rt4,rt5,rt2,rt5,rt305,rt52,rt31,rt1,rt68,rt63] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt116,(155274535,1703314),rt68,rt63],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt0,rt1,rt1,rt0,rt2,rt0,rt19,rt1,rt73,rt14,rt0,rt5,rt5,rt5,rt2,rt0,rt0,rt2,rt71,rt52,rt5,rt1,rt68,rt63] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt116,rt162,rt68,rt63],
quote90 11901 115270015152 4037354974 223431406 1145059 0 0 [rt0,rt1,rt0,rt1,rt0,rt4,rt0,(169125156,1545097),rt2,rt2,rt0,rt10,rt4,rt2,rt10,rt1,rt2,rt1,rt2,(136799639,1951286),(79528503,3447912),rt2,(236141188,1073265),rt689,rt690] [rt236,rt236,rt236,rt236,rt2,rt236,rt553,rt553,rt691,rt691,rt553,rt185,rt185,rt185,rt692,rt185,rt185,rt185,rt692,rt185,(119746639,2247047),(153755338,1720667),(156079585,1694118),rt689,rt690],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt4,rt447,rt2,rt5,rt1,rt2,rt69,rt19,rt0,rt0,rt14,rt5,rt1,rt0,rt1,rt1,rt0,rt211,rt0,rt71,rt52,rt1,rt269,rt68,rt63] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt116,rt162,rt68,rt63],
quote90 11901 110507173913 3796096832 202638256 1263269 0 0 [rt4,rt0,rt1,rt0,rt2,rt2,rt10,(153385897,1724888),rt2,rt2,rt4,rt0,rt0,rt20,rt1,rt12,rt2,rt2,rt4,(130590178,2044821),(72324888,3807155),rt2,(233792531,1086532),rt694,rt695] [rt230,rt230,rt230,rt230,rt230,rt230,rt556,rt556,rt696,rt696,rt556,rt186,rt186,rt186,(149004331,1774938),rt186,rt186,rt186,(149004331,1774938),rt186,(108900105,2484499),(152452450,1735550),(154527220,1711850),rt694,rt695],
quote90 0 133774968108 0 250671290 991188 0 0 [rt1,rt1,rt5,rt0,rt5,rt1,rt2,(200405626,1281766),rt1,rt0,(202463199,1264719),rt1,rt0,rt1,rt2,rt1,rt2,rt5,rt1,(149140427,1773384),(82737504,3311171),rt5,rt1,rt697,rt698] [rt231,rt231,rt231,rt231,rt231,rt231,rt557,rt557,rt699,rt699,rt557,rt187,rt187,rt187,rt0,rt187,rt187,rt187,rt0,rt187,(124578456,2154248),(158817418,1662843),(159164782,1658875),rt697,rt698],
quote90 11901 104586948694 4831560802 170359790 1530994 0 0 [rt4,rt2,rt4,rt0,rt1,rt1,rt4,rt10,rt1,rt0,rt12,rt1,rt4,rt0,rt4,rt2,rt12,rt4,rt2,(120950855,2223919),(65961786,4184454),rt1,(230146570,1107127),(150855444,1753793),rt63] [rt559,rt559,rt559,rt559,rt559,rt559,(73666365,3733904),(73666365,3733904),(120554884,2231524),(120554884,2231524),(73666365,3733904),rt410,rt410,rt410,(135895016,1964913),rt410,rt410,rt410,(135895016,1964913),rt410,(99319137,2736774),(150832956,1754050),(152117389,1739378),(150855444,1753793),rt63],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt0,rt1,rt1,rt0,rt88,rt69,rt19,rt1,rt0,rt14,rt1,rt252,rt5,rt5,rt5,rt1,rt1,rt2,rt71,rt52,rt5,rt1,rt68,rt63] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt116,rt162,rt68,rt63],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt4,rt0,rt2,rt2,rt2,rt88,rt1,rt19,rt0,rt73,rt14,rt1,rt1,rt2,rt2,rt2,rt4,rt1,rt0,rt71,rt52,rt5,rt1,rt68,rt63] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt9,rt9,rt9,rt26,rt9,rt9,rt9,rt26,rt9,rt9,rt116,rt162,rt68,rt63]]
private theorem success : checkAll p_27_9_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨14595716110512492,33175599833836816,31189026939637352,43860267508852032,26861681643641700,39006493838083616,40285318822317752,46521487862650032⟩,⟨14595703869612220,27600078013451856,26663566290793932,36660261126382784,23672518364127828,33343921295817800,34034520057068012,40698243680507192⟩,⟨14595703178097512,23611492616067108,21383875790012220,29471949220932696,19747408702011776,27692584525851020,25990973750349376,32726558831009976⟩,⟨13089836340513450,21514784474406840,21383862866484416,27590988987888500,19747395778483972,25844856294453624,25990960826821572,31160130772444824⟩,⟨11431632916074098,20890897541661772,20462291866407600,26454874742333304,18998673838398420,25086567091721580,24938948004105128,29925933864145516⟩,⟨7804467142297343,20403066497140504,19333458533730492,25759376628363944,14766113347022382,23783219798170884,23572957098253052,28864392127381056⟩,⟨5087646187414959,16039248159700688,16039443036981216,24228984348817444,11039377175459812,22355552686594520,19876167474097328,26663522107329224⟩,⟨2389065522367626,13409839716181056,15005852540486606,22262727998599212,11039374333677780,19638612600880380,19876164632315296,25033921299992680⟩,⟨31162431872,9738020835458372,12482492600139872,20492147805392640,8891765234956733,17171672364379340,17026821067456202,23288951404590616⟩,⟨29537197676,8543173851570619,12482490974905676,19509366400372828,8891763609722537,16155731214062618,17026819442222006,22520590228787784⟩,⟨29359650526,8543173674023469,12482490797358526,19509366222825680,8891763432175387,16155731036515468,17026819264674856,22520590051240632⟩,⟨24868036399,7318452689789445,7717254074686388,18502012456931248,7638099071171006,15114388531691748,15355328277820996,21733017020293652⟩,⟨14268396220,7318442090149266,6836020436928591,14154448258681638,7274370652333940,14743142891960986,14110376820866314,21579149060493356⟩]
private theorem credit : claim92 p_27_9_1_0_0 mn introIndices startCap (flat92 48544334922193120) qs92 = true := by decide +kernel
private theorem amount : price p_27_9_1_0_0 lg 48544334922193120 ≤ 92781263273547375 := by decide +kernel
theorem cert : Cert p_27_9_1_0_0 vx1 92781263273547375 := approve _ lg mn tickets _ success 48544334922193120 qs92 credit amount
theorem total : totalFee p_27_9_1_0_0 92781263273547375 ≤ 96179596090368135 := by decide +kernel
end p_27_9_1_0_0_v
namespace p_27_9_8_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![118699013799,62830266473,0,455857278],
vx0,
![0,0,2877571175,541653093],
![0,58324492804,0,0],
![0,0,19712353780,0],
vx20,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,759841675827,165089576686,497654107],
![16290793326587,0,0,844289989],
![761249467789,11513670812,0,0],
![27398866614996,370665400715,0,0],
vx25] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx7
  | some i => match i.val with
    | 1 => ![720380497282,55813553271,13372966602,223247593]
    | 3 => ![1438310386282,71025446185,20641795129,176244211]
    | 4 => ![1076206724282,68395936109,16975603555,199951691]
    | 5 => vx7
    | 7 => ![1515229174705,101591303942,15854077506,477363166]
    | 9 => ![1515229174705,101591303942,23178657878,477363166]
    | 10 => vx7
    | 12 => ![2574952655611,115753336582,24398961871,390445576]
    | 13 => vx7
    | 15 => ![2186638344241,111451818003,22042151330,415868556]
    | 16 => ![2724143339171,126553399793,29468438285,380678176]
    | 17 => ![2165855928451,108188406843,20252893339,417229276]
    | 18 => vx55
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt2,rt10,rt2,rt2,rt0,rt0,rt81,rt2,rt656,rt92,rt1,rt308,rt0,rt0,rt2,rt0,rt363,rt0,rt253,rt254,rt5,rt472,rt114,rt179] [rt15,rt15,rt15,rt15,rt15,rt15,rt33,rt33,rt60,rt60,rt33,rt39,rt39,rt39,rt131,rt39,rt39,rt39,rt131,rt39,rt255,rt114,(139555854,1909768),rt114,rt179],
quote90 11901 71024661879 6384847042 253837431 980059 176845948 1476954 [rt0,rt0,rt2,rt1,rt0,rt0,rt0,rt2,rt2,rt12,rt0,rt2,rt0,rt12,rt10,rt2,rt0,rt1,rt4,rt464,rt465,rt2,rt0,rt473,rt474] [rt57,rt57,rt57,rt57,rt57,rt4,rt89,rt89,rt235,rt235,rt89,rt66,rt66,rt66,rt213,rt66,rt66,rt66,rt213,rt66,rt468,(144534504,1834773),(144534504,1834773),rt473,rt474],
quote90 11901 68395151855 6486015392 223363142 1145445 168075218 1557091 [rt1,rt0,rt1,rt2,rt2,rt124,rt1,rt93,rt4,rt0,rt109,rt1,rt2,rt5,rt0,rt2,rt0,(193455980,1339342),rt31,rt256,rt257,rt1,rt637,rt217,rt218] [rt18,rt18,rt18,rt18,rt18,rt18,rt34,rt34,rt61,rt61,rt34,rt40,rt40,rt40,rt132,rt40,rt40,rt40,rt132,rt40,rt258,(141931141,1873989),(142023414,1872599),rt217,rt218],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt0,rt4,rt0,rt0,rt2,rt12,rt10,rt19,rt2,rt2,rt14,rt10,rt0,rt4,rt0,rt1,rt0,rt64,rt2,rt65,rt41,rt2,rt87,rt24,rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt117,rt120,rt24,rt22],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt0,rt0,rt4,rt5,rt1,rt574,rt1,rt90,rt1,rt73,rt14,rt0,rt55,rt4,rt2,rt0,rt2,rt64,rt0,rt259,rt41,rt5,rt1,rt24,rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt117,(139406468,1912019),rt24,rt22],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt4,rt1,rt0,rt0,rt2,rt1,rt1,rt91,rt5,rt0,rt14,rt0,rt55,rt0,rt1,rt1,rt5,rt64,rt31,rt260,rt41,rt31,rt576,rt24,rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt117,(144423304,1836448),rt24,rt22],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt2,rt0,rt1,rt2,rt88,rt0,rt19,rt5,rt0,rt14,rt1,rt55,rt5,rt1,rt1,rt1,rt2,rt2,rt65,rt41,rt5,rt87,rt24,rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt117,rt120,rt24,rt22],
quote90 11901 115752486875 4016196444 223843612 1142731 0 0 [rt1,rt0,rt0,rt1,rt1,rt4,rt1,(169437173,1541533),rt2,rt2,(190095385,1367184),rt12,rt12,rt10,rt20,rt1,rt1,rt1,rt20,(128736619,2074387),(60770702,4555304),rt0,rt0,rt700,rt701] [rt243,rt243,rt243,rt243,rt243,rt2,rt560,rt560,rt2,(166295320,1577423),rt560,rt188,rt188,rt188,rt702,rt188,rt188,rt188,rt702,rt188,(123284161,2179106),rt703,rt703,rt700,rt701],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt5,rt0,rt1,rt0,rt2,rt69,rt19,rt1,rt73,rt14,rt1,rt55,rt2,rt2,rt0,rt0,rt4,rt1,rt65,rt41,rt1,rt87,rt24,rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt117,rt120,rt24,rt22],
quote90 11901 111451026584 3751015277 202221502 1266722 0 0 [rt0,rt0,rt1,rt0,rt1,rt10,rt12,(153070437,1728491),rt2,rt4,rt596,rt0,rt0,rt4,rt0,rt10,rt0,rt1,rt2,(122279605,2198399),(53660280,5177087),rt0,rt1,rt660,rt661] [rt224,rt224,rt224,rt224,rt224,rt224,rt59,rt59,rt4,rt4,rt59,rt183,rt183,rt183,rt663,rt183,rt183,rt183,rt663,rt183,(108859408,2485469),(143644875,1848174),(143644875,1848174),rt660,rt661],
quote90 0 126552603763 0 202924386 1260898 0 0 [rt5,rt0,rt5,rt2,rt5,rt0,rt2,rt578,rt0,rt0,rt486,rt0,rt1,rt0,rt4,rt0,rt2,rt0,rt4,rt374,rt487,rt1,rt1,rt315,rt316] [rt77,rt77,rt77,rt77,rt77,rt77,rt133,rt133,rt222,rt222,rt133,rt10,rt10,rt10,rt223,rt10,rt10,rt10,rt223,rt10,rt488,(147771280,1789024),(148731373,1778056),rt315,rt316],
quote90 11901 108187600361 4684392271 185806291 1402719 0 0 [rt10,rt2,rt2,rt2,rt2,rt2,rt0,rt12,rt1,rt2,rt4,rt1,rt10,rt2,rt4,rt0,rt10,rt20,rt10,(117377528,2292547),(53279734,5214347),rt2,rt1,(140991998,1888135),(150850705,1753847)] [rt561,rt561,rt561,rt561,rt561,rt561,(86183599,3170582),(86183599,3170582),(141039318,1887422),(141039318,1887422),(86183599,3170582),rt411,rt411,rt411,(109767349,2463815),rt411,rt411,rt411,(109767349,2463815),rt411,(108087403,2503882),(142419356,1866634),(142419356,1866634),(140991998,1888135),(150850705,1753847)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt0,rt2,rt1,rt1,rt4,rt69,rt19,rt0,rt4,rt14,rt5,rt55,rt1,rt5,rt5,rt1,rt64,rt1,rt65,rt41,rt5,rt1,rt24,rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt117,rt120,rt24,rt22],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt1,rt2,rt0,rt2,rt0,rt2,rt19,rt1,rt73,rt14,rt4,rt55,rt1,rt4,rt1,rt2,rt2,rt0,rt65,rt41,rt5,rt87,rt24,rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt117,rt120,rt24,rt22]]
private theorem success : checkAll p_27_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17227310956908858,35807194680233180,33820621786033716,46491862355248392,29493276490038060,41638088684479976,42916913668714112,49153082709046392⟩,⟨17227305653664602,30231679797504232,29295168074846316,39291862910435168,26304120148180208,35975523079870180,36666121841120384,43329845464559576⟩,⟨17227304962149894,26243094400119500,24015477574064604,32103551004985084,22379010486064156,30324186309903408,28622575534401760,35358160615062360⟩,⟨15721430330968386,24146378464861776,24015456856939344,30222582978343436,22378989768938896,28476450284908552,28622554817276500,33791724762899752⟩,⟨14063219463398942,23522484088986600,23093878413732432,29086461289658136,21630260385723252,27718153639046408,27570534551429952,32557520411470340⟩,⟨12024875872737236,23034634246994116,21329489891349576,28390944378217548,17397681096876000,26414787548024484,26204524848106652,31495959877234660⟩,⟨7719203339974924,18670805312259572,18671000189541184,26860541501377412,13670934328019764,24987109839154388,22507724626657296,29295079259889192⟩,⟨5004589188033145,16041394112214346,17641414619112866,24894282394633324,13670928729711876,22270166996914412,22507719028349408,27665475696026796⟩,⟨29784968324,10231336021172350,15114045425179802,23123700630432408,8817233779714734,19048540015918764,19658373892496140,25920504229630552⟩,⟨29004525472,8975960242422257,15114044644736950,22140920070203960,8817232999271882,17793164237168670,19658373112053288,25152143898619064⟩,⟨28748798366,8975959986695151,15114044389009844,22140919814476856,8817232743544776,17793163981441564,19658372856326184,25152143642891960⟩,⟨26893983900,7689198758615762,8124206886098934,21133568685382180,8659369249962607,16506402753362172,16783549242077644,24364573248744640⟩,⟨26793488696,7689198658120558,8124206785603730,15813378650235592,8247019513468416,16086535795974282,16371199505583452,24210715788089316⟩]
private theorem credit : claim92 p_27_9_8_0_0 mn introIndices startCap (flat92 51175920214301056) qs92 = true := by decide +kernel
private theorem amount : price p_27_9_8_0_0 lg 51175920214301056 ≤ 91138633842140403 := by decide +kernel
theorem cert : Cert p_27_9_8_0_0 vx1 91138633842140403 := approve _ lg mn tickets _ success 51175920214301056 qs92 credit amount
theorem total : totalFee p_27_9_8_0_0 91138633842140403 ≤ 94536966658961163 := by decide +kernel
end p_27_9_8_0_0_v
namespace p_27_9_9_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![118699013799,62830266473,0,455857278],
vx0,
vx47,
vx45,
vx0,
vx20,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,759841675827,8735582025,1341944095],
![16290793326587,0,156353994662,0],
![28160116082784,11513670812,0,0],
![0,370665400715,0,0],
vx25] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx7
  | some i => match i.val with
    | 1 => vx34
    | 3 => ![1384212744313,70284258369,21690362575,179786172]
    | 4 => ![1076206724283,68395936109,16975603555,199951692]
    | 5 => vx7
    | 7 => ![1515229174705,101591303942,15854077506,477363166]
    | 9 => ![1515229174705,101591303942,23178657878,477363166]
    | 10 => vx7
    | 12 => ![2574952655612,115753336582,24398961871,390445577]
    | 13 => vx55
    | 15 => ![2214800173185,111246767473,21929722271,414024577]
    | 16 => vx48
    | 17 => ![1897538746382,105469314708,18433794611,434797457]
    | 18 => vx55
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt1,rt0,rt1,rt0,rt232,rt2,rt81,rt2,rt2,rt92,rt2,rt308,rt2,rt1,rt0,rt2,rt4,rt2,rt253,rt254,rt1,rt472,rt114,rt179] [rt15,rt15,rt15,rt15,rt15,rt15,rt33,rt33,rt60,rt60,rt33,rt39,rt39,rt39,rt131,rt39,rt39,rt39,rt131,rt39,rt255,rt114,(139555854,1909768),rt114,rt179],
quote90 11901 70283472271 6413363735 250671290 991188 174413950 1497103 [rt1,rt0,rt2,rt0,rt10,rt4,rt1,(169372002,1542278),rt0,rt12,rt2,rt12,rt1,rt2,rt4,rt2,rt2,rt4,rt10,(128710907,2074881),(54843433,5061243),rt0,rt0,rt664,rt665] [rt225,rt225,rt225,rt225,rt225,rt225,rt492,rt492,rt666,rt666,rt492,rt12,rt12,rt12,rt667,rt12,rt12,rt12,rt667,rt12,(111259642,2428223),(144234645,1839290),(145252701,1823955),rt664,rt665],
quote90 11901 68395151855 6486015392 202924386 1260898 168075218 1557091 [rt0,rt2,rt1,rt2,rt0,rt1,rt2,rt93,rt0,rt2,rt109,rt0,rt4,rt0,rt0,rt1,rt0,rt4,rt5,rt256,rt257,rt1,rt1,rt217,rt218] [rt18,rt18,rt18,rt18,rt18,rt18,rt34,rt34,rt61,rt61,rt34,rt40,rt40,rt40,rt132,rt40,rt40,rt40,rt132,rt40,rt258,(141931141,1873989),(142023414,1872599),rt217,rt218],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt5,rt0,rt0,rt1,rt0,rt10,rt4,rt19,rt12,rt10,rt14,rt0,rt55,rt4,rt2,rt0,rt4,rt64,rt2,rt65,rt41,rt0,rt87,rt24,rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt117,rt120,rt24,rt22],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt0,rt0,rt0,rt0,rt0,rt0,rt143,rt90,rt2,rt0,rt14,rt2,rt55,rt1,rt2,rt2,rt0,rt64,rt0,rt259,rt41,rt5,rt0,rt24,rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt117,(139406468,1912019),rt24,rt22],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt2,rt4,rt0,rt0,rt1,rt170,rt5,rt91,rt5,rt0,rt14,rt2,rt55,rt1,rt4,rt0,rt1,rt2,rt1,rt260,rt41,rt5,rt1,rt24,rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt117,(144423304,1836448),rt24,rt22],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt2,rt0,rt1,rt2,rt0,rt4,rt19,rt5,rt73,rt14,rt2,rt55,rt5,rt5,rt2,rt0,rt64,rt4,rt65,rt41,rt1,rt87,rt24,rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt117,rt120,rt24,rt22],
quote90 11901 115752486875 4016196444 223843612 1142731 0 0 [rt0,rt2,rt0,rt2,rt2,rt10,rt2,(169437173,1541533),rt0,rt10,rt0,rt20,rt4,rt10,rt10,rt0,rt4,rt1,rt2,(128736619,2074387),(60770702,4555304),rt1,(219770341,1165740),rt700,rt701] [rt243,rt243,rt2,rt243,rt243,rt243,rt560,rt560,rt4,rt2,rt560,rt188,rt188,rt188,rt702,rt188,rt188,rt188,rt702,rt188,(123284161,2179106),rt703,rt703,rt700,rt701],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt1,rt0,rt446,rt121,rt2,rt1,rt19,rt2,rt4,rt14,rt5,rt55,rt0,rt0,rt5,rt5,rt2,rt2,rt65,rt41,rt1,rt0,rt24,rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt117,rt120,rt24,rt22],
quote90 11901 111245966357 3760809638 201190038 1275267 0 0 [rt0,rt0,rt0,rt2,rt0,rt12,rt10,rt4,rt2,rt10,rt641,rt0,rt2,rt4,rt2,rt12,rt0,rt2,rt0,rt642,rt643,rt2,(217211544,1180194),rt313,rt493] [rt100,rt100,rt100,rt100,rt100,rt100,rt220,rt220,rt365,rt365,rt220,rt85,rt85,rt85,rt314,rt85,rt85,rt85,rt314,rt85,rt644,rt693,rt693,rt313,rt493],
quote90 0 126552603763 0 250671290 991188 0 0 [rt1,rt0,rt5,rt4,rt5,rt1,rt1,rt578,rt2,rt4,rt486,rt0,rt5,rt0,rt0,rt0,rt0,rt0,rt1,rt374,rt487,rt31,(225023685,1136065),rt315,rt316] [rt77,rt77,rt77,rt77,rt77,rt77,rt133,rt133,rt222,rt222,rt133,rt10,rt10,rt10,rt223,rt10,rt10,rt10,rt223,rt10,rt488,(147771280,1789024),(148731373,1778056),rt315,rt316],
quote90 11901 105468527518 4795528252 169117308 1545187 0 0 [rt20,rt12,rt10,rt1,rt1,rt0,rt2,rt12,rt1,rt4,rt12,rt2,rt4,rt0,rt2,rt0,rt4,rt0,rt2,(112393695,2401176),(48366579,5757410),rt1,(213588821,1200657),rt668,rt22] [rt226,rt226,rt226,rt226,rt226,rt226,rt494,rt494,rt669,rt669,rt494,rt184,rt184,rt184,rt670,rt184,rt184,rt184,rt670,rt184,(98120194,2771539),(141173398,1885403),(141173398,1885403),rt668,rt22],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt0,rt0,rt1,rt0,rt0,rt1,rt19,rt1,rt0,rt14,rt5,rt55,rt31,rt5,rt5,rt4,rt64,rt2,rt65,rt41,rt5,rt1,rt24,rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt117,rt120,rt24,rt22],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt1,rt0,rt1,rt1,rt88,rt2,rt19,rt4,rt0,rt14,rt1,rt0,rt0,rt2,rt1,rt1,rt64,rt1,rt65,rt41,rt5,rt87,rt24,rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt11,rt11,rt6,rt7,rt7,rt7,rt21,rt7,rt7,rt7,rt21,rt7,rt7,rt117,rt120,rt24,rt22]]
private theorem success : checkAll p_27_9_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨14595752147470502,33175635870794824,31189062976595356,43860303545810032,26861717680599700,39006529875041624,40285354859275760,46521523899608032⟩,⟨14595747295968706,27600121439808336,26663609717150420,36660304552739280,23672561790484312,33343964722174284,34034563483424492,40698287106863680⟩,⟨14595746604449778,23611536042419376,21383919216364492,29471992647284968,19747452128364040,27692627952203292,25991017176701644,32726602257362248⟩,⟨13089871973268278,21514820107161664,21383898499239244,27591024620643332,19747431411238792,25844891927208452,25990996459576396,31160166405199648⟩,⟨11431661105698838,20890925731286052,20462320056031880,26454902931957588,18998702028022712,25086595281345860,24938976193729404,29925962053769808⟩,⟨7804494786027509,20403094140870824,19333486177460844,25759404272094232,14766140990752696,23783247441901164,23572984741983348,28864419771111360⟩,⟨5087663233851626,16039265206137474,16039460083417880,24229001395254104,11039394221896480,22355569733031116,19876184520533996,26663539153765888⟩,⟨2373049080365704,13409854004547060,15009874511444480,22262742286965116,11039388622043692,19638626889246240,19876178920681208,25033935588358592⟩,⟨43973019216,9738033646045716,12482505410727218,20492160615980000,7795979814921518,17533969487948022,17026833878043550,23288964215177960⟩,⟨43239246140,8543187553619083,12482504676954142,19509380102421300,7795979081148442,16339123395521386,17026833144270474,22520603930836244⟩,⟨42983485826,8543187297858769,12482504421193828,19509379846660984,7795978825388128,16339123139761072,17026832888510160,22520603675075928⟩,⟨40054040892,7318467875793938,7717269260690880,18502027642935796,7638114257175499,15114403717696242,15355343463825486,21733032206298140⟩,⟨22802676920,7318450624429966,6836028971209291,14154456792962338,7274379186614640,14743151426241686,14110385355147014,21579157594774056⟩]
private theorem credit : claim92 p_27_9_9_0_0 mn introIndices startCap (flat92 48544361404876944) qs92 = true := by decide +kernel
private theorem amount : price p_27_9_9_0_0 lg 48544361404876944 ≤ 88507075032534262 := by decide +kernel
theorem cert : Cert p_27_9_9_0_0 vx1 88507075032534262 := approve _ lg mn tickets _ success 48544361404876944 qs92 credit amount
theorem total : totalFee p_27_9_9_0_0 88507075032534262 ≤ 91905407849355022 := by decide +kernel
end p_27_9_9_0_0_v
namespace p_30_16_16_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx56,
vx0,
![0,0,200357475,1363705759],
![0,0,10844152971,0],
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
![0,434014939143,10618355,0],
![5469566930429,0,116484591849,1913767782],
![37229395500008,145952396402,53871065132,0],
vx33,
vx9] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1515229173178,101591102565,15408134200,477363501]
  | some i => match i.val with
    | 1 => ![720380497284,55813558955,13372966940,223247716]
    | 3 => ![1434391316024,71749985565,20717756820,147183512]
    | 4 => ![1073790251474,68504106268,17013737162,156831032]
    | 5 => vx36
    | 7 => ![1515229173178,101591102565,15854077796,477363501]
    | 9 => ![1515229173178,101591102565,23178658356,477363501]
    | 10 => vx36
    | 12 => ![2501537687173,114653608377,25472423476,294948022]
    | 13 => vx36
    | 15 => ![2190649109643,113894852849,22279040214,323859746]
    | 16 => ![2774900955173,126588415830,28280353876,249741094]
    | 17 => ![2178593299743,110446280886,22155205859,327239521]
    | 18 => vx36
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt1,rt2,rt1,rt1,rt0,rt0,rt81,rt0,rt2,(112026836,2409925),rt1,rt2,rt2,rt0,rt5,(183220854,1424139),rt0,rt2,(74292250,3699728),(48358370,5758385),rt600,rt249,rt122,rt123] [rt15,rt15,rt15,rt15,rt15,rt15,rt270,rt270,rt15,rt15,rt270,rt412,rt412,rt412,(127742446,2093481),rt412,rt412,rt412,(127742446,2093481),rt412,(60016074,4614982),rt601,rt239,rt122,rt123],
quote90 11901 71749200679 6356970976 202924386 1260898 179223312 1457258 [rt1,rt0,rt0,rt0,rt1,rt12,rt0,rt276,rt0,rt4,(162415742,1621739),rt4,rt0,rt12,rt12,rt0,rt0,rt0,rt10,(94414961,2880579),(61432617,4502958),(194005299,1334791),rt1,rt289,rt290] [rt56,rt56,rt56,rt56,rt56,rt56,(111320066,2426782),(111320066,2426782),rt56,rt56,(111320066,2426782),rt332,rt332,rt332,rt12,rt332,rt332,rt332,rt4,rt332,rt332,rt602,rt603,rt289,rt290],
quote90 11901 68503322130 6481853625 223864905 1142610 168452783 1552778 [rt2,rt1,rt1,rt1,rt1,rt1,rt5,(136895438,1949843),rt4,rt1,(136967538,1948757),rt1,rt0,rt0,rt2,rt5,rt0,rt1,rt5,(84266963,3248774),(54829654,5062592),(186077562,1400471),(208418294,1229864),(136028458,1962903),(147723289,1789572)] [rt333,rt333,rt333,rt333,rt333,rt333,(93877818,2899188),(93877818,2899188),rt333,rt333,(93877818,2899188),rt334,rt334,rt334,(144836853,1830219),rt334,rt334,rt334,(144836853,1830219),rt334,rt334,(100857937,2692153),(137755927,1936881),(136028458,1962903),(147723289,1789572)],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt0,rt1,rt1,rt0,rt4,rt20,rt10,rt19,rt4,rt12,rt118,rt12,rt1,rt10,rt4,rt0,(178282247,1465054),rt0,rt0,rt704,rt413,rt0,rt1,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt42,rt42,rt3,rt3,rt42,rt29,rt29,rt29,rt12,rt29,rt29,rt29,rt197,rt29,rt29,rt82,rt49,rt16,rt17],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt2,rt2,rt0,rt5,rt1,rt4,rt1,rt90,rt0,rt588,rt118,rt2,(203481957,1257749),rt0,rt2,rt0,rt2,(184935653,1409932),rt1,(73694706,3732357),rt413,rt107,rt347,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt42,rt42,rt3,rt3,rt42,rt29,rt29,rt29,rt197,rt29,rt29,rt29,rt197,rt29,rt29,rt82,rt250,rt16,rt17],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt1,rt0,rt2,rt2,rt0,rt1,rt0,rt91,rt5,rt0,rt118,rt4,rt1,rt1,rt0,rt2,(231237590,1100964),rt0,rt5,(93762049,2903199),rt413,rt107,rt610,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt42,rt42,rt3,rt3,rt42,rt29,rt29,rt29,rt197,rt29,rt29,rt29,rt197,rt29,rt29,rt82,rt251,rt16,rt17],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt4,rt2,rt1,rt2,rt0,rt0,rt19,rt5,rt0,rt118,rt1,rt0,rt5,rt1,rt1,rt2,rt0,rt0,rt704,rt413,rt107,rt78,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt42,rt42,rt3,rt3,rt42,rt29,rt29,rt29,rt197,rt29,rt29,rt29,rt197,rt29,rt29,rt82,rt49,rt16,rt17],
quote90 11901 114652792563 4064422928 233691884 1087100 0 0 [rt1,rt1,rt0,rt0,rt0,rt10,rt0,rt2,rt0,rt4,(176537580,1479509),rt10,rt4,rt10,rt12,rt1,rt4,rt0,rt2,(100046337,2715687),(65096765,4242093),rt0,rt1,(137697677,1937759),(148865260,1776527)] [rt2,rt2,rt2,rt2,rt2,rt2,(120999202,2222990),(120999202,2222990),(154434962,1712904),rt2,rt12,rt335,rt335,rt335,rt12,rt335,rt335,rt335,rt4,rt335,rt335,(102886392,2633334),(141700771,1877459),(137697677,1937759),(148865260,1776527)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt5,rt0,rt446,rt1,rt88,rt69,rt19,rt5,rt588,rt118,rt5,rt0,rt5,rt2,rt1,rt4,rt0,rt0,rt704,rt413,rt107,rt78,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt42,rt42,rt3,rt3,rt42,rt29,rt29,rt29,rt197,rt29,rt29,rt29,rt197,rt29,rt29,rt82,rt49,rt16,rt17],
quote90 11901 113894048353 3634328401 204394795 1252592 0 0 [rt2,rt2,rt0,rt0,rt0,rt20,rt10,rt571,rt10,rt4,(154597670,1711045),rt0,rt2,rt4,rt0,rt4,rt0,rt2,rt0,(91297343,2988591),(59404088,4663379),rt2,rt1,rt292,rt293] [rt54,rt54,rt54,rt54,rt54,rt54,(105961545,2554584),(105961545,2554584),rt54,rt12,(105961545,2554584),rt336,rt336,rt336,(156920579,1684511),rt336,rt336,rt336,(156920579,1684511),rt336,rt336,rt604,rt605,rt292,rt293],
quote90 0 126587615283 0 250671290 991188 0 0 [rt5,rt2,rt5,rt1,rt1,rt0,rt0,rt247,rt0,rt0,rt0,rt0,rt2,rt2,rt1,rt5,rt0,rt1,rt0,(107739298,2512184),(70102318,3928518),rt1,rt606,rt294,rt295] [rt48,rt48,rt48,rt48,rt48,rt48,(134221763,1990118),(134221763,1990118),rt48,rt48,(134221763,1990118),rt337,rt337,rt337,rt0,rt337,rt337,rt337,rt0,rt337,rt337,rt607,rt608,rt294,rt295],
quote90 11901 110445459984 4592107342 203258700 1259010 0 0 [rt59,rt12,rt20,rt0,rt0,rt2,rt1,rt12,rt0,rt1,rt20,rt0,rt12,rt1,rt59,rt4,rt10,rt4,rt4,(90958071,3000345),(59183334,4680837),(191304735,1357165),rt2,(136736276,1952241),(148207532,1784040)] [rt338,rt338,rt338,rt338,rt338,rt338,(105378408,2568492),(105378408,2568492),rt338,rt338,(105378408,2568492),rt339,rt339,rt339,rt2,rt339,rt339,rt339,(156337443,1691172),rt339,rt339,(101384443,2676886),(139428704,1911684),(136736276,1952241),(148207532,1784040)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt1,rt0,rt1,rt4,rt88,rt1,rt19,rt1,rt588,rt118,rt1,rt2,rt1,(231454153,1099741),rt5,rt0,rt0,rt4,rt704,rt413,rt107,rt1,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt42,rt42,rt3,rt3,rt42,rt29,rt29,rt29,rt197,rt29,rt29,rt29,rt197,rt29,rt29,rt82,rt49,rt16,rt17],
quote90 11901 101590214412 5208874427 141358960 1882608 0 0 [rt0,rt2,rt1,rt0,(226590167,1127216),(177104916,1474808),rt0,(107000874,2529796),rt2,rt2,rt118,rt0,rt2,rt0,rt2,rt0,rt0,rt0,rt1,(72472943,3799071),rt413,rt107,(203957343,1255063),rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt42,rt42,rt3,rt3,rt42,rt29,rt29,rt29,rt197,rt29,rt29,rt29,rt197,rt29,rt29,rt82,(134807422,1981296),rt16,rt17]]
private theorem success : checkAll p_30_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22932521890819904,41512405614144216,39525832719944760,52197073289159424,35198487423949100,47343299618391016,48622124602625152,54858293642957440⟩,⟨22932519640625076,35936893784464700,35000382061806788,44997076897395632,32009334135140684,41680737066830640,42371335828080864,49035059451520048⟩,⟨22932518975866696,31948308413836292,29720691587781412,37808765018701888,28084224499780960,36029400323620208,34327789548118560,41063374628779160⟩,⟨21426657084003168,29851605217896556,29720683609974140,35927809731378224,28084216521973688,34181677037943336,34327781570311288,39496951515934544⟩,⟨19768458434504856,29227723060092872,28799117384838716,34791700260764416,27335499356829512,33423392610152680,33275773522536232,38262759382576624⟩,⟨16141293022592404,28739892377435504,27670284414025476,34096202508658964,23102939227317388,32120045678465908,31909782978548064,37201218007676072⟩,⟨13424478513260032,24376080485545360,24376275362826284,32565816674662516,19376209501304876,30692385012439700,28212999799942400,35000354433174296⟩,⟨10924961926495210,21746671945326180,23292918725886492,30599560227744636,19376206562823200,27975444830025884,28212996861460724,33370753529138112⟩,⟨922031792626767,11003737649763506,20819325819939080,28828981025191788,10885776952232984,22405297728512528,25363654287255416,31625784624389836⟩,⟨922031567976987,9766718301538666,20819325595289300,27846201020756400,10885776727583204,20991859371803908,25363654062605636,30857424849171412⟩,⟨922031304794165,9766718038355844,20819325332106480,27846200757573576,10885776464400382,20991859108621088,25363653799422816,30857424585988592⟩,⟨14237041368,8498773094994050,10898847499636660,26838851141595976,10885776122703024,19543084681563416,21784609385298316,30069855704958376⟩,⟨14134572148,8498772992524830,10898847397167440,19397606255120120,10367406406630866,19017164979733748,21266239669226160,29915998242329040⟩]
private theorem credit : claim92 p_30_16_16_0_0 mn introIndices startCap (flat92 56881133192043784) qs92 = true := by decide +kernel
private theorem amount : price p_30_16_16_0_0 lg 56881133192043784 ≤ 96305939667780278 := by decide +kernel
theorem cert : Cert p_30_16_16_0_0 vx1 96305939667780278 := approve _ lg mn tickets _ success 56881133192043784 qs92 credit amount
theorem total : totalFee p_30_16_16_0_0 96305939667780278 ≤ 99921679525404038 := by decide +kernel
end p_30_16_16_0_0_v
namespace p_30_24_24_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx56,
vx0,
![0,0,200357475,0],
![0,89827564007,0,0],
vx0,
![56239748734,0,10777268818,1363705759],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![48789013289,326003198132,141103307602,620844068],
![7787332260554,240792927997,0,665735211],
![8121475686099,97136837263,29329851887,0],
![27738652798653,478770520800,0,0],
vx9] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1515229168906,101591102563,15408134311,477364264]
  | some i => match i.val with
    | 1 => ![720380497282,55813571757,13372966940,223247959]
    | 3 => ![1290863691222,69897983284,23499737827,152268357]
    | 4 => ![1034508058282,70338039456,17633638220,151060195]
    | 5 => vx37
    | 7 => ![1515229168906,101591102563,15857111979,477364264]
    | 9 => ![1515229168906,101591102563,23184819556,477364264]
    | 10 => vx37
    | 12 => ![2207010418386,111039286245,27023480756,384692224]
    | 13 => vx37
    | 15 => ![2193828327577,110764196979,22211884691,386831124]
    | 16 => ![2568960693031,125385373567,33100800836,273120484]
    | 17 => ![2122955193474,108633231744,25277825916,403403584]
    | 18 => vx37
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt0,rt0,rt4,rt1,rt0,rt0,rt81,rt0,rt2,(112026836,2409925),rt2,(130201205,2050681),rt1,rt0,rt5,(182768934,1427883),(118334054,2274176),rt1,(74109005,3709734),(30990423,9060209),(208410967,1229906),rt249,rt122,rt123] [rt15,rt15,rt15,rt15,rt15,rt15,rt270,rt270,rt15,rt15,rt270,rt189,rt189,rt189,rt705,rt189,rt189,rt189,rt705,rt189,(62869577,4398934),rt10,rt239,rt122,rt123],
quote90 11901 69897198449 6428225319 249271548 999094 173146504 1507603 [rt0,rt0,rt0,rt4,rt0,rt12,rt0,(181937110,1434774),rt0,rt2,(152286770,1737443),rt12,(175391578,1489003),rt2,rt4,rt0,rt1,rt2,rt20,(101853584,2663282),(41436539,6743505),rt2,(215139538,1191898),(136674683,1953168),(148165394,1784522)] [rt163,rt163,rt163,rt163,rt163,rt163,rt562,rt562,rt163,rt163,rt562,rt190,rt190,rt190,rt20,rt190,rt190,rt190,(107097962,2527480),rt190,(84061377,3257162),(119079714,2259855),(142198393,1869963),(136674683,1953168),(148165394,1784522)],
quote90 11901 70337253539 6411294543 202924386 1260898 174590417 1495641 [rt0,rt2,rt1,rt0,rt2,rt1,rt2,(141200307,1884997),rt4,rt2,rt4,rt0,rt4,rt0,rt1,rt2,rt0,(140949432,1888776),rt0,(85782078,3186963),(36742412,7621432),rt1,rt1,(135911515,1964664),(147643285,1790486)] [rt340,rt340,rt340,rt340,rt340,rt340,(91977743,2965018),(91977743,2965018),rt340,rt340,(91977743,2965018),rt414,rt414,rt414,rt20,rt414,rt414,rt414,rt20,rt414,(74538507,3686281),(118091577,2278833),(138180517,1930486),(135911515,1964664),(147643285,1790486)],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt0,rt2,rt1,rt1,rt1,rt10,rt2,rt19,rt10,rt4,rt118,rt10,rt191,rt20,rt4,rt0,rt2,rt192,rt1,rt341,rt193,rt0,rt1,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt42,rt42,rt3,rt3,rt42,rt53,rt53,rt53,rt86,rt53,rt53,rt53,rt86,rt53,rt194,rt62,rt49,rt16,rt17],
quote90 11901 101590214412 4952374668 145478022 1820561 0 0 [rt4,rt1,rt4,(278194882,894448),rt0,(182265580,1432053),(223339556,1145578),(110118775,2455433),rt0,rt4,rt118,rt4,rt191,rt2,rt0,rt2,rt0,rt192,rt0,(73519775,3741909),rt193,rt214,(204422605,1252435),rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt42,rt42,rt3,rt3,rt42,rt29,rt29,rt29,rt86,rt29,rt29,rt29,rt86,rt29,rt194,rt62,(135114941,1976663),rt16,rt17],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt1,rt5,rt4,rt2,rt0,rt1,rt1,(161005629,1637847),rt5,rt0,rt118,rt4,rt191,rt5,rt0,rt0,rt1,rt192,rt5,(78691482,3487628),rt193,rt214,(212016084,1209541),rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt42,rt42,rt3,rt3,rt42,rt29,rt29,rt29,rt86,rt29,rt29,rt29,rt86,rt29,rt194,rt62,(140133919,1901061),rt16,rt17],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt0,rt2,rt2,rt4,rt0,rt0,rt19,rt5,rt2,rt118,rt0,rt191,rt5,(230867450,1103055),rt0,rt0,rt192,rt1,rt341,rt193,rt1,rt78,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt42,rt42,rt3,rt3,rt42,rt53,rt53,rt53,rt86,rt53,rt53,rt53,rt86,rt53,rt194,rt62,rt49,rt16,rt17],
quote90 11901 111038441728 4222928278 202924386 1260898 0 0 [rt0,rt0,rt0,rt1,rt0,rt10,rt0,rt0,rt4,rt4,(155752322,1697856),rt10,rt59,rt4,rt4,rt1,rt2,(162940975,1615740),rt12,(104112566,2598683),(42335734,6595654),rt1,rt1,(136820873,1950966),(148265408,1783379)] [rt415,rt415,rt415,rt4,rt415,rt415,(106752945,2535709),(106752945,2535709),rt415,rt415,rt12,rt416,rt416,rt416,(109473258,2470829),rt416,rt416,rt416,(109473258,2470829),rt416,(85885555,3182741),(117684286,2286656),(142763139,1861456),(136820873,1950966),(148265408,1783379)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt5,rt0,rt1,rt121,rt88,rt0,rt19,rt0,rt2,rt118,rt0,rt191,rt1,rt4,rt1,(177830327,1468799),rt192,rt0,rt341,rt193,rt1,rt1,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt42,rt42,rt3,rt3,rt42,rt53,rt53,rt53,rt86,rt53,rt53,rt53,rt86,rt53,rt194,rt62,rt49,rt16,rt17],
quote90 11901 110763370776 3783860014 203778688 1256072 0 0 [rt0,rt4,rt2,rt2,rt2,rt4,rt12,rt2,rt4,rt2,(154822040,1708482),rt0,(178237330,1465427),rt4,rt2,rt10,rt4,rt2,rt4,(90930111,3001314),(42094357,6634011),rt0,(211007862,1215237),(136781630,1951557),rt2] [rt417,rt417,rt417,rt417,rt417,rt417,(106115328,2550916),(106115328,2550916),rt417,rt20,(106115328,2550916),rt418,rt418,rt418,(108835641,2486036),rt418,rt418,rt418,(108835641,2486036),rt418,(85395879,3202719),(117607994,2288121),(139467525,1911099),(136781630,1951557),rt2],
quote90 0 125384517995 0 250671290 991188 0 0 [rt1,rt1,rt5,rt2,rt1,rt0,rt4,(229866614,1108708),rt2,rt1,rt2,rt2,rt4,rt2,rt1,rt1,rt1,rt2,rt0,(120762758,2227531),(48963401,5686538),(229989920,1108012),rt1,(137898395,1934735),(149002577,1774958)] [rt157,rt157,rt157,rt157,rt157,rt157,rt563,rt563,rt157,rt157,rt563,rt195,rt195,rt195,rt706,rt195,rt195,rt195,rt706,rt195,(99330954,2736431),(121663254,2210237),(146925687,1798754),(137898395,1934735),(149002577,1774958)],
quote90 11901 108632420905 4666211233 231906584 1097185 0 0 [rt4,rt59,rt4,rt1,rt0,rt0,rt0,rt20,rt4,rt1,rt4,rt0,rt10,rt0,rt4,rt1,rt10,rt20,rt4,(99329948,2736460),(40796599,6850023),rt0,rt1,(136570642,1954736),(148094216,1785335)] [rt4,rt4,rt4,rt4,rt4,rt4,(102687200,2639110),(102687200,2639110),(131062796,2037702),(131062796,2037702),(102687200,2639110),rt419,rt419,rt419,(105407512,2567798),rt419,rt419,rt419,(105407512,2567798),rt419,(82763147,3310125),(117016963,2299472),(141567485,1879467),(136570642,1954736),(148094216,1785335)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt0,rt0,rt0,rt1,rt0,rt69,rt19,rt5,rt588,rt118,rt5,rt191,rt1,rt1,rt5,rt0,rt192,rt0,rt341,rt193,rt0,rt78,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt42,rt42,rt3,rt3,rt42,rt53,rt53,rt53,rt86,rt53,rt53,rt53,rt86,rt53,rt194,rt62,rt49,rt16,rt17],
quote90 11901 101590214412 5208874427 141358960 1882608 0 0 [rt0,rt2,rt1,rt1,rt1,rt2,rt0,(107000874,2529796),rt0,rt2,rt118,rt0,rt191,rt4,rt2,rt5,(178282131,1465055),rt192,rt0,(72289699,3809077),rt193,rt1,rt1,rt16,rt17] [rt3,rt3,rt3,rt3,rt3,rt3,rt42,rt42,rt3,rt3,rt42,rt29,rt29,rt29,rt86,rt29,rt29,rt29,rt86,rt29,rt194,rt62,(134807422,1981296),rt16,rt17]]
private theorem success : checkAll p_30_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22932604797058612,41512488520382928,39525915626183472,52197156195398136,35198570330187812,47343382524629728,48622207508863864,54858376549196152⟩,⟨22932603698266660,35936977842106292,35000466119448376,44997160955037224,32009418192782272,41680821124472232,42371419885722440,49035143509161632⟩,⟨22932603210401436,31948392648371032,29720775822316152,37808849253236616,28084308734315704,36029484558154952,34327873782653304,41063458863313904⟩,⟨21416880870527296,29851690066736788,29720768458814368,35927894580218452,28084301370813920,34181761886783576,34327866419151520,39497036364774776⟩,⟨19767658966603660,29227806812293288,28798105463448436,34791705750565480,27335551865869864,33423476362353092,33275857274736640,38262837544605648⟩,⟨16143557915325630,28739705091267292,27669299045998792,34096217777937412,23102882505222108,32120178708363372,31909726256452780,37201288712820720⟩,⟨13402451212418184,24383482586327816,24376219973855720,32565775404080924,19620248836164788,30615322054354536,28212944410971840,35000413427710448⟩,⟨11761320339772982,21747005540157708,23083756504402668,30599512861872348,19376148468291692,27975473656294332,28212938766929220,33370782355406576⟩,⟨22300325780,11308574903152614,20819267729779444,28829009855832132,10885784185987436,22405304962266980,25363596197095784,31625813455030164⟩,⟨20270030836,9921020406253150,20819265699484500,27846217380622748,10885782155692492,20991864799913196,25363594166800840,30857441209037748⟩,⟨20049113274,9921020185335588,20819265478566936,27846217159705184,10885781934774930,20991864578995632,25363593945883280,30857440988120184⟩,⟨17872277652,8498776730230334,10898851134872944,26838854776832260,10885779757939308,19543088316799700,21784613020534600,30069859340194660⟩,⟨17769888020,8498776627840702,10898851032483312,19397609890435992,10367410041946738,19017168615049620,21266243304542032,29916001877644912⟩]
private theorem credit : claim92 p_30_24_24_0_0 mn introIndices startCap (flat92 56881219853503784) qs92 = true := by decide +kernel
private theorem amount : price p_30_24_24_0_0 lg 56881219853503784 ≤ 93752977216655020 := by decide +kernel
theorem cert : Cert p_30_24_24_0_0 vx1 93752977216655020 := approve _ lg mn tickets _ success 56881219853503784 qs92 credit amount
theorem total : totalFee p_30_24_24_0_0 93752977216655020 ≤ 97368717074278780 := by decide +kernel
end p_30_24_24_0_0_v
namespace p_30_24_8_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx56,
vx0,
![0,0,200357475,0],
vx0,
![0,0,10777268818,0],
![56239748734,89827564007,0,1363705759],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![48789013289,737528331575,7523722753,620844068],
![13668753758714,0,169178152596,51357498],
![2777136975372,0,0,0],
![28643846959530,405703577381,0,0],
vx25] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1515229168906,101591303942,15408134356,477363501]
  | some i => match i.val with
    | 1 => ![720380497282,55813530657,13372966655,223247452]
    | 3 => ![1290863691222,69005280497,23499737827,185897732]
    | 4 => ![1017657429282,70400426209,17899555740,203784192]
    | 5 => vx38
    | 7 => ![1515229168906,101591303942,15857112096,477363501]
    | 9 => ![1515229199083,101591303942,23184819296,477363501]
    | 10 => vx38
    | 12 => ![2509850808171,108633213898,25403786918,394707317]
    | 13 => vx38
    | 15 => ![2194562139857,110491091136,22079392656,415350257]
    | 16 => ![2568960693031,119279216306,33100801256,390838317]
    | 17 => ![2123133215101,107694764130,25365014616,420026637]
    | 18 => vx38
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt0,rt4,rt0,rt0,rt232,rt1,rt81,rt0,rt2,(112026836,2409925),rt0,(130201205,2050681),rt1,rt0,rt31,rt2,(118334054,2274176),rt1,(74109005,3709734),(30990423,9060209),rt31,rt472,rt114,rt179] [rt15,rt15,rt15,rt15,rt15,rt15,rt270,rt270,rt15,rt15,rt270,rt189,rt189,rt189,rt705,rt189,rt189,rt189,rt705,rt189,(62869577,4398934),rt114,rt635,rt114,rt179],
quote90 11901 69004497966 6462571275 202924386 1260898 170202118 1532795 [rt0,rt0,rt0,rt4,rt0,rt10,rt0,rt0,rt0,rt4,rt2,rt10,(175391578,1489003),rt20,rt12,rt2,rt0,(159405564,1656125),rt12,(101853584,2663282),(41436539,6743505),rt0,rt0,(140968324,1888492),(150834509,1754032)] [rt163,rt163,rt4,rt163,rt163,rt163,rt562,rt562,rt163,rt163,rt562,rt190,rt190,rt190,rt20,rt190,rt190,rt190,(107097962,2527480),rt190,(84061377,3257162),(144442202,1836164),(146492015,1805287),(140968324,1888492),(150834509,1754032)],
quote90 11901 70399640609 6408894249 202924386 1260898 174795122 1493945 [rt2,rt2,rt0,rt0,rt0,(236767396,1069727),rt0,(143046955,1857181),rt1,rt0,(133006147,2008429),rt1,rt2,rt0,rt2,rt1,rt1,(139736274,1907051),rt1,(86510619,3157241),(36433857,7685456),rt5,rt1,(140154992,1900743),(150278081,1760388)] [rt342,rt342,rt342,rt342,rt342,rt342,(91162673,2993257),(91162673,2993257),rt342,rt342,(91162673,2993257),rt420,rt420,rt420,(93882985,2899009),rt420,rt420,rt420,(93882985,2899009),rt420,(73912550,3720462),(141965217,1873475),(142656274,1863066),(140154992,1900743),(150278081,1760388)],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt0,rt0,rt0,rt0,rt0,rt4,rt59,rt19,rt12,rt4,rt118,rt10,rt191,rt0,rt2,rt1,(177830327,1468799),rt192,rt0,rt341,rt193,rt4,rt1,rt24,rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt42,rt42,rt3,rt3,rt42,rt53,rt53,rt53,rt86,rt53,rt53,rt53,rt86,rt53,rt194,rt83,rt108,rt24,rt22],
quote90 11901 101590214412 4952374668 145478022 1820561 0 0 [rt2,rt2,rt1,rt5,(233192781,1089919),(182265580,1432053),rt1,(110118775,2455433),rt2,rt588,rt118,rt0,rt191,rt4,rt1,rt0,rt0,rt192,rt2,(73519775,3741909),rt193,rt1,(210918684,1215740),rt24,rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt42,rt42,rt3,rt3,rt42,rt29,rt29,rt29,rt86,rt29,rt29,rt29,rt86,rt29,rt194,rt83,(139408563,1911987),rt24,rt22],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt2,rt2,rt2,rt0,rt2,rt1,rt1,(161005629,1637847),rt5,rt2,rt118,rt1,rt191,rt5,rt1,rt0,(230827298,1103281),rt192,rt1,(78691482,3487628),rt193,rt1,(218512163,1172847),rt24,rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt42,rt42,rt3,rt3,rt42,rt29,rt29,rt29,rt86,rt29,rt29,rt29,rt86,rt29,rt194,rt83,(144427540,1836385),rt24,rt22],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt4,rt1,rt2,rt2,rt2,rt4,rt19,rt1,rt0,rt118,rt2,rt191,rt5,(230867450,1103055),rt2,rt0,rt192,rt2,rt341,rt193,rt5,rt1,rt24,rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt42,rt42,rt3,rt3,rt42,rt53,rt53,rt53,rt86,rt53,rt53,rt53,rt86,rt53,rt194,rt83,rt108,rt24,rt22],
quote90 11901 108632420905 4328442985 233062194 1090657 0 0 [rt1,rt0,rt1,rt4,rt0,rt2,rt2,rt0,rt0,rt10,rt2,rt20,rt10,rt4,rt10,rt2,rt1,(184743734,1411522),rt10,(99675048,2726453),(47881041,5815068),rt2,rt4,(142016066,1872709),(151551306,1745844)] [rt4,rt4,rt4,rt4,rt4,rt4,(121401311,2215267),(121401311,2215267),(154948186,1707042),(154948186,1707042),(121401311,2215267),rt421,rt421,rt421,rt59,rt421,rt421,rt421,rt10,rt421,(97135196,2800101),(145947381,1813491),(145947381,1813491),(142016066,1872709),(151551306,1745844)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt5,rt2,rt5,rt121,rt0,rt1,rt19,rt1,rt2,rt118,rt1,rt191,rt5,rt0,rt0,(177830327,1468799),rt192,rt1,rt341,rt193,rt5,rt87,rt24,rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt42,rt42,rt3,rt3,rt42,rt53,rt53,rt53,rt86,rt53,rt53,rt53,rt86,rt53,rt194,rt83,rt108,rt24,rt22],
quote90 11901 110490303833 3796902603 202563161 1263891 0 0 [rt2,rt0,rt2,rt2,rt0,rt2,rt10,rt4,rt2,rt4,rt2,rt2,rt0,rt20,rt2,rt12,rt1,(162044771,1625977),rt0,(90567118,3013890),(42107794,6631775),rt1,(217366643,1179317),(141077456,1886848),(150909170,1753179)] [rt564,rt564,rt564,rt564,rt564,rt564,(106150823,2550070),(106150823,2550070),rt10,rt4,(106150823,2550070),rt422,rt422,rt422,(108871136,2485190),rt422,rt422,rt422,(108871136,2485190),rt422,(85423138,3201607),(143670399,1847790),(143670399,1847790),(141077456,1886848),(150909170,1753179)],
quote90 3723 119278337370 34635199 250671290 991188 0 0 [rt5,rt1,rt1,rt0,rt5,rt0,rt4,rt1,rt0,rt1,rt0,rt0,rt0,rt4,rt2,rt31,rt1,(188999300,1376265),rt1,(120762758,2227531),(48963401,5686538),rt5,(228787791,1114802),(142192036,1870059),(151671692,1744469)] [rt157,rt157,rt157,rt157,rt157,rt157,rt563,rt563,rt157,rt157,rt563,rt195,rt195,rt195,rt706,rt195,rt195,rt195,rt706,rt195,(99330954,2736431),(148168987,1784481),(151219309,1749637),(142192036,1870059),(151671692,1744469)],
quote90 11901 107693980530 4704567870 232706480 1092666 0 0 [rt12,rt20,rt20,rt0,rt0,rt0,rt2,rt4,rt0,rt1,rt4,rt1,rt2,rt4,rt20,rt0,rt4,rt2,rt2,(99568822,2729533),(40799858,6849480),rt1,(220771432,1160085),(140864813,1890051),rt22] [rt565,rt565,rt565,rt565,rt565,rt565,(102695808,2638860),(102695808,2638860),(131073783,2037537),(131073783,2037537),(102695808,2638860),rt196,rt196,rt196,(105416121,2567593),rt196,rt196,rt196,(105416121,2567593),rt196,(82769758,3309855),(144126961,1840912),(145920825,1813891),(140864813,1890051),rt22],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt0,rt0,rt5,rt2,rt2,rt69,rt19,rt5,rt2,rt118,rt5,rt191,rt1,rt1,rt1,rt0,rt192,rt2,rt341,rt193,rt1,rt0,rt24,rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt42,rt42,rt3,rt3,rt42,rt53,rt53,rt53,rt86,rt53,rt53,rt53,rt86,rt53,rt194,rt83,rt108,rt24,rt22],
quote90 11901 101590214412 5208874427 141358960 1882608 0 0 [rt1,rt2,rt1,rt1,rt2,rt4,rt1,(107000874,2529796),rt4,rt2,rt118,rt1,rt191,rt1,rt1,rt1,rt2,rt192,rt0,(72289699,3809077),rt193,rt1,(210453422,1218369),rt24,rt22] [rt3,rt3,rt3,rt3,rt3,rt3,rt42,rt42,rt3,rt3,rt42,rt29,rt29,rt29,rt86,rt29,rt29,rt29,rt86,rt29,rt194,rt83,(139101044,1916619),rt24,rt22]]
private theorem success : checkAll p_30_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22932687215352812,41512570938677136,39525998044477672,52197238613692344,35198652748482020,47343464942923936,48622289927158072,54858458967490352⟩,⟨22932683708767940,35937057852607572,35000546129949652,44997240965538504,32009498203283552,41680901134973520,42371499896223728,49035223519662920⟩,⟨22932682611938956,31948472049908544,29720855223853640,37808928654774112,28084388135853224,36029563959692464,34327953184190816,41063538264851424⟩,⟨21416946871329140,29851756067538620,29720834459616176,35927960581020260,28084367371615760,34181827887585408,34327932419953352,39497102365576608⟩,⟨19767713317323548,29227861163013060,28798159814168192,34791760101285232,27335606216589636,33423530713072868,33275911625456416,38262891895325424⟩,⟨17728413387126754,28739739407259628,27035404899667624,34096252093929736,23102916821214464,32120213024355700,31909760572445124,37201323028813064⟩,⟨13402467079879138,24383498453788656,24376235841316684,32565791271541872,19544809220351940,30639178151193424,28212960278432796,35000429295171400⟩,⟨11104799254643888,21747025597451992,23247911847302908,30599532919166716,19376168525586076,27975493713588712,28212958824223592,33370802412700940⟩,⟨39677557572,11308592280384406,20819285107011240,28829027233063908,10885801563219228,22405322339498772,25363613574327576,31625830832261952⟩,⟨38337772252,9921038473994566,20819283767225920,27846235448364148,10885800223433908,20991882867654612,25363612234542256,30857459276779164⟩,⟨38103289546,9921038239511860,20819283532743216,27846235213881440,10885799988951202,20991882633171904,25363612000059552,30857459042296456⟩,⟨36953296884,8498795811249566,10898870215892176,26838873857851492,10885798838958540,19543107397818932,21784632101553832,30069878421213892⟩,⟨36847234352,8498795705187034,10898870109829644,19397628967782324,10367429119293070,19017187692395952,21266262381888364,29916020954991244⟩]
private theorem credit : claim92 p_30_24_8_0_0 mn introIndices startCap (flat92 56881291410172848) qs92 = true := by decide +kernel
private theorem amount : price p_30_24_8_0_0 lg 56881291410172848 ≤ 94608693774120324 := by decide +kernel
theorem cert : Cert p_30_24_8_0_0 vx1 94608693774120324 := approve _ lg mn tickets _ success 56881291410172848 qs92 credit amount
theorem total : totalFee p_30_24_8_0_0 94608693774120324 ≤ 98224433631744084 := by decide +kernel
end p_30_24_8_0_0_v

end
end Band78A1.Early80

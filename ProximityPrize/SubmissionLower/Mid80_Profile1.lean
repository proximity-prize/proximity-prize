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
def p_19_19_16_0_0 : Profile := ⟨HS211, ML451, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def p_19_19_16_0_0_seedTab (i : ℕ) : Mass := ML452.getD i (fun _ => 0)
private theorem p_19_19_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_16_0_0.cutWeight 0) i k = p_19_19_16_0_0_seedTab i k := running_eq_table_fast 25 (p_19_19_16_0_0.cutWeight 0) p_19_19_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_16_0_0_seedLimit_eq : p_19_19_16_0_0.seedLimit = 1694332251 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_19_16_0_0.cutWeight 0) p_19_19_16_0_0.history p_19_19_16_0_0_seedTab p_19_19_16_0_0_seedRun]; decide +kernel
private def p_19_19_16_0_0_pointTab (i : ℕ) : Mass := ML453.getD i (fun _ => 0)
private theorem p_19_19_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_16_0_0.cutWeight 2) i k = p_19_19_16_0_0_pointTab i k := running_eq_table_fast 25 (p_19_19_16_0_0.cutWeight 2) p_19_19_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_16_0_0_pointLimit_eq : p_19_19_16_0_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_19_16_0_0.cutWeight 2) (fun _ => p_19_19_16_0_0.initialMass) p_19_19_16_0_0_pointTab p_19_19_16_0_0_pointRun]; decide +kernel
theorem p_19_19_16_0_0_valid : p_19_19_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_19_16_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_16_0_0
section Prof_p_19_19_18_0_0
def p_19_19_18_0_0 : Profile := ⟨HS27, ML67, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def p_19_19_18_0_0_seedTab (i : ℕ) : Mass := ML68.getD i (fun _ => 0)
private theorem p_19_19_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_18_0_0.cutWeight 0) i k = p_19_19_18_0_0_seedTab i k := running_eq_table_fast 25 (p_19_19_18_0_0.cutWeight 0) p_19_19_18_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_18_0_0_seedLimit_eq : p_19_19_18_0_0.seedLimit = 1570064893 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_19_18_0_0.cutWeight 0) p_19_19_18_0_0.history p_19_19_18_0_0_seedTab p_19_19_18_0_0_seedRun]; decide +kernel
private def p_19_19_18_0_0_pointTab (i : ℕ) : Mass := ML69.getD i (fun _ => 0)
private theorem p_19_19_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_18_0_0.cutWeight 2) i k = p_19_19_18_0_0_pointTab i k := running_eq_table_fast 25 (p_19_19_18_0_0.cutWeight 2) p_19_19_18_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_18_0_0_pointLimit_eq : p_19_19_18_0_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_19_18_0_0.cutWeight 2) (fun _ => p_19_19_18_0_0.initialMass) p_19_19_18_0_0_pointTab p_19_19_18_0_0_pointRun]; decide +kernel
theorem p_19_19_18_0_0_valid : p_19_19_18_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_19_18_0_0 W14 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_18_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_18_0_0
section Prof_p_19_19_1_0_0
def p_19_19_1_0_0 : Profile := ⟨HS212, ML454, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def p_19_19_1_0_0_seedTab (i : ℕ) : Mass := ML218.getD i (fun _ => 0)
private theorem p_19_19_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_1_0_0.cutWeight 0) i k = p_19_19_1_0_0_seedTab i k := running_eq_table_fast 25 (p_19_19_1_0_0.cutWeight 0) p_19_19_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_1_0_0_seedLimit_eq : p_19_19_1_0_0.seedLimit = 1672392050 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_19_1_0_0.cutWeight 0) p_19_19_1_0_0.history p_19_19_1_0_0_seedTab p_19_19_1_0_0_seedRun]; decide +kernel
private def p_19_19_1_0_0_pointTab (i : ℕ) : Mass := ML219.getD i (fun _ => 0)
private theorem p_19_19_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_1_0_0.cutWeight 2) i k = p_19_19_1_0_0_pointTab i k := running_eq_table_fast 25 (p_19_19_1_0_0.cutWeight 2) p_19_19_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_1_0_0_pointLimit_eq : p_19_19_1_0_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_19_1_0_0.cutWeight 2) (fun _ => p_19_19_1_0_0.initialMass) p_19_19_1_0_0_pointTab p_19_19_1_0_0_pointRun]; decide +kernel
theorem p_19_19_1_0_0_valid : p_19_19_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_19_1_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_1_0_0
section Prof_p_19_1_0_0_0
def p_19_1_0_0_0 : Profile := ⟨HS28, ML70, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_19_1_0_0_0_seedTab (i : ℕ) : Mass := ML61.getD i (fun _ => 0)
private theorem p_19_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_1_0_0_0.cutWeight 0) i k = p_19_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_19_1_0_0_0.cutWeight 0) p_19_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_1_0_0_0_seedLimit_eq : p_19_1_0_0_0.seedLimit = 1840431951 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_1_0_0_0.cutWeight 0) p_19_1_0_0_0.history p_19_1_0_0_0_seedTab p_19_1_0_0_0_seedRun]; decide +kernel
private def p_19_1_0_0_0_pointTab (i : ℕ) : Mass := ML62.getD i (fun _ => 0)
private theorem p_19_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_1_0_0_0.cutWeight 2) i k = p_19_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_19_1_0_0_0.cutWeight 2) p_19_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_1_0_0_0_pointLimit_eq : p_19_1_0_0_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_1_0_0_0.cutWeight 2) (fun _ => p_19_1_0_0_0.initialMass) p_19_1_0_0_0_pointTab p_19_1_0_0_0_pointRun]; decide +kernel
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
def p_19_1_1_0_0 : Profile := ⟨HS213, ML455, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_19_1_1_0_0_seedTab (i : ℕ) : Mass := ML61.getD i (fun _ => 0)
private theorem p_19_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_1_1_0_0.cutWeight 0) i k = p_19_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_19_1_1_0_0.cutWeight 0) p_19_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_1_1_0_0_seedLimit_eq : p_19_1_1_0_0.seedLimit = 1814466631 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_1_1_0_0.cutWeight 0) p_19_1_1_0_0.history p_19_1_1_0_0_seedTab p_19_1_1_0_0_seedRun]; decide +kernel
private def p_19_1_1_0_0_pointTab (i : ℕ) : Mass := ML62.getD i (fun _ => 0)
private theorem p_19_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_1_1_0_0.cutWeight 2) i k = p_19_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_19_1_1_0_0.cutWeight 2) p_19_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_1_1_0_0_pointLimit_eq : p_19_1_1_0_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_1_1_0_0.cutWeight 2) (fun _ => p_19_1_1_0_0.initialMass) p_19_1_1_0_0_pointTab p_19_1_1_0_0_pointRun]; decide +kernel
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
def p_1_0_0_0_0 : Profile := ⟨HS29, ML71, [], [], ![0, 0, 0, 0], 0, 0, 336, 8616⟩
private def p_1_0_0_0_0_seedTab (i : ℕ) : Mass := ML4.getD i (fun _ => 0)
private theorem p_1_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_1_0_0_0_0.cutWeight 0) i k = p_1_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_1_0_0_0_0.cutWeight 0) p_1_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_1_0_0_0_0_seedLimit_eq : p_1_0_0_0_0.seedLimit = 2461985020 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_1_0_0_0_0.cutWeight 0) p_1_0_0_0_0.history p_1_0_0_0_0_seedTab p_1_0_0_0_0_seedRun]; decide +kernel
private def p_1_0_0_0_0_pointTab (i : ℕ) : Mass := ML5.getD i (fun _ => 0)
private theorem p_1_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_1_0_0_0_0.cutWeight 2) i k = p_1_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_1_0_0_0_0.cutWeight 2) p_1_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_1_0_0_0_0_pointLimit_eq : p_1_0_0_0_0.pointLimit = 1397749831776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_1_0_0_0_0.cutWeight 2) (fun _ => p_1_0_0_0_0.initialMass) p_1_0_0_0_0_pointTab p_1_0_0_0_0_pointRun]; decide +kernel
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
def p_22_16_0_0_0 : Profile := ⟨HS214, ML456, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def p_22_16_0_0_0_seedTab (i : ℕ) : Mass := ML73.getD i (fun _ => 0)
private theorem p_22_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_22_16_0_0_0.cutWeight 0) i k = p_22_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_22_16_0_0_0.cutWeight 0) p_22_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_22_16_0_0_0_seedLimit_eq : p_22_16_0_0_0.seedLimit = 1825340836 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_22_16_0_0_0.cutWeight 0) p_22_16_0_0_0.history p_22_16_0_0_0_seedTab p_22_16_0_0_0_seedRun]; decide +kernel
private def p_22_16_0_0_0_pointTab (i : ℕ) : Mass := ML74.getD i (fun _ => 0)
private theorem p_22_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_22_16_0_0_0.cutWeight 2) i k = p_22_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_22_16_0_0_0.cutWeight 2) p_22_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_22_16_0_0_0_pointLimit_eq : p_22_16_0_0_0.pointLimit = 1177492498344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_22_16_0_0_0.cutWeight 2) (fun _ => p_22_16_0_0_0.initialMass) p_22_16_0_0_0_pointTab p_22_16_0_0_0_pointRun]; decide +kernel
theorem p_22_16_0_0_0_valid : p_22_16_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_22_16_0_0_0 W15 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_22_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_22_16_0_0_0
section Prof_p_23_17_1_0_0
def p_23_17_1_0_0 : Profile := ⟨HS30, ML72, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def p_23_17_1_0_0_seedTab (i : ℕ) : Mass := ML73.getD i (fun _ => 0)
private theorem p_23_17_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_17_1_0_0.cutWeight 0) i k = p_23_17_1_0_0_seedTab i k := running_eq_table_fast 25 (p_23_17_1_0_0.cutWeight 0) p_23_17_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_23_17_1_0_0_seedLimit_eq : p_23_17_1_0_0.seedLimit = 1737110496 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_23_17_1_0_0.cutWeight 0) p_23_17_1_0_0.history p_23_17_1_0_0_seedTab p_23_17_1_0_0_seedRun]; decide +kernel
private def p_23_17_1_0_0_pointTab (i : ℕ) : Mass := ML74.getD i (fun _ => 0)
private theorem p_23_17_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_17_1_0_0.cutWeight 2) i k = p_23_17_1_0_0_pointTab i k := running_eq_table_fast 25 (p_23_17_1_0_0.cutWeight 2) p_23_17_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_23_17_1_0_0_pointLimit_eq : p_23_17_1_0_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_23_17_1_0_0.cutWeight 2) (fun _ => p_23_17_1_0_0.initialMass) p_23_17_1_0_0_pointTab p_23_17_1_0_0_pointRun]; decide +kernel
theorem p_23_17_1_0_0_valid : p_23_17_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_23_17_1_0_0 W15 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_23_17_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_23_17_1_0_0
section Prof_p_23_1_1_0_0
def p_23_1_1_0_0 : Profile := ⟨HS215, ML457, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_23_1_1_0_0_seedTab (i : ℕ) : Mass := ML458.getD i (fun _ => 0)
private theorem p_23_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_1_1_0_0.cutWeight 0) i k = p_23_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_23_1_1_0_0.cutWeight 0) p_23_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_23_1_1_0_0_seedLimit_eq : p_23_1_1_0_0.seedLimit = 1751437315 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_23_1_1_0_0.cutWeight 0) p_23_1_1_0_0.history p_23_1_1_0_0_seedTab p_23_1_1_0_0_seedRun]; decide +kernel
private def p_23_1_1_0_0_pointTab (i : ℕ) : Mass := ML459.getD i (fun _ => 0)
private theorem p_23_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_1_1_0_0.cutWeight 2) i k = p_23_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_23_1_1_0_0.cutWeight 2) p_23_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_23_1_1_0_0_pointLimit_eq : p_23_1_1_0_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_23_1_1_0_0.cutWeight 2) (fun _ => p_23_1_1_0_0.initialMass) p_23_1_1_0_0_pointTab p_23_1_1_0_0_pointRun]; decide +kernel
theorem p_23_1_1_0_0_valid : p_23_1_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_23_1_1_0_0 W15 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_23_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_23_1_1_0_0
section Prof_p_23_23_7_0_0
def p_23_23_7_0_0 : Profile := ⟨HS31, ML75, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def p_23_23_7_0_0_seedTab (i : ℕ) : Mass := ML76.getD i (fun _ => 0)
private theorem p_23_23_7_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_23_7_0_0.cutWeight 0) i k = p_23_23_7_0_0_seedTab i k := running_eq_table_fast 25 (p_23_23_7_0_0.cutWeight 0) p_23_23_7_0_0_seedTab (by decide) (by decide +kernel)
theorem p_23_23_7_0_0_seedLimit_eq : p_23_23_7_0_0.seedLimit = 1451357544 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_23_23_7_0_0.cutWeight 0) p_23_23_7_0_0.history p_23_23_7_0_0_seedTab p_23_23_7_0_0_seedRun]; decide +kernel
private def p_23_23_7_0_0_pointTab (i : ℕ) : Mass := ML77.getD i (fun _ => 0)
private theorem p_23_23_7_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_23_7_0_0.cutWeight 2) i k = p_23_23_7_0_0_pointTab i k := running_eq_table_fast 25 (p_23_23_7_0_0.cutWeight 2) p_23_23_7_0_0_pointTab (by decide) (by decide +kernel)
theorem p_23_23_7_0_0_pointLimit_eq : p_23_23_7_0_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_23_23_7_0_0.cutWeight 2) (fun _ => p_23_23_7_0_0.initialMass) p_23_23_7_0_0_pointTab p_23_23_7_0_0_pointRun]; decide +kernel
theorem p_23_23_7_0_0_valid : p_23_23_7_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_23_23_7_0_0 W16 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_23_23_7_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_23_23_7_0_0
section Prof_p_23_3_1_0_0
def p_23_3_1_0_0 : Profile := ⟨HS216, ML460, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_23_3_1_0_0_seedTab (i : ℕ) : Mass := ML461.getD i (fun _ => 0)
private theorem p_23_3_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_3_1_0_0.cutWeight 0) i k = p_23_3_1_0_0_seedTab i k := running_eq_table_fast 25 (p_23_3_1_0_0.cutWeight 0) p_23_3_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_23_3_1_0_0_seedLimit_eq : p_23_3_1_0_0.seedLimit = 1630721837 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_23_3_1_0_0.cutWeight 0) p_23_3_1_0_0.history p_23_3_1_0_0_seedTab p_23_3_1_0_0_seedRun]; decide +kernel
private def p_23_3_1_0_0_pointTab (i : ℕ) : Mass := ML462.getD i (fun _ => 0)
private theorem p_23_3_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_3_1_0_0.cutWeight 2) i k = p_23_3_1_0_0_pointTab i k := running_eq_table_fast 25 (p_23_3_1_0_0.cutWeight 2) p_23_3_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_23_3_1_0_0_pointLimit_eq : p_23_3_1_0_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_23_3_1_0_0.cutWeight 2) (fun _ => p_23_3_1_0_0.initialMass) p_23_3_1_0_0_pointTab p_23_3_1_0_0_pointRun]; decide +kernel
theorem p_23_3_1_0_0_valid : p_23_3_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_23_3_1_0_0 W15 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_23_3_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_23_3_1_0_0
section Prof_p_24_16_0_0_0
def p_24_16_0_0_0 : Profile := ⟨HS32, ML78, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def p_24_16_0_0_0_seedTab (i : ℕ) : Mass := ML79.getD i (fun _ => 0)
private theorem p_24_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_16_0_0_0.cutWeight 0) i k = p_24_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_24_16_0_0_0.cutWeight 0) p_24_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_24_16_0_0_0_seedLimit_eq : p_24_16_0_0_0.seedLimit = 2270128858 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_24_16_0_0_0.cutWeight 0) p_24_16_0_0_0.history p_24_16_0_0_0_seedTab p_24_16_0_0_0_seedRun]; decide +kernel
private def p_24_16_0_0_0_pointTab (i : ℕ) : Mass := ML80.getD i (fun _ => 0)
private theorem p_24_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_16_0_0_0.cutWeight 2) i k = p_24_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_24_16_0_0_0.cutWeight 2) p_24_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_24_16_0_0_0_pointLimit_eq : p_24_16_0_0_0.pointLimit = 1177492498344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_24_16_0_0_0.cutWeight 2) (fun _ => p_24_16_0_0_0.initialMass) p_24_16_0_0_0_pointTab p_24_16_0_0_0_pointRun]; decide +kernel
theorem p_24_16_0_0_0_valid : p_24_16_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_24_16_0_0_0 W17 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_24_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_24_16_0_0_0
section Prof_p_24_16_16_0_0
def p_24_16_16_0_0 : Profile := ⟨HS217, ML463, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def p_24_16_16_0_0_seedTab (i : ℕ) : Mass := ML464.getD i (fun _ => 0)
private theorem p_24_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_16_16_0_0.cutWeight 0) i k = p_24_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_24_16_16_0_0.cutWeight 0) p_24_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_24_16_16_0_0_seedLimit_eq : p_24_16_16_0_0.seedLimit = 2265704391 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_24_16_16_0_0.cutWeight 0) p_24_16_16_0_0.history p_24_16_16_0_0_seedTab p_24_16_16_0_0_seedRun]; decide +kernel
private def p_24_16_16_0_0_pointTab (i : ℕ) : Mass := ML465.getD i (fun _ => 0)
private theorem p_24_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_16_16_0_0.cutWeight 2) i k = p_24_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_24_16_16_0_0.cutWeight 2) p_24_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_24_16_16_0_0_pointLimit_eq : p_24_16_16_0_0.pointLimit = 1177492498344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_24_16_16_0_0.cutWeight 2) (fun _ => p_24_16_16_0_0.initialMass) p_24_16_16_0_0_pointTab p_24_16_16_0_0_pointRun]; decide +kernel
theorem p_24_16_16_0_0_valid : p_24_16_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_24_16_16_0_0 W17 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_24_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_24_16_16_0_0
section Prof_p_24_24_8_0_0
def p_24_24_8_0_0 : Profile := ⟨HS33, ML81, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def p_24_24_8_0_0_seedTab (i : ℕ) : Mass := ML82.getD i (fun _ => 0)
private theorem p_24_24_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_24_8_0_0.cutWeight 0) i k = p_24_24_8_0_0_seedTab i k := running_eq_table_fast 25 (p_24_24_8_0_0.cutWeight 0) p_24_24_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_24_24_8_0_0_seedLimit_eq : p_24_24_8_0_0.seedLimit = (47116838512 / 21 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_24_24_8_0_0.cutWeight 0) p_24_24_8_0_0.history p_24_24_8_0_0_seedTab p_24_24_8_0_0_seedRun]; decide +kernel
private def p_24_24_8_0_0_pointTab (i : ℕ) : Mass := ML83.getD i (fun _ => 0)
private theorem p_24_24_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_24_8_0_0.cutWeight 2) i k = p_24_24_8_0_0_pointTab i k := running_eq_table_fast 25 (p_24_24_8_0_0.cutWeight 2) p_24_24_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_24_24_8_0_0_pointLimit_eq : p_24_24_8_0_0.pointLimit = 1177492498344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_24_24_8_0_0.cutWeight 2) (fun _ => p_24_24_8_0_0.initialMass) p_24_24_8_0_0_pointTab p_24_24_8_0_0_pointRun]; decide +kernel
theorem p_24_24_8_0_0_valid : p_24_24_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_24_24_8_0_0 W18 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_24_24_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_24_24_8_0_0
section Prof_p_24_8_8_0_0
def p_24_8_8_0_0 : Profile := ⟨HS218, ML466, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_24_8_8_0_0_seedTab (i : ℕ) : Mass := ML90.getD i (fun _ => 0)
private theorem p_24_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_8_8_0_0.cutWeight 0) i k = p_24_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_24_8_8_0_0.cutWeight 0) p_24_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_24_8_8_0_0_seedLimit_eq : p_24_8_8_0_0.seedLimit = (47190493030 / 21 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_24_8_8_0_0.cutWeight 0) p_24_8_8_0_0.history p_24_8_8_0_0_seedTab p_24_8_8_0_0_seedRun]; decide +kernel
private def p_24_8_8_0_0_pointTab (i : ℕ) : Mass := ML91.getD i (fun _ => 0)
private theorem p_24_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_8_8_0_0.cutWeight 2) i k = p_24_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_24_8_8_0_0.cutWeight 2) p_24_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_24_8_8_0_0_pointLimit_eq : p_24_8_8_0_0.pointLimit = 1177492498344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_24_8_8_0_0.cutWeight 2) (fun _ => p_24_8_8_0_0.initialMass) p_24_8_8_0_0_pointTab p_24_8_8_0_0_pointRun]; decide +kernel
theorem p_24_8_8_0_0_valid : p_24_8_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_24_8_8_0_0 W18 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_24_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_24_8_8_0_0
section Prof_p_25_16_0_0_0
def p_25_16_0_0_0 : Profile := ⟨HS34, ML84, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def p_25_16_0_0_0_seedTab (i : ℕ) : Mass := ML79.getD i (fun _ => 0)
private theorem p_25_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_16_0_0_0.cutWeight 0) i k = p_25_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_25_16_0_0_0.cutWeight 0) p_25_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_16_0_0_0_seedLimit_eq : p_25_16_0_0_0.seedLimit = 2229141398 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_16_0_0_0.cutWeight 0) p_25_16_0_0_0.history p_25_16_0_0_0_seedTab p_25_16_0_0_0_seedRun]; decide +kernel
private def p_25_16_0_0_0_pointTab (i : ℕ) : Mass := ML80.getD i (fun _ => 0)
private theorem p_25_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_16_0_0_0.cutWeight 2) i k = p_25_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_25_16_0_0_0.cutWeight 2) p_25_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_16_0_0_0_pointLimit_eq : p_25_16_0_0_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_16_0_0_0.cutWeight 2) (fun _ => p_25_16_0_0_0.initialMass) p_25_16_0_0_0_pointTab p_25_16_0_0_0_pointRun]; decide +kernel
theorem p_25_16_0_0_0_valid : p_25_16_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_16_0_0_0 W17 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_16_0_0_0
section Prof_p_25_17_16_0_0
def p_25_17_16_0_0 : Profile := ⟨HS219, ML467, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def p_25_17_16_0_0_seedTab (i : ℕ) : Mass := ML464.getD i (fun _ => 0)
private theorem p_25_17_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_17_16_0_0.cutWeight 0) i k = p_25_17_16_0_0_seedTab i k := running_eq_table_fast 25 (p_25_17_16_0_0.cutWeight 0) p_25_17_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_17_16_0_0_seedLimit_eq : p_25_17_16_0_0.seedLimit = 2203439371 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_17_16_0_0.cutWeight 0) p_25_17_16_0_0.history p_25_17_16_0_0_seedTab p_25_17_16_0_0_seedRun]; decide +kernel
private def p_25_17_16_0_0_pointTab (i : ℕ) : Mass := ML465.getD i (fun _ => 0)
private theorem p_25_17_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_17_16_0_0.cutWeight 2) i k = p_25_17_16_0_0_pointTab i k := running_eq_table_fast 25 (p_25_17_16_0_0.cutWeight 2) p_25_17_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_17_16_0_0_pointLimit_eq : p_25_17_16_0_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_17_16_0_0.cutWeight 2) (fun _ => p_25_17_16_0_0.initialMass) p_25_17_16_0_0_pointTab p_25_17_16_0_0_pointRun]; decide +kernel
theorem p_25_17_16_0_0_valid : p_25_17_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_17_16_0_0 W17 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_17_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_17_16_0_0
section Prof_p_25_17_1_0_0
def p_25_17_1_0_0 : Profile := ⟨HS35, ML85, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def p_25_17_1_0_0_seedTab (i : ℕ) : Mass := ML79.getD i (fun _ => 0)
private theorem p_25_17_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_17_1_0_0.cutWeight 0) i k = p_25_17_1_0_0_seedTab i k := running_eq_table_fast 25 (p_25_17_1_0_0.cutWeight 0) p_25_17_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_17_1_0_0_seedLimit_eq : p_25_17_1_0_0.seedLimit = 2181898518 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_17_1_0_0.cutWeight 0) p_25_17_1_0_0.history p_25_17_1_0_0_seedTab p_25_17_1_0_0_seedRun]; decide +kernel
private def p_25_17_1_0_0_pointTab (i : ℕ) : Mass := ML80.getD i (fun _ => 0)
private theorem p_25_17_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_17_1_0_0.cutWeight 2) i k = p_25_17_1_0_0_pointTab i k := running_eq_table_fast 25 (p_25_17_1_0_0.cutWeight 2) p_25_17_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_17_1_0_0_pointLimit_eq : p_25_17_1_0_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_17_1_0_0.cutWeight 2) (fun _ => p_25_17_1_0_0.initialMass) p_25_17_1_0_0_pointTab p_25_17_1_0_0_pointRun]; decide +kernel
theorem p_25_17_1_0_0_valid : p_25_17_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_17_1_0_0 W17 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_17_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_17_1_0_0
section Prof_p_25_1_0_0_0
def p_25_1_0_0_0 : Profile := ⟨HS220, ML468, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_25_1_0_0_0_seedTab (i : ℕ) : Mass := ML469.getD i (fun _ => 0)
private theorem p_25_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_1_0_0_0.cutWeight 0) i k = p_25_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_25_1_0_0_0.cutWeight 0) p_25_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_1_0_0_0_seedLimit_eq : p_25_1_0_0_0.seedLimit = 2218330765 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_1_0_0_0.cutWeight 0) p_25_1_0_0_0.history p_25_1_0_0_0_seedTab p_25_1_0_0_0_seedRun]; decide +kernel
private def p_25_1_0_0_0_pointTab (i : ℕ) : Mass := ML470.getD i (fun _ => 0)
private theorem p_25_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_1_0_0_0.cutWeight 2) i k = p_25_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_25_1_0_0_0.cutWeight 2) p_25_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_1_0_0_0_pointLimit_eq : p_25_1_0_0_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_1_0_0_0.cutWeight 2) (fun _ => p_25_1_0_0_0.initialMass) p_25_1_0_0_0_pointTab p_25_1_0_0_0_pointRun]; decide +kernel
theorem p_25_1_0_0_0_valid : p_25_1_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_1_0_0_0 W64 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_1_0_0_0
section Prof_p_25_24_16_0_0
def p_25_24_16_0_0 : Profile := ⟨HS36, ML86, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def p_25_24_16_0_0_seedTab (i : ℕ) : Mass := ML23.getD i (fun _ => 0)
private theorem p_25_24_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_24_16_0_0.cutWeight 0) i k = p_25_24_16_0_0_seedTab i k := running_eq_table_fast 25 (p_25_24_16_0_0.cutWeight 0) p_25_24_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_24_16_0_0_seedLimit_eq : p_25_24_16_0_0.seedLimit = (46488219067 / 21 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_24_16_0_0.cutWeight 0) p_25_24_16_0_0.history p_25_24_16_0_0_seedTab p_25_24_16_0_0_seedRun]; decide +kernel
private def p_25_24_16_0_0_pointTab (i : ℕ) : Mass := ML24.getD i (fun _ => 0)
private theorem p_25_24_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_24_16_0_0.cutWeight 2) i k = p_25_24_16_0_0_pointTab i k := running_eq_table_fast 25 (p_25_24_16_0_0.cutWeight 2) p_25_24_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_24_16_0_0_pointLimit_eq : p_25_24_16_0_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_24_16_0_0.cutWeight 2) (fun _ => p_25_24_16_0_0.initialMass) p_25_24_16_0_0_pointTab p_25_24_16_0_0_pointRun]; decide +kernel
theorem p_25_24_16_0_0_valid : p_25_24_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_24_16_0_0 W19 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_24_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_24_16_0_0
section Prof_p_25_24_24_0_0
def p_25_24_24_0_0 : Profile := ⟨HS221, ML471, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def p_25_24_24_0_0_seedTab (i : ℕ) : Mass := ML23.getD i (fun _ => 0)
private theorem p_25_24_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_24_24_0_0.cutWeight 0) i k = p_25_24_24_0_0_seedTab i k := running_eq_table_fast 25 (p_25_24_24_0_0.cutWeight 0) p_25_24_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_24_24_0_0_seedLimit_eq : p_25_24_24_0_0.seedLimit = (46165377673 / 21 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_24_24_0_0.cutWeight 0) p_25_24_24_0_0.history p_25_24_24_0_0_seedTab p_25_24_24_0_0_seedRun]; decide +kernel
private def p_25_24_24_0_0_pointTab (i : ℕ) : Mass := ML24.getD i (fun _ => 0)
private theorem p_25_24_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_24_24_0_0.cutWeight 2) i k = p_25_24_24_0_0_pointTab i k := running_eq_table_fast 25 (p_25_24_24_0_0.cutWeight 2) p_25_24_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_24_24_0_0_pointLimit_eq : p_25_24_24_0_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_24_24_0_0.cutWeight 2) (fun _ => p_25_24_24_0_0.initialMass) p_25_24_24_0_0_pointTab p_25_24_24_0_0_pointRun]; decide +kernel
theorem p_25_24_24_0_0_valid : p_25_24_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_24_24_0_0 W6 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_24_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_24_24_0_0
section Prof_p_25_24_8_0_0
def p_25_24_8_0_0 : Profile := ⟨HS37, ML87, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def p_25_24_8_0_0_seedTab (i : ℕ) : Mass := ML82.getD i (fun _ => 0)
private theorem p_25_24_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_24_8_0_0.cutWeight 0) i k = p_25_24_8_0_0_seedTab i k := running_eq_table_fast 25 (p_25_24_8_0_0.cutWeight 0) p_25_24_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_24_8_0_0_seedLimit_eq : p_25_24_8_0_0.seedLimit = (46256101852 / 21 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_24_8_0_0.cutWeight 0) p_25_24_8_0_0.history p_25_24_8_0_0_seedTab p_25_24_8_0_0_seedRun]; decide +kernel
private def p_25_24_8_0_0_pointTab (i : ℕ) : Mass := ML83.getD i (fun _ => 0)
private theorem p_25_24_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_24_8_0_0.cutWeight 2) i k = p_25_24_8_0_0_pointTab i k := running_eq_table_fast 25 (p_25_24_8_0_0.cutWeight 2) p_25_24_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_24_8_0_0_pointLimit_eq : p_25_24_8_0_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_24_8_0_0.cutWeight 2) (fun _ => p_25_24_8_0_0.initialMass) p_25_24_8_0_0_pointTab p_25_24_8_0_0_pointRun]; decide +kernel
theorem p_25_24_8_0_0_valid : p_25_24_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_24_8_0_0 W18 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_24_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_24_8_0_0
section Prof_p_25_25_0_0_0
def p_25_25_0_0_0 : Profile := ⟨HS222, ML472, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def p_25_25_0_0_0_seedTab (i : ℕ) : Mass := ML82.getD i (fun _ => 0)
private theorem p_25_25_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_0_0_0.cutWeight 0) i k = p_25_25_0_0_0_seedTab i k := running_eq_table_fast 25 (p_25_25_0_0_0.cutWeight 0) p_25_25_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_25_0_0_0_seedLimit_eq : p_25_25_0_0_0.seedLimit = (46149078622 / 21 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_25_0_0_0.cutWeight 0) p_25_25_0_0_0.history p_25_25_0_0_0_seedTab p_25_25_0_0_0_seedRun]; decide +kernel
private def p_25_25_0_0_0_pointTab (i : ℕ) : Mass := ML83.getD i (fun _ => 0)
private theorem p_25_25_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_0_0_0.cutWeight 2) i k = p_25_25_0_0_0_pointTab i k := running_eq_table_fast 25 (p_25_25_0_0_0.cutWeight 2) p_25_25_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_25_0_0_0_pointLimit_eq : p_25_25_0_0_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_25_0_0_0.cutWeight 2) (fun _ => p_25_25_0_0_0.initialMass) p_25_25_0_0_0_pointTab p_25_25_0_0_0_pointRun]; decide +kernel
theorem p_25_25_0_0_0_valid : p_25_25_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_25_0_0_0 W20 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_25_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_25_0_0_0
section Prof_p_25_25_24_0_0
def p_25_25_24_0_0 : Profile := ⟨HS38, ML88, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def p_25_25_24_0_0_seedTab (i : ℕ) : Mass := ML23.getD i (fun _ => 0)
private theorem p_25_25_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_24_0_0.cutWeight 0) i k = p_25_25_24_0_0_seedTab i k := running_eq_table_fast 25 (p_25_25_24_0_0.cutWeight 0) p_25_25_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_25_24_0_0_seedLimit_eq : p_25_25_24_0_0.seedLimit = (45718548913 / 21 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_25_24_0_0.cutWeight 0) p_25_25_24_0_0.history p_25_25_24_0_0_seedTab p_25_25_24_0_0_seedRun]; decide +kernel
private def p_25_25_24_0_0_pointTab (i : ℕ) : Mass := ML24.getD i (fun _ => 0)
private theorem p_25_25_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_24_0_0.cutWeight 2) i k = p_25_25_24_0_0_pointTab i k := running_eq_table_fast 25 (p_25_25_24_0_0.cutWeight 2) p_25_25_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_25_24_0_0_pointLimit_eq : p_25_25_24_0_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_25_24_0_0.cutWeight 2) (fun _ => p_25_25_24_0_0.initialMass) p_25_25_24_0_0_pointTab p_25_25_24_0_0_pointRun]; decide +kernel
theorem p_25_25_24_0_0_valid : p_25_25_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_25_24_0_0 W6 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_25_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_25_24_0_0
section Prof_p_25_25_8_0_0
def p_25_25_8_0_0 : Profile := ⟨HS223, ML473, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def p_25_25_8_0_0_seedTab (i : ℕ) : Mass := ML82.getD i (fun _ => 0)
private theorem p_25_25_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_8_0_0.cutWeight 0) i k = p_25_25_8_0_0_seedTab i k := running_eq_table_fast 25 (p_25_25_8_0_0.cutWeight 0) p_25_25_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_25_8_0_0_seedLimit_eq : p_25_25_8_0_0.seedLimit = (45809273092 / 21 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_25_8_0_0.cutWeight 0) p_25_25_8_0_0.history p_25_25_8_0_0_seedTab p_25_25_8_0_0_seedRun]; decide +kernel
private def p_25_25_8_0_0_pointTab (i : ℕ) : Mass := ML83.getD i (fun _ => 0)
private theorem p_25_25_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_8_0_0.cutWeight 2) i k = p_25_25_8_0_0_pointTab i k := running_eq_table_fast 25 (p_25_25_8_0_0.cutWeight 2) p_25_25_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_25_8_0_0_pointLimit_eq : p_25_25_8_0_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_25_8_0_0.cutWeight 2) (fun _ => p_25_25_8_0_0.initialMass) p_25_25_8_0_0_pointTab p_25_25_8_0_0_pointRun]; decide +kernel
theorem p_25_25_8_0_0_valid : p_25_25_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_25_8_0_0 W18 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_25_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_25_8_0_0
section Prof_p_25_8_0_0_0
def p_25_8_0_0_0 : Profile := ⟨HS39, ML89, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_25_8_0_0_0_seedTab (i : ℕ) : Mass := ML90.getD i (fun _ => 0)
private theorem p_25_8_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_8_0_0_0.cutWeight 0) i k = p_25_8_0_0_0_seedTab i k := running_eq_table_fast 25 (p_25_8_0_0_0.cutWeight 0) p_25_8_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_8_0_0_0_seedLimit_eq : p_25_8_0_0_0.seedLimit = (46827023533 / 21 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_8_0_0_0.cutWeight 0) p_25_8_0_0_0.history p_25_8_0_0_0_seedTab p_25_8_0_0_0_seedRun]; decide +kernel
private def p_25_8_0_0_0_pointTab (i : ℕ) : Mass := ML91.getD i (fun _ => 0)
private theorem p_25_8_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_8_0_0_0.cutWeight 2) i k = p_25_8_0_0_0_pointTab i k := running_eq_table_fast 25 (p_25_8_0_0_0.cutWeight 2) p_25_8_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_8_0_0_0_pointLimit_eq : p_25_8_0_0_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_8_0_0_0.cutWeight 2) (fun _ => p_25_8_0_0_0.initialMass) p_25_8_0_0_0_pointTab p_25_8_0_0_0_pointRun]; decide +kernel
theorem p_25_8_0_0_0_valid : p_25_8_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_8_0_0_0 W20 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_8_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_8_0_0_0
section Prof_p_25_8_8_0_0
def p_25_8_8_0_0 : Profile := ⟨HS224, ML474, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_25_8_8_0_0_seedTab (i : ℕ) : Mass := ML90.getD i (fun _ => 0)
private theorem p_25_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_8_8_0_0.cutWeight 0) i k = p_25_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_25_8_8_0_0.cutWeight 0) p_25_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_8_8_0_0_seedLimit_eq : p_25_8_8_0_0.seedLimit = (46329756370 / 21 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_8_8_0_0.cutWeight 0) p_25_8_8_0_0.history p_25_8_8_0_0_seedTab p_25_8_8_0_0_seedRun]; decide +kernel
private def p_25_8_8_0_0_pointTab (i : ℕ) : Mass := ML91.getD i (fun _ => 0)
private theorem p_25_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_8_8_0_0.cutWeight 2) i k = p_25_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_25_8_8_0_0.cutWeight 2) p_25_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_8_8_0_0_pointLimit_eq : p_25_8_8_0_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_8_8_0_0.cutWeight 2) (fun _ => p_25_8_8_0_0.initialMass) p_25_8_8_0_0_pointTab p_25_8_8_0_0_pointRun]; decide +kernel
theorem p_25_8_8_0_0_valid : p_25_8_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_8_8_0_0 W18 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_8_8_0_0
section Prof_p_25_9_0_0_0
def p_25_9_0_0_0 : Profile := ⟨HS40, ML92, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_25_9_0_0_0_seedTab (i : ℕ) : Mass := ML90.getD i (fun _ => 0)
private theorem p_25_9_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_9_0_0_0.cutWeight 0) i k = p_25_9_0_0_0_seedTab i k := running_eq_table_fast 25 (p_25_9_0_0_0.cutWeight 0) p_25_9_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_9_0_0_0_seedLimit_eq : p_25_9_0_0_0.seedLimit = (46380194773 / 21 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_9_0_0_0.cutWeight 0) p_25_9_0_0_0.history p_25_9_0_0_0_seedTab p_25_9_0_0_0_seedRun]; decide +kernel
private def p_25_9_0_0_0_pointTab (i : ℕ) : Mass := ML91.getD i (fun _ => 0)
private theorem p_25_9_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_9_0_0_0.cutWeight 2) i k = p_25_9_0_0_0_pointTab i k := running_eq_table_fast 25 (p_25_9_0_0_0.cutWeight 2) p_25_9_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_9_0_0_0_pointLimit_eq : p_25_9_0_0_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_9_0_0_0.cutWeight 2) (fun _ => p_25_9_0_0_0.initialMass) p_25_9_0_0_0_pointTab p_25_9_0_0_0_pointRun]; decide +kernel
theorem p_25_9_0_0_0_valid : p_25_9_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_9_0_0_0 W20 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_9_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_9_0_0_0
section Prof_p_25_9_8_0_0
def p_25_9_8_0_0 : Profile := ⟨HS225, ML475, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_25_9_8_0_0_seedTab (i : ℕ) : Mass := ML90.getD i (fun _ => 0)
private theorem p_25_9_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_9_8_0_0.cutWeight 0) i k = p_25_9_8_0_0_seedTab i k := running_eq_table_fast 25 (p_25_9_8_0_0.cutWeight 0) p_25_9_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_9_8_0_0_seedLimit_eq : p_25_9_8_0_0.seedLimit = (45882927610 / 21 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_9_8_0_0.cutWeight 0) p_25_9_8_0_0.history p_25_9_8_0_0_seedTab p_25_9_8_0_0_seedRun]; decide +kernel
private def p_25_9_8_0_0_pointTab (i : ℕ) : Mass := ML91.getD i (fun _ => 0)
private theorem p_25_9_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_9_8_0_0.cutWeight 2) i k = p_25_9_8_0_0_pointTab i k := running_eq_table_fast 25 (p_25_9_8_0_0.cutWeight 2) p_25_9_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_9_8_0_0_pointLimit_eq : p_25_9_8_0_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_9_8_0_0.cutWeight 2) (fun _ => p_25_9_8_0_0.initialMass) p_25_9_8_0_0_pointTab p_25_9_8_0_0_pointRun]; decide +kernel
theorem p_25_9_8_0_0_valid : p_25_9_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_9_8_0_0 W18 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_9_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_9_8_0_0
section Prof_p_25_9_9_0_0
def p_25_9_9_0_0 : Profile := ⟨HS41, ML93, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_25_9_9_0_0_seedTab (i : ℕ) : Mass := ML90.getD i (fun _ => 0)
private theorem p_25_9_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_9_9_0_0.cutWeight 0) i k = p_25_9_9_0_0_seedTab i k := running_eq_table_fast 25 (p_25_9_9_0_0.cutWeight 0) p_25_9_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_9_9_0_0_seedLimit_eq : p_25_9_9_0_0.seedLimit = (45337655890 / 21 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_9_9_0_0.cutWeight 0) p_25_9_9_0_0.history p_25_9_9_0_0_seedTab p_25_9_9_0_0_seedRun]; decide +kernel
private def p_25_9_9_0_0_pointTab (i : ℕ) : Mass := ML91.getD i (fun _ => 0)
private theorem p_25_9_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_9_9_0_0.cutWeight 2) i k = p_25_9_9_0_0_pointTab i k := running_eq_table_fast 25 (p_25_9_9_0_0.cutWeight 2) p_25_9_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_9_9_0_0_pointLimit_eq : p_25_9_9_0_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_9_9_0_0.cutWeight 2) (fun _ => p_25_9_9_0_0.initialMass) p_25_9_9_0_0_pointTab p_25_9_9_0_0_pointRun]; decide +kernel
theorem p_25_9_9_0_0_valid : p_25_9_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_9_9_0_0 W18 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_9_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_9_9_0_0
section Prof_p_26_0_0_0_0
def p_26_0_0_0_0 : Profile := ⟨HS226, ML476, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_26_0_0_0_0_seedTab (i : ℕ) : Mass := ML98.getD i (fun _ => 0)
private theorem p_26_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_0_0_0_0.cutWeight 0) i k = p_26_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_26_0_0_0_0.cutWeight 0) p_26_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_26_0_0_0_0_seedLimit_eq : p_26_0_0_0_0.seedLimit = 1825233861 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_26_0_0_0_0.cutWeight 0) p_26_0_0_0_0.history p_26_0_0_0_0_seedTab p_26_0_0_0_0_seedRun]; decide +kernel
private def p_26_0_0_0_0_pointTab (i : ℕ) : Mass := ML99.getD i (fun _ => 0)
private theorem p_26_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_0_0_0_0.cutWeight 2) i k = p_26_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_26_0_0_0_0.cutWeight 2) p_26_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_26_0_0_0_0_pointLimit_eq : p_26_0_0_0_0.pointLimit = 1177492498344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_26_0_0_0_0.cutWeight 2) (fun _ => p_26_0_0_0_0.initialMass) p_26_0_0_0_0_pointTab p_26_0_0_0_0_pointRun]; decide +kernel
theorem p_26_0_0_0_0_valid : p_26_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_26_0_0_0_0 W5 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_26_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_26_0_0_0_0
section Prof_p_26_24_24_0_0
def p_26_24_24_0_0 : Profile := ⟨HS42, ML94, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def p_26_24_24_0_0_seedTab (i : ℕ) : Mass := ML95.getD i (fun _ => 0)
private theorem p_26_24_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_24_24_0_0.cutWeight 0) i k = p_26_24_24_0_0_seedTab i k := running_eq_table_fast 25 (p_26_24_24_0_0.cutWeight 0) p_26_24_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_26_24_24_0_0_seedLimit_eq : p_26_24_24_0_0.seedLimit = (37455111745 / 21 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_26_24_24_0_0.cutWeight 0) p_26_24_24_0_0.history p_26_24_24_0_0_seedTab p_26_24_24_0_0_seedRun]; decide +kernel
private def p_26_24_24_0_0_pointTab (i : ℕ) : Mass := ML96.getD i (fun _ => 0)
private theorem p_26_24_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_24_24_0_0.cutWeight 2) i k = p_26_24_24_0_0_pointTab i k := running_eq_table_fast 25 (p_26_24_24_0_0.cutWeight 2) p_26_24_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_26_24_24_0_0_pointLimit_eq : p_26_24_24_0_0.pointLimit = 1177492498344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_26_24_24_0_0.cutWeight 2) (fun _ => p_26_24_24_0_0.initialMass) p_26_24_24_0_0_pointTab p_26_24_24_0_0_pointRun]; decide +kernel
theorem p_26_24_24_0_0_valid : p_26_24_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_26_24_24_0_0 W21 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_26_24_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_26_24_24_0_0
section Prof_p_26_2_0_0_0
def p_26_2_0_0_0 : Profile := ⟨HS227, ML477, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_26_2_0_0_0_seedTab (i : ℕ) : Mass := ML127.getD i (fun _ => 0)
private theorem p_26_2_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_2_0_0_0.cutWeight 0) i k = p_26_2_0_0_0_seedTab i k := running_eq_table_fast 25 (p_26_2_0_0_0.cutWeight 0) p_26_2_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_26_2_0_0_0_seedLimit_eq : p_26_2_0_0_0.seedLimit = 1697486099 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_26_2_0_0_0.cutWeight 0) p_26_2_0_0_0.history p_26_2_0_0_0_seedTab p_26_2_0_0_0_seedRun]; decide +kernel
private def p_26_2_0_0_0_pointTab (i : ℕ) : Mass := ML128.getD i (fun _ => 0)
private theorem p_26_2_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_2_0_0_0.cutWeight 2) i k = p_26_2_0_0_0_pointTab i k := running_eq_table_fast 25 (p_26_2_0_0_0.cutWeight 2) p_26_2_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_26_2_0_0_0_pointLimit_eq : p_26_2_0_0_0.pointLimit = 1177492498344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_26_2_0_0_0.cutWeight 2) (fun _ => p_26_2_0_0_0.initialMass) p_26_2_0_0_0_pointTab p_26_2_0_0_0_pointRun]; decide +kernel
theorem p_26_2_0_0_0_valid : p_26_2_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_26_2_0_0_0 W5 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_26_2_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_26_2_0_0_0
section Prof_p_27_0_0_0_0
def p_27_0_0_0_0 : Profile := ⟨HS43, ML97, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_27_0_0_0_0_seedTab (i : ℕ) : Mass := ML98.getD i (fun _ => 0)
private theorem p_27_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_0_0_0_0.cutWeight 0) i k = p_27_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_0_0_0_0.cutWeight 0) p_27_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_0_0_0_0_seedLimit_eq : p_27_0_0_0_0.seedLimit = 1784246401 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_0_0_0_0.cutWeight 0) p_27_0_0_0_0.history p_27_0_0_0_0_seedTab p_27_0_0_0_0_seedRun]; decide +kernel
private def p_27_0_0_0_0_pointTab (i : ℕ) : Mass := ML99.getD i (fun _ => 0)
private theorem p_27_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_0_0_0_0.cutWeight 2) i k = p_27_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_0_0_0_0.cutWeight 2) p_27_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_0_0_0_0_pointLimit_eq : p_27_0_0_0_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_0_0_0_0.cutWeight 2) (fun _ => p_27_0_0_0_0.initialMass) p_27_0_0_0_0_pointTab p_27_0_0_0_0_pointRun]; decide +kernel
theorem p_27_0_0_0_0_valid : p_27_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_0_0_0_0 W5 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_0_0_0_0
section Prof_p_27_10_10_0_0
def p_27_10_10_0_0 : Profile := ⟨HS228, ML478, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_27_10_10_0_0_seedTab (i : ℕ) : Mass := ML230.getD i (fun _ => 0)
private theorem p_27_10_10_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_10_10_0_0.cutWeight 0) i k = p_27_10_10_0_0_seedTab i k := running_eq_table_fast 25 (p_27_10_10_0_0.cutWeight 0) p_27_10_10_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_10_10_0_0_seedLimit_eq : p_27_10_10_0_0.seedLimit = 1504540514 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_10_10_0_0.cutWeight 0) p_27_10_10_0_0.history p_27_10_10_0_0_seedTab p_27_10_10_0_0_seedRun]; decide +kernel
private def p_27_10_10_0_0_pointTab (i : ℕ) : Mass := ML231.getD i (fun _ => 0)
private theorem p_27_10_10_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_10_10_0_0.cutWeight 2) i k = p_27_10_10_0_0_pointTab i k := running_eq_table_fast 25 (p_27_10_10_0_0.cutWeight 2) p_27_10_10_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_10_10_0_0_pointLimit_eq : p_27_10_10_0_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_10_10_0_0.cutWeight 2) (fun _ => p_27_10_10_0_0.initialMass) p_27_10_10_0_0_pointTab p_27_10_10_0_0_pointRun]; decide +kernel
theorem p_27_10_10_0_0_valid : p_27_10_10_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_10_10_0_0 W22 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_10_10_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_10_10_0_0
section Prof_p_27_10_8_0_0
def p_27_10_8_0_0 : Profile := ⟨HS44, ML100, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_27_10_8_0_0_seedTab (i : ℕ) : Mass := ML101.getD i (fun _ => 0)
private theorem p_27_10_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_10_8_0_0.cutWeight 0) i k = p_27_10_8_0_0_seedTab i k := running_eq_table_fast 25 (p_27_10_8_0_0.cutWeight 0) p_27_10_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_10_8_0_0_seedLimit_eq : p_27_10_8_0_0.seedLimit = 1626865008 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_10_8_0_0.cutWeight 0) p_27_10_8_0_0.history p_27_10_8_0_0_seedTab p_27_10_8_0_0_seedRun]; decide +kernel
private def p_27_10_8_0_0_pointTab (i : ℕ) : Mass := ML102.getD i (fun _ => 0)
private theorem p_27_10_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_10_8_0_0.cutWeight 2) i k = p_27_10_8_0_0_pointTab i k := running_eq_table_fast 25 (p_27_10_8_0_0.cutWeight 2) p_27_10_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_10_8_0_0_pointLimit_eq : p_27_10_8_0_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_10_8_0_0.cutWeight 2) (fun _ => p_27_10_8_0_0.initialMass) p_27_10_8_0_0_pointTab p_27_10_8_0_0_pointRun]; decide +kernel
theorem p_27_10_8_0_0_valid : p_27_10_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_10_8_0_0 W22 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_10_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_10_8_0_0
section Prof_p_27_11_8_0_0
def p_27_11_8_0_0 : Profile := ⟨HS229, ML479, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def p_27_11_8_0_0_seedTab (i : ℕ) : Mass := ML101.getD i (fun _ => 0)
private theorem p_27_11_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_11_8_0_0.cutWeight 0) i k = p_27_11_8_0_0_seedTab i k := running_eq_table_fast 25 (p_27_11_8_0_0.cutWeight 0) p_27_11_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_11_8_0_0_seedLimit_eq : p_27_11_8_0_0.seedLimit = 1605587448 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_11_8_0_0.cutWeight 0) p_27_11_8_0_0.history p_27_11_8_0_0_seedTab p_27_11_8_0_0_seedRun]; decide +kernel
private def p_27_11_8_0_0_pointTab (i : ℕ) : Mass := ML102.getD i (fun _ => 0)
private theorem p_27_11_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_11_8_0_0.cutWeight 2) i k = p_27_11_8_0_0_pointTab i k := running_eq_table_fast 25 (p_27_11_8_0_0.cutWeight 2) p_27_11_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_11_8_0_0_pointLimit_eq : p_27_11_8_0_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_11_8_0_0.cutWeight 2) (fun _ => p_27_11_8_0_0.initialMass) p_27_11_8_0_0_pointTab p_27_11_8_0_0_pointRun]; decide +kernel
theorem p_27_11_8_0_0_valid : p_27_11_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_11_8_0_0 W22 (by decide +kernel)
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

private def quote90 (z x y q t a b c d f n : Nat) (v w : List (Nat × Nat)) : Ticket :=
  ⟨z,x,y,q,t,a,b,c,d,f,n,v.map Prod.fst,v.map Prod.snd,w.map Prod.fst,w.map Prod.snd⟩
private def vx0:Vec:=![0,0,0,0]
private def vx1:Vec:=![5000000000000,1490000000000,0,0]
private def vx2:Vec:=![2094334906201,131217734240,15954822144,562667710]
private def vx3:Vec:=![935473581459,110172410125,694643326,393372705]
private def vx4:Vec:=![2094334839955,131217734240,15954821628,562667710]
private def vx5:Vec:=![22461283544191,0,0,0]
private def vx6:Vec:=![836164218609,35795298679,5868959543,103824693]
private def vx7:Vec:=![945677330624,109439184760,769608959,386030275]
private def vx8:Vec:=![2094334839955,131217734240,15954821643,562667710]
private def vx9:Vec:=![23136688578751,0,0,0]
private def vx10:Vec:=![805804793801,56824507411,12098327938,288942867]
private def vx11:Vec:=![836164218609,35506415989,5873841432,101452476]
private def vx12:Vec:=![22856032845581,0,0,0]
private def vx13:Vec:=![643487892871,80859221157,694637776,393372705]
private def vx14:Vec:=![2094334906201,131217734240,16578822074,562667710]
private def vx15:Vec:=![22909134300221,0,0,0]
private def vx16:Vec:=![442130108072,67124425878,253948307,441017534]
private def vx17:Vec:=![836164218609,35806620218,5866155715,104051359]
private def vx18:Vec:=![2094334906201,131217741005,15954822144,562668070]
private def vx19:Vec:=![2094334839955,131217734240,15954821643,562669139]
private def vx20:Vec:=![2094334906201,131217734240,15954821796,562667710]
private def vx21:Vec:=![1614577609278,113673988162,15573434266,562668575]
private def vx22:Vec:=![2094334839955,131217734240,15954821628,562669138]
private def vx23:Vec:=![0,0,26496805037,0]
private def vx24:Vec:=![2094334906201,131217755435,15954821628,562667710]
private def vx25:Vec:=![0,133158241648,0,0]
private def vx26:Vec:=![2094334839955,131217734240,15954821628,562669139]
private def vx27:Vec:=![2094334906201,131217734240,15954821795,562667710]
private def vx28:Vec:=![2094334906200,131217741005,15954821628,562667755]
private def vx29:Vec:=![1614577599855,113673927485,15573434331,562667710]
private def rt0:Nat×Nat:=(170456489,1530393)
private def rt1:Nat×Nat:=(202924386,1261313)
private def rt2:Nat×Nat:=(146945252,1799051)
private def rt3:Nat×Nat:=(250671290,991514)
private def rt4:Nat×Nat:=(86442744,3161050)
private def rt5:Nat×Nat:=(129133709,2067441)
private def rt6:Nat×Nat:=(115173309,2335649)
private def rt7:Nat×Nat:=(105315254,2570844)
private def rt8:Nat×Nat:=(101301026,2680186)
private def rt9:Nat×Nat:=(120100814,2240982)
private def rt10:Nat×Nat:=(103936890,2603729)
private def rt11:Nat×Nat:=(94204032,2888837)
private def rt12:Nat×Nat:=(113434046,2377145)
private def rt13:Nat×Nat:=(327800896,720331)
private def rt14:Nat×Nat:=(94698056,2871715)
private def rt15:Nat×Nat:=(88734308,3078401)
private def rt16:Nat×Nat:=(108294469,2499766)
private def rt17:Nat×Nat:=(52610033,5281656)
private def rt18:Nat×Nat:=(138307928,1929201)
private def rt19:Nat×Nat:=(101309885,2679929)
private def rt20:Nat×Nat:=(105776182,2559847)
private def rt21:Nat×Nat:=(80009040,3426238)
private def rt22:Nat×Nat:=(117258672,2295585)
private def rt23:Nat×Nat:=(108498910,2494888)
private def rt24:Nat×Nat:=(105285504,2571554)
private def rt25:Nat×Nat:=(139046737,1918068)
private def rt26:Nat×Nat:=(86967603,3139630)
private def rt27:Nat×Nat:=(161159753,1636625)
private def rt28:Nat×Nat:=(66755472,4136398)
private def rt29:Nat×Nat:=(71870486,3833229)
private def rt30:Nat×Nat:=(94597081,2875215)
private def rt31:Nat×Nat:=(111047341,2434087)
private def rt32:Nat×Nat:=(194497841,1331149)
private def rt33:Nat×Nat:=(134135214,1992077)
private def rt34:Nat×Nat:=(119866620,2245481)
private def rt35:Nat×Nat:=(113548435,2374416)
private def rt36:Nat×Nat:=(138424631,1927442)
private def rt37:Nat×Nat:=(122925039,2186722)
private def rt38:Nat×Nat:=(103762544,2608786)
private def rt39:Nat×Nat:=(50134267,5549324)
private def rt40:Nat×Nat:=(153464873,1724553)
private def rt41:Nat×Nat:=(114894878,2342292)
private def rt42:Nat×Nat:=(109536363,2470136)
private def rt43:Nat×Nat:=(147564445,1791976)
private def rt44:Nat×Nat:=(105176274,2574160)
private def rt45:Nat×Nat:=(103829844,2606834)
private def rt46:Nat×Nat:=(113092662,2385290)
private def rt47:Nat×Nat:=(127250782,2103616)
private def rt48:Nat×Nat:=(53031188,5240407)
private def rt49:Nat×Nat:=(72291641,3810224)
private def rt50:Nat×Nat:=(94010764,2895535)
private def rt51:Nat×Nat:=(96525742,2818701)
private def rt52:Nat×Nat:=(132073982,2023136)
private def rt53:Nat×Nat:=(112971090,2388190)
private def rt54:Nat×Nat:=(137710599,1938202)
private def rt55:Nat×Nat:=(124321923,2159885)
private def rt56:Nat×Nat:=(109546285,2469900)
private def rt57:Nat×Nat:=(87721652,3113497)
private def rt58:Nat×Nat:=(135195695,1976097)
private def rt59:Nat×Nat:=(139041993,1918140)
private def rt60:Nat×Nat:=(123956992,2166896)
private def rt61:Nat×Nat:=(206069991,1243538)
private def rt62:Nat×Nat:=(64221906,4305117)
private def rt63:Nat×Nat:=(134598454,1985096)
private def rt64:Nat×Nat:=(153905019,1719523)
private def rt65:Nat×Nat:=(105783082,2559683)
private def rt66:Nat×Nat:=(121917924,2206071)
private def rt67:Nat×Nat:=(134744782,1982891)
private def rt68:Nat×Nat:=(90499944,3017210)
private def rt69:Nat×Nat:=(82644763,3316045)
private def rt70:Nat×Nat:=(82911220,3305171)
private def rt71:Nat×Nat:=(82272379,3331242)
private def rt72:Nat×Nat:=(79052565,3471637)
private def rt73:Nat×Nat:=(93957286,2897388)
private def rt74:Nat×Nat:=(105045112,2577289)
private def rt75:Nat×Nat:=(117957755,2282154)
private def rt76:Nat×Nat:=(121992737,2204634)
private def rt77:Nat×Nat:=(64632574,4276188)
private def rt78:Nat×Nat:=(167462783,1564601)
private def rt79:Nat×Nat:=(94169884,2890020)
private def rt80:Nat×Nat:=(75540385,3638343)
private def rt81:Nat×Nat:=(142330730,1868584)
private def rt82:Nat×Nat:=(143119346,1856701)
private def rt83:Nat×Nat:=(90120330,3030366)
private def rt84:Nat×Nat:=(99365923,2736317)
private def rt85:Nat×Nat:=(94461010,2879931)
private def rt86:Nat×Nat:=(129704208,2058844)
private def rt87:Nat×Nat:=(136775965,1952285)
private def rt88:Nat×Nat:=(110342910,2450894)
private def rt89:Nat×Nat:=(117258695,2295585)
private def rt90:Nat×Nat:=(99965821,2718916)
private def rt91:Nat×Nat:=(165037024,1592320)
private def rt92:Nat×Nat:=(99221362,2740510)
private def rt93:Nat×Nat:=(116494680,2310263)
private def rt94:Nat×Nat:=(141832325,1876094)
private def rt95:Nat×Nat:=(124337544,2159585)
private def rt96:Nat×Nat:=(135206890,1975928)
private def rt97:Nat×Nat:=(139157801,1916395)
private def rt98:Nat×Nat:=(109551984,2469764)
private def rt99:Nat×Nat:=(142889724,1860161)
private def rt100:Nat×Nat:=(143501773,1850938)
private def rt101:Nat×Nat:=(131043831,2038658)
private def rt102:Nat×Nat:=(117665077,2287777)
private def rt103:Nat×Nat:=(117655155,2287968)
private def rt104:Nat×Nat:=(134714647,1983346)
private def rt105:Nat×Nat:=(115343122,2332387)
private def rt106:Nat×Nat:=(135856678,1966137)
private def rt107:Nat×Nat:=(197044134,1310046)
private def rt108:Nat×Nat:=(75789804,3626504)
private def rt109:Nat×Nat:=(89391685,3055619)
private def rt110:Nat×Nat:=(90926529,3002425)
private def rt111:Nat×Nat:=(86172450,3172080)
private def rt112:Nat×Nat:=(85614433,3194853)
private def rt113:Nat×Nat:=(83100497,3297447)
private def rt114:Nat×Nat:=(90532946,3016066)
private def rt115:Nat×Nat:=(139034427,1918254)
private def rt116:Nat×Nat:=(97273095,2797022)
private def rt117:Nat×Nat:=(99787078,2724101)
private def rt118:Nat×Nat:=(114188708,2359140)
private def rt119:Nat×Nat:=(148688891,1779127)
private def rt120:Nat×Nat:=(182137383,1433587)
private def rt121:Nat×Nat:=(94300793,2885483)
private def rt122:Nat×Nat:=(109617191,2468208)
private def rt123:Nat×Nat:=(121218989,2219499)
private def rt124:Nat×Nat:=(109606772,2468456)
private def rt125:Nat×Nat:=(96885000,2808280)
private def rt126:Nat×Nat:=(132755461,2012867)
private def rt127:Nat×Nat:=(140449490,1896931)
private def rt128:Nat×Nat:=(142133963,1871549)
private def rt129:Nat×Nat:=(142984731,1858729)
private def rt130:Nat×Nat:=(131725357,2028389)
private def rt131:Nat×Nat:=(119873519,2245348)
private def rt132:Nat×Nat:=(109630966,2467879)
private def rt133:Nat×Nat:=(109565486,2469441)
private def rt134:Nat×Nat:=(134187230,1991293)
private def rt135:Nat×Nat:=(137372545,1943296)
private def rt136:Nat×Nat:=(66703463,4139637)
private def rt137:Nat×Nat:=(134636701,1984520)
private def rt138:Nat×Nat:=(138659566,1923902)
private def rt139:Nat×Nat:=(119544563,2251668)
private def rt140:Nat×Nat:=(136267370,1959949)
private def rt141:Nat×Nat:=(139775163,1907092)
private def rt142:Nat×Nat:=(91009327,2999556)
private def rt143:Nat×Nat:=(129673831,2059302)
private def rt144:Nat×Nat:=(135835896,1966450)
private def rt145:Nat×Nat:=(102688828,2639931)
private def rt146:Nat×Nat:=(121148047,2220862)
private def rt147:Nat×Nat:=(142468393,1866510)
private def rt148:Nat×Nat:=(68189973,4047054)
private def rt149:Nat×Nat:=(133294971,2004738)
private def rt150:Nat×Nat:=(137849792,1936104)
private def rt151:Nat×Nat:=(63392303,4363558)
private def rt152:Nat×Nat:=(115366711,2331934)
private def rt153:Nat×Nat:=(168577463,1551864)
private def rt154:Nat×Nat:=(71084543,3876159)
private def rt155:Nat×Nat:=(116569051,2308834)
private def rt156:Nat×Nat:=(100714904,2697188)
private def rt157:Nat×Nat:=(92728057,2939990)
private def rt158:Nat×Nat:=(168147740,1556775)
private def rt159:Nat×Nat:=(183148456,1425207)
private def rt160:Nat×Nat:=(100386976,2706700)
private def rt161:Nat×Nat:=(92122551,2960975)
private def rt162:Nat×Nat:=(96538844,2818321)
private def rt163:Nat×Nat:=(92108795,2961452)
private def rt164:Nat×Nat:=(96560494,2817693)
private def rt165:Nat×Nat:=(143213526,1855282)
private def rt166:Nat×Nat:=(117182088,2297056)
private def rt167:Nat×Nat:=(170505116,1529990)
private def rt168:Nat×Nat:=(156319077,1691938)
private def rt169:Nat×Nat:=(127263974,2103362)
private def rt170:Nat×Nat:=(107502231,2518667)
private def rt171:Nat×Nat:=(91526218,2981642)
private def rt172:Nat×Nat:=(96115568,2830598)
private def rt173:Nat×Nat:=(90445275,3019104)
private def rt174:Nat×Nat:=(90945546,3001766)
private def rt175:Nat×Nat:=(134697339,1983606)
private def rt176:Nat×Nat:=(122914034,2186934)
private def rt177:Nat×Nat:=(105635182,2563211)
private def rt178:Nat×Nat:=(124895634,2148863)
private def rt179:Nat×Nat:=(109613929,2468286)
private def rt180:Nat×Nat:=(100098270,2715074)
private def rt181:Nat×Nat:=(146614757,1804031)
private def rt182:Nat×Nat:=(190911922,1360867)
private def rt183:Nat×Nat:=(126604389,2116034)
private def rt184:Nat×Nat:=(122908158,2187047)
private def rt185:Nat×Nat:=(126315884,2121577)
private def rt186:Nat×Nat:=(143961399,1844013)
private def rt187:Nat×Nat:=(144234943,1839891)
private def rt188:Nat×Nat:=(131316644,2034548)
private def rt189:Nat×Nat:=(116773283,2304910)
private def rt190:Nat×Nat:=(116765234,2305065)
private def rt191:Nat×Nat:=(106925859,2532418)
private def rt192:Nat×Nat:=(107575433,2516920)
private def rt193:Nat×Nat:=(109606504,2468463)
private def rt194:Nat×Nat:=(107988107,2507075)
private def rt195:Nat×Nat:=(97937093,2777762)
private def rt196:Nat×Nat:=(157307355,1680645)
private def rt197:Nat×Nat:=(120730686,2228880)
private def rt198:Nat×Nat:=(110410407,2449283)
private def rt199:Nat×Nat:=(200742747,1279394)
private def rt200:Nat×Nat:=(122205758,2200541)
private def rt201:Nat×Nat:=(127246522,2103698)
private def rt202:Nat×Nat:=(109028623,2482250)
private def rt203:Nat×Nat:=(100945409,2690502)
private def rt204:Nat×Nat:=(102898363,2633853)
private def rt205:Nat×Nat:=(182186695,1433178)
private def rt206:Nat×Nat:=(136305013,1959381)
private def rt207:Nat×Nat:=(107693298,2514108)
private def rt208:Nat×Nat:=(124754056,2151583)
private def rt209:Nat×Nat:=(130775883,2042696)
private def rt210:Nat×Nat:=(136589848,1955089)
private def rt211:Nat×Nat:=(133114545,2007456)
private def rt212:Nat×Nat:=(137726357,1937964)
private def rt213:Nat×Nat:=(155601622,1700136)
private def rt214:Nat×Nat:=(109610463,2468368)
private def rt215:Nat×Nat:=(113229777,2382018)
private def rt216:Nat×Nat:=(111832397,2415357)
private def rt217:Nat×Nat:=(119671797,2249224)
private def rt218:Nat×Nat:=(124331845,2159695)
private def rt219:Nat×Nat:=(124705330,2152519)
private def rt220:Nat×Nat:=(117954718,2282212)
private def rt221:Nat×Nat:=(117888101,2283492)
private def rt222:Nat×Nat:=(91770228,2973185)
private def rt223:Nat×Nat:=(100066168,2716005)
private def rt224:Nat×Nat:=(97783591,2782215)
private def rt225:Nat×Nat:=(122356976,2197636)
private def rt226:Nat×Nat:=(109331436,2475025)
private def rt227:Nat×Nat:=(106236730,2548859)
private def rt228:Nat×Nat:=(86669388,3151800)
private def rt229:Nat×Nat:=(89290921,3059111)
private def rt230:Nat×Nat:=(85595598,3195622)
private def rt231:Nat×Nat:=(101430935,2676418)
private def rt232:Nat×Nat:=(108668857,2490833)
private def rt233:Nat×Nat:=(96323747,2824560)
private def rt234:Nat×Nat:=(92151540,2959970)
private def rt235:Nat×Nat:=(227572678,1122035)
private def rt236:Nat×Nat:=(249729191,996837)
private def rt237:Nat×Nat:=(234892263,1080675)
private def rt238:Nat×Nat:=(97175202,2799862)
private def rt239:Nat×Nat:=(128588155,2077922)
private def rt240:Nat×Nat:=(93066219,2928270)
private def rt241:Nat×Nat:=(97705948,2784467)
private def rt242:Nat×Nat:=(80134167,3420299)
private def rt243:Nat×Nat:=(68342922,4037528)
private def rt244:Nat×Nat:=(104211675,2597173)
private def rt245:Nat×Nat:=(102259176,2652394)
private def rt246:Nat×Nat:=(89395644,3055481)
private def rt247:Nat×Nat:=(98097403,2773112)
private def rt248:Nat×Nat:=(98599991,2758534)
private def rt249:Nat×Nat:=(128282290,2083798)
private def rt250:Nat×Nat:=(94591962,2875392)
private def rt251:Nat×Nat:=(248675046,1002794)
private def rt252:Nat×Nat:=(82017762,3341633)
private def rt253:Nat×Nat:=(152026979,1740983)
private def rt254:Nat×Nat:=(96199034,2828177)
private def rt255:Nat×Nat:=(112236451,2405717)
private def rt256:Nat×Nat:=(92421692,2950607)
private def rt257:Nat×Nat:=(92292356,2955090)
private def rt258:Nat×Nat:=(96427250,2821557)
private def rt259:Nat×Nat:=(118687504,2268134)
private def rt260:Nat×Nat:=(92118244,2961124)
private def rt261:Nat×Nat:=(134681069,1983851)
private def rt262:Nat×Nat:=(138798069,1921815)
private def rt263:Nat×Nat:=(135207529,1975919)
private def rt264:Nat×Nat:=(137876067,1935708)
private def rt265:Nat×Nat:=(140983877,1888879)
private def rt266:Nat×Nat:=(96545623,2818124)
private def rt267:Nat×Nat:=(197818024,1303632)
private def rt268:Nat×Nat:=(67426639,4094596)
private def rt269:Nat×Nat:=(82596376,3318020)
private def rt270:Nat×Nat:=(92280137,2955513)
private def rt271:Nat×Nat:=(96443360,2821090)
private def rt272:Nat×Nat:=(247008273,1012212)
private def rt273:Nat×Nat:=(127114773,2106229)
private def rt274:Nat×Nat:=(142115488,1871827)
private def rt275:Nat×Nat:=(92243270,2956791)
private def rt276:Nat×Nat:=(159584997,1654619)
private def rt277:Nat×Nat:=(96471081,2820286)
private def rt278:Nat×Nat:=(92229288,2957276)
private def rt279:Nat×Nat:=(96493106,2819647)
private def rt280:Nat×Nat:=(73064618,3768002)
private def rt281:Nat×Nat:=(120107703,2240849)
private def rt282:Nat×Nat:=(90867084,3004486)
private def rt283:Nat×Nat:=(92619104,2943766)
private def rt284:Nat×Nat:=(98097275,2773116)
private def rt285:Nat×Nat:=(134677415,1983907)
private def rt286:Nat×Nat:=(93732162,2905190)
private def rt287:Nat×Nat:=(98674237,2756380)
private def rt288:Nat×Nat:=(119354663,2255317)
private def rt289:Nat×Nat:=(78265570,3508992)
private def rt290:Nat×Nat:=(68051531,4055676)
private def rt291:Nat×Nat:=(89409480,3055002)
private def rt292:Nat×Nat:=(97175204,2799862)
private def rt293:Nat×Nat:=(131827054,2026857)
private def rt294:Nat×Nat:=(97704616,2784506)
private def rt295:Nat×Nat:=(141887982,1875256)
private def rt296:Nat×Nat:=(201318939,1274618)
private def rt297:Nat×Nat:=(247075148,1011834)
private def rt298:Nat×Nat:=(193832839,1336660)
private def rt299:Nat×Nat:=(129221867,2066112)
private def rt300:Nat×Nat:=(48790017,5709005)
private def rt301:Nat×Nat:=(193859295,1336441)
private def rt302:Nat×Nat:=(126804478,2112190)
private def rt303:Nat×Nat:=(46443320,6003833)
private def rt304:Nat×Nat:=(59295830,4673478)
private def rt305:Nat×Nat:=(128948447,2071000)
private def rt306:Nat×Nat:=(135339636,1973928)
private def rt307:Nat×Nat:=(138524951,1925931)
private def rt308:Nat×Nat:=(46389480,6010830)
private def rt309:Nat×Nat:=(141724513,1877719)
private def rt310:Nat×Nat:=(142704612,1862950)
private def rt311:Nat×Nat:=(60157421,4605319)
private def rt312:Nat×Nat:=(145902729,1814760)
private def rt313:Nat×Nat:=(104269056,2595804)
private def rt314:Nat×Nat:=(146029534,1812849)
private def rt315:Nat×Nat:=(145001048,1828347)
private def rt316:Nat×Nat:=(143481641,1851242)
private def rt317:Nat×Nat:=(166454024,1576128)
private def rt318:Nat×Nat:=(118038752,2280598)
private def rt319:Nat×Nat:=(74063528,3713439)
private def rt320:Nat×Nat:=(235156933,1079179)
private def rt321:Nat×Nat:=(100448938,2704902)
private def rt322:Nat×Nat:=(172648419,1512227)
private def rt323:Nat×Nat:=(122431429,2196206)
private def rt324:Nat×Nat:=(128653162,2076673)
private def rt325:Nat×Nat:=(135137622,1976972)
private def rt326:Nat×Nat:=(121600226,2212175)
private def rt327:Nat×Nat:=(135097694,1977574)
private def rt328:Nat×Nat:=(139083097,1917520)
private def rt329:Nat×Nat:=(139158238,1916388)
private def rt330:Nat×Nat:=(153913878,1719422)
private def rt331:Nat×Nat:=(104736277,2584657)
private def rt332:Nat×Nat:=(97871963,2779651)
private def rt333:Nat×Nat:=(121987638,2204732)
private def rt334:Nat×Nat:=(110311408,2451645)
private def rt335:Nat×Nat:=(130745507,2043154)
private def rt336:Nat×Nat:=(136569066,1955403)
private def rt337:Nat×Nat:=(123561148,2174501)
private def rt338:Nat×Nat:=(134165591,1991619)
private def rt339:Nat×Nat:=(117327094,2294270)
private def rt340:Nat×Nat:=(101114708,2685591)
private def rt341:Nat×Nat:=(128993249,2070139)
private def rt342:Nat×Nat:=(135370286,1973466)
private def rt343:Nat×Nat:=(65062510,4245901)
private def rt344:Nat×Nat:=(100282157,2709740)
private def rt345:Nat×Nat:=(58841279,4709437)
private def rt346:Nat×Nat:=(96491751,2819687)
private def rt347:Nat×Nat:=(203675349,1257070)
private def rt348:Nat×Nat:=(236321326,1072600)
private def rt349:Nat×Nat:=(215896480,1188013)
private def rt350:Nat×Nat:=(123386159,2177863)
private def rt351:Nat×Nat:=(138596634,1924851)
private def rt352:Nat×Nat:=(143920981,1844622)
private def rt353:Nat×Nat:=(211902416,1210582)
private def rt354:Nat×Nat:=(119154725,2259158)
private def rt355:Nat×Nat:=(112718102,2394226)
private def rt356:Nat×Nat:=(116157666,2316738)
private def rt357:Nat×Nat:=(121783736,2208649)
private def rt358:Nat×Nat:=(163997119,1604203)
private def rt359:Nat×Nat:=(112707388,2394481)
private def rt360:Nat×Nat:=(116174527,2316414)
private def rt361:Nat×Nat:=(139989369,1903864)
private def rt362:Nat×Nat:=(198060713,1301621)
private def rt363:Nat×Nat:=(106019928,2554032)
private def rt364:Nat×Nat:=(109267541,2476550)
private def rt365:Nat×Nat:=(109634004,2467807)
private def rt366:Nat×Nat:=(111125950,2432212)
private def rt367:Nat×Nat:=(120714714,2229187)
private def rt368:Nat×Nat:=(110144880,2455618)
private def rt369:Nat×Nat:=(111252672,2429188)
private def rt370:Nat×Nat:=(111971096,2412048)
private def rt371:Nat×Nat:=(102315042,2650773)
private def rt372:Nat×Nat:=(100180803,2712680)
private def rt373:Nat×Nat:=(103456907,2617652)
private def rt374:Nat×Nat:=(104265264,2595895)
private def rt375:Nat×Nat:=(104098334,2599878)
private def rt376:Nat×Nat:=(104320740,2594571)
private def rt377:Nat×Nat:=(106673119,2538448)
private def rt378:Nat×Nat:=(116351851,2313007)
private def rt379:Nat×Nat:=(105043519,2577327)
private def rt380:Nat×Nat:=(107211150,2525611)
private def rt381:Nat×Nat:=(106319712,2546880)
private def rt382:Nat×Nat:=(103991388,2602429)
private def rt383:Nat×Nat:=(106806364,2535269)
private def rt384:Nat×Nat:=(159307787,1657787)
private def rt385:Nat×Nat:=(105955392,2555572)
private def rt386:Nat×Nat:=(134439934,1987485)
private def rt387:Nat×Nat:=(109203005,2478090)
private def rt388:Nat×Nat:=(109569468,2469346)
private def rt389:Nat×Nat:=(113321325,2379834)
private def rt390:Nat×Nat:=(123346830,2178619)
private def rt391:Nat×Nat:=(110571082,2445450)
private def rt392:Nat×Nat:=(112641902,2396044)
private def rt393:Nat×Nat:=(109087215,2480852)
private def rt394:Nat×Nat:=(110343858,2450871)
private def rt395:Nat×Nat:=(246029110,1017745)
private def rt396:Nat×Nat:=(118520371,2271345)
private def rt397:Nat×Nat:=(119060689,2260964)
private def rt398:Nat×Nat:=(120593829,2231510)
private def rt399:Nat×Nat:=(132809729,2012049)
private def rt400:Nat×Nat:=(119357619,2255260)
private def rt401:Nat×Nat:=(120737653,2228747)
private def rt402:Nat×Nat:=(118311069,2275366)
private def rt403:Nat×Nat:=(118526627,2271225)
private def rt404:Nat×Nat:=(119060937,2260960)
private def rt405:Nat×Nat:=(122609337,2192788)
private def rt406:Nat×Nat:=(136016916,1963723)
private def rt407:Nat×Nat:=(119958321,2243719)
private def rt408:Nat×Nat:=(124638964,2153794)
private def rt409:Nat×Nat:=(118968385,2262738)
private def rt410:Nat×Nat:=(67405038,4095941)
private def rt411:Nat×Nat:=(136871022,1950853)
private def rt412:Nat×Nat:=(134267860,1990078)
private def rt413:Nat×Nat:=(135122309,1977203)
private def rt414:Nat×Nat:=(137592614,1939979)
private def rt415:Nat×Nat:=(135883716,1965730)
private def rt416:Nat×Nat:=(218208617,1174948)
private def rt417:Nat×Nat:=(89796502,3041589)
private def rt418:Nat×Nat:=(92069523,2962813)
private def rt419:Nat×Nat:=(102382101,2648828)
private def rt420:Nat×Nat:=(90907269,3003093)
private def rt421:Nat×Nat:=(92213289,2957830)
private def rt422:Nat×Nat:=(89786705,3041928)
private def rt423:Nat×Nat:=(94095192,2892609)
private def rt424:Nat×Nat:=(81940271,3344796)
private def rt425:Nat×Nat:=(89796872,3041576)
private def rt426:Nat×Nat:=(94352248,2883700)
private def rt427:Nat×Nat:=(89920770,3037282)
private def rt428:Nat×Nat:=(94366810,2883195)
private def rt429:Nat×Nat:=(70274059,3920430)
private def rt430:Nat×Nat:=(75704101,3630572)
private def rt431:Nat×Nat:=(73569862,3740404)
private def rt432:Nat×Nat:=(76924959,3572624)
private def rt433:Nat×Nat:=(77859333,3528274)
private def rt434:Nat×Nat:=(77732022,3534317)
private def rt435:Nat×Nat:=(77566386,3542179)
private def rt436:Nat×Nat:=(80226126,3415934)
private def rt437:Nat×Nat:=(78929746,3477467)
private def rt438:Nat×Nat:=(81127232,3377976)
private def rt439:Nat×Nat:=(89052324,3067380)
private def rt440:Nat×Nat:=(78265387,3509000)
private def rt441:Nat×Nat:=(79124857,3468206)
private def rt442:Nat×Nat:=(80007994,3426287)
private def rt443:Nat×Nat:=(77575943,3541725)
private def rt444:Nat×Nat:=(78910162,3478396)
private def rt445:Nat×Nat:=(85178134,3212659)
private def rt446:Nat×Nat:=(83021078,3300688)
private def rt447:Nat×Nat:=(88425747,3089095)
private def rt448:Nat×Nat:=(88792210,3076395)
private def rt449:Nat×Nat:=(92522633,2947109)
private def rt450:Nat×Nat:=(102642177,2641284)
private def rt451:Nat×Nat:=(89797885,3041541)
private def rt452:Nat×Nat:=(91907086,2968442)
private def rt453:Nat×Nat:=(88317818,3092836)
private def rt454:Nat×Nat:=(89566600,3049557)
private def rt455:Nat×Nat:=(134144649,1991934)
private def rt456:Nat×Nat:=(138322937,1928975)
private def rt457:Nat×Nat:=(125965317,2128312)
private def rt458:Nat×Nat:=(136268009,1959939)
private def rt459:Nat×Nat:=(138936547,1919729)
private def rt460:Nat×Nat:=(141601239,1879576)
private def rt461:Nat×Nat:=(182215017,1432943)
private def rt462:Nat×Nat:=(108794361,2487839)
private def rt463:Nat×Nat:=(126110774,2125518)
private def rt464:Nat×Nat:=(130626597,2044945)
private def rt465:Nat×Nat:=(143023825,1858140)
private def rt466:Nat×Nat:=(129309216,2064796)
private def rt467:Nat×Nat:=(95349190,2852828)
private def rt468:Nat×Nat:=(106587934,2540480)
private def rt469:Nat×Nat:=(194968682,1327247)
private def rt470:Nat×Nat:=(129979095,2054702)
private def rt471:Nat×Nat:=(114654665,2348023)
private def rt472:Nat×Nat:=(57685897,4807159)
private def rt473:Nat×Nat:=(202076168,1268343)
private def rt474:Nat×Nat:=(131449042,2032553)
private def rt475:Nat×Nat:=(104597066,2587979)
private def rt476:Nat×Nat:=(152391071,1736823)
private def rt477:Nat×Nat:=(189646486,1371355)
private def rt478:Nat×Nat:=(128553657,2078585)
private def rt479:Nat×Nat:=(67717369,4076489)
private def rt480:Nat×Nat:=(142303840,1868989)
private def rt481:Nat×Nat:=(88177025,3097715)
private def rt482:Nat×Nat:=(144598413,1834414)
private def rt483:Nat×Nat:=(114960445,2340728)
private def rt484:Nat×Nat:=(122916713,2186882)
private def rt485:Nat×Nat:=(123938402,2167253)
private def rt486:Nat×Nat:=(122829990,2188548)
private def rt487:Nat×Nat:=(115561720,2328187)
private def rt488:Nat×Nat:=(163211423,1613181)
private def rt489:Nat×Nat:=(182471876,1430815)
private def rt490:Nat×Nat:=(120873641,2226134)
private def rt491:Nat×Nat:=(100324155,2708522)
private def rt492:Nat×Nat:=(165043923,1592241)
private def rt493:Nat×Nat:=(80404011,3407490)
private def rt494:Nat×Nat:=(94992052,2863188)
private def rt495:Nat×Nat:=(110145012,2455615)
private def rt496:Nat×Nat:=(111651473,2419674)
private def rt497:Nat×Nat:=(117288031,2295021)
private def rt498:Nat×Nat:=(202624363,1263800)
private def rt499:Nat×Nat:=(99953256,2719280)
private def rt500:Nat×Nat:=(100567546,2701462)
private def rt501:Nat×Nat:=(93230347,2922582)
private def rt502:Nat×Nat:=(90435654,3019438)
private def rt503:Nat×Nat:=(97437971,2792240)
private def rt504:Nat×Nat:=(97912762,2778468)
private def rt505:Nat×Nat:=(99845735,2722399)
private def rt506:Nat×Nat:=(112268988,2404941)
private def rt507:Nat×Nat:=(98574657,2759269)
private def rt508:Nat×Nat:=(100009917,2717637)
private def rt509:Nat×Nat:=(102320798,2650606)
private def rt510:Nat×Nat:=(73533394,3742396)
private def rt511:Nat×Nat:=(88555155,3084610)
private def rt512:Nat×Nat:=(88658038,3081045)
private def rt513:Nat×Nat:=(97197520,2799215)
private def rt514:Nat×Nat:=(104306788,2594904)
private def rt515:Nat×Nat:=(104721276,2585015)
private def rt516:Nat×Nat:=(105018382,2577927)
private def rt517:Nat×Nat:=(113314322,2380001)
private def rt518:Nat×Nat:=(162773832,1618181)
private def rt519:Nat×Nat:=(120025119,2242436)
private def rt520:Nat×Nat:=(110136041,2455829)
private def rt521:Nat×Nat:=(117980720,2281713)
private def rt522:Nat×Nat:=(104639100,2586976)
private def rt523:Nat×Nat:=(112935040,2389050)
private def rt524:Nat×Nat:=(109756759,2464878)
private def rt525:Nat×Nat:=(118679244,2268293)
private def rt526:Nat×Nat:=(125737578,2132688)
private def rt527:Nat×Nat:=(138566499,1925305)
private def rt528:Nat×Nat:=(188196215,1383374)
private def rt529:Nat×Nat:=(149683767,1767759)
private def rt530:Nat×Nat:=(186563143,1396908)
private def rt531:Nat×Nat:=(150238941,1761415)
private def rt532:Nat×Nat:=(151042049,1752238)
private def rt533:Nat×Nat:=(207547311,1235191)
private def rt534:Nat×Nat:=(133007748,2009066)
private def rt535:Nat×Nat:=(71088634,3875935)
private def rt536:Nat×Nat:=(116575761,2308705)
private def rt537:Nat×Nat:=(159672578,1653619)
private def rt538:Nat×Nat:=(188663738,1379499)
private def rt539:Nat×Nat:=(201888979,1269894)
private def rt540:Nat×Nat:=(124776268,2151156)
private def rt541:Nat×Nat:=(118509107,2271562)
private def rt542:Nat×Nat:=(123462950,2176388)
private def rt543:Nat×Nat:=(248909318,1001470)
private def rt544:Nat×Nat:=(204379447,1253091)
private def rt545:Nat×Nat:=(113396066,2378051)
private def rt546:Nat×Nat:=(127152528,2105503)
private def rt547:Nat×Nat:=(108597127,2492545)
private def rt548:Nat×Nat:=(110012055,2458787)
private def rt549:Nat×Nat:=(106895670,2533138)
private def rt550:Nat×Nat:=(88304980,3093281)
private def rt551:Nat×Nat:=(84976107,3220903)
private def rt552:Nat×Nat:=(101153269,2684472)
private def rt553:Nat×Nat:=(108086733,2504722)
private def rt554:Nat×Nat:=(95845846,2838422)
private def rt555:Nat×Nat:=(95658998,2843842)
private def rt556:Nat×Nat:=(92591074,2944737)
private def rt557:Nat×Nat:=(91874749,2969563)
private def rt558:Nat×Nat:=(84911832,3223526)
private def rt559:Nat×Nat:=(106443030,2543937)
private def rt560:Nat×Nat:=(84387016,3244944)
private def rt561:Nat×Nat:=(80121078,3420920)
private def rt562:Nat×Nat:=(86681136,3151321)
private def rt563:Nat×Nat:=(86859276,3144051)
private def rt564:Nat×Nat:=(93097985,2927169)
private def rt565:Nat×Nat:=(97063779,2803094)
private def rt566:Nat×Nat:=(88041197,3102423)
private def rt567:Nat×Nat:=(91248895,2991253)
private def rt568:Nat×Nat:=(92391593,2951651)
private def rt569:Nat×Nat:=(87737714,3112941)
private def rt570:Nat×Nat:=(94642930,2873626)
private def rt571:Nat×Nat:=(194626205,1330085)
private def rt572:Nat×Nat:=(96497580,2819517)
private def rt573:Nat×Nat:=(94436893,2880766)
private def rt574:Nat×Nat:=(87642432,3116243)
private def rt575:Nat×Nat:=(94458225,2880027)
private def rt576:Nat×Nat:=(54769952,5070105)
private def rt577:Nat×Nat:=(66109888,4176606)
private def rt578:Nat×Nat:=(66878790,4128717)
private def rt579:Nat×Nat:=(135003124,1978999)
private def rt580:Nat×Nat:=(227649604,1121600)
private def rt581:Nat×Nat:=(90908757,3003041)
private def rt582:Nat×Nat:=(91215251,2992419)
private def rt583:Nat×Nat:=(115098436,2337435)
private def rt584:Nat×Nat:=(90233038,3026460)
private def rt585:Nat×Nat:=(91506803,2982315)
private def rt586:Nat×Nat:=(104947830,2579610)
private def rt587:Nat×Nat:=(106640322,2539230)
private def rt588:Nat×Nat:=(148629840,1779802)
private def rt589:Nat×Nat:=(95121559,2859431)
private def rt590:Nat×Nat:=(103794715,2607853)
private def rt591:Nat×Nat:=(88906726,3072426)
private def rt592:Nat×Nat:=(141236036,1885079)
private def rt593:Nat×Nat:=(142370428,1867986)
private def rt594:Nat×Nat:=(90851733,3005018)
private def rt595:Nat×Nat:=(92739868,2939580)
private def rt596:Nat×Nat:=(129426566,2063028)
private def rt597:Nat×Nat:=(93777485,2903620)
private def rt598:Nat×Nat:=(90873593,3004260)
private def rt599:Nat×Nat:=(92740733,2939550)
private def rt600:Nat×Nat:=(105140565,2575012)
private def rt601:Nat×Nat:=(151993154,1741370)
private def rt602:Nat×Nat:=(95876628,2837529)
private def rt603:Nat×Nat:=(112233066,2405798)
private def rt604:Nat×Nat:=(92417311,2950759)
private def rt605:Nat×Nat:=(71763047,3839097)
private def rt606:Nat×Nat:=(92353030,2952987)
private def rt607:Nat×Nat:=(94654907,2873211)
private def rt608:Nat×Nat:=(96706131,2813468)
private def rt609:Nat×Nat:=(82008413,3342015)
private def rt610:Nat×Nat:=(244933111,1023938)
private def rt611:Nat×Nat:=(90154564,3029180)
private def rt612:Nat×Nat:=(98097604,2773106)
private def rt613:Nat×Nat:=(134134760,1992083)
private def rt614:Nat×Nat:=(94036125,2894656)
private def rt615:Nat×Nat:=(90155858,3029135)
private def rt616:Nat×Nat:=(106074553,2552729)
private def rt617:Nat×Nat:=(90588817,3014130)
private def rt618:Nat×Nat:=(106125441,2551514)
private def rt619:Nat×Nat:=(49697842,5601166)
private def rt620:Nat×Nat:=(79697742,3441014)
private def rt621:Nat×Nat:=(67906497,4064709)
private def rt622:Nat×Nat:=(90901607,3003289)
private def rt623:Nat×Nat:=(104681031,2585975)
private def rt624:Nat×Nat:=(109659465,2467199)
private def rt625:Nat×Nat:=(126705041,2114101)
private def rt626:Nat×Nat:=(91010705,2999508)
private def rt627:Nat×Nat:=(98596743,2758628)
private def rt628:Nat×Nat:=(103475895,2617101)
private def rt629:Nat×Nat:=(90039299,3033174)
private def rt630:Nat×Nat:=(97410592,2793034)
private def rt631:Nat×Nat:=(106550551,2541372)
private def rt632:Nat×Nat:=(95138570,2858938)
private def rt633:Nat×Nat:=(103972473,2602880)
private def rt634:Nat×Nat:=(88939649,3071285)
private def rt635:Nat×Nat:=(123528048,2175137)
private def rt636:Nat×Nat:=(99716713,2726142)
private def rt637:Nat×Nat:=(131594779,2030357)
private def rt638:Nat×Nat:=(108612592,2492176)
private def rt639:Nat×Nat:=(115161736,2335925)
private def rt640:Nat×Nat:=(148389156,1782552)
private def rt641:Nat×Nat:=(98636979,2757461)
private def rt642:Nat×Nat:=(119722509,2248250)
private def rt643:Nat×Nat:=(199053723,1293391)
private def rt644:Nat×Nat:=(135774024,1967383)
private def rt645:Nat×Nat:=(139437648,1912178)
private def rt646:Nat×Nat:=(140502663,1896130)
private def rt647:Nat×Nat:=(150124251,1762725)
private def rt648:Nat×Nat:=(120193701,2239197)
private def rt649:Nat×Nat:=(159420343,1656501)
private def rt650:Nat×Nat:=(139298240,1914279)
private def rt651:Nat×Nat:=(145044037,1827699)
private def rt652:Nat×Nat:=(122718199,2190696)
private def rt653:Nat×Nat:=(202274124,1266702)
private def rt654:Nat×Nat:=(247113556,1011617)
private def rt655:Nat×Nat:=(98939432,2748688)
private def rt656:Nat×Nat:=(130776522,2042686)
private def rt657:Nat×Nat:=(136590285,1955083)
private def rt658:Nat×Nat:=(133445060,2002476)
private def rt659:Nat×Nat:=(138415924,1927574)
private def rt660:Nat×Nat:=(103851265,2606213)
private def rt661:Nat×Nat:=(107593444,2516491)
private def rt662:Nat×Nat:=(112935626,2389036)
private def rt663:Nat×Nat:=(112714747,2394306)
private def rt664:Nat×Nat:=(111813327,2415812)
private def rt665:Nat×Nat:=(113231498,2381977)
private def rt666:Nat×Nat:=(120419974,2234850)
private def rt667:Nat×Nat:=(116162945,2316636)
private def rt668:Nat×Nat:=(122884798,2187495)
private def rt669:Nat×Nat:=(118487801,2271971)
private def rt670:Nat×Nat:=(119673235,2249196)
private def rt671:Nat×Nat:=(125682007,2133755)
private def rt672:Nat×Nat:=(82574775,3318902)
private def rt673:Nat×Nat:=(92297926,2954897)
private def rt674:Nat×Nat:=(139775600,1907086)
private def rt675:Nat×Nat:=(96419907,2821770)
private def rt676:Nat×Nat:=(94064465,2893674)
private def rt677:Nat×Nat:=(115227185,2334614)
private def rt678:Nat×Nat:=(159286507,1658030)
private def rt679:Nat×Nat:=(130679579,2044147)
private def rt680:Nat×Nat:=(136523963,1956082)
private def rt681:Nat×Nat:=(199044207,1293470)
private def rt682:Nat×Nat:=(94422356,2881270)
private def rt683:Nat×Nat:=(202286671,1266598)
private def rt684:Nat×Nat:=(204562865,1252055)
private def rt685:Nat×Nat:=(92117601,2961146)
private def rt686:Nat×Nat:=(96854115,2809176)
private def rt687:Nat×Nat:=(141838678,1875998)
private def rt688:Nat×Nat:=(142782717,1861773)
private def rt689:Nat×Nat:=(143962038,1844003)
private def rt690:Nat×Nat:=(144235380,1839884)
private def rt691:Nat×Nat:=(146630576,1803793)
private def rt692:Nat×Nat:=(146061019,1812375)
private def rt693:Nat×Nat:=(157982526,1672930)
private def rt694:Nat×Nat:=(161275293,1635305)
private def rt695:Nat×Nat:=(166954140,1570414)
private def rt696:Nat×Nat:=(67736744,4075282)
private def rt697:Nat×Nat:=(94167109,2890116)
private def rt698:Nat×Nat:=(82906481,3305365)
private def rt699:Nat×Nat:=(105064288,2576832)
private def rt700:Nat×Nat:=(152990969,1729968)
private def rt701:Nat×Nat:=(178597115,1462927)
private def rt702:Nat×Nat:=(98627664,2757731)
private def rt703:Nat×Nat:=(144726545,1832483)
private def rt704:Nat×Nat:=(100635669,2699486)
private def rt705:Nat×Nat:=(102067228,2657962)
private def rt706:Nat×Nat:=(149142838,1773940)
private def rt707:Nat×Nat:=(126815965,2111969)
private def rt708:Nat×Nat:=(156366537,1691396)
private def rt709:Nat×Nat:=(157971636,1673055)
private def rt710:Nat×Nat:=(161292447,1635109)
private def rt711:Nat×Nat:=(136203197,1960916)
private def rt712:Nat×Nat:=(67758345,4073936)
private def rt713:Nat×Nat:=(82928082,3304483)
private def rt714:Nat×Nat:=(98616951,2758042)
private def rt715:Nat×Nat:=(144712789,1832690)
private def rt716:Nat×Nat:=(102084089,2657472)
private def rt717:Nat×Nat:=(149164487,1773692)
private def rt718:Nat×Nat:=(99058134,2745245)
private def rt719:Nat×Nat:=(138445413,1927129)
private def rt720:Nat×Nat:=(91876797,2969492)
private def rt721:Nat×Nat:=(93865763,2900560)
private def rt722:Nat×Nat:=(101307657,2679994)
private def rt723:Nat×Nat:=(149992898,1764226)
private def rt724:Nat×Nat:=(96880652,2808406)
private def rt725:Nat×Nat:=(102615862,2642048)
private def rt726:Nat×Nat:=(120600774,2231376)
private def rt727:Nat×Nat:=(148704623,1778947)
private def rt728:Nat×Nat:=(162472564,1621624)
private def rt729:Nat×Nat:=(158684399,1664910)
private def rt730:Nat×Nat:=(121883527,2206732)
private def rt731:Nat×Nat:=(119810612,2246557)
private def rt732:Nat×Nat:=(173161597,1507974)
private def rt733:Nat×Nat:=(174213553,1499256)
private def rt734:Nat×Nat:=(199466386,1289971)
private def rt735:Nat×Nat:=(174881860,1493717)
private def rt736:Nat×Nat:=(177849202,1469125)
private def rt737:Nat×Nat:=(172713228,1511690)
private def rt738:Nat×Nat:=(55343022,5013976)
private def rt739:Nat×Nat:=(78273373,3508621)
private def rt740:Nat×Nat:=(69072218,3992105)
private def rt741:Nat×Nat:=(168123450,1557052)
private def rt742:Nat×Nat:=(89499546,3051881)
private def rt743:Nat×Nat:=(90551583,3015420)
private def rt744:Nat×Nat:=(132951027,2009920)
private def rt745:Nat×Nat:=(93137313,2925806)
private def rt746:Nat×Nat:=(98600209,2758528)
private def rt747:Nat×Nat:=(92701956,2940894)
private def rt748:Nat×Nat:=(201353969,1274328)
private def rt749:Nat×Nat:=(90807712,3006543)
private def rt750:Nat×Nat:=(91086283,2996889)
private def rt751:Nat×Nat:=(90234485,3026410)
private def rt752:Nat×Nat:=(99100709,2744010)
private def rt753:Nat×Nat:=(108481974,2495292)
private def rt754:Nat×Nat:=(95124889,2859334)
private def rt755:Nat×Nat:=(90008020,3034258)
private def rt756:Nat×Nat:=(88489156,3086898)
private def rt757:Nat×Nat:=(100707591,2697400)
private def rt758:Nat×Nat:=(104597943,2587958)
private def rt759:Nat×Nat:=(121957285,2205315)
private def rt760:Nat×Nat:=(92489267,2948266)
private def rt761:Nat×Nat:=(104863159,2581630)
private def rt762:Nat×Nat:=(99085955,2744438)
private def rt763:Nat×Nat:=(87891418,3107614)
private def rt764:Nat×Nat:=(92548229,2946222)
private def rt765:Nat×Nat:=(127755701,2093915)
private def rt766:Nat×Nat:=(108563446,2493348)
private def rt767:Nat×Nat:=(118927711,2263519)
private def rt768:Nat×Nat:=(165706567,1584669)
private def rt769:Nat×Nat:=(117508703,2290781)
private def rt770:Nat×Nat:=(141887898,1875257)
private def rt771:Nat×Nat:=(128282213,2083800)
private def rt772:Nat×Nat:=(94591906,2875394)
private def rt773:Nat×Nat:=(184194578,1416538)
private def rt774:Nat×Nat:=(227938742,1119967)
private def rt775:Nat×Nat:=(135744265,1967831)
private def rt776:Nat×Nat:=(249897886,995884)
private def rt777:Nat×Nat:=(109150378,2479345)
private def rt778:Nat×Nat:=(120287623,2237393)
private def rt779:Nat×Nat:=(180323790,1448617)
private def rt780:Nat×Nat:=(143498521,1850987)
private def rt781:Nat×Nat:=(119046541,2261236)
private def rt782:Nat×Nat:=(115811094,2323396)
private def rt783:Nat×Nat:=(134697552,1983603)
private def rt784:Nat×Nat:=(125389877,2139368)
private def rt785:Nat×Nat:=(152251172,1738421)
private def rt786:Nat×Nat:=(188791468,1378441)
private def rt787:Nat×Nat:=(233335108,1089474)
private def rt788:Nat×Nat:=(115779024,2324012)
private def rt789:Nat×Nat:=(188226350,1383124)
private def rt790:Nat×Nat:=(121056417,2222622)
private def rt791:Nat×Nat:=(124518455,2156109)
private def rt792:Nat×Nat:=(115914160,2321416)
private def rt793:Nat×Nat:=(204902183,1250137)
private def rt794:Nat×Nat:=(114382364,2354520)
private def rt795:Nat×Nat:=(106478479,2543092)
private def rt796:Nat×Nat:=(210567211,1218126)
private def rt797:Nat×Nat:=(64657282,4274447)
private def rt798:Nat×Nat:=(106029211,2553810)
private def rt799:Nat×Nat:=(59863691,4628555)
private def rt800:Nat×Nat:=(107726089,2513326)
private def rt801:Nat×Nat:=(98168369,2771054)
private def rt802:Nat×Nat:=(143934065,1844425)
private def rt803:Nat×Nat:=(135210784,1975870)
private def rt804:Nat×Nat:=(122245371,2199780)
private def rt805:Nat×Nat:=(90140497,3029667)
private def rt806:Nat×Nat:=(175975496,1484654)
private def rt807:Nat×Nat:=(121356921,2216849)
private def rt808:Nat×Nat:=(217590283,1178442)
private def rt809:Nat×Nat:=(184802707,1411498)
private def rt810:Nat×Nat:=(136268633,1959930)
private def rt811:Nat×Nat:=(224674142,1138414)
private def rt812:Nat×Nat:=(120025088,2242436)
private def rt813:Nat×Nat:=(127365588,2101410)
private def rt814:Nat×Nat:=(227785012,1120835)
private def rt815:Nat×Nat:=(160724541,1641598)
private def rt816:Nat×Nat:=(70009153,3934899)
private def rt817:Nat×Nat:=(90128050,3030098)
private def rt818:Nat×Nat:=(67950699,4061956)
private def rt819:Nat×Nat:=(70275038,3920376)
private def rt820:Nat×Nat:=(247398526,1010007)
private def rt821:Nat×Nat:=(154936422,1707738)
private def rt822:Nat×Nat:=(46960184,5936659)
private def rt823:Nat×Nat:=(58353357,4748239)
private def rt824:Nat×Nat:=(53875352,5157726)
private def rt825:Nat×Nat:=(60749188,4558505)
private def rt826:Nat×Nat:=(62709666,4411646)
private def rt827:Nat×Nat:=(62095014,4454945)
private def rt828:Nat×Nat:=(64955581,4253434)
private def rt829:Nat×Nat:=(67497361,4090191)
private def rt830:Nat×Nat:=(66755853,4136374)
private def rt831:Nat×Nat:=(61870622,4470752)
private def rt832:Nat×Nat:=(151041960,1752239)
private def rt833:Nat×Nat:=(175771494,1486344)
private def rt834:Nat×Nat:=(196529113,1314314)
private def rt835:Nat×Nat:=(54882746,5059058)
private def rt836:Nat×Nat:=(135820214,1966686)
private def rt837:Nat×Nat:=(142760391,1862110)
private def rt838:Nat×Nat:=(143413292,1852272)
private def rt839:Nat×Nat:=(94034330,2894718)
private def rt840:Nat×Nat:=(159256372,1658374)
private def rt841:Nat×Nat:=(152895165,1731063)
private def rt842:Nat×Nat:=(164337136,1600318)
private def rt843:Nat×Nat:=(277114210,898542)
private def rt844:Nat×Nat:=(147101209,1797269)
private def rt845:Nat×Nat:=(145734218,1817299)
private def rt846:Nat×Nat:=(288686360,857855)
private def rt847:Nat×Nat:=(145081581,1827133)
private def rt848:Nat×Nat:=(98363599,2765391)
private def rt849:Nat×Nat:=(134030484,1993655)
private def rt850:Nat×Nat:=(138244832,1930152)
private def rt851:Nat×Nat:=(133542007,2001015)
private def rt852:Nat×Nat:=(137910648,1935187)
private def rt853:Nat×Nat:=(229382114,1111811)
private def rt854:Nat×Nat:=(81930922,3345177)
private def rt855:Nat×Nat:=(134986191,1979254)
private def rt856:Nat×Nat:=(138898664,1920299)
private def rt857:Nat×Nat:=(55293268,5018850)
private def rt858:Nat×Nat:=(73353457,3752225)
private def rt859:Nat×Nat:=(66434366,4156397)
private def rt860:Nat×Nat:=(114311831,2356202)
private def rt861:Nat×Nat:=(86982537,3139113)
private def rt862:Nat×Nat:=(133595110,2000215)
private def rt863:Nat×Nat:=(89724265,3044092)
private def rt864:Nat×Nat:=(102255668,2652496)
private def rt865:Nat×Nat:=(86649354,3152618)
private def rt866:Nat×Nat:=(249655888,997251)
private def rt867:Nat×Nat:=(88026248,3102941)
private def rt868:Nat×Nat:=(79074942,3470575)
private def rt869:Nat×Nat:=(141639737,1878996)
private def rt870:Nat×Nat:=(142646614,1863824)
private def rt871:Nat×Nat:=(141220604,1885312)
private def rt872:Nat×Nat:=(142359871,1868145)
private def rt873:Nat×Nat:=(142270774,1869488)
private def rt874:Nat×Nat:=(143078328,1857319)
private def rt875:Nat×Nat:=(142341981,1868415)
private def rt876:Nat×Nat:=(143127043,1856585)
private def rt877:Nat×Nat:=(67392631,4096714)
private def rt878:Nat×Nat:=(164584874,1597487)
private def rt879:Nat×Nat:=(82562368,3319408)
private def rt880:Nat×Nat:=(116713269,2306063)
private def rt881:Nat×Nat:=(98759914,2753895)
private def rt882:Nat×Nat:=(118394381,2273766)
private def rt883:Nat×Nat:=(138549191,1925565)
private def rt884:Nat×Nat:=(163791012,1606558)
private def rt885:Nat×Nat:=(172650846,1512207)
private def rt886:Nat×Nat:=(122433150,2196172)
private def rt887:Nat×Nat:=(188178907,1383517)
private def rt888:Nat×Nat:=(182787778,1428197)
private def rt889:Nat×Nat:=(129621627,2060089)
private def rt890:Nat×Nat:=(101980315,2660483)
private def rt891:Nat×Nat:=(143939065,1844349)
private def rt892:Nat×Nat:=(118514018,2271467)
private def rt893:Nat×Nat:=(298818060,822233)
private def rt894:Nat×Nat:=(189105001,1375842)
private def rt895:Nat×Nat:=(151774991,1743863)
private def rt896:Nat×Nat:=(187292156,1390866)
private def rt897:Nat×Nat:=(218078934,1175681)
private def rt898:Nat×Nat:=(67724338,4076054)
private def rt899:Nat×Nat:=(82894075,3305871)
private def rt900:Nat×Nat:=(70385291,3914354)
private def rt901:Nat×Nat:=(115422373,2330864)
private def rt902:Nat×Nat:=(134544568,1985908)
private def rt903:Nat×Nat:=(138704684,1923222)
private def rt904:Nat×Nat:=(98624310,2757828)
private def rt905:Nat×Nat:=(144722237,1832548)
private def rt906:Nat×Nat:=(134863899,1981097)
private def rt907:Nat×Nat:=(138923150,1919931)
private def rt908:Nat×Nat:=(102072508,2657808)
private def rt909:Nat×Nat:=(149149616,1773862)
private def rt910:Nat×Nat:=(126822562,2111843)
private def rt911:Nat×Nat:=(135486398,1971717)
private def rt912:Nat×Nat:=(139349022,1913513)
private def rt913:Nat×Nat:=(157780267,1675242)
private def rt914:Nat×Nat:=(193940825,1335765)
private def rt915:Nat×Nat:=(119425920,2253948)
private def rt916:Nat×Nat:=(136171066,1961400)
private def rt917:Nat×Nat:=(139709278,1908085)
private def rt918:Nat×Nat:=(205030086,1249415)
private def rt919:Nat×Nat:=(98750398,2754171)
private def rt920:Nat×Nat:=(101992862,2660119)
private def rt921:Nat×Nat:=(194955189,1327358)
private def rt922:Nat×Nat:=(119772718,2247285)
private def rt923:Nat×Nat:=(163838455,1606016)
private def rt924:Nat×Nat:=(115810264,2323412)
private def rt925:Nat×Nat:=(75382918,3645817)
private def rt926:Nat×Nat:=(123876995,2168433)
private def rt927:Nat×Nat:=(84278797,3249360)
private def rt928:Nat×Nat:=(140671372,1893588)
private def rt929:Nat×Nat:=(111496022,2423382)
private def rt930:Nat×Nat:=(98721684,2755004)
private def rt931:Nat×Nat:=(202844660,1261974)
private def rt932:Nat×Nat:=(183641214,1421124)
private def rt933:Nat×Nat:=(136553502,1955637)
private def rt934:Nat×Nat:=(94638746,2873771)
private def rt935:Nat×Nat:=(132784879,2012424)
private def rt936:Nat×Nat:=(142406467,1867443)
private def rt937:Nat×Nat:=(151702559,1744690)
private def rt938:Nat×Nat:=(114964445,2340632)
private def rt939:Nat×Nat:=(143291711,1854104)
private def rt940:Nat×Nat:=(102014451,2659492)
private def rt941:Nat×Nat:=(136214684,1960743)
private def rt942:Nat×Nat:=(185089664,1409120)
private def rt943:Nat×Nat:=(99079546,2744624)
private def rt944:Nat×Nat:=(130219686,2051077)
private def rt945:Nat×Nat:=(136209334,1960823)
private def rt946:Nat×Nat:=(133414684,2002934)
private def rt947:Nat×Nat:=(138395142,1927887)
private def rt948:Nat×Nat:=(185188101,1408304)
private def rt949:Nat×Nat:=(134544879,1985904)
private def rt950:Nat×Nat:=(138704897,1923219)
private def rt951:Nat×Nat:=(134863410,1981104)
private def rt952:Nat×Nat:=(138922815,1919936)
private def rt953:Nat×Nat:=(135384430,1973253)
private def rt954:Nat×Nat:=(139279263,1914565)
private def rt955:Nat×Nat:=(98710794,2755320)
private def rt956:Nat×Nat:=(202830678,1262090)
private def rt957:Nat×Nat:=(102031605,2658995)
private def rt958:Nat×Nat:=(134543887,1985919)
private def rt959:Nat×Nat:=(138704218,1923229)
private def rt960:Nat×Nat:=(134864972,1981080)
private def rt961:Nat×Nat:=(138923884,1919919)
private def rt962:Nat×Nat:=(115653350,2326427)
private def rt963:Nat×Nat:=(118781398,2266330)
private def rt964:Nat×Nat:=(143865095,1845464)
private def rt965:Nat×Nat:=(144169058,1840884)
private def rt966:Nat×Nat:=(123344301,2178667)
private def rt967:Nat×Nat:=(143456497,1851621)
private def rt968:Nat×Nat:=(143889522,1845096)
private def rt969:Nat×Nat:=(122424256,2196343)
private def rt970:Nat×Nat:=(123562587,2174474)
private def rt971:Nat×Nat:=(208450403,1230088)
private def rt972:Nat×Nat:=(197933414,1302676)
private def rt973:Nat×Nat:=(135237266,1975471)
private def rt974:Nat×Nat:=(139178583,1916082)
private def rt975:Nat×Nat:=(154847651,1708752)
private def rt976:Nat×Nat:=(119740195,2247910)
private def rt977:Nat×Nat:=(141373698,1883005)
private def rt978:Nat×Nat:=(142464608,1866567)
private def rt979:Nat×Nat:=(56369256,4923386)
private def rt980:Nat×Nat:=(142714405,1862803)
private def rt981:Nat×Nat:=(143381831,1852746)
private def rt982:Nat×Nat:=(70846454,3889164)
private def rt983:Nat×Nat:=(142811825,1861335)
private def rt984:Nat×Nat:=(143448479,1851741)
private def rt985:Nat×Nat:=(71898410,3831703)
private def rt986:Nat×Nat:=(143116434,1856745)
private def rt987:Nat×Nat:=(143656873,1848601)
private def rt988:Nat×Nat:=(75187637,3655086)
private def rt989:Nat×Nat:=(121566902,2212815)
private def rt990:Nat×Nat:=(145150442,1826096)
private def rt991:Nat×Nat:=(145048408,1827633)
private def rt992:Nat×Nat:=(97151243,2800557)
private def rt993:Nat×Nat:=(142873715,1860402)
private def rt994:Nat×Nat:=(143490821,1851103)
private def rt995:Nat×Nat:=(72566717,3795199)
private def rt996:Nat×Nat:=(143148515,1856261)
private def rt997:Nat×Nat:=(143678821,1848271)
private def rt998:Nat×Nat:=(75534059,3638643)
private def rt999:Nat×Nat:=(142672882,1863428)
private def rt1000:Nat×Nat:=(143353424,1853174)
private def rt1001:Nat×Nat:=(70398085,3913655)
private def rt1002:Nat×Nat:=(164228002,1601565)
private def rt1003:Nat×Nat:=(132915604,2010454)
private def rt1004:Nat×Nat:=(137590254,1940015)
private def rt1005:Nat×Nat:=(114512487,2351415)
private def rt1006:Nat×Nat:=(132441740,2017594)
private def rt1007:Nat×Nat:=(137266067,1944900)
private def rt1008:Nat×Nat:=(54178960,5127989)
private def rt1009:Nat×Nat:=(179669500,1454040)
private def rt1010:Nat×Nat:=(113445484,2376872)
private def rt1011:Nat×Nat:=(106792195,2535607)
private def rt1012:Nat×Nat:=(133432608,2002664)
private def rt1013:Nat×Nat:=(137943954,1934685)
private def rt1014:Nat×Nat:=(64878532,4258862)
private def rt1015:Nat×Nat:=(115676629,2325979)
private def rt1016:Nat×Nat:=(133792886,1997235)
private def rt1017:Nat×Nat:=(138190433,1930971)
private def rt1018:Nat×Nat:=(68768884,4010998)
private def rt1019:Nat×Nat:=(116487871,2310394)
private def rt1020:Nat×Nat:=(135400502,1973011)
private def rt1021:Nat×Nat:=(139290258,1914399)
private def rt1022:Nat×Nat:=(86128226,3173885)
private def rt1023:Nat×Nat:=(120107756,2240848)
private def rt1024:Nat×Nat:=(133817447,1996865)
private def rt1025:Nat×Nat:=(138207236,1930718)
private def rt1026:Nat×Nat:=(69034100,3994479)
private def rt1027:Nat×Nat:=(116543176,2309331)
private def rt1028:Nat×Nat:=(133282431,2004927)
private def rt1029:Nat×Nat:=(137841213,1936233)
private def rt1030:Nat×Nat:=(63256896,4373097)
private def rt1031:Nat×Nat:=(197790419,1303861)
private def rt1032:Nat×Nat:=(115338475,2332476)

namespace p_19_19_16_0_0_v
private def lg : Ledger := ⟨vx1,vx16,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![663466399793,105849254090,24251213028,403944085],
vx0,
![5075346044794,142646038689,11208654766,0],
![0,0,3283702711,302685393],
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
![0,502137380124,1480604608,0],
![4211245001811,0,127651762038,2530464077],
![0,28196980319,22368604378,0],
![32017891965978,660129261859,0,0],
vx9] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1569541187244,105684871309,17927268833,480101566]
  | some i => match i.val with
    | 1 => ![339162344146,51041100438,8669967101,546762948]
    | 3 => ![738978235258,59395480719,13236652599,259662526]
    | 4 => ![598187407801,55423529064,11628541546,303476355]
    | 5 => ![1347123775873,103893653173,15386824228,562667710]
    | 7 => ![1347123775873,103893653173,15573434383,562667710]
    | 9 => ![1393080066942,112046188933,15911735692,543900992]
    | 10 => ![1347123775873,103893653173,15386824228,562667710]
    | 12 => ![1416999081684,114023898217,16184937983,534432460]
    | 13 => ![1347123775873,103893653173,16578821642,562667710]
    | 15 => ![1514378506873,129104424757,19906446736,498376246]
    | 16 => ![2140237161294,136214175133,22888707606,390132765]
    | 17 => ![1347123775873,103893653173,15954821733,562667710]
    | 18 => ![1450344005898,109554980941,16565802744,521232870]
    | 23 => ![1522649547654,123109080841,17391674841,495635936]
    | 24 => ![1342911502278,118214820085,15338712536,564631245]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt5,rt802,rt2,rt803,rt804,rt805,rt0,rt806,rt0,rt1,rt2,rt13,rt0,rt3,rt1,rt2,rt0,rt0,rt2,(112158744,2407571),(124296645,2160371),(196480095,1314721),rt807,rt169,rt134] [rt39,rt39,rt39,rt39,rt39,rt39,rt303,rt303,rt1,rt1,(209595758,1223616),rt125,rt125,rt125,(209595758,1223616),rt125,rt125,rt125,(209595758,1223616),rt125,(99894359,2720989),rt53,rt53,rt169,rt134],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt5,rt808,rt1,rt1,rt809,rt810,rt3,rt811,rt5,rt0,rt0,rt0,rt1,rt0,rt0,rt0,rt0,rt1,rt0,(122903886,2187129),(131918574,2025478),(203800317,1256364),(125878293,2129984),(128454221,2080495),(135001519,1979023)] [rt108,rt108,rt108,rt108,rt108,rt108,rt304,rt304,rt1,(293450312,841105),(222448268,1150991),rt363,rt363,rt363,(222448268,1150991),rt363,rt363,rt363,(222448268,1150991),rt363,rt363,(115889100,2321897),(117180033,2297096),(128454221,2080495),(135001519,1979023)],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [rt1,rt0,rt0,rt0,rt2,rt812,rt0,rt1,rt0,rt2,rt3,rt0,rt2,rt1,rt3,rt1,rt0,rt2,rt2,(119120095,2259823),(129234591,2065921),(201222576,1275417),(124286138,2160573),(128035088,2088548),(134714776,1983344)] [rt28,rt28,rt28,rt28,rt28,rt28,rt576,rt576,rt1,rt1,(217922390,1176565),rt204,rt204,rt204,rt1,rt204,rt204,rt204,(217922390,1176565),rt204,(103862872,2605876),(114861553,2343087),(115697897,2325571),(128035088,2088548),(134714776,1983344)],
quote90 11937 103892825714 5473539320 130396745 2048409 0 0 0 0 0 0 [rt5,rt6,rt6,rt6,rt2,rt2,rt1,rt0,rt10,rt1,rt5,rt0,rt6,rt1,rt26,rt10,rt2,rt5,rt6,rt813,rt5,(206839890,1239188),rt765,rt305,rt306] [rt4,rt4,rt4,rt4,rt4,rt4,rt77,rt77,rt5,rt5,rt0,rt23,rt23,rt23,rt2,rt23,rt23,rt23,rt0,rt23,rt766,rt53,rt767,rt305,rt306],
quote90 11937 103892825714 5701290649 131978186 2024579 0 0 0 0 0 0 [rt2,rt1,rt0,rt0,rt1,rt2,rt1,rt2,rt2,rt0,rt0,rt13,rt2,rt3,rt0,rt2,rt1,rt6,rt2,(127804671,2092974),(135083425,1977789),(206839890,1239188),rt765,rt305,rt306] [rt4,rt4,rt4,rt4,rt4,rt4,rt77,rt77,rt3,rt3,rt814,rt23,rt23,rt23,rt814,rt23,rt23,rt23,rt814,rt23,rt766,rt53,rt767,rt305,rt306],
quote90 11937 112045343659 5072443067 134845147 1981379 0 0 0 0 0 0 [rt3,rt0,rt0,rt1,rt0,rt815,rt0,rt1,rt2,rt3,rt2,rt1,rt2,rt1,rt3,rt1,rt3,rt1,rt1,(128600674,2077681),(135959517,1964587),rt1,(128275404,2083931),(129085258,2068372),(135433233,1972518)] [rt109,rt109,rt109,rt109,rt109,rt109,rt577,rt577,rt1,rt1,(229262326,1112488),rt364,rt364,rt364,(229262326,1112488),rt364,rt364,rt364,(229262326,1112488),rt364,rt364,(115416662,2330974),(119411502,2254225),(129085258,2068372),(135433233,1972518)],
quote90 11937 103892825714 5796428687 130396745 2048409 0 0 0 0 0 0 [rt6,rt0,rt5,rt2,rt5,rt5,rt0,rt0,rt2,rt2,rt5,rt14,rt2,rt0,rt0,rt2,rt0,rt0,rt0,rt813,(135083425,1977789),rt0,rt765,rt305,rt306] [rt4,rt4,rt4,rt4,rt4,rt4,rt77,rt77,rt0,rt1,rt1,rt23,rt23,rt23,rt1,rt23,rt23,rt23,rt814,rt23,rt766,rt53,rt767,rt305,rt306],
quote90 11937 114023063972 4817908043 137160420 1946492 0 0 0 0 0 0 [rt0,rt5,rt1,rt0,rt1,(163484160,1610064),rt1,rt1,rt1,rt1,rt1,rt0,rt3,rt2,rt0,rt0,rt0,rt3,rt2,(129243503,2065786),(136415499,1957717),rt1,(128545895,2078734),(129156465,2067098),(135481948,1971784)] [rt110,rt110,rt110,rt110,rt110,rt110,rt578,rt578,rt2,rt0,(230031229,1108143),rt365,rt365,rt365,(230031229,1108143),rt365,rt365,rt365,(230031229,1108143),rt365,rt365,(115946739,2320790),(119663302,2249387),(129156465,2067098),(135481948,1971784)],
quote90 11937 103892825714 5886154935 140498418 1896194 0 0 0 0 0 0 [rt0,rt6,rt14,rt6,rt5,rt78,rt5,rt5,rt2,rt5,rt5,rt6,rt2,rt6,rt2,rt6,rt5,rt0,rt0,(130170288,2051821),rt5,rt2,rt765,rt305,rt306] [rt4,rt4,rt4,rt4,rt4,rt4,rt77,rt77,rt1,rt0,rt0,rt23,rt23,rt23,rt0,rt23,rt23,rt23,rt0,rt23,rt766,rt53,rt767,rt305,rt306],
quote90 11937 129103576197 4173547546 168698627 1550480 0 0 0 0 0 0 [rt0,rt2,rt6,rt5,rt0,(201075153,1276639),rt0,rt5,rt0,rt2,rt0,rt2,rt14,rt2,rt2,rt1,rt6,rt5,rt2,(137999993,1933841),(138271899,1929744),(209902152,1221884),(129647122,2059705),(129446362,2062730),(135680277,1968795)] [rt238,rt238,rt238,rt238,rt238,rt238,rt816,rt816,rt5,rt5,rt1,rt366,rt366,rt366,rt0,rt366,rt366,rt366,rt2,rt366,rt366,(119988682,2243136),(120688434,2229692),(129446362,2062730),(135680277,1968795)],
quote90 11937 136213373719 925786458 193972026 1335506 0 0 0 0 0 0 [rt3,rt2,rt13,rt2,rt0,rt0,rt5,rt1,rt0,rt2,rt1,rt2,rt2,rt1,rt1,rt1,rt2,rt0,rt1,(145017078,1828105),(150203016,1761825),(221360987,1157135),(136724729,1953057),(131309536,2034655),(136954938,1949588)] [rt239,rt239,rt239,rt239,rt239,rt239,rt817,rt817,rt13,rt3,rt1,rt367,rt367,rt367,rt3,rt367,rt367,rt367,(253280488,982340),rt367,rt367,(121894280,2206525),(127276974,2103113),(131309536,2034655),(136954938,1949588)],
quote90 11937 103892825714 5750287353 135210282 1975877 0 0 0 0 0 0 [rt0,rt10,rt1,rt6,rt6,rt27,rt0,rt2,rt6,rt0,rt2,rt0,rt0,rt5,rt2,rt6,rt1,rt0,rt0,(128702053,2075734),(135083425,1977789),rt2,rt765,rt305,rt306] [rt4,rt4,rt4,rt4,rt4,rt4,rt77,rt77,rt0,rt2,rt0,rt23,rt23,rt23,rt1,rt23,rt23,rt23,rt0,rt23,rt766,rt53,rt767,rt305,rt306],
quote90 11937 109554126770 5536448312 140388088 1897856 0 0 0 0 0 0 [rt5,rt0,rt1,rt1,rt0,rt2,rt1,rt2,rt1,rt3,rt0,rt1,rt0,rt1,rt0,rt3,rt2,rt0,rt0,(130139655,2052283),(137051174,1948138),(208729748,1228509),(128922981,2071489),(129255732,2065602),(135549860,1970760)] [rt240,rt240,rt240,rt240,rt240,rt240,rt818,rt818,rt3,rt3,(231103137,1102086),rt368,rt368,rt368,(231103137,1102086),rt368,rt368,rt368,rt1,rt368,rt368,(114692024,2347132),(120014331,2242643),(129255732,2065602),(135549860,1970760)],
quote90 11937 123108287055 2286052107 147387002 1794003 0 0 0 0 0 0 [rt3,rt0,rt1,rt0,(238242074,1061746),rt0,rt1,rt3,rt2,rt0,rt2,rt5,rt1,rt0,rt2,rt0,rt2,rt0,rt1,(132082883,2023002),(138429577,1927368),(210053589,1221029),(129740658,2058295),(129470985,2062359),(135697122,1968541)] [rt241,rt241,rt241,rt241,rt241,rt241,rt819,rt819,rt1,rt3,(233427476,1088952),rt369,rt369,rt369,(233427476,1088952),rt369,rt369,rt369,rt1,rt369,rt369,(118381799,2274007),(120775506,2228019),(129470985,2062359),(135697122,1968541)],
quote90 11937 118213964058 1322818517 129989013 2054553 0 0 0 0 0 0 [(306774187,794259),rt820,rt3,rt1,(210119298,1220657),rt821,rt3,(244382201,1027051),rt1,rt0,rt1,rt0,rt3,rt1,rt0,rt1,rt0,rt0,rt0,(127252383,2103585),rt579,(206762768,1239624),(127708066,2094830),(128935907,2071241),(135331057,1974057)] [rt111,rt111,rt111,rt111,rt111,rt111,(64497166,4285727),(64497166,4285727),rt3,rt1,rt580,rt23,rt23,rt23,rt580,rt23,rt23,rt23,rt1,rt23,rt23,(117070002,2299210),(118883367,2264371),(128935907,2071241),(135331057,1974057)],
quote90 11937 105684004201 4101927049 151925935 1742138 0 0 0 0 0 0 [rt0,rt1,rt0,rt5,rt1,(181083461,1442321),rt5,rt1,rt0,rt1,(292117690,845791),rt0,rt0,rt2,rt0,rt2,rt1,rt0,rt0,(133343105,2004012),(139323499,1913898),(210912126,1216177),(130270937,2050305),(129610581,2060255),(135792624,1967102)] [rt156,rt156,rt156,rt156,rt156,rt156,(71782418,3838039),(71782418,3838039),rt3,rt1,(234934856,1080434),rt370,rt370,rt370,rt1,rt370,rt370,rt370,(234934856,1080434),rt370,rt370,(113515576,2375200),(121269143,2218535),(129610581,2060255),(135792624,1967102)]]
private theorem success : checkAll p_19_19_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨18905012788263296,37376008499200624,32732004459004136,44960675484140064,27564676500666532,41285362639240784,39492359169304976,46970720622077824⟩,⟨18905012478155364,33977828274979124,28307366814259132,39916330424024624,24703894428425388,37180922120096592,33241384843928964,42254560348541896⟩,⟨12218673824614320,26160659937194116,24988888321147152,32317500360423756,22643394822368552,30333728601510956,28411874212418860,34771877543921104⟩,⟨12218669791127632,24717538042931620,24988884287660464,31558920694801420,21156623360331696,29537707562814792,28411870178932172,34113557376121024⟩,⟨9813722917009414,23127658118247692,23827951381711920,30032693885919932,19412883976029144,27926314369140744,27318735923047872,32644520718601460⟩,⟨8949433369099354,23127655224067884,21025102794591620,28651683838205688,18322067325142560,27381009628268556,25202055838910616,31354377382220000⟩,⟨7512652383240063,20489102972233000,21025098556125320,27232383127497312,17287647386204220,25294683380117988,24880747520112084,29980430438616324⟩,⟨7512650083435691,20489100672428628,19336040484710292,26389470808284900,16473062169486170,24894216046323200,23548643768664320,29144273177481752⟩,⟨2534210576610169,19501358228166884,17646979928010806,25372460663275032,12901242065916990,23761846026789276,21531179418438228,27853548972314448⟩,⟨2534210006076909,17589566372951180,17646979357477546,24501983390176792,12901241495383730,22538115432495760,21531178847904968,27141168733738796⟩,⟨2534209608743769,17589565975618040,17646978960144406,24501982992843652,12901241098050590,22538115035162620,21531178450571828,27141168336405656⟩,⟨2199079844486322,15725565103464904,17646974590556658,23653263838255044,12827251472370482,21344973892408624,21531174080984080,26446593790476576⟩,⟨2199073514952482,15725558773931064,15072319136677760,22331974386256180,12039973170400778,20928715059990064,19709536587298332,25354514285955468⟩,⟨2199073317182582,10049205000521940,9923020690217748,15690850843457504,8103613110451558,14448706573086470,13954234889748746,18721420842631364⟩,⟨7258936532,4749443490392293,4781368818928135,9530805050383896,5582576032819336,10382495452861082,10363937592810938,15163857012852686⟩]
private theorem credit : claim92 p_19_19_16_0_0 mn introIndices startCap (flat92 48166767014636000) qs92 = true := by decide +kernel
private theorem amount : price p_19_19_16_0_0 lg 48166767014636000 ≤ 99278958654291981 := by decide +kernel
theorem cert : Cert p_19_19_16_0_0 vx1 99278958654291981 := approve _ lg mn tickets _ success 48166767014636000 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_19_19_16_0_0 99278958654291981 ≤ 103058054699413050 := by decide +kernel
end p_19_19_16_0_0_v
namespace p_19_19_18_0_0_v
private def lg : Ledger := ⟨vx1,![253123918350,46203477226,253944537,441017534],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![868551194827,259616872068,49424659922,467555419],
vx0,
![2411802357462,0,0,2756020504],
![2451044222829,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,44945606035,0],
![0,140515729,0,0],
![4407665861003,502792440983,73505674964,0],
![0,24411418879,22368604378,0],
![32017891965978,651997667424,0,0],
vx9] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1239853865150,96802578768,18680725743,459171983]
  | some i => match i.val with
    | 1 => ![339162344145,51041095706,8669967021,546762948]
    | 3 => ![693581342800,59423150812,14009949183,259446018]
    | 4 => ![554279421711,81540099217,11911107571,328445965]
    | 5 => ![1021234642150,91976497296,15386820424,562667739]
    | 7 => ![1082221261150,91976497296,15573434266,562667710]
    | 9 => ![1073996112363,99508292436,16181770812,534542108]
    | 10 => ![1063100739150,91976497296,15386820424,562667710]
    | 12 => ![1077617154150,101858213604,16236326670,532651392]
    | 13 => ![1152087124150,92055206928,16578821642,558854950]
    | 15 => ![1231156828251,113952669780,18549690142,462297604]
    | 16 => ![1862887693150,118572560976,20487533726,416064240]
    | 17 => ![1124792925150,92781941172,16061492886,538710690]
    | 18 => ![1266274084150,93065440313,16288222926,530852880]
    | 23 => ![1208090093150,113124163056,18202145446,472126942]
    | 24 => ![1056120192150,107665459596,15912436707,543876428]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(178478180,1463913),(143934004,1844425),(174978597,1492916),(135210727,1975870),(122245320,2199781),(90140459,3029668),rt0,(177933913,1468423),rt3,rt1,rt3,rt2,rt0,rt5,rt0,rt13,rt0,rt0,rt1,(228245735,1118232),(120552157,2232310),(196480095,1314721),rt807,rt169,rt134] [rt39,rt39,rt39,rt39,rt39,rt39,rt822,rt822,rt13,rt13,(203281599,1259295),rt125,rt125,rt125,(203281599,1259295),rt125,rt125,rt125,(203281599,1259295),rt125,rt125,rt53,rt53,rt169,rt134],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt0,rt1,rt2,(216119549,1186752),(195395761,1323707),(144079673,1842230),rt1,rt1,rt2,rt0,rt2,rt2,rt1,rt1,rt2,rt0,rt0,rt2,rt0,(234408961,1083406),(127308655,2102504),rt0,(125364914,2139847),(128319075,2083092),(134909061,1980416)] [rt242,rt242,rt242,rt242,rt242,rt242,rt823,rt823,rt3,rt3,(214674772,1194916),rt371,rt371,rt371,(214674772,1194916),rt371,rt371,rt371,(214674772,1194916),rt371,rt371,(116383219,2312404),(116702129,2306277),(128319075,2083092),(134909061,1980416)],
quote90 11937 81539303419 7467382023 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [(243300991,1033160),(196210464,1316955),rt1,rt0,rt2,(122879252,2187602),rt1,rt1,rt2,rt1,rt3,rt0,rt0,rt0,rt1,rt1,rt2,rt0,rt2,rt3,(124653062,2153523),(200418669,1282079),(123789601,2170112),(127904375,2091059),(134625350,1984691)] [rt243,rt243,rt243,rt243,rt243,rt243,rt824,rt824,rt1,rt1,rt1,rt372,rt372,rt372,(210196767,1220220),rt372,rt372,rt372,(210196767,1220220),rt372,rt372,(115042106,2338779),(115235671,2334451),(127904375,2091059),(134625350,1984691)],
quote90 11937 91975669838 5896726121 124540803 2155680 0 0 0 0 0 0 [rt14,rt6,rt6,rt6,rt5,(155422367,1702185),rt0,rt6,rt2,rt2,rt0,rt2,rt6,rt2,rt5,rt10,rt5,rt2,rt10,(224372156,1140120),(128729455,2075207),(204333703,1253350),(126207741,2123655),(128540948,2078829),(135060852,1978129)] [rt4,rt4,rt4,rt4,rt4,rt4,rt825,rt825,rt0,rt1,rt0,rt373,rt373,rt373,rt0,rt373,rt373,rt373,rt1,rt373,rt373,rt53,(117486716,2291204),(128540948,2078829),(135060852,1978129)],
quote90 11937 91975669838 6099475411 131978186 2024579 0 0 0 0 0 0 [rt5,rt1,rt0,rt2,rt1,rt196,rt2,rt0,rt2,rt1,rt1,rt1,rt0,rt1,rt5,rt1,rt0,rt1,rt0,(224372156,1140120),(129892078,2056013),rt1,(126897416,2110405),(128722504,2075341),(135185061,1976257)] [rt4,rt4,rt4,rt4,rt4,rt4,rt826,rt826,rt0,rt0,(219031081,1170300),rt514,rt514,rt514,(219031081,1170300),rt514,rt514,rt514,(219031081,1170300),rt514,(104391280,2592888),rt53,(118128734,2278869),(128722504,2075341),(135185061,1976257)],
quote90 11937 99507472960 5529660263 130975129 2039694 0 0 0 0 0 0 [rt0,rt1,rt2,rt0,rt2,(163452169,1610430),rt0,rt2,rt0,rt1,rt2,rt3,rt0,rt13,rt1,rt5,rt3,rt1,rt1,(229910202,1108827),(129735279,2058376),(205299712,1247891),(126804402,2112192),(128698018,2075811),(135168309,1976510)] [rt581,rt581,rt581,rt581,rt581,rt581,(62445263,4430272),(62445263,4430272),rt2,rt2,rt1,rt374,rt374,rt374,rt1,rt374,rt374,rt374,rt0,rt374,rt374,(115250295,2334170),(118042147,2280533),(128698018,2075811),(135168309,1976510)],
quote90 11937 91975669838 6184169404 129646404 2059715 0 0 0 0 0 0 [rt5,rt2,rt0,rt5,rt5,rt5,rt2,rt0,rt0,rt6,rt1,rt5,rt2,rt1,rt0,rt2,rt3,rt1,rt2,rt0,(129527571,2061506),rt2,(126681188,2114559),(128665582,2076434),(135146119,1976844)] [rt4,rt4,rt4,rt4,rt4,rt4,rt827,rt827,rt2,rt1,rt5,rt375,rt375,rt375,rt2,rt375,rt375,rt375,rt1,rt375,rt375,rt53,(117927447,2282736),(128665582,2076434),(135146119,1976844)],
quote90 11937 101857363769 5280251129 131416704 2033040 0 0 0 0 0 0 [rt0,rt0,rt0,rt0,rt1,(164003238,1604133),rt1,rt0,rt1,rt2,rt1,rt5,rt3,rt0,rt0,rt0,rt1,rt3,rt2,(231638049,1099063),(129804307,2057336),(205366007,1247516),(126845349,2111405),(128708798,2075604),(135175684,1976398)] [rt582,rt582,rt582,rt582,rt582,rt582,(62561661,4422072),(62561661,4422072),rt1,rt2,rt1,rt376,rt376,rt376,(218883076,1171137),rt376,rt376,rt376,(218883076,1171137),rt376,rt376,(115880123,2322070),(118080265,2279800),(128708798,2075604),(135175684,1976398)],
quote90 11937 92054330911 6261551373 140498418 1896194 0 0 0 0 0 0 [rt0,rt14,rt5,rt5,rt6,rt2,rt6,rt6,rt14,rt0,rt6,rt2,rt2,rt26,rt2,rt5,rt10,rt2,rt0,rt1,(131223974,2035944),rt0,(127687504,2095225),(128930494,2071345),(135327354,1974113)] [rt26,rt26,rt26,rt26,rt26,rt26,rt828,rt828,rt6,rt6,rt0,rt515,rt515,rt515,rt1,rt515,rt515,rt515,rt0,rt515,(105461694,2567350),(112995002,2387620),(118864226,2264739),(128930494,2071345),(135327354,1974113)],
quote90 11937 113951883068 4757439413 150141065 1762533 0 0 0 0 0 0 [rt10,rt10,rt10,rt2,rt2,rt0,rt0,rt5,rt1,rt2,rt1,rt0,rt14,rt2,rt6,rt2,rt10,rt5,rt6,rt1,(132731326,2013231),(208177164,1231632),(128581674,2078047),(129165884,2066956),(135488392,1971686)] [rt244,rt244,rt244,rt244,rt244,rt244,rt829,rt829,rt0,rt0,(223818776,1143247),rt377,rt377,rt377,rt1,rt377,rt377,rt377,(223818776,1143247),rt377,rt377,(119121747,2259791),(119696609,2248747),(129165884,2066956),(135488392,1971686)],
quote90 11937 118571758281 1978026535 173623095 1504149 0 0 0 0 0 0 [rt3,rt5,rt3,rt3,rt3,rt2,rt1,rt3,rt13,rt0,rt3,rt1,rt5,rt2,rt2,rt1,rt1,rt0,rt1,(243927946,1029618),(144774389,1831762),rt1,(135725688,1968111),(131046539,2038618),(136775013,1952299)] [rt583,rt583,rt583,rt583,rt583,rt583,(87805027,3110608),(87805027,3110608),rt3,rt3,rt1,rt378,rt378,rt378,(244126442,1028496),rt378,rt378,rt378,(244126442,1028496),rt378,rt378,(120359986,2236002),(126346968,2120980),(131046539,2038618),(136775013,1952299)],
quote90 11937 92781089910 6116545600 136114276 1962255 0 0 0 0 0 0 [rt5,rt6,rt5,rt6,rt6,(162237240,1624313),rt1,rt1,rt2,rt1,rt5,rt1,rt2,rt3,rt1,rt6,rt1,rt0,rt0,(224964372,1136774),rt5,rt0,(127378843,2101155),(128849239,2072906),(135271765,1974951)] [rt584,rt584,rt584,rt584,rt584,rt584,(64078177,4315242),(64078177,4315242),rt5,rt6,rt2,rt379,rt379,rt379,rt0,rt379,rt379,rt379,rt1,rt379,rt379,(113215923,2382349),(118576894,2270259),(128849239,2072906),(135271765,1974951)],
quote90 11937 93064580291 6083898504 138035717 1933303 0 0 0 0 0 0 [rt0,rt0,rt1,(246791203,1013439),rt0,(164527442,1598143),rt3,rt2,rt13,rt3,rt0,rt13,rt5,rt3,rt1,rt1,rt1,rt1,rt0,(225172819,1135596),(133400788,2003143),rt1,(128978803,2070417),(129270427,2065381),(135559914,1970609)] [rt585,rt585,rt585,rt585,rt585,rt585,(68626244,4019882),(68626244,4019882),rt13,rt1,rt1,rt380,rt380,rt380,rt1,rt380,rt380,rt380,(224947659,1136868),rt380,rt380,(113302099,2380293),(120066296,2241645),(129270427,2065381),(135559914,1970609)],
quote90 11937 113123326017 2836392310 147328037 1794677 0 0 0 0 0 0 [rt3,rt0,rt1,rt3,rt1,rt0,rt3,rt3,rt1,rt0,rt3,rt0,rt0,rt1,rt2,rt3,rt0,rt1,rt0,(239921778,1052255),(132291590,2019857),(207754834,1234018),(128320820,2083058),(129097214,2068142),(135441413,1972394)] [rt245,rt245,rt245,rt245,rt245,rt245,rt830,rt830,rt1,rt1,(223077268,1147437),rt381,rt381,rt381,(223077268,1147437),rt381,rt381,rt381,(223077268,1147437),rt381,rt381,(118899674,2264058),(119453780,2253412),(129097214,2068142),(135441413,1972394)],
quote90 11937 107664593930 2010122475 128795140 2073945 0 0 0 0 0 0 [rt3,rt3,rt1,(241097473,1045612),(217978542,1176248),rt2,rt3,rt2,rt1,rt2,rt1,rt1,rt1,rt2,rt2,rt1,rt2,rt0,rt1,(235908036,1074935),(129394500,2063511),rt1,(126602249,2116075),(128644802,2076834),(135131902,1977058)] [rt246,rt246,rt246,rt246,rt246,rt246,rt831,rt831,rt3,rt3,(218192037,1175041),rt382,rt382,rt382,(218192037,1175041),rt382,rt382,rt382,rt1,rt382,rt382,(117436601,2292167),(117853963,2284148),(128644802,2076834),(135131902,1977058)],
quote90 11937 96801755586 4522627301 151201667 1750414 0 0 0 0 0 0 [rt0,rt0,rt3,rt2,rt1,(188694138,1379247),rt0,rt3,rt2,rt2,rt3,rt2,rt0,rt2,rt2,rt3,rt2,rt0,rt2,(227920720,1120068),(132897121,2010733),(208336396,1230732),(128680025,2076157),(129191774,2066566),(135506105,1971420)] [rt586,rt586,rt586,rt586,rt586,rt586,(67776933,4072779),(67776933,4072779),rt3,rt3,(224098348,1141667),rt383,rt383,rt383,(224098348,1141667),rt383,rt383,rt383,(224098348,1141667),rt383,rt383,(114438134,2353189),(119788163,2246988),(129191774,2066566),(135506105,1971420)]]
private theorem success : checkAll p_19_19_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨15907929768956282,34378925479893608,29734921439697124,41963592464833040,24567593481359520,38288279619933776,36495276149997968,43973637602770816⟩,⟨15907928511648898,30980744308472656,25310282847752668,36919246457518160,21706810461918924,34183838153590128,30244300877422496,39257476382035424⟩,⟨12192299438659312,24126674623985540,21991804649999028,29320416689275636,19696531189049528,27336644930362828,25414790541270732,31774793872772976⟩,⟨12192295271044920,22891357937188256,21991800482384636,28561836889525592,19468669232244212,26545821971980920,25414786373656340,31116473570845192⟩,⟨9617112839720280,21403285320680232,21100931472075844,27162867840150672,17796643398065042,25212703710248228,24437549966600792,29674385983048952⟩,⟨9552375784194710,21403283499535172,18804165924459672,26010949515111524,16867149468017166,24779813435743168,22620139455920296,28467150185499176⟩,⟨7441368401970881,19197840100925512,18804160508749692,24669771368405792,15983224038665492,22991161762051624,22326597614713344,27170619895060408⟩,⟨7441365146998361,19197836845952992,17383808240429818,23985776704998236,15271399480635086,22675048368651928,21187850627542756,26426317067756492⟩,⟨2198320626179511,18057647138163336,15963449969787592,23140049844899612,11949231172983808,21702013994283212,19403088839611456,25290311315056436⟩,⟨2198320436105019,16270680580541378,15963449779713100,22331418682981516,11949230982909316,20603108697583436,19403088649536964,24626962113664200⟩,⟨2198320184440979,16270680328877338,15963449528049060,22331418431317476,11949230731245276,20603108445919396,19403088397872924,24626961862000160⟩,⟨2198313709135135,14528381645212706,15963443052743216,21542996758464112,11949224255939432,19531669491653900,19403081922567080,23980190100659516⟩,⟨2198306775474787,14528374711552358,13669247895148190,20373887305928532,11226927652145432,19161048643442356,17828060379087012,23026550046270844⟩,⟨2198306308588375,9480194256344330,9080870980392416,14369400559401746,7615478834590761,13339672538870096,12744912485011348,17090143834187136⟩,⟨3911122274,4597765313557972,4153261792955347,8751023195391045,5112146409338214,9762512735435224,9265404291171288,13915770617268298⟩]
private theorem credit : claim92 p_19_19_18_0_0 mn introIndices startCap (flat92 45169682859654152) qs92 = true := by decide +kernel
private theorem amount : price p_19_19_18_0_0 lg 45169682859654152 ≤ 93336939571846396 := by decide +kernel
theorem cert : Cert p_19_19_18_0_0 vx1 93336939571846396 := approve _ lg mn tickets _ success 45169682859654152 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_19_19_18_0_0 93336939571846396 ≤ 97116035616967465 := by decide +kernel
end p_19_19_18_0_0_v
namespace p_19_19_1_0_0_v
private def lg : Ledger := ⟨vx1,vx16,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![663466399793,105849254090,24605312733,403751803],
vx0,
![2728554963894,0,14138257772,0],
![2342578819204,0,0,0],
![0,142646038689,0,0],
![0,0,0,261067466],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,578764727170,129132396352,0],
![7571376492753,0,0,2427810414],
![0,10023676504,1731966991,0],
![30506618134902,601675218629,29230784837,0],
vx12] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1467543495683,104553506307,16762255134,556390908]
  | some i => match i.val with
    | 1 => ![339162324440,51041100438,8669967101,546762948]
    | 3 => ![738978220801,59395480719,13236652599,259662526]
    | 4 => ![598187407801,55423529064,11628541546,303476355]
    | 5 => ![1347123775873,103893649413,15386824228,562668123]
    | 7 => ![1347123775873,103893649413,15573434383,562668123]
    | 9 => ![1393080034624,111044878713,15911735721,554403250]
    | 10 => ![1347123775873,103893649413,15386824228,562668123]
    | 12 => ![1416999092934,111596552541,16184937983,550101202]
    | 13 => ![1347123775873,103893649413,16578821642,562668123]
    | 15 => ![1661882846244,119036251497,21581175308,506061298]
    | 16 => ![2316247497114,132337743081,26456127965,407063518]
    | 17 => ![1347123775873,103893649413,15954821733,562668123]
    | 18 => ![1482374404519,104678313879,16931653264,555204638]
    | 23 => ![1617537015774,116222066889,18475475058,514036618]
    | 24 => ![1385522449680,110870600745,15825413451,555762154]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(178478255,1463912),rt802,rt2,rt803,rt804,rt805,rt0,rt2,rt0,rt1,rt0,rt1,rt0,rt3,rt1,rt0,rt0,rt5,rt1,(112158744,2407571),(124216344,2161914),rt3,rt384,rt126,rt135] [rt39,rt39,rt39,rt39,rt39,rt39,rt303,rt303,rt0,(267794775,931309),(209460350,1224381),rt125,rt125,rt125,(209460350,1224381),rt125,rt125,rt125,rt1,rt125,(99829823,2722861),rt53,rt53,rt126,rt135],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt1,rt808,rt1,(204402989,1252958),rt809,rt810,rt13,rt811,rt0,rt2,rt2,rt0,rt0,rt2,rt0,rt3,rt2,rt0,rt0,(122903886,2187129),(131838273,2026688),rt3,(163829159,1606122),(133945708,1994932),(138186834,1931026)] [rt108,rt108,rt108,rt108,rt108,rt108,rt304,rt304,rt1,rt3,rt1,rt385,rt385,rt385,(222312861,1151756),rt385,rt385,rt385,rt1,rt385,rt385,(115889100,2321897),(116177363,2316359),(133945708,1994932),(138186834,1931026)],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [(237649746,1065093),rt0,rt1,rt5,(162773790,1618182),rt812,rt0,(207525418,1235314),rt0,rt0,rt0,rt0,rt1,rt0,rt1,rt0,rt0,rt1,rt2,(119120095,2259823),(129154290,2067131),(262666043,949341),(162237005,1624315),(133526575,2001248),(137900091,1935346)] [rt28,rt28,rt28,rt28,rt28,rt28,rt576,rt576,rt3,rt3,(217786982,1177330),rt204,rt204,rt204,(217786982,1177330),rt204,rt204,rt204,(217786982,1177330),rt204,(103798336,2607748),(114861553,2343087),(115048307,2338631),(133526575,2001248),(137900091,1935346)],
quote90 11937 103892825714 5473539320 130396745 2048409 0 0 0 0 0 0 [rt6,rt14,rt10,rt5,rt6,rt2,rt2,rt0,rt6,rt5,rt5,rt2,rt2,rt2,rt2,rt5,rt6,rt2,rt10,rt813,rt579,rt3,rt768,rt386,rt307] [rt4,rt4,rt4,rt4,rt4,rt4,rt77,rt77,rt10,rt5,rt580,rt23,rt23,rt23,rt2,rt23,rt23,rt23,rt0,rt23,rt23,rt6,rt769,rt386,rt307],
quote90 11937 103892825714 5701290649 131978186 2024579 0 0 0 0 0 0 [rt0,rt0,rt1,rt1,rt1,rt196,rt1,rt0,rt5,rt2,rt0,rt1,rt1,rt3,rt0,rt0,rt2,rt0,rt2,(127804671,2092974),rt579,(268283356,929591),rt768,rt386,rt307] [rt4,rt4,rt4,rt4,rt4,rt4,rt77,rt77,rt3,rt3,rt0,rt23,rt23,rt23,rt580,rt23,rt23,rt23,rt580,rt23,rt23,rt6,rt769,rt386,rt307],
quote90 11937 111044065436 5108956574 134845147 1981379 0 0 0 0 0 0 [rt0,rt1,rt1,rt2,rt0,rt815,rt0,rt1,rt0,rt1,rt0,rt13,rt5,rt3,rt3,rt0,rt3,rt5,rt3,(128600674,2077681),(135879216,1965797),(269124769,926632),(166226270,1578731),(134576745,1985423),(138618548,1924520)] [rt109,rt109,rt109,rt109,rt109,rt109,rt577,rt577,rt1,rt3,(229126918,1113253),rt387,rt387,rt387,(229126918,1113253),rt387,rt387,rt387,(229126918,1113253),rt387,rt387,(117436151,2292175),(117877244,2283701),(134576745,1985423),(138618548,1924520)],
quote90 11937 103892825714 5796428687 130396745 2048409 0 0 0 0 0 0 [rt6,rt0,rt1,rt0,rt5,rt14,rt2,rt5,rt2,rt6,rt2,rt2,rt2,rt0,rt0,rt1,rt0,rt0,rt1,rt813,rt579,rt0,rt768,rt386,rt307] [rt4,rt4,rt4,rt4,rt4,rt4,rt77,rt77,rt2,rt2,rt580,rt23,rt23,rt23,rt1,rt23,rt23,rt23,rt1,rt23,rt23,rt6,rt769,rt386,rt307],
quote90 11937 111595758021 4910154942 137160420 1946492 0 0 0 0 0 0 [rt2,rt0,rt1,rt0,rt0,(163484160,1610064),rt1,rt2,rt2,rt1,rt1,rt2,rt1,rt1,rt1,rt0,rt0,rt3,rt0,(129243503,2065786),(136335199,1958927),rt3,(166496762,1575640),(134647952,1984350),(138667263,1923786)] [rt110,rt110,rt110,rt110,rt110,rt110,rt578,rt578,rt2,rt0,(229895821,1108908),rt388,rt388,rt388,(229895821,1108908),rt388,rt388,rt388,(229895821,1108908),rt388,rt388,(117610721,2288821),(118069060,2280016),(134647952,1984350),(138667263,1923786)],
quote90 11937 103892825714 5886154935 140498418 1896194 0 0 0 0 0 0 [rt2,rt5,rt2,rt26,rt6,rt2,rt6,rt6,rt6,rt0,rt10,rt10,rt0,rt5,rt1,rt0,rt14,rt1,rt1,(130170288,2051821),rt579,rt0,rt768,rt126,rt307] [rt4,rt4,rt4,rt4,rt4,rt4,rt77,rt77,rt0,rt2,rt0,rt23,rt23,rt23,rt2,rt23,rt23,rt23,rt1,rt23,rt23,rt6,rt769,rt126,rt307],
quote90 11937 119035348220 4561540913 182891245 1427339 0 0 0 0 0 0 [rt14,rt5,rt6,rt2,rt2,rt1,rt0,rt6,rt1,rt0,rt1,rt0,rt14,rt2,rt6,rt0,rt5,rt5,rt6,(141940532,1874464),(141003563,1888582),(274046274,909329),(169266063,1543996),(135376968,1973365),(139166008,1916271)] [rt587,rt587,rt587,rt587,rt587,rt587,(74750841,3675896),(74750841,3675896),rt10,rt6,rt2,rt389,rt389,rt389,rt0,rt389,rt389,rt389,rt0,rt389,rt389,(119964805,2243595),(120032874,2242287),(135376968,1973365),(139166008,1916271)],
quote90 11937 132336941712 1156997547 224204398 1141068 0 0 0 0 0 0 [rt3,rt2,rt3,rt5,rt0,rt1,rt0,rt3,rt1,rt5,rt1,rt0,rt2,rt2,rt0,rt2,rt0,rt2,rt1,(153411007,1725168),(153478107,1724401),(286027025,867205),(176666034,1478931),(137325003,1944012),(140498726,1896189)] [rt588,rt588,rt588,rt588,rt588,rt588,(95786094,2840155),(95786094,2840155),rt1,rt1,(258803125,962923),rt390,rt390,rt390,(258803125,962923),rt390,rt390,rt390,rt1,rt390,rt390,(124173781,2162731),(125280470,2141470),(137325003,1944012),(140498726,1896189)],
quote90 11937 103892825714 5750287353 135210282 1975877 0 0 0 0 0 0 [rt2,rt5,rt0,rt5,rt5,rt27,rt0,rt2,rt6,rt3,rt2,rt0,rt1,rt1,rt0,rt2,rt1,rt1,rt1,(128702053,2075734),rt579,rt0,rt768,rt386,rt307] [rt4,rt4,rt4,rt4,rt4,rt4,rt77,rt77,rt2,rt1,rt1,rt23,rt23,rt23,rt1,rt23,rt23,rt23,rt0,rt23,rt23,rt6,rt769,rt386,rt307],
quote90 11937 104677408834 5698354534 143488516 1851138 0 0 0 0 0 0 [rt0,rt1,rt0,rt3,rt1,rt0,rt1,rt0,rt1,rt1,rt5,rt1,rt2,rt3,rt1,rt3,rt0,rt0,rt2,(131000480,2039312),(137581488,1940147),rt1,(167236067,1567192),(134842573,1981418),(138800410,1921780)] [rt589,rt589,rt589,rt589,rt589,rt589,(68980351,3997827),(68980351,3997827),rt3,rt1,rt1,rt391,rt391,rt391,(231997381,1097033),rt391,rt391,rt391,(231997381,1097033),rt391,rt391,(115421572,2330880),(118593329,2269943),(134842573,1981418),(138800410,1921780)],
quote90 11937 116221166898 2665648892 156571752 1689051 0 0 0 0 0 0 [rt3,rt0,rt3,rt0,rt3,rt0,rt0,rt3,rt2,rt1,rt5,rt0,rt2,rt2,rt0,rt2,rt5,rt1,rt1,(134633002,1984576),(140158170,1901321),(273234345,912183),(168764570,1549726),(135244951,1975355),(139075690,1917632)] [rt590,rt590,rt590,rt590,rt590,rt590,(73325293,3753763),(73325293,3753763),rt3,rt1,rt0,rt392,rt392,rt392,(236342324,1072481),rt392,rt392,rt392,(236342324,1072481),rt392,rt392,(119074323,2260703),(119677247,2249119),(135244951,1975355),(139075690,1917632)],
quote90 11937 110869749273 1801302809 134113599 1992402 0 0 0 0 0 0 [rt3,rt3,rt3,rt1,(216786436,1182984),rt2,rt3,(249572329,997724),rt2,rt0,rt5,rt1,rt1,rt5,rt0,rt1,rt0,rt0,rt0,(128397562,2081584),(135735141,1967968),(268986397,927119),(166140804,1579707),(134554246,1985762),(138603156,1924752)] [rt591,rt591,rt591,rt591,rt591,rt591,(65866941,4191737),(65866941,4191737),rt3,rt3,rt1,rt393,rt393,rt393,(228883971,1114625),rt393,rt393,rt393,rt1,rt393,rt393,(117380993,2293235),(117816637,2284865),(134554246,1985762),(138603156,1924752)],
quote90 11937 104552652951 3250350742 142052939 1872770 0 0 0 0 0 0 [rt0,rt2,rt0,rt2,rt2,(169315647,1543429),rt2,rt3,rt0,rt0,rt1,rt1,rt3,rt0,rt1,rt2,rt2,rt5,rt0,(130601896,2045318),(137298757,1944407),(270488119,921839),(167068350,1569109),(134798422,1982083),(138770205,1922235)] [rt79,rt79,rt79,rt79,rt79,rt79,(68503596,4027521),(68503596,4027521),(311830392,776482),rt3,(231520626,1099727),rt394,rt394,rt394,(231520626,1099727),rt394,rt394,rt394,(231520626,1099727),rt394,rt394,(115382096,2331638),(118474394,2272228),(134798422,1982083),(138770205,1922235)]]
private theorem success : checkAll p_19_19_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨16966623139443538,35437618850380860,30793614810184372,43022285835320288,25626286851846768,39346972990421024,37553969520485216,45032330973258064⟩,⟨16966622911913982,32039438708737732,26368977248017752,37977940857783232,22765504862184004,35242532553855212,31302995277687580,40316170782300512⟩,⟨16339804739629980,23522638847676472,23050498754905768,30379110794182332,20705005256127168,28395339035269572,26473484646177480,32833487977679712⟩,⟨10280279785994442,22779148037798432,23050494282527276,29620530689668196,19218233355198512,27599317557681604,26473480173798988,32175167370987836⟩,⟨7875332460156081,21189267661394360,21889560924858584,28094303429066572,17474493519175818,25987923912287404,25380345466194544,30706130261748116⟩,⟨7011045683993482,21189267538962116,19086715109485840,26713296153099884,16383679640036786,25442621943162776,23263668153804836,29415989697114204⟩,⟨5574264191582357,18550714780575308,19086710364467632,25293994935839600,15349259194546536,23356295188460296,22942359328454400,28042042246958628⟩,⟨5574263939972925,18550714528965876,17397654341247542,24451084664822132,14534676026023420,22955829902860448,21610257625201572,27205887034019004⟩,⟨595823757803533,17019779251259334,15213815195533650,23079342405339388,10962855247110354,21823459207982636,19592792599631596,25915162153507832⟩,⟨595814527085189,15169183486067096,15213805964815306,22193076587600680,10962846016392010,20599719953504036,19592783368913252,25202773254747092⟩,⟨595814034738665,15169182993720572,15213805472468782,22193076095254156,10962845524045486,20599719461157512,19592782876566728,25202772762400568⟩,⟨260683854981209,13364856337520752,15213800687381002,21328971137821520,10888855482865362,19406577902903480,19592778091478948,24508197800971456⟩,⟨260670409922198,13364842892461740,12721601103588692,20001605226045712,10101570065370486,18959029527075380,17740591635745150,23387076658319232⟩,⟨260669986313163,7999728372740501,7737228402513059,13412505391780716,6165209779582136,12399454639061546,11905880911396974,16631932124736436⟩,⟨4402914880,4512870946767913,3919245145959318,8432111689812351,4590665712451116,9150734766705172,8509906455495554,13069975509749610⟩]
private theorem credit : claim92 p_19_19_1_0_0 mn introIndices startCap (flat92 46228377009630296) qs92 = true := by decide +kernel
private theorem amount : price p_19_19_1_0_0 lg 46228377009630296 ≤ 98584986528087982 := by decide +kernel
theorem cert : Cert p_19_19_1_0_0 vx1 98584986528087982 := approve _ lg mn tickets _ success 46228377009630296 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_19_19_1_0_0 98584986528087982 ≤ 102182271313353683 := by decide +kernel
end p_19_19_1_0_0_v
namespace p_19_1_0_0_0_v
private def lg : Ledger := ⟨vx1,vx13,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![460433760274,92288950090,42304505098,418313037],
![0,14039600689,0,0],
![3998268438354,0,0,0],
vx0,
![1580193796974,134681256759,0,0],
![0,0,0,224191590],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,637205686275,1258804924,2488983882],
![10357130301306,0,129386410197,0],
![0,426612431445,37489464380,0],
![29799712010230,0,0,0],
![22461283544191,134130989824,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1881153209671,114030052990,17927271965,480100412]
  | some i => match i.val with
    | 1 => ![339162332627,51041092155,8669967089,546762873]
    | 3 => ![767455456987,58268899848,12751569895,270204070]
    | 4 => ![603370988661,54961492473,11187855111,342906949]
    | 5 => ![1614577609278,113673988163,15386827296,562667710]
    | 7 => ![1614577609278,113673988163,15573434304,562667710]
    | 9 => ![1696928709006,114296011979,16795400631,534894014]
    | 10 => ![1614577609278,113673988163,15386827296,562667710]
    | 12 => ![1732195421842,124255541323,16507715440,523246050]
    | 13 => ![1614577609278,113673988163,16578821765,562667710]
    | 15 => ![1832263346752,128993807979,20254755400,493614746]
    | 16 => ![2629595311671,137175929023,23037947604,367219794]
    | 17 => ![1614577609278,113673988163,15954821594,562667710]
    | 18 => ![1751575895358,114708830875,17138222725,516845170]
    | 23 => ![1841650786671,127744507755,17550817681,491019862]
    | 24 => ![1683267545934,125150124215,16041437781,539405958]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(187292045,1390867),rt832,rt0,rt770,rt771,rt772,rt0,rt833,rt0,rt2,rt3,rt2,rt1,rt1,rt0,rt0,rt0,rt3,rt3,(121574330,2212672),(133855920,1996285),(288016224,860211),rt834,rt127,rt94] [rt17,rt17,rt17,rt17,rt17,rt17,rt308,rt308,rt3,rt3,(225715127,1132531),rt516,rt516,rt516,rt1,rt516,rt516,rt516,rt1,rt516,(107576929,2516885),rt93,rt93,rt127,rt94],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt2,(216874259,1182488),rt2,rt1,rt773,rt5,rt1,rt774,rt0,rt0,rt1,rt0,rt1,rt5,rt0,rt1,rt0,rt2,rt2,(131178100,2036635),(142020727,1873255),(294464253,837540),(201372524,1274174),rt309,rt310] [rt80,rt80,rt80,rt80,rt80,rt80,rt311,rt311,rt3,rt3,(239483068,1054734),rt517,rt517,rt517,rt1,rt517,rt517,rt517,rt1,rt517,(114138797,2360331),(119102733,2260157),(119365662,2255105),rt309,rt310],
quote90 11937 54960708588 8041202323 169512903 1541175 169512903 1541175 124663394 2153325 99007514 2746713 [rt1,rt0,rt1,rt2,rt518,rt519,rt0,(207952799,1232899),rt0,rt2,rt3,rt2,rt3,rt5,rt2,rt2,rt2,rt1,rt3,(127498772,2098851),(138892685,1920390),(291993930,846226),(199516951,1289552),rt592,rt593] [rt28,rt28,rt28,rt28,rt28,rt28,rt835,rt835,rt1,(304421231,802532),rt1,rt520,rt520,rt520,rt1,rt520,rt520,rt520,rt1,rt520,(111624861,2420309),(118103554,2279353),(118265752,2276237),rt592,rt593],
quote90 11937 113673112260 5126234290 130396771 2048409 0 0 0 0 0 0 [rt6,rt10,rt2,rt5,rt5,rt5,rt2,rt6,rt5,rt5,rt6,rt5,rt6,rt0,rt6,rt6,rt10,rt10,rt6,rt775,rt312,rt3,rt347,rt81,rt82] [rt4,rt4,rt4,rt4,rt4,rt4,rt136,rt136,rt0,rt5,rt5,rt22,rt22,rt22,rt0,rt22,rt22,rt22,rt1,rt22,rt22,rt93,rt197,rt81,rt82],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt2,rt0,rt1,rt0,rt0,rt2,rt0,rt0,rt0,rt0,rt3,rt3,rt0,rt3,rt0,rt0,rt2,rt0,rt5,(136183340,1961215),rt312,(297824801,825725),rt347,rt81,rt82] [rt4,rt4,rt4,rt4,rt4,rt4,rt136,rt136,rt1,(325156857,729627),rt1,rt22,rt22,rt22,rt395,rt22,rt22,rt22,rt395,rt22,rt22,rt93,rt197,rt81,rt82],
quote90 11937 114295164325 4990399097 142333833 1868537 0 0 0 0 0 0 [rt0,rt3,rt2,rt2,rt5,(169650450,1539603),rt2,rt2,rt0,rt1,rt3,rt1,rt1,rt1,rt3,rt0,rt1,rt0,rt13,(139058555,1917890),(147472637,1793025),rt3,rt0,(142575888,1864890),(143287067,1854174)] [rt594,rt594,rt594,rt594,rt594,rt594,(69350727,3974759),(69350727,3974759),rt13,rt1,(248676375,1002786),rt396,rt396,rt396,(248676375,1002786),rt396,rt396,rt396,(248676375,1002786),rt396,rt396,(116725931,2305820),(121282711,2218275),(142575888,1864890),(143287067,1854174)],
quote90 11937 113673112260 5478213892 130396771 2048409 0 0 0 0 0 0 [rt10,rt0,rt0,rt0,rt2,rt5,rt0,rt1,rt2,rt5,rt0,rt2,rt1,rt0,rt0,rt0,rt5,rt2,rt0,rt775,rt312,rt0,rt347,rt81,rt82] [rt4,rt4,rt4,rt4,rt4,rt4,rt136,rt136,rt2,rt1,rt395,rt22,rt22,rt22,rt395,rt22,rt22,rt22,rt395,rt22,rt22,rt93,rt197,rt81,rt82],
quote90 11937 124254627070 4429069556 139895822 1905274 0 0 0 0 0 0 [rt0,rt0,rt0,rt0,rt2,rt2,rt1,rt1,rt2,rt1,rt1,rt1,rt1,rt0,rt0,rt2,rt0,rt1,rt0,(138381649,1928090),(148144945,1785342),rt3,rt1,(142680877,1863308),(143358893,1853091)] [rt595,rt595,rt595,rt595,rt595,rt595,(70484409,3908940),(70484409,3908940),rt2,rt1,(249810056,996380),rt397,rt397,rt397,(249810056,996380),rt397,rt397,rt397,(249810056,996380),rt397,rt397,(120428415,2234688),(121519114,2213733),(142680877,1863308),(143358893,1853091)],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt1,rt10,rt2,rt0,rt14,rt78,rt2,rt14,rt5,rt0,rt0,rt6,rt1,rt5,rt5,rt5,rt10,rt2,rt2,(138548958,1925569),rt312,rt0,rt0,rt81,rt82] [rt4,rt4,rt4,rt4,rt4,rt4,rt136,rt136,rt0,rt1,rt5,rt22,rt22,rt22,rt2,rt22,rt22,rt22,rt1,rt22,rt22,rt93,rt197,rt81,rt82],
quote90 11937 128992922461 4177811744 171650399 1520498 0 0 0 0 0 0 [rt5,rt6,rt14,rt6,rt1,rt1,rt0,rt5,rt0,rt0,rt2,rt0,rt26,rt1,rt6,rt2,rt10,rt5,rt10,(147198213,1796161),(150052601,1763544),rt1,(206137078,1243159),(142978778,1858819),rt94] [rt247,rt247,rt247,rt247,rt247,rt247,(73701203,3733230),(73701203,3733230),rt0,rt0,rt0,rt398,rt398,rt398,rt0,rt398,rt398,rt398,rt0,rt398,rt398,(122189901,2200846),(122189901,2200846),(142978778,1858819),rt94],
quote90 11937 137175022011 868428622 195236773 1325025 0 0 0 0 0 0 [rt3,rt2,rt1,rt1,rt2,rt1,rt1,rt1,rt2,rt0,rt1,rt2,rt3,rt2,rt2,rt1,rt0,rt3,rt0,(153746901,1721330),(165252613,1589857),(309617081,784264),(215153812,1192209),(145352425,1823052),(145186592,1825551)] [rt596,rt596,rt596,rt596,rt596,rt596,(99332289,2737293),(99332289,2737293),rt3,rt1,rt3,rt399,rt399,rt399,rt1,rt399,rt399,rt399,rt3,rt399,rt399,(125231640,2142408),(127534665,2098162),(145352425,1823052),(145186592,1825551)],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt2,rt14,rt0,rt5,rt6,rt2,rt1,rt1,rt6,rt2,rt5,rt0,rt0,rt0,rt0,rt6,rt0,rt0,rt2,(137080722,1947693),rt312,rt0,rt347,rt81,rt82] [rt4,rt4,rt4,rt4,rt4,rt4,rt136,rt136,rt0,rt0,rt0,rt22,rt22,rt22,rt1,rt22,rt22,rt22,rt1,rt22,rt22,rt93,rt197,rt81,rt82],
quote90 11937 114707950510 5365342224 145239103 1824760 0 0 0 0 0 0 [rt2,rt1,rt5,rt1,rt0,rt0,rt3,rt1,rt3,rt3,rt1,rt1,rt0,rt1,rt13,rt3,rt2,rt0,rt1,(139865195,1905736),(148514409,1781121),(300296821,817033),(205224613,1248315),(142738572,1862439),(143398365,1852497)] [rt597,rt597,rt597,rt597,rt597,rt597,(71107420,3874909),(71107420,3874909),rt3,rt1,rt1,rt400,rt400,rt400,rt1,rt400,rt400,rt400,(250433067,992860),rt400,rt400,(116879387,2302872),(121649028,2211237),(142738572,1862439),(143398365,1852497)],
quote90 11937 127743675126 2030563837 148735670 1778592 0 0 0 0 0 0 [rt3,rt1,rt1,rt2,rt0,rt0,rt2,rt1,rt2,rt0,rt1,rt2,rt5,rt0,rt0,rt0,rt0,rt1,rt0,(140836006,1891107),(150231558,1761499),(300948629,814742),(206243236,1242560),(143006724,1858398),(143581817,1849732)] [rt248,rt248,rt248,rt248,rt248,rt248,(74002970,3716747),(74002970,3716747),rt1,rt3,rt3,rt401,rt401,rt401,rt1,rt401,rt401,rt401,rt1,rt401,rt401,(121725487,2209768),(122252828,2199637),(143006724,1858398),(143581817,1849732)],
quote90 11937 125149334673 870970908 135944316 1964816 0 0 0 0 0 0 [rt3,rt3,rt1,(243052032,1034567),(219745677,1166262),(162034662,1626627),rt1,rt0,rt1,rt0,rt5,rt2,rt0,rt2,rt1,rt0,rt0,rt0,rt2,(137284525,1944622),(147212206,1796001),rt3,rt1,(142535219,1865503),(143259244,1854593)] [rt83,rt83,rt83,rt83,rt83,rt83,(68911575,4002111),(68911575,4002111),rt3,rt1,(248237222,1005268),rt402,rt402,rt402,(248237222,1005268),rt402,rt402,rt402,(248237222,1005268),rt402,rt402,(120761027,2228297),(121191136,2220034),(142535219,1865503),(143259244,1854593)],
quote90 11937 114029101476 3706668520 151925961 1742138 0 0 0 0 0 0 [rt2,rt0,rt0,rt1,rt2,(181083492,1442321),rt0,rt3,rt2,rt0,rt1,rt0,rt1,rt0,rt1,rt1,rt2,rt3,rt1,(141721782,1877760),(150984615,1752894),(301543344,812651),(206689953,1240035),(143124322,1856626),(143662270,1848520)] [rt156,rt156,rt156,rt156,rt156,rt156,(75272815,3651043),(75272815,3651043),rt0,rt3,rt3,rt521,rt521,rt521,rt3,rt521,rt521,rt521,rt3,rt521,(121342867,2217119),(116627021,2307720),(122517624,2194550),(143124322,1856626),(143662270,1848520)]]
private theorem success : checkAll p_19_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22087312258986812,40558307969924128,35914303929727648,48142974954863568,30746975971390044,44467662109964304,42674658640028496,50153020092801344⟩,⟨22087311871329740,37160127668153488,31489666207433512,43098629817198992,27886193821599760,40363221513270976,36423684237103344,45436859741716256⟩,⟨20091662438459820,27681454844625720,28171187836047848,35499799875324448,25855985028587364,33516028116411652,31594173727319560,37954177058821800⟩,⟨12962935410081776,26895837202910564,28171180285497232,34741216692638188,23264530174820788,32723138912910808,31594166176768944,37295853373957792⟩,⟨10348989403658286,25094597475012308,26788604537451320,33107130880708800,21278431884947312,30867283205478984,30392047424453664,35804874504716180⟩,⟨8890765169788340,25094596876507104,23500680912187512,31504623601064296,20036449186295628,30211295592148020,27993341581017684,34440908823034088⟩,⟨8061497793168051,22079077665054212,23500672982478224,30015092704590948,18926292496416560,27837863606029196,27647744369090688,32992869257377300⟩,⟨8061492018988363,22079071890874524,21570770309634764,29023085050469164,18020887163632832,27357959003434928,26141991544060736,32071370882919940⟩,⟨2786908622496272,20694017857177488,19640864358389860,27846165913878584,13998826833524864,26017646591736676,23884122874677000,30636532189017164⟩,⟨2786908383210360,18676315168913412,19640864119103948,26921624654255920,13998826594238952,24663413140257888,23884122635391088,29875697097411232⟩,⟨2786908138927424,18676314924630476,19640863874821012,26921624409972984,13998826349956016,24663412895974952,23884122391108152,29875696853128296⟩,⟨2203444339660024,16709046930582222,19640855768526468,26020188808850100,13929246580379312,23343027407792348,23884114284813608,29133874765821736⟩,⟨2203443010033244,16709045600955442,16734619200755282,24468330499512008,13060667306995546,22851620116890744,21818275809112528,27894628379460816⟩,⟨2203442620505082,10770157194129422,9586586659588700,17089257950686618,8717777198682463,15613865871638542,15357998545217864,20504488923224224⟩,⟨9609099220,4922490067944716,5373620889293487,10296101348138982,6137871298183050,11110834954327234,11511482578377318,16484446234521500⟩]
private theorem credit : claim92 p_19_1_0_0_0 mn introIndices startCap (flat92 51349064003978576) qs92 = true := by decide +kernel
private theorem amount : price p_19_1_0_0_0 lg 51349064003978576 ≤ 108386295739885763 := by decide +kernel
theorem cert : Cert p_19_1_0_0_0 vx1 108386295739885763 := approve _ lg mn tickets _ success 51349064003978576 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_19_1_0_0_0 108386295739885763 ≤ 112165391785006832 := by decide +kernel
end p_19_1_0_0_0_v
namespace p_19_1_1_0_0_v
private def lg : Ledger := ⟨vx1,vx13,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![460433760274,92288950090,42117898120,418313037],
![0,148720857448,0,0],
![3959106133465,0,0,148449185],
vx0,
![1619356101863,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,1090200709,1445411902,0],
![10357130301306,636115485567,129386410197,2486137919],
![0,560743421269,1783426712,0],
![29799712010230,0,35706037669,0],
vx5] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1758905136236,113673988162,16762258243,562668575]
  | some i => match i.val with
    | 1 => ![339162332627,51041092155,8669967066,546762873]
    | 3 => ![767455456987,58268899848,12751569895,270204070]
    | 4 => ![603370988661,54961492473,11187855294,342906949]
    | 5 => vx21
    | 7 => vx21
    | 9 => ![1697337048671,114299102750,16709514043,555680850]
    | 10 => vx21
    | 12 => ![1732211545522,124445965762,16507869422,545632337]
    | 13 => ![1614577609278,113673988162,16578821642,562668575]
    | 15 => ![1963815514671,130928162262,19403047168,512091713]
    | 16 => ![2838928251671,128585030198,27054800293,399391733]
    | 17 => ![1614577609278,113673988162,15954821628,562668575]
    | 18 => ![1790783836312,115005030774,17165130289,547791685]
    | 23 => ![2096289278671,131915563598,19977505116,492906665]
    | 24 => ![1726170593912,125852917018,16450300480,546507113]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(187292045,1390867),rt832,rt0,rt770,rt771,rt772,rt2,rt833,rt2,rt5,rt3,rt0,rt3,rt0,rt0,rt0,rt2,rt1,rt3,(121135254,2221108),(133855920,1996285),(288016224,860211),rt834,rt127,rt94] [rt17,rt17,rt17,rt17,rt17,rt17,rt308,rt308,(289227438,855953),rt3,(225715127,1132531),rt522,rt522,rt522,rt1,rt522,rt522,rt522,(225715127,1132531),rt522,(107576929,2516885),rt93,rt93,rt127,rt94],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt0,(216874259,1182488),rt5,rt1,rt773,rt836,rt3,rt774,rt0,rt1,rt5,rt0,rt2,rt0,rt2,rt1,rt2,rt1,rt1,(130739025,2043251),(142020727,1873255),(294464253,837540),(201372524,1274174),rt309,rt310] [rt80,rt80,rt80,rt80,rt80,rt80,rt311,rt311,rt1,(312157790,775331),rt0,rt523,rt523,rt523,(239483068,1054734),rt523,rt523,rt523,(239483068,1054734),rt523,(114138797,2360331),(119102733,2260157),(119365662,2255105),rt309,rt310],
quote90 11937 54960708588 8041202323 169512903 1541175 169512903 1541175 124663394 2153325 99007514 2746713 [rt1,(191653059,1354725),rt0,rt0,rt518,rt519,rt2,(207952799,1232899),rt2,rt0,rt1,rt2,rt1,rt2,rt2,rt1,rt1,rt1,rt3,(127059697,2107287),(138892685,1920390),(291993930,846226),(199516951,1289552),rt592,rt593] [rt28,rt28,rt28,rt28,rt28,rt28,rt835,rt835,rt3,rt3,(234208393,1084539),rt524,rt524,rt524,rt0,rt524,rt524,rt524,(234208393,1084539),rt524,(111624861,2420309),(118103554,2279353),(118265752,2276237),rt592,rt593],
quote90 11937 113673112260 5126234290 131978186 2024579 0 0 0 0 0 0 [rt5,rt6,rt14,rt14,rt6,rt196,rt5,rt6,rt26,rt2,rt6,rt0,rt6,rt2,rt10,rt6,rt2,rt6,rt5,rt775,rt312,rt3,rt1,rt81,rt82] [rt4,rt4,rt4,rt4,rt4,rt4,rt136,rt136,rt1,rt2,rt1,rt22,rt22,rt22,rt0,rt22,rt22,rt22,rt0,rt22,rt22,rt93,rt197,rt81,rt82],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt0,rt0,rt2,rt0,rt0,rt196,rt0,rt0,rt0,rt0,rt3,rt3,rt0,rt1,rt0,rt5,rt0,rt1,rt1,rt775,rt312,(297824801,825725),rt347,rt81,rt82] [rt4,rt4,rt4,rt4,rt4,rt4,rt136,rt136,rt1,rt1,rt395,rt22,rt22,rt22,rt395,rt22,rt22,rt22,rt1,rt22,rt22,rt93,rt197,rt81,rt82],
quote90 11937 114298248476 4990286627 141605980 1879505 0 0 0 0 0 0 [rt2,rt5,rt0,rt2,rt2,(168782907,1549517),rt2,rt0,rt2,rt3,rt1,rt3,rt0,rt1,rt3,rt1,rt1,rt0,rt3,(138417394,1927551),(147480421,1792936),rt3,(204611245,1251781),(142577104,1864872),(143287899,1854161)] [rt598,rt598,rt598,rt598,rt598,rt598,(69363853,3973942),(69363853,3973942),(327490998,721420),rt1,(248689500,1002712),rt403,rt403,rt403,(248689500,1002712),rt403,rt403,rt403,(248689500,1002712),rt403,rt403,(116727078,2305798),(121285448,2218222),(142577104,1864872),(143287899,1854161)],
quote90 11937 113673112260 5478213892 131978186 2024579 0 0 0 0 0 0 [rt6,rt2,rt1,rt0,rt1,rt14,rt1,rt0,rt1,rt2,rt0,rt6,rt0,rt5,rt2,rt0,rt0,rt0,rt0,rt775,rt312,rt0,rt347,rt81,rt82] [rt4,rt4,rt4,rt4,rt4,rt4,rt136,rt136,rt0,rt1,rt395,rt22,rt22,rt22,rt1,rt22,rt22,rt22,rt1,rt22,rt22,rt93,rt197,rt81,rt82],
quote90 11937 124445049448 4421832778 139897128 1905254 0 0 0 0 0 0 [rt0,rt2,rt2,rt1,rt2,rt2,rt1,rt1,rt1,rt2,rt3,rt0,rt1,rt0,rt2,rt0,rt0,rt13,rt0,(137942936,1934701),(148145253,1785339),rt1,(205005628,1249553),(142680925,1863307),(143358926,1853091)] [rt599,rt599,rt599,rt599,rt599,rt599,(70484929,3908911),(70484929,3908911),rt1,rt1,(249810576,996377),rt404,rt404,rt404,(249810576,996377),rt404,rt404,rt404,(249810576,996377),rt404,rt404,(120499205,2233328),(121519222,2213731),(142680925,1863307),(143358926,1853091)],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt1,rt14,rt5,rt2,rt14,rt78,rt6,rt5,rt6,rt1,rt0,rt26,rt0,rt10,rt2,rt6,rt5,rt2,rt0,(138109882,1932185),rt312,rt0,rt2,rt81,rt82] [rt4,rt4,rt4,rt4,rt4,rt4,rt136,rt136,rt0,rt0,rt2,rt22,rt22,rt22,rt2,rt22,rt22,rt22,rt2,rt22,rt22,rt93,rt197,rt81,rt82],
quote90 11937 130927310317 4103267379 164432532 1599227 0 0 0 0 0 0 [rt6,rt5,rt5,rt5,rt0,rt0,rt0,rt2,rt0,rt5,rt2,rt0,rt10,rt2,rt5,rt2,rt10,rt6,rt14,(144755119,1832053),(152560459,1734887),rt3,rt0,(143370407,1852918),(143830625,1845983)] [rt600,rt600,rt600,rt600,rt600,rt600,(77930089,3524915),(77930089,3524915),rt1,rt0,rt1,rt405,rt405,rt405,rt1,rt405,rt405,rt405,rt2,rt405,rt405,(122909020,2187030),(123071736,2183904),(143370407,1852918),(143830625,1845983)],
quote90 11937 128584186792 1380831874 229277898 1112400 0 0 0 0 0 0 [rt3,rt2,rt1,rt1,rt2,rt2,rt0,rt3,rt2,rt0,rt2,rt2,rt13,rt0,rt0,rt0,rt2,rt3,rt0,(162759244,1618348),(169243253,1544256),(315962820,761953),(217521083,1178833),(145975607,1813662),(145612932,1819127)] [rt601,rt601,rt601,rt601,rt601,rt601,(106061524,2553039),(106061524,2553039),rt3,rt1,rt3,rt406,rt406,rt406,rt1,rt406,rt406,rt406,rt3,rt406,rt406,(122037951,2203765),(128937889,2071203),(145975607,1813662),(145612932,1819127)],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt1,rt6,rt2,rt2,rt2,rt27,rt2,rt5,rt5,rt0,rt0,rt0,rt0,rt0,rt0,rt10,rt0,rt1,rt0,(136641647,1954309),rt312,rt1,rt347,rt81,rt82] [rt4,rt4,rt4,rt4,rt4,rt4,rt136,rt136,rt1,rt0,rt1,rt22,rt22,rt22,rt0,rt22,rt22,rt22,rt0,rt22,rt22,rt93,rt197,rt81,rt82],
quote90 11937 115004112684 5355509689 145467135 1821324 0 0 0 0 0 0 [rt2,rt0,rt0,rt3,rt1,rt0,rt3,rt1,rt13,rt3,rt2,rt1,rt0,rt1,rt3,rt3,rt6,rt0,rt2,(139489432,1911398),(149261850,1772580),(300339329,816884),(205668000,1245810),(142855294,1860680),(143478218,1851293)] [rt602,rt602,rt602,rt602,rt602,rt602,(72367796,3806064),(72367796,3806064),rt1,rt3,(251693443,987920),rt407,rt407,rt407,rt3,rt407,rt407,rt407,rt3,rt407,rt407,(116989487,2300757),(121911850,2206188),(142855294,1860680),(143478218,1851293)],
quote90 11937 131914694956 1800670111 169300816 1543599 0 0 0 0 0 0 [rt1,rt0,rt3,rt2,rt2,rt2,rt0,rt3,rt2,rt5,rt0,rt0,rt0,rt0,rt2,rt0,rt1,rt1,rt1,(146106783,1811685),(155085885,1706030),(304782258,801263),(209122851,1226288),(143764780,1846975),(144100429,1841918)] [rt603,rt603,rt603,rt603,rt603,rt603,(82188599,3334661),(82188599,3334661),rt13,rt13,(261514247,953391),rt408,rt408,rt408,rt3,rt408,rt408,rt408,(261514247,953391),rt408,rt408,(123276086,2179978),(123959749,2166843),(143764780,1846975),(144100429,1841918)],
quote90 11937 125852092852 825185380 139409254 1912606 0 0 0 0 0 0 [rt3,rt3,rt3,(249246921,999562),(225346536,1134614),(166164588,1579436),rt0,rt5,rt2,rt0,rt2,rt1,rt0,rt0,rt0,rt2,rt1,rt0,rt2,(137807479,1936742),(148030092,1786655),(299210056,820854),(204937314,1249939),(142662941,1863578),(143346623,1853276)] [rt604,rt604,rt604,rt604,rt604,rt604,(70290738,3919518),(70290738,3919518),rt3,rt3,(249616386,997475),rt409,rt409,rt409,(249616386,997475),rt409,rt409,rt409,rt1,rt409,rt409,(121022281,2223278),(121478728,2214509),(142662941,1863578),(143346623,1853276)],
quote90 11937 113673112260 2742779795 142052965 1872770 0 0 0 0 0 0 [rt1,rt2,rt0,rt0,rt0,(169315678,1543429),rt0,rt1,rt0,rt2,rt3,rt1,rt3,rt2,rt1,rt2,rt2,rt1,rt13,(138541498,1925681),(148654130,1779524),(299702880,819122),(205307497,1247847),rt837,rt838] [rt79,rt79,rt79,rt79,rt79,rt79,(71343026,3862040),(71343026,3862040),rt3,rt3,(250668673,991529),rt22,rt22,rt22,rt1,rt22,rt22,rt22,(250668673,991529),rt22,(119469910,2253102),rt93,(121698158,2210293),rt837,rt838]]
private theorem success : checkAll p_19_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨20217818813466196,38688814524403520,34044810484207032,46273481509342960,28877482525869432,42598168664443688,40805165194507880,48283526647280720⟩,⟨20217818425809128,35290634222632884,29620172761912900,41229136371678384,26016700376079148,38493728067750368,34554190791582728,43567366296195648⟩,⟨11030721189970768,26638261093867612,26301694374254876,33630306413531524,23986491566794392,31646534654618680,29724680265526584,36084683597028832⟩,⟨11030712129507328,25022734745106076,26301685313791436,32871721720932432,21395035203114988,30853643941205008,29724671205063144,35426358402251996⟩,⟨8479492868498940,23225100939852960,24913405428758460,31236622732157472,19408935349787964,28996651185900024,28522550889294312,33935274743700508⟩,⟨7016553798057286,23225100069188128,21626622046041720,29634317503031736,18166952378976652,28340792332729844,26123326357922932,32571045563925140⟩,⟨6123170112183069,20208701803067152,21626612435758992,28144086540887636,17053832534192390,25967541486851804,25777416415957032,31122890426345616⟩,⟨6123164363916725,20208696054800808,19688676397045660,27152157700393732,16142938250758602,25487632431603404,24270438825351408,30201273697288480⟩,⟨916809366467681,18229707841579124,17202455534411200,23423163939334832,12128727577496272,24037641085742016,22010651504865120,28766150126677364⟩,⟨916807596804885,16278956947960110,17202453764748404,22722237278976416,12128725807833476,22695789906699420,22010649735202324,28004965413711776⟩,⟨916806556388181,16278955907543406,17202452724331700,22722236238559712,12128724767416772,22695788866282712,22010648694785620,28004964373295072⟩,⟨332710338628224,14376965884192976,17202443096838580,22038824842638360,12058512579347512,21387476064644284,22010639067292500,27262801376081736⟩,⟨332695329928727,14376950875493480,14390805961770694,20761833340864636,11189919626891032,20868164005540988,19910371099577620,25874548286492436⟩,⟨332695050684019,8626947419984939,8767561429789198,14342822079231968,6847029628861400,13594195432494688,13360338710670644,18230264845161328⟩,⟨5531979368,4710706078613280,4447997175171615,9158697721805526,5109873620462461,9867776686210102,9557865263654706,14315768329402346⟩]
private theorem credit : claim92 p_19_1_1_0_0 mn introIndices startCap (flat92 49479570535296176) qs92 = true := by decide +kernel
private theorem amount : price p_19_1_1_0_0 lg 49479570535296176 ≤ 106462805812312483 := by decide +kernel
theorem cert : Cert p_19_1_1_0_0 vx1 106462805812312483 := approve _ lg mn tickets _ success 49479570535296176 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_19_1_1_0_0 106462805812312483 ≤ 110060090597578184 := by decide +kernel
end p_19_1_1_0_0_v
namespace p_1_0_0_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx6,
vx0,
![4046240396431,57716064820,29385944219,0],
![1643729429512,0,13770739551,0],
![0,140488335688,0,0],
![0,0,0,427195437],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,4908528032,160457280252,1857834783],
![23662900652188,850060371262,0,0],
![0,0,5870058136,0],
![16769411498910,349990316602,0,0],
![22142733992091,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2513959183259,128783635834,18469757488,464365021]
  | some i => match i.val with
    | 1 => ![339162336179,51041092931,8669967171,546762873]
    | 3 => ![803201646801,56922552225,12142667685,289987371]
    | 4 => ![1471964133800,52578385776,19235937767,354778694]
    | 5 => ![2094334906200,131217734240,15954821643,562667710]
    | 7 => ![2094334906200,131217734240,15954821715,562667710]
    | 9 => ![2237529308280,130458645040,22691767623,525632496]
    | 10 => ![2094334906200,131217734240,15954821643,562667710]
    | 12 => ![2293299129148,131111016193,17454598477,511432368]
    | 13 => ![2094334906200,131217734240,16578821825,562667710]
    | 15 => ![2454535936498,132997028548,20667996725,477028172]
    | 16 => ![3350924657259,142879473439,24618835825,388732988]
    | 17 => ![2094334906200,131217734240,15954821715,562667710]
    | 18 => ![2342996314620,131692351512,17829210980,500798114]
    | 23 => ![2454321341259,132013958141,18036488976,477073918]
    | 24 => ![2454321341259,132013958141,18036488976,477073918]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt2,rt2,rt295,rt249,rt250,rt0,rt839,rt3,rt3,rt3,rt1,rt1,rt3,rt3,rt0,rt2,rt1,rt5,(137388786,1943051),(148710727,1778877),rt13,(245057255,1023236),(143589300,1849620),(143331600,1853503)] [rt17,rt17,rt17,rt17,rt17,rt17,rt410,rt410,rt3,rt3,rt3,rt525,rt525,rt525,rt3,rt525,rt525,rt525,rt3,rt525,(119515396,2252229),(139838535,1906137),(139838535,1906137),(143589300,1849620),(143331600,1853503)],
quote90 11937 56921765569 8129109827 238091462 1062598 183979759 1418318 155675163 1699296 107457182 2519742 [rt0,(207053350,1237982),rt1,(194504658,1331092),rt0,(129669746,2059364),(233828335,1086687),(115470754,2329935),rt0,rt0,rt1,rt1,rt1,rt1,rt1,rt1,rt0,rt2,rt0,(145559846,1819927),(157556984,1677793),rt13,(248844278,1001837),(144970739,1828804),(144276690,1839262)] [rt605,rt605,rt605,rt605,rt605,rt605,(82770970,3310895),(82770970,3310895),rt3,rt1,rt3,rt526,rt526,rt526,rt3,rt526,rt526,rt526,rt3,rt526,(126624929,2115640),(141900932,1875060),(141900932,1875060),(144970739,1828804),(144276690,1839262)],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt3,rt3,rt1,rt2,rt1,rt296,rt2,rt840,rt1,rt2,rt3,rt0,rt3,rt1,rt0,rt0,rt2,rt3,rt3,(162249893,1624168),(170306001,1532113),rt13,(256579578,970741),(146961637,1798864),(145638732,1818738)] [rt84,rt84,rt84,rt84,rt84,rt84,rt313,rt313,rt3,rt3,rt3,rt411,rt411,rt411,rt1,rt411,rt411,rt411,rt3,rt411,rt411,(144873209,1830273),(144873209,1830273),(146961637,1798864),(145638732,1818738)],
quote90 11937 131216935897 4503240457 135210282 1975877 0 0 0 0 0 0 [rt5,rt2,rt6,rt2,rt14,rt27,rt0,rt104,rt10,rt1,rt5,rt1,rt26,rt0,rt6,rt10,rt5,rt14,rt2,rt841,rt842,rt1,rt3,rt314,rt315] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt0,rt2,rt0,rt52,rt52,rt52,rt0,rt52,rt52,rt52,rt2,rt52,rt52,rt316,rt316,rt314,rt315],
quote90 11937 131216935897 4788317419 135210282 1975877 0 0 0 0 0 0 [rt0,rt0,rt0,rt2,rt5,rt2,rt0,rt104,rt0,rt0,rt3,rt3,rt2,rt3,rt0,rt1,rt3,rt1,rt5,rt841,rt842,rt3,(252243963,985984),rt314,rt315] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt0,rt3,rt843,rt52,rt52,rt52,rt843,rt52,rt52,rt52,rt843,rt52,rt52,rt316,rt316,rt314,rt315],
quote90 11937 130457820159 4400997247 192303042 1349338 0 0 0 0 0 0 [rt0,rt3,rt1,rt3,rt0,rt1,rt0,(176300731,1481958),rt1,rt3,rt1,rt3,rt0,rt13,rt1,rt0,rt3,rt0,rt3,(168746802,1549929),(167066936,1569125),rt3,(259590687,960154),(146455822,1806426),(145292686,1823952)] [rt606,rt606,rt606,rt606,rt606,rt606,(98807169,2752524),(98807169,2752524),rt1,rt3,(281717347,882358),rt412,rt412,rt412,rt3,rt412,rt412,rt412,(281717347,882358),rt412,rt412,(144118061,1841652),(144118061,1841652),(146455822,1806426),(145292686,1823952)],
quote90 11937 131216935897 4907401961 135210282 1975877 0 0 0 0 0 0 [rt6,rt1,rt0,rt5,rt0,rt27,rt2,rt104,rt0,rt6,rt1,rt6,rt2,rt1,rt2,rt1,rt0,rt0,rt5,rt841,rt842,rt1,rt3,rt314,rt315] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt3,rt3,rt843,rt52,rt52,rt52,rt1,rt52,rt52,rt52,rt3,rt52,rt52,rt316,rt316,rt314,rt315],
quote90 11937 131110184943 4168532165 147920254 1787910 0 0 0 0 0 0 [rt0,rt3,rt5,rt0,rt0,(176309012,1481890),rt2,(143972527,1843845),rt0,rt0,rt0,rt2,rt1,rt1,rt5,rt1,rt0,rt1,rt2,(156424051,1690739),(168130111,1556976),rt1,(253879488,980234),(146621848,1803924),(145406270,1822241)] [rt607,rt607,rt607,rt607,rt607,rt607,(100599951,2700522),(100599951,2700522),rt1,rt13,(283510130,876054),rt413,rt413,rt413,(283510130,876054),rt413,rt413,rt413,(283510130,876054),rt413,rt413,(144365927,1837917),(144365927,1837917),(146621848,1803924),(145406270,1822241)],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt1,rt2,rt2,rt5,rt6,rt78,rt10,rt527,rt2,rt0,rt1,rt10,rt0,rt6,rt0,rt6,rt2,rt0,rt1,(154363401,1714285),rt842,rt2,rt0,rt314,rt315] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt0,rt0,rt0,rt52,rt52,rt52,rt0,rt52,rt52,rt52,rt1,rt52,rt52,rt316,rt316,rt314,rt315],
quote90 11937 132996242914 4023538143 170456489 1530393 0 0 0 0 0 0 [rt5,rt10,rt6,rt5,rt2,rt1,rt1,rt5,rt2,rt0,rt1,rt0,rt6,rt0,rt10,rt2,rt5,rt10,rt5,(163984989,1604341),(171203864,1524199),rt3,(257383739,967913),(147101848,1797262),(145734655,1817293)] [rt19,rt19,rt19,rt19,rt19,rt19,rt65,rt65,rt0,rt0,rt2,rt414,rt414,rt414,rt2,rt414,rt414,rt414,rt2,rt414,rt414,(145082535,1827119),(145082535,1827119),(147101848,1797262),(145734655,1817293)],
quote90 11937 142878633758 528234784 208634130 1229050 0 0 0 0 0 0 [rt3,rt3,rt2,rt0,rt1,rt251,rt1,rt528,rt2,rt2,rt0,rt0,rt3,rt2,rt2,rt0,rt1,rt0,rt0,(173281081,1506984),(188292255,1382578),rt13,(261692179,952765),(149770386,1766769),(147560294,1792023)] [rt18,rt18,rt18,rt18,rt18,rt18,rt63,rt63,rt3,rt3,rt1,rt529,rt529,rt529,rt1,rt529,rt529,rt529,(317508632,756518),rt529,(151326160,1748991),(149066484,1774812),(149066484,1774812),(149770386,1766769),(147560294,1792023)],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt2,rt0,rt0,rt6,rt2,rt27,rt0,rt104,rt14,rt2,rt1,rt0,rt0,rt0,rt2,rt5,rt0,rt1,rt0,rt841,rt5,rt0,(252243963,985984),rt314,rt315] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt0,rt0,rt3,rt52,rt52,rt52,rt1,rt52,rt52,rt52,rt3,rt52,rt52,rt316,rt316,rt314,rt315],
quote90 11937 131691513309 4801490773 151094935 1751633 0 0 0 0 0 0 [rt1,rt5,rt0,rt0,rt5,(180092976,1450530),(296227082,831342),(146284950,1809001),rt3,rt0,rt3,rt0,rt0,rt3,rt3,rt3,rt3,rt2,rt1,(157305492,1680667),(169077515,1546150),rt13,(254288008,978798),(146769796,1801695),(145507486,1820716)] [rt608,rt608,rt608,rt608,rt608,rt608,(102197517,2654182),(102197517,2654182),(298225225,824317),rt1,(285107695,870437),rt415,rt415,rt415,(285107695,870437),rt415,rt415,rt415,(285107695,870437),rt415,rt415,(144586803,1834589),(144586803,1834589),(146769796,1801695),(145507486,1820716)],
quote90 11937 132013170344 1795242452 152851531 1731561 0 0 0 0 0 0 [rt3,rt3,rt0,rt0,rt0,rt205,rt0,rt43,rt1,rt0,rt0,rt0,rt1,rt1,rt1,rt2,rt2,rt13,rt0,(157793206,1675094),(171199773,1524233),(359430264,660756),rt3,rt844,rt845] [rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt1,rt3,rt1,rt206,rt206,rt206,rt0,rt206,rt206,rt206,rt846,rt206,(137589325,1940029),rt847,rt847,rt844,rt845],
quote90 11937 132013170344 423783884 152851531 1731561 0 0 0 0 0 0 [rt13,rt3,rt3,rt3,rt297,rt205,rt0,rt43,rt0,rt0,rt3,rt2,rt1,rt0,rt0,rt0,rt0,rt2,rt1,(157793206,1675094),(171199773,1524233),(359430264,660756),(254514047,978003),rt844,rt845] [rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt3,rt1,rt846,rt206,rt206,rt206,rt846,rt206,rt206,rt206,rt846,rt206,(137589325,1940029),rt847,rt847,rt844,rt845],
quote90 11937 128782812204 3695314751 156523296 1689605 0 0 0 0 0 0 [rt1,rt1,rt1,rt0,rt2,rt530,rt0,rt531,rt1,rt0,rt1,rt0,rt1,rt1,rt1,rt1,rt0,rt3,rt3,(158812661,1663445),(172336681,1514811),rt13,(254986532,976342),(147278750,1795240),(145855680,1815469)] [rt38,rt38,rt38,rt38,rt38,rt38,rt207,rt207,(301823801,811665),rt1,rt3,rt52,rt52,rt52,rt3,rt52,rt52,rt52,rt3,rt52,(138503032,1926261),(145346637,1823139),(145346637,1823139),(147278750,1795240),(145855680,1815469)]]
private theorem success : checkAll p_1_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨30206890701303904,48677886412241232,44033882372044744,56262553397180664,38866554413707144,52587240552281400,50794237082345584,58272598535118440⟩,⟨30206890037704152,45279705834527912,39609244373807920,51218207983573408,36005771987974176,48482799679645384,44543262403477752,53556437908090672⟩,⟨22123089874823920,33003450896895840,36290764863391744,43619376902668352,30732276338203332,40606038318622216,39713750754663456,46073754086165696⟩,⟨16518261976398444,31877235974348140,36290762748391840,42860799155532800,29081926891091392,39584015226701760,39713748639663552,45415435836852400⟩,⟨13584103408173018,29771639059448388,34493260398013568,40924938885637520,26330767016641432,37398683653044784,38313139894128672,43780082013400896⟩,⟨13098744031967066,29285021259726168,30311428390263872,38694278310618112,24882281905897528,36531973430354528,35279706036283076,42070901342806048⟩,⟨10931030695805438,26272774620339276,30311426167702108,37134238995254992,23975853693033420,33741578928323388,34897528610181376,40524541593331184⟩,⟨10931030506081594,26272774430615432,27888876543991184,35776555758666680,22888784920207244,33119178379600868,33062032179828800,39351661461163488⟩,⟨5269890133393608,24000073836655388,25466324576997168,34221568898314888,17997361448997450,31422395379875900,30380460387312976,37566880282035368⟩,⟨5269889954886748,21889630423978188,25466324398490308,33235062317406032,17997361270490590,29909715321833440,30380460208806116,36757142650602048⟩,⟨5269889737528888,21889630206620328,25466324181132448,33235062100048172,17997361053132730,29909715104475580,30380459991448256,36757142433244184⟩,⟨4187549374833201,19831945743655172,25466321871483372,32273216048057152,17882275306966484,28434849912279300,30380457681799180,35967646106991804⟩,⟨4187548751567589,19831945120389560,21919859165442732,30043449795454968,16867850540579888,27797597128374852,27825014255521792,34377919519628460⟩,⟨4187548530016953,12132203959293550,11930159303183808,21401216687263736,11795729603424332,19364366775647304,19996063040133452,25568153221862704⟩,⟨3875138652,5416796505876688,7234524847378210,12651317478116248,7917876258477769,13386679725598012,15152397230717326,20621200697837568⟩]
private theorem credit : claim92 p_1_0_0_0_0 mn introIndices startCap (flat92 59468642766099576) qs92 = true := by decide +kernel
private theorem amount : price p_1_0_0_0_0 lg 59468642766099576 ≤ 130832335904643233 := by decide +kernel
theorem cert : Cert p_1_0_0_0_0 vx1 130832335904643233 := approve _ lg mn tickets _ success 59468642766099576 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_1_0_0_0_0 130832335904643233 ≤ 134760737264266246 := by decide +kernel
end p_1_0_0_0_0_v
namespace p_22_16_0_0_0_v
private def lg : Ledger := ⟨vx1,vx13,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![324593359134,31134754161,3129584854,194332334],
vx0,
![2673538046997,26451303301,24963544086,0],
![1178979362015,0,0,0],
![0,184686117323,17949434692,0],
![0,0,0,770632025],
vx0,
![0,0,0,2301661210],
vx0,
vx0,
![0,0,38449074172,0],
vx0,
vx0,
vx0,
![0,569523769334,0,0],
![8927508122699,0,82943639585,0],
![0,22729600901,4599209820,0],
![30506618134902,466670783309,26363542008,0],
![22856032845581,137762586754,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1964482561403,114551673134,18721395692,458202057]
  | some i => match i.val with
    | 1 => ![339162340583,51041091712,8669966999,546762879]
    | 3 => ![767455446163,58268899848,12751569893,270204070]
    | 4 => ![603370988662,54961492473,11187855132,351773243]
    | 5 => ![1614577631855,113673954097,15386827390,562667710]
    | 7 => ![1614577631855,113673954097,15573434326,562667710]
    | 9 => ![1683907015703,119357725243,18244526991,539194850]
    | 10 => ![1614577631855,113673954097,15386827390,562667710]
    | 12 => ![1731974728973,124262658967,16526379562,523319030]
    | 13 => ![1614577631855,113673954097,16578821716,562667710]
    | 15 => ![1832267285672,133930428835,20027569464,493613678]
    | 16 => ![2505369210233,141701761663,23876006189,354591584]
    | 17 => ![1614577631855,113673954097,15954821594,562667710]
    | 18 => ![1756406806913,113674118307,16841503448,515249578]
    | 23 => ![1841650786672,128929007041,17550817679,491019862]
    | 24 => ![1683267549340,125880996523,16041437779,539405958]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt832,(183619641,1421302),rt770,rt771,rt772,rt5,(77124575,3563149),rt1,rt3,rt1,rt1,rt2,rt3,rt3,rt0,rt2,rt2,rt1,rt0,rt848,rt1,rt384,rt126,rt135] [rt17,rt17,rt17,rt17,rt17,rt17,(55283919,5019765),(55283919,5019765),rt1,rt1,rt1,rt72,rt72,rt72,rt416,rt72,rt72,rt72,rt416,rt72,rt72,rt53,rt53,rt126,rt135],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt0,rt1,rt2,rt1,rt773,rt836,(207197356,1237168),(102319653,2650640),rt1,rt2,rt2,rt0,rt1,rt1,rt0,rt3,rt2,rt0,rt5,(230441942,1105822),(106528405,2541901),rt1,(164151198,1602442),rt849,rt850] [rt80,rt80,rt80,rt80,rt80,rt80,(73344107,3752736),(73344107,3752736),rt0,rt1,rt348,rt112,rt112,rt112,rt348,rt112,rt112,rt112,rt348,rt112,rt112,(115579143,2327852),(116405733,2311972),rt849,rt850],
quote90 11937 54960708588 8041202323 169512903 1541175 169512903 1541175 124663394 2153325 99007514 2746713 [(237649808,1065093),rt0,rt2,rt0,rt518,rt519,rt2,(92667095,2942103),rt0,rt0,rt3,rt1,rt2,rt0,rt1,rt0,rt1,rt2,rt1,rt1,(103400363,2619292),rt3,(162295625,1623645),rt851,rt852] [rt28,rt28,rt28,rt28,rt28,rt28,(66425017,4156979),(66425017,4156979),(224582039,1138934),rt0,rt1,rt113,rt113,rt113,rt853,rt113,rt113,rt113,rt1,rt113,rt113,(114579964,2349805),(115089877,2337640),rt851,rt852],
quote90 11937 113673112260 5126234290 130396771 2048409 0 0 0 0 0 0 [rt26,rt5,rt2,rt6,rt5,(155422436,1702184),rt0,(114298789,2356514),rt6,rt0,rt0,rt0,rt6,rt2,rt6,rt5,rt0,rt2,rt2,rt0,rt198,rt1,rt317,rt137,rt138] [rt4,rt4,rt4,rt4,rt4,rt4,rt854,rt854,rt0,rt1,rt0,rt15,rt15,rt15,rt1,rt15,rt15,rt15,rt1,rt15,rt15,rt53,rt318,rt137,rt138],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt0,rt0,rt0,rt2,rt0,rt196,rt0,(115450684,2330320),rt0,rt1,rt1,rt13,rt0,rt1,rt5,rt0,rt2,rt2,rt1,rt235,rt198,rt3,rt317,rt137,rt138] [rt4,rt4,rt4,rt4,rt4,rt4,rt609,rt609,rt0,rt0,rt610,rt15,rt15,rt15,rt610,rt15,rt15,rt15,rt1,rt15,rt15,rt53,rt318,rt137,rt138],
quote90 11937 119356901545 4805813264 154614565 1711415 0 0 0 0 0 0 [rt1,rt1,rt5,rt2,rt1,(184288090,1415763),rt2,(131938910,2025171),rt1,rt1,rt0,rt1,rt0,rt1,rt1,rt1,rt3,rt2,rt1,(231751901,1098420),(111732074,2417751),rt3,(167238044,1567169),(134843094,1981410),(138800766,1921775)] [rt611,rt611,rt611,rt611,rt611,rt611,(84940383,3222361),(84940383,3222361),rt3,rt1,(247865081,1007371),rt417,rt417,rt417,(247865081,1007371),rt417,rt417,rt417,(247865081,1007371),rt417,rt417,rt6,(118594731,2269917),(134843094,1981410),(138800766,1921775)],
quote90 11937 113673112260 5478213892 130396771 2048409 0 0 0 0 0 0 [rt10,rt0,rt2,rt0,rt0,rt10,rt0,(114298789,2356514),rt5,rt6,rt5,rt5,rt2,rt5,rt2,rt5,rt2,rt0,rt1,rt0,rt198,rt1,rt317,rt137,rt138] [rt4,rt4,rt4,rt4,rt4,rt4,rt854,rt854,rt5,rt5,rt0,rt15,rt15,rt15,rt0,rt15,rt15,rt15,rt0,rt15,rt15,rt53,rt318,rt137,rt138],
quote90 11937 124261825575 4428795985 140053993 1902891 0 0 0 0 0 0 [rt2,rt5,rt0,rt5,rt5,rt5,rt0,(121333062,2217307),rt1,rt0,rt3,rt0,rt3,rt1,rt2,rt0,rt0,rt3,rt5,(235358434,1078041),(112648417,2395888),rt1,(167781624,1560958),rt855,rt856] [rt157,rt157,rt157,rt157,rt157,rt157,(86973188,3139437),(86973188,3139437),rt3,rt0,rt776,rt114,rt114,rt114,rt776,rt114,rt114,rt114,rt776,rt114,rt114,(116725357,2305831),(118980204,2262511),rt855,rt856],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt1,rt5,rt5,rt2,rt6,rt2,rt10,(121656779,2211088),rt14,rt0,rt10,rt2,rt1,rt2,rt0,rt2,rt6,rt1,rt2,rt235,rt198,rt1,rt317,rt137,rt138] [rt4,rt4,rt4,rt4,rt4,rt4,rt609,rt609,rt10,rt10,rt14,rt15,rt15,rt15,rt5,rt15,rt15,rt15,rt6,rt15,rt15,rt53,rt318,rt137,rt138],
quote90 11937 133929564343 3987571286 169725093 1538750 0 0 0 0 0 0 [rt10,rt10,rt10,rt2,rt0,rt2,rt1,rt5,rt1,rt2,rt0,rt0,rt10,rt5,rt5,rt1,rt10,rt5,rt14,rt0,(114560351,2350273),rt3,(168915794,1547998),(135284760,1974755),(139102926,1917222)] [rt612,rt612,rt612,rt612,rt612,rt612,(91214598,2992442),(91214598,2992442),rt5,rt2,rt0,rt418,rt418,rt418,rt0,rt418,rt418,rt418,rt1,rt418,rt418,(119784486,2247059),(119784486,2247059),(135284760,1974755),(139102926,1917222)],
quote90 11937 141700926508 598479529 202338964 1266165 0 0 0 0 0 0 [rt1,rt0,rt1,rt0,rt0,rt1,rt1,(166701127,1573305),rt0,rt0,rt1,rt0,rt5,rt1,rt0,rt1,rt1,rt0,rt2,(248181199,1005584),(127392096,2100901),rt1,(176527659,1480078),(137288577,1944561),(140473805,1896565)] [rt613,rt613,rt613,rt613,rt613,rt613,(119493659,2252646),(119493659,2252646),rt0,rt2,rt3,rt419,rt419,rt419,rt1,rt419,rt419,rt419,rt3,rt419,rt419,(122243551,2199815),(125182343,2143355),(137288577,1944561),(140473805,1896565)],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt0,rt5,rt0,rt5,rt10,rt5,rt0,(117804926,2285090),rt5,rt0,rt6,rt0,rt0,rt0,rt2,rt6,rt2,rt1,rt0,rt235,rt198,rt0,rt317,rt137,rt138] [rt4,rt4,rt4,rt4,rt4,rt4,rt609,rt609,(239875004,1052519),rt0,rt0,rt15,rt15,rt15,rt1,rt15,rt15,rt15,rt0,rt15,rt15,rt53,rt318,rt137,rt138],
quote90 11937 113673112260 5399698681 142724535 1862650 0 0 0 0 0 0 [rt2,rt0,rt0,rt3,rt0,rt5,(249638558,997349),(123278271,2179936),rt1,rt3,rt5,rt3,rt0,rt1,rt1,rt1,rt0,rt5,rt5,rt235,(113114181,2384776),rt3,(168057918,1557801),(135058925,1978158),(138948424,1919550)] [rt614,rt614,rt614,rt614,rt614,rt614,(88006432,3103628),(88006432,3103628),rt1,rt1,rt1,rt420,rt420,rt420,(250931130,990600),rt420,rt420,rt420,rt3,rt420,rt420,rt53,(119176134,2258747),(135058925,1978158),(138948424,1919550)],
quote90 11937 128928121347 1965280821 148735670 1778592 0 0 0 0 0 0 [rt3,rt5,rt3,rt2,rt0,rt2,rt5,(127656752,2095816),rt0,rt2,rt13,rt0,rt0,rt0,rt1,rt3,rt0,rt2,rt0,rt1,(114739236,2346005),rt3,(169021910,1546786),(135312695,1974334),(139122037,1916934)] [rt248,rt248,rt248,rt248,rt248,rt248,(91506099,2982339),(91506099,2982339),rt1,rt1,rt1,rt421,rt421,rt421,rt0,rt421,rt421,rt421,rt3,rt421,rt421,(118201897,2277464),(119859737,2245613),(135312695,1974334),(139122037,1916934)],
quote90 11937 125880146937 823357623 135944316 1964816 0 0 0 0 0 0 [rt1,rt1,rt0,(243052032,1034567),rt1,(162034662,1626627),rt0,(118339593,2274818),rt3,rt5,rt2,rt0,rt1,rt0,rt5,rt13,rt0,rt1,rt5,(236548366,1071317),(111719884,2418041),rt3,(167230813,1567252),(134841190,1981439),(138799464,1921794)] [rt83,rt83,rt83,rt83,rt83,rt83,(84827427,3226971),(84827427,3226971),rt2,rt0,(247838040,1007523),rt422,rt422,rt422,(247838040,1007523),rt422,rt422,rt422,(247838040,1007523),rt422,rt422,(117237437,2295993),(118589603,2270015),(134841190,1981439),(138799464,1921794)],
quote90 11937 114550772757 5167797427 158655825 1665237 0 0 0 0 0 0 [rt3,rt2,rt2,rt0,rt2,rt0,rt1,(134882544,1980816),rt0,rt1,rt3,rt2,rt1,rt1,rt0,rt2,rt0,rt5,rt2,rt1,(117080852,2299001),rt3,(170410970,1530913),(135678364,1968824),(139372203,1913164)] [rt44,rt44,rt44,rt44,rt44,rt44,(96685649,2814062),(96685649,2814062),rt0,rt0,rt1,rt423,rt423,rt423,rt3,rt423,rt423,rt423,rt1,rt423,rt423,(113311145,2380077),(120844771,2226689),(135678364,1968824),(139372203,1913164)]]
private theorem success : checkAll p_22_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨26556218654526204,45027214365463536,40383210325267040,52611881350402960,35215882366929444,48936568505503696,47143565035567888,54621926488340736⟩,⟨26556218329366484,41629034126190240,35958572665470260,47567536275235744,32355100279636508,44832127971307712,40892590695140096,49905766199753024⟩,⟨24560568894627536,32150361300793436,32640094292215556,39968706331492152,30324891484755076,37984934572579360,36063080183487264,42423083514989512⟩,⟨17431844258207106,31364746051035896,32640089133622556,39210125540763512,27733439022946108,37192047761036128,36063075024894264,41764762222083120⟩,⟨14817900816270404,29563508887624428,31257515950063432,37576042293320920,25747343297559432,35336194618091092,34860958837065772,40273785917328288⟩,⟨13359676545867800,29563508252586988,27969592288267364,35973534977144156,24505360562375488,34680206968227872,32462252957097532,38909820199113896⟩,⟨12530411679282840,26547991551169048,27969586868593056,34484006590705780,23395206382531388,32306777492144032,32116658255205516,37461783143492096⟩,⟨12530409368222132,26547989240108340,26039687658868576,33492002399702984,22489804512866636,31826876352668740,30610908893294544,36540288232153712⟩,⟨7255828898209316,25162938132890580,24109784634102940,32315086189591684,18467747109237908,30486566867449768,28353043150390084,35105452464730236⟩,⟨7255828058512326,23145234844215404,24109783794405936,31390544329557920,18467746269540904,29132332815559884,28353042310693080,34344616772713212⟩,⟨7255827837200942,23145234622904020,24109783573094552,31390544108246536,18467746048229520,29132332594248500,28353042089381696,34344616551401828⟩,⟨6672366637456048,21177969228378256,24109778066322500,30489111106646148,18398168878175336,27811949705588376,28353036582609644,33602797063617764⟩,⟨6672363652619208,21177966243541416,21203539843341252,28937251142097988,17529587949581512,27320540759476716,26287196451698504,32363549022046780⟩,⟨6672363263328452,14508692545745888,15391068977761676,21558178593510036,13186697841505832,20082786514461916,19826919188041244,24973409566047600⟩,⟨10708159160,5447733760775563,7358210791252361,12805933843868764,8094724290172726,13595166792877576,15452924373265926,20953366875970776⟩]
private theorem credit : claim92 p_22_16_0_0_0 mn introIndices startCap (flat92 55817970387052304) qs92 = true := by decide +kernel
private theorem amount : price p_22_16_0_0_0 lg 55817970387052304 ≤ 105448907307787623 := by decide +kernel
theorem cert : Cert p_22_16_0_0_0 vx1 105448907307787623 := approve _ lg mn tickets _ success 55817970387052304 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_22_16_0_0_0 105448907307787623 ≤ 109663988032901840 := by decide +kernel
end p_22_16_0_0_0_v
namespace p_23_17_1_0_0_v
private def lg : Ledger := ⟨vx1,vx13,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![324814427259,31120599831,3131697744,194125389],
vx0,
![3852296340887,71319841041,36675868202,0],
vx0,
![0,139831733913,163608571,0],
![0,0,0,770312575],
vx0,
vx0,
vx0,
vx0,
![0,0,0,2210418164],
vx0,
vx0,
![0,0,53078336526,0],
![0,569523769334,74385766346,0],
![8927508122699,0,0,0],
![0,30859608802,5608597699,0],
![30506618134902,596303362162,25354154129,0],
vx12] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1758905137214,113673954097,16762258280,562668343]
  | some i => match i.val with
    | 1 => ![339162340583,51041107850,8669967094,546763034]
    | 3 => ![767455446163,58268899848,12751569893,270204070]
    | 4 => ![603370988662,54961502398,11187855111,351848656]
    | 5 => ![1614577631855,113686555495,15386827374,562667710]
    | 7 => ![1614577631855,113673954097,15573434266,562668343]
    | 9 => ![1683931275672,119357725243,18239490276,539186840]
    | 10 => ![1614577631855,113686555495,15386827374,562667710]
    | 12 => ![1731974728973,124274794135,16526379516,523319030]
    | 13 => ![1614577631855,113673954097,16578821642,562668343]
    | 15 => ![1981260594083,133297049287,19713930944,454386572]
    | 16 => ![2839560168672,128599147923,27060821118,392518413]
    | 17 => ![1614577631855,113673954097,15954821628,562668343]
    | 18 => ![1796805792672,113673954097,17276357992,562668343]
    | 23 => ![2096352617672,133830523141,19978107639,428218491]
    | 24 => ![1726252529672,126708184393,16451080152,525208856]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(187292045,1390867),rt2,(183619641,1421302),rt770,rt771,rt772,(156203735,1693256),(77137618,3562530),rt0,rt3,rt2,rt3,rt0,rt1,rt3,rt1,rt2,rt0,rt2,(240974344,1046307),rt848,rt3,rt384,rt126,rt135] [rt17,rt17,rt17,rt17,rt17,rt17,rt857,rt857,rt3,(276248044,901587),rt416,rt72,rt72,rt72,rt416,rt72,rt72,rt72,rt1,rt72,rt72,rt53,rt53,rt126,rt135],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt0,rt1,rt0,(203730361,1256759),rt773,rt836,rt1,(102332696,2650261),rt1,rt1,rt0,rt0,rt0,rt2,rt1,rt13,rt0,rt0,rt2,rt1,(106528405,2541901),rt1,(164151198,1602442),rt849,rt850] [rt80,rt80,rt80,rt80,rt80,rt80,rt858,rt858,rt0,rt0,rt348,rt112,rt112,rt112,rt348,rt112,rt112,rt112,rt348,rt112,rt112,(115579143,2327852),(116405733,2311972),rt849,rt850],
quote90 11937 54960708588 8041202323 169512903 1541175 169512903 1541175 124663394 2153325 99007514 2746713 [rt1,rt0,rt2,rt2,rt518,rt519,(187677337,1387674),(92680137,2941651),rt0,rt0,rt3,rt5,rt1,rt2,rt2,rt3,rt5,rt0,rt0,(243856971,1030019),(103400363,2619292),rt3,(162295625,1623645),rt851,rt852] [rt28,rt28,rt28,rt28,rt28,rt28,rt859,rt859,rt0,rt2,rt1,rt113,rt113,rt113,rt1,rt113,rt113,rt113,rt853,rt113,rt113,(114579964,2349805),(115089877,2337640),rt851,rt852],
quote90 11937 113685742759 5125785772 130396771 2048409 0 0 0 0 0 0 [rt5,rt6,rt10,rt6,rt6,(155422436,1702184),rt0,rt860,rt14,rt0,rt1,rt0,rt6,rt5,rt2,rt10,rt5,rt6,rt5,rt0,rt198,rt3,rt317,rt137,rt138] [rt4,rt4,rt4,rt4,rt4,rt4,rt424,rt424,rt0,rt5,rt0,rt15,rt15,rt15,rt1,rt15,rt15,rt15,rt0,rt15,rt15,(112975984,2388073),rt318,rt137,rt138],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt0,rt0,rt1,rt0,rt0,rt196,rt1,(115463726,2330070),rt0,rt0,rt1,rt1,rt1,rt1,rt0,rt0,rt0,rt2,rt0,rt235,rt198,rt3,rt317,rt137,rt138] [rt4,rt4,rt4,rt4,rt4,rt4,rt252,rt252,rt0,rt1,rt610,rt15,rt15,rt15,rt1,rt15,rt15,rt15,rt610,rt15,rt15,rt53,rt318,rt137,rt138],
quote90 11937 119356901545 4805813264 154571881 1711903 0 0 0 0 0 0 [rt1,rt2,rt2,rt0,rt2,(184237214,1416184),rt1,(131920862,2025443),rt5,rt3,rt0,rt3,rt2,rt13,rt1,rt2,rt1,rt2,rt3,(231751901,1098420),(111732535,2417740),rt3,(167238317,1567166),(134843166,1981409),(138800816,1921774)] [rt615,rt615,rt615,rt615,rt615,rt615,(84950754,3221938),(84950754,3221938),rt0,rt1,(247866103,1007365),rt425,rt425,rt425,rt1,rt425,rt425,rt425,(247866103,1007365),rt425,rt425,rt6,(118594925,2269913),(134843166,1981409),(138800816,1921774)],
quote90 11937 113685742759 5477802941 130396771 2048409 0 0 0 0 0 0 [rt2,rt0,rt3,(233133694,1090612),rt2,rt10,rt0,rt860,rt1,rt6,rt1,rt10,rt0,rt1,rt0,rt0,rt2,rt1,rt3,rt0,rt198,rt1,rt317,rt137,rt138] [rt4,rt4,rt4,rt4,rt4,rt4,rt424,rt424,rt0,rt2,rt2,rt15,rt15,rt15,rt5,rt15,rt15,rt15,rt0,rt15,rt15,(112975984,2388073),rt318,rt137,rt138],
quote90 11937 124273976226 4428334214 140053993 1902891 0 0 0 0 0 0 [rt1,rt5,rt1,rt1,rt2,(166933065,1570654),rt1,(121346104,2217057),rt1,rt5,rt3,rt1,rt1,rt0,rt1,rt1,rt1,rt0,rt1,(235367368,1077990),(112648417,2395888),rt1,(167781624,1560958),rt855,rt856] [rt157,rt157,rt157,rt157,rt157,rt157,rt861,rt861,rt1,rt3,rt0,rt114,rt114,rt114,rt776,rt114,rt114,rt114,rt0,rt114,rt114,(116729202,2305757),(118980204,2262511),rt855,rt856],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt0,rt5,rt2,rt2,rt5,rt78,rt10,rt6,rt26,rt0,rt10,rt5,rt5,rt6,rt0,rt6,rt2,rt2,rt0,rt235,rt198,rt2,rt317,rt137,rt138] [rt4,rt4,rt4,rt4,rt4,rt4,rt252,rt252,rt10,rt5,rt26,rt15,rt15,rt15,rt6,rt15,rt15,rt15,rt5,rt15,rt15,rt53,rt318,rt137,rt138],
quote90 11937 133296215496 4011978277 167067135 1569122 0 0 0 0 0 0 [rt5,rt2,rt2,rt10,rt0,rt0,rt1,rt14,rt2,rt0,rt2,rt0,rt10,rt0,rt6,rt2,rt2,rt2,rt2,rt0,(117400702,2292856),rt3,(170600707,1529198),(135728312,1968071),rt135] [rt616,rt616,rt616,rt616,rt616,rt616,(97524948,2789717),(97524948,2789717),rt0,rt1,rt2,rt426,rt426,rt426,rt5,rt426,rt426,rt426,rt5,rt426,rt426,(119584078,2250909),(120979320,2224104),(135728312,1968071),rt135],
quote90 11937 128598344836 1379987413 202924386 1261313 0 0 0 0 0 0 [rt1,rt2,rt5,rt1,rt0,rt1,rt1,(186373521,1398479),rt0,rt5,rt3,rt1,rt2,rt0,rt1,rt3,rt5,rt2,rt0,rt1,(133762976,1997686),rt3,(180306902,1448757),(138283459,1929570),(141154439,1886309)] [rt253,rt253,rt253,rt253,rt253,rt253,rt862,rt862,rt1,rt1,rt0,rt170,rt170,rt170,rt1,rt170,rt170,rt170,rt3,rt170,rt170,(118097547,2279468),(127862345,2091866),(138283459,1929570),(141154439,1886309)],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt5,rt10,rt5,rt10,rt6,rt27,rt1,(117817969,2284840),rt6,rt1,rt6,rt1,rt2,rt1,rt0,rt10,rt1,rt2,rt0,rt235,rt198,rt1,rt317,rt137,rt138] [rt4,rt4,rt4,rt4,rt4,rt4,rt252,rt252,rt0,rt1,rt0,rt15,rt15,rt15,rt1,rt15,rt15,rt15,rt2,rt15,rt15,rt53,rt318,rt137,rt138],
quote90 11937 113673112260 5399698681 146409743 1807120 0 0 0 0 0 0 [rt0,rt0,rt1,(261762947,952516),rt1,rt0,rt3,(125975601,2128115),rt3,rt1,rt0,rt3,rt0,rt3,rt3,rt1,rt1,rt2,rt5,rt235,(113884328,2366402),rt1,(168514773,1552581),(135179192,1976346),(139030703,1918310)] [rt254,rt254,rt254,rt254,rt254,rt254,rt863,rt863,rt1,(319837045,748331),rt3,rt171,rt171,rt171,rt1,rt171,rt171,rt171,rt3,rt171,rt171,rt53,(119500107,2252522),(135179192,1976346),(139030703,1918310)],
quote90 11937 133829682493 1695121914 169305922 1543540 0 0 0 0 0 0 [rt3,rt0,rt3,rt2,rt0,rt0,rt0,(142653065,1863727),rt1,rt5,rt3,rt2,rt1,rt1,rt0,rt3,rt2,rt2,rt1,(242393566,1038288),(119594768,2250704),rt3,(171902240,1518411),(136070939,1962908),(139640778,1909117)] [rt255,rt255,rt255,rt255,rt255,rt255,rt864,rt864,rt0,rt3,rt3,rt172,rt172,rt172,rt3,rt172,rt172,rt172,rt3,rt172,rt172,(119752881,2247666),(121902286,2206371),(136070939,1962908),(139640778,1909117)],
quote90 11937 126707360833 769463658 139415863 1912506 0 0 0 0 0 0 [rt3,rt3,(322570139,738722),(249258737,999496),(225357219,1134554),rt2,rt0,(120881293,2225987),rt1,rt0,rt2,rt0,rt2,rt2,rt1,rt3,rt1,rt1,rt0,(237156607,1067880),(112539330,2398491),rt3,(167716913,1561698),(134969156,1979510),(138887010,1920475)] [rt256,rt256,rt256,rt256,rt256,rt256,rt865,rt865,rt2,rt2,rt866,rt173,rt173,rt173,rt1,rt173,rt173,rt173,rt866,rt173,rt173,(117499189,2290964),(118934315,2263392),(134969156,1979510),(138887010,1920475)],
quote90 11937 113673112260 2742779795 142052965 1872770 0 0 0 0 0 0 [rt2,rt0,rt2,rt5,rt1,rt2,rt2,(122802146,2189083),rt1,rt2,rt3,rt2,rt1,rt2,rt0,rt1,rt1,rt2,rt0,rt235,(113161809,2383640),(272135998,916045),(168086171,1557478),(135066362,1978046),(138953512,1919473)] [rt79,rt79,rt79,rt79,rt79,rt79,rt867,rt867,rt0,rt0,rt3,rt174,rt174,rt174,rt1,rt174,rt174,rt174,rt1,rt174,rt174,rt53,(119196169,2258362),(135066362,1978046),(138953512,1919473)]]
private theorem success : checkAll p_23_17_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨20216590217429064,38687585928366392,34043581888169904,46272252913305832,28876253929832304,42596940068406560,40803936598470744,48282298051243592⟩,⟨20216589892269344,35289405689093104,29618944228373116,41227907838138600,26015471842539368,38492499534210584,34552962258042944,43566137762655872⟩,⟨11091269172425116,26633862884734128,26300465856985740,33629077896262344,23985263049525256,31645306137349540,29723451748257440,36083455079759696⟩,⟨11091266212205236,25025065136748932,26300462896765860,32870499303906816,21393386532008472,30852421524179428,29723448788037560,35425135985226420⟩,⟨8478273446733259,23223881518087180,24917802052422088,31236399578875592,19407715928022284,28996501337163088,28521331467528528,33934152555846436⟩,⟨7019793116280404,23223880328902336,21629895142099480,29633894777533072,18165732638690936,28340520623083256,26122617167221652,32570174947312216⟩,⟨6189770091216999,20208318384950932,21629892029196552,28144358100188464,17055131943445090,25967104325925920,25777020052386248,31122141397287404⟩,⟨6189768396919639,20208316690653572,19699875092651748,27152351441486412,16149683428128724,25487203803213976,24271206740152952,30200642683437904⟩,⟨916181827707286,18226994052827080,17204053407654136,23424761812577768,12128100038735878,24099176353150728,22013319400357680,28765797554275928⟩,⟨916180652476014,16276478824061186,17204052232422864,22723835746650876,12128098863504606,22694739793631536,22013318225126408,28004953770152456⟩,⟨916179560847034,16276477732432206,17204051140793884,22723834655021896,12128097771875626,22694738702002556,22013317133497428,28004952678523476⟩,⟨332701648015052,14374719906901252,17204044517459188,22040426263258968,12058503888734340,21386481296842624,22013310510162732,27263124511518892⟩,⟨332693838583451,14374712097469652,14392146229786900,20762800727767752,11189918135545756,20867083754822776,19912537002045696,25874722430119748⟩,⟨332693342239413,8625624415422201,8768364776961480,14342964778345224,6847027920416794,13593282949564158,13361439286245602,18230524793848008⟩,⟨3784496578,4710704331130491,4447995427688827,9158695974322740,5109871872979671,9867774938727314,9557863516171920,14315766581919560⟩]
private theorem credit : claim92 p_23_17_1_0_0 mn introIndices startCap (flat92 49478346499988800) qs92 = true := by decide +kernel
private theorem amount : price p_23_17_1_0_0 lg 49478346499988800 ≤ 99072806401475026 := by decide +kernel
theorem cert : Cert p_23_17_1_0_0 vx1 99072806401475026 := approve _ lg mn tickets _ success 49478346499988800 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_23_17_1_0_0 99072806401475026 ≤ 102670091186740727 := by decide +kernel
end p_23_17_1_0_0_v
namespace p_23_1_1_0_0_v
private def lg : Ledger := ⟨vx1,vx13,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![324814427259,31120599831,3131697744,194125389],
vx0,
![3852296340887,32149246916,32123206018,0],
![0,0,4716270755,0],
![0,179002328037,0,0],
![0,0,0,770312575],
vx0,
![0,0,10256815,0],
vx0,
vx0,
vx0,
![0,0,0,2088462176],
vx0,
![0,0,53068079711,0],
vx0,
![12218915528761,635943319029,79900209178,0],
![0,18557660703,1784033696,0],
![29799712010230,542185760566,35705430685,0],
vx5] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1758905137214,113673988163,16762258280,562668576]
  | some i => match i.val with
    | 1 => ![339162340583,51041107850,8669967094,546763034]
    | 3 => ![767455450922,58268901927,12751569893,270204070]
    | 4 => ![603370988662,54961502399,11187855111,351848656]
    | 5 => ![1614577593902,113686647383,15386827374,562667710]
    | 7 => ![1614577598206,113673988163,15573434266,562668576]
    | 9 => ![1692018045672,116214247079,17339548092,536515950]
    | 10 => ![1614577593902,113686647383,15386827374,562667710]
    | 12 => ![1731974728973,124274769611,16526379516,523319030]
    | 13 => ![1614577596639,113673988163,16578821642,562668576]
    | 15 => ![1982211011142,131659549291,19828536450,454170302]
    | 16 => ![2839560168672,128599271944,27060821186,395841141]
    | 17 => ![1614577596639,113673988163,15954821628,562668576]
    | 18 => ![1796805792672,113673988163,17276357992,562668576]
    | 23 => ![2096352617672,131916658399,19978107639,428218491]
    | 24 => ![1726252529672,125854341287,16451080334,525208856]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt832,rt2,rt770,rt771,rt772,(156203735,1693256),(77137618,3562530),rt2,rt1,rt0,rt3,rt0,rt1,rt3,rt2,rt0,rt0,rt2,(240974344,1046307),rt848,rt1,rt834,rt127,rt94] [rt17,rt17,rt17,rt17,rt17,rt17,rt857,rt857,rt3,(276248044,901587),rt0,rt72,rt72,rt72,rt416,rt72,rt72,rt72,rt416,rt72,rt72,rt93,rt93,rt127,rt94],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt0,rt1,rt0,(203730361,1256759),rt773,rt836,(207223767,1237019),(102332696,2650261),rt0,rt0,rt1,rt2,rt1,rt0,rt1,rt3,rt0,rt2,rt0,(246288867,1016277),(106528405,2541901),rt3,(201372524,1274174),rt309,rt310] [rt80,rt80,rt80,rt80,rt80,rt80,rt858,rt858,rt0,rt0,rt348,rt112,rt112,rt112,rt348,rt112,rt112,rt112,rt348,rt112,rt112,(119102733,2260157),(119365662,2255105),rt309,rt310],
quote90 11937 54960708588 8041202323 169512903 1541175 169512903 1541175 124663394 2153325 99007514 2746713 [rt1,rt0,rt2,rt0,rt518,rt519,(187677337,1387674),(92680137,2941651),rt2,rt1,rt3,rt2,rt0,rt0,rt2,rt2,rt2,rt1,rt1,(243856971,1030019),(103400363,2619292),rt3,(199516951,1289552),rt592,rt593] [rt28,rt28,rt28,rt28,rt28,rt28,rt859,rt859,rt2,rt2,rt1,rt113,rt113,rt113,rt853,rt113,rt113,rt113,rt853,rt113,rt113,(118103554,2279353),(118265752,2276237),rt592,rt593],
quote90 11937 113685742759 5125785772 130396771 2048409 0 0 0 0 0 0 [rt6,rt10,rt6,rt10,rt6,(155422436,1702184),rt0,rt860,rt5,rt0,rt1,rt0,rt14,rt5,rt5,rt5,rt14,rt5,rt6,rt2,rt198,rt1,rt1,rt81,rt82] [rt4,rt4,rt4,rt4,rt4,rt4,rt424,rt424,rt2,rt2,rt1,rt15,rt15,rt15,rt2,rt15,rt15,rt15,rt0,rt15,rt15,(116499375,2310173),rt197,rt81,rt82],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt2,rt2,rt3,rt5,rt0,rt196,rt0,(115463726,2330070),rt1,rt2,rt2,rt3,rt2,rt3,rt2,rt2,rt1,rt0,rt1,rt235,rt198,rt1,rt347,rt81,rt82] [rt4,rt4,rt4,rt4,rt4,rt4,rt252,rt252,rt0,rt0,rt610,rt15,rt15,rt15,rt1,rt15,rt15,rt15,rt610,rt15,rt15,rt93,rt197,rt81,rt82],
quote90 11937 116213441580 4920445484 146945252 1799051 0 0 0 0 0 0 [rt5,rt1,rt2,rt0,rt0,(175146889,1491521),rt0,(126365663,2120621),rt0,rt3,rt0,rt3,rt5,rt1,rt1,rt2,rt3,rt2,rt3,(229440552,1111480),(111886698,2414062),rt3,(204551094,1252121),(142561269,1865110),(143277066,1854324)] [rt617,rt617,rt617,rt617,rt617,rt617,(85292749,3207981),(85292749,3207981),rt1,rt3,(248208098,1005432),rt427,rt427,rt427,(248208098,1005432),rt427,rt427,rt427,(248208098,1005432),rt427,rt427,(117439061,2292119),(121249793,2218907),(142561269,1865110),(143277066,1854324)],
quote90 11937 113685742759 5477802941 130396771 2048409 0 0 0 0 0 0 [rt10,rt0,rt0,rt0,rt2,rt5,rt0,rt860,rt0,rt14,rt0,rt6,rt0,rt2,rt1,rt2,rt0,rt0,rt1,rt2,rt198,rt2,rt347,rt81,rt82] [rt4,rt4,rt4,rt4,rt4,rt4,rt424,rt424,rt1,rt0,rt1,rt15,rt15,rt15,rt0,rt15,rt15,rt15,rt1,rt15,rt15,(116499375,2310173),rt197,rt81,rt82],
quote90 11937 124273976226 4428334214 140053993 1902891 0 0 0 0 0 0 [rt1,rt2,rt2,rt2,rt2,(166933065,1570654),rt1,(121346104,2217057),rt0,rt0,rt3,rt1,rt13,rt1,rt0,rt1,rt0,rt3,rt0,(235367368,1077990),(112648417,2395888),rt1,rt1,(142680220,1863318),(143358444,1853098)] [rt157,rt157,rt157,rt157,rt157,rt157,rt861,rt861,rt3,rt3,rt1,rt114,rt114,rt114,rt776,rt114,rt114,rt114,rt1,rt114,rt114,(120435608,2234549),(121517635,2213761),(142680220,1863318),(143358444,1853098)],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt1,rt6,rt5,rt6,rt2,rt78,rt6,rt6,rt2,rt1,rt2,rt5,rt2,rt10,rt1,rt14,rt6,rt1,rt0,rt1,rt198,rt0,rt6,rt81,rt82] [rt4,rt4,rt4,rt4,rt4,rt4,rt252,rt252,rt6,rt2,rt14,rt15,rt15,rt15,rt5,rt15,rt15,rt15,rt5,rt15,rt15,rt93,rt197,rt81,rt82],
quote90 11937 131658646662 4075084302 168038374 1558024 0 0 0 0 0 0 [rt5,rt5,rt2,rt2,rt5,(200288185,1283161),rt1,rt10,rt2,rt0,rt0,rt0,rt10,rt1,rt6,rt0,rt6,rt6,rt10,rt1,(117418822,2292508),rt3,rt0,(143425170,1852093),rt94] [rt618,rt618,rt618,rt618,rt618,rt618,(97565144,2788551),(97565144,2788551),rt2,rt1,rt0,rt428,rt428,rt428,rt1,rt428,rt428,rt428,rt0,rt428,rt428,(123180898,2181807),(123195047,2181535),(143425170,1852093),rt94],
quote90 11937 128598344836 1379987413 229328922 1112111 0 0 0 0 0 0 [rt3,rt0,rt0,rt1,rt2,rt0,rt0,(186373521,1398479),rt2,rt2,rt3,rt2,rt5,rt0,rt1,rt3,rt2,rt0,rt1,(238547025,1060023),(133762976,1997686),(315972332,761919),rt1,(145977488,1813634),(145614219,1819107)] [rt253,rt253,rt253,rt253,rt253,rt253,rt862,rt862,rt0,rt0,rt1,rt170,rt170,rt170,rt1,rt170,rt170,rt170,rt1,rt170,rt170,(122043215,2203664),(128942124,2071122),(145977488,1813634),(145614219,1819107)],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt0,rt6,rt2,rt2,rt2,rt27,rt0,(117817969,2284840),rt5,rt0,rt6,rt2,rt0,rt0,rt1,rt2,rt2,rt1,rt5,rt235,rt198,rt1,rt0,rt81,rt82] [rt4,rt4,rt4,rt4,rt4,rt4,rt252,rt252,rt0,rt5,rt5,rt15,rt15,rt15,rt1,rt15,rt15,rt15,rt0,rt15,rt15,rt93,rt197,rt81,rt82],
quote90 11937 113673112260 5399698681 146409743 1807120 0 0 0 0 0 0 [rt0,rt1,rt0,rt0,rt2,rt0,rt1,(125975601,2128115),rt3,rt3,rt1,rt3,rt0,rt1,rt3,rt3,rt1,rt2,rt2,rt235,(113884328,2366402),(300515044,816266),(205736099,1245425),(142873221,1860410),(143490483,1851109)] [rt254,rt254,rt254,rt254,rt254,rt254,rt863,rt863,rt3,rt3,rt3,rt171,rt171,rt171,rt1,rt171,rt171,rt171,rt1,rt171,rt171,rt93,(121952217,2205412),(142873221,1860410),(143490483,1851109)],
quote90 11937 131915730615 1800613029 169305922 1543540 0 0 0 0 0 0 [rt3,rt0,rt1,rt1,rt0,rt0,rt1,(142653065,1863727),rt1,rt2,rt3,rt5,rt2,rt1,rt2,rt3,rt2,rt0,rt2,rt1,(119594768,2250704),(304783210,801260),(209123566,1226284),(143764968,1846973),(144100558,1841916)] [rt255,rt255,rt255,rt255,rt255,rt255,rt864,rt864,rt0,rt0,rt1,rt172,rt172,rt172,(265307587,940053),rt172,rt172,rt172,rt3,rt172,rt172,(123276471,2179971),(123960173,2166835),(143764968,1846973),(144100558,1841916)],
quote90 11937 125853433259 825098051 139415863 1912506 0 0 0 0 0 0 [rt3,rt3,rt1,(249258737,999496),rt1,rt5,rt1,(120881293,2225987),rt1,rt0,rt3,rt0,rt0,rt2,rt2,rt3,rt0,rt0,rt0,(236528724,1071428),(112539330,2398491),(299211288,820850),(204938239,1249934),(142663185,1863575),(143346790,1853274)] [rt256,rt256,rt256,rt256,rt256,rt256,rt865,rt865,rt0,rt0,rt866,rt173,rt173,rt173,rt1,rt173,rt173,rt173,rt866,rt173,rt173,(121022779,2223269),(121479277,2214498),(142663185,1863575),(143346790,1853274)],
quote90 11937 113673112260 2742779795 142052965 1872770 0 0 0 0 0 0 [rt1,rt0,rt0,rt2,rt2,(169315678,1543429),rt1,(122802146,2189083),rt0,rt1,rt1,rt5,rt1,rt2,rt1,rt0,rt2,rt0,rt0,rt235,(113161809,2383640),rt1,(205307497,1247847),rt837,rt838] [rt79,rt79,rt79,rt79,rt79,rt79,rt867,rt867,rt1,rt1,rt3,rt174,rt174,rt174,rt3,rt174,rt174,rt174,(251036787,990229),rt174,rt174,rt93,(121698158,2210293),rt837,rt838]]
private theorem success : checkAll p_23_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨20216618627825000,38687614338762328,34043610298565844,46272281323701768,28876282340228240,42596968478802496,40803965008866688,48282326461639536⟩,⟨20216618275481872,35289434072305628,29618972611585644,41227936221351136,26015500225751896,38492527917423104,34552990641255476,43566166145868408⟩,⟨11091297555637642,26633891267946668,26300494240198280,33629106279474884,23985291432737784,31645334520562080,29723480131469980,36083483462972224⟩,⟨11091287912302942,25025086836846648,26300484596863580,32870521004004536,21393408232106192,30852443224277144,29723470488135280,35425157685324136⟩,⟨8478292226806329,23223900298160352,24917820832495260,31236418358948760,19407734708095356,28996520117236260,28521350247601704,33934171335919612⟩,⟨7019812204949071,23223899417571080,21629914230768204,29633913866201808,18165751727359604,28340539711751996,26122636255890372,32570194035980956⟩,⟨6189782165045076,20208330458778996,21629904103024612,28144370174016536,17055144017273146,25967116399753980,25777032126214304,31122153471115476⟩,⟨6189781446606724,20208329740340644,19699888142338816,27152364491173492,16149696477815788,25487216852901048,24271219789840016,30200655733124988⟩,⟨916191484658165,18227003709778080,17204063064605098,23424771469528728,12128109695686852,24102692488252096,22013329057308632,28765807211226892⟩,⟨916189786288241,16276487957873516,17204061366235174,22723844880463184,12128107997316928,22694748927443868,22013327358938708,28004962903964768⟩,⟨916187464567905,16276485636153180,17204059044514838,22723842558742848,12128105675596592,22694746605723532,22013325037218372,28004960582244432⟩,⟨332706637283639,14374724896169844,17204049506727774,22040431252527556,12058508878002928,21386486286111228,22013315499431308,27263129500787480⟩,⟨332695603428639,14374713862314844,14392147994632084,20762802492612936,11189919900390944,20867085519667976,19912538766890872,25874724194964936⟩,⟨332695107084625,8625626180267418,8768366541806689,14342966543190414,6847029685262006,13593284714409376,13361441051090808,18230526558693232⟩,⟨5544207210,4710706090841124,4447997187399459,9158697734033372,5109873632690303,9867776698437946,9557865275882552,14315768341630192⟩]
private theorem credit : claim92 p_23_1_1_0_0 mn introIndices startCap (flat92 49478374910384736) qs92 = true := by decide +kernel
private theorem amount : price p_23_1_1_0_0 lg 49478374910384736 ≤ 101298485726881473 := by decide +kernel
theorem cert : Cert p_23_1_1_0_0 vx1 101298485726881473 := approve _ lg mn tickets _ success 49478374910384736 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_23_1_1_0_0 101298485726881473 ≤ 104895770512147174 := by decide +kernel
end p_23_1_1_0_0_v
namespace p_23_23_7_0_0_v
private def lg : Ledger := ⟨vx1,![247967995399,46540120715,176260917,450245449],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![163780746368,25744240805,2484131640,257139819],
vx0,
![3804471946236,25428667449,57412675889,0],
vx0,
![0,229901070939,0,0],
![31404886396,0,108056846717,2920391000],
vx0,
vx0,
![0,14310003681,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
![0,538109403666,0,0],
![9500481209319,0,0,0],
![0,12963489467,1675112996,0],
![30506618134902,476026742616,29287638832,0],
![22856032845581,116475296459,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1150808796801,94560447988,17339097368,522612062]
  | some i => match i.val with
    | 1 => ![339162324337,51041149012,8669966989,546762984]
    | 3 => ![693581342799,59423138920,14009949254,259446018]
    | 4 => ![554279421710,53828834459,11911107575,328445965]
    | 5 => ![1021234710198,91976511676,15386820456,562667710]
    | 7 => ![1082221329198,91976528753,15573434342,562667710]
    | 9 => ![1073911655235,99509354002,16191171654,534586252]
    | 10 => ![1063100678979,91976511676,15386820456,562667710]
    | 12 => ![1236701776785,96709147186,18633235650,491526467]
    | 13 => ![1152087192198,92055191998,16578821748,558855897]
    | 15 => ![1295517130198,108653686828,19519396792,439162232]
    | 16 => ![1812787732509,118380581758,22553509290,376310788]
    | 17 => ![1108724527198,92955036766,16199917502,545838227]
    | 18 => ![1164821983947,94903659472,17550232246,517647882]
    | 23 => ![1222464257937,106802252446,18418721302,465844788]
    | 24 => ![1063724377198,102779231212,16027007214,539905782]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(176924507,1476789),rt5,(173455389,1505539),(134033703,1993606),(121181161,2220226),(89355776,3056863),(141629448,1879151),(69940439,3938653),rt0,rt2,rt1,rt1,rt2,rt0,rt2,rt0,rt1,rt0,rt0,(237805261,1064215),(87440671,3123235),rt1,rt384,rt126,rt135] [rt619,rt619,rt619,rt619,rt619,rt619,rt39,rt39,rt1,rt0,rt1,rt429,rt429,rt429,rt1,rt429,rt429,rt429,rt3,rt429,rt429,rt53,rt53,rt126,rt135],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt0,(228809788,1115045),rt0,(214942524,1193403),(194331602,1332526),(143294990,1854054),(208379226,1230490),(102903292,2633710),rt1,rt1,rt2,rt3,rt0,rt1,rt0,rt0,rt0,rt0,rt5,rt3,(94197168,2889075),rt1,(163315780,1611988),(133810562,1996969),(138094376,1932419)] [rt620,rt620,rt620,rt620,rt620,rt620,(73762507,3729881),(73762507,3729881),rt0,rt0,rt13,rt430,rt430,rt430,rt0,rt430,rt430,rt430,rt1,rt430,rt430,(115813307,2323353),(115813307,2323353),(133810562,1996969),(138094376,1932419)],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [rt1,rt2,rt1,rt0,(165580346,1586112),(122094569,2202677),rt0,(89947480,3036356),rt0,rt5,rt1,rt1,rt0,rt3,rt0,rt1,rt0,rt0,rt0,rt1,(91541576,2981110),rt3,(161740468,1629989),(133395862,2003217),(137810665,1936694)] [rt621,rt621,rt621,rt621,rt621,rt621,(64475597,4287246),(64475597,4287246),rt1,rt2,rt3,rt431,rt431,rt431,rt1,rt431,rt431,rt431,rt3,rt431,rt431,(114696194,2347032),(114696194,2347032),(133395862,2003217),(137810665,1936694)],
quote90 11937 91975669838 5896726121 124540803 2155680 0 0 0 0 0 0 [rt6,rt6,rt5,rt5,rt10,(155422367,1702185),rt2,(110314467,2451572),rt5,rt5,rt0,rt5,rt10,rt2,rt2,rt5,rt5,rt6,rt2,rt0,(95716260,2842181),rt3,(164216914,1601691),rt126,(138256668,1929973)] [rt4,rt4,rt4,rt4,rt4,rt4,rt868,rt868,rt1,rt0,rt0,rt432,rt432,rt432,rt0,rt432,rt432,rt432,rt2,rt432,rt432,rt53,(116452335,2311076),rt126,(138256668,1929973)],
quote90 11937 91975669838 6099475411 131978186 2024579 0 0 0 0 0 0 [rt2,rt1,rt1,rt1,rt0,rt196,rt1,(111466405,2424089),rt0,rt0,rt0,rt3,rt2,rt0,rt0,rt3,rt0,rt1,rt0,rt3,(96878882,2808457),rt3,(164906589,1593811),(134229340,1990658),(138380877,1928102)] [rt4,rt4,rt4,rt4,rt4,rt4,(79900667,3431382),(79900667,3431382),rt0,rt1,rt3,rt433,rt433,rt433,rt13,rt433,rt433,rt433,rt3,rt433,rt433,rt53,(116941409,2301680),(134229340,1990658),(138380877,1928102)],
quote90 11937 99508466486 5529624033 130964827 2039849 0 0 0 0 0 0 [rt1,rt2,rt0,rt0,rt1,(163547127,1609345),rt2,(115279598,2333607),rt1,rt1,rt0,rt2,rt0,rt5,rt0,rt2,rt13,rt5,rt0,rt3,(96720473,2813052),rt3,(164812619,1594884),(134204603,1991031),(138363953,1928357)] [rt622,rt622,rt622,rt622,rt622,rt622,(82634018,3316484),(82634018,3316484),rt0,rt1,rt3,rt434,rt434,rt434,rt3,rt434,rt434,rt434,rt0,rt434,rt434,(115758384,2324409),(116874772,2302961),(134204603,1991031),(138363953,1928357)],
quote90 11937 91975669838 6184169404 129646404 2059715 0 0 0 0 0 0 [rt6,rt1,rt5,rt0,rt2,rt5,rt0,(110314467,2451572),rt0,rt2,rt0,rt5,rt5,rt0,rt2,rt0,rt2,rt0,rt1,rt3,(96514375,2819030),rt0,(164690361,1596281),(134172419,1991516),(138341934,1928688)] [rt4,rt4,rt4,rt4,rt4,rt4,rt868,rt868,rt0,rt0,rt14,rt435,rt435,rt435,rt10,rt435,rt435,rt435,rt10,rt435,rt435,rt53,(116788073,2304626),(134172419,1991516),(138341934,1928688)],
quote90 11937 96708338743 5475933751 150817281 1754806 0 0 0 0 0 0 [rt2,rt2,rt0,rt1,rt0,rt2,rt0,(130354067,2049052),rt0,rt1,rt1,rt0,rt13,rt2,rt0,rt5,rt0,rt13,rt1,rt2,(99823838,2723034),(269816552,924200),(166653553,1573848),(134689227,1983729),(138695501,1923361)] [rt623,rt623,rt623,rt623,rt623,rt623,(93439611,2915329),(93439611,2915329),rt1,rt5,rt0,rt436,rt436,rt436,rt1,rt436,rt436,rt436,rt5,rt436,rt436,(114804792,2344441),(118180247,2277880),(134689227,1983729),(138695501,1923361)],
quote90 11937 92054330911 6261551373 140498418 1896194 0 0 0 0 0 0 [rt1,rt6,rt10,rt2,rt10,rt78,rt2,rt6,rt5,rt0,rt6,rt5,rt0,rt2,rt1,rt5,rt6,rt2,rt2,rt5,(98210778,2769824),rt0,(165696677,1584782),rt126,(138523170,1925958)] [rt26,rt26,rt26,rt26,rt26,rt26,(84349284,3246484),(84349284,3246484),rt6,rt14,rt1,rt437,rt437,rt437,rt2,rt437,rt437,rt437,rt0,rt437,rt437,(113001568,2387463),(117501690,2290916),rt126,(138523170,1925958)],
quote90 11937 108652844802 4961645328 157989869 1672846 0 0 0 0 0 0 [rt5,rt26,rt10,rt5,rt0,rt0,rt0,rt6,rt1,rt0,rt2,rt3,rt2,rt1,rt2,rt5,rt10,rt6,rt10,rt2,(100945067,2690512),rt3,(167318673,1566248),(134864319,1981090),(138815288,1921556)] [rt624,rt624,rt624,rt624,rt624,rt624,(97360678,2794482),(97360678,2794482),rt2,rt0,rt0,rt438,rt438,rt438,rt1,rt438,rt438,rt438,rt0,rt438,rt438,(118651908,2268818),(118651908,2268818),(134864319,1981090),(138815288,1921556)],
quote90 11937 118379679938 1989483113 191131364 1359049 0 0 0 0 0 0 [rt13,rt0,rt1,rt1,rt3,rt2,rt3,rt2,rt2,rt0,rt2,rt3,rt0,rt3,rt1,rt1,rt1,rt5,rt3,rt3,(110806109,2439842),rt3,(173168300,1507919),(136404228,1957886),(139868792,1905681)] [rt625,rt625,rt625,rt625,rt625,rt625,(110785954,2440323),(110785954,2440323),rt0,rt0,rt3,rt439,rt439,rt439,rt3,rt439,rt439,rt439,rt1,rt439,rt439,(121729736,2209687),(122800096,2189123),(136404228,1957886),(139868792,1905681)],
quote90 11937 92954168219 6110840699 135210282 1975877 0 0 0 0 0 0 [rt0,rt5,rt2,rt5,rt2,rt2,rt1,(115333585,2332570),rt10,rt0,rt5,rt0,rt1,rt5,rt0,rt6,rt5,rt2,rt0,rt2,(97384129,2793802),rt2,(165206304,1590386),(134308240,1989469),(138434855,1927288)] [rt626,rt626,rt626,rt626,rt626,rt626,(82672716,3314905),(82672716,3314905),rt10,rt2,rt2,rt440,rt440,rt440,rt5,rt440,rt440,rt440,rt0,rt440,rt440,(113350215,2379145),(117153948,2297597),(134308240,1989469),(138434855,1927288)],
quote90 11937 94902787284 6022870338 142051454 1872792 0 0 0 0 0 0 [rt1,rt1,rt2,rt3,rt1,rt0,rt1,(123668861,2172432),rt1,rt0,rt5,rt0,rt0,rt0,rt3,rt0,rt1,rt0,rt1,rt3,(98453551,2762782),rt3,(165840691,1583137),(134475242,1986953),(138549106,1925567)] [rt627,rt627,rt627,rt627,rt627,rt627,(88647560,3081408),(88647560,3081408),rt5,rt0,rt3,rt441,rt441,rt441,rt1,rt441,rt441,rt441,rt3,rt441,rt441,(114105220,2361132),(117603816,2288954),(134475242,1986953),(138549106,1925567)],
quote90 11937 106801429168 3184835733 149081003 1774646 0 0 0 0 0 0 [rt3,rt0,rt1,(279071481,891660),rt1,rt0,rt1,(129029904,2069435),rt2,rt1,rt1,rt1,rt0,rt3,rt1,rt2,rt0,rt2,rt1,rt3,(99552420,2730907),rt1,(166492547,1575688),(134646842,1984367),(138666504,1923798)] [rt628,rt628,rt628,rt628,rt628,rt628,(92490432,2948225),(92490432,2948225),rt0,rt0,rt13,rt442,rt442,rt442,rt1,rt442,rt442,rt442,rt3,rt442,rt442,(118066071,2280073),(118066071,2280073),(134646842,1984367),(138666504,1923798)],
quote90 11937 102778393553 2328464217 129722473 2058569 0 0 0 0 0 0 [rt3,rt3,rt3,(242833389,1035803),(219548000,1167379),rt5,rt1,(114266237,2357290),rt1,rt3,rt0,rt1,rt0,rt2,rt0,rt1,rt3,rt1,rt2,rt3,(96526266,2818685),rt1,(164697415,1596201),(134174275,1991488),(138343205,1928669)] [rt629,rt629,rt629,rt629,rt629,rt629,(81907626,3346128),(81907626,3346128),rt0,rt1,rt3,rt443,rt443,rt443,rt3,rt443,rt443,rt443,rt1,rt443,rt443,(116793076,2304530),(116793076,2304530),(134174275,1991488),(138343205,1928669)],
quote90 11937 94559613227 3806482453 140342529 1898543 0 0 0 0 0 0 [rt1,rt0,rt3,rt1,rt1,rt0,rt2,(122365559,2197471),rt0,rt1,rt1,rt3,rt2,rt3,rt2,rt0,rt0,rt2,rt5,rt3,(98186409,2770530),rt3,(165682221,1584948),(134433525,1987582),(138520566,1925997)] [rt630,rt630,rt630,rt630,rt630,rt630,(87713335,3113785),(87713335,3113785),rt1,rt0,rt13,rt444,rt444,rt444,rt1,rt444,rt444,rt444,rt3,rt444,rt444,(113972255,2364304),(117491439,2291113),(134433525,1987582),(138520566,1925997)]]
private theorem success : checkAll p_23_23_7_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨13831272437260704,32302268148198028,27658264108001540,39886935133137472,22490936149663940,36211622288238192,34418618818302384,41896980271075232⟩,⟨13831271156150740,28904086952974496,23233625492254512,34842589102019996,19630153106420760,32107180798091968,28167643521924340,37180819026537264⟩,⟨10115642082807236,22050017268133452,19915147294146952,27243759333423552,17619873833197398,25259987574510748,23338133185418660,29698136516920900⟩,⟨10115636438716700,20814699104860028,19915141650056416,26485178057197368,17392010399915992,24469163139652688,23338127541328124,29039814738516972⟩,⟨7540450985563465,19326623466523408,19024269617919024,25086205985993848,15719981543908228,23136041856091408,22360888112443980,27597724128892136⟩,⟨7475711016822749,19326618732162960,16727501157087514,23934284747739360,14790484700645014,22703148668371004,20543474688548144,26390485418127004⟩,⟨5364702882837492,17121174581792124,16727494989616318,22593105849272412,13906558519532124,20914496242918244,20249932095579976,25093954375927020⟩,⟨5037253750099760,16561177268574882,15307143078269698,21909111542838108,12956441648649132,20551717005223632,19111185465382640,24349651905596360⟩,⟨121653980819800,15930091118674690,13840005290893826,20984116144333176,9872564527624098,19574457974794564,17326422194251762,23193284369176532⟩,⟨121653676206912,14148858460500688,13706971857733752,20179145602713036,9872564223011210,18481286577542752,17326421889638874,22532229171614376⟩,⟨121653522243784,14148858306537560,13706971703770624,20179145448749908,9872564069048082,18481286423579624,17326421735675746,22532229017651248⟩,⟨121643778855660,12412147018427350,13706961960382500,19377818955983392,9872554325659958,17415434864868546,17326411992287622,21887690753637584⟩,⟨121633683550494,12412136923122184,11442732168156194,18216863537752216,9150254560221140,17044810855012182,15740287832713278,20925605333232488⟩,⟨121633520577875,7380155361339414,6914292611341293,12218100072089710,5538806046580261,11239633643865180,10628281660982800,14971215780002068⟩,⟨3400167238,4312898789147748,3342768742993631,7655664131974141,4094226566216474,8455948853385271,7436991909042866,11798714196211662⟩]
private theorem credit : claim92 p_23_23_7_0_0 mn introIndices startCap (flat92 43093037222173152) qs92 = true := by decide +kernel
private theorem amount : price p_23_23_7_0_0 lg 43093037222173152 ≤ 84861698669675547 := by decide +kernel
theorem cert : Cert p_23_23_7_0_0 vx1 84861698669675547 := approve _ lg mn tickets _ success 43093037222173152 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_23_23_7_0_0 84861698669675547 ≤ 88458983454941248 := by decide +kernel
end p_23_23_7_0_0_v
namespace p_23_3_1_0_0_v
private def lg : Ledger := ⟨vx1,vx16,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![404182467252,53261469574,2406452918,276570525],
vx0,
![3357142967295,16720921716,40368687996,0],
![0,46316741954,0,0],
![617143118399,0,0,0],
![0,136274915248,0,720591612],
vx0,
![0,0,0,2055738004],
vx0,
![0,0,49642280246,0],
vx0,
vx0,
vx0,
vx0,
![0,635421731869,80972988529,0],
![12218915528761,0,0,0],
![0,11858704696,0,0],
![29799712010230,539104430027,37489464380,0],
vx5] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1467543552773,104553469739,16762255188,555292730]
  | some i => match i.val with
    | 1 => ![339162340582,51041102788,8669967013,546762948]
    | 3 => ![738978220800,59395497884,13236652567,259662526]
    | 4 => ![598187407800,55423529890,11628541504,306567903]
    | 5 => ![1347123775872,103893701615,15386824228,562668575]
    | 7 => ![1347123775872,103893701615,15573434336,562668575]
    | 9 => ![1393080057413,112046200307,15911735692,543900992]
    | 10 => ![1347123775872,103893701615,15386824228,562668575]
    | 12 => ![1416999081683,114023959575,16184938084,534432460]
    | 13 => ![1347123775872,103893701615,16578821642,562668575]
    | 15 => ![1660483903872,119746899599,20113874020,452817730]
    | 16 => ![2320986432872,131656691283,26156270688,320231888]
    | 17 => ![1347123775872,103893701615,15954821628,562668575]
    | 18 => ![1482639590693,104681301267,16934681222,553863885]
    | 23 => ![1620307041552,119022426111,18507115956,463313566]
    | 24 => ![1386035569703,114798072091,15831273426,546689540]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt802,(174978671,1492915),rt803,rt804,rt805,(141629557,1879150),(69940493,3938650),rt1,rt1,rt2,rt3,rt2,rt1,rt1,rt1,rt0,rt2,rt1,(238450157,1060571),rt848,rt1,rt834,rt127,rt94] [rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt3,rt3,rt416,rt72,rt72,rt72,rt416,rt72,rt72,rt72,rt1,rt72,rt72,rt93,rt93,rt127,rt94],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt1,rt808,rt2,(204402989,1252958),rt809,rt810,(198713126,1296214),(98129909,2772169),rt0,rt2,rt2,rt0,rt0,rt0,rt2,rt3,rt0,rt1,rt1,(244593045,1025860),(105985527,2554853),rt3,(201050485,1276843),rt869,rt870] [rt108,rt108,rt108,rt108,rt108,rt108,(67042661,4118511),(67042661,4118511),rt5,rt0,rt1,rt445,rt445,rt445,(235117011,1079405),rt445,rt445,rt445,(235117011,1079405),rt445,rt445,(119174770,2258773),(119174770,2258773),rt869,rt870],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [rt1,rt2,rt0,(180037671,1450988),(162773790,1618182),rt812,(178611738,1462806),(88203298,3096805),rt0,rt0,rt3,rt0,rt0,rt2,rt5,rt0,rt1,rt0,rt0,(241672515,1042362),(103301544,2622158),rt3,(199458331,1290038),rt871,rt872] [rt28,rt28,rt28,rt28,rt28,rt28,(61088545,4531659),(61088545,4531659),rt1,rt0,(229162895,1113049),rt446,rt446,rt446,rt1,rt446,rt446,rt446,(229162895,1113049),rt446,rt446,(118231004,2276904),(118231004,2276904),rt871,rt872],
quote90 11937 103892825714 5473539320 130396745 2048409 0 0 0 0 0 0 [rt10,rt10,rt10,rt5,rt5,rt2,rt0,(109834992,2463011),rt6,rt2,rt0,rt0,rt6,rt0,rt26,rt2,rt6,rt10,rt6,rt5,rt777,rt1,rt1,rt128,rt129] [rt4,rt4,rt4,rt4,rt4,rt4,rt319,rt319,rt2,rt1,rt0,rt57,rt57,rt57,rt0,rt57,rt57,rt57,rt5,rt57,rt57,rt93,rt778,rt128,rt129],
quote90 11937 103892825714 5701290649 131978186 2024579 0 0 0 0 0 0 [rt0,rt0,rt1,rt1,rt0,rt2,rt0,(110986906,2435529),rt0,rt0,rt5,rt3,rt2,rt3,rt2,rt5,rt2,rt0,rt2,(227956195,1119868),rt777,rt3,(202927893,1261293),rt128,rt129] [rt4,rt4,rt4,rt4,rt4,rt4,rt319,rt319,rt3,rt13,rt1,rt57,rt57,rt57,rt0,rt57,rt57,rt57,(242137878,1039733),rt57,rt57,rt93,rt778,rt128,rt129],
quote90 11937 112045343659 5072443067 134845147 1981379 0 0 0 0 0 0 [rt0,rt2,rt1,rt1,rt2,rt815,rt5,(113075186,2385706),rt1,rt1,rt2,rt1,rt0,rt1,rt3,rt0,rt3,rt1,rt1,(233950645,1085996),(110026470,2458443),rt3,(203447596,1258357),rt873,rt874] [rt109,rt109,rt109,rt109,rt109,rt109,(76007040,3616193),(76007040,3616193),rt1,rt3,rt1,rt447,rt447,rt447,(244081390,1028751),rt447,rt447,rt447,(244081390,1028751),rt447,rt447,(119525422,2252036),(120595683,2231474),rt873,rt874],
quote90 11937 103892825714 5796428687 130396745 2048409 0 0 0 0 0 0 [rt2,rt1,rt0,rt0,rt2,rt5,rt0,(109834992,2463011),rt2,rt2,rt2,rt10,rt0,rt2,rt0,rt1,rt2,rt0,rt1,rt1,rt777,rt1,(202927893,1261293),rt128,rt129] [rt4,rt4,rt4,rt4,rt4,rt4,rt319,rt319,rt0,rt1,rt2,rt57,rt57,rt57,rt2,rt57,rt57,rt57,rt0,rt57,rt57,rt93,rt778,rt128,rt129],
quote90 11937 114023063972 4817908043 137160420 1946492 0 0 0 0 0 0 [rt1,rt1,rt1,rt2,rt0,(163484160,1610064),rt2,(114761620,2345471),rt1,rt0,rt3,rt2,rt3,rt2,rt1,rt1,rt0,rt13,rt0,rt0,(110482453,2447564),(299487034,819881),rt1,rt875,rt876] [rt110,rt110,rt110,rt110,rt110,rt110,(77018586,3568180),(77018586,3568180),rt0,rt0,(245092936,1023035),rt448,rt448,rt448,rt1,rt448,rt448,rt448,rt1,rt448,rt448,(120260650,2237911),(120756019,2228394),rt875,rt876],
quote90 11937 103892825714 5886154935 140498418 1896194 0 0 0 0 0 0 [rt2,rt6,rt6,rt6,rt14,rt78,rt10,rt6,rt10,rt2,rt14,rt5,rt0,rt2,rt2,rt6,rt5,rt1,rt0,(227956195,1119868),rt777,rt5,rt0,rt128,rt129] [rt4,rt4,rt4,rt4,rt4,rt4,rt319,rt319,rt14,rt6,rt6,rt57,rt57,rt57,rt5,rt57,rt57,rt57,rt2,rt57,rt57,rt93,rt778,rt128,rt129],
quote90 11937 119745977040 4534155829 170456489 1530393 0 0 0 0 0 0 [rt5,rt6,rt5,rt5,rt0,rt1,rt0,rt6,rt2,rt2,rt0,rt2,rt6,rt5,rt6,rt1,rt5,rt5,rt10,rt1,(115124148,2336822),rt3,(206471568,1241269),(143066832,1857492),(143622939,1849113)] [rt631,rt631,rt631,rt631,rt631,rt631,(87315666,3127567),(87315666,3127567),rt0,rt0,rt0,rt449,rt449,rt449,rt2,rt449,rt449,rt449,rt1,rt449,rt449,(122388174,2197037),(122388174,2197037),(143066832,1857492),(143622939,1849113)],
quote90 11937 131655839316 1197622128 221663240 1155427 0 0 0 0 0 0 [rt3,rt2,rt3,rt0,rt0,rt0,rt0,(176313057,1481856),rt0,rt2,rt3,rt0,rt0,rt0,rt5,rt1,rt1,rt0,rt0,(248370011,1004517),(127715703,2094684),rt3,(213940951,1199063),(145033140,1827863),(144968158,1828843)] [rt2,rt2,rt2,rt2,rt2,rt2,(115248620,2334202),(115248620,2334202),rt0,rt3,(283322970,876712),rt450,rt450,rt450,rt1,rt450,rt450,rt450,rt1,rt450,rt450,(126815728,2111974),(126815728,2111974),(145033140,1827863),(144968158,1828843)],
quote90 11937 103892825714 5750287353 135210282 1975877 0 0 0 0 0 0 [rt1,rt6,rt0,rt10,rt5,rt27,rt1,(113341149,2379361),rt14,rt1,rt5,rt1,rt2,rt0,rt0,rt6,rt0,rt5,rt1,rt1,rt777,rt0,(202927893,1261293),rt128,rt129] [rt4,rt4,rt4,rt4,rt4,rt4,rt319,rt319,rt6,rt5,rt1,rt57,rt57,rt57,rt0,rt57,rt57,rt57,rt2,rt57,rt57,rt93,rt778,rt128,rt129],
quote90 11937 104680470237 5698252896 143514177 1850752 0 0 0 0 0 0 [rt0,rt1,rt0,rt1,rt1,(171057324,1525413),(241764131,1041845),(119389665,2254644),rt3,rt3,rt0,rt3,rt0,rt3,rt13,rt0,rt5,rt1,rt2,(228535340,1116595),(111733796,2417710),rt3,rt1,(142537392,1865470),(143260730,1854571)] [rt632,rt632,rt632,rt632,rt632,rt632,(79794550,3436419),(79794550,3436419),rt3,rt3,rt1,rt451,rt451,rt451,(247868900,1007349),rt451,rt451,rt451,(247868900,1007349),rt451,rt451,(116787491,2304637),(121196028,2219940),(142537392,1865470),(143260730,1854571)],
quote90 11937 119021529118 2511301578 156839895 1685987 0 0 0 0 0 0 [rt3,rt0,rt1,rt0,rt3,rt2,rt0,(129096052,2068164),rt0,rt1,rt1,rt0,rt2,rt1,rt1,rt3,rt1,rt2,rt1,(239080152,1057011),(114358234,2355095),rt3,(206017223,1243837),(142947226,1859295),(143541112,1850346)] [rt633,rt633,rt633,rt633,rt633,rt633,(85616573,3194766),(85616573,3194766),rt2,rt0,rt3,rt452,rt452,rt452,rt3,rt452,rt452,rt452,rt3,rt452,rt452,(122118856,2202211),(122118856,2202211),(142947226,1859295),(143541112,1850346)],
quote90 11937 114797259002 1545420898 134163263 1991654 0 0 0 0 0 0 [rt1,(255343067,975088),(310417065,781451),(239867726,1052561),rt1,(159911791,1650885),rt0,(112578506,2397556),rt1,rt2,rt1,rt1,rt2,rt1,rt0,rt3,rt2,rt0,rt0,rt1,(109892177,2461647),rt0,(203367932,1258807),(142249803,1869804),(143063981,1857535)] [rt634,rt634,rt634,rt634,rt634,rt634,(75709124,3630334),(75709124,3630334),rt1,rt1,(243783475,1030434),rt453,rt453,rt453,rt1,rt453,rt453,rt453,rt1,rt453,rt453,(120548461,2232381),(120548461,2232381),(142249803,1869804),(143063981,1857535)],
quote90 11937 104552652951 3250350742 142052939 1872770 0 0 0 0 0 0 [rt0,rt1,rt2,rt0,rt0,(169315647,1543429),rt0,(118325307,2275093),rt0,rt5,rt1,rt0,rt0,rt0,rt5,rt0,rt0,rt3,rt0,(228441358,1117127),(111446012,2424576),rt3,(204289676,1253598),(142492451,1866147),(143229985,1855034)] [rt79,rt79,rt79,rt79,rt79,rt79,(79156133,3466721),(79156133,3466721),rt5,rt1,(245238602,1022212),rt454,rt454,rt454,(247230484,1010956),rt454,rt454,rt454,rt1,rt454,rt454,(116739974,2305550),(121094835,2221884),(142492451,1866147),(143229985,1855034)]]
private theorem success : checkAll p_23_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨16966637218178464,35437632929115792,30793628888919304,43022299914055232,25626300930581700,39346987069155952,37553983599220144,45032345051992992⟩,⟨16966637001385124,32039452798208880,26368991337488896,37977954947254384,22765518951655148,35242546643326360,31303009367158720,40316184871771648⟩,⟨16339818832837506,23522652940883972,23050512848113268,30379124887389868,20705019349334668,28395353128477076,26473498739384976,32833502070887216⟩,⟨10280289154930470,22779157406734460,23050503651463300,29620540058604252,19218242724134536,27599326926617632,26473489542735008,32175176739923856⟩,⟨7875336838940286,21189272040178572,21889565303642792,28094307807850800,17474497897960022,25987928291071616,25380349844978752,30706134640532336⟩,⟨7011046839654402,21189268694623052,19086716265146772,26713297308760832,16383680795697718,25442623098823704,23263669309465768,29415990852775144⟩,⟨5574260340099073,18550710929092016,19086706512984340,25293991084356324,15349255343063242,23356291336977004,22942355476971104,28042038395475340⟩,⟨5574255597232609,18550706186225552,17397645998507216,24451076322081820,14534667683283094,22955821560120124,21610249282461248,27205878691278688⟩,⟨595809620764350,17025005312135436,15241676778008264,22998023871914872,10962841110071184,21823445070943464,19592778462592416,25915148016468644⟩,⟨595809171974634,15173827884036302,15241676329218548,22124068820994832,10962840661281468,20599714598393492,19592778013802700,25202767899636536⟩,⟨595808345882066,15173827057943734,15241675503125980,22124067994902264,10962839835188900,20599713772300924,19592777187710132,25202767073543968⟩,⟨260673181657447,13368919733562112,15241665733571040,21271952488270260,10888844809541604,19406567229579732,19592767418155192,24508187127647696⟩,⟨260668043967863,13368914595872528,12744828503895858,19954775224795984,10101567699416158,18959328944036992,17742309993217604,23383605578639316⟩,⟨260667916734614,8002132365866717,7751164192691412,13402578919098012,6165207710003591,12400521930685120,11912073446154830,16627519209333822⟩,⟨2330210094,4511345558470649,3919243073254532,8430586301515087,4590663639746330,9149209378407908,8509904382790768,13068450121452346⟩]
private theorem credit : claim92 p_23_3_1_0_0 mn introIndices startCap (flat92 46228391815492384) qs92 = true := by decide +kernel
private theorem amount : price p_23_3_1_0_0 lg 46228391815492384 ≤ 96863358409750256 := by decide +kernel
theorem cert : Cert p_23_3_1_0_0 vx1 96863358409750256 := approve _ lg mn tickets _ success 46228391815492384 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_23_3_1_0_0 96863358409750256 ≤ 100460643195015957 := by decide +kernel
end p_23_3_1_0_0_v
namespace p_24_16_0_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx17,
vx0,
![3119939813602,19120914331,37268674050,0],
![0,11015668113,0,0],
![0,127930924112,0,0],
![0,0,0,540312366],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,620376395323,3608051644,0],
![8856529170046,0,120692390430,2439182841],
![0,18467130897,10803864363,0],
![30506618134902,606241262089,20158887465,0],
vx12] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2548210852260,128838256791,18721401214,458202665]
  | some i => match i.val with
    | 1 => ![339162335914,51041092931,8669967022,546762873]
    | 3 => vx10
    | 4 => ![1454303354801,53771267400,19235937922,329658229]
    | 5 => vx2
    | 7 => vx2
    | 9 => ![2236059366121,131030114193,22855356873,526006830]
    | 10 => vx2
    | 12 => ![2288601476260,131842626685,17852061373,512628528]
    | 13 => vx14
    | 15 => ![2454535927355,134408957975,20667996710,477028172]
    | 16 => ![3350924657260,144349090296,24618836316,344899795]
    | 17 => vx2
    | 18 => ![2336239484971,132463659179,18244216948,502237956]
    | 23 => ![2454321341260,132139137471,18039292774,477073918]
    | 24 => ![2454321341260,132139137471,18039292774,477073918]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt5,rt532,rt0,rt295,rt249,rt250,rt2,(94017022,2895318),rt3,rt3,rt1,rt1,rt5,rt3,rt3,rt5,rt2,rt1,rt0,rt635,rt636,rt3,rt384,rt126,rt135] [rt17,rt17,rt17,rt17,rt17,rt17,rt877,rt877,rt349,rt349,rt158,rt45,rt45,rt45,rt158,rt45,rt45,rt45,rt158,rt45,rt45,rt53,rt53,rt126,rt135],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt1,rt1,rt0,rt298,rt2,rt299,(233239037,1090017),(115179742,2335526),rt0,rt1,rt1,rt2,rt1,rt0,rt0,rt3,rt0,rt2,rt0,rt637,rt638,rt3,rt878,rt455,rt456] [rt29,rt29,rt29,rt29,rt29,rt29,rt879,rt879,rt320,rt320,rt159,rt46,rt46,rt46,rt159,rt46,rt46,rt46,rt159,rt46,rt46,rt639,rt880,rt455,rt456],
quote90 11937 53770483330 8066898768 215122537 1192386 215122537 1192386 170456489 1530393 93382026 2917325 [rt3,rt3,rt0,rt0,rt0,rt296,rt2,(159239064,1658572),rt1,rt0,rt3,rt0,rt3,rt1,rt5,rt1,rt0,rt3,rt3,rt640,(120975308,2224181),(278340655,894230),(171918509,1518276),(136075222,1962844),(139643708,1909073)] [rt641,rt641,rt641,rt641,rt641,rt641,(103701329,2610562),(103701329,2610562),rt3,rt3,(203995138,1255263),rt457,rt457,rt457,rt1,rt457,rt457,rt457,rt1,rt457,rt457,rt642,(121913822,2206150),(136075222,1962844),(139643708,1909073)],
quote90 11937 131216935897 4503240457 135210282 1975877 0 0 0 0 0 0 [rt10,rt0,rt5,rt14,rt6,rt2,rt1,rt175,rt14,rt0,rt0,rt0,rt6,rt1,rt14,rt10,rt2,rt2,rt6,rt115,rt6,(272931414,913249),rt153,rt58,rt59] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt2,rt2,rt0,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt32,rt9,rt9,rt166,rt139,rt58,rt59],
quote90 11937 131216935897 4788317419 135210282 1975877 0 0 0 0 0 0 [rt5,rt2,rt3,rt1,rt2,rt2,rt2,rt175,rt0,rt0,rt3,rt1,rt0,rt1,rt1,rt5,rt3,rt0,rt1,rt115,rt105,rt3,rt153,rt58,rt59] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt1,rt236,rt32,rt9,rt9,rt9,rt32,rt9,rt9,rt9,rt32,rt9,rt9,rt166,rt139,rt58,rt59],
quote90 11937 131029231457 4380159652 193689394 1337849 0 0 0 0 0 0 [rt0,rt1,rt2,rt0,rt1,rt2,rt0,(177293235,1473733),rt5,rt3,rt3,rt3,rt0,rt3,rt1,rt1,rt3,rt0,rt3,(155270981,1703915),(118044899,2280480),(275526244,904125),(170180173,1533550),(135617607,1969739),(139330637,1913790)] [rt257,rt257,rt257,rt257,rt257,rt257,rt881,rt881,rt1,rt1,rt643,rt176,rt176,rt176,rt643,rt176,rt176,rt176,rt643,rt176,rt176,(119643437,2249769),(120681104,2229833),(135617607,1969739),(139330637,1913790)],
quote90 11937 131216935897 4907401961 135210282 1975877 0 0 0 0 0 0 [rt6,rt0,rt0,rt0,rt2,rt2,rt0,rt175,rt0,rt2,rt2,rt10,rt2,rt0,rt0,rt5,rt2,rt2,rt3,rt115,rt105,rt5,rt153,rt58,rt59] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt236,rt1,rt32,rt9,rt9,rt9,rt32,rt9,rt9,rt9,rt32,rt9,rt9,rt166,rt139,rt58,rt59],
quote90 11937 131841835283 4140726657 151288585 1749421 0 0 0 0 0 0 [rt2,rt3,rt1,rt0,rt1,rt779,rt2,(146408695,1807136),rt2,rt2,rt2,rt5,rt0,rt2,rt2,rt5,rt0,rt1,rt2,rt780,rt781,rt3,(170774353,1527759),rt644,rt645] [rt85,rt85,rt85,rt85,rt85,rt85,rt321,rt321,rt0,rt1,rt199,rt60,rt60,rt60,rt199,rt60,rt60,rt60,rt199,rt60,rt60,rt882,(121102459,2221738),rt644,rt645],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt0,rt2,rt5,rt6,rt5,rt5,rt6,rt883,rt5,rt1,rt2,rt5,rt5,rt6,rt0,rt14,rt2,rt5,rt1,rt646,rt105,rt0,rt153,rt58,rt59] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt5,rt6,rt0,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt2,rt9,rt9,(117580810,2289396),rt139,rt58,rt59],
quote90 11937 134408137525 3969128793 175152444 1491475 0 0 0 0 0 0 [rt6,rt6,rt5,rt6,rt5,rt2,rt1,rt884,rt0,rt0,rt2,rt1,rt6,rt0,rt14,rt0,rt10,rt5,rt6,rt647,(122209850,2200463),(279526329,890061),rt885,rt458,rt135] [rt19,rt19,rt19,rt19,rt19,rt19,rt65,rt65,rt1,rt0,rt1,rt47,rt47,rt47,rt1,rt47,rt47,rt47,rt5,rt47,rt47,rt648,rt886,rt458,rt135],
quote90 11937 144348205017 440581713 208634130 1229050 0 0 0 0 0 0 [rt3,rt3,rt0,rt0,rt3,rt251,rt2,rt887,rt1,rt5,rt2,rt2,rt3,rt1,rt2,rt1,rt0,rt3,rt0,rt649,rt650,rt1,rt888,rt459,rt460] [rt18,rt18,rt18,rt18,rt18,rt18,rt63,rt63,(281449260,883300),(301594375,812471),rt1,rt54,rt54,rt54,rt237,rt54,rt54,rt54,rt237,rt54,rt651,rt652,rt889,rt459,rt460],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt0,rt0,rt5,rt2,rt5,rt27,rt1,rt175,rt10,rt0,rt2,rt0,rt1,rt0,rt0,rt2,rt0,rt1,rt1,rt115,rt105,rt0,rt153,rt58,rt59] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt2,rt0,rt32,rt9,rt9,rt9,rt32,rt9,rt9,rt9,rt32,rt9,rt9,rt166,rt139,rt58,rt59],
quote90 11937 132462854582 4775882372 154611936 1711445 0 0 0 0 0 0 [rt2,rt1,rt1,rt0,rt1,(184284956,1415789),rt3,(148829408,1777521),rt3,rt3,rt3,rt3,rt5,rt3,rt0,rt1,rt1,rt3,rt1,(144421240,1837084),(119954694,2243789),rt1,(171313075,1523294),(135915842,1965246),(139534670,1910716)] [rt258,rt258,rt258,rt258,rt258,rt258,rt890,rt890,(259713697,959721),(259713697,959721),rt653,rt208,rt208,rt208,rt653,rt208,rt208,rt208,rt653,rt208,(124902605,2148729),(118644960,2268952),(121484487,2214398),(135915842,1965246),(139534670,1910716)],
quote90 11937 132138335906 1788343713 152875292 1731290 0 0 0 0 0 0 [rt3,rt1,rt1,rt0,rt1,rt461,rt2,rt43,rt5,rt2,rt5,rt0,rt5,rt0,rt1,rt2,rt0,rt3,rt5,rt891,rt200,rt1,rt322,rt140,rt141] [rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt3,rt1,rt61,rt95,rt95,rt95,rt1,rt95,rt95,rt95,rt61,rt95,rt201,rt892,rt323,rt140,rt141],
quote90 11937 132138335906 415629200 152875292 1731290 0 0 0 0 0 0 [rt3,rt1,rt13,rt3,rt654,rt461,rt893,rt43,rt0,rt1,(315330491,764176),rt0,rt0,rt5,rt2,rt0,rt2,rt1,rt1,rt891,rt200,rt3,rt322,rt140,rt141] [rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt1,rt3,rt61,rt95,rt95,rt95,rt61,rt95,rt95,rt95,rt61,rt95,rt201,rt892,rt323,rt140,rt141],
quote90 11937 128837357178 4669186324 158655872 1665236 0 0 0 0 0 0 [rt1,rt3,rt5,rt1,rt0,rt894,rt0,rt895,rt0,rt5,(318846514,751814),rt5,rt3,rt2,rt0,rt2,rt0,rt3,rt3,(145544026,1820165),(123995630,2166154),rt3,(173710181,1503428),(136546878,1955737),(139966384,1904211)] [rt44,rt44,rt44,rt44,rt44,rt44,rt462,rt462,rt3,rt3,(209088170,1226484),rt9,rt9,rt9,rt1,rt9,rt9,rt9,rt1,rt9,(129110222,2067892),(118949870,2263094),(123184364,2181740),(136546878,1955737),(139966384,1904211)]]
private theorem success : checkAll p_24_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨33180860426604908,51651856137542232,47007852097345752,59236523122481680,41840524139008144,55561210277582400,53768206807646592,61246568260419440⟩,⟨33180858946023164,48253674742846920,42583213282126936,54192176891892424,38979740896293192,51456768587964400,47517231311796768,56530406816409696⟩,⟨25191646734507052,35966497831174336,39264733000475280,46593345039751888,33443763605553392,43610312466105512,42687718891746984,49047722223249232⟩,⟨19492229945063468,34851203943013168,39264730717056864,45834767124197824,32055894859756420,42557983195366792,42687716608328568,48389403805517424⟩,⟨16558071223566960,32745606874842328,37467228213407512,43898906701031456,29304734832035372,40372651468438728,41287107709522608,46754049828794840⟩,⟨16072711310478174,32258988538237228,33285395668774940,41668245589129176,27856249184408600,39505940708865592,38253673314794144,45044868621317120⟩,⟨13904997790502032,29246741715035872,33285393262398700,40108206089951584,26949820787730020,36715546023019984,37871495704877968,43498508688027792⟩,⟨13904997387972400,29246741312506240,30862843425881988,38750522640557488,25862751802098052,36093145261491672,36035999061719624,42325628343054288⟩,⟨8243856912310468,26974040615572252,28440291355914028,37195535677231744,20971328227914308,34396362158792760,33354427166229848,40540847060952232⟩,⟨8243856763674592,24863597232766036,28440291207278152,36209029126193872,20971328079278432,32883682130621284,33354427017593972,39731109459389888⟩,⟨8243856495223564,24863596964315008,28440290938827124,36209028857742848,20971327810827404,32883681862170256,33354426749142944,39731109190938856⟩,⟨7161515977157849,22805912345979820,28440288473808020,35247182650381796,20856241909291132,31408816514603948,33354424284123840,38941612709316448⟩,⟨7161513736571953,22805910105393924,24893824150447096,33016467636989548,19841815525584252,30771562113379228,30798979240526168,37351884504632824⟩,⟨7161513518628285,13521264378689324,17800899766953372,24374846057645560,14769694592035666,22338331764258640,22970028028744784,28541983963182236⟩,⟨12291151016,5743982479045040,8663407830002768,14407378017896790,9134931112445480,14931620766056752,17798326651297232,23595016304908504⟩]
private theorem credit : claim92 p_24_16_0_0_0 mn introIndices startCap (flat92 62442612336562640) qs92 = true := by decide +kernel
private theorem amount : price p_24_16_0_0_0 lg 62442612336562640 ≤ 114147811026340190 := by decide +kernel
theorem cert : Cert p_24_16_0_0_0 vx1 114147811026340190 := approve _ lg mn tickets _ success 62442612336562640 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_24_16_0_0_0 114147811026340190 ≤ 118362891751454407 := by decide +kernel
end p_24_16_0_0_0_v
namespace p_24_16_16_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx17,
vx0,
![2948498445566,17801880163,33399471504,0],
![171441368037,140265626393,0,0],
vx0,
![0,0,3869202546,540312366],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,7019532698,3608051644,0],
![5500609940800,532039050040,120692360724,2552732369],
![0,47425634549,18952778104,0],
![32017891965978,503694365466,3415826275,0],
![23136688578751,154906205556,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2548210852259,128838208865,18721401214,458201712]
  | some i => match i.val with
    | 1 => ![339162344145,51041092931,8669967022,546762873]
    | 3 => ![805804793800,56824507411,12098327938,288942867]
    | 4 => ![1461631115961,53276319975,19235937922,340081236]
    | 5 => ![2094334906200,131217767140,15954821594,562667710]
    | 7 => ![2094334906200,131217767140,15954821628,562667710]
    | 9 => ![2236059366120,131030107600,22855356873,526006830]
    | 10 => ![2094334906200,131217767140,15954821628,562667710]
    | 12 => ![2288601476259,140856056752,17852061373,512628528]
    | 13 => ![2094334906200,131217767140,16578821723,562667710]
    | 15 => ![2454535946856,147569300224,20667996710,477028172]
    | 16 => ![3350924657259,156988204120,24618835859,344581365]
    | 17 => ![2094334906200,131217767140,15954821594,562667710]
    | 18 => ![2336239484970,132463659179,18244216948,502237956]
    | 23 => ![2454321341259,141302373316,18039292774,477073918]
    | 24 => ![2454321341259,141302373316,18039292774,477073918]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt896,rt532,(183619750,1421302),rt295,rt249,rt250,rt2,(94017022,2895318),rt3,rt3,rt3,rt3,rt2,rt1,rt3,rt0,rt0,rt0,rt0,rt635,rt636,(196480095,1314721),rt807,rt169,rt134] [rt17,rt17,rt17,rt17,rt17,rt17,rt877,rt877,rt1,rt349,rt158,rt45,rt45,rt45,rt158,rt45,rt45,rt45,rt158,rt45,rt45,rt53,rt53,rt169,rt134],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt0,(206338188,1242023),rt0,rt298,rt0,rt299,(233239037,1090017),(115179742,2335526),rt2,rt1,rt3,rt0,rt1,rt0,rt0,rt13,rt5,rt1,rt0,rt637,rt638,rt1,(126634008,2115465),rt324,rt325] [rt29,rt29,rt29,rt29,rt29,rt29,rt879,rt879,rt1,rt320,rt159,rt46,rt46,rt46,rt159,rt46,rt46,rt46,rt159,rt46,rt46,rt639,(117883527,2283580),rt324,rt325],
quote90 11937 53275534000 8077584509 212784285 1205599 212784285 1205599 168172399 1556493 90720560 3009564 [rt3,rt3,rt0,rt0,rt0,rt296,rt0,(159239064,1658572),rt2,rt2,rt1,rt0,rt3,rt1,rt0,rt0,rt0,rt3,rt3,rt640,(121115002,2221497),rt1,(134050510,1993353),(130605550,2045263),(136473317,1956845)] [rt655,rt655,rt655,rt655,rt655,rt655,rt10,rt10,rt1,rt3,(204230699,1253932),rt463,rt463,rt463,rt1,rt463,rt463,rt463,(204230699,1253932),rt463,rt463,rt642,(124787545,2150940),(130605550,2045263),(136473317,1956845)],
quote90 11937 131216935897 4503240457 135210282 1975877 0 0 0 0 0 0 [rt6,rt2,rt5,rt6,rt6,rt2,rt1,rt175,rt6,rt5,rt1,rt0,rt26,rt2,rt10,rt10,rt5,rt5,rt5,rt115,rt105,(211487948,1212924),rt464,rt86,rt106] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt0,rt0,rt0,rt9,rt9,rt9,rt32,rt9,rt9,rt9,rt32,rt9,rt9,rt782,rt326,rt86,rt106],
quote90 11937 131216935897 4788317419 135210282 1975877 0 0 0 0 0 0 [rt2,rt0,rt2,rt0,rt5,rt27,rt0,rt175,rt0,rt2,rt1,rt3,rt0,rt3,rt5,rt5,rt3,rt0,rt0,rt115,rt105,rt1,rt464,rt86,rt106] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt0,rt236,rt32,rt9,rt9,rt9,rt32,rt9,rt9,rt9,rt32,rt9,rt9,rt782,rt326,rt86,rt106],
quote90 11937 131029231457 4380159652 193689394 1337849 0 0 0 0 0 0 [rt0,rt1,rt5,rt0,rt0,rt2,rt1,(177293235,1473733),rt1,rt3,rt1,rt3,rt0,rt3,rt3,rt0,rt0,rt2,rt3,(155270981,1703915),(118044899,2280480),(214082778,1198261),(132229306,2020795),(130126120,2052487),(136145322,1961788)] [rt257,rt257,rt257,rt257,rt257,rt257,rt881,rt881,(248502636,1003768),(255578803,974259),rt643,rt176,rt176,rt176,rt643,rt176,rt176,rt176,rt643,rt176,rt176,(115760785,2324363),(123092188,2183511),(130126120,2052487),(136145322,1961788)],
quote90 11937 131216935897 4907401961 135210282 1975877 0 0 0 0 0 0 [rt5,rt2,rt2,rt0,rt0,rt27,rt0,rt175,rt1,rt14,rt0,rt6,rt0,rt0,rt5,rt0,rt1,rt1,rt1,rt115,rt105,rt5,rt5,rt86,rt106] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt1,rt1,rt32,rt9,rt9,rt9,rt32,rt9,rt9,rt9,rt32,rt9,rt9,rt782,rt326,rt86,rt106],
quote90 11937 140855196102 3798184511 151288585 1749421 0 0 0 0 0 0 [rt0,rt3,rt5,rt2,rt0,rt779,rt1,(146408695,1807136),rt2,rt5,rt6,rt0,rt3,rt2,rt1,rt0,rt3,rt3,rt0,rt780,rt781,(215044771,1192825),(132823486,2011842),(130282537,2050130),(136252333,1960175)] [rt85,rt85,rt85,rt85,rt85,rt85,rt321,rt321,rt3,(257747457,966634),rt199,rt60,rt60,rt60,rt199,rt60,rt60,rt60,rt199,rt60,rt60,rt882,(123645310,2172884),(130282537,2050130),(136252333,1960175)],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt0,rt1,rt5,rt14,rt6,rt2,rt5,rt883,rt5,rt1,rt0,rt2,rt2,rt10,rt1,rt2,rt5,rt1,rt0,rt646,rt105,rt0,rt464,rt86,rt134] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt0,rt0,rt2,rt9,rt9,rt9,rt2,rt9,rt9,rt9,rt0,rt9,rt9,rt782,rt326,rt86,rt134],
quote90 11937 147568468142 3461976889 175152444 1491475 0 0 0 0 0 0 [rt6,rt10,rt6,rt6,rt0,rt2,rt0,rt884,rt0,rt1,rt1,rt5,rt6,rt0,rt6,rt0,rt14,rt6,rt5,rt647,(122209850,2200463),rt1,(134699980,1983567),rt656,rt657] [rt19,rt19,rt19,rt19,rt19,rt19,rt65,rt65,rt1,rt5,rt2,rt47,rt47,rt47,rt2,rt47,rt47,rt47,rt0,rt47,rt47,rt648,(125392136,2139324),rt656,rt657],
quote90 0 156987383633 0 202924386 1261313 0 0 0 0 0 0 [rt3,rt3,rt1,rt0,rt0,rt251,rt0,rt887,rt1,rt2,rt0,rt2,rt3,rt1,rt2,rt2,rt0,rt3,rt0,rt649,rt650,(234494826,1082921),(144836911,1830820),rt658,rt659] [rt18,rt18,rt18,rt18,rt18,rt18,rt63,rt63,rt1,rt3,rt1,rt54,rt54,rt54,rt237,rt54,rt54,rt54,rt237,rt54,rt651,rt652,(134828600,1981628),rt658,rt659],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt0,rt0,rt0,rt26,rt6,rt2,rt0,rt175,rt6,rt1,rt3,rt2,rt1,rt1,rt0,rt5,rt1,rt2,rt5,rt115,rt105,rt2,rt464,rt86,rt106] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt0,rt1,rt32,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt32,rt9,rt9,rt782,rt326,rt86,rt106],
quote90 11937 132462854582 4775882372 154611936 1711445 0 0 0 0 0 0 [rt0,rt3,rt1,rt2,rt1,(184284956,1415789),rt3,(148829408,1777521),rt3,rt3,rt1,rt1,rt0,rt3,rt3,rt1,rt1,rt0,rt2,(144421240,1837084),(119954694,2243789),rt1,(133362208,2003724),(130424355,2047993),(136349355,1958713)] [rt258,rt258,rt258,rt258,rt258,rt258,rt890,rt890,rt1,rt1,rt653,rt208,rt208,rt208,rt653,rt208,rt208,rt208,rt653,rt208,(124902605,2148729),(116145030,2316980),(124146805,2163250),(130424355,2047993),(136349355,1958713)],
quote90 11937 141301561317 1283295038 152875292 1731290 0 0 0 0 0 0 [rt3,rt1,rt2,rt1,rt654,rt461,rt2,rt43,rt1,rt2,rt0,rt1,rt0,rt1,rt0,rt2,rt2,rt13,rt2,rt891,rt200,rt897,rt783,rt209,rt210] [rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt1,rt3,rt61,rt95,rt95,rt95,rt1,rt95,rt95,rt95,rt61,rt95,rt201,rt892,rt784,rt209,rt210],
quote90 2406 141301561317 12361014 152875292 1731290 0 0 0 0 0 0 [rt1,rt1,rt1,rt1,rt0,rt461,rt3,rt43,rt2,rt1,rt3,rt0,rt2,rt0,rt1,rt2,rt0,rt2,rt0,rt891,rt200,rt897,rt783,rt209,rt210] [rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt3,rt0,rt61,rt95,rt95,rt95,rt61,rt95,rt95,rt95,rt61,rt95,rt201,rt892,rt784,rt209,rt210],
quote90 11937 128837357178 4669186324 158655872 1665236 0 0 0 0 0 0 [rt1,rt3,rt1,rt2,rt0,rt894,rt2,rt895,rt2,rt0,rt3,rt0,rt1,rt1,rt1,rt0,rt1,rt3,rt1,(145544026,1820165),(123995630,2166154),(219797955,1165967),(135759315,1967604),(131055391,2038484),(136781069,1952208)] [rt44,rt44,rt44,rt44,rt44,rt44,rt462,rt462,rt3,rt3,rt1,rt9,rt9,rt9,(209088170,1226484),rt9,rt9,rt9,(209088170,1226484),rt9,(129110222,2067892),rt6,(126378270,2120379),(131055391,2038484),(136781069,1952208)]]
private theorem success : checkAll p_24_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨33180866789836768,51651862500774104,47007858460577608,59236529485713528,41840530502240008,55561216640814272,53768213170878448,61246574623651304⟩,⟨33180865309260744,48253681106084496,42583219645364512,54192183255130000,38979747259530760,51456774951201976,47517237675034352,56530413179647280⟩,⟨25152406611634596,35971035787035632,39264739541169408,46593351580446008,33552678461149904,43597744465548680,42687725432441112,49047728763943360⟩,⟨19492234191369356,34851208189319048,39264734963362752,45834771370503704,32055899106062300,42557987441672680,42687720854634456,48389408051823312⟩,⟨16558073018014262,32745608669289628,37467230007854816,43898908495478768,29304736626482676,40372653262886048,41287109503969920,46754051623242144⟩,⟨16072713146991656,32258990374750708,33285397505288412,41668247425642648,27856251020922056,39505942545379072,38253675151307616,45044870457830584⟩,⟨13904997215061808,29246741139595656,33285392686958484,40108205514511368,26949820212289788,36715545447579768,37871495129437752,43498508112587568⟩,⟨13904996812535160,29246740737069008,30862842850444752,38750522065120248,25862751226660804,36093144686054448,36035998486282400,42325627767617048⟩,⟨8243853528823820,26974037232085608,28440287972427388,37195532293745112,20971324844427660,34396358775306124,33354423782743220,40540843677465584⟩,⟨8243853316478188,24863593785569632,28440287760081756,36209025678997480,20971324632082028,32883678683424888,33354423570397588,39731106012193488⟩,⟨8243853095582380,24863593564673824,28440287539185948,36209025458101672,20971324411186220,32883678462529080,33354423349501780,39731105791297680⟩,⟨7161510108253766,22805906477075736,28440282604903940,35247176781477720,20856236040387048,31408810645699860,33354418415219772,38941606840412376⟩,⟨7161507867673682,22805904236495652,24893818281548828,33016461768091264,19841809656685980,30771556244480952,30798973371627908,37351878635734560⟩,⟨7161507649731962,16114526388763452,13058918347939920,24374840188749240,14769688723139342,22338325895362316,22970022159848468,28541978094285912⟩,⟨6422255112,5743976610149136,8663401961106864,14407372149000886,9134925243549576,14931614897160848,17798320782401328,23595010436012600⟩]
private theorem credit : claim92 p_24_16_16_0_0 mn introIndices startCap (flat92 62442618848569824) qs92 = true := by decide +kernel
private theorem amount : price p_24_16_16_0_0 lg 62442618848569824 ≤ 113570921696714743 := by decide +kernel
theorem cert : Cert p_24_16_16_0_0 vx1 113570921696714743 := approve _ lg mn tickets _ success 62442618848569824 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_24_16_16_0_0 113570921696714743 ≤ 117786002421828960 := by decide +kernel
end p_24_16_16_0_0_v
namespace p_24_24_8_0_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx17,
vx0,
![438325332472,0,3497355104,0],
![0,101577135100,26496805037,0],
vx0,
![0,0,0,702604733],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,663035716757,10663300127,47470646],
![10390715964160,0,117314933761,2418860355],
![0,485823956688,32872395531,0],
![31297819838112,0,0,0],
![22909134300221,152715486319,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2548210934737,128838461551,18721401214,458201395]
  | some i => match i.val with
    | 1 => ![339162358799,51041107484,8669967048,546762981]
    | 3 => ![805804793802,56824507411,12098327610,292190407]
    | 4 => ![1471964133802,52578385776,19235937754,354778694]
    | 5 => vx22
    | 7 => vx22
    | 9 => ![2231840873971,133067312960,22529753457,527080882]
    | 10 => vx22
    | 12 => ![2277692870347,134477526112,18775008396,515406040]
    | 13 => ![2094334839955,131217734240,16578821642,562669138]
    | 15 => ![2454536048947,138262834791,20667996757,477028172]
    | 16 => ![3350924648527,147315234325,24618835857,344581365]
    | 17 => ![2094334839955,131217734240,15954821594,562669138]
    | 18 => ![2339107487426,133063880874,18068064596,501626882]
    | 23 => ![2454321402457,133006373309,18039292774,477073918]
    | 24 => ![2454321402457,133006373309,18039292774,477073918]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt785,rt0,rt465,rt466,rt467,rt2,(94479773,2879280),rt3,rt3,(233504559,1088516),rt3,rt0,rt1,rt3,rt0,rt1,rt0,rt1,rt468,rt300,(237102148,1068188),(146447337,1806554),rt130,rt87] [rt48,rt48,rt48,rt48,rt48,rt48,rt898,rt898,rt177,rt177,rt71,rt21,rt21,rt21,rt71,rt21,rt21,rt21,rt71,rt21,rt21,rt660,rt660,rt130,rt87],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt0,rt533,rt1,rt469,rt0,rt470,(234176107,1084722),(115642493,2326635),rt5,rt0,rt1,rt2,rt0,rt2,rt2,rt1,rt1,rt0,rt0,rt471,rt472,rt0,(151724424,1744440),rt211,rt212] [rt49,rt49,rt49,rt49,rt49,rt49,rt899,rt899,rt178,rt178,rt116,rt30,rt30,rt30,rt116,rt30,rt30,rt30,rt116,rt30,rt30,rt661,rt661,rt211,rt212],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt3,rt0,rt0,rt0,rt2,rt473,rt0,(159701815,1653284),rt2,rt0,rt1,rt5,rt3,rt0,rt1,rt0,rt0,rt1,rt0,rt474,rt900,rt3,(159257778,1658358),rt327,rt328] [rt117,rt117,rt117,rt117,rt117,rt117,rt475,rt475,rt476,rt476,rt259,rt35,rt35,rt35,rt259,rt35,rt35,rt35,rt259,rt35,rt901,rt662,rt662,rt327,rt328],
quote90 11937 131216935897 4503240457 135210282 1975877 0 0 0 0 0 0 [rt26,rt0,rt2,rt10,rt26,rt27,rt0,rt175,rt0,rt2,rt0,rt0,rt6,rt0,rt2,rt6,rt6,rt10,rt6,rt66,rt62,rt3,rt213,rt33,rt87] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt25,rt25,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt88,rt88,rt33,rt87],
quote90 11937 131216935897 4788317419 135210282 1975877 0 0 0 0 0 0 [rt2,rt0,rt1,rt2,rt1,rt27,rt1,rt175,rt0,rt2,rt1,rt1,rt2,rt1,rt1,rt0,rt1,rt5,rt2,rt66,rt62,rt3,rt213,rt33,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt25,rt25,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt88,rt88,rt33,rt36],
quote90 11937 133066504050 4305866649 190930042 1360717 0 0 0 0 0 0 [rt0,rt3,rt2,rt1,rt2,rt2,rt0,(175283337,1490390),rt0,rt3,rt3,rt3,rt0,rt3,rt3,rt0,rt1,rt0,rt3,(137388352,1943057),(66843266,4130930),rt3,(157156628,1682368),rt902,rt903] [rt260,rt260,rt260,rt260,rt260,rt260,rt904,rt904,rt905,rt905,rt663,rt179,rt179,rt179,rt663,rt179,rt179,rt179,rt663,rt179,rt179,(111445622,2424585),(111445622,2424585),rt902,rt903],
quote90 11937 131216935897 4907401961 135210282 1975877 0 0 0 0 0 0 [rt26,rt1,rt2,rt1,rt1,rt27,rt3,rt175,rt2,rt5,rt0,rt2,rt0,rt2,rt0,rt5,rt0,rt1,rt1,rt66,rt62,rt5,rt2,rt33,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt25,rt25,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt88,rt88,rt33,rt36],
quote90 11937 134476731276 4040590543 159110168 1660045 0 0 0 0 0 0 [rt0,rt3,rt1,rt2,rt1,rt477,rt0,(152105898,1740081),rt2,rt0,rt2,rt2,rt3,rt0,rt1,rt2,rt2,rt3,rt2,rt478,rt479,rt3,(157675151,1676443),rt261,rt262] [rt50,rt50,rt50,rt50,rt50,rt50,rt180,rt180,rt181,rt181,rt118,rt31,rt31,rt31,rt118,rt31,rt31,rt31,rt118,rt31,rt31,rt664,rt664,rt261,rt262],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt2,rt2,rt2,rt5,rt5,rt78,rt5,rt883,rt5,rt1,rt2,rt6,rt0,rt5,rt1,rt5,rt2,rt0,rt2,rt350,rt62,rt0,rt213,rt33,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt25,rt25,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt88,rt88,rt33,rt36],
quote90 11937 138262037610 3820613317 175152444 1491475 0 0 0 0 0 0 [rt0,rt5,rt5,rt10,rt3,rt5,rt0,rt884,rt1,rt0,rt1,rt1,rt10,rt2,rt6,rt0,rt6,rt6,rt14,rt534,rt535,rt3,(159675005,1653591),rt263,rt329] [rt19,rt19,rt19,rt19,rt19,rt19,rt65,rt65,rt330,rt330,rt131,rt41,rt41,rt41,rt131,rt41,rt41,rt41,rt131,rt41,rt536,rt665,rt665,rt263,rt329],
quote90 11625 147314363613 263854241 170456489 1530393 0 0 0 0 0 0 [rt3,rt3,rt0,rt2,rt3,rt1,rt1,rt887,rt0,rt2,rt2,rt5,rt1,rt2,rt0,rt2,rt1,rt0,rt5,rt480,rt481,rt0,(169811937,1537758),rt264,rt265] [rt18,rt18,rt18,rt18,rt18,rt18,rt63,rt63,rt182,rt182,rt119,rt37,rt37,rt37,rt119,rt37,rt37,rt37,rt119,rt37,rt482,rt666,rt666,rt264,rt265],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt5,rt0,rt2,rt6,rt2,rt2,rt0,rt175,rt10,rt2,rt0,rt5,rt2,rt1,rt0,rt5,rt0,rt1,rt0,rt66,rt62,rt0,rt213,rt33,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt25,rt25,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt88,rt88,rt33,rt36],
quote90 11937 133063094473 4755954508 153119121 1728504 0 0 0 0 0 0 [rt1,rt2,rt1,rt0,rt2,(182505641,1430535),(299177708,820968),(147742049,1789946),rt1,rt3,rt3,rt5,rt0,rt3,rt3,rt3,rt0,rt5,rt0,(126890260,2110542),(68888152,4003569),rt3,(158369666,1668507),rt906,rt907] [rt266,rt266,rt266,rt266,rt266,rt266,rt908,rt908,rt909,rt909,rt667,rt214,rt214,rt214,rt667,rt214,rt214,rt214,rt667,rt214,(112967266,2388281),(112305833,2404062),(112305833,2404062),rt906,rt907],
quote90 11937 133005561046 1740544942 152875292 1731290 0 0 0 0 0 0 [rt3,rt1,rt0,rt1,rt654,rt461,rt5,rt43,rt1,rt0,rt0,rt0,rt0,rt2,rt1,rt0,rt2,rt1,rt1,rt910,rt154,rt3,rt537,rt96,rt97] [rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt64,rt64,rt34,rt98,rt98,rt98,rt34,rt98,rt98,rt98,rt34,rt98,rt155,rt215,rt215,rt96,rt97],
quote90 11937 133005561046 359128455 152875292 1731290 0 0 0 0 0 0 [rt3,rt1,rt1,rt3,rt654,rt461,rt3,rt43,rt0,rt0,rt1,rt0,rt0,rt2,rt1,rt2,rt0,rt0,rt0,rt910,rt154,rt3,rt537,rt96,rt97] [rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt64,rt64,rt34,rt98,rt98,rt98,rt34,rt98,rt98,rt98,rt34,rt98,rt155,rt215,rt215,rt96,rt97],
quote90 11937 128837357178 4669186324 158655872 1665236 0 0 0 0 0 0 [rt3,rt3,rt0,rt1,rt1,rt894,rt0,rt895,rt2,rt0,rt1,rt0,rt1,rt1,rt2,rt0,rt0,rt1,rt3,(128427523,2081008),(72874415,3778391),rt3,(160734340,1641486),rt911,rt912] [rt44,rt44,rt44,rt44,rt44,rt44,rt462,rt462,rt913,rt913,rt668,rt7,rt7,rt7,rt668,rt7,rt7,rt7,rt668,rt7,(119504199,2252444),(113982712,2364055),(113982712,2364055),rt911,rt912]]
private theorem success : checkAll p_24_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨33180879882178712,51651875593116040,47007871552919552,59236542578055472,41840543594581952,55561229733156208,53768226263220392,61246587715993248⟩,⟨33180878511578848,48253694308402608,42583232847682616,54192196457448104,38979760461848872,51456788153520080,47517250877352448,56530426381965368⟩,⟨19492253763428572,36624573095779504,39264754535421976,46593366574698576,33706266010233564,43580027990652448,42687740426693680,49047743758195920⟩,⟨19492249577559860,34851223575509560,39264750349553264,45834786756694216,32055914492252812,42558002827863184,42687736240824968,48389423438013824⟩,⟨16558088898346748,32745624549622112,37467245888187304,43898924375811248,29304752506815160,40372669143218544,41287125384302400,46754067503574632⟩,⟨16072727616842088,32259004844601160,33285411975138864,41668261895493096,27856265490772512,39505957015229520,38253689621158064,45044884927681040⟩,⟨13905011943822696,29246755868356544,33285407415719368,40108220243272248,26949834941050676,36715560176340656,37871509858198632,43498522841348448⟩,⟨13905011658696832,29246755583230680,30862857696606416,38750536911281920,25862766072822476,36093159532216112,36036013332444040,42325642613778720⟩,⟨8243868304584034,26974052007845828,28440302748187596,37195547069505328,20971339620187876,34396373551066340,33354438558503400,40540858453225792⟩,⟨8243867758704562,24863608227796012,28440302202308124,36209040121223856,20971339074308404,32883693125651268,33354438012623928,39731120454419848⟩,⟨8243867544146706,24863608013238156,28440301987750268,36209039906666000,20971338859750548,32883692911093412,33354437798066072,39731120239861992⟩,⟨7161525213914409,22805921582736392,28440297710564588,35247191887138372,20856251146047692,31408825751360520,33354433520880392,38941621946073008⟩,⟨7161523857215909,22805920226037892,24893834271091060,33016477757633492,19841825646228208,30771572234023196,30798989361170116,37351894625276784⟩,⟨7161523519938085,13521274379999124,17800909768263174,24374856058955360,14769704593345466,22338341765568448,22970038030054588,28541993964492036⟩,⟨22266758080,5743992454652104,8663417805609832,14407387993503854,9134941088052544,14931630741663816,17798336626904296,23595026280515568⟩]
private theorem credit : claim92 p_24_24_8_0_0 mn introIndices startCap (flat92 62442636073339456) qs92 = true := by decide +kernel
private theorem amount : price p_24_24_8_0_0 lg 62442636073339456 ≤ 109270740216590437 := by decide +kernel
theorem cert : Cert p_24_24_8_0_0 vx1 109270740216590437 := approve _ lg mn tickets _ success 62442636073339456 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_24_24_8_0_0 109270740216590437 ≤ 113485820941704654 := by decide +kernel
end p_24_24_8_0_0_v
namespace p_24_8_8_0_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx17,
vx0,
![438325332472,101577135100,3497355104,0],
vx23,
vx0,
![0,0,0,702604733],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,54983796763,10663300127,2236261144],
![14123827930133,680922923703,150187329291,0],
vx0,
![27564707872140,412952952979,0,0],
![22909134300221,152715486319,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2548210934736,128838461551,18721401246,458201465]
  | some i => match i.val with
    | 1 => ![339162332019,51041109131,8669967048,546762981]
    | 3 => ![805804793801,56824507411,12098327610,292190407]
    | 4 => ![1471964133801,52578385776,19235937754,354778694]
    | 5 => vx4
    | 7 => vx4
    | 9 => ![2231840862671,133067312960,22529753457,527080882]
    | 10 => ![2094334839955,131217734240,15954821594,562667710]
    | 12 => ![2277692870346,134477526112,18775008396,515406040]
    | 13 => ![2094334839955,131217734240,16578821642,562667710]
    | 15 => ![2454536048946,138262834791,20667996757,477081625]
    | 16 => ![3350924648526,147315152898,24618835857,344581365]
    | 17 => vx4
    | 18 => ![2339107487425,133063880874,18068064596,501626882]
    | 23 => ![2454321402456,133006373309,18039292774,477125445]
    | 24 => ![2454321402456,133006373309,18039292774,477125445]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt786,rt2,rt2,rt465,rt466,rt467,rt2,(94479773,2879280),rt1,rt0,rt0,rt1,rt3,rt1,rt0,rt1,rt2,rt3,rt2,rt468,rt300,rt3,rt538,rt130,rt87] [rt48,rt48,rt48,rt48,rt48,rt48,rt898,rt898,rt177,rt177,rt71,rt21,rt21,rt21,rt71,rt21,rt21,rt21,rt71,rt21,rt21,rt216,rt216,rt130,rt87],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt1,rt533,rt1,rt469,(176273060,1482188),rt470,(234176107,1084722),(115642493,2326635),rt0,rt0,rt3,rt1,rt0,rt1,rt1,rt3,rt0,rt0,rt0,rt471,rt472,rt3,rt914,rt211,rt212] [rt49,rt49,rt49,rt49,rt49,rt49,rt899,rt899,rt178,rt178,rt116,rt30,rt30,rt30,rt116,rt30,rt30,rt30,rt116,rt30,rt30,rt483,rt483,rt211,rt212],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt1,rt1,rt1,rt0,rt0,rt473,rt0,(159701815,1653284),rt0,rt0,(287968326,860380),rt2,rt3,rt5,rt0,rt0,rt2,rt13,rt0,rt474,rt900,rt3,(201474179,1273332),rt327,rt328] [rt117,rt117,rt117,rt117,rt117,rt117,rt475,rt475,rt476,rt476,rt259,rt35,rt35,rt35,rt259,rt35,rt35,rt35,rt259,rt35,rt901,rt915,rt915,rt327,rt328],
quote90 11937 131216935897 4503240457 135210282 1975877 0 0 0 0 0 0 [rt6,rt2,rt5,rt6,rt5,rt27,rt2,rt175,rt10,rt0,rt1,rt2,rt26,rt0,rt2,rt10,rt26,rt2,rt5,rt66,rt62,rt1,rt267,rt33,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt25,rt25,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt89,rt89,rt33,rt36],
quote90 11937 131216935897 4788317419 135210282 1975877 0 0 0 0 0 0 [rt1,rt1,rt0,rt2,rt2,rt27,rt0,rt175,rt0,rt1,rt3,rt1,rt2,rt3,rt1,rt2,rt3,rt0,rt1,rt66,rt62,rt1,rt267,rt33,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt25,rt25,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt89,rt89,rt33,rt36],
quote90 11937 133066504050 4305866649 190930042 1360717 0 0 0 0 0 0 [rt0,rt3,rt3,rt2,rt2,rt1,rt5,(175283337,1490390),rt5,rt3,rt1,rt3,rt0,rt3,rt1,rt1,rt1,rt2,rt3,(137388352,1943057),(66843266,4130930),rt3,(199373029,1290745),rt902,rt903] [rt260,rt260,rt260,rt260,rt260,rt260,rt904,rt904,rt905,rt905,rt663,rt179,rt179,rt179,rt663,rt179,rt179,rt179,rt663,rt179,rt179,(118180441,2277876),(118180441,2277876),rt902,rt903],
quote90 11937 131216935897 4907401961 135210282 1975877 0 0 0 0 0 0 [rt2,rt0,rt1,rt0,rt0,rt2,rt0,rt175,rt0,rt10,rt0,rt5,rt5,rt1,rt2,rt1,rt1,rt0,rt3,rt66,rt62,rt1,rt0,rt33,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt25,rt25,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt89,rt89,rt33,rt36],
quote90 11937 134476731276 4040590543 159110168 1660045 0 0 0 0 0 0 [rt0,(302822660,808153),rt2,rt0,rt0,rt477,rt5,(152105898,1740081),rt0,rt0,rt5,rt0,rt3,rt0,rt1,rt2,rt1,rt1,rt0,rt478,rt479,rt3,(199891552,1286448),rt261,rt262] [rt50,rt50,rt50,rt50,rt50,rt50,rt180,rt180,rt181,rt181,rt118,rt31,rt31,rt31,rt118,rt31,rt31,rt31,rt118,rt31,rt31,rt669,rt669,rt261,rt262],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt1,rt0,rt10,rt10,rt6,rt78,rt2,rt883,rt6,rt1,rt0,rt6,rt2,rt10,rt1,rt5,rt0,rt0,rt0,rt350,rt62,rt1,rt267,rt33,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt25,rt25,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt89,rt89,rt33,rt36],
quote90 11937 138262037610 3820613317 175152444 1491475 0 0 0 0 0 0 [rt2,rt2,rt2,rt5,rt5,rt1,rt2,rt884,rt0,rt1,rt2,rt2,rt0,rt0,rt5,rt2,rt0,rt14,rt6,rt534,rt535,rt3,(201891407,1269874),rt263,rt87] [rt19,rt19,rt19,rt19,rt19,rt19,rt65,rt65,rt330,rt330,rt131,rt41,rt41,rt41,rt131,rt41,rt41,rt41,rt131,rt41,rt536,rt670,rt670,rt263,rt87],
quote90 11625 147314363613 263854241 202924386 1261313 0 0 0 0 0 0 [rt1,rt3,rt1,rt0,rt1,rt1,rt1,rt887,rt0,rt2,rt1,rt0,rt3,rt0,rt0,rt2,rt0,rt2,rt1,rt480,rt481,rt1,rt1,rt264,rt265] [rt18,rt18,rt18,rt18,rt18,rt18,rt63,rt63,rt182,rt182,rt119,rt37,rt37,rt37,rt119,rt37,rt37,rt37,rt119,rt37,rt482,rt671,rt671,rt264,rt265],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt2,rt2,rt0,rt2,rt6,rt27,rt0,rt175,rt6,rt0,rt0,rt1,rt5,rt0,rt2,rt6,rt1,rt2,rt0,rt66,rt62,rt2,rt267,rt33,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt5,rt25,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt89,rt89,rt33,rt36],
quote90 11937 133063094473 4755954508 153119121 1728504 0 0 0 0 0 0 [rt5,rt2,rt2,rt1,rt0,(182505641,1430535),rt1,(147742049,1789946),rt3,rt3,rt3,rt0,rt1,rt1,rt3,rt3,rt2,rt2,rt1,(126890260,2110542),(68888152,4003569),rt3,(200586067,1280692),rt906,rt907] [rt266,rt266,rt266,rt266,rt266,rt266,rt908,rt908,rt909,rt909,rt667,rt214,rt214,rt214,rt667,rt214,rt214,rt214,rt667,rt214,(112967266,2388281),(118899482,2264062),(118899482,2264062),rt906,rt907],
quote90 11937 133005561046 1740544942 152875292 1731290 0 0 0 0 0 0 [rt13,rt1,rt0,rt2,rt654,rt461,rt5,rt43,rt1,rt1,rt0,rt1,rt0,rt2,rt0,rt1,rt3,rt2,rt5,rt910,rt154,rt3,rt539,rt96,rt97] [rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt64,rt64,rt34,rt98,rt98,rt98,rt34,rt98,rt98,rt98,rt34,rt98,rt155,rt217,rt217,rt96,rt97],
quote90 11937 133005561046 359128455 152875292 1731290 0 0 0 0 0 0 [rt3,rt3,rt3,rt0,rt654,rt461,rt3,rt43,rt0,rt0,rt3,rt1,rt0,rt2,rt2,rt0,rt0,rt0,rt0,rt910,rt154,rt3,rt539,rt96,rt97] [rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt64,rt64,rt34,rt98,rt98,rt98,rt34,rt98,rt98,rt98,rt34,rt98,rt155,rt217,rt217,rt96,rt97],
quote90 11937 128837357178 4669186324 158655872 1665236 0 0 0 0 0 0 [rt3,rt3,rt0,rt1,rt1,rt894,rt0,rt895,rt1,rt0,(281349020,883653),rt1,rt3,rt1,rt0,rt1,rt1,rt1,rt0,(128427523,2081008),(72874415,3778391),rt3,rt1,rt911,rt912] [rt44,rt44,rt44,rt44,rt44,rt44,rt462,rt462,rt913,rt913,rt668,rt7,rt7,rt7,rt668,rt7,rt7,rt7,rt668,rt7,(119504199,2252444),(120301167,2237132),(120301167,2237132),rt911,rt912]]
private theorem success : checkAll p_24_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨33180866157261916,51651861868199240,47007857828002760,59236528853138688,41840529869665152,55561216008239408,53768212538303600,61246573991076448⟩,⟨33180864786667756,48253680583491512,42583219122771528,54192182732537016,38979746736937784,51456774428608992,47517237152441360,56530412657054288⟩,⟨19492240038518880,36624559370869808,39264740810512272,46593352849788880,33706252285323912,43580014265742744,42687726701783976,49047730033286224⟩,⟨19492238349879448,34851212347829144,39264739121872840,45834775529013800,32055903264572396,42557991600182768,42687725013144544,48389412210333400⟩,⟨16558080274264464,32745615925539832,37467237264105016,43898915751728960,29304743882732876,40372660519136256,41287116760220112,46754058879492344⟩,⟨16072719056085000,32258996283844152,33285403414381836,41668253334736072,27856256930015496,39505948454472504,38253681060401040,45044876366924016⟩,⟨13905006174918888,29246750099452736,33285401646815556,40108214474368440,26949829172146868,36715554407436848,37871504089294824,43498517072444648⟩,⟨13905005889796016,29246749814329864,30862851927705604,38750531142381104,25862760303921664,36093153763315304,36036007563543240,42325636844877904⟩,⟨8243866037750396,26974049741012196,28440300481353956,37195544802671688,20971337353354236,34396371284232700,33354436291669776,40540856186392160⟩,⟨8243865491874180,24863605960965636,28440299935477740,36209037854393472,20971336807478020,32883690858820884,33354435745793560,39731118187589472⟩,⟨8243865277317044,24863605746408500,28440299720920604,36209037639836336,20971336592920884,32883690644263748,33354435531236424,39731117973032336⟩,⟨7161525425874777,22805921794696756,28440297922524948,35247192099098736,20856251358008060,31408825963320888,33354433732840768,38941622158033376⟩,⟨7161524069182077,22805920438004056,24893834483057220,33016477969599708,19841825858194376,30771572445989364,30798989573136292,37351894837242944⟩,⟨7161523731906193,16114542470937486,13058934430114110,24374856270923484,14769704805313574,22338341977536556,22970038242022692,28541994176460148⟩,⟨22478726608,5743992666620632,8663418017578360,14407388205472382,9134941300021072,14931630953632344,17798336838872824,23595026492484096⟩]
private theorem credit : claim92 p_24_8_8_0_0 mn introIndices startCap (flat92 62442622231605744) qs92 = true := by decide +kernel
private theorem amount : price p_24_8_8_0_0 lg 62442622231605744 ≤ 109321019637235264 := by decide +kernel
theorem cert : Cert p_24_8_8_0_0 vx1 109321019637235264 := approve _ lg mn tickets _ success 62442622231605744 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_24_8_8_0_0 109321019637235264 ≤ 113536100362349481 := by decide +kernel
end p_24_8_8_0_0_v
namespace p_25_16_0_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx6,
vx0,
![3119939813602,15673785262,37265870222,0],
![0,142459587807,0,0],
vx0,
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
![8856529170046,612623613095,120692390430,2444017446],
![0,18975289492,30962751827,0],
![30506618134902,453999671045,0,0],
![22856032845581,152187046070,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2513959183260,128783685514,18469757271,464365874]
  | some i => match i.val with
    | 1 => ![339162335914,51041092931,8669967053,546762873]
    | 3 => vx10
    | 4 => ![1486498394566,51596681600,19235937922,385046874]
    | 5 => vx2
    | 7 => vx2
    | 9 => ![2236194191593,130977594358,22840338648,525972476]
    | 10 => vx2
    | 12 => ![2288601476260,131788081711,17852061373,512628528]
    | 13 => vx14
    | 15 => ![2454535927355,134354413001,20667996710,477028172]
    | 16 => ![3350924657260,144294545322,24618835859,346228719]
    | 17 => vx2
    | 18 => ![2336061565135,132426407163,18255145398,502275870]
    | 23 => ![2454321341260,132080177924,18036489679,477073918]
    | 24 => ![2454321341260,132080177924,18036489679,477073918]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt2,rt532,rt2,rt295,rt249,rt250,rt0,rt839,rt3,rt3,(270615633,921391),rt3,rt1,rt3,rt13,rt0,rt2,rt0,rt2,rt635,rt636,rt3,rt384,rt126,rt135] [rt17,rt17,rt17,rt17,rt17,rt17,rt410,rt410,rt349,rt349,rt158,rt45,rt45,rt45,rt158,rt45,rt45,rt45,rt158,rt45,rt45,rt53,rt53,rt126,rt135],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt0,rt1,rt0,rt298,(175246134,1490698),rt299,(233274085,1089819),(115197050,2335193),rt0,rt1,rt3,rt2,rt0,rt0,rt2,rt3,rt0,rt0,rt1,rt637,rt638,(266467306,935976),rt878,rt455,rt456] [rt29,rt29,rt29,rt29,rt29,rt29,rt672,rt672,rt320,rt320,rt159,rt46,rt46,rt46,rt159,rt46,rt46,rt46,rt159,rt46,rt46,rt639,rt880,rt455,rt456],
quote90 11937 51595897299 8113847135 204849302 1250436 204849302 1250436 160421219 1645064 80404011 3407490 [rt3,rt3,rt1,rt0,rt0,rt0,rt0,rt840,rt2,rt5,rt3,rt0,rt3,rt0,rt1,rt1,rt0,rt13,rt13,rt640,(121589063,2212389),rt0,(172282592,1515259),rt916,rt917] [rt90,rt90,rt90,rt90,rt90,rt90,rt331,rt331,rt1,rt3,rt1,rt183,rt183,rt183,rt918,rt183,rt183,rt183,rt0,rt183,rt183,rt642,(122172008,2201190),rt916,rt917],
quote90 11937 131216935897 4503240457 135210282 1975877 0 0 0 0 0 0 [rt6,rt0,rt10,rt2,rt6,rt27,rt1,rt104,rt5,rt2,rt5,rt0,rt2,rt1,rt10,rt10,rt14,rt6,rt6,rt115,rt6,rt1,rt153,rt58,rt59] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt2,rt0,rt0,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt0,rt9,rt9,rt166,rt139,rt58,rt59],
quote90 11937 131216935897 4788317419 135210282 1975877 0 0 0 0 0 0 [rt2,rt2,rt1,rt0,rt1,rt27,rt1,rt104,rt0,rt1,rt1,rt3,rt0,rt3,rt0,rt0,rt3,rt2,rt0,rt115,rt105,rt3,rt153,rt58,rt59] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt236,rt236,rt32,rt9,rt9,rt9,rt32,rt9,rt9,rt9,rt32,rt9,rt9,rt166,rt139,rt58,rt59],
quote90 11937 130976773617 4382072626 193562121 1338903 0 0 0 0 0 0 [rt0,rt3,rt2,rt1,rt0,rt0,rt3,(177217838,1474358),rt2,rt3,rt3,rt3,rt1,rt1,rt3,rt2,rt1,rt1,rt13,(155235644,1704318),(118047471,2280431),(275528714,904117),(170181699,1533533),(135618008,1969733),(139330912,1913786)] [rt673,rt673,rt673,rt673,rt673,rt673,(98764252,2753769),(98764252,2753769),rt3,rt1,(199058062,1293356),rt484,rt484,rt484,(199058062,1293356),rt484,rt484,rt484,(199058062,1293356),rt484,rt484,(119483303,2252845),(120682186,2229812),(135618008,1969733),(139330912,1913786)],
quote90 11937 131216935897 4907401961 135210282 1975877 0 0 0 0 0 0 [rt5,rt0,rt1,rt1,rt5,rt5,rt0,rt104,rt1,rt2,rt2,rt2,rt0,rt1,rt0,rt0,rt2,rt2,rt0,rt115,rt105,rt2,rt153,rt58,rt59] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt236,rt236,rt32,rt9,rt9,rt9,rt32,rt9,rt9,rt9,rt32,rt9,rt9,rt166,rt139,rt58,rt59],
quote90 11937 131787290309 4142799575 151288585 1749421 0 0 0 0 0 0 [rt2,rt3,rt0,rt0,rt1,rt779,rt1,(146426003,1806875),rt0,rt0,rt1,rt0,rt3,rt1,rt2,rt2,rt0,rt13,rt0,rt780,rt781,rt3,(170774353,1527759),rt644,rt645] [rt85,rt85,rt85,rt85,rt85,rt85,rt321,rt321,(252153538,986302),(257747457,966634),rt199,rt60,rt60,rt60,rt199,rt60,rt60,rt60,rt199,rt60,rt60,rt882,(121102459,2221738),rt644,rt645],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt0,rt0,rt5,rt6,rt6,rt78,rt5,rt527,rt2,rt5,rt1,rt5,rt0,rt5,rt0,rt2,rt0,rt2,rt5,rt646,rt105,rt2,rt153,rt58,rt59] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt0,rt1,rt0,rt9,rt9,rt9,rt32,rt9,rt9,rt9,rt32,rt9,rt9,(117580810,2289396),rt139,rt58,rt59],
quote90 11937 134353592551 3971230761 175152444 1491475 0 0 0 0 0 0 [rt6,rt5,rt0,rt0,rt0,rt2,rt2,(163808320,1606360),rt0,rt0,rt0,rt2,rt6,rt1,rt10,rt0,rt5,rt10,rt5,rt647,rt10,(279526329,890061),rt885,rt458,rt674] [rt19,rt19,rt19,rt19,rt19,rt19,rt65,rt65,rt5,rt1,rt0,rt47,rt47,rt47,rt2,rt47,rt47,rt47,rt5,rt47,rt47,rt648,rt886,rt458,rt674],
quote90 11937 144293660043 443835066 202924386 1261313 0 0 0 0 0 0 [rt3,rt3,rt2,rt2,rt3,rt1,rt2,rt528,rt1,rt2,rt0,rt0,rt3,rt2,rt1,rt2,rt0,rt3,rt1,rt649,rt650,rt1,rt888,rt459,rt460] [rt18,rt18,rt18,rt18,rt18,rt18,rt63,rt63,(275024802,905888),rt3,rt237,rt54,rt54,rt54,rt1,rt54,rt54,rt54,rt237,rt54,rt651,rt652,rt889,rt459,rt460],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt1,rt0,rt5,rt10,rt6,rt27,rt1,rt104,rt5,rt1,rt0,rt0,rt0,rt1,rt2,rt5,rt2,rt2,rt0,rt115,rt105,rt1,rt153,rt58,rt59] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt2,rt5,rt32,rt9,rt9,rt9,rt32,rt9,rt9,rt9,rt32,rt9,rt9,rt166,rt139,rt58,rt59],
quote90 11937 132425615909 4777118690 154704550 1710387 0 0 0 0 0 0 [rt0,rt1,rt0,rt2,rt0,(184395345,1414874),rt0,(148914175,1776553),rt3,rt1,rt3,rt1,rt1,rt1,rt3,rt1,rt1,rt0,rt0,(144446954,1836696),(119951302,2243854),rt3,(171311063,1523311),(135915312,1965254),(139534308,1910721)] [rt675,rt675,rt675,rt675,rt675,rt675,(101974595,2660649),(101974595,2660649),rt1,rt1,(202268404,1266750),rt540,rt540,rt540,(202268404,1266750),rt540,rt540,rt540,(202268404,1266750),rt540,(124899073,2148797),(118651943,2268817),(121483060,2214426),(135915312,1965254),(139534308,1910721)],
quote90 11937 132079350776 1791594791 152851531 1731561 0 0 0 0 0 0 [rt3,rt3,rt0,rt0,rt297,rt205,rt1,rt43,rt1,rt0,rt1,rt0,rt0,rt1,rt0,rt0,rt1,rt13,rt0,(143932468,1844449),rt200,rt3,rt322,rt140,rt141] [rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt0,rt3,rt1,rt218,rt218,rt218,rt61,rt218,rt218,rt218,rt61,rt218,rt201,(118512227,2271502),rt323,rt140,rt141],
quote90 11937 132079350776 419472151 152851531 1731561 0 0 0 0 0 0 [rt1,rt3,rt3,rt3,rt297,rt205,rt3,rt43,rt2,rt0,rt3,rt1,rt0,rt1,rt0,rt0,rt5,rt0,rt0,(143932468,1844449),rt200,(279522400,890075),rt322,rt140,rt141] [rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt1,rt3,rt61,rt218,rt218,rt218,rt61,rt218,rt218,rt218,rt61,rt218,rt201,(118512227,2271502),rt323,rt140,rt141],
quote90 11937 128782812204 3695314751 156523296 1689605 0 0 0 0 0 0 [rt13,rt3,rt0,rt2,rt0,rt530,rt5,rt531,rt0,rt1,rt3,rt0,rt1,rt0,rt0,rt1,rt1,rt3,rt3,(144951923,1829087),(123342667,2178699),rt1,(173322840,1506638),(136444911,1957273),(139896625,1905262)] [rt38,rt38,rt38,rt38,rt38,rt38,rt207,rt207,rt1,rt3,(207987108,1232706),rt9,rt9,rt9,rt1,rt9,rt9,rt9,rt1,rt9,(128430325,2080954),(118789075,2266183),(122909686,2187017),(136444911,1957273),(139896625,1905262)]]
private theorem success : checkAll p_25_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨30206896970811136,48677892681748464,44033888641551976,56262559666687896,38866560683214376,52587246821788632,50794243351852816,58272604804625672⟩,⟨30206895490229400,45279711287053160,39609249826333168,51218213436098656,36005777440499424,48482805132170632,44543267856003000,53556443360615920⟩,⟨22012503639037568,33016225791035224,36290770798468648,43619382837745248,30948295839456472,40581103352712040,39713756689740352,46073760021242592⟩,⟨16518267743056826,31877241741006520,36290768515050224,42860804922191176,29081932657749772,39584020993360144,39713754406321928,45415441603510784⟩,⟨13584109021560318,29771644672835680,34493266011400872,40924944499024816,26330772630028728,37398689266432088,38313145507515976,43780087626788200⟩,⟨13098749862943438,29285027090702516,30311434221240232,38694284141594464,24882287736873884,36531979261330888,35279711867259432,42070907173782408⟩,⟨10931036342967322,26272780267501164,30311431814864000,37134244642416880,23975859340195308,33741584575485280,34897534257343264,40524547240493080⟩,⟨10931035940437690,26272779864971532,27888881978347284,35776561193022780,22888790354563344,33119183813956968,33062037614184956,39351666895519584⟩,⟨5269895464775770,24000079168037552,25466329908379332,34221574229697056,17997366780379612,31422400711258064,30380465718695184,37566885613417528⟩,⟨5269895316139898,21889635785231340,25466329759743460,33235067678659184,17997366631743740,29909720683086592,30380465570059312,36757148011855192⟩,⟨5269895095243410,21889635564334852,25466329538846972,33235067457762696,17997366410847252,29909720462190104,30380465349162824,36757147790958704⟩,⟨4187554577177696,19831950945999664,25466327073827868,32273221250401648,17882280509310978,28434855114623788,30380462884143720,35967651309336304⟩,⟨4187553367312924,19831949736134892,21919863781188068,30043454411200332,16867855156325222,27797601744120192,27825018871267160,34377924135373792⟩,⟨4187553061611236,10548034402910634,14826939309936322,21401221218858032,11795734135018616,19364371307241588,19996067571727748,25568157753456996⟩,⟨8386899484,5416801017637520,7234529359139042,12651321989877080,7917880770238601,13386684237358844,15152401742478158,20621205209598400⟩]
private theorem credit : claim92 p_25_16_0_0_0 mn introIndices startCap (flat92 59468648911986920) qs92 = true := by decide +kernel
private theorem amount : price p_25_16_0_0_0 lg 59468648911986920 ≤ 111169848090280356 := by decide +kernel
theorem cert : Cert p_25_16_0_0_0 vx1 111169848090280356 := approve _ lg mn tickets _ success 59468648911986920 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_25_16_0_0_0 111169848090280356 ≤ 115097931322551369 := by decide +kernel
end p_25_16_0_0_0_v
namespace p_25_17_16_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx11,
vx0,
![3119939813602,17982430249,23191146093,0],
vx0,
![0,140265626393,14069842240,0],
![0,0,0,524038525],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,539058582738,124300412367,0],
![5500609940800,0,0,2552732369],
![0,47425634549,22368604378,0],
![32017891965978,658720225165,0,0],
vx9] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2454321341260,128957842370,18031607080,477074436]
  | some i => match i.val with
    | 1 => ![339162344146,51041092931,8669967022,546762873]
    | 3 => ![805804793801,56824507411,12098327939,288942867]
    | 4 => ![1486498353957,51596681600,19235937922,385046874]
    | 5 => vx24
    | 7 => vx24
    | 9 => ![2235763217869,131145134908,22888301820,526082124]
    | 10 => ![2094334906201,131217755435,15954821594,562667710]
    | 12 => ![2287664883511,141164589515,17931298205,512866870]
    | 13 => ![2094334906201,131217755435,16578821723,562667710]
    | 15 => ![2454535946857,147688954367,20667996710,477036910]
    | 16 => ![3350924657260,157107858263,24618835860,347180248]
    | 17 => vx24
    | 18 => ![2336629812391,132545387159,18220243465,502154830]
    | 23 => ![2454321341260,141403766183,18031607221,477073974]
    | 24 => ![2454321341260,141403766183,18031607221,477073974]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt532,rt0,rt295,rt249,rt250,rt0,rt676,rt3,rt1,rt3,rt13,rt0,rt1,rt1,rt2,rt0,rt0,rt2,rt635,rt636,rt0,rt807,rt169,rt134] [rt17,rt17,rt17,rt17,rt17,rt17,rt268,rt268,rt1,rt349,rt158,rt45,rt45,rt45,rt158,rt45,rt45,rt45,rt158,rt45,rt45,rt53,rt53,rt169,rt134],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt0,(206338188,1242023),rt0,rt298,rt2,rt299,rt787,rt677,rt1,rt0,rt1,rt0,rt2,rt0,rt2,rt0,rt2,rt5,rt0,rt637,rt638,(205023840,1249450),(126634008,2115465),rt324,rt325] [rt29,rt29,rt29,rt29,rt29,rt29,rt269,rt269,rt320,rt320,rt159,rt46,rt46,rt46,rt159,rt46,rt46,rt46,rt159,rt46,rt46,rt639,(117883527,2283580),rt324,rt325],
quote90 11937 51595897299 8113847135 204849302 1250436 204849302 1250436 160421219 1645064 80404011 3407490 [rt3,rt1,rt1,rt5,rt5,rt296,rt0,rt678,rt0,rt1,rt1,rt2,rt13,rt1,rt0,rt0,rt0,rt13,rt1,rt640,(121589063,2212389),rt1,(134331725,1989116),rt679,rt680] [rt90,rt90,rt90,rt90,rt90,rt90,rt331,rt331,rt3,rt3,rt918,rt183,rt183,rt183,rt918,rt183,rt183,rt183,rt918,rt183,rt183,rt642,(125049328,2145910),rt679,rt680],
quote90 11937 131216935897 4503240457 135210282 1975877 0 0 0 0 0 0 [rt10,rt2,rt10,rt5,rt6,rt27,rt0,rt67,rt6,rt2,rt1,rt5,rt6,rt0,rt2,rt5,rt6,rt6,rt14,rt115,rt6,(211487948,1212924),rt464,rt86,rt106] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt2,rt2,rt2,rt9,rt9,rt9,rt2,rt9,rt9,rt9,rt32,rt9,rt9,rt788,rt326,rt86,rt106],
quote90 11937 131216935897 4788317419 135210282 1975877 0 0 0 0 0 0 [rt0,rt2,rt0,rt2,rt5,rt27,rt0,rt67,rt0,rt0,rt1,rt13,rt0,rt3,rt0,rt0,rt3,rt1,rt1,rt115,rt105,rt1,rt464,rt86,rt106] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt236,rt0,rt32,rt9,rt9,rt9,rt32,rt9,rt9,rt9,rt32,rt9,rt9,rt788,rt326,rt86,rt106],
quote90 11937 131144307098 4375963201 193968589 1335535 0 0 0 0 0 0 [rt2,rt1,rt0,rt0,rt0,rt1,rt2,(177544042,1471654),rt2,rt3,rt3,rt1,rt2,rt1,rt13,rt0,rt3,rt5,rt3,(155348498,1703029),(118039255,2280588),rt1,(132225959,2020846),(130125238,2052500),(136144719,1961797)] [rt270,rt270,rt270,rt270,rt270,rt270,rt919,rt919,rt3,rt3,rt681,rt184,rt184,rt184,rt681,rt184,rt184,rt184,rt681,rt184,rt184,(115759557,2324386),(123089071,2183571),(130125238,2052500),(136144719,1961797)],
quote90 11937 131216935897 4907401961 135210282 1975877 0 0 0 0 0 0 [rt5,rt2,rt2,rt2,rt2,rt2,rt2,rt5,rt5,rt10,rt2,rt26,rt0,rt2,rt2,rt5,rt1,rt0,rt1,rt115,rt105,rt0,rt5,rt86,rt106] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt236,rt0,rt32,rt9,rt9,rt9,rt32,rt9,rt9,rt9,rt32,rt9,rt9,rt788,rt326,rt86,rt106],
quote90 11937 141163752402 3786458193 151960081 1741748 0 0 0 0 0 0 [rt0,rt0,rt0,rt1,rt1,(181124159,1441984),rt2,rt2,rt5,rt0,rt0,rt2,rt1,rt5,rt1,rt1,rt1,rt3,rt5,(143684960,1848178),(119028688,2261579),(215027624,1192922),(132812896,2012002),(130279749,2050172),(136250425,1960204)] [rt682,rt682,rt682,rt682,rt682,rt682,(100418833,2705776),(100418833,2705776),rt1,(257708802,966770),(200712642,1279643),rt485,rt485,rt485,(200712642,1279643),rt485,rt485,rt485,(200712642,1279643),rt485,rt485,(118445012,2272793),(123635451,2173074),(130279749,2050172),(136250425,1960204)],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt5,rt2,rt2,rt6,rt6,rt78,rt6,rt351,rt6,rt0,rt2,rt6,rt2,rt5,rt0,rt2,rt0,rt1,rt0,rt646,rt105,rt2,rt464,rt86,rt106] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt2,rt1,rt32,rt9,rt9,rt9,rt5,rt9,rt9,rt9,rt0,rt9,rt9,rt788,rt326,rt86,rt106],
quote90 11937 147688122285 3457365848 175152444 1491475 0 0 0 0 0 0 [rt5,rt5,rt14,rt6,rt1,rt5,rt2,rt2,rt0,rt1,rt2,rt1,rt6,rt0,rt5,rt0,rt10,rt10,rt10,rt647,(122209850,2200463),(218082863,1175658),(134699980,1983567),rt656,rt657] [rt19,rt19,rt19,rt19,rt19,rt19,rt65,rt65,rt0,rt0,rt0,rt47,rt47,rt47,rt1,rt47,rt47,rt47,rt0,rt47,rt47,rt648,(125392136,2139324),rt656,rt657],
quote90 0 157107037776 0 170456489 1530393 0 0 0 0 0 0 [rt3,rt3,rt1,rt0,rt1,rt251,rt2,rt789,rt1,rt0,rt0,rt1,rt3,rt0,rt1,rt2,rt0,rt3,rt0,rt649,rt650,(234494826,1082921),(144836911,1830820),rt658,rt659] [rt18,rt18,rt18,rt18,rt18,rt18,rt63,rt63,(301594375,812471),rt1,rt1,rt54,rt54,rt54,rt1,rt54,rt54,rt54,rt237,rt54,rt651,rt652,(134828600,1981628),rt658,rt659],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt1,rt1,rt0,rt6,rt5,rt27,rt0,rt67,rt14,rt0,rt5,rt2,rt2,rt3,rt1,rt2,rt0,rt2,rt2,rt115,rt105,(211487948,1212924),rt464,rt86,rt106] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt1,rt0,rt32,rt9,rt9,rt9,rt32,rt9,rt9,rt9,rt32,rt9,rt9,rt788,rt326,rt86,rt106],
quote90 11937 132544544262 4773170288 154408771 1713767 0 0 0 0 0 0 [rt2,rt2,rt2,rt1,rt5,(184042800,1417795),rt1,(148728867,1778670),rt0,rt3,rt3,rt2,rt0,rt3,rt0,rt1,rt3,rt2,rt2,(144364831,1837934),(119962135,2243646),rt1,(133366622,2003658),(130425517,2047975),(136350150,1958701)] [rt271,rt271,rt271,rt271,rt271,rt271,rt920,rt920,rt3,rt3,rt683,rt219,rt219,rt219,rt683,rt219,rt219,rt219,rt683,rt219,(124910353,2148580),(116134855,2317176),(124150914,2163171),(130425517,2047975),(136350150,1958701)],
quote90 11937 141402892486 1277709977 152810159 1732034 0 0 0 0 0 0 [rt13,rt1,rt1,rt1,rt1,rt120,rt1,rt43,rt0,rt5,rt5,rt0,rt2,rt1,rt1,rt0,rt0,rt3,rt5,rt352,rt200,rt1,rt783,rt209,rt210] [rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt3,rt3,rt1,rt55,rt55,rt55,rt61,rt55,rt55,rt55,rt61,rt55,rt201,rt541,rt784,rt209,rt210],
quote90 2277 141402892486 11057039 152810159 1732034 0 0 0 0 0 0 [rt3,(290832319,850310),rt3,rt3,rt272,rt0,rt893,rt43,rt1,rt2,rt3,rt2,rt0,rt0,rt0,rt0,rt2,rt1,rt0,rt352,rt200,rt897,rt783,rt209,rt210] [rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt3,(264587473,942585),rt61,rt55,rt55,rt55,rt61,rt55,rt55,rt55,rt61,rt55,rt201,rt541,rt784,rt209,rt210],
quote90 11937 128957011321 2999620597 152810159 1732034 0 0 0 0 0 0 [rt0,rt1,rt1,rt1,rt0,rt120,rt2,rt43,rt0,rt0,rt3,rt0,rt1,rt2,rt0,rt1,rt0,rt3,rt13,rt352,rt200,rt897,rt783,rt209,rt210] [rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt3,rt3,rt61,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt61,rt9,rt201,rt6,rt784,rt209,rt210]]
private theorem success : checkAll p_25_17_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨28499035644020528,46970031354957856,42326027314761368,54554698339897288,37158699356423768,50879385494998024,49086382025062208,56564743477835064⟩,⟨28499034163103464,43571849959927216,37901388499207232,49510352108972720,34297916113373488,46774943805044696,42835406528877064,51848582033490000⟩,⟨14810409540571320,31942728872922252,34582910312564720,41911522351841320,29240435353552544,38873242866808112,38005896203836424,44365899535338664⟩,⟨14810405833394520,30169379831344212,34582906605387920,41152943012528872,27374070748087468,37876159083697840,38005892496659624,43707579693848480⟩,⟨11876245597930700,28063781249206064,32785402587771256,39217081075395200,24622909206399112,35690825842802488,36605282083886360,42072224203158584⟩,⟨11390886338593656,27577163566352768,28603570696890472,36986420617244704,23174424212524120,34824115736981132,33571848342909672,40363043649432648⟩,⟨9223171344598794,24564915269132640,28603566816495468,35426379644048344,22267994341826776,32033719577116756,33189669258974732,38816682242124544⟩,⟨9223171153244262,24564915077778108,26181017191153848,34068696405829348,21180925567369912,31411319026763548,31354172826991484,37643802108326152⟩,⟨3562028920202122,22292212623463912,23758463363805684,32513707685123408,16289500235805964,29714534166684428,28672599174121500,35859019068843892⟩,⟨3562028707853218,20181769176944668,23758463151456780,31527201070372504,16289500023457060,28201854074799916,28672598961772596,35049281403568520⟩,⟨3562028486852634,20181768955944084,23758462930456196,31527200849371920,16289499802456476,28201853853799332,28672598740772012,35049281182567936⟩,⟨2479686436572784,18124082805394752,23758458933222952,30565353109796732,16174412368706068,26726986974018876,28672594743538768,34259783168731388⟩,⟨2479680942113220,18124077310935188,20211991355988360,28337231106199984,15159982731125520,26089729318920488,26117146446067428,32670051710174092⟩,⟨2479680704476524,8841433924222857,13119066952801608,19693933223880920,10087861777883904,17656498950106876,18288195214593024,23860519141185320⟩,⟨3693810228,5236297036114134,6451062802768868,11687356145072772,7175463509197343,12462533856908994,13626522618155982,18913592965867632⟩]
private theorem credit : claim92 p_25_17_16_0_0 mn introIndices startCap (flat92 57760787702771664) qs92 = true := by decide +kernel
private theorem amount : price p_25_17_16_0_0 lg 57760787702771664 ≤ 108865713859506255 := by decide +kernel
theorem cert : Cert p_25_17_16_0_0 vx1 108865713859506255 := approve _ lg mn tickets _ success 57760787702771664 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_25_17_16_0_0 108865713859506255 ≤ 112644809904627324 := by decide +kernel
end p_25_17_16_0_0_v
namespace p_25_17_1_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![836164218609,34199834857,5873841432,90210435],
vx0,
![3119939813602,17710232360,22623157337,0],
![0,0,567988756,0],
![0,139804072282,14069842240,0],
![0,0,0,449686878],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,614789687389,3608051644,0],
![8856529170046,0,120692390430,2492334602],
![0,22068961471,10803864363,0],
![30506618134902,610386126725,20158887465,0],
vx12] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2454321341260,130998175502,18031607080,562668070]
  | some i => match i.val with
    | 1 => ![339162335914,51041092931,8669967022,546762873]
    | 3 => vx10
    | 4 => ![1471964133801,52578385776,19235937922,354778694]
    | 5 => vx18
    | 7 => vx18
    | 9 => ![2231825291575,133124640268,22429126676,542438656]
    | 10 => vx18
    | 12 => ![2288601476260,134829432172,17852061373,526218996]
    | 13 => ![2094334906201,131217741005,16578821723,562668070]
    | 15 => ![2454535927355,140515768930,20667996710,495083998]
    | 16 => ![3350924657260,148493954931,24618836316,413700310]
    | 17 => vx18
    | 18 => ![2346581702260,133617803908,17608992823,537746786]
    | 23 => ![2454321341260,135192015436,18031607221,522769736]
    | 24 => ![2454321341260,135192015436,18031607221,522769736]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt532,(183619750,1421302),rt295,rt249,rt250,(190480601,1364442),rt676,rt3,rt1,rt3,rt13,rt2,rt1,rt1,rt0,rt0,rt0,rt2,rt635,rt636,(257923561,966015),rt384,rt126,rt135] [rt17,rt17,rt17,rt17,rt17,rt17,rt268,rt268,rt1,rt349,rt158,rt45,rt45,rt45,rt158,rt45,rt45,rt45,rt158,rt45,rt45,rt53,rt53,rt126,rt135],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt0,(206338188,1242023),rt0,rt298,rt2,rt299,rt787,rt677,rt2,rt0,rt3,rt1,rt0,rt0,rt1,rt3,rt2,rt1,rt2,rt637,rt638,rt3,rt878,rt455,rt456] [rt29,rt29,rt29,rt29,rt29,rt29,rt269,rt269,rt1,rt320,rt159,rt46,rt46,rt46,rt159,rt46,rt46,rt46,rt159,rt46,rt46,rt639,rt880,rt455,rt456],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt3,rt1,rt1,rt5,rt0,rt296,rt5,rt678,rt3,rt1,rt3,rt5,rt3,rt0,rt0,rt1,rt0,rt3,rt3,rt640,(121311987,2217712),rt3,(172118229,1516621),(136127798,1962052),(139679677,1908531)] [rt84,rt84,rt84,rt84,rt84,rt84,rt313,rt313,rt3,(262652370,949389),rt684,rt185,rt185,rt185,rt684,rt185,rt185,rt185,rt684,rt185,rt185,rt642,(122055451,2203429),(136127798,1962052),(139679677,1908531)],
quote90 11937 131216935897 4503240457 135210282 1975877 0 0 0 0 0 0 [rt5,rt2,rt5,rt6,rt5,rt27,rt5,rt67,rt5,rt0,rt1,rt0,rt5,rt0,rt2,rt2,rt2,rt10,rt10,rt115,rt6,rt3,rt153,rt58,rt59] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt2,rt0,rt2,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt32,rt9,rt9,rt166,rt139,rt58,rt59],
quote90 11937 131216935897 4788317419 135210282 1975877 0 0 0 0 0 0 [rt0,rt1,rt1,rt1,rt0,rt27,rt1,rt67,rt5,rt0,rt3,rt3,rt0,rt1,rt1,rt0,rt3,rt0,rt0,rt115,rt105,rt3,rt153,rt58,rt59] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt236,rt1,rt32,rt9,rt9,rt9,rt32,rt9,rt9,rt9,rt32,rt9,rt9,rt166,rt139,rt58,rt59],
quote90 11937 133123737377 4303779527 190077274 1367784 0 0 0 0 0 0 [rt1,rt3,rt2,rt2,rt1,rt0,rt2,(174709628,1495145),rt0,rt0,rt3,rt3,rt2,rt3,rt1,rt1,rt3,rt1,rt3,(154268086,1715375),(117964184,2282031),rt0,(170132293,1534097),(135605002,1969929),(139322014,1913920)] [rt685,rt685,rt685,rt685,rt685,rt685,(98623809,2757843),(98623809,2757843),rt1,(255404048,974874),(198917618,1294519),rt486,rt486,rt486,(198917618,1294519),rt486,rt486,rt486,(198917618,1294519),rt486,rt486,(117854935,2284130),(120647150,2230485),(135605002,1969929),(139322014,1913920)],
quote90 11937 131216935897 4907401961 135210282 1975877 0 0 0 0 0 0 [rt2,rt0,rt0,rt0,rt0,rt27,rt3,rt67,rt5,rt5,rt5,rt2,rt0,rt2,rt2,rt1,rt1,rt2,rt0,rt115,rt105,rt1,rt2,rt58,rt59] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt1,rt1,rt32,rt9,rt9,rt9,rt32,rt9,rt9,rt9,rt32,rt9,rt9,rt166,rt139,rt58,rt59],
quote90 11937 134828546075 4027220237 151288585 1749421 0 0 0 0 0 0 [rt3,(287936421,860492),rt1,rt1,(244548742,1026110),rt779,rt5,(146456138,1806421),rt0,rt1,rt0,rt1,rt3,rt2,rt0,rt1,rt1,rt3,rt0,rt780,rt781,rt3,(170774353,1527759),rt644,rt645] [rt85,rt85,rt85,rt85,rt85,rt85,rt321,rt321,rt3,(257747457,966634),rt199,rt60,rt60,rt60,rt199,rt60,rt60,rt60,rt199,rt60,rt60,rt882,(121102459,2221738),rt644,rt645],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt1,rt0,rt2,rt6,rt10,rt78,rt6,rt351,rt10,rt1,rt2,rt2,rt0,rt10,rt1,rt10,rt0,rt0,rt0,rt646,rt105,rt0,rt153,rt58,rt59] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt0,rt2,rt5,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt32,rt9,rt9,(117251572,2295721),rt139,rt58,rt59],
quote90 11937 140514920839 3733795284 175152444 1491475 0 0 0 0 0 0 [rt10,rt26,rt5,rt5,rt0,rt0,rt1,rt2,rt2,rt0,rt1,rt5,rt5,rt1,rt2,rt0,rt5,rt6,rt2,rt647,rt6,rt3,rt885,rt458,rt674] [rt19,rt19,rt19,rt19,rt19,rt19,rt65,rt65,rt1,rt2,rt0,rt47,rt47,rt47,rt1,rt47,rt47,rt47,rt2,rt47,rt47,rt648,rt886,rt458,rt674],
quote90 10117 148493069653 199834489 208634130 1229050 0 0 0 0 0 0 [rt3,rt13,rt1,rt0,rt3,rt251,rt0,rt789,rt0,rt2,rt0,rt1,rt3,rt0,rt0,rt2,rt0,rt3,rt0,rt649,rt650,rt1,rt888,rt459,rt460] [rt18,rt18,rt18,rt18,rt18,rt18,rt63,rt63,rt3,rt3,rt237,rt54,rt54,rt54,rt237,rt54,rt54,rt54,rt237,rt54,rt651,rt652,rt889,rt459,rt460],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt3,rt2,rt5,rt5,rt5,rt2,rt2,rt67,rt6,rt1,rt1,rt2,rt2,rt2,rt1,rt2,rt0,rt0,rt1,rt115,rt105,rt0,rt153,rt58,rt59] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt2,rt2,rt32,rt9,rt9,rt9,rt32,rt9,rt9,rt9,rt0,rt9,rt9,rt166,rt139,rt58,rt59],
quote90 11937 133616897815 4737568329 149228681 1772959 0 0 0 0 0 0 [rt2,rt2,rt2,rt2,rt0,(177868551,1468965),rt3,(144955714,1829030),rt3,rt3,rt3,rt0,rt1,rt1,rt3,rt1,rt1,rt0,rt0,(142926595,1859605),(120151851,2240001),rt3,(171430029,1522325),(135946630,1964782),(139555734,1910399)] [rt686,rt686,rt686,rt686,rt686,rt686,(102312772,2650839),(102312772,2650839),rt1,rt3,(202606581,1263947),rt542,rt542,rt542,(202606581,1263947),rt542,rt542,rt542,(202606581,1263947),rt542,(125107895,2144785),(118010984,2281132),(121567424,2212805),(135946630,1964782),(139555734,1910399)],
quote90 11937 135191112730 1620084086 152810159 1732034 0 0 0 0 0 0 [rt13,rt0,rt1,rt2,rt1,rt120,rt1,rt43,rt1,rt2,rt0,rt1,rt0,rt0,rt0,rt1,rt1,rt1,rt0,rt352,rt200,rt3,rt322,rt140,rt141] [rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt3,rt3,rt61,rt55,rt55,rt55,rt61,rt55,rt55,rt55,rt61,rt55,rt201,rt541,rt323,rt140,rt141],
quote90 10225 135191112730 222987754 152810159 1732034 0 0 0 0 0 0 [rt1,rt1,rt3,rt3,rt272,rt120,rt1,rt43,rt0,rt0,(315290874,764315),rt2,rt0,rt5,rt0,rt0,rt2,rt1,rt0,rt352,rt200,rt3,rt322,rt140,rt141] [rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt1,rt3,rt61,rt55,rt55,rt55,rt61,rt55,rt55,rt55,rt61,rt55,rt201,rt541,rt323,rt140,rt141],
quote90 11937 130997344454 1778653247 152810159 1732034 0 0 0 0 0 0 [rt0,rt2,rt0,rt0,rt0,rt120,rt2,rt43,rt2,rt0,rt3,rt2,rt0,rt0,rt1,rt2,rt5,rt13,rt3,rt352,rt200,rt1,rt322,rt140,rt141] [rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt3,rt3,rt61,rt9,rt9,rt9,rt61,rt9,rt9,rt9,rt61,rt9,rt201,rt166,rt323,rt140,rt141]]
private theorem success : checkAll p_25_17_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨26938743356345140,45409739067282464,40765735027085984,52994406052221904,35598407068748376,49319093207322640,47526089737386816,55004451190159680⟩,⟨26938741875763400,42011557672587160,36341096211867168,47950059821632656,32737623826033424,45214651517704632,41275114241537000,50288289746149936⟩,⟨18854941627173884,29735302649245756,33022616615741664,40351228655018264,27464128090553200,37337890070972144,36445602507013376,42805605838515616⟩,⟨13250112420979372,28609086418929068,33022613192972768,39592649600113728,25813777335672316,36315865671282688,36445599084244480,42147286281433328⟩,⟨10315952501047664,26503488152323040,31225109490888224,37656787978512176,23062616109516084,34130532745919448,35044988987003328,40511931106275552⟩,⟨9830581719759544,26016858947518828,27043266078056472,35426115998410708,21614119593690120,33263811118147124,32011543724075672,38802739030598648⟩,⟨7662866964218230,23004610888752068,27043262436114900,33866075263667788,20707689961446212,30473415196736180,31629364878594164,37256377861743984⟩,⟨7662866561688594,23004610486222432,24620712599598180,32508391814273692,19620620975814244,29851014435207868,29793868235435800,36083497516770488⟩,⟨2001724741052467,20731908444314220,22198159184655952,30953403505973736,14729196056656286,28154229987534740,27112294994971796,34298714889694212⟩,⟨2001724592416599,18621465061508016,22198159036020084,29966896954935864,14729195908020418,26641549959363272,27112294846335928,33488977288131876⟩,⟨2001724323965595,18621464793057012,22198158767569080,29966896686484860,14729195639569414,26641549690912268,27112294577884948,33488977019680872⟩,⟨919382629195046,16563778998017006,22198155125845152,29005049302418976,14614108561328314,25166683166641128,27112290936161020,32699479361353640⟩,⟨919368165168534,16563764533990494,18651678579043620,26776918329255336,13599669954180824,24529416541975792,24556833669122728,31109738933229396⟩,⟨919367927531830,7281121147278478,11558754175856882,18133620446936220,8527549000939202,16096186173162172,16727882437648310,22300206364240620⟩,⟨3044410864,5189034254064553,5614774433674466,10803805643328154,6498700584597892,11738508799659324,12113471973861494,17353280188922928⟩]
private theorem credit : claim92 p_25_17_1_0_0 mn introIndices startCap (flat92 56200495266302872) qs92 = true := by decide +kernel
private theorem amount : price p_25_17_1_0_0 lg 56200495266302872 ≤ 107755626620914963 := by decide +kernel
theorem cert : Cert p_25_17_1_0_0 vx1 107755626620914963 := approve _ lg mn tickets _ success 56200495266302872 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_25_17_1_0_0 107755626620914963 ≤ 111352911406180664 := by decide +kernel
end p_25_17_1_0_0_v
namespace p_25_1_0_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx11,
vx0,
![3119939813602,15795134472,23191146093,0],
![0,142452922170,14069842240,0],
vx0,
![0,0,0,524038525],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,7244623633,3608051644,0],
![12008757603308,674319831479,124746750862,2374542980],
![0,7244737795,38949546781,0],
![29938890983030,556395249545,0,0],
vx5] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2454321341260,128957848785,18031607080,477074490]
  | some i => match i.val with
    | 1 => ![339162335914,51041092931,8669967215,546762873]
    | 3 => vx10
    | 4 => ![1471964133801,52578385776,19235937922,354778694]
    | 5 => vx2
    | 7 => vx2
    | 9 => ![2235763201891,131145159109,22888301820,526082124]
    | 10 => vx2
    | 12 => ![2288601476260,131962280828,17852061373,512628528]
    | 13 => vx14
    | 15 => ![2454535927355,134528612118,20667996710,477036910]
    | 16 => ![3350924657260,144468738202,24618835859,350520765]
    | 17 => vx2
    | 18 => ![2336629824941,132545342808,18220243465,502154830]
    | 23 => ![2454321341260,132246615127,18031607221,477074490]
    | 24 => ![2454321341260,132246615127,18031607221,477074490]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt5,rt5,(183619750,1421302),rt295,rt249,rt250,rt0,rt676,rt3,rt3,rt1,rt3,rt0,rt13,rt1,rt0,rt2,rt2,rt1,rt635,rt636,(285709617,868321),rt921,rt127,rt94] [rt17,rt17,rt17,rt17,rt17,rt17,rt268,rt268,rt349,rt349,rt158,rt45,rt45,rt45,rt158,rt45,rt45,rt45,rt158,rt45,rt45,rt487,rt487,rt127,rt94],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt1,rt1,rt2,rt298,rt0,rt299,rt1,rt677,rt1,rt0,rt3,rt2,rt0,rt0,rt1,rt3,rt2,rt0,rt2,rt637,rt638,rt3,(200232276,1283624),rt687,rt688] [rt29,rt29,rt29,rt29,rt29,rt29,rt269,rt269,rt320,rt320,rt159,rt46,rt46,rt46,rt159,rt46,rt46,rt46,rt159,rt46,rt46,(117752366,2286100),(118689768,2268091),rt687,rt688],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt1,rt1,rt0,rt0,rt0,rt296,rt0,rt678,rt0,rt0,rt3,rt0,rt1,rt0,rt0,rt1,rt0,rt1,rt3,rt640,(121311987,2217712),rt1,rt1,(143821827,1846116),(144139457,1841330)] [rt84,rt84,rt84,rt84,rt84,rt84,rt313,rt313,(262652370,949389),rt1,rt684,rt185,rt185,rt185,rt684,rt185,rt185,rt185,rt684,rt185,rt185,(122313139,2198478),(123155243,2182300),(143821827,1846116),(144139457,1841330)],
quote90 11937 131216935897 4503240457 135210282 1975877 0 0 0 0 0 0 [rt5,rt2,rt6,rt5,rt6,rt27,rt0,rt67,rt5,rt0,rt0,rt0,rt10,rt2,rt5,rt2,rt5,rt5,rt5,rt115,rt105,rt1,(204224865,1253965),rt99,rt100] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt1,rt0,rt0,rt9,rt9,rt9,rt0,rt9,rt9,rt9,rt0,rt9,rt9,rt922,rt790,rt99,rt100],
quote90 11937 131216935897 4788317419 135210282 1975877 0 0 0 0 0 0 [rt5,rt2,rt5,rt0,rt0,rt2,rt1,rt67,rt0,rt1,rt1,rt3,rt2,rt13,rt5,rt5,rt3,rt0,rt0,rt115,rt105,rt1,rt1,rt99,rt100] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt236,rt236,rt32,rt9,rt9,rt9,rt32,rt9,rt9,rt9,rt32,rt9,rt9,rt922,rt790,rt99,rt100],
quote90 11937 131144307098 4375963201 193968589 1335535 0 0 0 0 0 0 [rt0,rt13,rt0,rt2,rt5,rt1,rt2,(177544042,1471654),rt2,rt13,rt13,rt1,rt2,rt1,rt3,rt0,rt3,rt0,rt1,(155348498,1703029),(118039255,2280588),rt3,rt1,(143310754,1853817),(143789814,1846598)] [rt270,rt270,rt270,rt270,rt270,rt270,rt919,rt919,rt3,rt3,rt681,rt184,rt184,rt184,rt681,rt184,rt184,rt184,rt681,rt184,rt184,(121912876,2206168),(122004455,2204409),(143310754,1853817),(143789814,1846598)],
quote90 11937 131216935897 4907401961 135210282 1975877 0 0 0 0 0 0 [rt5,rt2,rt1,rt0,(218559157,1172967),rt27,rt0,rt67,rt2,rt14,rt0,rt5,rt2,rt0,rt2,rt5,rt0,rt0,rt1,rt115,rt105,rt2,(204224865,1253965),rt99,rt100] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt1,rt236,rt0,rt9,rt9,rt9,rt32,rt9,rt9,rt9,rt32,rt9,rt9,rt922,rt790,rt99,rt100],
quote90 11937 131961489426 4136179343 151288585 1749421 0 0 0 0 0 0 [rt0,rt3,rt5,rt2,rt1,rt779,rt0,(146456138,1806421),rt0,rt0,rt0,rt2,rt1,rt0,rt0,rt0,rt1,rt1,rt2,rt780,rt781,rt3,rt1,(143468053,1851447),(143897428,1844977)] [rt85,rt85,rt85,rt85,rt85,rt85,rt321,rt321,rt0,rt3,rt199,rt60,rt60,rt60,rt199,rt60,rt60,rt60,rt199,rt60,rt60,(120985011,2223994),(122358646,2197604),(143468053,1851447),(143897428,1844977)],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt0,rt2,rt2,rt6,rt14,rt78,rt2,rt351,rt6,rt1,rt0,rt5,rt2,rt10,rt2,rt10,rt2,rt2,rt5,rt646,rt105,rt2,rt5,rt99,rt100] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt2,rt0,rt0,rt9,rt9,rt9,rt32,rt9,rt9,rt9,rt0,rt9,rt9,(120171440,2239625),rt790,rt99,rt100],
quote90 11937 134527791668 3964517752 175152444 1491475 0 0 0 0 0 0 [rt5,rt10,rt10,rt14,rt5,rt2,rt0,rt923,rt2,rt0,rt0,rt0,rt26,rt0,rt2,rt1,rt2,rt14,rt5,rt647,rt6,rt3,rt1,rt689,rt690] [rt19,rt19,rt19,rt19,rt19,rt19,rt65,rt65,rt5,rt2,rt0,rt47,rt47,rt47,rt2,rt47,rt47,rt47,rt1,rt47,rt47,(122784331,2189426),(123470957,2176234),rt689,rt690],
quote90 11937 144467859161 433444901 170456489 1530393 0 0 0 0 0 0 [rt3,rt1,rt0,rt1,rt3,rt251,rt2,rt789,rt0,rt0,rt0,rt5,rt1,rt1,rt0,rt0,rt0,rt1,rt1,rt649,rt650,rt1,(218435180,1173668),rt691,rt692] [rt18,rt18,rt18,rt18,rt18,rt18,rt63,rt63,rt3,rt1,rt237,rt54,rt54,rt54,rt237,rt54,rt54,rt54,rt237,rt54,rt651,(125308829,2140925),(129479729,2062227),rt691,rt692],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt0,rt5,rt2,rt5,rt5,rt27,rt5,rt67,rt6,rt0,rt0,rt0,rt0,rt2,rt0,rt2,rt5,rt2,rt2,rt115,rt105,rt2,(204224865,1253965),rt99,rt100] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt0,rt2,rt32,rt9,rt9,rt9,rt32,rt9,rt9,rt9,rt32,rt9,rt9,rt922,rt790,rt99,rt100],
quote90 11937 132544544262 4773170288 154408771 1713767 0 0 0 0 0 0 [rt1,rt1,rt0,rt2,rt0,(184042800,1417795),rt1,(148728867,1778670),rt3,rt0,(316263226,760897),rt0,rt0,rt3,rt3,rt1,rt3,rt2,rt0,(144364831,1837934),(119962135,2243646),rt3,(206964890,1238482),(143611033,1849292),(143995245,1843503)] [rt271,rt271,rt271,rt271,rt271,rt271,rt920,rt920,rt3,rt3,rt683,rt219,rt219,rt219,rt683,rt219,rt219,rt219,rt683,rt219,(124910353,2148580),(121220271,2219474),(122680596,2191419),(143611033,1849292),(143995245,1843503)],
quote90 11937 132245818910 1782419582 152810159 1732034 0 0 0 0 0 0 [rt3,rt1,rt1,rt0,rt272,rt120,rt2,rt43,rt1,rt1,rt0,rt1,rt1,rt0,rt2,rt0,rt1,rt3,rt3,rt352,rt200,rt0,rt1,rt186,rt187] [rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt3,rt0,rt61,rt55,rt55,rt55,rt61,rt55,rt55,rt55,rt61,rt55,rt201,(121099737,2221790),(123469518,2176262),rt186,rt187],
quote90 11937 132245818910 408626555 152810159 1732034 0 0 0 0 0 0 [rt1,rt1,rt1,rt1,rt272,rt120,rt1,rt43,rt2,rt1,rt3,rt2,rt2,rt2,rt1,rt5,rt2,rt2,rt0,rt352,rt200,rt3,rt1,rt186,rt187] [rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt3,rt1,rt61,rt55,rt55,rt55,rt61,rt55,rt55,rt55,rt61,rt55,rt201,(121099737,2221790),(123469518,2176262),rt186,rt187],
quote90 11937 128957011321 2999620597 152810159 1732034 0 0 0 0 0 0 [rt2,rt3,rt0,rt2,rt0,rt120,rt1,rt43,rt2,rt1,rt3,rt1,rt1,rt1,rt1,rt0,rt1,rt13,rt3,rt352,rt200,rt1,(208295821,1230961),rt186,rt187] [rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt1,(264587473,942585),rt61,rt9,rt9,rt9,rt61,rt9,rt9,rt9,rt61,rt9,rt201,(121099737,2221790),(123469518,2176262),rt186,rt187]]
private theorem success : checkAll p_25_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨28499026546126008,46970022257063336,42326018216866848,54554689242002768,37158690258529248,50879376397103504,49086372927167688,56564734379940544⟩,⟨28499025065544272,43571840862368024,37901379401648040,49510343011413528,34297907015814296,46774934707485504,42835397431317872,51848572935930808⟩,⟨20415224816954752,31295585839026668,34582899805522568,41911511844799176,29024411280334212,38898173260753040,38005885696794280,44365889028296520⟩,⟨14810396750110750,30169370748060448,34582897522104144,41152933929245104,27374061664803700,37876150000414072,38005883413375856,43707570610564704⟩,⟨11876238028614242,28063773679889612,32785395018454792,39217073506078744,24622901637082652,35690818273486012,36605274514569896,42072216633842120⟩,⟨11390878660172458,27577155887931556,28603563018469264,36986412938823496,23174416534102920,34824108058559916,33571840664488468,40363035971011440⟩,⟨9223165140196352,24564909064730188,28603560612093020,35426373439645904,22267988137424332,32033713372714300,33189663054572288,38816676037722112⟩,⟨9223164737666716,24564908662200552,26181010775576304,34068689990251800,21180919151792364,31411312611185988,31354166411413964,37643795692748608⟩,⟨3562024262004795,22292207965266576,23758458705608360,32513703026926080,16289495577608636,29714529508487088,28672594515924196,35859014410646560⟩,⟨3562024113368919,20181764582460364,23758458556972484,31527196475888204,16289495428972760,28201849480315612,28672594367288320,35049276809084220⟩,⟨3562023892472411,20181764361563856,23758458336075976,31527196254991696,16289495208076252,28201849259419104,28672594146391812,35049276588187712⟩,⟨2479683374406710,18124079743228672,23758455871056880,30565350047630656,16174409306539994,26726983911852796,28672591681372716,34259780106565312⟩,⟨2479681354894890,18124077723716852,20211991768770032,28337231518981680,15159983143907190,26089729731702152,26117146858849116,32670052122955760⟩,⟨2479681117258190,8841434337004410,13119067365583276,19693933636662592,10087862190665568,17656499362888536,18288195627374696,23860519553966992⟩,⟨4106591896,5236297448895803,6451063215550536,11687356557854440,7175463921979011,12462534269690662,13626523030937650,18913593378649300⟩]
private theorem credit : claim92 p_25_1_0_0_0 mn introIndices startCap (flat92 57760778650441304) qs92 = true := by decide +kernel
private theorem amount : price p_25_1_0_0_0 lg 57760778650441304 ≤ 110930660217465835 := by decide +kernel
theorem cert : Cert p_25_1_0_0_0 vx1 110930660217465835 := approve _ lg mn tickets _ success 57760778650441304 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_25_1_0_0_0 110930660217465835 ≤ 114709756262586904 := by decide +kernel
end p_25_1_0_0_0_v
namespace p_25_24_16_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx6,
vx0,
![1843486257574,476638805,26806456358,0],
vx25,
vx0,
![0,0,7179355716,601367812],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,556746477810,6025957097,2563040905],
![6236932715356,0,112655820129,0],
![0,42414568460,31267297669,0],
![32558022747450,670367689680,0,0],
vx9] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2513959183260,128783671274,18469757271,464366006]
  | some i => match i.val with
    | 1 => ![339162344842,51041092931,8669967053,546762873]
    | 3 => vx10
    | 4 => ![1471964133801,52578385776,19235937870,354778694]
    | 5 => vx2
    | 7 => vx2
    | 9 => ![2234870007337,131577199118,22817929196,526309608]
    | 10 => vx2
    | 12 => ![2284719656413,132688753844,18180486894,513616784]
    | 13 => vx14
    | 15 => ![2454535947553,136475360678,20667996710,477028172]
    | 16 => ![3350924657260,145302420594,24618835859,344808031]
    | 17 => vx2
    | 18 => ![2337301386201,132685889193,18178992319,502011718]
    | 23 => ![2454321341260,132414094956,18036489679,477073918]
    | 24 => ![2454321341260,132414094956,18036489679,477073918]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt2,rt0,rt295,rt249,rt250,(190419577,1364948),rt839,rt3,rt3,rt0,rt1,rt0,rt3,rt3,rt1,rt2,rt1,rt0,rt924,rt925,(186590850,1396678),(115248779,2334199),rt169,rt134] [rt17,rt17,rt17,rt17,rt17,rt17,rt410,rt410,rt488,rt488,rt273,rt73,rt73,rt73,rt273,rt73,rt73,rt73,rt273,rt73,rt73,(107285024,2523849),(107285024,2523849),rt169,rt134],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt1,rt1,rt1,rt298,(175246134,1490698),rt299,rt1,(115197050,2335193),rt0,rt1,rt1,rt1,rt3,rt1,rt1,rt3,rt3,rt0,rt5,rt926,rt927,(195134595,1325872),(120525866,2232815),rt324,rt325] [rt29,rt29,rt29,rt29,rt29,rt29,rt672,rt672,rt489,rt489,rt274,rt74,rt74,rt74,rt274,rt74,rt74,rt74,rt274,rt74,rt74,(109475670,2471584),(112197461,2406647),rt324,rt325],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt3,(321460933,742622),rt1,rt0,rt0,rt296,rt0,rt840,rt0,rt0,rt3,rt1,rt0,rt1,rt0,rt0,rt0,rt3,rt13,rt928,(96978192,2805577),rt1,(128059220,2088084),(130636311,2044799),(136494362,1956528)] [rt84,rt84,rt84,rt84,rt84,rt84,rt313,rt313,rt1,(209967313,1221516),(163529897,1609542),rt490,rt490,rt490,(163529897,1609542),rt490,rt490,rt490,(163529897,1609542),rt490,rt490,(114036443,2362773),(119210257,2258091),(130636311,2044799),(136494362,1956528)],
quote90 11937 131216935897 4503240457 135210282 1975877 0 0 0 0 0 0 [rt2,rt2,rt6,rt6,rt5,rt27,rt3,rt104,rt10,rt2,rt0,rt0,rt6,rt0,rt10,rt6,rt5,rt10,rt5,rt188,rt142,(201598703,1272300),rt791,rt86,rt106] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt107,rt0,rt2,rt12,rt12,rt12,rt40,rt12,rt12,rt12,rt2,rt12,rt12,rt929,rt792,rt86,rt106],
quote90 11937 131216935897 4788317419 135210282 1975877 0 0 0 0 0 0 [rt1,rt0,rt1,rt0,rt1,rt27,rt2,rt104,rt2,rt2,rt3,rt3,rt2,rt3,rt0,rt0,rt1,rt1,rt2,rt188,rt142,(201598703,1272300),rt791,rt86,rt106] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt107,rt107,rt40,rt12,rt12,rt12,rt40,rt12,rt12,rt12,rt40,rt12,rt12,rt929,rt792,rt86,rt106],
quote90 11937 131576401580 4360206057 193372210 1340477 0 0 0 0 0 0 [rt0,rt1,rt0,rt1,rt0,rt5,rt2,(177079508,1475504),rt0,rt13,rt1,rt3,rt1,rt3,rt3,rt0,rt3,rt2,rt3,(147465132,1793111),(93688432,2906706),(204171758,1254265),(126107716,2125576),(130122579,2052540),(136142900,1961824)] [rt275,rt275,rt275,rt275,rt275,rt275,rt930,rt930,rt931,rt931,rt693,rt189,rt189,rt189,rt693,rt189,rt189,rt189,rt693,rt189,rt189,(113952210,2364782),(117393602,2292993),(130122579,2052540),(136142900,1961824)],
quote90 11937 131216935897 4907401961 135210282 1975877 0 0 0 0 0 0 [rt5,rt1,rt0,rt0,rt1,rt27,rt2,rt104,rt0,rt14,rt5,rt6,rt2,rt0,rt1,rt1,rt2,rt0,rt2,rt188,rt142,rt0,rt791,rt86,rt106] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt107,rt107,rt40,rt12,rt12,rt12,rt40,rt12,rt12,rt12,rt40,rt12,rt12,rt929,rt792,rt86,rt106],
quote90 11937 132687957207 4108570792 154071847 1717617 0 0 0 0 0 0 [rt1,rt1,rt2,rt0,rt0,rt932,rt0,(148453318,1781819),rt5,rt1,rt0,rt1,rt3,rt1,rt0,rt0,rt1,rt1,rt0,rt933,rt934,(205084455,1249107),(126671447,2114746),(130270981,2050304),(136244427,1960294)] [rt121,rt121,rt121,rt121,rt121,rt121,rt491,rt491,rt793,rt1,rt276,rt75,rt75,rt75,rt276,rt75,rt75,rt75,rt276,rt75,rt75,(112918172,2389453),(117918380,2282911),(130270981,2050304),(136244427,1960294)],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt0,rt1,rt2,rt14,rt5,rt78,rt6,rt527,rt10,rt1,rt0,rt10,rt0,rt6,rt1,rt5,rt1,rt0,rt0,rt935,rt142,rt0,rt791,rt86,rt134] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt0,rt2,rt2,rt12,rt12,rt12,rt40,rt12,rt12,rt12,rt40,rt12,rt12,(111894744,2413870),rt792,rt86,rt134],
quote90 11937 136474547240 3889496780 175152444 1491475 0 0 0 0 0 0 [rt5,rt5,rt10,rt2,rt0,rt0,rt2,(163808320,1606360),rt2,rt5,rt0,rt0,rt2,rt0,rt5,rt2,rt5,rt6,rt2,rt936,(97876055,2779533),(208193618,1231539),(128591838,2077851),rt656,rt657] [rt19,rt19,rt19,rt19,rt19,rt19,rt65,rt65,rt1,rt1,rt492,rt76,rt76,rt76,rt492,rt76,rt76,rt76,rt2,rt76,rt76,(114507635,2351531),(119706070,2248565),rt656,rt657],
quote90 11937 145301573324 383717740 202924386 1261313 0 0 0 0 0 0 [rt13,rt1,rt5,rt1,rt3,rt1,rt3,rt528,rt0,rt0,rt0,rt0,rt13,rt0,rt0,rt2,rt2,rt13,rt1,rt937,rt938,(224605582,1138801),(138728769,1922860),rt658,rt659] [rt18,rt18,rt18,rt18,rt18,rt18,rt63,rt63,rt543,rt543,rt301,rt101,rt101,rt101,rt301,rt101,rt101,rt101,rt301,rt101,rt939,(117032133,2299937),(129142534,2067308),rt658,rt659],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt1,rt2,rt1,rt6,rt2,rt27,rt0,rt104,rt10,rt2,rt2,rt2,rt1,rt0,rt2,rt14,rt2,rt0,rt0,rt188,rt142,rt0,rt791,rt86,rt106] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt107,rt0,rt40,rt12,rt12,rt12,rt40,rt12,rt12,rt12,rt40,rt12,rt12,rt929,rt792,rt86,rt106],
quote90 11937 132685107537 4768503611 154059186 1717762 0 0 0 0 0 0 [rt2,rt1,rt5,rt2,rt0,(183626123,1421249),rt3,(148444095,1781924),rt3,rt3,rt3,rt1,rt0,rt3,rt1,rt3,rt3,rt1,rt2,(136549986,1955690),(95641143,2844360),(206047173,1243667),(127266075,2103322),(130427516,2047945),(136351518,1958681)] [rt277,rt277,rt277,rt277,rt277,rt277,rt940,rt940,(207072471,1237874),(207072471,1237874),rt694,rt220,rt220,rt220,rt694,rt220,rt220,rt220,rt694,rt220,(119207143,2258151),(112917217,2389475),(118471918,2272276),(130427516,2047945),(136351518,1958681)],
quote90 11937 132413296833 1773188716 152851531 1731561 0 0 0 0 0 0 [rt1,(290911059,850033),rt1,rt0,rt297,rt205,rt2,rt43,rt0,rt1,rt0,rt2,rt0,rt5,rt0,rt1,rt1,rt1,rt0,rt941,rt332,(208189689,1231561),(128589410,2077898),rt209,rt210] [rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt353,rt353,rt91,rt102,rt102,rt102,rt91,rt102,rt102,rt102,rt91,rt102,rt333,(112826161,2391648),(119703811,2248609),rt209,rt210],
quote90 11937 132413296833 397715170 152851531 1731561 0 0 0 0 0 0 [rt3,rt1,rt13,rt1,rt297,rt205,rt1,rt43,rt2,rt2,rt3,rt0,rt1,rt2,rt2,rt0,rt2,rt1,rt0,rt941,rt332,(208189689,1231561),(128589410,2077898),rt209,rt210] [rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt1,rt1,rt91,rt102,rt102,rt102,rt91,rt102,rt102,rt102,rt91,rt102,rt333,(112826161,2391648),(119703811,2248609),rt209,rt210],
quote90 11937 128782812204 3695314751 156523296 1689605 0 0 0 0 0 0 [rt3,rt3,rt0,rt0,rt0,rt530,rt0,rt531,rt2,rt0,rt3,rt1,rt3,rt1,rt2,rt0,rt2,rt1,rt3,(137234139,1945381),(99008872,2746674),(209281594,1225391),(129263831,2065480),(130953424,2040021),(136711310,1953259)] [rt38,rt38,rt38,rt38,rt38,rt38,rt207,rt207,(214363934,1196673),rt1,rt695,rt12,rt12,rt12,rt695,rt12,rt12,rt12,rt695,rt12,(123404680,2177507),(113103009,2385043),(120331628,2236547),(130953424,2040021),(136711310,1953259)]]
private theorem success : checkAll p_25_24_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨30206896130912428,48677891841849752,44033887801653264,56262558826789192,38866559843315664,52587245981889912,50794242511954112,58272603964726960⟩,⟨30206894650330692,45279710447154440,39609248986434456,51218212596199944,36005776600600716,48482804292271920,44543267016104296,53556442520717216⟩,⟨16518269891867088,33650589224218024,36290770663860496,43619382703137096,30732282138672028,40606044119090968,39713756555132192,46073759886634432⟩,⟨16518267608448664,31877241606398360,36290768380442072,42860804787583016,29081932523141616,39584020858751984,39713754271713768,45415441468902624⟩,⟨13584108886952160,29771644538227524,34493265876792708,40924944364416656,26330772495420572,37398689131823952,38313145372907816,43780087492180032⟩,⟨13098748419512960,29285025647271592,30311432777809380,38694282698163608,24882286293443028,36531977817900040,35279710423828580,42070905730351552⟩,⟨10931034899536472,26272778824070324,30311430371433148,37134243198986024,23975857896764456,33741583132054432,34897532813912412,40524545797062240⟩,⟨10931034699010032,26272778623543884,27888880736919620,35776559951595124,22888789113135684,33119182572529316,33062036372757232,39351665654091928⟩,⟨5269894223348113,24000077926609908,25466328666951676,34221572988269404,17997365538951954,31422399469830420,30380464477267476,37566884371989872⟩,⟨5269894008725373,21889634477816828,25466328452328936,33235066371244664,17997365324329214,29909719375672080,30380464262644736,36757146704440664⟩,⟨5269893787828829,21889634256920284,25466328231432392,33235066150348120,17997365103432670,29909719154775536,30380464041748192,36757146483544120⟩,⟨4187553269763113,19831949638585100,25466325766413292,32273219942987072,17882279201896396,28434853807209224,30380461576729092,35967650001921716⟩,⟨4187552878170525,19831949246992512,21919863292045676,30043453922057912,16867854667182824,27797601254977812,27825018382124728,34377923646231396⟩,⟨4187552572468837,10548033913768186,14826938820793926,21401220729715628,11795733645876216,19364370818099196,19996067082585340,25568157264314592⟩,⟨7897757084,5416800528495120,7234528869996642,12651321500734680,7917880281096201,13386683748216444,15152401253335758,20621204720456000⟩]
private theorem credit : claim92 p_25_24_16_0_0 mn introIndices startCap (flat92 59468648233461808) qs92 = true := by decide +kernel
private theorem amount : price p_25_24_16_0_0 lg 59468648233461808 ≤ 108686557031241499 := by decide +kernel
theorem cert : Cert p_25_24_16_0_0 vx1 108686557031241499 := approve _ lg mn tickets _ success 59468648233461808 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_25_24_16_0_0 108686557031241499 ≤ 112614640263512512 := by decide +kernel
end p_25_24_16_0_0_v
namespace p_25_24_24_0_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx6,
vx0,
![438325332472,0,29991356312,0],
![0,9587213918,0,0],
vx0,
![0,92055787695,0,696667870],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,560367463892,10663300127,2789752823],
![6385792909612,0,98515991039,0],
![0,19479953481,11752075453,0],
![33804119729130,721673197416,32937198405,0],
vx9] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2513958970426,128783628304,18469757358,464365300]
  | some i => match i.val with
    | 1 => ![339162332019,51041107484,8669966992,546763000]
    | 3 => ![805804793802,56824507411,12098327632,319068020]
    | 4 => ![1486498352979,51596681600,19235937796,385046874]
    | 5 => vx8
    | 7 => vx8
    | 9 => ![2231945287447,133015971636,22539681204,527054360]
    | 10 => ![2094334839955,131217734240,15954821594,562667710]
    | 12 => ![2277692870347,134422981138,18775008397,515406040]
    | 13 => ![2094334839955,131217734240,16578821667,562667710]
    | 15 => ![2438201107426,138482212490,20804984883,480509318]
    | 16 => ![3350924648527,147260607924,24618835858,344808031]
    | 17 => vx8
    | 18 => ![2338943173339,133029512509,18078152158,501661948]
    | 23 => ![2454321402457,132946222550,18036489641,477073918]
    | 24 => ![2454321402457,132946222550,18036489641,477073918]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt786,rt785,rt942,rt465,rt466,rt467,rt2,(94497081,2878681),rt2,rt1,rt1,rt0,rt3,rt0,rt5,rt1,rt2,rt1,rt2,rt468,rt300,(163776082,1606729),(101157122,2684361),rt169,rt134] [rt48,rt48,rt48,rt48,rt48,rt48,rt696,rt696,rt177,rt177,rt71,rt21,rt21,rt21,rt71,rt21,rt21,rt21,rt71,rt21,rt21,rt697,rt697,rt169,rt134],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt0,rt533,rt2,rt469,(176273060,1482188),rt470,(234211155,1084524),(115659801,2326303),rt0,rt2,rt1,rt1,rt1,rt2,rt0,rt3,rt3,rt5,rt2,rt471,rt472,(172319827,1514950),(106434209,2544148),rt324,rt325] [rt49,rt49,rt49,rt49,rt49,rt49,rt698,rt698,rt178,rt178,rt116,rt30,rt30,rt30,rt116,rt30,rt30,rt30,rt116,rt30,rt30,rt943,rt943,rt324,rt325],
quote90 11937 51595897299 8113847135 204849302 1250436 204849302 1250436 160421219 1645064 80404011 3407490 [rt0,rt3,rt0,rt0,rt0,rt473,rt2,(159719123,1653087),rt1,rt0,rt3,rt1,rt1,rt0,rt0,rt0,rt2,rt1,rt2,rt474,(70662368,3899219),(184782637,1411664),(114131927,2360495),rt679,rt680] [rt160,rt160,rt160,rt160,rt160,rt160,rt699,rt699,rt700,rt700,rt354,rt35,rt35,rt35,rt354,rt35,rt35,rt35,rt354,rt35,(115876741,2322135),(105460100,2567388),(106245347,2548654),rt679,rt680],
quote90 11937 131216935897 4503240457 135210282 1975877 0 0 0 0 0 0 [rt6,rt0,rt5,rt2,rt6,rt27,rt0,rt104,rt10,rt0,rt2,rt0,rt6,rt2,rt5,rt2,rt6,rt14,rt2,rt66,rt62,rt701,rt334,rt143,rt144] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt25,rt25,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt145,rt145,rt143,rt144],
quote90 11937 131216935897 4788317419 135210282 1975877 0 0 0 0 0 0 [rt0,rt5,rt0,rt0,rt1,rt2,rt0,rt104,rt2,rt0,rt3,rt3,rt5,rt3,rt0,rt0,rt1,rt2,rt0,rt66,rt62,rt701,rt334,rt143,rt144] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt25,rt25,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt145,rt145,rt143,rt144],
quote90 11937 133015168663 4307738691 191014177 1360020 0 0 0 0 0 0 [rt5,rt3,rt2,rt5,rt2,rt1,rt2,(175361928,1489739),rt1,rt3,rt1,rt1,rt5,rt3,rt3,rt0,rt1,rt1,rt3,(137411711,1942705),(66845255,4130806),(181116621,1442046),(111867594,2414517),(130083496,2053129),(136116162,1962227)] [rt161,rt161,rt161,rt161,rt161,rt161,rt702,rt702,rt703,rt703,rt355,rt122,rt122,rt122,rt355,rt122,rt122,rt122,rt355,rt122,rt122,(104137481,2598944),(104137481,2598944),(130083496,2053129),(136116162,1962227)],
quote90 11937 131216935897 4907401961 135210282 1975877 0 0 0 0 0 0 [rt5,rt1,rt0,rt2,rt0,rt5,rt2,rt5,rt0,rt10,rt0,rt5,rt0,rt0,rt2,rt2,rt1,rt2,rt1,rt66,rt62,rt0,rt334,rt143,rt144] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt25,rt25,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt145,rt145,rt143,rt144],
quote90 11937 134422186302 4042663461 159110168 1660045 0 0 0 0 0 0 [rt2,rt0,rt2,rt1,rt2,rt477,rt2,(152123206,1739884),rt5,rt0,rt1,rt2,rt13,rt1,rt2,rt5,rt1,rt3,rt5,rt478,rt479,(181954213,1435105),(112384937,2402175),rt944,rt945] [rt50,rt50,rt50,rt50,rt50,rt50,rt180,rt180,rt181,rt181,rt118,rt31,rt31,rt31,rt118,rt31,rt31,rt31,rt118,rt31,rt31,(104619075,2587454),(104619075,2587454),rt944,rt945],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt0,rt0,rt5,rt5,rt2,rt78,rt14,rt527,rt2,rt2,rt0,rt5,rt1,rt14,rt1,rt2,rt0,rt2,rt2,rt350,rt62,rt701,rt334,rt143,rt144] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt5,rt25,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt145,rt145,rt143,rt144],
quote90 11937 138481420221 3812159099 176313359 1481854 0 0 0 0 0 0 [rt5,rt6,rt10,rt14,rt0,rt0,rt2,(164653925,1596698),rt0,rt0,rt5,rt1,rt6,rt5,rt10,rt0,rt5,rt14,rt6,(133330073,2004209),(70777233,3892945),(184892955,1410750),(114200065,2358869),(130697517,2043877),(136536235,1955897)] [rt704,rt704,rt704,rt704,rt704,rt704,(105257979,2572211),(105257979,2572211),rt2,rt5,(119348416,2255437),rt6,rt6,rt6,(119348416,2255437),rt6,rt6,rt6,(119348416,2255437),rt6,(116065104,2318516),(105970923,2555201),(106308777,2547140),(130697517,2043877),(136536235,1955897)],
quote90 11695 147259818639 267034514 208634130 1229050 0 0 0 0 0 0 [rt3,rt1,rt5,rt2,rt3,rt251,rt0,rt528,rt0,rt1,rt2,rt5,rt3,rt1,rt1,rt0,rt2,rt0,rt2,rt480,rt481,(201603994,1272256),(124521723,2156047),rt946,rt947] [rt18,rt18,rt18,rt18,rt18,rt18,rt63,rt63,rt182,rt182,rt119,rt37,rt37,rt37,rt119,rt37,rt37,rt37,rt119,rt37,rt482,(108407889,2497060),(115917202,2321357),rt946,rt947],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt1,rt0,rt2,rt5,rt6,rt27,rt0,rt104,rt6,rt0,rt2,rt2,rt1,rt2,rt0,rt14,rt2,rt0,rt1,rt66,rt62,rt2,rt334,rt143,rt144] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt25,rt25,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt145,rt145,rt143,rt144],
quote90 11937 133028721043 4757095700 153204608 1727527 0 0 0 0 0 0 [rt2,rt0,rt1,rt2,rt0,(182607536,1429690),rt1,(147821625,1789037),rt3,rt1,rt0,rt0,rt0,rt3,rt3,rt3,rt2,rt0,rt1,(126913996,2110086),(68885021,4003764),(183075645,1425811),(113077594,2385649),(130402027,2048329),(136334080,1958943)] [rt162,rt162,rt162,rt162,rt162,rt162,rt705,rt705,rt706,rt706,rt356,rt132,rt132,rt132,rt356,rt132,rt132,rt132,rt356,rt132,(112962132,2388404),(104228538,2596771),(105263870,2572070),(130402027,2048329),(136334080,1958943)],
quote90 11937 132945409409 1743860315 152851531 1731561 0 0 0 0 0 0 [rt1,rt3,rt5,rt1,rt297,rt205,rt0,rt43,rt0,rt5,rt5,rt0,rt2,rt2,rt2,rt2,rt1,rt5,rt0,rt707,rt154,rt948,rt794,rt335,rt336] [rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt64,rt64,rt34,rt56,rt56,rt56,rt34,rt56,rt56,rt56,rt34,rt56,rt155,(104201917,2597406),rt795,rt335,rt336],
quote90 11937 132945409409 363047405 152851531 1731561 0 0 0 0 0 0 [rt1,rt1,rt1,rt3,rt1,rt205,rt893,rt43,rt1,rt2,(257152159,968727),rt0,rt1,rt0,rt0,rt1,rt2,rt2,rt1,rt707,rt154,rt0,rt794,rt335,rt336] [rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt64,rt64,rt34,rt56,rt56,rt56,rt34,rt56,rt56,rt56,rt34,rt56,rt155,(104201917,2597406),rt795,rt335,rt336],
quote90 11937 128782812204 3695314751 156523296 1689605 0 0 0 0 0 0 [rt13,(297899258,825463),rt5,rt3,rt2,rt530,rt0,rt531,rt1,rt5,rt3,rt3,rt0,rt0,rt1,rt1,rt1,rt3,rt0,(127835420,2092384),(72221451,3814058),(186280006,1399254),(115056784,2338429),(130923047,2040478),(136690528,1953572)] [rt38,rt38,rt38,rt38,rt38,rt38,rt207,rt207,rt708,rt708,rt357,rt7,rt7,rt7,rt357,rt7,rt7,rt7,rt357,rt7,(118433427,2273015),(104478765,2590801),(107106296,2528113),(130923047,2040478),(136690528,1953572)]]
private theorem success : checkAll p_25_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨30206890676397756,48677886387335080,44033882347138592,56262553372274520,38866554388800992,52587240527375240,50794237057439440,58272598510212288⟩,⟨30206889298420676,45279705095244424,39609243634524440,51218207244289928,36005771248690700,48482798940361904,44543261664194280,53556437168807200⟩,⟨22012497886062804,33016220038060460,36290765045493888,43619377084770488,30948290086481656,40581097599737280,39713750936765584,46073754268267824⟩,⟨16518262579818764,31877236577768456,36290763351812168,42860799758953112,29081927494511712,39584015830122080,39713749243083864,45415436440272720⟩,⟨13584104498844896,29771640150120260,34493261488685452,40924939976309392,26330768107313308,37398684743716688,38313140984800544,43780083104072768⟩,⟨13098743297809736,29285020525568792,30311427656106508,38694277576460736,24882281171740156,36531972696197168,35279705302125708,42070900608648680⟩,⟨10931030416643558,26272774341177400,30311425888540224,37134238716093104,23975853413871532,33741578649161508,34897528331019488,40524541314169312⟩,⟨10931030131482378,26272774056016220,27888876169391956,35776555384067460,22888784545608020,33119178005001652,33062031805229568,39351661086564264⟩,⟨5269890269098685,24000073972360480,25466324712702252,34221569034019972,17997361584702526,31422395515580992,30380460523018048,37566880417740440⟩,⟨5269890053893413,21889630522984868,25466324497496980,33235062416412700,17997361369497254,29909715420840120,30380460307812776,36757142749608704⟩,⟨5269889839231493,21889630308322948,25466324282835060,33235062201750780,17997361154835334,29909715206178200,30380460093150856,36757142534946784⟩,⟨4187549982356961,19831946351178948,25466322479007144,32273216655580920,17882275914490244,28434850519803072,30380458289322940,35967646714515564⟩,⟨4187548533359509,19831944902181496,21919858947234664,30043449577246872,16867850322371808,27797596910166796,27825014037313712,34377919301420380⟩,⟨3584302020,12132203542148782,14023931150324254,21401216270119060,11795729186279652,19364366358502632,19996062622988772,25568152804718028⟩,⟨3413529836,5416796044267872,7234524385769394,12651317016507432,7917875796868953,13386679263989196,15152396769108510,20621200236228752⟩]
private theorem credit : claim92 p_25_24_24_0_0 mn introIndices startCap (flat92 59468646432054384) qs92 = true := by decide +kernel
private theorem amount : price p_25_24_24_0_0 lg 59468646432054384 ≤ 105966053245121891 := by decide +kernel
theorem cert : Cert p_25_24_24_0_0 vx1 105966053245121891 := approve _ lg mn tickets _ success 59468646432054384 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_25_24_24_0_0 105966053245121891 ≤ 109894136477392904 := by decide +kernel
end p_25_24_24_0_0_v
namespace p_25_24_8_0_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx6,
vx0,
![438325332472,0,3494551276,0],
vx23,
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
![0,663035716757,10663300127,53634174],
![10390715964160,0,117314933761,2418860355],
![0,0,32872395531,0],
![31297819838112,485773543352,0,0],
![22909134300221,152711354681,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2513958970426,128783753465,18469757357,464364924]
  | some i => match i.val with
    | 1 => ![339162358799,51041107484,8669967024,546762981]
    | 3 => ![805804793802,56824507411,12098327632,292190407]
    | 4 => ![1471964133802,52578385776,19235937796,354778694]
    | 5 => vx19
    | 7 => vx19
    | 9 => ![2231945287447,133015971636,22539681204,527054360]
    | 10 => vx19
    | 12 => ![2277692870347,134422981138,18775008396,515406040]
    | 13 => ![2094334839955,131217734240,16578821667,562669139]
    | 15 => ![2454536048947,138208289817,20667996757,477028172]
    | 16 => ![3350924648527,147260689351,24618835857,344808031]
    | 17 => vx19
    | 18 => ![2338943187439,133029512509,18078152157,501661948]
    | 23 => ![2454321402457,132946222550,18036488982,477073918]
    | 24 => ![2454321402457,132946222550,18036488982,477073918]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt2,rt2,rt942,rt465,rt466,rt467,rt2,(94497081,2878681),rt1,rt3,(233504559,1088516),rt3,rt1,rt1,rt3,rt0,rt0,rt1,rt2,rt468,rt300,rt1,(146447337,1806554),rt130,rt87] [rt48,rt48,rt48,rt48,rt48,rt48,rt696,rt696,rt177,rt177,rt71,rt21,rt21,rt21,rt71,rt21,rt21,rt21,rt71,rt21,rt21,rt660,rt660,rt130,rt87],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt0,rt533,rt0,rt469,(176273060,1482188),rt470,(234211155,1084524),(115659801,2326303),rt1,rt1,rt1,rt1,rt1,rt0,rt0,rt1,rt2,rt0,rt2,rt471,rt472,(245645893,1019910),(151724424,1744440),rt211,rt212] [rt49,rt49,rt49,rt49,rt49,rt49,rt698,rt698,rt178,rt178,rt116,rt30,rt30,rt30,rt116,rt30,rt30,rt30,rt116,rt30,rt30,rt661,rt661,rt211,rt212],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt1,rt1,rt2,rt5,rt5,rt473,rt0,(159719123,1653087),rt2,rt1,rt3,rt0,rt1,rt0,rt1,rt2,rt0,rt1,rt0,rt474,rt900,rt3,(159257778,1658358),rt327,rt328] [rt117,rt117,rt117,rt117,rt117,rt117,rt475,rt475,rt476,rt476,rt259,rt35,rt35,rt35,rt259,rt35,rt35,rt35,rt259,rt35,rt901,rt662,rt662,rt327,rt328],
quote90 11937 131216935897 4503240457 135210282 1975877 0 0 0 0 0 0 [rt14,rt0,rt2,rt6,rt5,rt27,rt2,rt104,rt14,rt0,rt0,rt0,rt6,rt1,rt2,rt6,rt2,rt5,rt6,rt66,rt62,rt3,rt213,rt33,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt25,rt25,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt88,rt88,rt33,rt36],
quote90 11937 131216935897 4788317419 135210282 1975877 0 0 0 0 0 0 [rt0,rt0,rt0,rt0,rt2,rt2,rt2,rt104,rt2,rt1,rt3,rt3,rt5,rt3,rt1,rt1,rt3,rt1,rt0,rt66,rt62,rt3,rt213,rt33,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt25,rt25,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt88,rt88,rt33,rt36],
quote90 11937 133015168663 4307738691 191014177 1360020 0 0 0 0 0 0 [rt2,rt3,rt1,rt0,rt5,rt1,rt1,(175361928,1489739),rt2,rt3,rt1,rt1,rt2,rt3,rt3,rt0,rt3,rt5,rt13,(137411711,1942705),(66845255,4130806),rt3,(157157808,1682354),rt949,rt950] [rt161,rt161,rt161,rt161,rt161,rt161,rt702,rt702,rt703,rt703,rt355,rt122,rt122,rt122,rt355,rt122,rt122,rt122,rt355,rt122,rt122,(111446459,2424565),(111446459,2424565),rt949,rt950],
quote90 11937 131216935897 4907401961 135210282 1975877 0 0 0 0 0 0 [rt6,rt0,rt0,rt5,rt2,rt27,rt1,rt104,rt0,rt5,rt5,rt10,rt1,rt1,rt1,rt1,rt1,rt3,rt1,rt66,rt62,rt0,rt213,rt33,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt25,rt25,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt88,rt88,rt33,rt36],
quote90 11937 134422186302 4042663461 159110168 1660045 0 0 0 0 0 0 [rt0,rt3,rt0,rt2,rt1,rt477,rt1,(152123206,1739884),rt3,rt1,rt5,rt5,rt1,rt1,rt1,rt1,rt2,rt1,rt0,rt478,rt479,rt3,(157675151,1676443),rt261,rt262] [rt50,rt50,rt50,rt50,rt50,rt50,rt180,rt180,rt181,rt181,rt118,rt31,rt31,rt31,rt118,rt31,rt31,rt31,rt118,rt31,rt31,rt664,rt664,rt261,rt262],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt0,rt2,rt10,rt2,rt6,rt78,rt10,rt527,rt5,rt1,rt2,rt10,rt5,rt6,rt1,rt10,rt1,rt1,rt2,rt350,rt62,rt1,rt213,rt130,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt25,rt25,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt88,rt88,rt130,rt36],
quote90 11937 138207492636 3822715285 175152444 1491475 0 0 0 0 0 0 [rt2,rt14,rt26,rt2,rt0,rt5,rt2,rt6,rt1,rt0,rt1,rt1,rt14,rt2,rt5,rt0,rt2,rt6,rt14,rt534,rt535,(258518096,963925),(159675005,1653591),rt263,rt329] [rt19,rt19,rt19,rt19,rt19,rt19,rt65,rt65,rt5,rt330,rt131,rt41,rt41,rt41,rt131,rt41,rt41,rt41,rt131,rt41,rt536,rt665,rt665,rt263,rt329],
quote90 11695 147259818639 267034514 208634130 1229050 0 0 0 0 0 0 [rt1,rt13,rt1,rt0,rt1,rt1,rt2,rt528,rt1,rt1,rt0,rt1,rt3,rt1,rt0,rt2,rt1,rt0,rt1,rt480,rt481,rt1,(169811937,1537758),rt264,rt265] [rt18,rt18,rt18,rt18,rt18,rt18,rt63,rt63,rt182,rt182,rt119,rt37,rt37,rt37,rt119,rt37,rt37,rt37,rt119,rt37,rt482,rt666,rt666,rt264,rt265],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt5,rt2,rt0,rt5,rt14,rt27,rt1,rt104,rt10,rt1,rt3,rt0,rt1,rt0,rt0,rt6,rt1,rt3,rt0,rt66,rt62,rt0,rt213,rt33,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt25,rt25,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt88,rt88,rt33,rt36],
quote90 11937 133028721043 4757095700 153204608 1727527 0 0 0 0 0 0 [rt1,rt1,rt0,rt2,rt0,(182607536,1429690),rt3,(147821625,1789037),rt3,rt3,rt3,rt2,rt2,rt3,rt1,rt3,rt0,rt0,rt5,(126913996,2110086),(68885021,4003764),rt1,(158367809,1668528),rt951,rt952] [rt162,rt162,rt162,rt162,rt162,rt162,rt705,rt705,rt706,rt706,rt356,rt132,rt132,rt132,rt356,rt132,rt132,rt132,rt356,rt132,(112962132,2388404),(112304516,2404093),(112304516,2404093),rt951,rt952],
quote90 11937 132945409409 1743860315 152851531 1731561 0 0 0 0 0 0 [rt1,rt3,rt5,rt2,rt297,rt205,rt2,rt43,rt2,rt1,rt0,rt2,rt0,rt0,rt1,rt0,rt5,rt2,rt0,rt707,rt154,rt3,rt537,rt96,rt97] [rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt64,rt64,rt34,rt56,rt56,rt56,rt34,rt56,rt56,rt56,rt34,rt56,rt155,rt215,rt215,rt96,rt97],
quote90 11937 132945409409 363047405 152851531 1731561 0 0 0 0 0 0 [rt3,rt3,rt3,rt1,rt297,rt205,rt3,rt43,rt0,rt5,rt1,rt1,rt2,rt0,rt0,rt5,rt0,rt1,rt2,rt707,rt154,rt1,rt537,rt96,rt97] [rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt64,rt64,rt34,rt56,rt56,rt56,rt34,rt56,rt56,rt56,rt34,rt56,rt155,rt215,rt215,rt96,rt97],
quote90 11937 128782812204 3695314751 156523296 1689605 0 0 0 0 0 0 [rt1,rt1,rt2,rt1,rt5,rt530,rt1,rt531,rt0,rt0,rt3,rt0,rt3,rt1,rt2,rt2,rt2,rt3,rt0,(127835420,2092384),(72221451,3814058),rt3,(160346998,1645912),rt953,rt954] [rt38,rt38,rt38,rt38,rt38,rt38,rt207,rt207,rt708,rt708,rt357,rt7,rt7,rt7,rt357,rt7,rt7,rt7,rt357,rt7,(118433427,2273015),(113708033,2370608),(113708033,2370608),rt953,rt954]]
private theorem success : checkAll p_25_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨30206910629321228,48677906340258552,44033902300062072,56262573325198000,38866574341724464,52587260480298720,50794257010362912,58272618463135760⟩,⟨30206909251344140,45279725048167896,39609263587447912,51218227197213400,36005791201614164,48482818893285368,44543281617117744,53556457121730672⟩,⟨16518284499459228,33650603831810160,36290785271452624,43619397310729224,30732296746264212,40606058726683104,39713771162724328,46073774494226576⟩,⟨16518280306799484,31877254304749184,36290781078792880,42860817485933832,29081945221492436,39584033557102808,39713766970064584,45415454167253440⟩,⟨13584119620404232,29771655271679600,34493276610244780,40924955097868728,26330783228872644,37398699865276016,38313156106359880,43780098225632112⟩,⟨13098758419369078,29285035647128216,30311442777665916,38694292698020144,24882296293299564,36531987817756576,35279720423685112,42070915730208088⟩,⟨10931042738900170,26272786663434016,30311438210796848,37134251038349728,23975865736128152,33741590971418128,34897540653276108,40524553636425936⟩,⟨10931042453774310,26272786378308156,27888888491683900,35776567706359404,22888796867899960,33119190327293592,33062044127521520,39351673408856200⟩,⟨5269899086871009,24000082790132800,25466333530474572,34221577851792300,17997370402474850,31422404333353308,30380469340790376,37566889235512768⟩,⟨5269898540991533,21889639010082980,25466332984595096,33235070903510824,17997369856595374,29909723907938232,30380468794910900,36757151236706832⟩,⟨5269898326433677,21889638795525124,25466332770037240,33235070688952968,17997369642037518,29909723693380376,30380468580353044,36757151022148976⟩,⟨4187555976711518,19831952345533492,25466328473361692,32273222649935472,17882281908844802,28434856514157616,30380464283677496,35967652708870120⟩,⟨4187554446307714,19831950815129688,21919864860182856,30043455490195112,16867856235320014,27797602823114988,27825019950261916,34377925214368584⟩,⟨4187554104702770,10548035446002270,14826940353027856,21401222261949560,11795735178110148,19364372350333124,19996068614819268,25568158796548524⟩,⟨9423952036,5416802054690072,7234530396191594,12651323026929632,7917881807291153,13386685274411396,15152402779530710,20621206246650952⟩]
private theorem credit : claim92 p_25_24_8_0_0 mn introIndices startCap (flat92 59468666796313152) qs92 = true := by decide +kernel
private theorem amount : price p_25_24_8_0_0 lg 59468666796313152 ≤ 106293313578824012 := by decide +kernel
theorem cert : Cert p_25_24_8_0_0 vx1 106293313578824012 := approve _ lg mn tickets _ success 59468666796313152 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_25_24_8_0_0 106293313578824012 ≤ 110221396811095025 := by decide +kernel
end p_25_24_8_0_0_v
namespace p_25_25_0_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx11,
vx0,
![1843486257574,40346880897,13813205983,0],
![0,0,20167724202,0],
vx0,
![0,93402683130,0,591030834],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,643481948281,6025957097,2385442916],
![10132982726074,0,121554543125,0],
![0,18852157273,30962751827,0],
![30506618134902,607368829513,0,0],
vx12] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2454321341260,128957914027,18031607080,477075425]
  | some i => match i.val with
    | 1 => ![339162341422,51041092931,8669966993,546762873]
    | 3 => vx10
    | 4 => ![1486498394566,51596681600,19235937870,385046874]
    | 5 => vx2
    | 7 => vx2
    | 9 => ![2234531311531,131743940257,22785701056,526395938]
    | 10 => vx2
    | 12 => ![2284719649339,132862952960,18180486894,513616784]
    | 13 => vx14
    | 15 => ![2454535927355,136649559794,20667996710,477036910]
    | 16 => ![3350924657260,145476657720,24618835859,350520135]
    | 17 => vx2
    | 18 => ![2337835057471,132797578490,18146216724,501897976]
    | 23 => ![2454321341260,132578998764,18031607221,477075425]
    | 24 => ![2454321341260,132578998764,18031607221,477075425]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt532,rt2,rt295,rt249,rt250,rt2,rt676,rt1,rt0,rt3,rt3,rt1,rt3,rt3,rt2,rt1,rt0,rt0,rt924,rt925,rt3,rt384,rt126,rt135] [rt17,rt17,rt17,rt17,rt17,rt17,rt268,rt268,rt488,rt488,rt273,rt73,rt73,rt73,rt273,rt73,rt73,rt73,rt273,rt73,rt73,rt53,rt53,rt126,rt135],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt2,rt0,rt0,rt298,rt2,rt299,rt787,rt677,rt0,rt2,rt3,rt0,rt0,rt0,rt0,rt0,rt2,rt0,rt2,rt926,rt927,rt1,rt878,rt455,rt456] [rt29,rt29,rt29,rt29,rt29,rt29,rt269,rt269,rt489,rt489,rt274,rt74,rt74,rt74,rt274,rt74,rt74,rt74,rt274,rt74,rt74,rt639,rt880,rt455,rt456],
quote90 11937 51595897299 8113847135 204849302 1250436 204849302 1250436 160421219 1645064 80404011 3407490 [rt3,rt3,rt1,rt2,rt2,rt296,rt2,rt678,rt2,rt5,rt0,rt2,rt1,rt5,rt0,rt2,rt2,rt0,rt3,rt928,(97255268,2797540),rt3,(172282592,1515259),rt916,rt917] [rt90,rt90,rt90,rt90,rt90,rt90,rt331,rt331,rt796,rt796,rt358,rt123,rt123,rt123,rt358,rt123,rt123,rt123,rt358,rt123,rt123,rt642,(122172008,2201190),rt916,rt917],
quote90 11937 131216935897 4503240457 135210282 1975877 0 0 0 0 0 0 [rt5,rt0,rt5,rt26,rt6,rt27,rt1,rt67,rt14,rt0,rt5,rt0,rt5,rt2,rt10,rt26,rt5,rt5,rt2,rt188,rt142,rt3,rt153,rt58,rt59] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt0,rt107,rt2,rt12,rt12,rt12,rt40,rt12,rt12,rt12,rt40,rt12,rt12,rt166,rt139,rt58,rt59],
quote90 11937 131216935897 4788317419 135210282 1975877 0 0 0 0 0 0 [rt0,rt0,rt5,rt2,rt1,rt27,rt0,rt67,rt2,rt1,rt3,rt3,rt2,rt3,rt2,rt0,rt3,rt1,rt0,rt188,rt142,rt1,rt153,rt58,rt59] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt107,rt107,rt40,rt12,rt12,rt12,rt40,rt12,rt12,rt12,rt40,rt12,rt12,rt166,rt139,rt58,rt59],
quote90 11937 131743046934 4354129019 193099091 1342741 0 0 0 0 0 0 [rt0,rt3,rt0,rt0,rt2,rt0,rt1,(176910704,1476903),rt2,rt1,rt3,rt3,rt2,rt3,rt3,rt0,rt3,rt0,rt1,(147389301,1793977),(93681974,2906930),rt3,(170162893,1533748),(135613058,1969808),(139327525,1913837)] [rt278,rt278,rt278,rt278,rt278,rt278,rt955,rt955,rt956,rt956,rt709,rt190,rt190,rt190,rt709,rt190,rt190,rt190,rt709,rt190,rt190,(119390683,2254625),(120668850,2230068),(135613058,1969808),(139327525,1913837)],
quote90 11937 131216935897 4907401961 135210282 1975877 0 0 0 0 0 0 [rt26,rt1,rt0,rt0,rt1,rt27,rt2,rt67,rt2,rt6,rt1,rt6,rt0,rt1,rt0,rt1,rt1,rt2,rt0,rt188,rt142,rt0,rt153,rt58,rt59] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt107,rt107,rt40,rt12,rt12,rt12,rt40,rt12,rt12,rt12,rt40,rt12,rt12,rt166,rt139,rt58,rt59],
quote90 11937 132862156324 4101950560 154071847 1717617 0 0 0 0 0 0 [rt1,rt3,rt1,rt1,rt0,rt932,rt0,(148483453,1781474),rt0,rt3,rt5,rt0,rt0,rt2,rt2,rt3,rt1,rt13,rt0,rt933,rt934,rt3,(170730456,1528122),(135762468,1967557),(139429742,1912297)] [rt121,rt121,rt121,rt121,rt121,rt121,rt491,rt491,rt1,rt793,rt276,rt75,rt75,rt75,rt276,rt75,rt75,rt75,rt276,rt75,rt75,(118604238,2269734),(121071330,2222336),(135762468,1967557),(139429742,1912297)],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt1,rt0,rt10,rt6,rt10,rt78,rt14,rt351,rt14,rt0,rt5,rt5,rt1,rt10,rt0,rt6,rt5,rt2,rt0,rt935,rt142,rt2,rt153,rt58,rt59] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt107,rt0,rt40,rt12,rt12,rt12,rt40,rt12,rt12,rt12,rt2,rt12,rt12,(117580810,2289396),rt139,rt58,rt59],
quote90 11937 136648746358 3882783771 175152444 1491475 0 0 0 0 0 0 [rt2,rt2,rt2,rt6,rt1,rt1,rt0,rt923,rt1,rt0,rt0,rt5,rt14,rt0,rt6,rt1,rt2,rt6,rt6,rt936,rt14,rt3,rt885,rt458,rt674] [rt19,rt19,rt19,rt19,rt19,rt19,rt65,rt65,rt1,rt0,rt492,rt76,rt76,rt76,rt492,rt76,rt76,rt76,rt492,rt76,rt76,rt648,rt886,rt458,rt674],
quote90 11937 145475772442 373327575 202924386 1261313 0 0 0 0 0 0 [rt1,rt13,rt0,rt1,rt3,rt251,rt0,rt0,rt1,rt5,rt1,rt2,rt3,rt2,rt0,rt0,rt0,rt3,rt2,rt937,rt938,rt3,rt888,rt459,rt460] [rt18,rt18,rt18,rt18,rt18,rt18,rt63,rt63,rt543,rt1,rt301,rt101,rt101,rt101,rt301,rt101,rt101,rt101,rt301,rt101,rt939,rt652,rt889,rt459,rt460],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt5,rt0,rt0,rt6,rt5,rt27,rt0,rt67,rt10,rt5,rt0,rt0,rt0,rt0,rt5,rt10,rt0,rt1,rt0,rt188,rt142,rt2,rt153,rt58,rt59] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt0,rt2,rt40,rt12,rt12,rt12,rt40,rt12,rt12,rt12,rt40,rt12,rt12,rt166,rt139,rt58,rt59],
quote90 11937 132796790554 4764795753 153781427 1720935 0 0 0 0 0 0 [rt2,rt2,rt5,rt0,rt0,(183295057,1423992),rt3,(148271912,1783892),rt3,rt3,rt3,rt0,rt1,rt3,rt3,rt3,rt3,rt2,rt0,(136472867,1956852),(95651316,2844065),rt1,(171331118,1523144),(135920592,1965174),(139537920,1910667)] [rt279,rt279,rt279,rt279,rt279,rt279,rt957,rt957,(207094496,1237749),rt0,rt710,rt221,rt221,rt221,rt710,rt221,rt221,rt221,rt710,rt221,(119219822,2257907),(118582340,2270155),(121497282,2214152),(135920592,1965174),(139537920,1910667)],
quote90 11937 132578184241 1764100631 152810159 1732034 0 0 0 0 0 0 [rt3,(290832319,850310),rt0,rt0,rt272,rt120,rt5,rt43,rt0,rt0,rt5,rt0,rt0,rt1,rt2,rt0,rt2,rt1,rt2,rt711,rt332,rt1,rt322,rt140,rt141] [rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt1,rt1,rt91,rt103,rt103,rt103,rt91,rt103,rt103,rt103,rt91,rt103,rt333,rt541,rt323,rt140,rt141],
quote90 11937 132578184241 386972560 152810159 1732034 0 0 0 0 0 0 [rt1,rt1,rt3,(273206114,912283),rt0,rt120,rt0,rt43,rt1,rt5,rt3,rt2,rt5,rt2,rt1,rt2,rt0,rt1,rt0,rt711,rt332,rt0,rt322,rt140,rt141] [rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt1,rt353,rt91,rt103,rt103,rt103,rt91,rt103,rt103,rt103,rt91,rt103,rt333,rt541,rt323,rt140,rt141],
quote90 11937 128957011321 2999620597 152810159 1732034 0 0 0 0 0 0 [rt2,rt1,rt2,rt0,rt2,rt120,rt1,rt43,rt1,rt0,(298383358,823761),rt0,rt1,rt0,rt5,rt2,rt5,rt3,rt1,rt711,rt332,rt3,rt322,rt140,rt141] [rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt1,rt1,rt91,rt12,rt12,rt12,rt91,rt12,rt12,rt12,rt91,rt12,rt333,rt541,rt323,rt140,rt141]]
private theorem success : checkAll p_25_25_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨28499038402782256,46970034113719584,42326030073523096,54554701098659016,37158702115185496,50879388253759752,49086384783823936,56564746236596792⟩,⟨28499036922200520,43571852719024272,37901391258304288,49510354868069776,34297918872470544,46774946564141752,42835409287974120,51848584792587056⟩,⟨20304645099759820,31308367251757436,34582912259190856,41911524298467464,29240437300178736,38873244813434248,38005898150462568,44365901481964808⟩,⟨14810409203779038,30169383201728736,34582909975772432,41152946382913392,27374074118471988,37876162454082360,38005895867044144,43707583064232992⟩,⟨11876250482282530,28063786133557900,32785407472123080,39217085959747032,24622914090750940,35690830727154316,36605286968238184,42072229087510408⟩,⟨11390882459442488,27577159687201204,28603566817738992,36986416738093224,23174420333372648,34824111857829652,33571844463758196,40363039770281168⟩,⟨9223168939466080,24564912863999924,28603564411362748,35426377238915632,22267991936694060,32033717171984036,33189666853842016,38816679836991840⟩,⟨9223168760076756,24564912684610600,26181014797986344,34068694012661844,21180923174202404,31411316633596036,31354170433823972,37643799715158648⟩,⟨3562028284414831,22292211987676628,23758462728018396,32513707049336116,16289499600018672,29714533530897132,28672598538334204,35859018433056596⟩,⟨3562028135778955,20181768604870408,23758462579382520,31527200498298240,16289499451382796,28201853502725660,28672598389698328,35049280831494252⟩,⟨3562027914882423,20181768383973876,23758462358485988,31527200277401708,16289499230486264,28201853281829128,28672598168801796,35049280610597720⟩,⟨2479687396816716,18124083765638696,23758459893466892,30565354070040668,16174413328950000,26726987934262820,28672595703782700,34259784128975320⟩,⟨2479686256888696,18124082625710676,20211996670763844,28337236420975460,15159988045900996,26089734633695976,26117151760842904,32670057024949568⟩,⟨2479686019252004,8841439238998340,13119072267577090,19693938538656400,10087867092659384,17656504264882362,18288200529368504,23860524455960804⟩,⟨9008585712,5236302350889619,6451068117544352,11687361459848256,7175468823972827,12462539171684478,13626527932931466,18913598280643116⟩]
private theorem credit : claim92 p_25_25_0_0_0 mn introIndices startCap (flat92 57760790383093104) qs92 = true := by decide +kernel
private theorem amount : price p_25_25_0_0_0 lg 57760790383093104 ≤ 107586926197798044 := by decide +kernel
theorem cert : Cert p_25_25_0_0_0 vx1 107586926197798044 := approve _ lg mn tickets _ success 57760790383093104 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_25_25_0_0_0 107586926197798044 ≤ 111366022242919113 := by decide +kernel
end p_25_25_0_0_0_v
namespace p_25_25_24_0_0_v
private def lg : Ledger := ⟨vx1,![945677330625,109439184760,769608959,386030275],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![836164218609,35506415989,5873841433,101452476],
vx0,
![438325332472,0,3489669386,0],
![0,101757685186,26496805037,0],
vx0,
![0,0,0,686330892],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,55103450906,10663300127,66343369],
![6385792909612,504144268287,98421442847,2736118649],
![0,20599698180,44783822049,0],
![33804119729130,566668327934,0,0],
![23136688578751,155179068600,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2454321402457,128958056106,18031607122,477074665]
  | some i => match i.val with
    | 1 => ![339162332018,51041109131,8669967024,546763000]
    | 3 => ![805804793801,56824507411,12098327612,319068020]
    | 4 => ![1486498352978,51596681600,19235937776,385046874]
    | 5 => vx4
    | 7 => vx4
    | 9 => ![2231612064727,133179901784,22507974757,527139266]
    | 10 => vx4
    | 12 => ![2277692870347,134597180255,18775008727,515406040]
    | 13 => ![2094334839955,131217734240,16578821647,562667710]
    | 15 => ![2454536048947,138382488934,20667996757,477036910]
    | 16 => ![3350924648527,147434807041,24618836102,347180248]
    | 17 => vx4
    | 18 => ![2339467881426,133139283322,18045936262,501550164]
    | 23 => ![2454321402457,133110637101,18031607220,477074665]
    | 24 => ![2454321402457,133110637101,18031607220,477074665]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt786,rt785,rt0,rt465,rt466,rt467,rt0,(94527216,2877636),rt5,rt0,rt0,rt0,rt13,rt1,rt1,rt1,rt1,rt3,rt0,rt468,rt300,(163776082,1606729),(101157122,2684361),rt169,rt134] [rt48,rt48,rt48,rt48,rt48,rt48,rt712,rt712,rt177,rt177,rt71,rt21,rt21,rt21,rt71,rt21,rt21,rt21,rt71,rt21,rt21,rt697,rt697,rt169,rt134],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt0,rt533,rt0,rt469,rt2,rt470,rt1,(115689936,2325724),rt1,rt2,rt0,rt0,rt1,rt2,rt5,rt13,rt0,rt2,rt3,rt471,rt472,(172319827,1514950),(106434209,2544148),rt324,rt325] [rt49,rt49,rt49,rt49,rt49,rt49,rt713,rt713,rt178,rt178,rt116,rt30,rt30,rt30,rt116,rt30,rt30,rt30,rt116,rt30,rt30,rt943,rt943,rt324,rt325],
quote90 11937 51595897299 8113847135 204849302 1250436 204849302 1250436 160421219 1645064 80404011 3407490 [rt3,rt1,rt2,rt1,rt1,rt473,rt0,(159749258,1652742),rt2,rt2,rt3,rt5,rt1,rt0,rt1,rt1,rt1,rt3,rt5,rt474,(70662368,3899219),(184782637,1411664),(114131927,2360495),rt679,rt680] [rt160,rt160,rt160,rt160,rt160,rt160,rt699,rt699,rt700,rt700,rt354,rt35,rt35,rt35,rt354,rt35,rt35,rt35,rt354,rt35,(115876741,2322135),(105399686,2568830),(106245347,2548654),rt679,rt680],
quote90 11937 131216935897 4503240457 135210282 1975877 0 0 0 0 0 0 [rt10,rt5,rt10,rt6,rt5,rt27,rt2,rt67,rt6,rt2,rt0,rt1,rt6,rt0,rt6,rt5,rt14,rt5,rt5,rt66,rt62,rt701,rt334,rt143,rt144] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt25,rt25,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt145,rt145,rt143,rt144],
quote90 11937 131216935897 4788317419 135210282 1975877 0 0 0 0 0 0 [rt2,rt0,rt0,rt1,rt2,rt27,rt1,rt67,rt0,rt1,(267088300,933793),rt3,rt5,rt3,rt1,rt2,rt1,rt0,rt1,rt66,rt62,rt701,rt334,rt143,rt144] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt25,rt25,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt145,rt145,rt143,rt144],
quote90 11937 133179117391 4301759990 190745477 1362247 0 0 0 0 0 0 [rt0,rt3,rt1,rt5,rt0,rt5,rt2,(175196344,1491111),rt1,rt3,(300867439,815027),rt3,rt1,rt3,rt13,rt0,rt3,rt1,rt3,(137337108,1943829),(66838901,4131202),(181110519,1442097),(111863825,2414607),(130082504,2053144),(136115483,1962237)] [rt163,rt163,rt163,rt163,rt163,rt163,rt714,rt714,rt715,rt715,rt359,rt124,rt124,rt124,rt359,rt124,rt124,rt124,rt359,rt124,rt124,(104133972,2599027),(104133972,2599027),(130082504,2053144),(136115483,1962237)],
quote90 11937 131216935897 4907401961 135210282 1975877 0 0 0 0 0 0 [rt10,rt0,rt2,rt1,rt0,rt27,rt0,rt67,rt5,rt2,rt1,rt6,rt0,rt0,rt2,rt1,rt0,rt1,rt0,rt66,rt62,rt701,rt334,rt143,rt144] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt25,rt25,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt145,rt145,rt143,rt144],
quote90 11937 134596385419 4036043229 159110168 1660045 0 0 0 0 0 0 [rt2,rt3,rt2,rt2,rt0,rt477,rt1,(152153341,1739539),rt0,rt0,rt2,rt0,rt13,rt1,rt0,rt0,rt0,rt3,rt1,rt478,rt479,(181954213,1435105),(112384937,2402175),rt944,rt945] [rt50,rt50,rt50,rt50,rt50,rt50,rt180,rt180,rt181,rt181,rt118,rt31,rt31,rt31,rt118,rt31,rt31,rt31,rt118,rt31,rt31,(104613400,2587589),(104619075,2587454),rt944,rt945],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt0,rt0,rt14,rt6,rt2,rt78,rt6,rt351,rt14,rt0,rt2,rt6,rt2,rt10,rt1,rt14,rt1,rt1,rt2,rt350,rt62,rt2,rt334,rt143,rt144] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt25,rt25,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt145,rt145,rt143,rt144],
quote90 11937 138381691753 3816002276 175152444 1491475 0 0 0 0 0 0 [rt5,rt5,rt14,rt6,rt0,rt5,rt0,rt923,rt1,rt0,rt0,rt3,rt2,rt2,rt14,rt0,rt5,rt5,rt5,rt534,rt535,rt0,(114384791,2354462),(130746146,2043144),(136569503,1955396)] [rt19,rt19,rt19,rt19,rt19,rt19,rt65,rt65,rt5,rt330,rt131,rt41,rt41,rt41,rt131,rt41,rt41,rt41,rt131,rt41,rt536,(105822977,2558731),(106480738,2543038),(130746146,2043144),(136569503,1955396)],
quote90 11472 147434017757 256949531 208634130 1229050 0 0 0 0 0 0 [rt3,rt13,rt0,rt2,rt13,rt251,rt1,rt789,rt2,rt1,rt2,rt2,rt3,rt2,rt1,rt5,rt0,rt1,rt1,rt480,rt481,(201603994,1272256),(124521723,2156047),rt946,rt947] [rt18,rt18,rt18,rt18,rt18,rt18,rt63,rt63,rt182,rt182,rt119,rt37,rt37,rt37,rt119,rt37,rt37,rt37,rt119,rt37,rt482,(108347475,2498501),(115917202,2321357),rt946,rt947],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt0,rt5,rt0,rt5,rt2,rt27,rt2,rt67,rt5,rt0,rt0,rt0,rt0,rt2,rt3,rt5,rt2,rt0,rt5,rt66,rt62,rt0,rt334,rt143,rt144] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt25,rt25,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt145,rt145,rt143,rt144],
quote90 11937 133138498729 4753451099 152931588 1730646 0 0 0 0 0 0 [rt2,rt1,rt1,rt2,rt1,(182282117,1432387),rt1,(147652894,1790965),rt13,rt3,rt1,rt1,rt2,rt1,rt3,rt1,rt0,rt0,rt2,(126838193,2111542),(68895020,4003142),(183085248,1425731),(113083526,2385508),(130403589,2048306),(136335149,1958927)] [rt164,rt164,rt164,rt164,rt164,rt164,rt716,rt716,rt717,rt717,rt360,rt133,rt133,rt133,rt360,rt133,rt133,rt133,rt360,rt133,(112978529,2388013),(104147539,2598704),(105269391,2571938),(130403589,2048306),(136335149,1958927)],
quote90 11937 133109846477 1734797052 152810159 1732034 0 0 0 0 0 0 [rt3,rt3,rt0,rt2,rt272,rt120,rt5,rt43,rt1,rt1,rt1,rt1,rt1,rt1,rt2,rt1,rt0,rt2,rt5,rt302,rt154,rt948,rt794,rt335,rt336] [rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt64,rt64,rt34,rt42,rt42,rt42,rt34,rt42,rt42,rt42,rt34,rt42,rt155,(104138383,2598922),rt795,rt335,rt336],
quote90 11937 133109846477 352334135 152810159 1732034 0 0 0 0 0 0 [rt3,rt1,rt13,rt3,rt1,rt120,rt3,rt43,rt2,rt0,rt1,rt2,rt0,rt0,rt1,rt0,rt2,rt0,rt0,rt302,rt154,rt948,rt794,rt335,rt336] [rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt64,rt64,rt34,rt42,rt42,rt42,rt34,rt42,rt42,rt42,rt34,rt42,rt155,(104138383,2598922),rt795,rt335,rt336],
quote90 11937 128957011321 2999620597 152810159 1732034 0 0 0 0 0 0 [rt1,rt1,rt0,rt1,rt0,rt120,rt2,rt43,rt0,rt0,(277793380,896154),rt5,rt3,rt0,rt0,rt1,rt2,rt1,rt5,rt302,rt154,rt948,rt794,rt335,rt336] [rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt64,rt64,rt34,rt7,rt7,rt7,rt34,rt7,rt7,rt7,rt34,rt7,rt155,(104138383,2598922),rt795,rt335,rt336]]
private theorem success : checkAll p_25_25_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨28499034472507408,46970030183444736,42326026143248248,54554697168384168,37158698184910648,50879384323484904,49086380853549088,56564742306321944⟩,⟨28499033101242600,43571848898066352,37901387437346368,49510351047111856,34297915051512624,46774942743183832,42835405467016200,51848580971629136⟩,⟨20304641699951732,31308363851949348,34582908859382768,41911520898659376,29240433900370648,38873241413626160,38005894750654480,44365898082156720⟩,⟨14810406398749948,30169380396699640,34582907170743336,41152943577884296,27374071313442892,37876159649053264,38005893062015048,43707580259203896⟩,⟨11876248323134960,28063783974410324,32785405312975504,39217083800599456,24622911931603364,35690828568006740,36605284809090608,42072226928362832⟩,⟨11390888039951652,27577165267710224,28603572398248048,36986422318602272,23174425913881696,34824117438338700,33571850044267244,40363045350790216⟩,⟨9223175146311106,24564919070844944,28603570618207776,35426383445760656,22267998143539080,32033723378829056,33189673060687036,38816686043836856⟩,⟨9223174849495650,24564918774029488,26181020887405236,34068700102080732,21180929263621292,31411322723014924,31354176523242876,37643805804577536⟩,⟨3562034995382419,22292218698644216,23758469438985988,32513713760303704,16289506310986260,29714540241864720,28672605249301808,35859025144024184⟩,⟨3562034449502939,20181774918594392,23758468893106508,31527206812022232,16289505765106780,28201859816449644,28672604703422328,35049287145218240⟩,⟨3562034209450891,20181774678542344,23758468653054460,31527206571970184,16289505525054732,28201859576397596,28672604463370280,35049286905166192⟩,⟨2479694358008638,18124090726830612,23758466854658812,30565361031232592,16174420290141922,26726994895454736,28672602664974632,34259791090167240⟩,⟨2479692164962118,18124088533784092,20212002578837264,28337242329048896,15159993953974418,26089740541769392,26117157668916336,32670062933022988⟩,⟨14927543996,9519481674887234,13119078056436060,19693944327515372,10087872881518352,17656510053741326,18288206318227476,23860530244819776⟩,⟨14771770156,5236308114074063,6451073880728796,11687367223032700,7175474587157271,12462544934868922,13626533696115910,18913604043827560⟩]
private theorem credit : claim92 p_25_25_24_0_0 mn introIndices startCap (flat92 57760790627602640) qs92 = true := by decide +kernel
private theorem amount : price p_25_25_24_0_0 lg 57760790627602640 ≤ 104240219143846203 := by decide +kernel
theorem cert : Cert p_25_25_24_0_0 vx1 104240219143846203 := approve _ lg mn tickets _ success 57760790627602640 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_25_25_24_0_0 104240219143846203 ≤ 108019315188967272 := by decide +kernel
end p_25_25_24_0_0_v
namespace p_25_25_8_0_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx11,
vx0,
![438325332472,0,3489669386,0],
![0,17986454097,6013375453,0],
![0,0,20483429584,0],
![0,83771231090,0,686330892],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,663035716757,10663300127,2485203724],
![10390715964160,0,117314933761,0],
vx0,
![31297819838112,638659097150,32872395531,0],
vx15] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2454321402457,128957807181,18031607080,477074119]
  | some i => match i.val with
    | 1 => ![339162358799,51041107484,8669967025,546762981]
    | 3 => ![805804793802,56824507411,12098327613,292190407]
    | 4 => ![1471964133802,52578385776,19235937777,354778694]
    | 5 => vx26
    | 7 => ![2094334839955,131217734240,15954821624,562669139]
    | 9 => ![2231612064727,133179901783,22507974758,527139266]
    | 10 => vx26
    | 12 => ![2277692870347,134597180254,18775008397,515406040]
    | 13 => ![2094334839955,131217734240,16578821648,562669139]
    | 15 => ![2454536048947,138382488933,20667996758,477036910]
    | 16 => ![3350924648527,147434888467,24618835858,347180248]
    | 17 => vx26
    | 18 => ![2339467881426,133139283321,18045935883,501550164]
    | 23 => ![2454321402457,133110637100,18031607221,477073974]
    | 24 => ![2454321402457,133110637100,18031607221,477073974]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt5,rt2,rt465,rt466,rt467,(191417671,1356676),(94527216,2877636),rt3,rt3,rt1,rt13,rt5,rt3,rt1,rt2,rt0,rt1,rt0,rt468,rt300,(237102148,1068188),(146447337,1806554),rt130,rt87] [rt48,rt48,rt48,rt48,rt48,rt48,rt712,rt712,rt177,rt177,rt71,rt21,rt21,rt21,rt71,rt21,rt21,rt21,rt71,rt21,rt21,rt660,rt660,rt130,rt87],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt1,rt533,rt5,rt469,rt0,rt470,(234272179,1084179),(115689936,2325724),rt1,rt0,rt1,rt0,rt0,rt1,rt0,rt3,rt0,rt0,rt5,rt471,rt472,(245645893,1019910),(151724424,1744440),rt211,rt212] [rt49,rt49,rt49,rt49,rt49,rt49,rt713,rt713,rt178,rt178,rt116,rt30,rt30,rt30,rt116,rt30,rt30,rt30,rt116,rt30,rt30,rt661,rt661,rt211,rt212],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt13,rt3,rt0,rt0,rt1,rt473,rt1,(159749258,1652742),rt0,rt2,rt3,rt0,rt3,rt1,rt2,rt0,rt2,rt3,rt1,rt474,rt900,rt3,(159257778,1658358),rt327,rt328] [rt117,rt117,rt117,rt117,rt117,rt117,rt475,rt475,rt476,rt476,rt259,rt35,rt35,rt35,rt259,rt35,rt35,rt35,rt259,rt35,rt901,rt662,rt662,rt327,rt328],
quote90 11937 131216935897 4503240457 135210282 1975877 0 0 0 0 0 0 [rt5,rt0,rt5,rt14,rt10,rt27,rt1,rt67,rt5,rt1,rt0,rt2,rt10,rt1,rt6,rt10,rt6,rt2,rt5,rt66,rt62,rt3,rt213,rt33,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt25,rt25,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt88,rt88,rt33,rt36],
quote90 11937 131216935897 4788317419 135210282 1975877 0 0 0 0 0 0 [rt0,rt1,rt1,rt1,rt0,rt5,rt1,rt67,rt0,rt0,(267088300,933793),rt1,rt2,rt3,rt5,rt0,rt1,rt1,rt2,rt66,rt62,rt3,rt213,rt33,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt25,rt25,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt88,rt88,rt33,rt36],
quote90 11937 133179117391 4301759990 190745477 1362247 0 0 0 0 0 0 [rt0,rt1,rt1,rt2,rt0,rt1,rt1,(175196344,1491111),rt1,rt3,(270143278,923051),rt3,rt0,rt1,rt3,rt1,rt3,rt2,rt3,(137337108,1943829),(66838901,4131202),rt3,(157154039,1682397),rt958,rt959] [rt163,rt163,rt163,rt163,rt163,rt163,rt714,rt714,rt715,rt715,rt359,rt124,rt124,rt124,rt359,rt124,rt124,rt124,rt359,rt124,rt124,(111443787,2424629),(111443787,2424629),rt958,rt959],
quote90 11937 131216935897 4907401961 135210282 1975877 0 0 0 0 0 0 [rt6,rt1,rt2,rt2,rt0,rt27,rt1,rt67,rt0,rt0,rt2,rt5,rt0,rt0,rt5,rt0,rt0,rt0,rt5,rt66,rt62,rt0,rt213,rt33,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt25,rt25,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt88,rt88,rt33,rt36],
quote90 11937 134596385419 4036043229 159110168 1660045 0 0 0 0 0 0 [rt0,(302822660,808153),rt0,rt0,rt1,rt477,rt2,(152153341,1739539),rt1,rt0,rt2,rt2,rt3,rt0,rt1,rt1,rt0,rt13,rt0,rt478,rt479,rt1,(157675151,1676443),rt261,rt262] [rt50,rt50,rt50,rt50,rt50,rt50,rt180,rt180,rt181,rt181,rt118,rt31,rt31,rt31,rt118,rt31,rt31,rt31,rt118,rt31,rt31,rt664,rt664,rt261,rt262],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt0,rt2,rt2,rt6,rt2,rt78,rt2,rt351,rt2,rt1,rt1,rt5,rt5,rt5,rt2,rt5,rt0,rt1,rt2,rt350,rt62,rt0,rt213,rt33,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt25,rt25,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt88,rt88,rt33,rt36],
quote90 11937 138381691753 3816002276 175152444 1491475 0 0 0 0 0 0 [rt5,rt6,rt6,rt5,rt1,rt1,rt0,rt5,rt2,rt0,rt1,rt0,rt6,rt2,rt2,rt1,rt6,rt10,rt2,rt534,rt535,rt3,(159675005,1653591),rt263,rt329] [rt19,rt19,rt19,rt19,rt19,rt19,rt65,rt65,rt2,rt330,rt131,rt41,rt41,rt41,rt131,rt41,rt41,rt41,rt131,rt41,rt536,rt665,rt665,rt263,rt329],
quote90 11472 147434017757 256949531 208634130 1229050 0 0 0 0 0 0 [rt1,rt3,rt2,rt1,rt13,rt1,rt2,rt0,rt2,rt2,rt0,rt1,rt3,rt1,rt0,rt0,rt0,rt0,rt0,rt480,rt481,rt3,(169811937,1537758),rt264,rt265] [rt18,rt18,rt18,rt18,rt18,rt18,rt63,rt63,rt182,rt182,rt119,rt37,rt37,rt37,rt119,rt37,rt37,rt37,rt119,rt37,rt482,rt666,rt666,rt264,rt265],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt2,rt5,rt0,rt5,rt5,rt27,rt1,rt67,rt26,rt2,rt0,rt1,rt0,rt2,rt2,rt26,rt0,rt0,rt0,rt66,rt62,rt2,rt213,rt33,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt25,rt25,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt88,rt88,rt33,rt36],
quote90 11937 133138498729 4753451099 152931588 1730646 0 0 0 0 0 0 [rt2,rt1,rt5,rt0,rt1,(182282117,1432387),rt1,(147652894,1790965),rt13,rt1,rt3,rt2,rt1,rt3,rt1,rt1,rt1,rt1,rt0,(126838193,2111542),(68895020,4003142),rt1,(158373740,1668460),rt960,rt961] [rt164,rt164,rt164,rt164,rt164,rt164,rt716,rt716,rt717,rt717,rt360,rt133,rt133,rt133,rt360,rt133,rt133,rt133,rt360,rt133,(112978529,2388013),(112308722,2403993),(112308722,2403993),rt960,rt961],
quote90 11937 133109846477 1734797052 152810159 1732034 0 0 0 0 0 0 [rt1,(290832319,850310),rt1,rt2,rt272,rt0,rt1,rt43,rt0,rt1,rt0,rt5,rt0,rt0,rt0,rt1,rt0,rt0,rt0,rt302,rt154,rt1,rt537,rt96,rt97] [rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt64,rt64,rt34,rt42,rt42,rt42,rt34,rt42,rt42,rt42,rt34,rt42,rt155,rt215,rt215,rt96,rt97],
quote90 11937 133109846477 352334135 152810159 1732034 0 0 0 0 0 0 [rt1,rt3,rt1,rt3,rt272,rt120,rt893,rt43,rt0,rt0,rt3,rt1,rt1,rt0,rt0,rt2,rt1,rt0,rt3,rt302,rt154,rt3,rt537,rt96,rt97] [rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt64,rt64,rt34,rt42,rt42,rt42,rt34,rt42,rt42,rt42,rt34,rt42,rt155,rt215,rt215,rt96,rt97],
quote90 11937 128957011321 2999620597 152810159 1732034 0 0 0 0 0 0 [rt1,rt1,rt1,rt0,rt2,rt120,rt0,rt43,rt2,rt0,rt1,rt0,rt3,rt1,rt1,rt2,rt1,rt1,rt1,rt302,rt154,rt1,rt537,rt96,rt97] [rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt64,rt64,rt34,rt7,rt7,rt7,rt34,rt7,rt7,rt7,rt34,rt7,rt155,rt215,rt215,rt96,rt97]]
private theorem success : checkAll p_25_25_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨28499034717168136,46970030428105464,42326026387908976,54554697413044896,37158698429571376,50879384568145632,49086381098209816,56564742550982672⟩,⟨28499033345562288,43571849142386040,37901387681666056,49510351291431544,34297915295832312,46774942987503520,42835405711335888,51848581215948824⟩,⟨14810408595366852,31942727927717784,34582909367360240,41911521406636848,29024420842171884,38898182822590712,38005895258631952,44365898590134192⟩,⟨14810404407749372,30169378405699064,34582905179742760,41152941586883720,27374069322442316,37876157658052688,38005891071014472,43707578268203320⟩,⟨11876243728142026,28063779379417396,32785400717982576,39217079205606528,24622907336610436,35690823973013812,36605280214097680,42072222333369904⟩,⟨11390883444705124,27577160672464236,28603567803001936,36986417723356168,23174421318635592,34824112843092596,33571845449021140,40363040755544112⟩,⟨9223167769739420,24564911694273264,28603563241636088,35426376069188972,22267990766967400,32033716002257376,33189665684115356,38816678667265176⟩,⟨9223167484578244,24564911409112088,26181013522487832,34068692737163332,21180921898703892,31411315358097524,31354169158325460,37643798439660136⟩,⟨3562024125531887,22292207828793684,23758458569135452,32513702890453172,16289495441135728,29714529372014188,28672594379451260,35859014274173652⟩,⟨3562023579652355,20181764048743808,23758458023255920,31527195942171640,16289494895256196,28201848946599060,28672593833571728,35049276275367652⟩,⟨3562023364990447,20181763834081900,23758457808594012,31527195727509732,16289494680594288,28201848731937152,28672593618909820,35049276060705744⟩,⟨2479681020700560,18124077389522540,23758453517350736,30565347693924512,16174406952833844,26726981558146664,28672589327666544,34259777752859164⟩,⟨2479678964003484,18124075332825464,20211989377878632,28337229128090236,15159980753015784,26089727340810764,26117144467957692,32670049732064356⟩,⟨2479678607032644,8841431826778985,13119064855357730,19693931126437036,10087859680440024,17656496852663002,18288193117149144,23860517043741444⟩,⟨1570663612,5236294912967519,6451060679622252,11687354021926156,7175461386050727,12462531733762378,13626520495009366,18913590842721016⟩]
private theorem credit : claim92 p_25_25_8_0_0 mn introIndices startCap (flat92 57760790885167104) qs92 = true := by decide +kernel
private theorem amount : price p_25_25_8_0_0 lg 57760790885167104 ≤ 104568172586307253 := by decide +kernel
theorem cert : Cert p_25_25_8_0_0 vx1 104568172586307253 := approve _ lg mn tickets _ success 57760790885167104 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_25_25_8_0_0 104568172586307253 ≤ 108347268631428322 := by decide +kernel
end p_25_25_8_0_0_v
namespace p_25_8_0_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx6,
vx0,
![1843486257574,476638805,13818087872,0],
vx25,
![0,0,10906701157,0],
![0,0,9261023045,601367812],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,13629875268,135674459010,2221523787],
![13298880522736,700129481730,0,0],
![0,0,34909948424,0],
![29925221619630,555769378952,0,0],
vx5] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2513959183260,128783686614,18469757271,464365694]
  | some i => match i.val with
    | 1 => ![339162341422,51041092931,8669967053,546762873]
    | 3 => ![805804793801,56824507411,12098327645,288942867]
    | 4 => ![1486498391982,51596681600,19235937870,385046874]
    | 5 => vx20
    | 7 => vx20
    | 9 => ![2234870000533,131577190276,22817929196,526309608]
    | 10 => vx20
    | 12 => ![2284719660341,132688753844,18180486446,513616784]
    | 13 => ![2094334906201,131217734240,16578821671,562667710]
    | 15 => ![2454535940749,136475360678,20667996710,477028172]
    | 16 => ![3350924657260,145302387408,24618835848,346228539]
    | 17 => vx20
    | 18 => ![2337301433301,132685889193,18178992266,502011718]
    | 23 => ![2454321341260,132414094956,18036488976,477073918]
    | 24 => ![2454321341260,132414094956,18036488976,477073918]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt896,rt2,rt0,rt295,rt249,rt250,rt5,rt839,rt0,rt0,rt1,rt0,rt3,rt0,rt1,rt1,rt1,rt1,rt2,rt924,rt925,rt3,(195109771,1326077),rt127,rt94] [rt17,rt17,rt17,rt17,rt17,rt17,rt410,rt410,rt488,rt488,rt273,rt73,rt73,rt73,rt273,rt73,rt73,rt73,rt273,rt73,rt73,rt962,rt962,rt127,rt94],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt1,rt1,rt1,rt298,rt0,rt299,(233274085,1089819),(115197050,2335193),rt2,rt0,rt1,rt0,rt0,rt0,rt1,rt13,rt0,rt0,rt0,rt926,rt927,rt3,(200386858,1282343),rt687,rt688] [rt29,rt29,rt29,rt29,rt29,rt29,rt672,rt672,rt489,rt489,rt274,rt74,rt74,rt74,rt274,rt74,rt74,rt74,rt274,rt74,rt74,rt963,rt963,rt687,rt688],
quote90 11937 51595897299 8113847135 204849302 1250436 204849302 1250436 160421219 1645064 80404011 3407490 [rt1,(321460933,742622),rt0,rt2,rt0,rt296,rt5,rt840,rt0,rt2,rt3,rt2,rt13,rt1,rt1,rt0,rt1,rt3,rt0,rt928,(97255268,2797540),rt3,(208084575,1232155),rt964,rt965] [rt90,rt90,rt90,rt90,rt90,rt90,rt331,rt331,rt1,rt796,rt358,rt123,rt123,rt123,rt358,rt123,rt123,rt123,rt358,rt123,rt123,rt966,rt966,rt964,rt965],
quote90 11937 131216935897 4503240457 135210282 1975877 0 0 0 0 0 0 [rt6,rt0,rt5,rt0,rt5,rt5,rt1,rt104,rt2,rt0,rt2,rt2,rt5,rt1,rt10,rt5,rt6,rt5,rt2,rt188,rt142,rt1,rt544,rt99,rt100] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt107,rt107,rt2,rt12,rt12,rt12,rt40,rt12,rt12,rt12,rt40,rt12,rt12,rt146,rt146,rt99,rt100],
quote90 11937 131216935897 4788317419 135210282 1975877 0 0 0 0 0 0 [rt1,rt3,rt0,rt5,rt1,rt27,rt1,rt104,rt1,rt1,rt1,rt3,rt1,rt3,rt0,rt0,rt3,rt0,rt0,rt188,rt142,rt3,rt544,rt99,rt100] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt107,rt107,rt40,rt12,rt12,rt12,rt40,rt12,rt12,rt12,rt40,rt12,rt12,rt146,rt146,rt99,rt100],
quote90 11937 131576401580 4360206057 193372210 1340477 0 0 0 0 0 0 [rt0,rt1,rt0,rt0,rt1,rt2,rt1,(177079508,1475504),rt1,rt3,rt1,rt3,rt2,rt3,rt3,rt0,rt13,rt3,rt3,(147465132,1793111),(93688432,2906706),rt3,(205968708,1244111),(143308095,1853857),(143787995,1846626)] [rt275,rt275,rt275,rt275,rt275,rt275,rt930,rt930,rt931,rt931,rt693,rt189,rt189,rt189,rt693,rt189,rt189,rt189,rt693,rt189,rt189,(122090098,2202763),(122090098,2202763),(143308095,1853857),(143787995,1846626)],
quote90 11937 131216935897 4907401961 135210282 1975877 0 0 0 0 0 0 [rt5,rt0,rt0,rt1,rt2,rt2,rt0,rt104,rt5,rt5,rt1,rt2,rt0,rt1,rt0,rt1,rt0,rt2,rt0,rt188,rt142,rt0,rt544,rt99,rt100] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt107,rt107,rt40,rt12,rt12,rt12,rt40,rt12,rt12,rt12,rt40,rt12,rt12,rt146,rt146,rt99,rt100],
quote90 11937 132687957207 4108570792 154071847 1717617 0 0 0 0 0 0 [rt0,rt3,rt0,rt0,rt2,rt932,rt2,(148453318,1781819),rt1,rt0,rt0,rt0,rt1,rt0,rt1,rt0,rt5,rt1,rt2,rt933,rt934,rt1,(206532439,1240925),rt967,rt968] [rt121,rt121,rt121,rt121,rt121,rt121,rt491,rt491,rt793,rt793,rt276,rt75,rt75,rt75,rt276,rt75,rt75,rt75,rt276,rt75,rt75,rt969,rt969,rt967,rt968],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt0,rt1,rt10,rt6,rt5,rt78,rt2,rt527,rt10,rt2,rt2,rt5,rt1,rt6,rt0,rt2,rt0,rt2,rt0,rt935,rt142,rt5,rt0,rt99,rt100] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt107,rt2,rt40,rt12,rt12,rt12,rt40,rt12,rt12,rt12,rt40,rt12,rt12,rt146,rt146,rt99,rt100],
quote90 11937 136474547240 3889496780 175152444 1491475 0 0 0 0 0 0 [rt10,rt6,rt5,rt6,rt0,rt1,rt0,(163808320,1606360),rt0,rt1,rt2,rt1,rt6,rt2,rt6,rt0,rt6,rt6,rt6,rt936,(97876055,2779533),rt3,(208452830,1230074),rt689,rt690] [rt19,rt19,rt19,rt19,rt19,rt19,rt65,rt65,rt0,rt0,rt492,rt76,rt76,rt76,rt492,rt76,rt76,rt76,rt492,rt76,rt76,rt970,rt970,rt689,rt690],
quote90 11937 145301573324 383717740 208634130 1229050 0 0 0 0 0 0 [rt1,rt1,rt0,rt0,rt3,rt251,rt2,rt528,rt1,rt0,rt0,rt0,rt3,rt1,rt5,rt0,rt0,rt3,rt0,rt937,rt938,rt3,rt1,rt691,rt692] [rt18,rt18,rt18,rt18,rt18,rt18,rt63,rt63,rt543,rt543,rt301,rt101,rt101,rt101,rt0,rt101,rt101,rt101,rt301,rt101,rt939,(127890042,2091334),(129571359,2060846),rt691,rt692],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt0,rt0,rt1,rt6,rt14,rt27,rt0,rt104,rt14,rt0,rt5,rt0,rt0,rt2,rt1,rt6,rt0,rt2,rt0,rt188,rt142,rt0,rt544,rt99,rt100] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt0,rt107,rt40,rt12,rt12,rt12,rt40,rt12,rt12,rt12,rt40,rt12,rt12,rt146,rt146,rt99,rt100],
quote90 11937 132685107537 4768503611 154059186 1717762 0 0 0 0 0 0 [rt0,rt0,rt1,rt2,rt2,(183626123,1421249),rt3,(148444095,1781924),rt1,rt0,rt3,rt1,rt2,rt0,rt13,rt3,rt1,rt3,rt2,(136549986,1955690),(95641143,2844360),rt3,(207127067,1237565),(143613032,1849262),(143996613,1843482)] [rt277,rt277,rt277,rt277,rt277,rt277,rt940,rt940,rt1,(207072471,1237874),rt694,rt220,rt220,rt220,rt694,rt220,rt220,rt220,rt694,rt220,(119207143,2258151),(122776728,2189572),(122776728,2189572),(143613032,1849262),(143996613,1843482)],
quote90 11937 132413296833 1773188716 152851531 1731561 0 0 0 0 0 0 [rt1,rt1,rt1,rt0,rt1,rt205,rt1,rt43,rt5,rt2,rt0,rt1,rt2,rt1,rt0,rt1,rt1,rt1,rt2,rt941,rt332,rt1,rt1,rt186,rt187] [rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt1,rt1,rt91,rt102,rt102,rt102,rt91,rt102,rt102,rt102,rt91,rt102,rt333,rt337,rt337,rt186,rt187],
quote90 11937 132413296833 397715170 152851531 1731561 0 0 0 0 0 0 [rt1,rt1,rt3,rt1,rt297,rt205,rt3,rt43,rt0,rt0,rt3,rt2,rt1,rt2,rt2,rt0,rt5,rt0,rt0,rt941,rt332,rt3,rt971,rt186,rt187] [rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt353,rt1,rt91,rt102,rt102,rt102,rt91,rt102,rt102,rt102,rt91,rt102,rt333,rt337,rt337,rt186,rt187],
quote90 11937 128782812204 3695314751 156523296 1689605 0 0 0 0 0 0 [rt3,rt3,rt2,rt0,rt1,rt530,rt2,rt531,rt0,rt5,rt3,rt2,rt13,rt1,rt0,rt3,rt1,rt1,rt3,(137234139,1945381),(99008872,2746674),rt3,rt1,(144138940,1841337),(144356405,1838061)] [rt38,rt38,rt38,rt38,rt38,rt38,rt207,rt207,(214363934,1196673),(214363934,1196673),rt695,rt12,rt12,rt12,rt695,rt12,rt12,rt12,rt695,rt12,(123404680,2177507),(123960918,2166821),(123960918,2166821),(144138940,1841337),(144356405,1838061)]]
private theorem success : checkAll p_25_8_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨30206894872118124,48677890583055448,44033886542858960,56262557567994888,38866558584521360,52587244723095608,50794241253159808,58272602705932656⟩,⟨30206893489787484,45279709286611232,39609247825891248,51218211435656736,36005775440057508,48482803131728712,44543265855561088,53556441360174008⟩,⟨16518268819176528,33650588151527464,36290769591169936,43619381630446536,30948294632157704,40581102145413328,39713755482441632,46073758813943872⟩,⟨16518266652739000,31877240650688696,36290767424732408,42860803831873352,29081931567431944,39584019903042320,39713753316004104,45415440513192960⟩,⟨13584108055568632,29771643706843996,34493265045409180,40924943533033128,26330771664037044,37398688300440424,38313144541524288,43780086660796504⟩,⟨13098748278144342,29285025505903444,30311432636441148,38694282556795376,24882286152074796,36531977676531808,35279710282460348,42070905588983320⟩,⟨10931034885843172,26272778810377020,30311430357739844,37134243185292720,23975857883071152,33741583118361128,34897532800219108,40524545783368936⟩,⟨10931034689401436,26272778613935284,27888880727311020,35776559941986524,22888789103527080,33119182562920716,33062036363148632,39351665644483328⟩,⟨5269894380389277,24000078083651072,25466328823992840,34221573145310568,17997365695993118,31422399626871584,30380464634308640,37566884529031032⟩,⟨5269894187995205,21889634657086660,25466328631598768,33235066550514496,17997365503599046,29909719554941912,30380464441914568,36757146883710496⟩,⟨5269893968243301,21889634437334756,25466328411846864,33235066330762592,17997365283847142,29909719335190008,30380464222162664,36757146663958592⟩,⟨4187553576206129,19831949945028116,25466326072856308,32273220249430088,17882279508339412,28434854113652240,30380461883172108,35967650308364732⟩,⟨4187552930536789,19831949299358776,21919863344411940,30043453974424176,16867854719549088,27797601307344076,27825018434490992,34377923698597660⟩,⟨4187552708984201,10548034050283544,14826938957309290,21401220866230992,11795733782391580,19364370954614560,19996067219100700,25568157400829956⟩,⟨8054105484,5416800684843520,7234529026345042,12651321657083080,7917880437444601,13386683904564844,15152401409684158,20621204876804400⟩]
private theorem credit : claim92 p_25_8_0_0_0 mn introIndices startCap (flat92 59468646912851008) qs92 = true := by decide +kernel
private theorem amount : price p_25_8_0_0_0 lg 59468646912851008 ≤ 110781543719730582 := by decide +kernel
theorem cert : Cert p_25_8_0_0_0 vx1 110781543719730582 := approve _ lg mn tickets _ success 59468646912851008 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_25_8_0_0_0 110781543719730582 ≤ 114709626952001595 := by decide +kernel
end p_25_8_0_0_0_v
namespace p_25_8_8_0_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx6,
vx0,
![438325332472,101643001613,3494551276,0],
vx23,
vx0,
![0,0,0,696667870],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,735289107749,10663300127,53634174],
![14123827930133,0,142344639326,2189530358],
vx0,
![27564707872140,566231507040,7842689965,0],
vx15] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2513958970425,128783608065,18469757357,464364924]
  | some i => match i.val with
    | 1 => ![339162332019,51041107484,8669967024,546762981]
    | 3 => ![805804793801,56824507411,12098327632,292190407]
    | 4 => ![1486498391982,51596681600,19235937796,385046874]
    | 5 => vx8
    | 7 => vx8
    | 9 => ![2231945287446,133015971636,22539681204,527054360]
    | 10 => vx8
    | 12 => ![2277692870346,134422981138,18775008396,515406040]
    | 13 => ![2094334839955,131217734240,16578821667,562667710]
    | 15 => ![2454536048946,138208289817,20667996757,477028172]
    | 16 => ![3350924648526,147260607924,24618835857,344808031]
    | 17 => vx8
    | 18 => ![2338943162951,133029512509,18078152157,501661948]
    | 23 => ![2454321402456,132946222550,18036489126,477073918]
    | 24 => ![2454321402456,132946222550,18036488982,477073918]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt786,rt785,rt942,rt465,rt466,rt467,rt2,(94497081,2878681),rt3,rt1,rt1,rt0,rt1,rt2,rt1,rt0,rt3,rt3,rt2,rt468,rt300,rt3,rt538,rt130,rt87] [rt48,rt48,rt48,rt48,rt48,rt48,rt696,rt696,rt177,rt177,rt71,rt21,rt21,rt21,rt71,rt21,rt21,rt21,rt71,rt21,rt21,rt216,rt216,rt130,rt87],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt1,rt533,rt0,rt469,rt2,rt470,(234211155,1084524),(115659801,2326303),rt1,rt0,rt1,rt0,rt0,rt1,rt0,rt1,rt1,rt1,rt1,rt471,rt472,rt3,rt914,rt211,rt212] [rt49,rt49,rt49,rt49,rt49,rt49,rt698,rt698,rt178,rt178,rt116,rt30,rt30,rt30,rt116,rt30,rt30,rt30,rt116,rt30,rt30,rt483,rt483,rt211,rt212],
quote90 11937 51595897299 8113847135 204849302 1250436 204849302 1250436 160421219 1645064 80404011 3407490 [rt3,rt1,rt2,rt0,rt2,rt473,rt1,(159719123,1653087),rt0,rt0,rt1,rt1,rt1,rt2,rt2,rt5,rt5,rt1,rt0,rt474,(70662368,3899219),rt3,(201638543,1271970),(135140962,1976922),(139112698,1917074)] [rt160,rt160,rt160,rt160,rt160,rt160,rt699,rt699,rt700,rt700,rt354,rt35,rt35,rt35,rt354,rt35,rt35,rt35,rt354,rt35,(115876741,2322135),(119523348,2252076),(119523348,2252076),(135140962,1976922),(139112698,1917074)],
quote90 11937 131216935897 4503240457 135210282 1975877 0 0 0 0 0 0 [rt5,rt2,rt6,rt10,rt5,rt27,rt0,rt104,rt6,rt1,rt0,rt1,rt14,rt0,rt2,rt6,rt5,rt5,rt6,rt66,rt62,rt3,rt267,rt33,rt87] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt25,rt25,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt89,rt89,rt33,rt87],
quote90 11937 131216935897 4788317419 135210282 1975877 0 0 0 0 0 0 [rt0,rt0,rt0,rt0,rt5,rt2,rt0,rt104,rt0,rt1,rt3,rt1,rt0,rt3,rt0,rt2,rt1,rt2,rt2,rt66,rt62,rt3,rt267,rt33,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt25,rt25,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt89,rt89,rt33,rt36],
quote90 11937 133015168663 4307738691 191014177 1360020 0 0 0 0 0 0 [rt0,rt3,rt1,rt0,rt0,rt0,rt1,(175361928,1489739),rt0,rt1,rt3,rt1,rt2,rt3,rt13,rt0,rt1,rt1,rt3,(137411711,1942705),(66845255,4130806),rt3,(199374209,1290735),rt949,rt950] [rt161,rt161,rt161,rt161,rt161,rt161,rt702,rt702,rt703,rt703,rt355,rt122,rt122,rt122,rt355,rt122,rt122,rt122,rt355,rt122,rt122,(118181140,2277862),(118181140,2277862),rt949,rt950],
quote90 11937 131216935897 4907401961 135210282 1975877 0 0 0 0 0 0 [rt26,rt0,rt0,rt1,rt2,rt27,rt2,rt104,rt2,rt2,rt1,rt14,rt0,rt0,rt0,rt5,rt2,rt0,rt1,rt66,rt62,rt0,rt5,rt33,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt25,rt25,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt89,rt89,rt33,rt36],
quote90 11937 134422186302 4042663461 159110168 1660045 0 0 0 0 0 0 [rt1,rt1,rt5,rt2,rt1,rt477,rt0,(152123206,1739884),rt0,rt2,rt5,rt5,rt3,rt0,rt0,rt2,rt1,rt3,rt1,rt478,rt479,rt3,(199891552,1286448),rt261,rt262] [rt50,rt50,rt50,rt50,rt50,rt50,rt180,rt180,rt181,rt181,rt118,rt31,rt31,rt31,rt118,rt31,rt31,rt31,rt118,rt31,rt31,rt669,rt669,rt261,rt262],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt1,rt0,rt10,rt5,rt14,rt2,rt14,rt527,rt10,rt0,rt0,rt6,rt0,rt10,rt2,rt2,rt2,rt1,rt2,rt350,rt62,rt1,rt267,rt33,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt25,rt25,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt89,rt89,rt33,rt36],
quote90 11937 138207492636 3822715285 175152444 1491475 0 0 0 0 0 0 [rt26,rt10,rt2,rt10,rt1,rt2,rt0,rt5,rt0,rt1,rt2,rt1,rt2,rt2,rt26,rt1,rt5,rt26,rt14,rt534,rt535,rt3,(201891407,1269874),rt263,rt329] [rt19,rt19,rt19,rt19,rt19,rt19,rt65,rt65,rt330,rt5,rt131,rt41,rt41,rt41,rt131,rt41,rt41,rt41,rt131,rt41,rt536,rt670,rt670,rt263,rt329],
quote90 11695 147259818639 267034514 202924386 1261313 0 0 0 0 0 0 [rt3,rt3,rt0,rt1,rt1,rt1,rt0,rt528,rt2,rt0,rt1,rt1,rt1,rt1,rt1,rt0,rt2,rt2,rt2,rt480,rt481,rt13,(212028338,1209870),rt264,rt265] [rt18,rt18,rt18,rt18,rt18,rt18,rt63,rt63,rt182,rt182,rt119,rt37,rt37,rt37,rt119,rt37,rt37,rt37,rt119,rt37,rt482,rt671,rt671,rt264,rt265],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt0,rt2,rt5,rt6,rt5,rt2,rt0,rt104,rt6,rt5,rt1,rt0,rt5,rt2,rt0,rt5,rt5,rt0,rt1,rt66,rt62,rt1,rt267,rt33,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt5,rt25,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt89,rt89,rt33,rt36],
quote90 11937 133028721043 4757095700 153204608 1727527 0 0 0 0 0 0 [rt2,rt5,rt2,rt0,rt1,(182607536,1429690),rt3,(147821625,1789037),rt13,rt1,rt1,rt0,rt1,rt3,rt3,rt1,rt0,rt2,rt0,(126913996,2110086),(68885021,4003764),rt3,(200584210,1280707),rt951,rt952] [rt162,rt162,rt162,rt162,rt162,rt162,rt705,rt705,rt706,rt706,rt356,rt132,rt132,rt132,rt356,rt132,rt132,rt132,rt356,rt132,(112962132,2388404),(118898381,2264083),(118898381,2264083),rt951,rt952],
quote90 11937 132945409409 1743860315 152851531 1731561 0 0 0 0 0 0 [rt3,rt1,rt0,rt0,rt297,rt205,rt2,rt43,rt0,rt2,rt2,rt1,rt2,rt0,rt5,rt2,rt0,rt1,rt2,rt707,rt154,(326863648,723626),rt539,rt96,rt97] [rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt64,rt64,rt34,rt56,rt56,rt56,rt34,rt56,rt56,rt56,rt34,rt56,rt155,rt217,rt217,rt96,rt97],
quote90 11937 132945409409 363047405 152851531 1731561 0 0 0 0 0 0 [rt3,(290911059,850033),rt1,rt3,rt297,rt205,rt1,rt43,rt2,rt6,rt3,rt0,rt0,rt1,rt0,rt2,rt0,rt1,rt0,rt707,rt154,rt1,rt539,rt96,rt97] [rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt64,rt64,rt34,rt56,rt56,rt56,rt34,rt56,rt56,rt56,rt34,rt56,rt155,rt217,rt217,rt96,rt97],
quote90 11937 128782812204 3695314751 156523296 1689605 0 0 0 0 0 0 [rt3,rt0,rt1,rt0,rt0,rt530,rt0,rt531,rt5,rt5,rt1,rt2,rt1,rt2,rt2,rt1,rt5,rt3,rt1,(127835420,2092384),(72221451,3814058),rt3,(202563400,1264305),rt953,rt954] [rt38,rt38,rt38,rt38,rt38,rt38,rt207,rt207,rt708,rt708,rt357,rt7,rt7,rt7,rt357,rt7,rt7,rt7,rt357,rt7,(118433427,2273015),(120071566,2241543),(120071566,2241543),rt953,rt954]]
private theorem success : checkAll p_25_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨30206888597650508,48677884308587832,44033880268391344,56262551293527272,38866552310053744,52587238448627992,50794234978692192,58272596431465040⟩,⟨30206887219679132,45279703016502880,39609241555782896,51218205165548384,36005769169949156,48482796861620360,44543259585452736,53556435090065656⟩,⟨16518262555648260,33650581887999192,36290763327641664,43619375366918264,30948288368629432,40581095881885056,39713749218913360,46073752550415600⟩,⟨16518260861966540,31877234859916232,36290761633959944,42860798041100888,29081925776659488,39584014112269856,39713747525231640,45415434722420496⟩,⟨13584102780992680,29771638432268044,34493259770833236,40924938258457176,26330766389461092,37398683025864472,38313139266948336,43780081386220552⟩,⟨13098741579963122,29285018807721948,30311425938259700,38694275858613928,24882279453893348,36531970978350360,35279703584278900,42070898890801872⟩,⟨10931028680819526,26272772605353384,30311424152716208,37134236980269088,23975851678047516,33741576913337492,34897526595195472,40524539578345296⟩,⟨10931028395696650,26272772320230508,27888874433606244,35776553648281748,22888782809822304,33119176269215940,33062030069443884,39351659350778552⟩,⟨5269888533312977,24000072236574772,25466322976916540,34221567298234268,17997359848916818,31422393779795284,30380458787232360,37566878681954736⟩,⟨5269887987436769,21889628456528224,25466322431040332,33235060349956060,17997359303040610,29909713354383476,30380458241356152,36757140683152064⟩,⟨5269887772879629,21889628241971084,25466322216483192,33235060135398920,17997359088483470,29909713139826336,30380458026799012,36757140468594928⟩,⟨4187547916005103,19831944284827084,25466320412655276,32273214589229056,17882273848138386,28434848453451208,30380456222971096,35967644648163704⟩,⟨4187546527607207,19831942896429188,21919856941482352,30043447571494596,16867848316619506,27797594904414488,27825012031561420,34377917295668076⟩,⟨1640197160,12132201598043878,14023929206219364,21401214326014212,11795727242174798,19364364414397776,19996060678883920,25568150860613176⟩,⟨1488017108,5416794118755144,7234522460256666,12651315090994704,7917873871356225,13386677338476468,15152394843595782,20621198310716024⟩]
private theorem credit : claim92 p_25_8_8_0_0 mn introIndices startCap (flat92 59468644280593936) qs92 = true := by decide +kernel
private theorem amount : price p_25_8_8_0_0 lg 59468644280593936 ≤ 106343686207159418 := by decide +kernel
theorem cert : Cert p_25_8_8_0_0 vx1 106343686207159418 := approve _ lg mn tickets _ success 59468644280593936 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_25_8_8_0_0 106343686207159418 ≤ 110271769439430431 := by decide +kernel
end p_25_8_8_0_0_v
namespace p_25_9_0_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx11,
vx0,
![1843486257574,591322378,13813205983,0],
![0,0,16150219192,0],
vx25,
![0,0,4017505011,591030834],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,712683999738,6025957097,0],
![13298880522736,0,129461012387,2233543631],
![0,0,35097437950,0],
![29925221619630,557018935328,0,0],
vx5] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2454321341260,128957824564,18031607304,477074269]
  | some i => match i.val with
    | 1 => ![339162341422,51041092931,8669966993,546762873]
    | 3 => ![805804793801,56824507411,12098327644,288942867]
    | 4 => ![1486498391982,51596681600,19235937869,385046874]
    | 5 => ![2094334871260,131217734240,15954821795,562667710]
    | 7 => vx27
    | 9 => ![2234531311531,131743851120,22785701056,526395938]
    | 10 => vx27
    | 12 => ![2284719660341,132862952961,18180486445,513616784]
    | 13 => ![2094334906201,131217734240,16578821670,562667710]
    | 15 => ![2454535940749,136649559795,20667996710,477036910]
    | 16 => ![3350924657260,145476566401,24618835812,350520520]
    | 17 => vx27
    | 18 => ![2337835057471,132797578491,18146216724,501897976]
    | 23 => ![2454321341260,132578998765,18031607220,477074245]
    | 24 => ![2454321341260,132578998765,18031607220,477074245]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt896,rt532,rt5,rt295,rt249,rt250,rt0,rt676,rt0,rt1,rt2,rt1,rt1,rt2,rt0,rt0,rt2,rt1,rt1,rt924,rt925,rt1,(195109771,1326077),rt127,rt94] [rt17,rt17,rt17,rt17,rt17,rt17,rt268,rt268,rt488,rt488,rt273,rt73,rt73,rt73,rt273,rt73,rt73,rt73,rt273,rt73,rt73,rt962,rt962,rt127,rt94],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt2,rt1,rt0,rt298,rt0,rt299,rt787,rt677,rt3,rt3,rt3,rt0,rt2,rt2,rt0,rt3,rt2,rt0,rt2,rt926,rt927,rt3,(200386858,1282343),rt687,rt688] [rt29,rt29,rt29,rt29,rt29,rt29,rt269,rt269,rt489,rt489,rt274,rt74,rt74,rt74,rt274,rt74,rt74,rt74,rt274,rt74,rt74,rt963,rt963,rt687,rt688],
quote90 11937 51595897299 8113847135 204849302 1250436 204849302 1250436 160421219 1645064 80404011 3407490 [rt13,rt3,rt0,rt0,rt0,rt296,rt1,rt678,rt2,rt0,rt1,rt5,rt3,rt0,rt2,rt1,rt1,rt13,rt3,rt928,(97255268,2797540),rt3,(208084575,1232155),rt964,rt965] [rt90,rt90,rt90,rt90,rt90,rt90,rt331,rt331,rt796,rt796,rt358,rt123,rt123,rt123,rt358,rt123,rt123,rt123,rt358,rt123,rt123,rt966,rt966,rt964,rt965],
quote90 11937 131216935897 4503240457 135210282 1975877 0 0 0 0 0 0 [rt14,rt2,rt6,rt0,rt6,rt27,rt5,rt67,rt6,rt0,rt2,rt2,rt6,rt0,rt5,rt5,rt10,rt2,rt14,rt188,rt142,rt3,rt544,rt127,rt100] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt107,rt2,rt40,rt12,rt12,rt12,rt2,rt12,rt12,rt12,rt2,rt12,rt12,rt146,rt146,rt127,rt100],
quote90 11937 131216935897 4788317419 135210282 1975877 0 0 0 0 0 0 [rt5,rt0,rt2,rt2,rt5,rt27,rt0,rt67,rt1,rt0,rt3,rt1,rt2,rt3,rt2,rt1,rt1,rt2,rt5,rt188,rt142,rt3,rt1,rt99,rt100] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt107,rt107,rt40,rt12,rt12,rt12,rt40,rt12,rt12,rt12,rt40,rt12,rt12,rt146,rt146,rt99,rt100],
quote90 11937 131743046934 4354129019 193099091 1342741 0 0 0 0 0 0 [rt2,rt1,rt5,rt1,rt1,rt1,rt0,(176910704,1476903),rt0,rt3,(302180208,810412),rt3,rt5,rt3,rt1,rt0,rt3,rt0,rt13,(147389301,1793977),(93681974,2906930),rt1,rt1,(143307087,1853872),(143787305,1846636)] [rt278,rt278,rt278,rt278,rt278,rt278,rt955,rt955,rt956,rt956,rt709,rt190,rt190,rt190,rt709,rt190,rt190,rt190,rt709,rt190,rt190,(122087827,2202807),(122087827,2202807),(143307087,1853872),(143787305,1846636)],
quote90 11937 131216935897 4907401961 135210282 1975877 0 0 0 0 0 0 [rt6,rt2,rt0,rt0,rt1,rt27,rt1,rt67,rt5,rt6,rt2,rt6,rt2,rt0,rt2,rt0,rt1,rt0,rt1,rt188,rt142,rt0,rt544,rt99,rt100] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt107,rt107,rt40,rt12,rt12,rt12,rt40,rt12,rt12,rt12,rt40,rt12,rt12,rt146,rt146,rt99,rt100],
quote90 11937 132862156324 4101950560 154071847 1717617 0 0 0 0 0 0 [rt1,rt3,rt0,rt0,rt0,rt932,rt2,(148483453,1781474),rt0,rt0,rt0,rt1,rt3,rt5,rt1,rt0,rt0,rt3,rt2,rt933,rt934,rt3,(206532439,1240925),rt967,rt968] [rt121,rt121,rt121,rt121,rt121,rt121,rt491,rt491,rt1,rt793,rt276,rt75,rt75,rt75,rt276,rt75,rt75,rt75,rt276,rt75,rt75,rt969,rt969,rt967,rt968],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt1,rt0,rt5,rt5,rt14,rt78,rt6,rt351,rt6,rt0,rt0,rt5,rt5,rt6,rt2,rt5,rt1,rt0,rt1,rt935,rt142,rt1,rt1,rt99,rt94] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt2,rt2,rt40,rt12,rt12,rt12,rt40,rt12,rt12,rt12,rt40,rt12,rt12,rt146,rt146,rt99,rt94],
quote90 11937 136648746358 3882783771 175152444 1491475 0 0 0 0 0 0 [rt10,rt10,rt0,rt5,rt1,rt0,rt2,rt2,rt1,rt0,rt3,rt1,rt10,rt1,rt10,rt1,rt5,rt5,rt2,rt936,(97876055,2779533),rt3,(208452830,1230074),rt689,rt690] [rt19,rt19,rt19,rt19,rt19,rt19,rt65,rt65,rt2,rt0,rt2,rt76,rt76,rt76,rt2,rt76,rt76,rt76,rt2,rt76,rt76,rt970,rt970,rt689,rt690],
quote90 11937 145475772442 373327575 202924386 1261313 0 0 0 0 0 0 [rt1,rt3,rt0,rt5,rt1,rt251,rt2,rt789,rt2,rt0,rt2,rt2,rt13,rt0,rt0,rt2,rt0,rt13,rt2,rt937,rt938,rt3,(218589761,1172794),rt691,rt692] [rt18,rt18,rt18,rt18,rt18,rt18,rt63,rt63,rt543,rt543,rt301,rt101,rt101,rt101,rt301,rt101,rt101,rt101,rt301,rt101,rt939,(127770240,2093636),(129571359,2060846),rt691,rt692],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt0,rt2,rt1,rt2,rt6,rt27,rt0,rt67,rt5,rt2,rt2,rt2,rt5,rt5,rt2,rt6,rt5,rt2,rt1,rt188,rt142,rt2,rt544,rt99,rt100] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt2,rt5,rt40,rt12,rt12,rt12,rt40,rt12,rt12,rt12,rt40,rt12,rt12,rt146,rt146,rt99,rt100],
quote90 11937 132796790554 4764795753 153781427 1720935 0 0 0 0 0 0 [rt2,rt0,rt0,rt0,rt0,(183295057,1423992),rt3,(148271912,1783892),rt3,rt1,rt3,rt1,rt2,rt3,rt3,rt1,rt1,rt2,rt0,(136472867,1956852),(95651316,2844065),rt1,(207133101,1237531),(143614621,1849238),(143997700,1843466)] [rt279,rt279,rt279,rt279,rt279,rt279,rt957,rt957,(207094496,1237749),(207094496,1237749),rt710,rt221,rt221,rt221,rt710,rt221,rt221,rt221,rt710,rt221,(119219822,2257907),(122780305,2189503),(122780305,2189503),(143614621,1849238),(143997700,1843466)],
quote90 11937 132578184241 1764100631 152810159 1732034 0 0 0 0 0 0 [rt3,rt1,rt2,rt0,rt272,rt120,rt1,rt43,rt2,rt0,rt0,rt0,rt0,rt2,rt2,rt2,rt1,rt1,rt1,rt711,rt332,rt0,rt971,rt186,rt187] [rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt353,rt353,rt91,rt103,rt103,rt103,rt91,rt103,rt103,rt103,rt91,rt103,rt333,rt337,rt337,rt186,rt187],
quote90 11937 132578184241 386972560 152810159 1732034 0 0 0 0 0 0 [rt3,rt3,rt3,rt3,rt1,rt120,rt1,rt43,rt2,rt2,rt3,rt1,rt0,rt5,rt1,rt1,rt2,rt2,rt0,rt711,rt332,rt1,rt971,rt186,rt187] [rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt353,rt353,rt91,rt103,rt103,rt103,rt91,rt103,rt103,rt103,rt91,rt103,rt333,rt337,rt337,rt186,rt187],
quote90 11937 128957011321 2999620597 152810159 1732034 0 0 0 0 0 0 [rt1,rt1,rt0,rt2,rt2,rt120,rt1,rt43,rt5,rt0,rt3,rt0,rt1,rt2,rt0,rt1,rt0,rt3,rt3,rt711,rt332,(305487035,798785),rt971,rt186,rt187] [rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt353,rt1,rt91,rt12,rt12,rt12,rt91,rt12,rt12,rt12,rt91,rt12,rt333,rt337,rt337,rt186,rt187]]
private theorem success : checkAll p_25_9_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨28499023702800220,46970019413737544,42326015373541056,54554686398676984,37158687415203456,50879373553777704,49086370083841904,56564731536614752⟩,⟨28499022320804908,43571838117628664,37901376656908672,49510340266674160,34297904271074932,46774931962746144,42835394686578512,51848570191191440⟩,⟨14810397650282884,31942716982633816,34582898422276284,41911510461552888,29240423463264056,38873230976519680,38005884313547984,44365887645050224⟩,⟨14810395706406268,30169369704355960,34582896478399668,41152932885540616,27374060621099212,37876148956709584,38005882369671368,43707569566860224⟩,⟨11876237109593152,28063772760868516,32785394099433708,39217072587057648,24622900718061564,35690817354464936,36605273595548808,42072215714821024⟩,⟨11390875658467562,27577152886226600,28603560016764372,36986409937118600,23174413532398020,34824105056855036,33571837662783568,40363032969306544⟩,⟨9223162266533278,24564906191067120,28603557738429948,35426370565982824,22267985263761252,32033710499051232,33189660180909208,38816673164059032⟩,⟨9223162070126862,24564905994660704,26181008108036444,34068687322711948,21180916484252504,31411309943646140,31354163743874064,37643793025208744⟩,⟨3562021761528213,22292205464790008,23758456205131776,32513700526449496,16289493077132054,29714527008010516,28672592015447580,35859011910169976⟩,⟨3562021569134133,20181762038225588,23758456012737696,31527193931653420,16289492884737974,28201846936080836,28672591823053500,35049274264849428⟩,⟨3562021353128321,20181761822219776,23758455796731884,31527193715647608,16289492668732162,28201846720075024,28672591607047688,35049274048843616⟩,⟨2479680961453310,18124077330275292,23758453458103484,30565347634677264,16174406893586594,26726981498899412,28672589268419288,34259777693611912⟩,⟨2479679821445294,18124076190267276,20211990235320440,28337229985532080,15159981610457594,26089728198252572,26117145325399500,32670050589506164⟩,⟨2479679583928298,8841432803674522,13119065832253384,19693932103332696,10087860657335676,17656497829558656,18288194094044800,23860518020637100⟩,⟨2573290220,5236295915594127,6451061682248860,11687355024552764,7175462388677335,12462532736388986,13626521497635974,18913591845347624⟩]
private theorem credit : claim92 p_25_9_0_0_0 mn introIndices startCap (flat92 57760775683111072) qs92 = true := by decide +kernel
private theorem amount : price p_25_9_0_0_0 lg 57760775683111072 ≤ 109056437149273422 := by decide +kernel
theorem cert : Cert p_25_9_0_0_0 vx1 109056437149273422 := approve _ lg mn tickets _ success 57760775683111072 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_25_9_0_0_0 109056437149273422 ≤ 112835533194394491 := by decide +kernel
end p_25_9_0_0_0_v
namespace p_25_9_8_0_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx11,
vx0,
![438325332472,101757685186,29888459542,0],
vx0,
vx0,
![0,0,98014881,686330892],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,55103450906,10663300127,66343369],
![14123827930133,679110299585,125550040493,2188841006],
![0,0,24637288798,0],
![27564707872140,567481063416,0,0],
vx15] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2454321402456,128957894342,18031607080,477074938]
  | some i => match i.val with
    | 1 => ![339162332019,51041109131,8669966977,546762981]
    | 3 => ![805804793801,56824507411,12098327613,292190407]
    | 4 => ![1454303354801,53771267400,19235937777,329658229]
    | 5 => vx4
    | 7 => vx4
    | 9 => ![2231612064726,133179901784,22507974758,527139266]
    | 10 => vx4
    | 12 => ![2277692870346,134597180255,18775008397,515406040]
    | 13 => ![2094334839955,131217734240,16578821648,562667710]
    | 15 => ![2454536048946,138382488934,20667996758,477036910]
    | 16 => ![3350924648526,147434807041,24618835858,347180248]
    | 17 => vx4
    | 18 => ![2339467881425,133139283322,18045935883,501550164]
    | 23 => ![2454321402456,133110637101,18031607221,477074938]
    | 24 => ![2454321402456,133110637101,18031607221,477074938]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt786,rt785,rt942,rt465,rt466,rt467,rt2,(94527216,2877636),rt0,rt0,rt0,rt0,rt3,rt5,rt2,rt2,rt0,rt1,rt1,rt468,rt300,rt3,rt538,rt130,rt87] [rt48,rt48,rt48,rt48,rt48,rt48,rt712,rt712,rt177,rt177,rt71,rt21,rt21,rt21,rt71,rt21,rt21,rt21,rt71,rt21,rt21,rt216,rt216,rt130,rt87],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt2,rt1,rt0,rt469,rt0,rt470,rt1,(115689936,2325724),rt1,rt0,rt3,rt0,rt1,rt1,rt5,rt3,rt0,rt0,rt0,rt471,rt472,rt3,rt914,rt211,rt212] [rt49,rt49,rt49,rt49,rt49,rt49,rt713,rt713,rt178,rt178,rt116,rt30,rt30,rt30,rt116,rt30,rt30,rt30,rt116,rt30,rt30,rt483,rt483,rt211,rt212],
quote90 11937 53770483330 8066898768 215122537 1192386 215122537 1192386 170456489 1530393 93382026 2917325 [rt3,rt3,rt0,rt0,rt5,rt473,rt0,(159749258,1652742),rt1,rt1,rt3,rt1,rt13,rt0,rt0,rt0,rt1,rt13,rt1,rt474,(70048612,3932744),rt1,(201274459,1274987),(135045118,1978366),(139047128,1918062)] [rt718,rt718,rt718,rt718,rt718,rt718,(104029340,2601524),(104029340,2601524),(151662128,1745152),(151662128,1745152),(118119777,2279041),rt35,rt35,rt35,(118119777,2279041),rt35,rt35,rt35,(118119777,2279041),rt35,(114870265,2342879),(119307533,2256222),(119307533,2256222),(135045118,1978366),(139047128,1918062)],
quote90 11937 131216935897 4503240457 135210282 1975877 0 0 0 0 0 0 [rt10,rt0,rt6,rt2,rt5,rt27,rt0,rt67,rt2,rt2,rt0,rt2,rt5,rt0,rt5,rt14,rt10,rt5,rt2,rt66,rt62,rt3,rt267,rt33,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt25,rt25,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt89,rt89,rt33,rt36],
quote90 11937 131216935897 4788317419 135210282 1975877 0 0 0 0 0 0 [rt2,rt0,rt1,rt1,rt1,rt27,rt0,rt67,rt2,rt0,rt1,rt1,rt0,rt3,rt1,rt1,rt3,rt5,rt1,rt66,rt62,rt3,rt267,rt33,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt25,rt25,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt89,rt89,rt33,rt36],
quote90 11937 133179117391 4301759990 190745477 1362247 0 0 0 0 0 0 [rt5,rt1,rt0,rt0,rt0,rt2,rt0,(175196344,1491111),rt2,rt3,rt3,rt1,rt0,rt1,rt3,rt2,rt3,rt1,rt13,(137337108,1943829),(66838901,4131202),rt3,(199370440,1290767),rt958,rt959] [rt163,rt163,rt163,rt163,rt163,rt163,rt714,rt714,rt715,rt715,rt359,rt124,rt124,rt124,rt359,rt124,rt124,rt124,rt359,rt124,rt124,(118178906,2277905),(118178906,2277905),rt958,rt959],
quote90 11937 131216935897 4907401961 135210282 1975877 0 0 0 0 0 0 [rt6,rt0,rt1,rt2,rt0,rt27,rt0,rt67,rt1,rt2,rt1,rt14,rt0,rt1,rt2,rt2,rt0,rt1,rt1,rt66,rt62,rt3,rt2,rt33,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt25,rt25,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt89,rt89,rt33,rt36],
quote90 11937 134596385419 4036043229 159110168 1660045 0 0 0 0 0 0 [rt1,rt3,rt5,rt0,rt5,rt477,rt1,(152153341,1739539),rt0,rt3,rt0,rt1,rt3,rt3,rt0,rt0,rt1,rt3,rt2,rt478,rt479,rt3,(199891552,1286448),rt261,rt262] [rt50,rt50,rt50,rt50,rt50,rt50,rt180,rt180,rt181,rt181,rt118,rt31,rt31,rt31,rt118,rt31,rt31,rt31,rt118,rt31,rt31,rt669,rt669,rt261,rt262],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt0,rt2,rt5,rt5,rt5,rt78,rt5,rt351,rt2,rt1,rt0,rt5,rt0,rt10,rt1,rt6,rt1,rt0,rt1,rt350,rt62,rt1,rt267,rt33,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt25,rt25,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt89,rt89,rt33,rt36],
quote90 11937 138381691753 3816002276 175152444 1491475 0 0 0 0 0 0 [rt5,rt10,rt14,rt5,rt0,rt1,rt0,rt923,rt0,rt2,rt0,rt3,rt2,rt0,rt6,rt0,rt5,rt2,rt6,rt534,rt535,rt3,(201891407,1269874),rt263,rt329] [rt19,rt19,rt19,rt19,rt19,rt19,rt65,rt65,rt330,rt330,rt131,rt41,rt41,rt41,rt131,rt41,rt41,rt41,rt131,rt41,rt536,rt670,rt670,rt263,rt329],
quote90 11472 147434017757 256949531 202924386 1261313 0 0 0 0 0 0 [rt3,rt1,rt0,rt1,rt3,rt251,rt0,rt0,rt0,rt2,rt0,rt2,rt1,rt1,rt2,rt1,rt1,rt2,rt2,rt480,rt481,rt1,(212028338,1209870),rt264,rt265] [rt18,rt18,rt18,rt18,rt18,rt18,rt63,rt63,rt182,rt182,rt119,rt37,rt37,rt37,rt119,rt37,rt37,rt37,rt119,rt37,rt482,rt671,rt671,rt264,rt265],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt0,rt5,rt2,rt6,rt14,rt27,rt1,rt67,rt5,rt0,rt3,rt1,rt2,rt5,rt0,rt5,rt0,rt1,rt1,rt66,rt62,rt2,rt267,rt33,rt36] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt25,rt25,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt7,rt16,rt7,rt7,rt89,rt89,rt33,rt36],
quote90 11937 133138498729 4753451099 152931588 1730646 0 0 0 0 0 0 [rt1,rt0,rt2,rt1,rt0,(182282117,1432387),rt3,(147652894,1790965),rt13,rt1,rt1,rt0,rt2,rt3,rt1,rt1,rt1,rt1,rt2,(126838193,2111542),(68895020,4003142),rt1,(200590142,1280658),rt960,rt961] [rt164,rt164,rt164,rt164,rt164,rt164,rt716,rt716,rt717,rt717,rt360,rt133,rt133,rt133,rt360,rt133,rt133,rt133,rt360,rt133,(112978529,2388013),(118901897,2264015),(118901897,2264015),rt960,rt961],
quote90 11937 133109846477 1734797052 152810159 1732034 0 0 0 0 0 0 [rt1,rt3,rt1,rt1,rt272,rt120,rt2,rt43,rt0,rt0,rt0,rt0,rt2,rt3,rt1,rt2,rt0,rt5,rt1,rt302,rt154,rt3,rt539,rt96,rt97] [rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt64,rt64,rt34,rt42,rt42,rt42,rt34,rt42,rt42,rt42,rt34,rt42,rt155,rt217,rt217,rt96,rt97],
quote90 11937 133109846477 352334135 152810159 1732034 0 0 0 0 0 0 [rt3,rt3,rt1,rt3,rt272,rt120,rt1,rt43,rt0,rt2,rt3,rt2,rt2,rt1,rt2,rt0,rt0,rt2,rt1,rt302,rt154,rt3,rt539,rt96,rt97] [rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt64,rt64,rt34,rt42,rt42,rt42,rt34,rt42,rt42,rt42,rt34,rt42,rt155,rt217,rt217,rt96,rt97],
quote90 11937 128957011321 2999620597 152810159 1732034 0 0 0 0 0 0 [rt0,rt3,rt2,rt0,rt0,rt120,rt0,rt43,rt1,rt1,rt3,rt1,rt13,rt2,rt1,rt0,rt2,rt1,rt0,rt302,rt154,rt3,rt539,rt96,rt97] [rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt64,rt64,rt34,rt7,rt7,rt7,rt34,rt7,rt7,rt7,rt34,rt7,rt155,rt217,rt217,rt96,rt97]]
private theorem success : checkAll p_25_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨28499026693290872,46970022404228200,42326018364031712,54554689389167632,37158690405694112,50879376544268368,49086373074332552,56564734527105408⟩,⟨28499025321690736,43571841118514488,37901379657794504,49510343267559992,34297907271960760,46774934963631968,42835397687464336,51848573192077272⟩,⟨14810400477952118,31942719810303056,34582901249945512,41911513289222120,28761931855023632,38928480715575744,38005887141217224,44365890472719464⟩,⟨14810398789312686,30169372787262384,34582899561306080,41152935968447040,27374063704005636,37876152039616008,38005885452577792,43707572649766640⟩,⟨11876240713697706,28063776364973076,32785397703538256,39217076191162208,24622904322166116,35690820958569492,36605277199653360,42072219318925584⟩,⟨11390880430192676,27577157657951732,28603564788489456,36986414708843688,23174418304123112,34824109828580116,33571842434508660,40363037741031632⟩,⟨9223167536552520,24564911461086364,28603563008449188,35426375836002072,22267990533780500,32033715769070476,33189665450928456,38816678434078272⟩,⟨9223167251394332,24564911175928176,26181013289303920,34068692503979420,21180921665519980,31411315124913612,31354168925141548,37643798206476224⟩,⟨3562027396867587,22292211100129384,23758461840471152,32513706161788872,16289498712471428,29714532643349888,28672597650786960,35859017545509352⟩,⟨3562026850991319,20181767320082772,23758461294594884,31527199213510604,16289498166595160,28201852217938024,28672597104910692,35049279546706616⟩,⟨3562026636330111,20181767105421564,23758461079933676,31527198998849396,16289497951933952,28201852003276816,28672596890249484,35049279332045408⟩,⟨2479686784887852,18124083153709832,23758459281538028,30565353458111804,16174412717021136,26726987322333956,28672595091853836,34259783517046456⟩,⟨2479684728116584,18124081096938564,20211995141991732,28337234892203336,15159986517128884,26089733104923864,26117150232070792,32670055496177456⟩,⟨2479684371147696,9865769264001436,11246006988647822,19693936890552088,10087865444555076,17656502616778054,18288198881264196,23860522807856496⟩,⟨7334779084,5236300677082991,6451066443737724,11687359786041628,7175467150166199,12462537497877850,13626526259124838,18913596606836488⟩]
private theorem credit : claim92 p_25_9_8_0_0 mn introIndices startCap (flat92 57760782696135296) qs92 = true := by decide +kernel
private theorem amount : price p_25_9_8_0_0 lg 57760782696135296 ≤ 104618464614786434 := by decide +kernel
theorem cert : Cert p_25_9_8_0_0 vx1 104618464614786434 := approve _ lg mn tickets _ success 57760782696135296 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_25_9_8_0_0 104618464614786434 ≤ 108397560659907503 := by decide +kernel
end p_25_9_8_0_0_v
namespace p_25_9_9_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![836164218609,34199834857,5873841432,90210435],
vx0,
![461163404620,8748554048,3657457765,0],
![0,0,26329016658,0],
vx0,
![0,92055787695,0,646141312],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,55392834810,13288990872,101477360],
![14111193607151,679004904725,139977242935,2190042910],
![0,0,7659361244,0],
![27564707872140,569556998947,0,0],
vx15] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2454321341259,131217826641,18031607087,528505740]
  | some i => match i.val with
    | 1 => ![339162331168,51041102285,8669967157,546762917]
    | 3 => ![805804793800,56824507411,12098327641,288942867]
    | 4 => ![1471964133800,52578385776,19235937805,354778694]
    | 5 => vx28
    | 7 => vx28
    | 9 => ![2225991135690,135969373731,21924397580,536133079]
    | 10 => ![2094334906200,131217741005,15954821624,562667755]
    | 12 => ![2274179824259,137451480390,19072241410,526420689]
    | 13 => ![2094334906200,131217741005,16578821648,562667755]
    | 15 => ![2454481962084,143311147052,23933813680,490081389]
    | 16 => ![3634028105880,154482121527,26698760401,327430683]
    | 17 => vx28
    | 18 => ![2347224467335,134446535476,17569503233,511698734]
    | 23 => ![2486177280300,135838563788,18265647849,483693059]
    | 24 => ![2454321341259,135370561676,18031607221,490114254]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt896,rt5,rt0,rt5,rt249,rt250,rt0,rt676,rt0,rt2,rt1,rt0,rt1,rt2,rt2,rt1,rt5,rt1,rt5,(106411545,2544689),(49030873,5680394),rt3,rt538,rt130,rt87] [rt17,rt17,rt17,rt17,rt17,rt17,rt268,rt268,(106156658,2550770),(106156658,2550770),(82678523,3314668),rt493,rt493,rt493,(82678523,3314668),rt493,rt493,rt493,(82678523,3314668),rt493,rt493,rt216,rt216,rt130,rt87],
quote90 11937 56823724961 8131019139 237222049 1067510 183307941 1423886 155106701 1705792 107064792 2529103 [rt5,rt1,rt0,rt298,rt2,rt299,rt787,rt677,rt2,rt1,rt3,rt0,rt2,rt0,rt1,rt1,rt0,rt1,rt0,(114478275,2352231),(57926752,4785897),rt1,rt914,rt211,rt212] [rt29,rt29,rt29,rt29,rt29,rt29,rt269,rt269,(125417111,2138844),(125417111,2138844),(97679238,2785242),rt494,rt494,rt494,(97679238,2785242),rt494,rt494,rt494,(97679238,2785242),rt494,rt494,rt483,rt483,rt211,rt212],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt1,rt3,rt0,rt0,rt2,rt296,rt1,rt678,rt1,rt0,(287581906,861738),rt0,rt3,rt0,rt5,rt1,rt5,rt3,rt2,(131272652,2035211),(70626147,3901198),rt3,(201474179,1273332),rt327,rt328] [rt84,rt84,rt84,rt84,rt84,rt84,rt313,rt313,(152912548,1730864),(152912548,1730864),(119093648,2260331),rt545,rt545,rt545,(119093648,2260331),rt545,rt545,rt545,(119093648,2260331),rt545,(115817344,2323276),rt915,rt915,rt327,rt328],
quote90 11937 131216935897 4503240457 135210282 1975877 0 0 0 0 0 0 [rt14,rt1,rt2,rt10,rt5,rt27,rt3,rt67,rt6,rt0,rt0,rt1,rt5,rt0,rt6,rt10,rt26,rt6,rt6,rt66,rt797,rt1,rt972,rt338,rt87] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt361,rt361,rt202,rt7,rt7,rt7,rt202,rt7,rt7,rt7,rt202,rt7,rt798,rt339,rt339,rt338,rt87],
quote90 11937 131216935897 4788317419 135210282 1975877 0 0 0 0 0 0 [rt2,rt0,rt0,rt1,rt0,rt27,rt0,rt67,rt2,rt5,rt3,rt3,rt1,rt3,rt2,rt0,rt3,rt0,rt0,rt66,rt797,rt3,rt972,rt338,rt719] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt361,rt361,rt202,rt7,rt7,rt7,rt202,rt7,rt7,rt7,rt202,rt7,rt798,rt339,rt339,rt338,rt719],
quote90 11937 135968576065 4200037098 185799909 1403233 0 0 0 0 0 0 [rt1,rt3,rt0,rt1,rt0,rt0,rt0,(171594016,1520966),rt1,rt3,rt3,rt3,rt0,rt0,rt3,rt0,rt3,rt5,rt3,(135963985,1964520),(67167123,4110759),rt1,(199422267,1290337),(134557530,1985713),(138713552,1923089)] [rt720,rt720,rt720,rt720,rt720,rt720,(98436262,2763283),(98436262,2763283),(145423421,1821982),(145423421,1821982),(113260854,2381277),rt495,rt495,rt495,(113260854,2381277),rt495,rt495,rt495,(113260854,2381277),rt495,rt495,(118209627,2277315),(118209627,2277315),(134557530,1985713),(138713552,1923089)],
quote90 11937 131216935897 4907401961 135210282 1975877 0 0 0 0 0 0 [rt6,rt0,rt0,rt2,rt0,rt2,rt0,rt67,rt5,rt6,rt1,rt14,rt2,rt5,rt2,rt1,rt5,rt1,rt2,rt66,rt797,rt1,rt2,rt338,rt719] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt361,rt361,rt202,rt7,rt7,rt7,rt202,rt7,rt7,rt7,rt202,rt7,rt798,rt339,rt339,rt338,rt719],
quote90 11937 137450671084 3927569469 161629094 1631262 0 0 0 0 0 0 [rt1,rt3,rt0,rt1,rt5,(192648841,1346472),rt5,(153988114,1718574),rt2,rt2,rt0,rt2,rt1,rt1,rt1,rt1,rt0,rt13,rt0,(129253029,2065643),(68085773,4053543),rt1,(199967215,1285821),(134700987,1983551),(138811696,1921610)] [rt721,rt721,rt721,rt721,rt721,rt721,(99985339,2718350),(99985339,2718350),(147412388,1793713),(147412388,1793713),(114809931,2344319),rt496,rt496,rt496,(114809931,2344319),rt496,rt496,rt496,(114809931,2344319),rt496,rt496,(118532651,2271109),(118532651,2271109),(134700987,1983551),(138811696,1921610)],
quote90 11937 131216935897 5019712551 140498418 1896194 0 0 0 0 0 0 [rt0,rt1,rt0,rt6,rt10,rt2,rt5,rt351,rt6,rt2,rt0,rt14,rt1,rt10,rt1,rt10,rt2,rt5,rt2,rt350,rt797,rt1,rt972,rt338,rt87] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt361,rt361,rt202,rt7,rt7,rt7,rt202,rt7,rt7,rt7,rt202,rt7,rt798,rt339,rt339,rt338,rt87],
quote90 11937 143310347243 3626069584 202828859 1262105 0 0 0 0 0 0 [rt5,rt5,rt14,rt26,rt2,rt0,rt5,(183997819,1418168),rt0,rt0,rt0,rt0,rt14,rt5,rt2,rt0,rt6,rt6,rt5,(140692023,1893277),(71522981,3852210),rt1,(202006187,1268923),(135237744,1975463),(139178910,1916077)] [rt722,rt722,rt722,rt722,rt722,rt722,(105781346,2559724),(105781346,2559724),(154854281,1708676),rt5,(120605938,2231277),rt497,rt497,rt497,(120605938,2231277),rt497,rt497,rt497,(120605938,2231277),rt497,rt497,(119741272,2247889),(119741272,2247889),(135237744,1975463),(139178910,1916077)],
quote90 2454 154481336063 11760997 226260609 1129449 0 0 0 0 0 0 [rt1,rt13,rt1,rt5,rt13,rt3,rt0,(201065390,1276720),rt5,rt1,rt0,rt0,rt13,rt1,rt1,rt1,rt1,rt0,rt2,(147197780,1796165),(94009370,2895583),rt3,rt1,(138749239,1922551),(141581244,1879878)] [rt723,rt723,rt723,rt723,rt723,rt723,(143699117,1847965),(143699117,1847965),rt1,rt1,(158523709,1666746),rt546,rt546,rt546,(158523709,1666746),rt546,rt546,rt546,(158523709,1666746),rt546,(154162672,1716579),(127648137,2095982),(127648137,2095982),(138749239,1922551),(141581244,1879878)],
quote90 11937 131216935897 4849646728 135210282 1975877 0 0 0 0 0 0 [rt2,rt5,rt0,rt6,rt5,rt27,rt2,rt67,rt2,rt1,rt2,rt0,rt5,rt1,rt2,rt5,rt0,rt2,rt5,rt66,rt797,rt1,rt972,rt338,rt719] [rt4,rt4,rt4,rt4,rt4,rt4,rt11,rt11,rt5,rt361,rt202,rt7,rt7,rt7,rt202,rt7,rt7,rt7,rt202,rt7,rt798,rt339,rt339,rt338,rt719],
quote90 11937 134445727007 4710051338 148894024 1776783 0 0 0 0 0 0 [rt5,rt0,rt0,rt0,rt0,(177469667,1472271),rt3,(144711952,1832703),rt3,rt3,rt3,rt2,rt2,rt13,rt1,rt1,rt1,rt0,rt2,(125717175,2133080),(69478268,3966816),rt3,(200793251,1278975),(134918440,1980275),(138960463,1919368)] [rt724,rt724,rt724,rt724,rt724,rt724,(102333440,2650240),(102333440,2650240),(150427276,1759263),(150427276,1759263),(117158032,2297518),rt547,rt547,rt547,(117158032,2297518),rt547,rt547,rt547,(117158032,2297518),rt547,(113934977,2365193),(119022292,2261702),(119022292,2261702),(134918440,1980275),(138960463,1919368)],
quote90 11937 135837769675 1584442353 154793555 1709370 0 0 0 0 0 0 [rt3,rt1,rt1,rt1,(250214310,994096),(184501432,1413995),rt5,(149009141,1775467),rt2,rt1,rt0,rt0,rt0,rt2,rt1,rt0,rt2,rt0,rt1,(127355162,2101610),(72127206,3819206),(327633716,720919),(202364616,1265952),(135332101,1974042),(139243462,1915104)] [rt725,rt725,rt725,rt725,rt725,rt725,(106800222,2535415),(106800222,2535415),(156162486,1693728),(156162486,1693728),(121624814,2211702),rt548,rt548,rt548,(121624814,2211702),rt548,rt548,rt548,(121624814,2211702),rt548,(118278877,2275985),(119953735,2243807),(119953735,2243807),(135332101,1974042),(139243462,1915104)],
quote90 9997 135369771053 213133715 152810159 1732034 0 0 0 0 0 0 [rt3,rt3,rt3,rt3,rt272,rt120,rt3,rt43,rt1,rt0,rt3,rt2,rt1,rt0,rt0,rt1,rt5,rt0,rt5,rt302,(71519919,3852377),rt3,(202004370,1268938),rt973,rt974] [rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt975,rt975,rt726,rt42,rt42,rt42,rt726,rt42,rt42,rt42,rt726,rt42,(117283008,2295117),rt976,rt976,rt973,rt974],
quote90 11937 131216935897 1766432565 152810159 1732034 0 0 0 0 0 0 [rt0,rt2,rt2,rt2,rt2,rt120,rt2,rt43,rt0,rt2,rt3,rt1,rt13,rt0,rt3,rt2,rt2,rt1,rt2,rt302,(71519919,3852377),rt1,(202004370,1268938),rt973,rt974] [rt8,rt8,rt8,rt8,rt8,rt8,rt20,rt20,rt975,rt975,rt726,rt7,rt7,rt7,rt726,rt7,rt7,rt7,rt726,rt7,(117283008,2295117),rt976,rt976,rt973,rt974]]
private theorem success : checkAll p_25_9_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨26938721452710480,45409717163647808,40765713123451312,52994384148587232,35598385165113716,49319071303687968,47526067833752160,55004429286525008⟩,⟨26938720071726868,42011535868550624,36341074407830640,47950038017596120,32737602021996892,45214629713668104,41275092437500472,50288267942113400⟩,⟨13250095319044444,30382414651395368,33022596091037844,40351208130314456,27464107565849384,37337869546268320,36445581982309552,42805585313811792⟩,⟨13250092620595740,28609066618545432,33022593392589140,39592629799730104,25813757535288684,36315845870899064,36445579283860848,42147266481049704⟩,⟨10315933459339774,26503469110615120,31225090449180300,37656768936804256,23062597067808168,34130513704211524,35044969945295400,40511912064567624⟩,⟨9830571961724910,26016849189483724,27043256320021488,35426106240375724,21614109835655148,33263801360112136,32011533966040680,38802729272563648⟩,⟨7662858010066836,23004601934600692,27043253481963524,33866066309516412,20707681007294820,30473406242584804,31629355924442780,37256368907592592⟩,⟨7662857625529496,23004601550063352,24620703663439100,32508382878114608,19620612039655148,29851005499048788,29793859299276704,36083488580611400⟩,⟨2001716608429137,20731900311690928,21782979655392828,30760752864741724,14729187924032980,28154221854911436,27112286862348484,34298706757070892⟩,⟨2001715145419005,18621455614510456,21782978192382696,29749171321804956,14729186461022848,26641540512365704,27112285399338344,33488967841134292⟩,⟨2001714912239637,18621455381331088,21782977959203328,29749171088625588,14729186227843480,26641540279186336,27112285166158976,33488967607954924⟩,⟨919373953854309,16563770322676286,21782975053864612,28762877605358404,14614099885987580,25166674491300408,27112282260820260,32699470686012904⟩,⟨919370493080553,16563766861902530,18305704743089140,26729689597470960,13599672282092844,24529418869887828,24531208133044620,31094792926467356⟩,⟨919370080850051,8064548463647488,10231725953614666,18031896580151348,8527551154257427,16096188326480408,16635624280602124,22252562639279224⟩,⟨5197729524,5146180559068956,5619481992433974,10765657353773406,6498702737916552,11695655104663726,12118179532621000,17315131899368176⟩]
private theorem credit : claim92 p_25_9_9_0_0 mn introIndices startCap (flat92 56200475741510224) qs92 = true := by decide +kernel
private theorem amount : price p_25_9_9_0_0 lg 56200475741510224 ≤ 102964176847761408 := by decide +kernel
theorem cert : Cert p_25_9_9_0_0 vx1 102964176847761408 := approve _ lg mn tickets _ success 56200475741510224 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_25_9_9_0_0 102964176847761408 ≤ 106561461633027109 := by decide +kernel
end p_25_9_9_0_0_v
namespace p_26_0_0_0_0_v
private def lg : Ledger := ⟨vx1,![597245532740,84294032014,253951401,441017534],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![506676120405,88854139232,36227084572,374072240],
vx0,
![2928503529397,0,0,0],
![254315929979,0,0,0],
![0,110955457930,0,414032599],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,2908202461,135703239622,0],
![12613594104457,688950450495,0,2209082979],
![0,1697717202,38949546780,0],
![29938890983030,545592947762,0,0],
vx5] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1964482579602,114551655440,18721395836,458201583]
  | some i => match i.val with
    | 1 => ![339162330871,51041099034,8669967140,546762948]
    | 3 => ![767455472250,58268899848,12751569895,270204070]
    | 4 => ![649613274801,55817115410,11628541669,297596490]
    | 5 => vx29
    | 7 => vx29
    | 9 => ![1697215452192,114568034262,16380489181,534799318]
    | 10 => vx29
    | 12 => ![1729939804392,114922081796,16700079504,523991158]
    | 13 => ![1614577599855,113673927485,16578821766,562667710]
    | 15 => ![1832261013582,116029196087,20398881566,493615458]
    | 16 => ![2515504795897,124660548065,23972598726,357315423]
    | 17 => ![1614577598482,113673927485,15954821701,562667710]
    | 18 => ![1750729410722,115147051864,17190218616,517124630]
    | 23 => ![1843037428819,115879232727,17564033042,490636450]
    | 24 => ![1683267561674,114192390597,16041438191,539405958]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,(143934115,1844424),rt5,(135210831,1975869),(122245414,2199779),(90140528,3029666),rt0,rt833,rt0,rt0,rt0,rt1,rt2,rt1,rt3,rt2,rt0,rt0,rt0,(106237608,2548838),(88186354,3097392),rt3,rt921,rt127,rt94] [rt39,rt39,rt39,rt39,rt39,rt39,rt308,rt308,rt1,rt1,rt727,rt222,rt222,rt222,rt727,rt222,rt222,rt222,rt727,rt222,(91823879,2971326),rt487,rt487,rt127,rt94],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt2,(209766414,1222651),rt0,(197053295,1309970),(178157778,1466568),(131368837,2033761),rt3,rt774,rt0,rt1,rt0,rt1,rt0,rt0,rt0,rt1,rt2,rt5,rt0,(115841378,2322814),(96351161,2823765),rt3,(199798600,1287218),rt309,rt310] [rt280,rt280,rt280,rt280,rt280,rt280,rt311,rt311,rt1,rt1,rt728,rt223,rt223,rt223,rt728,rt223,rt223,rt223,rt728,rt223,(100325469,2708484),(118169773,2278081),(118432702,2273029),rt309,rt310],
quote90 11937 55816333041 8022729763 176189969 1482876 176189969 1482876 134217601 1990835 102907393 2633591 [rt1,rt0,rt1,rt2,rt518,rt519,rt2,(213585242,1201073),rt0,rt0,(247987475,1006679),rt2,rt3,rt0,rt1,rt1,rt0,rt3,rt1,(113198959,2382753),(94104664,2892281),(290383510,851888),(198465965,1298263),rt977,rt978] [rt28,rt28,rt28,rt28,rt28,rt28,rt979,rt979,rt3,rt1,rt729,rt224,rt224,rt224,rt729,rt224,rt224,rt224,rt729,rt224,(97986309,2776335),(117452183,2291867),(117642769,2288206),rt977,rt978],
quote90 11937 113673112260 5126234290 131978186 2024579 0 0 0 0 0 0 [rt6,rt10,rt26,rt5,rt5,rt196,rt0,rt6,rt6,rt0,rt10,rt0,rt5,rt0,rt6,rt6,rt5,rt5,rt5,rt730,rt340,rt3,rt498,rt147,rt165] [rt4,rt4,rt4,rt4,rt4,rt4,rt148,rt148,rt2,rt0,rt167,rt24,rt24,rt24,rt0,rt24,rt24,rt24,rt5,rt24,rt24,rt731,rt281,rt147,rt165],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt0,rt0,rt1,rt1,rt0,rt2,rt1,rt0,rt2,rt0,rt3,rt0,rt0,rt1,rt0,rt0,rt1,rt1,rt0,rt730,rt340,rt3,rt498,rt147,rt165] [rt4,rt4,rt4,rt4,rt4,rt4,rt148,rt148,rt3,rt3,rt167,rt24,rt24,rt24,rt167,rt24,rt24,rt24,rt167,rt24,rt24,rt731,rt281,rt147,rt165],
quote90 11937 114567228002 4980477779 138817633 1921520 0 0 0 0 0 0 [rt2,rt0,rt1,rt2,rt5,(165459424,1587493),rt0,rt0,rt0,rt1,rt3,rt3,rt2,rt13,rt3,rt1,rt3,rt0,rt1,(123782480,2170249),(102690082,2639895),rt3,rt1,rt980,rt981] [rt282,rt282,rt282,rt282,rt282,rt282,rt982,rt982,rt1,rt3,rt732,rt191,rt191,rt191,rt732,rt191,rt191,rt191,rt732,rt191,rt191,(120326302,2236649),(120661650,2230207),rt980,rt981],
quote90 11937 113673112260 5478213892 131978186 2024579 0 0 0 0 0 0 [rt5,rt0,rt5,rt2,rt0,rt6,rt1,rt0,rt0,rt6,rt2,rt2,rt0,rt2,rt2,rt0,rt0,rt0,rt2,rt730,rt340,rt1,rt498,rt147,rt165] [rt4,rt4,rt4,rt4,rt4,rt4,rt148,rt148,rt0,rt1,rt167,rt24,rt24,rt24,rt167,rt24,rt24,rt24,rt167,rt24,rt24,rt731,rt281,rt147,rt165],
quote90 11937 114921294213 4783771862 141526027 1880710 0 0 0 0 0 0 [rt2,rt0,rt2,rt0,rt2,(168687610,1550606),rt1,rt3,rt2,rt1,rt1,rt2,rt1,rt1,rt0,rt0,rt0,rt3,rt2,(124534457,2155802),(103313924,2621799),(297994231,825129),(203928951,1255637),rt983,rt984] [rt283,rt283,rt283,rt283,rt283,rt283,rt985,rt985,rt2,rt2,rt733,rt192,rt192,rt192,rt733,rt192,rt192,rt192,rt733,rt192,rt192,(120530513,2232726),(120881011,2225992),rt983,rt984],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt1,rt5,rt5,rt6,rt6,rt78,rt5,rt26,rt2,rt2,rt0,rt6,rt2,rt5,rt0,rt26,rt2,rt0,rt0,(124249145,2161283),rt340,rt0,rt0,rt147,rt165] [rt4,rt4,rt4,rt4,rt4,rt4,rt148,rt148,rt2,rt0,rt167,rt24,rt24,rt24,rt5,rt24,rt24,rt24,rt2,rt24,rt24,rt281,rt281,rt147,rt165],
quote90 11937 116028378852 4677418719 172871807 1510376 0 0 0 0 0 0 [rt6,rt6,rt6,rt5,rt2,rt0,rt2,rt6,rt0,rt2,rt6,rt0,rt6,rt2,rt5,rt0,rt5,rt10,rt0,(133237521,2005603),(105264535,2572054),rt3,(205086065,1249098),rt986,rt987] [rt284,rt284,rt284,rt284,rt284,rt284,rt988,rt988,rt1,rt1,rt2,rt193,rt193,rt193,rt0,rt193,rt193,rt193,rt0,rt193,rt193,rt989,rt989,rt986,rt987],
quote90 11937 124659738736 1614906897 202924386 1261313 0 0 0 0 0 0 [rt3,rt0,rt0,rt1,rt1,(242147400,1039679),rt2,rt3,rt2,rt1,rt0,rt2,rt3,rt2,rt0,rt2,rt0,rt3,rt2,(141646267,1878898),(118289620,2275778),rt1,(212812620,1205438),rt990,rt991] [rt285,rt285,rt285,rt285,rt285,rt285,rt992,rt992,rt3,rt3,rt734,rt225,rt225,rt225,rt734,rt225,rt225,rt225,rt734,rt225,(123168850,2182038),(125177490,2143448),(126146898,2124824),rt990,rt991],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt0,rt10,rt1,rt6,rt5,rt2,rt2,rt1,rt2,rt2,rt2,rt0,rt1,rt1,rt2,rt5,rt2,rt0,rt1,(122780909,2189491),rt340,rt2,rt498,rt147,rt165] [rt4,rt4,rt4,rt4,rt4,rt4,rt148,rt148,rt0,rt2,rt2,rt24,rt24,rt24,rt2,rt24,rt24,rt24,rt2,rt24,rt24,(120054310,2241875),rt281,rt147,rt165],
quote90 11937 115146232311 5350791342 145679745 1818120 0 0 0 0 0 0 [rt0,rt2,rt5,(260457798,957105),rt1,rt2,rt3,rt0,rt3,rt13,rt5,rt0,rt0,rt3,rt3,rt3,rt0,rt5,rt0,(125687725,2133645),(103710250,2610303),(298768542,822407),(204164054,1254308),rt993,rt994] [rt286,rt286,rt286,rt286,rt286,rt286,rt995,rt995,rt3,(291263781,848793),rt735,rt194,rt194,rt194,rt735,rt194,rt194,rt194,rt735,rt194,rt194,(120843701,2226709),(121020371,2223315),rt993,rt994],
quote90 11937 115878446600 2684538576 148847667 1777313 0 0 0 0 0 0 [rt1,rt1,rt3,rt0,rt0,(177414413,1472729),rt0,rt3,rt5,rt2,rt0,rt0,rt2,rt2,rt3,rt0,rt5,rt3,rt2,(126567289,2116747),(105469974,2567153),rt3,(205207932,1248410),rt996,rt997] [rt287,rt287,rt287,rt287,rt287,rt287,rt998,rt998,rt1,rt3,rt736,rt226,rt226,rt226,rt736,rt226,rt226,rt226,rt736,rt226,(109820416,2463359),(121082560,2222120),(121639140,2211427),rt996,rt997],
quote90 11937 114191601395 1584880209 135944316 1964816 0 0 0 0 0 0 [rt3,rt3,rt1,rt1,rt1,(162034662,1626627),rt2,rt0,rt0,rt1,rt1,rt1,rt1,rt1,rt0,rt5,rt2,rt0,rt2,(122984712,2185576),(102424185,2647608),rt3,(203401153,1258619),rt999,rt1000] [rt83,rt83,rt83,rt83,rt83,rt83,rt1001,rt1001,rt1,rt3,rt737,rt227,rt227,rt227,rt737,rt227,rt227,rt227,rt737,rt227,(106648995,2539023),(120109656,2240812),(120568153,2232003),rt999,rt1000],
quote90 11937 114550772757 5167797427 158655825 1665237 0 0 0 0 0 0 [rt3,rt0,rt0,rt0,rt2,(189104945,1375843),rt2,rt3,rt1,rt1,rt1,rt0,rt3,rt0,rt1,rt0,rt2,rt3,rt13,(129290495,2065078),(107785153,2511917),rt3,(206581310,1240649),(143510056,1850814),(143926163,1844544)] [rt44,rt44,rt44,rt44,rt44,rt44,(79438040,3453340),(79438040,3453340),rt1,(297396672,827230),(181753183,1436771),rt549,rt549,rt549,(181753183,1436771),rt549,rt549,rt549,(181753183,1436771),rt549,(112231093,2405845),(121822089,2207912),(122453224,2195787),(143510056,1850814),(143926163,1844544)]]
private theorem success : checkAll p_26_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨26562464871185848,45033460582123168,40389456541926688,52618127567062608,35222128583589080,48942814722163328,47149811252227520,54628172705000368⟩,⟨26562464396346520,41635280193170272,35964818732450288,47573782342215776,32361346346616536,44838374038287744,40898836762120112,49912012266733040⟩,⟨17375367287434702,32982907191331548,32646340471718804,39974952510995408,30212599941850540,37991180752082608,36069326362990512,42429329694492760⟩,⟨17375364350226414,31367386965825160,32646337534510516,39216373941651464,27739687423834072,37186026467850296,36069323425782224,41771010622971080⟩,⟨14824151570682406,29569759642036428,31258064130941916,37581281434340896,25753594051971432,35331693670323032,34867209591477772,40279059244269384⟩,⟨13323935808177928,29569759405386192,27971281382239784,35978976839229772,24511611715174720,34676928203185684,32467985694120992,38913380318557136⟩,⟨12465511386206508,26546430398422516,27971278291348500,34488752396477124,23398498389781896,32305270082207168,32122082271546540,37465809838799248⟩,⟨12465510826704600,26546429838920608,26033056868703844,33495961587218392,22487415579982036,31825366215723204,30615085655314032,36543676791181248⟩,⟨7259220040277656,25161411211582224,24094832462500036,32317860128683684,18471138251306248,30485039946141412,28355257485962328,35108168731664048⟩,⟨7259219640645168,23144262510957672,24094832062867548,31391321400467128,18471137851673760,29131360482302144,28355257086329840,34347276924065168⟩,⟨7259219519157656,23144262389470160,24094831941380036,31391321278979616,18471137730186248,29131360360814632,28355256964842328,34347276802577656⟩,⟨6675029250015079,21177539650614048,24094828795991188,30487943263221296,18400831490734368,27811520127824172,28355253819453480,33605404534421576⟩,⟨6675028299828211,21177538700427180,21191527921474968,28936208377599884,17532252596790514,27320113216362480,26288430291541436,32365419308651048⟩,⟨6675028162884151,15239916551643688,14063539626497948,21555193974742024,13189362741061532,20083625229152804,19825546620367084,24972996597370244⟩,⟨8293086188,5447731345702591,7358208376179389,12805931428795792,8094721875099754,13595164377804604,15452921958192954,20953364460897804⟩]
private theorem credit : claim92 p_26_0_0_0_0 mn introIndices startCap (flat92 55824218583837376) qs92 = true := by decide +kernel
private theorem amount : price p_26_0_0_0_0 lg 55824218583837376 ≤ 103623522092480357 := by decide +kernel
theorem cert : Cert p_26_0_0_0_0 vx1 103623522092480357 := approve _ lg mn tickets _ success 55824218583837376 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_26_0_0_0_0 103623522092480357 ≤ 107838602817594574 := by decide +kernel
end p_26_0_0_0_0_v
namespace p_26_24_24_0_0_v
private def lg : Ledger := ⟨vx1,![694534653822,77586748652,1181109745,345725720],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![409386999323,95561422595,23057901220,465960022],
vx0,
![1116245228560,0,6455502245,0],
![0,45382573981,0,0],
vx0,
![0,0,0,536865744],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,83275991613,9299734178,0],
![6385792909612,482244690450,103008623971,2675256400],
![0,10241084593,47495618477,0],
![33804119729130,722253151851,0,0],
vx9] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1964482464450,114551647305,18721395823,458202740]
  | some i => match i.val with
    | 1 => ![339162329772,51041109131,8669967027,546762869]
    | 3 => ![767455443631,58268899848,12751569678,289861945]
    | 4 => ![595596400802,54817640343,11113764178,371990015]
    | 5 => ![1614577740875,113673920819,15386827296,562668055]
    | 7 => ![1614577740875,113673920819,15573434423,562668055]
    | 9 => ![1671672699485,120658672043,19663630967,543235628]
    | 10 => ![1614577740875,113673920819,15386827296,562668055]
    | 12 => ![1691322506969,121161874489,19965861782,536745570]
    | 13 => ![1614577740875,113673920819,16578821648,562668055]
    | 15 => ![1832263337757,121641656450,20254037623,493614746]
    | 16 => ![2536480199801,128004617156,23665302058,357766570]
    | 17 => ![1614577740875,113673920819,15954821773,562668055]
    | 18 => ![1739618968624,117294141069,17642785247,520794278]
    | 23 => ![1841654756729,117141092573,17550856448,492155415]
    | 24 => ![1683267640865,115008858605,16041437623,539405958]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt2,(158888282,1662580),rt0,(149258685,1772616),(134946213,1979856),(99505764,2732261),rt0,rt0,rt0,rt3,rt0,rt3,rt0,rt3,rt1,rt1,rt0,rt0,rt0,(92622260,2943656),rt300,(163776082,1606729),(101157122,2684361),rt169,rt134] [rt738,rt738,rt738,rt738,rt738,rt738,rt308,rt308,(137023728,1948552),(137023728,1948552),rt71,rt21,rt21,rt21,rt71,rt21,rt21,rt21,rt71,rt21,rt21,rt697,rt697,rt169,rt134],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt2,rt1,rt1,(211101148,1215109),(190858577,1361309),(140734073,1892643),rt1,rt774,rt2,rt1,rt1,rt2,rt1,rt2,rt0,rt3,rt1,rt0,rt0,(102226031,2653355),(56954824,4871694),(171617693,1520769),(106000533,2554495),(128538997,2078866),(135059517,1978149)] [rt739,rt739,rt739,rt739,rt739,rt739,rt311,rt311,(159954079,1650402),(159954079,1650402),(96040320,2832781),rt550,rt550,rt550,(96040320,2832781),rt550,rt550,rt550,(96040320,2832781),rt550,(93398221,2916764),(98675837,2756334),(98675837,2756334),(128538997,2078866),(135059517,1978149)],
quote90 11937 54816855342 8044308052 168390311 1554003 168390311 1554003 123057078 2184186 98351840 2765732 [(245897425,1018489),rt0,rt0,(186285913,1399206),rt5,(124190582,2162409),rt1,(207005835,1238250),rt0,rt0,rt0,rt1,rt3,rt0,rt0,rt2,rt0,rt1,rt0,(98372371,2765136),(53678570,5176999),(168471127,1553079),(104057040,2600863),(128027375,2088696),(134709499,1983423)] [rt740,rt740,rt740,rt740,rt740,rt740,(54632824,5083536),(54632824,5083536),(150752924,1755542),(150752924,1755542),(90515723,3016663),rt551,rt551,rt551,(90515723,3016663),rt551,rt551,rt551,(90515723,3016663),rt551,(88025607,3102963),(96866641,2808812),(96866641,2808812),(128027375,2088696),(134709499,1983423)],
quote90 11937 113673112260 5126234290 130396771 2048409 0 0 0 0 0 0 [rt6,rt2,rt10,rt6,rt5,rt2,rt1,rt26,rt10,rt1,rt5,rt1,rt10,rt2,rt5,rt26,rt5,rt6,rt6,(105647555,2562916),rt799,(174411415,1497616),rt800,rt341,rt342] [rt4,rt4,rt4,rt4,rt4,rt4,rt343,rt343,rt741,rt741,rt203,rt68,rt68,rt68,rt203,rt68,rt68,rt68,rt203,rt68,rt801,rt344,rt344,rt341,rt342],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt2,rt2,rt2,rt2,rt0,rt196,rt1,rt1,rt5,rt0,(232406343,1094722),rt1,rt2,rt1,rt0,rt1,rt3,rt2,rt2,(106086631,2552440),rt799,(174411415,1497616),rt800,rt341,rt342] [rt4,rt4,rt4,rt4,rt4,rt4,rt343,rt343,rt741,rt741,rt203,rt68,rt68,rt68,rt203,rt68,rt68,rt68,rt203,rt68,rt801,rt344,rt344,rt341,rt342],
quote90 11937 120657888722 4758370303 166640868 1573993 0 0 0 0 0 0 [rt5,rt5,rt2,rt0,rt0,(198622472,1296965),rt0,rt0,rt0,rt1,(253489830,981604),rt3,rt1,rt3,rt1,rt5,(323533083,735336),rt0,rt1,(115710622,2325326),(60952126,4542451),rt0,(108371755,2497922),(129163220,2066996),(135486569,1971714)] [rt742,rt742,rt742,rt742,rt742,rt742,(66897888,4127528),(66897888,4127528),(171180252,1524395),(171180252,1524395),(102780788,2637264),rt499,rt499,rt499,(102780788,2637264),rt499,rt499,rt499,(102780788,2637264),rt499,rt499,(100883207,2692306),(100883207,2692306),(129163220,2066996),(135486569,1971714)],
quote90 11937 113673112260 5478213892 130396771 2048409 0 0 0 0 0 0 [rt14,rt0,rt0,rt2,rt0,rt6,rt0,rt0,rt2,rt26,rt2,rt10,rt1,rt0,rt1,rt2,rt2,rt0,rt5,(105647555,2562916),rt799,(174411415,1497616),rt800,rt341,rt342] [rt4,rt4,rt4,rt4,rt4,rt4,rt343,rt343,rt741,rt2,rt203,rt68,rt68,rt68,rt203,rt68,rt68,rt68,rt203,rt68,rt801,rt344,rt344,rt341,rt342],
quote90 11937 121161079323 4546636189 169202148 1544726 0 0 0 0 0 0 [rt0,rt0,rt2,rt0,rt2,rt0,rt1,rt3,rt0,rt1,rt1,rt2,rt3,rt1,rt2,rt5,rt1,rt3,rt0,(116421754,2311664),(61326724,4512817),(175816536,1485971),(108593969,2492620),(129221717,2066115),(135526589,1971111)] [rt743,rt743,rt743,rt743,rt743,rt743,(67529557,4088186),(67529557,4088186),rt0,rt0,(103412456,2618941),rt500,rt500,rt500,(103412456,2618941),rt500,rt500,rt500,(103412456,2618941),rt500,rt500,(101090066,2686306),(101090066,2686306),(129221717,2066115),(135526589,1971111)],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt0,rt14,rt14,rt6,rt2,rt78,rt6,rt5,rt2,rt1,rt0,rt6,rt2,rt5,rt2,rt2,rt2,rt0,rt2,(108452248,2496001),rt799,rt0,rt800,rt341,rt342] [rt4,rt4,rt4,rt4,rt4,rt4,rt343,rt343,rt2,rt741,rt203,rt68,rt68,rt68,rt203,rt68,rt68,rt68,rt203,rt68,rt801,rt344,rt344,rt341,rt342],
quote90 11937 121640868911 4461133498 171644316 1520549 0 0 0 0 0 0 [rt10,rt10,rt10,rt5,rt1,rt1,rt2,rt5,rt1,rt2,rt5,rt1,rt6,rt2,rt5,rt2,rt5,rt14,rt6,(117099815,2298637),(64013564,4319794),(178397019,1464585),(110187818,2454594),(129641296,2059792),(135813638,1966786)] [rt247,rt247,rt247,rt247,rt247,rt247,(72060251,3822863),(72060251,3822863),(179778109,1453139),(179778109,1453139),(107943150,2508147),rt552,rt552,rt552,(107943150,2508147),rt552,rt552,rt552,(107943150,2508147),rt552,(104973600,2578995),(102573778,2643268),(102573778,2643268),(129641296,2059792),(135813638,1966786)],
quote90 11937 128003768127 1415451140 200553333 1280963 0 0 0 0 0 0 [rt1,rt0,rt0,rt5,rt2,rt0,rt1,rt3,rt0,rt0,rt2,rt2,rt3,rt0,rt1,rt1,rt1,rt2,rt1,(125126319,2144431),(77438469,3548250),(191290513,1357730),(118151549,2278431),(131737741,2028202),(137247888,1945174)] [rt744,rt744,rt744,rt744,rt744,rt744,rt14,rt14,(217481120,1179059),(217481120,1179059),(130580955,2045633),rt553,rt553,rt553,(130580955,2045633),rt553,rt553,rt553,(130580955,2045633),rt553,(126988632,2108652),(105742471,2560651),(109987212,2459380),(131737741,2028202),(137247888,1945174)],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt0,rt2,rt0,rt14,rt26,rt27,rt2,rt0,rt5,rt0,rt2,rt0,rt0,rt0,rt2,rt10,rt2,rt0,rt0,(106984013,2531031),rt799,rt2,rt800,rt341,rt342] [rt4,rt4,rt4,rt4,rt4,rt4,rt343,rt343,rt2,rt5,rt203,rt68,rt68,rt68,rt203,rt68,rt68,rt68,rt203,rt68,rt801,rt344,rt344,rt341,rt342],
quote90 11937 117293341802 5279507665 149515057 1769686 0 0 0 0 0 0 [rt2,rt5,rt1,rt3,rt2,rt0,rt1,rt0,rt13,rt3,rt0,rt5,rt2,rt1,rt13,rt3,rt5,rt0,rt0,(110955691,2436274),(62247425,4444208),(176700792,1478643),(109140134,2479590),(129365495,2063948),(135624953,1969629)] [rt745,rt745,rt745,rt745,rt745,rt745,(69082092,3991490),(69082092,3991490),(174818019,1494246),(174818019,1494246),(104964991,2579201),rt554,rt554,rt554,(104964991,2579201),rt554,rt554,rt554,(104964991,2579201),rt554,(102077371,2657667),(101598490,2671558),(101598490,2671558),(129365495,2063948),(135624953,1969629)],
quote90 11937 117140287542 2614989801 148735999 1778589 0 0 0 0 0 0 [rt3,rt0,rt13,rt1,rt0,rt2,rt0,rt3,rt0,rt0,rt0,rt1,rt1,rt2,rt0,rt1,rt0,rt0,rt0,(110739388,2441434),(64192598,4307182),(178568967,1463160),(110294022,2452060),(129669254,2059371),(135832765,1966497)] [rt746,rt746,rt746,rt746,rt746,rt746,(72362148,3806373),(72362148,3806373),(180280916,1448972),(180280916,1448972),(108245047,2500945),rt555,rt555,rt555,(108245047,2500945),rt555,rt555,rt555,(108245047,2500945),rt555,(105267192,2571991),(101835477,2664684),(102672644,2640401),(129669254,2059371),(135832765,1966497)],
quote90 11937 115008066778 1531686522 135944316 1964816 0 0 0 0 0 0 [(320828702,744845),rt3,rt3,rt1,(219745677,1166262),rt2,rt1,rt0,rt0,rt0,rt1,rt0,rt1,rt0,rt0,rt5,rt0,rt1,rt0,(107187815,2526168),(61173168,4524964),(175669058,1487193),(108502879,2494793),(129197738,2066476),(135510184,1971358)] [rt83,rt83,rt83,rt83,rt83,rt83,(67270622,4104313),(67270622,4104313),(171801036,1519250),(171801036,1519250),(103153521,2626452),rt556,rt556,rt556,(103153521,2626452),rt556,rt556,rt556,(103153521,2626452),rt556,(100315735,2708766),(100870992,2692660),(101005270,2688765),(129197738,2066476),(135510184,1971358)],
quote90 11937 114550772757 5167797427 158655825 1665237 0 0 0 0 0 0 [rt0,rt1,rt0,rt0,rt1,(189104945,1375843),rt0,rt3,rt2,rt1,rt1,rt5,rt3,rt3,rt5,rt1,rt0,rt1,rt2,(113493599,2375724),(66534136,4150183),(180817817,1444523),(111683036,2418921),(130034911,2053861),(136082923,1962728)] [rt44,rt44,rt44,rt44,rt44,rt44,(76310577,3601786),(76310577,3601786),(186856980,1394473),(186856980,1394473),(112193476,2406742),rt557,rt557,rt557,(112193476,2406742),rt557,rt557,rt557,(112193476,2406742),rt557,(109106998,2480380),(102583425,2642989),(103965676,2603042),(130034911,2053861),(136082923,1962728)]]
private theorem success : checkAll p_26_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨26555710276414828,45026705987352160,40382701947155672,52611372972291584,35215373988818068,48936060127392320,47143056657456512,54621418110229368⟩,⟨26555710037813412,41628525834637168,35958064373917188,47567027983682672,32354591988083436,44831619679754648,40892082403587016,49905257908199944⟩,⟨24560060616960972,32149853023126868,32639586014549000,39968198053825536,30344312553599444,37984426294912800,36062571905820704,42422575237322944⟩,⟨17431337223212954,31364239016041744,32639582098628416,39209618505769312,27732931987951968,37193603588224696,36062567989900120,41764255187088968⟩,⟨14817395024558818,29563003095912840,31257010158351856,37575536501609296,25746837505847844,35337305568560648,34860453045354196,40273427102178640⟩,⟨13365438110949180,29563002506863884,27969086542544252,35973029231421004,24504854816652368,34681134243983496,32461747211374420,38909705277430464⟩,⟨12530298032551044,26548653418506936,27969082397821580,34483502119934276,23394701911759912,32307439359481924,32116153784434040,37461572296300616⟩,⟨12530297848009548,26548653233965440,26039234167621268,33491645847714364,22489334737284340,31827540346525844,30610410620126028,36540167190744920⟩,⟨7255709293678204,25163578576971048,24109381432738268,32314872593939620,18467627504706796,30487207311530240,28352554456266732,35105398777404836⟩,⟨7255709122538920,23145790317573416,24109381261598984,31390310038439620,18467627333567512,29132888288917888,28352554285127448,34344514739095060⟩,⟨7255708944255720,23145790139290216,24109381083315784,31390309860156420,18467627155284312,29132888110634688,28352554106844248,34344514560811860⟩,⟨6672265889788085,21178442489388280,24109376819465740,30488857271554680,18398068130507372,27812422966598408,28352549842994204,33602648526470584⟩,⟨6672262871296065,21178439470896260,21203188646027444,28937118456034928,17529487168258368,27321013986831560,26286779287749912,32363497584397524⟩,⟨6672262685096465,14508933080633290,15390818149935294,21558140793821756,13186597263273848,20083024934108596,19826644612226352,24973379317570288⟩,⟨10742748408,5447733795364811,7358210825841609,12805933878458012,8094724324761974,13595166827466824,15452924407855174,20953366910560024⟩]
private theorem credit : claim92 p_26_24_24_0_0 mn introIndices startCap (flat92 55817465670412808) qs92 = true := by decide +kernel
private theorem amount : price p_26_24_24_0_0 lg 55817465670412808 ≤ 97469866759653413 := by decide +kernel
theorem cert : Cert p_26_24_24_0_0 vx1 97469866759653413 := approve _ lg mn tickets _ success 55817465670412808 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_26_24_24_0_0 97469866759653413 ≤ 101684947484767630 := by decide +kernel
end p_26_24_24_0_0_v
namespace p_26_2_0_0_0_v
private def lg : Ledger := ⟨vx1,vx16,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![663466399793,206737337756,12733474509,403751803],
![0,0,20119282448,442147362],
![2229148744962,0,0,0],
![623034998021,0,0,0],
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
![0,691522312335,188040234,0],
![12942554966131,0,138889530098,2166635956],
![0,500971566,291463802,0],
![29938890983030,540198293425,38658082979,0],
vx5] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1639067167223,106587208841,18721392706,458202235]
  | some i => match i.val with
    | 1 => ![339162342114,51041096714,8669967216,546762948]
    | 3 => ![738978220800,59395480719,13236652567,259662526]
    | 4 => ![598187407800,55423529064,11628541599,303476355]
    | 5 => ![1347123775872,103893654243,15386824228,562667713]
    | 7 => ![1347123775872,103893654243,15573434353,562667713]
    | 9 => ![1393080057413,104154266048,15911735692,543900992]
    | 10 => ![1347123775872,103893654243,15386824228,562667713]
    | 12 => ![1416999081683,104289920109,16184937924,534432460]
    | 13 => ![1347123775872,103893654243,16578821642,562667713]
    | 15 => ![1514378506872,105047777704,19906446304,498376246]
    | 16 => ![2140237161293,115123083423,22888707839,369870926]
    | 17 => ![1347123775872,103893654243,15954821631,562667713]
    | 18 => ![1450343993853,104479043452,16565802744,521232870]
    | 23 => ![1522649527849,105143293496,17391674554,495635936]
    | 24 => ![1347123775872,103894683752,15338711881,564631201]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(178478255,1463912),rt802,(174978671,1492915),rt803,rt804,rt805,rt0,rt806,rt1,rt0,(215343634,1191137),rt2,rt0,rt0,rt2,rt0,rt1,rt0,rt1,(98298006,2767293),(81915177,3345820),(285709617,868321),rt921,rt127,rt94] [rt39,rt39,rt39,rt39,rt39,rt39,rt303,rt303,(234700317,1081760),rt1,(138129823,1931885),rt558,rt558,rt558,(138129823,1931885),rt558,rt558,rt558,(138129823,1931885),rt558,(85294028,3207929),rt487,rt487,rt127,rt94],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt1,rt808,rt0,(204402989,1252958),rt809,rt810,rt13,rt811,rt0,rt1,rt5,rt2,rt2,rt1,rt1,rt3,rt1,rt0,rt5,(109043148,2481903),(89537105,3050579),rt3,(199476561,1289887),rt869,rt870] [rt108,rt108,rt108,rt108,rt108,rt108,rt304,rt304,rt3,rt3,(150982333,1752920),rt501,rt501,rt501,(150982333,1752920),rt501,rt501,rt501,(150982333,1752920),rt501,rt501,(118241810,2276697),(118241810,2276697),rt869,rt870],
quote90 11937 55422746326 8031227129 174908532 1493496 174908532 1493496 123592392 2173901 101113451 2685627 [(237649746,1065093),rt2,rt2,rt0,rt5,rt812,rt1,(207525418,1235314),rt0,rt1,rt1,rt3,rt2,rt5,rt0,rt1,rt2,rt5,rt1,(105259358,2572178),(86853122,3144302),rt3,(197884407,1303082),rt871,rt872] [rt28,rt28,rt28,rt28,rt28,rt28,rt576,rt576,rt3,rt1,(146456455,1806416),rt502,rt502,rt502,(146456455,1806416),rt502,rt502,rt502,(146456455,1806416),rt502,rt502,(117298044,2294829),(117298044,2294829),rt871,rt872],
quote90 11937 103892825714 5473539320 130396745 2048409 0 0 0 0 0 0 [rt6,rt0,rt5,rt10,rt5,(155422405,1702184),rt0,rt10,rt6,rt0,rt10,rt0,rt10,rt0,rt10,rt10,rt6,rt10,rt14,(113504850,2375455),rt747,rt3,rt748,rt128,rt129] [rt4,rt4,rt4,rt4,rt4,rt4,rt77,rt77,rt6,rt10,rt168,rt51,rt51,rt51,rt168,rt51,rt51,rt51,rt168,rt51,rt51,rt288,rt288,rt128,rt129],
quote90 11937 103892825714 5701290649 131978186 2024579 0 0 0 0 0 0 [rt1,rt0,rt2,rt0,rt0,rt5,rt2,rt0,rt0,rt0,rt0,rt3,rt2,rt1,rt0,rt1,rt0,rt0,rt0,(113943933,2364980),rt747,(296214386,831387),rt748,rt128,rt129] [rt4,rt4,rt4,rt4,rt4,rt4,rt77,rt77,(272057166,916322),rt3,rt168,rt51,rt51,rt51,rt168,rt51,rt51,rt51,rt168,rt51,rt51,rt288,rt288,rt128,rt129],
quote90 11937 104153460210 5360235541 134845147 1981379 0 0 0 0 0 0 [rt3,rt2,rt2,rt2,rt1,rt815,rt1,rt0,rt5,rt3,rt0,rt1,rt0,rt3,rt3,rt2,rt3,rt0,rt1,(114739936,2345989),(93578049,2910531),rt1,(201873672,1270021),rt873,rt874] [rt109,rt109,rt109,rt109,rt109,rt109,rt577,rt577,rt3,rt3,(157796391,1675057),rt503,rt503,rt503,(157796391,1675057),rt503,rt503,rt503,(157796391,1675057),rt503,rt503,(119662723,2249398),(119662723,2249398),rt873,rt874],
quote90 11937 103892825714 5796428687 130396745 2048409 0 0 0 0 0 0 [rt14,rt0,rt2,rt1,rt0,rt6,rt1,rt1,rt2,rt10,rt2,rt5,rt2,rt2,rt0,rt1,rt1,rt0,rt0,(113504850,2375455),rt747,rt1,rt748,rt128,rt129] [rt4,rt4,rt4,rt4,rt4,rt4,rt77,rt77,rt2,rt0,rt168,rt51,rt51,rt51,rt168,rt51,rt51,rt51,rt168,rt51,rt51,rt288,rt288,rt128,rt129],
quote90 11937 104289113464 5187835350 137160420 1946492 0 0 0 0 0 0 [rt2,rt2,rt5,rt0,rt2,rt2,rt0,rt0,rt0,rt1,rt1,rt2,rt3,rt0,rt0,rt1,rt0,rt1,rt0,(115382765,2331625),(94034031,2894728),rt1,rt0,rt875,rt876] [rt110,rt110,rt110,rt110,rt110,rt110,rt578,rt578,rt0,rt0,(158565294,1666271),rt504,rt504,rt504,(158565294,1666271),rt504,rt504,rt504,(158565294,1666271),rt504,rt504,(119823059,2246318),(119823059,2246318),rt875,rt876],
quote90 11937 103892825714 5886154935 140498418 1896194 0 0 0 0 0 0 [rt1,rt14,rt5,rt14,rt5,rt78,rt10,rt6,rt5,rt2,rt10,rt6,rt0,rt5,rt1,rt6,rt2,rt1,rt1,(116309550,2313820),rt747,rt2,rt748,rt128,rt129] [rt4,rt4,rt4,rt4,rt4,rt4,rt77,rt77,rt2,rt0,rt168,rt51,rt51,rt51,rt168,rt51,rt51,rt51,rt2,rt51,rt51,rt288,rt288,rt128,rt129],
quote90 11937 105046988706 5100602079 168698627 1550480 0 0 0 0 0 0 [rt10,rt6,rt2,rt10,rt0,rt2,rt1,rt14,rt2,rt0,rt1,rt1,rt10,rt0,rt5,rt2,rt5,rt5,rt6,(124139255,2163395),(95890431,2837129),rt3,(203245390,1259499),(142631878,1864046),(143325372,1853597)] [rt238,rt238,rt238,rt238,rt238,rt238,rt816,rt816,rt2,rt2,rt2,rt505,rt505,rt505,(161695656,1630501),rt505,rt505,rt505,(161695656,1630501),rt505,rt505,(120475823,2233777),(120475823,2233777),(142631878,1864046),(143325372,1853597)],
quote90 11937 115122204779 2183776313 193972026 1335506 0 0 0 0 0 0 [rt3,rt5,rt1,rt2,rt5,rt0,rt0,rt3,rt0,rt5,rt3,rt2,rt1,rt2,rt0,rt2,rt2,rt1,rt2,(131156340,2036963),(107821547,2511049),rt1,rt1,(144495052,1835971),(144600033,1834390)] [rt239,rt239,rt239,rt239,rt239,rt239,rt817,rt817,rt3,rt1,(181814553,1436262),rt506,rt506,rt506,(181814553,1436262),rt506,rt506,rt506,(181814553,1436262),rt506,rt506,(124484910,2156754),(124671149,2153176),(144495052,1835971),(144600033,1834390)],
quote90 11937 103892825714 5750287353 135210282 1975877 0 0 0 0 0 0 [rt0,rt6,rt1,rt10,rt6,rt2,rt2,rt0,rt6,rt5,rt0,rt0,rt0,rt0,rt0,rt2,rt2,rt0,rt0,(114841315,2343570),rt747,rt0,rt748,rt128,rt129] [rt4,rt4,rt4,rt4,rt4,rt4,rt77,rt77,rt0,rt5,rt168,rt51,rt51,rt51,rt168,rt51,rt51,rt51,rt168,rt51,rt51,rt288,rt288,rt128,rt129],
quote90 11937 104478224415 5704967423 140388088 1897856 0 0 0 0 0 0 [rt1,rt2,rt2,rt3,rt5,(167331279,1566104),rt13,rt0,rt1,rt3,rt5,rt0,rt1,rt3,rt3,rt13,rt0,rt0,rt2,(116278917,2314408),(94669705,2872698),rt1,(202521249,1264654),(142441248,1866919),(143194955,1855562)] [rt240,rt240,rt240,rt240,rt240,rt240,rt818,rt818,rt3,rt1,(159637202,1654023),rt507,rt507,rt507,(159637202,1654023),rt507,rt507,rt507,(159637202,1654023),rt507,rt507,(120046581,2242023),(120046581,2242023),(142441248,1866919),(143194955,1855562)],
quote90 11937 105142503431 3276270594 147387002 1794003 0 0 0 0 0 0 [rt3,rt0,rt3,rt2,(238242074,1061746),rt5,rt0,rt3,rt0,rt0,rt0,rt1,rt2,rt1,rt1,rt1,rt0,rt0,rt0,(118222145,2277075),(96048109,2832555),rt3,(203338926,1258971),(142656501,1863675),(143342217,1853343)] [rt241,rt241,rt241,rt241,rt241,rt241,rt819,rt819,rt1,rt1,(161961541,1627463),rt508,rt508,rt508,(161961541,1627463),rt508,rt508,rt508,(161961541,1627463),rt508,rt508,(120531267,2232712),(120531267,2232712),(142656501,1863675),(143342217,1853343)],
quote90 11937 103893902223 2255787506 129989013 2054553 0 0 0 0 0 0 [rt3,rt820,rt1,(232404672,1094731),rt1,rt821,rt13,rt1,rt2,rt1,rt0,rt0,rt0,rt0,rt1,rt1,rt2,rt0,rt2,(113391645,2378156),rt747,rt3,rt748,rt128,rt129] [rt111,rt111,rt111,rt111,rt111,rt111,(64509244,4284876),rt77,rt1,rt1,rt168,rt51,rt51,rt51,rt168,rt51,rt51,rt51,rt168,rt51,rt51,rt288,rt288,rt128,rt129],
quote90 11937 106586323712 5445761887 158655798 1665237 0 0 0 0 0 0 [rt0,rt2,rt0,rt0,rt0,(189104914,1375843),rt0,rt3,rt1,rt2,rt3,rt2,rt0,rt2,rt0,rt2,rt0,rt1,rt2,(121350894,2216965),(98267446,2768180),rt3,rt1,(143003075,1858453),(143579320,1849770)] [rt44,rt44,rt44,rt44,rt44,rt44,(74017405,3715958),(74017405,3715958),rt3,rt3,(165703908,1584700),rt509,rt509,rt509,(165703908,1584700),rt509,rt509,rt509,(165703908,1584700),rt509,rt509,(121311651,2217719),(121311651,2217719),(143003075,1858453),(143579320,1849770)]]
private theorem success : checkAll p_26_2_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23223621500005108,41694617210942432,37050613170745952,49279284195881872,31883285212408344,45603971350982600,43810967881046792,51289329333819640⟩,⟨23223621283211768,38296437080035520,32625975619315544,44234939229081024,29022503233481792,41499530925153008,37559993648985376,46573169153598304⟩,⟨16537282624959678,30479268737539476,29307497121492512,36636109160769112,26962003622713912,34652337401856316,32730483012764220,39090486344266456⟩,⟨16537278505600006,29036146757403996,29307493002132840,35877529409273788,25475232074804072,33856316277287168,32730478893404548,38432166090593392⟩,⟨14132331550999810,27446266752238092,28146560015702316,34351302519910328,23731492610019544,32244923003131136,31637344557038272,36963129352591856⟩,⟨13268044704458448,27446266559427100,25343714129950820,32970295173564888,22640678660501764,31699620963627748,29520667174269820,35672988717579192⟩,⟨11831263628166200,24807714217159136,25343709801051464,31550994372423456,21606258631130368,29613294625044132,29199358765038232,34299041683542468⟩,⟨11831263412258408,24807714001251344,23654653813533012,30708084137107624,20791675498308896,29212829375145924,27867257097487044,33462886506304480⟩,⟨6852823802035921,23819971453592632,21965593153436548,29691073888700780,17219855291342742,28080459252215028,25849792643863980,32172162197740200⟩,⟨6852823231529269,21908179598403532,21965592582929896,28820596615629144,17219854720836090,26856728657948120,25849792073357328,31459781959191156⟩,⟨6852822823824113,21908179190698376,21965592175224740,28820596207923988,17219854313130934,26856728250242964,25849791665652172,31459781551486000⟩,⟨6517693004494345,20044178263472920,21965587750564672,27971876998263060,17145864632378506,25663587052416636,25849787240992104,30765206950484600⟩,⟨6517692817566949,20044178076545524,19390938439292224,26650593688870644,16358592473015246,25247334362604524,24028155889912800,29673133588569932⟩,⟨6517692692770697,14342479230393480,14241640065805862,20009470219045616,12422232486039674,18767325948674580,18272854265336860,23040040218219472⟩,⟨10261740276,5282582208672182,6630593274542132,11913165221474038,7514832850900669,12850124239208318,14145415863702526,19480707252010176⟩]
private theorem credit : claim92 p_26_2_0_0_0 mn introIndices startCap (flat92 52485374975118048) qs92 = true := by decide +kernel
private theorem amount : price p_26_2_0_0_0 lg 52485374975118048 ≤ 97962315665818174 := by decide +kernel
theorem cert : Cert p_26_2_0_0_0 vx1 97962315665818174 := approve _ lg mn tickets _ success 52485374975118048 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_26_2_0_0_0 97962315665818174 ≤ 102177396390932391 := by decide +kernel
end p_26_2_0_0_0_v
namespace p_27_0_0_0_0_v
private def lg : Ledger := ⟨vx1,![597245532740,84294032014,253951401,441017534],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![506676120405,88854139232,23920563673,374072240],
vx0,
![3182819459376,0,12306520900,0],
vx0,
![0,110955457930,0,0],
![0,0,0,413182250],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,691672846661,135703239622,0],
![12613594104457,0,0,2208604403],
![0,547476471258,38949546781,0],
![29938890983030,0,0,0],
vx5] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1938076823541,114304840377,18469751740,464364793]
  | some i => match i.val with
    | 1 => ![339162330871,51041099034,8669967139,546762948]
    | 3 => ![767455472250,58268899848,12751569894,270204070]
    | 4 => ![649613274801,55817115410,11628541668,297596490]
    | 5 => ![1614577598482,113673927485,15573434330,562667710]
    | 7 => ![1614577599855,113673927485,15573434330,562667710]
    | 9 => ![1697215452192,114568034262,16380489180,534799318]
    | 10 => ![1614577599855,113673927485,15573434330,562667710]
    | 12 => ![1729939804392,114922081796,16700079504,523991158]
    | 13 => ![1614577599855,113673927485,16578821765,562667710]
    | 15 => ![1832261013582,116029196087,20398881565,493615458]
    | 16 => ![2515504795897,124660548065,23972598726,358644348]
    | 17 => ![1614577599855,113673927485,15954821700,562667710]
    | 18 => ![1750729410722,115147051864,17190218615,517124630]
    | 23 => ![1843037428819,115879232727,17564033042,490636450]
    | 24 => ![1683267547951,114192390597,16041438190,539405958]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,(143934115,1844424),rt5,(135210831,1975869),(122245414,2199779),(90140528,3029666),rt2,rt833,rt0,rt3,rt1,rt1,rt0,rt3,rt1,rt2,rt0,rt0,rt1,(106237608,2548838),(88186354,3097392),rt3,rt921,rt127,rt94] [rt39,rt39,rt39,rt39,rt39,rt39,rt308,rt308,(247665886,1008496),(247665886,1008496),rt727,rt222,rt222,rt222,rt727,rt222,rt222,rt222,rt727,rt222,(91823879,2971326),rt487,rt487,rt127,rt94],
quote90 11937 58268113604 8102890099 250030715 995133 193205546 1341859 158565170 1666273 112845695 2391182 [rt0,(209766414,1222651),rt1,(197053295,1309970),(178157778,1466568),(131368837,2033761),rt3,rt774,rt2,rt0,rt0,rt2,rt0,rt0,rt1,rt3,rt1,rt1,rt2,(115841378,2322814),(96351161,2823765),rt1,(199798600,1287218),rt309,rt310] [rt280,rt280,rt280,rt280,rt280,rt280,rt311,rt311,rt1,rt3,rt728,rt223,rt223,rt223,rt728,rt223,rt223,rt223,rt728,rt223,(100325469,2708484),(118169773,2278081),(118432702,2273029),rt309,rt310],
quote90 11937 55816333041 8022729763 176189969 1482876 176189969 1482876 134217601 1990835 102907393 2633591 [rt1,rt0,rt1,(180037718,1450988),rt518,rt519,rt2,rt1,rt0,rt1,(247987475,1006679),rt0,rt3,rt2,rt1,rt1,rt1,rt3,rt1,(113198959,2382753),(94104664,2892281),rt1,(198465965,1298263),rt977,rt978] [rt28,rt28,rt28,rt28,rt28,rt28,rt979,rt979,rt3,rt3,rt729,rt224,rt224,rt224,rt729,rt224,rt224,rt224,rt729,rt224,(97986309,2776335),(117452183,2291867),(117642769,2288206),rt977,rt978],
quote90 11937 113673112260 5126234290 131978186 2024579 0 0 0 0 0 0 [rt5,rt6,rt2,rt14,rt6,rt196,rt1,rt5,rt2,rt0,rt10,rt2,rt6,rt5,rt5,rt14,rt6,rt5,rt6,rt730,rt340,rt1,rt498,rt147,rt165] [rt4,rt4,rt4,rt4,rt4,rt4,rt148,rt148,rt0,rt2,rt0,rt24,rt24,rt24,rt0,rt24,rt24,rt24,rt5,rt24,rt24,rt731,rt281,rt147,rt165],
quote90 11937 113673112260 5374504535 131978186 2024579 0 0 0 0 0 0 [rt0,rt0,rt2,rt0,rt2,rt196,rt1,rt2,rt0,rt1,rt1,rt3,rt0,rt3,rt2,rt0,rt0,rt1,rt0,rt730,rt340,rt3,rt498,rt147,rt165] [rt4,rt4,rt4,rt4,rt4,rt4,rt148,rt148,rt3,(283974363,874422),rt167,rt24,rt24,rt24,rt167,rt24,rt24,rt24,rt167,rt24,rt24,rt731,rt281,rt147,rt165],
quote90 11937 114567228002 4980477779 138817633 1921520 0 0 0 0 0 0 [rt0,rt0,rt0,rt2,rt1,(165459424,1587493),rt1,rt2,rt1,rt1,rt3,rt0,rt1,rt3,rt3,rt2,rt3,rt0,rt1,(123782480,2170249),(102690082,2639895),rt1,(203558884,1257728),rt980,rt981] [rt282,rt282,rt282,rt282,rt282,rt282,rt982,rt982,(288398703,858867),rt3,rt732,rt191,rt191,rt191,rt732,rt191,rt191,rt191,rt732,rt191,rt191,(120326302,2236649),(120661650,2230207),rt980,rt981],
quote90 11937 113673112260 5478213892 131978186 2024579 0 0 0 0 0 0 [rt5,rt1,rt0,rt0,rt0,rt5,rt1,rt5,rt2,rt14,rt0,rt5,rt0,rt2,rt2,rt0,rt1,rt2,rt0,rt730,rt340,rt0,rt498,rt147,rt165] [rt4,rt4,rt4,rt4,rt4,rt4,rt148,rt148,rt0,rt2,rt167,rt24,rt24,rt24,rt167,rt24,rt24,rt24,rt167,rt24,rt24,rt731,rt281,rt147,rt165],
quote90 11937 114921294213 4783771862 141526027 1880710 0 0 0 0 0 0 [rt2,rt2,rt1,rt0,rt5,(168687610,1550606),rt1,rt3,rt1,rt0,rt3,rt2,rt3,rt1,rt0,rt5,rt1,rt3,rt2,(124534457,2155802),(103313924,2621799),rt1,rt1,rt983,rt984] [rt283,rt283,rt283,rt283,rt283,rt283,rt985,rt985,rt2,rt1,rt733,rt192,rt192,rt192,rt733,rt192,rt192,rt192,rt733,rt192,rt192,(120530513,2232726),(120881011,2225992),rt983,rt984],
quote90 11937 113673112260 5576023891 140498418 1896194 0 0 0 0 0 0 [rt2,rt5,rt5,rt6,rt6,rt78,rt6,rt6,rt6,rt3,rt1,rt5,rt0,rt5,rt0,rt14,rt10,rt2,rt0,(124249145,2161283),rt340,rt2,rt0,rt147,rt94] [rt4,rt4,rt4,rt4,rt4,rt4,rt148,rt148,rt5,rt0,rt5,rt24,rt24,rt24,rt167,rt24,rt24,rt24,rt167,rt24,rt24,rt281,rt281,rt147,rt94],
quote90 11937 116028378852 4677418719 172871807 1510376 0 0 0 0 0 0 [rt5,rt6,rt5,rt6,rt1,rt0,rt2,rt10,rt1,rt5,rt5,rt1,rt6,rt0,rt14,rt0,rt6,rt6,rt6,(133237521,2005603),(105264535,2572054),rt3,(205086065,1249098),rt986,rt987] [rt284,rt284,rt284,rt284,rt284,rt284,rt988,rt988,rt1,rt0,(177502780,1471996),rt193,rt193,rt193,(177502780,1471996),rt193,rt193,rt193,(177502780,1471996),rt193,rt193,rt989,rt989,rt986,rt987],
quote90 11937 124659738736 1614906897 203157545 1259996 0 0 0 0 0 0 [rt0,rt0,rt5,rt5,rt1,rt0,rt0,rt3,rt2,rt0,rt1,rt2,rt1,rt1,rt1,rt2,rt2,rt3,rt0,(141646267,1878898),(118289620,2275778),rt1,rt1,rt990,rt991] [rt285,rt285,rt285,rt285,rt285,rt285,rt992,rt992,rt3,rt1,rt734,rt225,rt225,rt225,rt734,rt225,rt225,rt225,rt734,rt225,(123168850,2182038),(125177490,2143448),(126146898,2124824),rt990,rt991],
quote90 11937 113673112260 5427915524 135210282 1975877 0 0 0 0 0 0 [rt0,rt5,rt0,rt10,rt2,rt5,rt0,rt1,rt2,rt0,rt0,rt2,rt0,rt0,rt0,rt6,rt2,rt0,rt0,(122780909,2189491),rt340,rt1,rt498,rt147,rt165] [rt4,rt4,rt4,rt4,rt4,rt4,rt148,rt148,rt0,rt5,rt0,rt24,rt24,rt24,rt0,rt24,rt24,rt24,rt167,rt24,rt24,(120054310,2241875),rt281,rt147,rt165],
quote90 11937 115146232311 5350791342 145679745 1818120 0 0 0 0 0 0 [rt3,rt0,rt0,rt3,rt0,rt2,rt3,rt2,rt13,rt1,rt2,rt2,rt0,rt3,rt13,rt3,rt0,rt0,rt2,(125687725,2133645),(103710250,2610303),rt3,(204164054,1254308),rt993,rt994] [rt286,rt286,rt286,rt286,rt286,rt286,rt995,rt995,rt3,rt3,rt735,rt194,rt194,rt194,rt735,rt194,rt194,rt194,rt735,rt194,rt194,(120843701,2226709),(121020371,2223315),rt993,rt994],
quote90 11937 115878446600 2684538576 148847667 1777313 0 0 0 0 0 0 [rt3,rt1,rt3,rt0,rt0,rt2,rt3,rt1,rt1,rt0,rt1,rt1,rt0,rt0,rt0,rt5,rt2,rt3,rt0,(126567289,2116747),(105469974,2567153),rt3,rt1,rt996,rt997] [rt287,rt287,rt287,rt287,rt287,rt287,rt998,rt998,rt3,rt3,rt736,rt226,rt226,rt226,rt736,rt226,rt226,rt226,rt736,rt226,(109820416,2463359),(121082560,2222120),(121639140,2211427),rt996,rt997],
quote90 11937 114191601395 1584880209 135944316 1964816 0 0 0 0 0 0 [rt3,rt3,rt3,(243052032,1034567),(219745677,1166262),rt2,rt1,rt0,rt2,rt0,rt2,rt5,rt0,rt1,rt0,rt1,rt0,rt2,rt2,(122984712,2185576),(102424185,2647608),(296953723,828788),rt1,rt999,rt1000] [rt83,rt83,rt83,rt83,rt83,rt83,rt1001,rt1001,rt0,rt1,rt737,rt227,rt227,rt227,rt737,rt227,rt227,rt227,rt737,rt227,(106648995,2539023),(120109656,2240812),(120568153,2232003),rt999,rt1000],
quote90 11937 114304050354 4306502804 156523249 1689605 0 0 0 0 0 0 [rt3,rt1,rt0,rt5,rt2,rt0,rt2,rt1,rt0,rt0,rt3,rt2,rt0,rt2,rt0,rt1,rt0,rt3,rt3,(128698392,2075804),(107281766,2523927),rt1,(206282698,1242337),(143431446,1851998),(143872384,1845354)] [rt38,rt38,rt38,rt38,rt38,rt38,(78589202,3493631),(78589202,3493631),rt3,rt3,(180904345,1443806),rt559,rt559,rt559,(180904345,1443806),rt559,rt559,rt559,(180904345,1443806),rt559,(111706942,2418350),(121661294,2211001),(122276219,2199187),(143431446,1851998),(143872384,1845354)]]
private theorem success : checkAll p_27_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23755014537607108,42226010248544432,37582006208347944,49810677233483872,32414678250010344,46135364388584600,44342360918648792,51820722371421640⟩,⟨23755014063103112,38827829859926864,33157368399206884,44766332008972368,29553896013373136,42030923705044336,38091386428876720,47104561933489632⟩,⟨21724671144840512,29349138859658356,29838890138564328,37167502177840920,27405149608696060,35183730418928116,33261876029836032,39621879361338280⟩,⟨14567914026140370,28559936641739116,29838887210424480,36408923617565432,24932237099748032,34378576143764248,33261873101696184,38963560298885040⟩,⟨12016701246953622,26762309318307644,28450613807213140,34773831110612124,22946143728242648,32524243346594240,32059759267748996,37471608920540608⟩,⟨10516485484477030,26762309081685472,25163831058539068,33171526515529056,21704161391473996,31869477879484956,29660535370420268,36105929994856416⟩,⟨9658061062872674,23738980075088672,25163827968014668,31681302073143288,20591048066448056,29497819758873320,29314631948212696,34658359515465412⟩,⟨9658060503370762,23738979515586760,23225606545370008,30688511263884552,19679965256648192,29017915892389356,27807635331980184,33736226467847404⟩,⟨4451769717357337,22353960888661900,21287382139579724,29510409805763384,15663687928385930,27677589623221092,25547807163042012,32300718408743732⟩,⟨4451769317724909,20336812188037408,21287381739947296,28583871077546880,15663687528753502,26323910159381880,25547806763409584,31539826601144912⟩,⟨4451769196237397,20336812066549896,21287381618459784,28583870956059368,15663687407265990,26323910037894368,25547806641922072,31539826479657400⟩,⟨3867578917513710,18370089318112676,21287378463489824,27680492930719936,15593381158232998,25004069795322800,25547803486952112,30797954201920208⟩,⟨3867577967380034,18370088367979000,18384077589026796,26128758045151716,14724802264342338,24512662883914300,23480979959093264,29557968976202872⟩,⟨3867577830435970,12432466219195502,11256089294049776,18747743642293844,10381912408613352,17276174896704622,17018096287918908,22165546264922072⟩,⟨799757732,5116561304057219,6085693405242095,11202253909541582,6891650203704250,12060221528757144,12977342809188610,18145914134241504⟩]
private theorem credit : claim92 p_27_0_0_0_0 mn introIndices startCap (flat92 53016768249251600) qs92 = true := by decide +kernel
private theorem amount : price p_27_0_0_0_0 lg 53016768249251600 ≤ 100815176240085528 := by decide +kernel
theorem cert : Cert p_27_0_0_0_0 vx1 100815176240085528 := approve _ lg mn tickets _ success 53016768249251600 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_27_0_0_0_0 100815176240085528 ≤ 104743259472356541 := by decide +kernel
end p_27_0_0_0_0_v
namespace p_27_10_10_0_0_v
private def lg : Ledger := ⟨vx1,![253123918350,46203477226,253944537,441017534],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![868551194827,125095086475,27254550841,988020242],
vx0,
![891348804281,0,0,0],
vx0,
vx0,
![0,35164849856,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,741580542963,7935489795,89951933],
![14330970894380,0,148488961299,2094682366],
vx0,
![27564707872140,537118435788,13547607759,0],
vx15] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1281606143422,98039987888,19309803372,444163045]
  | some i => match i.val with
    | 1 => ![339162345366,51041093886,8669966985,546762948]
    | 3 => ![693581342801,59423138920,14009949183,259446018]
    | 4 => ![554279434262,53828834459,11911107571,328445965]
    | 5 => ![1021234642151,91976459540,15386820535,562667873]
    | 7 => ![1082221261151,91976466156,15573434266,562667710]
    | 9 => ![1072802471962,93116425881,16314617899,535165464]
    | 10 => ![1063100739151,91976459540,15386820535,562667710]
    | 12 => ![1076093581151,93182125262,16365236419,533447052]
    | 13 => ![1152087124151,92055123976,16578821797,558855089]
    | 15 => ![1231156828252,96544781054,18549690259,462297604]
    | 16 => ![1860912162592,100383020738,20500861252,415746332]
    | 17 => ![1124627674492,92788343499,16061750563,538701790]
    | 18 => ![1170775847432,95049382860,17639938194,488434590]
    | 23 => ![1208090093151,95963182580,18202145422,472126942]
    | 24 => ![1056120192151,92595500174,15912436927,543876428]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,(143934004,1844425),rt0,(135210727,1975870),(122245320,2199781),(90140459,3029668),rt2,rt2,rt0,rt1,rt0,rt1,rt1,rt3,rt3,rt0,rt1,rt2,rt1,(85125747,3214796),(44841128,6223511),rt3,rt538,rt130,rt87] [rt39,rt39,rt39,rt39,rt39,rt39,rt822,rt822,(199101594,1292995),(199101594,1292995),(75613547,3634870),rt510,rt510,rt510,(75613547,3634870),rt510,rt510,rt510,(75613547,3634870),rt510,rt510,rt216,rt216,rt130,rt87],
quote90 11937 59422357148 8080411548 231657027 1098956 202801502 1262331 143301888 1853950 117238191 2295978 [rt5,(230062749,1107965),rt0,(216119549,1186752),(195395761,1323707),(144079673,1842230),rt1,(221103075,1158592),rt5,rt2,rt0,rt0,rt0,rt0,rt0,rt1,rt0,rt0,rt1,(97690411,2784918),(51597625,5391113),(311940677,776094),(192671731,1346283),(132780458,2012490),(137497796,1941408)] [rt242,rt242,rt242,rt242,rt242,rt242,rt823,rt823,rt1,(229101494,1113396),(87006719,3138275),rt560,rt560,rt560,(87006719,3138275),rt560,rt560,rt560,(87006719,3138275),rt560,(84613137,3235716),(114208177,2358675),(114208177,2358675),(132780458,2012490),(137497796,1941408)],
quote90 11937 53828049837 8065655932 162069990 1626224 162069990 1626224 114520530 2351223 93691576 2906597 [(243300991,1033160),rt0,(238530372,1060117),(184318917,1415507),(166644505,1573952),(122879252,2187602),rt0,(204135746,1254468),rt5,rt0,rt0,rt1,rt0,rt2,rt1,rt3,rt2,rt1,rt1,(92751960,2939161),(48942032,5690947),(309390203,785062),(191096418,1359338),(132365758,2018739),(137214085,1945683)] [rt243,rt243,rt243,rt243,rt243,rt243,rt824,rt824,(217310248,1180024),(217310248,1180024),(82528715,3320781),rt561,rt561,rt561,(82528715,3320781),rt561,rt561,rt561,(82528715,3320781),rt561,(80258324,3414405),(113274394,2380954),(113274394,2380954),(132365758,2018739),(137214085,1945683)],
quote90 11937 91975669838 5896726121 124540803 2155680 0 0 0 0 0 0 [rt5,rt6,rt10,rt14,rt6,(155422367,1702185),rt0,rt5,rt6,rt0,rt0,rt0,rt6,rt0,rt10,rt2,rt6,rt5,rt10,(100332592,2708277),(53018426,5241657),rt3,(193514559,1339298),(133002331,2009147),(137649587,1939121)] [rt4,rt4,rt4,rt4,rt4,rt4,rt825,rt825,rt0,rt0,(89402551,3055242),rt228,rt228,rt228,(89402551,3055242),rt228,rt228,rt228,(89402551,3055242),rt228,(86943059,3140632),(114707771,2346756),(114707771,2346756),(133002331,2009147),(137649587,1939121)],
quote90 11937 91975669838 6099475411 131978186 2024579 0 0 0 0 0 0 [rt0,rt0,rt0,rt5,rt1,rt196,rt2,rt0,rt5,rt0,rt0,rt1,rt2,rt1,rt0,rt5,rt5,rt0,rt2,(100771683,2695541),(54181048,5127785),rt3,(194204233,1333582),(133183887,2006411),(137773796,1937249)] [rt4,rt4,rt4,rt4,rt4,rt4,rt826,rt826,rt2,rt0,(91363029,2987298),rt562,rt562,rt562,(91363029,2987298),rt562,rt562,rt562,(91363029,2987298),rt562,(88849603,3074406),(115116583,2337003),(115116583,2337003),(133183887,2006411),(137773796,1937249)],
quote90 11937 93115640429 5762750540 130829550 2041887 0 0 0 0 0 0 [rt0,rt2,rt0,rt2,rt5,(164794057,1595096),rt0,rt2,rt1,rt3,rt0,rt3,rt1,rt3,rt3,rt2,rt3,rt2,rt3,(102515644,2644955),(54001492,5145371),rt3,(194097719,1334465),(133155848,2006834),(137754613,1937538)] [rt749,rt749,rt749,rt749,rt749,rt749,(62406888,4432975),(62406888,4432975),rt2,rt2,(91060251,2997791),rt511,rt511,rt511,(91060251,2997791),rt511,rt511,rt511,(91060251,2997791),rt511,rt511,(115053446,2338509),(115053446,2338509),(133155848,2006834),(137754613,1937538)],
quote90 11937 91975669838 6184169404 129646404 2059715 0 0 0 0 0 0 [rt14,rt0,rt2,rt1,rt0,rt6,rt1,rt5,rt2,rt6,rt1,rt5,rt5,rt1,rt0,rt1,rt5,rt1,rt0,(100332592,2708277),(53816541,5163486),rt5,rt0,(133126965,2007269),(137734854,1937836)] [rt4,rt4,rt4,rt4,rt4,rt4,rt827,rt827,rt0,rt0,(90748376,3008600),rt228,rt228,rt228,(90748376,3008600),rt228,rt228,rt228,(90748376,3008600),rt228,(88251860,3095122),(114988412,2340060),(114988412,2340060),(133126965,2007269),(137734854,1937836)],
quote90 11937 93181320272 5609973928 131230897 2035840 0 0 0 0 0 0 [rt2,rt0,rt2,rt0,rt1,rt2,rt0,rt1,rt1,rt2,(224844227,1137453),rt1,rt3,rt2,rt0,rt5,rt2,rt1,rt1,(102634747,2641500),(54064231,5139226),rt3,(194134937,1334156),(133165645,2006686),(137761316,1937437)] [rt750,rt750,rt750,rt750,rt750,rt750,(62512682,4425522),(62512682,4425522),rt2,rt1,(91166045,2994125),rt512,rt512,rt512,(91166045,2994125),rt512,rt512,rt512,(91166045,2994125),rt512,rt512,(115075507,2337983),(115075507,2337983),(133165645,2006686),(137761316,1937437)],
quote90 11937 92054330911 6261551373 140498418 1896194 0 0 0 0 0 0 [rt2,rt5,rt10,rt5,rt2,rt78,rt2,rt5,rt26,rt1,rt2,rt14,rt0,rt2,rt5,rt10,rt14,rt0,rt5,(103137301,2626923),(55512944,4998977),rt0,(194994321,1327034),(133391877,2003277),(137916089,1935105)] [rt26,rt26,rt26,rt26,rt26,rt26,rt828,rt828,rt2,rt10,(93608943,2909461),rt563,rt563,rt563,(93608943,2909461),rt563,rt563,rt563,(93608943,2909461),rt563,(91033731,2998710),(115584916,2327741),(115584916,2327741),(133391877,2003277),(137916089,1935105)],
quote90 11937 96543998330 5428276807 150141065 1762533 0 0 0 0 0 0 [rt5,rt6,rt2,rt6,rt0,(187370546,1390217),rt1,rt6,rt1,rt0,rt5,rt0,rt2,rt0,rt14,rt0,rt5,rt6,rt5,(107774638,2512168),(57020297,4865915),rt1,(195888492,1319624),(133627267,1999730),(138077127,1932679)] [rt244,rt244,rt244,rt244,rt244,rt244,rt829,rt829,rt5,rt1,(96150724,2829579),rt564,rt564,rt564,(96150724,2829579),rt564,rt564,rt564,(96150724,2829579),rt564,(93505587,2913043),(116114945,2317558),(116114945,2317558),(133627267,1999730),(138077127,1932679)],
quote90 11937 100382103740 3062954590 173736040 1503213 0 0 0 0 0 0 [rt1,rt0,rt1,rt3,rt3,rt1,rt3,rt1,rt13,rt5,(246161880,1016995),rt0,rt2,rt0,rt2,rt0,rt0,rt0,rt1,(112365629,2402635),(69025698,3995003),rt1,(203010165,1260828),(135502041,1971481),(139359724,1913352)] [rt6,rt6,rt6,rt6,rt6,rt6,(87741521,3112809),(87741521,3112809),(268288763,929572),rt3,(116394884,2312180),rt565,rt565,rt565,(116394884,2312180),rt565,rt565,rt565,(116394884,2312180),rt565,(113192824,2382900),(120336391,2236456),(120336391,2236456),(135502041,1971481),(139359724,1913352)],
quote90 11937 92787535338 6116333150 136116458 1962223 0 0 0 0 0 0 [rt0,rt6,rt0,rt14,rt10,(162239841,1624283),rt0,rt0,rt6,rt1,rt6,rt0,rt0,rt0,rt1,rt5,rt5,rt0,rt0,(101920662,2662213),(54989469,5048605),rt0,(194683793,1329608),(133310131,2004509),(137860163,1935948)] [rt751,rt751,rt751,rt751,rt751,rt751,(64072869,4315616),(64072869,4315616),rt26,rt5,(92726231,2940053),rt566,rt566,rt566,(92726231,2940053),rt566,rt566,rt566,(92726231,2940053),rt566,(90175304,3028461),(115400847,2331278),(115400847,2331278),(133310131,2004509),(137860163,1935948)],
quote90 11937 95048593469 6018029597 142777534 1861852 0 0 0 0 0 0 [rt1,rt2,rt0,rt3,rt0,rt0,rt1,rt1,rt1,rt3,rt0,rt3,rt2,rt3,rt1,rt1,rt0,rt0,rt5,(105634045,2563238),(55869219,4967526),rt3,(195205665,1325283),(133447513,2002439),(137954151,1934532)] [rt752,rt752,rt752,rt752,rt752,rt752,(65556350,4211113),(65556350,4211113),(248068035,1006224),(248068035,1006224),(94209713,2888640),rt567,rt567,rt567,(94209713,2888640),rt567,rt567,rt567,(94209713,2888640),rt567,(91617974,2978462),(115710193,2325334),(115710193,2325334),(133447513,2002439),(137954151,1934532)],
quote90 11937 95962393150 3782249910 147328037 1794677 0 0 0 0 0 0 [rt3,rt0,rt3,(275790027,903198),rt0,rt5,rt13,rt1,rt13,rt2,(234312829,1083949),rt2,rt5,rt0,rt2,rt3,rt0,rt1,rt0,(106956886,2531678),(56580560,4904733),rt3,(195627637,1321785),(133558597,2000765),(138030148,1933387)] [rt245,rt245,rt245,rt245,rt245,rt245,rt830,rt830,rt3,rt3,(95409216,2851087),rt568,rt568,rt568,(95409216,2851087),rt568,rt568,rt568,(95409216,2851087),rt568,(92784478,2938034),(115960321,2320529),(115960321,2320529),(133558597,2000765),(138030148,1933387)],
quote90 11937 92594718551 2991942705 128795140 2073945 0 0 0 0 0 0 [rt3,rt1,(312008503,775856),(241097473,1045612),(217978542,1176248),(160731622,1641517),rt1,rt1,rt3,rt2,rt0,rt1,rt0,rt1,rt1,rt3,rt2,rt2,rt0,(101569336,2672404),(53683470,5176520),rt1,(193909067,1336028),(133106185,2007582),(137720637,1938050)] [rt246,rt246,rt246,rt246,rt246,rt246,rt831,rt831,(238362971,1061063),(238362971,1061063),(90523985,3016376),rt569,rt569,rt569,(90523985,3016376),rt569,rt569,rt569,(90523985,3016376),rt569,(88033641,3102685),(114941620,2341177),(114941620,2341177),(133106185,2007582),(137720637,1938050)],
quote90 11937 98039200384 4993086512 156293420 1692231 0 0 0 0 0 0 [rt13,rt2,rt13,rt0,rt0,rt2,rt0,rt3,rt2,rt0,rt0,rt0,rt0,rt0,rt5,rt0,rt1,rt1,rt0,(109563140,2469497),(57982042,4781017),rt0,(196459005,1314895),(133777454,1997467),(138179875,1931130)] [rt753,rt753,rt753,rt753,rt753,rt753,(69119108,3989185),(69119108,3989185),rt1,rt3,(97772471,2782537),rt570,rt570,rt570,(97772471,2782537),rt570,rt570,rt570,(97772471,2782537),rt570,(95082719,2860558),(116453122,2311061),(116453122,2311061),(133777454,1997467),(138179875,1931130)]]
private theorem success : checkAll p_27_10_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17522939612202498,35993935323139824,31349931282943336,43578602308079264,26182603324605736,39903289463179992,38110285993244176,45588647446017024⟩,⟨17522938354889402,32595754151713152,26925292690993176,38534256300758656,23321820305159424,35798847996830636,31859310720663004,40872486225275920⟩,⟨17522937913601022,25312678148943196,23606814248726964,30935426288003560,21311540787777420,28951654529090768,27029800139998672,33389803471500912⟩,⟨13807307443336430,24506370109479768,23606812654676148,30176849061817100,21083681404535728,28160834144272432,27029798545947856,32731485743136708⟩,⟨11232127507190748,23018299988150696,22715946139546308,28777882507621132,19411658065535512,26827718377718700,26052564634071260,31289400650519408⟩,⟨11167391686308222,23018299401648684,20419181826573184,27625965417225032,18482165370130684,26394829337856676,24235155358033808,30082166087612688⟩,⟨9056387248569794,20812858947524428,20419179355348608,26284790215004708,17598242885264406,24606180608650540,23941616461312260,28785638741659316⟩,⟨9056386499843314,20812858198797948,18998829593274776,25600798057843192,16886420833480040,24290069721496884,22802871980387712,28041338420601440⟩,⟨3813349020054562,19672675532038400,17578478363662656,24755078238774664,13564259566858862,23317042388158272,21018117233486520,26905339708931492⟩,⟨3813348816041562,17885708960477926,17578478159649656,23946447062918060,13564259362845862,22218137077519988,21018117029473520,26241990493600752⟩,⟨3813348627565226,17885708772001590,17578477971173320,23946446874441724,13564259174369526,22218136889043652,21018116840997184,26241990305124416⟩,⟨3813345996954450,16143413933032024,17578475340562544,23158029046283432,13564256543758750,21146701779473224,21018114210386408,25595222388478840⟩,⟨3813344622671414,16143412558748988,15284285742344826,21988925153125160,12841965499342062,20776086490638988,19443098226283652,24641587893467480⟩,⟨3813344158655854,11095232106411812,10695908830459900,15984438409469228,9230516684658244,14954710388937578,14359950335078834,18705181684254608⟩,⟨1460121766,4814022180872287,4784223930501185,9598244651251706,5878188863725753,10746585990749298,10662411334105170,15530808461128716⟩]
private theorem credit : claim92 p_27_10_10_0_0 mn introIndices startCap (flat92 46784692282911320) qs92 = true := by decide +kernel
private theorem amount : price p_27_10_10_0_0 lg 46784692282911320 ≤ 84691182374151892 := by decide +kernel
theorem cert : Cert p_27_10_10_0_0 vx1 84691182374151892 := approve _ lg mn tickets _ success 46784692282911320 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_27_10_10_0_0 84691182374151892 ≤ 88619265606422905 := by decide +kernel
end p_27_10_10_0_0_v
namespace p_27_10_8_0_0_v
private def lg : Ledger := ⟨vx1,![480712447738,64517778514,694634682,393372705],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![624884060127,108455901454,24983366873,437015400],
![0,38104536253,0,0],
![1114570373841,0,0,0],
![0,0,0,631813311],
![0,0,5016511656,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,90728520620,4887205818,2061888713],
![14123827930133,650199928506,161898835203,0],
vx0,
![27564707872140,422615617359,0,0],
![22909134300221,128854410891,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1617035555119,106233320647,18469748632,464365442]
  | some i => match i.val with
    | 1 => ![339162323400,51041109131,8669967002,546762873]
    | 3 => ![738978220800,59395480719,13236652540,259662526]
    | 4 => ![579802654845,54741731620,11418553598,328538437]
    | 5 => ![1347123826538,103893901820,15386824228,562667710]
    | 7 => ![1347123826538,103893901820,15573434334,562667710]
    | 9 => ![1379015258538,112211546096,17476963557,549468654]
    | 10 => ![1347123826538,103893901820,15386824228,562667710]
    | 12 => ![1393357452949,113390716367,18185204031,543791166]
    | 13 => ![1347123826538,103893901820,16578821642,562667710]
    | 15 => ![1514378557538,116252666469,19904173971,498376246]
    | 16 => ![2054392854211,122960823223,23465231595,376216817]
    | 17 => ![1347123826538,103893901820,15954821684,562667710]
    | 18 => ![1441352770576,110570758919,16463105307,524792158]
    | 23 => ![1522628830538,112069175329,17391437529,495642878]
    | 24 => ![1342911537538,109111824780,15338711934,564631050]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(187291983,1390868),rt2,rt0,(141887851,1875258),(128282171,2083801),(94591874,2875395),rt0,rt806,rt1,rt0,(202909654,1261435),rt1,rt0,rt1,rt2,rt1,rt5,rt0,rt0,(92622260,2943656),rt300,rt3,rt538,rt130,rt87] [rt17,rt17,rt17,rt17,rt17,rt17,rt303,rt303,rt1002,rt1002,rt71,rt21,rt21,rt21,rt71,rt21,rt21,rt21,rt71,rt21,rt21,rt216,rt216,rt130,rt87],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt1,(224698128,1138278),rt0,(211080056,1215229),(190839507,1361467),(140720011,1892855),rt3,rt811,rt1,rt0,rt0,rt0,rt2,rt2,rt0,rt13,rt0,rt0,rt0,(103367402,2620248),(56411946,4919617),rt3,(193185110,1342028),rt1003,rt1004] [rt289,rt289,rt289,rt289,rt289,rt289,rt304,rt304,rt0,(189883539,1369390),rt754,rt229,rt229,rt229,rt754,rt229,rt229,rt229,rt754,rt229,(92507973,2947617),rt1005,rt1005,rt1003,rt1004],
quote90 11937 54740946090 8045946900 169532929 1540946 169532929 1540946 119793929 2246877 98005851 2775768 [(242263714,1039022),rt2,rt1,rt0,(165934042,1582070),(122355375,2197667),rt2,rt1,rt5,rt2,(217077626,1181339),rt0,rt0,rt1,rt0,rt0,rt1,rt2,rt0,(99089522,2744334),(53377487,5206489),rt1,(191385052,1356946),rt1006,rt1007] [rt290,rt290,rt290,rt290,rt290,rt290,rt1008,rt1008,rt1009,rt1009,rt755,rt230,rt230,rt230,rt755,rt230,rt230,rt230,rt755,rt230,(87531870,3120074),rt1010,rt1010,rt1006,rt1007],
quote90 11937 103892825714 5473539320 130396745 2048409 0 0 0 0 0 0 [rt2,rt5,rt5,rt2,rt26,(155422405,1702184),rt1,rt6,rt14,rt1,rt6,rt2,rt5,rt0,rt10,rt5,rt10,rt2,rt5,rt1011,rt345,rt1,rt0,rt149,rt150] [rt4,rt4,rt4,rt4,rt4,rt4,rt151,rt151,rt6,rt6,rt92,rt69,rt69,rt69,rt92,rt69,rt69,rt69,rt92,rt69,rt346,rt152,rt152,rt149,rt150],
quote90 11937 103892825714 5701290649 131978186 2024579 0 0 0 0 0 0 [rt2,rt1,rt0,rt0,rt0,rt196,rt2,rt5,rt0,rt1,rt2,rt3,rt2,rt3,rt0,rt2,rt0,rt5,rt2,(107231278,2525131),rt345,(315105021,764969),rt571,rt149,rt150] [rt4,rt4,rt4,rt4,rt4,rt4,rt151,rt151,rt362,rt362,rt92,rt69,rt69,rt69,rt92,rt69,rt69,rt69,rt92,rt69,rt346,rt152,rt152,rt149,rt150],
quote90 11937 112210763256 5066410728 148109790 1785744 0 0 0 0 0 0 [rt0,rt0,rt0,rt0,rt0,(176534924,1480018),rt0,rt1,rt0,rt1,rt0,rt0,rt5,rt3,rt1,rt0,rt3,rt0,rt3,(111710170,2418273),(59449241,4661342),(315688918,762916),(194986851,1327096),(133389911,2003307),(137914744,1935125)] [rt756,rt756,rt756,rt756,rt756,rt756,(64417483,4291340),(64417483,4291340),(200107125,1284661),(200107125,1284661),(100246542,2710773),rt572,rt572,rt572,(100246542,2710773),rt572,rt572,rt572,(100246542,2710773),rt572,(97488728,2790768),(115580488,2327826),(115580488,2327826),(133389911,2003307),(137914744,1935125)],
quote90 11937 103892825714 5796428687 130396745 2048409 0 0 0 0 0 0 [rt6,rt1,rt1,rt1,rt0,rt6,rt1,rt0,rt0,rt5,rt0,rt6,rt1,rt0,rt1,rt0,rt1,rt2,rt2,rt1011,rt345,rt0,rt0,rt149,rt150] [rt4,rt4,rt4,rt4,rt4,rt4,rt151,rt151,rt2,rt362,rt92,rt69,rt69,rt69,rt92,rt69,rt69,rt69,rt92,rt69,rt346,rt152,rt152,rt149,rt150],
quote90 11937 113389927051 4841969665 154111827 1717160 0 0 0 0 0 0 [rt0,rt2,rt0,rt1,rt1,rt0,rt1,rt0,rt0,rt5,(248376677,1004480),rt1,rt3,rt2,rt0,rt0,rt5,rt1,rt0,(113376618,2378515),(59722658,4639712),rt0,(195149044,1325752),rt1012,rt1013] [rt291,rt291,rt291,rt291,rt291,rt291,rt1014,rt1014,rt0,rt0,rt757,rt195,rt195,rt195,rt757,rt195,rt195,rt195,rt757,rt195,rt195,rt1015,rt1015,rt1012,rt1013],
quote90 11937 103892825714 5886154935 140498418 1896194 0 0 0 0 0 0 [rt1,rt10,rt5,rt2,rt6,rt78,rt6,rt10,rt10,rt2,rt10,rt2,rt2,rt5,rt2,rt5,rt2,rt2,rt1,(109596895,2468692),rt345,rt2,rt571,rt149,rt150] [rt4,rt4,rt4,rt4,rt4,rt4,rt151,rt151,rt0,rt362,rt92,rt69,rt69,rt69,rt92,rt69,rt69,rt69,rt92,rt69,rt346,rt152,rt152,rt149,rt150],
quote90 11937 116251874632 4668805994 168679368 1550700 0 0 0 0 0 0 [rt6,rt2,rt5,rt10,rt0,(201052199,1276829),rt1,rt6,rt0,rt5,rt0,rt1,rt6,rt2,rt14,rt0,rt2,rt5,rt6,(117421253,2292461),(62029754,4459542),rt1,(196517626,1314410),rt1016,rt1017] [rt292,rt292,rt292,rt292,rt292,rt292,rt1018,rt1018,rt10,rt5,rt758,rt231,rt231,rt231,rt758,rt231,rt231,rt231,rt758,rt231,(101720420,2668021),rt1019,rt1019,rt1016,rt1017],
quote90 11937 122960035272 1716286281 198857823 1295015 0 0 0 0 0 0 [rt3,rt1,rt3,rt1,rt5,rt0,rt0,rt1,rt5,rt0,rt0,rt0,rt2,rt0,rt1,rt1,rt1,rt1,rt0,(125800212,2131484),(72324371,3808436),rt13,(202624453,1263799),rt1020,rt1021] [rt293,rt293,rt293,rt293,rt293,rt293,rt1022,rt1022,(243445024,1032347),(243445024,1032347),rt759,rt232,rt232,rt232,rt759,rt232,rt232,rt232,rt759,rt232,(118602202,2269773),rt1023,rt1023,rt1020,rt1021],
quote90 11937 103892825714 5750287353 135210282 1975877 0 0 0 0 0 0 [rt1,rt10,rt1,rt6,rt14,rt27,rt2,rt0,rt5,rt0,rt1,rt0,rt0,rt0,rt1,rt6,rt1,rt1,rt0,(108128660,2503721),rt345,rt0,rt571,rt149,rt150] [rt4,rt4,rt4,rt4,rt4,rt4,rt151,rt151,rt362,rt0,rt92,rt69,rt69,rt69,rt92,rt69,rt69,rt69,rt92,rt69,rt346,rt152,rt152,rt149,rt150],
quote90 11937 110569975868 5502722292 139517771 1910971 0 0 0 0 0 0 [rt2,rt0,rt0,rt1,rt1,(166293931,1577958),rt1,rt5,rt3,rt3,rt2,rt0,rt2,rt3,rt3,rt3,rt2,rt0,rt0,(109324621,2475188),(60637623,4567331),rt3,(195691806,1321254),(133575489,2000511),(138041704,1933212)] [rt760,rt760,rt760,rt760,rt760,rt760,(66421396,4157205),(66421396,4157205),rt1,(204107236,1254629),(102250455,2652647),rt573,rt573,rt573,(102250455,2652647),rt573,rt573,rt573,(102250455,2652647),rt573,(99437513,2734240),(115998357,2319798),(115998357,2319798),(133575489,2000511),(138041704,1933212)],
quote90 11937 112068369187 2894538271 147384993 1794026 0 0 0 0 0 0 [rt3,rt0,rt3,rt2,rt1,rt0,rt3,(261572815,953185),rt0,rt0,rt2,rt1,rt1,rt2,rt0,rt2,rt5,rt2,rt1,(111508932,2423074),(62187036,4448462),rt1,(196610927,1313636),rt1024,rt1025] [rt294,rt294,rt294,rt294,rt294,rt294,rt1026,rt1026,(209322586,1225159),rt1,rt761,rt233,rt233,rt233,rt761,rt233,rt233,rt233,rt761,rt233,(101978341,2660540),rt1027,rt1027,rt1024,rt1025],
quote90 11937 109111032070 1915885317 129989013 2054553 0 0 0 0 0 0 [rt3,rt820,rt1,rt1,rt1,rt821,rt13,(239682768,1053606),rt0,rt0,rt0,rt2,rt1,rt1,rt0,rt3,rt2,rt2,rt0,(106678990,2538308),(58760978,4715789),rt1,(194578570,1330480),rt1028,rt1029] [rt111,rt111,rt111,rt111,rt111,rt111,rt1030,rt1030,rt1031,rt1031,rt762,rt234,rt234,rt234,rt762,rt234,rt234,rt234,rt762,rt234,(96360069,2823506),rt1032,rt1032,rt1028,rt1029],
quote90 11937 106232466721 4647226379 156523223 1689606 0 0 0 0 0 0 [rt1,rt5,rt0,rt1,rt5,(186563056,1396909),rt2,rt1,rt0,rt2,rt1,rt0,rt1,rt0,rt2,rt2,rt1,rt1,rt0,(114046135,2362541),(63986768,4321681),rt3,(197678538,1304788),(134098495,1992630),(138399510,1927821)] [rt38,rt38,rt38,rt38,rt38,rt38,(72068906,3822390),(72068906,3822390),(215380513,1190928),(215380513,1190928),(107897965,2509225),rt574,rt574,rt574,(107897965,2509225),rt574,rt574,rt574,(107897965,2509225),rt574,(104929658,2580044),(117176014,2297173),(117176014,2297173),(134098495,1992630),(138399510,1927821)]]
private theorem success : checkAll p_27_10_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨20505537057284024,38976532768221344,34332528728024860,46561199753160784,29165200769687260,42885886908261520,41092883438325696,48571244891098544⟩,⟨20505536849544540,35578352646368296,29907891185648288,41516854795413792,26304418799814560,38781446491485768,34841909215318140,43855084719931064⟩,⟨19883917218282092,27066751326328588,26589413019115912,33918025058392524,24294139558166380,31934253299479736,30012398910387624,36372402241889856⟩,⟨13819175429326360,26323241895572316,26589389925859188,33159426333000148,22757128998530428,31143411415455488,30012375817130900,35714063014319744⟩,⟨11414208296143952,24732680490809088,25428436760846460,31633591719002376,21013369355163696,29531336741702132,28919221302182424,34245418551683896⟩,⟨10549920804661840,24732679653057316,22625590230154192,30253408635611952,19922554760705136,28986034057257968,26802543274473184,32956102179626244⟩,⟨9114357186885604,22093263079088552,22625565997927188,28833857659768368,18888114828006084,26898843486973544,26481214961913948,31581904970887368⟩,⟨9114356759800188,22093262652003136,20936664469461576,27991282910097976,18073634597493960,26498378025897712,25149125972371012,30746085279294820⟩,⟨4136000018805769,21105418439549452,19247735923375080,26974555628328868,14503031508112590,25365906238171848,23131664740899196,29455638824302804⟩,⟨4135999405479277,19193370680223672,19247735310048588,26103927442613216,14503030894786098,24141919739768256,23131664127572704,28743077750874500⟩,⟨4135999270034761,19193370544779156,19247735174604072,26103927307168700,14503030759341582,24141919604323740,23131663992128188,28743077615429984⟩,⟨3800968607079245,17329099691410702,19247710288584920,25255040538070120,14429140234963406,22948508480354412,23131639106109036,28048306280811560⟩,⟨3800967895529113,17329098979860570,16673252630117176,23934049685410084,13641867550977408,22532255265919564,21310261228188892,26956540040757448⟩,⟨3800967641365757,11651947564700156,11524338482118594,17292962028155034,9705507434634734,16051572888329496,15555477494732002,20323490710719272⟩,⟨5834034538,4949193689829365,5445252499565643,10394440355360468,6319559040099846,11320757707935376,11764805705630950,16766004373466478⟩]
private theorem credit : claim92 p_27_10_8_0_0 mn introIndices startCap (flat92 49767292333024528) qs92 = true := by decide +kernel
private theorem amount : price p_27_10_8_0_0 lg 49767292333024528 ≤ 89924326437541125 := by decide +kernel
theorem cert : Cert p_27_10_8_0_0 vx1 89924326437541125 := approve _ lg mn tickets _ success 49767292333024528 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_27_10_8_0_0 89924326437541125 ≤ 93852409669812138 := by decide +kernel
end p_27_10_8_0_0_v
namespace p_27_11_8_0_0_v
private def lg : Ledger := ⟨vx1,![480712447738,64517778514,694634682,393372705],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![624884060127,108455901454,23489904986,1064599976],
vx0,
![1114570373841,38222195648,0,0],
![0,0,6509973542,0],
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
![0,90610861224,4887205818,0],
![14123827930133,649891994701,149186919091,2059954415],
![0,0,12711916112,0],
![27564707872140,422923551164,0,0],
![22909134300221,128854410891,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1569541240219,105684924793,17927268785,480101580]
  | some i => match i.val with
    | 1 => ![339162323400,51041109132,8669967003,546762873]
    | 3 => ![738978220800,59395480719,13236652540,259662526]
    | 4 => ![579802654845,54741731620,11418553598,328538433]
    | 5 => ![1347123826538,103893901821,15386824228,562667710]
    | 7 => ![1347123826538,103893901821,15573434335,562667710]
    | 9 => ![1369700006538,112667261505,17821334135,553156102]
    | 10 => ![1347123826538,103893901821,15386824228,562667710]
    | 12 => ![1393357452949,113273056972,18185204032,543791166]
    | 13 => ![1347123826538,103893901821,16578821642,562667710]
    | 15 => ![1514378557538,116135007074,19904173972,498376246]
    | 16 => ![2054392854211,122843163828,23465231596,382379850]
    | 17 => ![1347123826538,103893901821,15954821685,562667710]
    | 18 => ![1442271770538,110466727396,16473600652,524428326]
    | 23 => ![1522628830538,111951515934,17391437492,495642878]
    | 24 => ![1342911537538,108994165385,15338711935,564631050]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(187291983,1390868),(151041910,1752239),rt0,(141887851,1875258),(128282171,2083801),(94591874,2875395),rt2,rt806,rt0,rt2,(202909654,1261435),rt1,rt2,rt2,rt2,rt5,rt2,rt0,rt2,(92622260,2943656),rt300,rt3,rt538,rt130,rt87] [rt17,rt17,rt17,rt17,rt17,rt17,rt303,rt303,rt1002,rt1002,rt71,rt21,rt21,rt21,rt71,rt21,rt21,rt21,rt71,rt21,rt21,rt216,rt216,rt130,rt87],
quote90 11937 59394698900 8080950184 246819707 1013278 200555288 1280947 152681446 1733505 117138464 2297894 [rt0,rt1,rt2,rt0,(190839507,1361467),(140720011,1892855),rt3,rt0,rt0,rt3,rt2,rt0,rt2,rt1,rt1,rt1,rt2,rt1,rt0,(103367402,2620248),(56411946,4919617),rt3,(193185110,1342028),rt1003,rt1004] [rt289,rt289,rt289,rt289,rt289,rt289,rt304,rt304,(189883539,1369390),(189883539,1369390),rt754,rt229,rt229,rt229,rt754,rt229,rt229,rt229,rt754,rt229,(92507973,2947617),rt1005,rt1005,rt1003,rt1004],
quote90 11937 54740946090 8045946900 169532929 1540946 169532929 1540946 119793929 2246877 98005851 2775768 [rt1,(195373951,1323888),rt2,(183533102,1422020),(165934042,1582070),(122355375,2197667),rt0,(205286129,1247968),rt0,rt5,rt1,rt0,rt1,rt1,rt1,rt0,rt1,rt0,rt0,(99089522,2744334),(53377487,5206489),rt3,(191385052,1356946),rt1006,rt1007] [rt290,rt290,rt290,rt290,rt290,rt290,rt1008,rt1008,rt1009,rt1009,rt755,rt230,rt230,rt230,rt755,rt230,rt230,rt230,rt755,rt230,(87531870,3120074),rt1010,rt1010,rt1006,rt1007],
quote90 11937 103892825714 5473539320 130396745 2048409 0 0 0 0 0 0 [rt10,rt6,rt14,rt5,rt14,rt5,rt0,rt6,rt6,rt2,rt5,rt0,rt10,rt3,rt5,rt6,rt5,rt6,rt6,rt1011,rt345,rt3,rt571,rt149,rt150] [rt4,rt4,rt4,rt4,rt4,rt4,rt151,rt151,rt6,rt10,rt92,rt70,rt70,rt70,rt92,rt70,rt70,rt70,rt92,rt70,rt346,rt152,rt152,rt149,rt150],
quote90 11937 103892825714 5701290649 131978186 2024579 0 0 0 0 0 0 [rt0,rt0,rt5,rt2,rt1,rt196,rt0,rt0,rt1,rt0,rt2,rt3,rt0,rt3,rt1,rt2,rt2,rt2,rt0,(107231278,2525131),rt345,rt1,rt571,rt149,rt150] [rt4,rt4,rt4,rt4,rt4,rt4,rt151,rt151,rt362,rt362,rt92,rt70,rt70,rt70,rt92,rt70,rt70,rt70,rt92,rt70,rt346,rt152,rt152,rt149,rt150],
quote90 11937 112666453194 5049793132 151028184 1752396 0 0 0 0 0 0 [rt5,rt0,rt0,rt1,rt2,(180013413,1451189),rt2,rt2,rt2,rt13,rt0,rt3,rt0,rt3,rt3,rt2,rt3,rt5,rt3,(112520454,2398941),(59271661,4675390),rt1,(194881510,1327969),(133362180,2003725),(137895772,1935411)] [rt763,rt763,rt763,rt763,rt763,rt763,(64118037,4312434),(64118037,4312434),(199509388,1289615),rt0,(99947097,2719459),rt513,rt513,rt513,(99947097,2719459),rt513,rt513,rt513,(99947097,2719459),rt513,rt513,(115518046,2329026),(115518046,2329026),(133362180,2003725),(137895772,1935411)],
quote90 11937 103892825714 5796428687 130396745 2048409 0 0 0 0 0 0 [rt10,rt0,rt1,rt2,rt2,rt6,rt0,rt2,rt1,rt0,rt0,rt6,rt1,rt1,rt1,rt1,rt2,rt2,rt0,rt1011,rt345,rt0,rt2,rt149,rt150] [rt4,rt4,rt4,rt4,rt4,rt4,rt151,rt151,rt0,rt0,rt92,rt70,rt70,rt70,rt92,rt70,rt70,rt70,rt92,rt70,rt346,rt152,rt152,rt149,rt150],
quote90 11937 113272267656 4846441171 154111827 1717160 0 0 0 0 0 0 [rt2,rt1,rt0,rt0,rt2,rt0,rt0,rt0,rt0,rt0,(248376677,1004480),rt1,rt1,rt1,rt2,rt0,rt0,rt3,rt0,(113376618,2378515),(59722658,4639712),rt3,(195149044,1325752),rt1012,rt1013] [rt291,rt291,rt291,rt291,rt291,rt291,rt1014,rt1014,(201027449,1277034),(201027449,1277034),rt757,rt195,rt195,rt195,rt757,rt195,rt195,rt195,rt757,rt195,rt195,rt1015,rt1015,rt1012,rt1013],
quote90 11937 103892825714 5886154935 140498418 1896194 0 0 0 0 0 0 [rt0,rt6,rt6,rt6,rt26,rt78,rt2,rt5,rt0,rt0,rt6,rt6,rt0,rt6,rt0,rt6,rt6,rt0,rt5,(109596895,2468692),rt345,rt2,rt571,rt149,rt150] [rt4,rt4,rt4,rt4,rt4,rt4,rt151,rt151,rt2,rt362,rt92,rt70,rt70,rt70,rt92,rt70,rt70,rt70,rt92,rt70,rt346,rt152,rt152,rt149,rt150],
quote90 11937 116134215236 4673340165 168679368 1550700 0 0 0 0 0 0 [rt6,rt10,rt5,rt2,rt5,rt2,rt5,rt10,rt0,rt1,rt0,rt0,rt6,rt2,rt5,rt1,rt2,rt10,rt5,(117421253,2292461),(62029754,4459542),rt3,(196517626,1314410),rt1016,rt1017] [rt292,rt292,rt292,rt292,rt292,rt292,rt1018,rt1018,rt6,rt2,rt758,rt231,rt231,rt231,rt758,rt231,rt231,rt231,rt758,rt231,(101720420,2668021),rt1019,rt1019,rt1016,rt1017],
quote90 11937 122842375876 1723304115 198857823 1295015 0 0 0 0 0 0 [rt13,rt1,rt13,rt2,rt1,rt0,rt2,rt3,rt0,rt1,rt3,rt2,rt0,rt0,rt2,rt0,rt2,rt2,rt0,(125800212,2131484),(72324371,3808436),rt3,(202624453,1263799),rt1020,rt1021] [rt293,rt293,rt293,rt293,rt293,rt293,rt1022,rt1022,rt0,(243445024,1032347),rt759,rt232,rt232,rt232,rt759,rt232,rt232,rt232,rt759,rt232,(118602202,2269773),rt1023,rt1023,rt1020,rt1021],
quote90 11937 103892825714 5750287353 135210282 1975877 0 0 0 0 0 0 [rt0,rt5,rt5,rt6,rt10,rt27,rt0,rt1,rt5,rt0,rt2,rt0,rt0,rt0,rt1,rt2,rt2,rt2,rt0,(108128660,2503721),rt345,rt2,rt571,rt149,rt150] [rt4,rt4,rt4,rt4,rt4,rt4,rt151,rt151,rt362,rt0,rt92,rt70,rt70,rt70,rt92,rt70,rt70,rt70,rt92,rt70,rt346,rt152,rt152,rt149,rt150],
quote90 11937 110465934536 5506176447 139606714 1909630 0 0 0 0 0 0 [rt0,rt3,rt1,rt1,rt1,(166399945,1576746),rt1,rt2,rt13,rt13,rt1,rt0,rt0,rt3,rt1,rt1,rt2,rt1,rt0,(109349316,2474599),(60655140,4565945),rt3,(195702197,1321167),(133578225,2000469),(138043576,1933184)] [rt764,rt764,rt764,rt764,rt764,rt764,(66450934,4155365),(66450934,4155365),rt1,(204166199,1254296),(102279993,2651790),rt575,rt575,rt575,(102279993,2651790),rt575,rt575,rt575,(102279993,2651790),rt575,(99466238,2733407),(116004517,2319680),(116004517,2319680),(133578225,2000469),(138043576,1933184)],
quote90 11937 111950709792 2901023294 147384993 1794026 0 0 0 0 0 0 [rt3,rt0,rt1,rt0,(238238826,1061765),rt2,rt0,rt3,rt2,rt0,rt1,rt2,rt0,rt2,rt0,rt0,rt0,rt1,rt0,(111508932,2423074),(62187036,4448462),rt3,(196610927,1313636),rt1024,rt1025] [rt294,rt294,rt294,rt294,rt294,rt294,rt1026,rt1026,rt1,(209322586,1225159),rt761,rt233,rt233,rt233,rt761,rt233,rt233,rt233,rt761,rt233,(101978341,2660540),rt1027,rt1027,rt1024,rt1025],
quote90 11937 108993372675 1923550966 129989013 2054553 0 0 0 0 0 0 [rt3,rt820,rt1,rt1,rt1,rt821,rt3,(239682768,1053606),rt3,rt0,rt2,rt0,rt2,rt0,rt2,rt3,rt0,rt0,rt0,(106678990,2538308),(58760978,4715789),(315027899,765240),(194578570,1330480),rt1028,rt1029] [rt111,rt111,rt111,rt111,rt111,rt111,rt1030,rt1030,rt1031,rt1031,rt762,rt234,rt234,rt234,rt762,rt234,rt234,rt234,rt762,rt234,(96360069,2823506),rt1032,rt1032,rt1028,rt1029],
quote90 11937 105684004201 4101927049 151925935 1742138 0 0 0 0 0 0 [rt2,rt2,rt0,rt0,rt1,rt0,rt0,rt3,rt0,rt5,(247047113,1011993),rt2,rt2,rt3,rt5,rt0,rt0,rt0,rt0,(112769712,2392995),(63081353,4385463),rt1,(197141441,1309240),(133957105,1994760),(138302780,1929278)] [rt156,rt156,rt156,rt156,rt156,rt156,(70542147,3905786),(70542147,3905786),rt1,(212332873,1208149),(106371206,2545651),rt26,rt26,rt26,(106371206,2545651),rt26,rt26,rt26,(106371206,2545651),rt26,(103444901,2618000),(116857644,2303290),(116857644,2303290),(133957105,1994760),(138302780,1929278)]]
private theorem success : checkAll p_27_11_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨18903394584032544,37374390294969872,32730386254773388,44959057279909312,27563058296435784,41283744435010048,39490740965074224,46969102417847072⟩,⟨18903394376293064,33976210173116820,28305748712396840,39914712322162320,24702276326563088,37179304018234304,33239766742066664,42252942246679600⟩,⟨18281774745030600,25464608853077124,24987270545864460,32315882585141068,22691997084914908,30332110826228260,28410256437136168,34770259768638416⟩,⟨12217032955999560,24721099422245492,24987247452532384,31557283859673340,21154986525203620,29541268942128664,28410233343804092,34111920540992948⟩,⟨9812065822379768,23130538017044880,23826294287082272,30031449245238176,19411226881399500,27929194267937928,27317078828418224,32643276077919704⟩,⟨8947777578080241,23130536426475792,21023447003572684,28651265409030428,18320411534123644,27383890830676448,25200400047891676,31353958953044712⟩,⟨7512213960225005,20491119852427972,21023422771266616,27231714433107788,17285971601345514,25296700260312960,24879071735253380,29979761744226780⟩,⟨7512213533104269,20491119425307236,19334521242765676,26389139683402072,16471491370798068,24896234799201808,23546982745675116,29143942052598912⟩,⟨2533856792020094,19503275212763788,17645592696589414,25372412401543204,12900888281326916,23763763011386180,21529521514113536,27853495597517136⟩,⟨2533856178693542,17591227453437946,17645592083262862,24501784215827492,12900887668000364,22539776512982528,21529520900786984,27140934524088768⟩,⟨2533856043144974,17591227317889378,17645591947714294,24501784080278924,12900887532451796,22539776377433960,21529520765238416,27140934388540200⟩,⟨2198825379746199,15726956464077652,17645567061251878,23652897310737076,12826997007630360,21346365253021368,21529495878776000,26446163053478516⟩,⟨2198823319039603,15726954403371056,15071108053627668,22331905108920576,12039722974487898,20930110689430052,19708116651699392,25354395464267944⟩,⟨2198823069305147,10049802992639520,9922193910057984,15690817456094426,8103362862574124,14449428316268882,13953332922671398,18721346138658648⟩,⟨10047461494,4749446278917255,4781371607453097,9530807838908858,5582578821344298,10382498241386044,10363940381335900,15163859801377648⟩]
private theorem credit : claim92 p_27_11_8_0_0 mn introIndices startCap (flat92 48165149861003048) qs92 = true := by decide +kernel
private theorem amount : price p_27_11_8_0_0 lg 48165149861003048 ≤ 88321152159228904 := by decide +kernel
theorem cert : Cert p_27_11_8_0_0 vx1 88321152159228904 := approve _ lg mn tickets _ success 48165149861003048 qs92 credit amount (by decide +kernel)
theorem total : totalFee p_27_11_8_0_0 88321152159228904 ≤ 92100248204349973 := by decide +kernel
end p_27_11_8_0_0_v

end
end Band78A1.Early80

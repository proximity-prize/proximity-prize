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

section Prof_p_30_8_8_0_0
def p_30_8_8_0_0 : Profile := ⟨HS124, ML293, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_30_8_8_0_0_seedTab (i : ℕ) : Mass := ML294.getD i (fun _ => 0)
private theorem p_30_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_8_8_0_0.cutWeight 0) i k = p_30_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_30_8_8_0_0.cutWeight 0) p_30_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_30_8_8_0_0_seedLimit_eq : p_30_8_8_0_0.seedLimit = 1574458649 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_30_8_8_0_0.cutWeight 0) p_30_8_8_0_0.history p_30_8_8_0_0_seedTab p_30_8_8_0_0_seedRun]; decide +kernel
private def p_30_8_8_0_0_pointTab (i : ℕ) : Mass := ML295.getD i (fun _ => 0)
private theorem p_30_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_8_8_0_0.cutWeight 2) i k = p_30_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_30_8_8_0_0.cutWeight 2) p_30_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_30_8_8_0_0_pointLimit_eq : p_30_8_8_0_0.pointLimit = 1012171416347 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_30_8_8_0_0.cutWeight 2) (fun _ => p_30_8_8_0_0.initialMass) p_30_8_8_0_0_pointTab p_30_8_8_0_0_pointRun]; decide +kernel
theorem p_30_8_8_0_0_valid : p_30_8_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_30_8_8_0_0 W18 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_30_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_30_8_8_0_0
section Prof_p_31_0_0_0_0
def p_31_0_0_0_0 : Profile := ⟨HS218, ML447, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_31_0_0_0_0_seedTab (i : ℕ) : Mass := ML96.getD i (fun _ => 0)
private theorem p_31_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_0_0_0_0.cutWeight 0) i k = p_31_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_0_0_0_0.cutWeight 0) p_31_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_0_0_0_0_seedLimit_eq : p_31_0_0_0_0.seedLimit = 1586400106 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_0_0_0_0.cutWeight 0) p_31_0_0_0_0.history p_31_0_0_0_0_seedTab p_31_0_0_0_0_seedRun]; decide +kernel
private def p_31_0_0_0_0_pointTab (i : ℕ) : Mass := ML97.getD i (fun _ => 0)
private theorem p_31_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_0_0_0_0.cutWeight 2) i k = p_31_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_0_0_0_0.cutWeight 2) p_31_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_0_0_0_0_pointLimit_eq : p_31_0_0_0_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_0_0_0_0.cutWeight 2) (fun _ => p_31_0_0_0_0.initialMass) p_31_0_0_0_0_pointTab p_31_0_0_0_0_pointRun]; decide +kernel
theorem p_31_0_0_0_0_valid : p_31_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_0_0_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_0_0_0_0
section Prof_p_31_11_0_0_0
def p_31_11_0_0_0 : Profile := ⟨HS311, ML83, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_31_11_0_0_0_seedTab (i : ℕ) : Mass := ML84.getD i (fun _ => 0)
private theorem p_31_11_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_0_0_0.cutWeight 0) i k = p_31_11_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_11_0_0_0.cutWeight 0) p_31_11_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_11_0_0_0_seedLimit_eq : p_31_11_0_0_0.seedLimit = 1454293218 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_11_0_0_0.cutWeight 0) p_31_11_0_0_0.history p_31_11_0_0_0_seedTab p_31_11_0_0_0_seedRun]; decide +kernel
private def p_31_11_0_0_0_pointTab (i : ℕ) : Mass := ML85.getD i (fun _ => 0)
private theorem p_31_11_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_0_0_0.cutWeight 2) i k = p_31_11_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_11_0_0_0.cutWeight 2) p_31_11_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_11_0_0_0_pointLimit_eq : p_31_11_0_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_11_0_0_0.cutWeight 2) (fun _ => p_31_11_0_0_0.initialMass) p_31_11_0_0_0_pointTab p_31_11_0_0_0_pointRun]; decide +kernel
theorem p_31_11_0_0_0_valid : p_31_11_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_11_0_0_0 W19 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_11_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_11_0_0_0
section Prof_p_31_11_1_0_0
def p_31_11_1_0_0 : Profile := ⟨HS31, ML83, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_31_11_1_0_0_seedTab (i : ℕ) : Mass := ML84.getD i (fun _ => 0)
private theorem p_31_11_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_1_0_0.cutWeight 0) i k = p_31_11_1_0_0_seedTab i k := running_eq_table_fast 25 (p_31_11_1_0_0.cutWeight 0) p_31_11_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_11_1_0_0_seedLimit_eq : p_31_11_1_0_0.seedLimit = 1454293218 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_11_1_0_0.cutWeight 0) p_31_11_1_0_0.history p_31_11_1_0_0_seedTab p_31_11_1_0_0_seedRun]; decide +kernel
private def p_31_11_1_0_0_pointTab (i : ℕ) : Mass := ML85.getD i (fun _ => 0)
private theorem p_31_11_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_1_0_0.cutWeight 2) i k = p_31_11_1_0_0_pointTab i k := running_eq_table_fast 25 (p_31_11_1_0_0.cutWeight 2) p_31_11_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_11_1_0_0_pointLimit_eq : p_31_11_1_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_11_1_0_0.cutWeight 2) (fun _ => p_31_11_1_0_0.initialMass) p_31_11_1_0_0_pointTab p_31_11_1_0_0_pointRun]; decide +kernel
theorem p_31_11_1_0_0_valid : p_31_11_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_11_1_0_0 W19 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_11_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_11_1_0_0
section Prof_p_31_11_8_0_0
def p_31_11_8_0_0 : Profile := ⟨HS125, ML296, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_31_11_8_0_0_seedTab (i : ℕ) : Mass := ML297.getD i (fun _ => 0)
private theorem p_31_11_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_8_0_0.cutWeight 0) i k = p_31_11_8_0_0_seedTab i k := running_eq_table_fast 25 (p_31_11_8_0_0.cutWeight 0) p_31_11_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_11_8_0_0_seedLimit_eq : p_31_11_8_0_0.seedLimit = 1431128215 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_11_8_0_0.cutWeight 0) p_31_11_8_0_0.history p_31_11_8_0_0_seedTab p_31_11_8_0_0_seedRun]; decide +kernel
private def p_31_11_8_0_0_pointTab (i : ℕ) : Mass := ML298.getD i (fun _ => 0)
private theorem p_31_11_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_8_0_0.cutWeight 2) i k = p_31_11_8_0_0_pointTab i k := running_eq_table_fast 25 (p_31_11_8_0_0.cutWeight 2) p_31_11_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_11_8_0_0_pointLimit_eq : p_31_11_8_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_11_8_0_0.cutWeight 2) (fun _ => p_31_11_8_0_0.initialMass) p_31_11_8_0_0_pointTab p_31_11_8_0_0_pointRun]; decide +kernel
theorem p_31_11_8_0_0_valid : p_31_11_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_11_8_0_0 W18 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_11_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_11_8_0_0
section Prof_p_31_11_9_0_0
def p_31_11_9_0_0 : Profile := ⟨HS219, ML296, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_31_11_9_0_0_seedTab (i : ℕ) : Mass := ML297.getD i (fun _ => 0)
private theorem p_31_11_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_9_0_0.cutWeight 0) i k = p_31_11_9_0_0_seedTab i k := running_eq_table_fast 25 (p_31_11_9_0_0.cutWeight 0) p_31_11_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_11_9_0_0_seedLimit_eq : p_31_11_9_0_0.seedLimit = 1431128215 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_11_9_0_0.cutWeight 0) p_31_11_9_0_0.history p_31_11_9_0_0_seedTab p_31_11_9_0_0_seedRun]; decide +kernel
private def p_31_11_9_0_0_pointTab (i : ℕ) : Mass := ML298.getD i (fun _ => 0)
private theorem p_31_11_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_9_0_0.cutWeight 2) i k = p_31_11_9_0_0_pointTab i k := running_eq_table_fast 25 (p_31_11_9_0_0.cutWeight 2) p_31_11_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_11_9_0_0_pointLimit_eq : p_31_11_9_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_11_9_0_0.cutWeight 2) (fun _ => p_31_11_9_0_0.initialMass) p_31_11_9_0_0_pointTab p_31_11_9_0_0_pointRun]; decide +kernel
theorem p_31_11_9_0_0_valid : p_31_11_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_11_9_0_0 W18 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_11_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_11_9_0_0
section Prof_p_31_13_9_0_0
def p_31_13_9_0_0 : Profile := ⟨HS312, ML566, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_31_13_9_0_0_seedTab (i : ℕ) : Mass := ML294.getD i (fun _ => 0)
private theorem p_31_13_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_13_9_0_0.cutWeight 0) i k = p_31_13_9_0_0_seedTab i k := running_eq_table_fast 25 (p_31_13_9_0_0.cutWeight 0) p_31_13_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_13_9_0_0_seedLimit_eq : p_31_13_9_0_0.seedLimit = 1540632181 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_13_9_0_0.cutWeight 0) p_31_13_9_0_0.history p_31_13_9_0_0_seedTab p_31_13_9_0_0_seedRun]; decide +kernel
private def p_31_13_9_0_0_pointTab (i : ℕ) : Mass := ML295.getD i (fun _ => 0)
private theorem p_31_13_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_13_9_0_0.cutWeight 2) i k = p_31_13_9_0_0_pointTab i k := running_eq_table_fast 25 (p_31_13_9_0_0.cutWeight 2) p_31_13_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_13_9_0_0_pointLimit_eq : p_31_13_9_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_13_9_0_0.cutWeight 2) (fun _ => p_31_13_9_0_0.initialMass) p_31_13_9_0_0_pointTab p_31_13_9_0_0_pointRun]; decide +kernel
theorem p_31_13_9_0_0_valid : p_31_13_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_13_9_0_0 W18 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_13_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_13_9_0_0
section Prof_p_31_15_11_0_0
def p_31_15_11_0_0 : Profile := ⟨HS32, ML86, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_31_15_11_0_0_seedTab (i : ℕ) : Mass := ML87.getD i (fun _ => 0)
private theorem p_31_15_11_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_15_11_0_0.cutWeight 0) i k = p_31_15_11_0_0_seedTab i k := running_eq_table_fast 25 (p_31_15_11_0_0.cutWeight 0) p_31_15_11_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_15_11_0_0_seedLimit_eq : p_31_15_11_0_0.seedLimit = 1271214981 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_15_11_0_0.cutWeight 0) p_31_15_11_0_0.history p_31_15_11_0_0_seedTab p_31_15_11_0_0_seedRun]; decide +kernel
private def p_31_15_11_0_0_pointTab (i : ℕ) : Mass := ML88.getD i (fun _ => 0)
private theorem p_31_15_11_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_15_11_0_0.cutWeight 2) i k = p_31_15_11_0_0_pointTab i k := running_eq_table_fast 25 (p_31_15_11_0_0.cutWeight 2) p_31_15_11_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_15_11_0_0_pointLimit_eq : p_31_15_11_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_15_11_0_0.cutWeight 2) (fun _ => p_31_15_11_0_0.initialMass) p_31_15_11_0_0_pointTab p_31_15_11_0_0_pointRun]; decide +kernel
theorem p_31_15_11_0_0_valid : p_31_15_11_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_15_11_0_0 W20 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_15_11_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_15_11_0_0
section Prof_p_31_15_15_0_0
def p_31_15_15_0_0 : Profile := ⟨HS126, ML299, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_31_15_15_0_0_seedTab (i : ℕ) : Mass := ML300.getD i (fun _ => 0)
private theorem p_31_15_15_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_15_15_0_0.cutWeight 0) i k = p_31_15_15_0_0_seedTab i k := running_eq_table_fast 25 (p_31_15_15_0_0.cutWeight 0) p_31_15_15_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_15_15_0_0_seedLimit_eq : p_31_15_15_0_0.seedLimit = 1252353681 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_15_15_0_0.cutWeight 0) p_31_15_15_0_0.history p_31_15_15_0_0_seedTab p_31_15_15_0_0_seedRun]; decide +kernel
private def p_31_15_15_0_0_pointTab (i : ℕ) : Mass := ML301.getD i (fun _ => 0)
private theorem p_31_15_15_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_15_15_0_0.cutWeight 2) i k = p_31_15_15_0_0_pointTab i k := running_eq_table_fast 25 (p_31_15_15_0_0.cutWeight 2) p_31_15_15_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_15_15_0_0_pointLimit_eq : p_31_15_15_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_15_15_0_0.cutWeight 2) (fun _ => p_31_15_15_0_0.initialMass) p_31_15_15_0_0_pointTab p_31_15_15_0_0_pointRun]; decide +kernel
theorem p_31_15_15_0_0_valid : p_31_15_15_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_15_15_0_0 W20 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_15_15_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_15_15_0_0
section Prof_p_31_15_7_0_0
def p_31_15_7_0_0 : Profile := ⟨HS220, ML448, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_31_15_7_0_0_seedTab (i : ℕ) : Mass := ML449.getD i (fun _ => 0)
private theorem p_31_15_7_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_15_7_0_0.cutWeight 0) i k = p_31_15_7_0_0_seedTab i k := running_eq_table_fast 25 (p_31_15_7_0_0.cutWeight 0) p_31_15_7_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_15_7_0_0_seedLimit_eq : p_31_15_7_0_0.seedLimit = 1279244956 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_15_7_0_0.cutWeight 0) p_31_15_7_0_0.history p_31_15_7_0_0_seedTab p_31_15_7_0_0_seedRun]; decide +kernel
private def p_31_15_7_0_0_pointTab (i : ℕ) : Mass := ML450.getD i (fun _ => 0)
private theorem p_31_15_7_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_15_7_0_0.cutWeight 2) i k = p_31_15_7_0_0_pointTab i k := running_eq_table_fast 25 (p_31_15_7_0_0.cutWeight 2) p_31_15_7_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_15_7_0_0_pointLimit_eq : p_31_15_7_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_15_7_0_0.cutWeight 2) (fun _ => p_31_15_7_0_0.initialMass) p_31_15_7_0_0_pointTab p_31_15_7_0_0_pointRun]; decide +kernel
theorem p_31_15_7_0_0_valid : p_31_15_7_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_15_7_0_0 W25 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_15_7_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_15_7_0_0
section Prof_p_31_16_0_0_0
def p_31_16_0_0_0 : Profile := ⟨HS313, ML567, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def p_31_16_0_0_0_seedTab (i : ℕ) : Mass := ML90.getD i (fun _ => 0)
private theorem p_31_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_16_0_0_0.cutWeight 0) i k = p_31_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_16_0_0_0.cutWeight 0) p_31_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_16_0_0_0_seedLimit_eq : p_31_16_0_0_0.seedLimit = 1577268130 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_16_0_0_0.cutWeight 0) p_31_16_0_0_0.history p_31_16_0_0_0_seedTab p_31_16_0_0_0_seedRun]; decide +kernel
private def p_31_16_0_0_0_pointTab (i : ℕ) : Mass := ML91.getD i (fun _ => 0)
private theorem p_31_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_16_0_0_0.cutWeight 2) i k = p_31_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_16_0_0_0.cutWeight 2) p_31_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_16_0_0_0_pointLimit_eq : p_31_16_0_0_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_16_0_0_0.cutWeight 2) (fun _ => p_31_16_0_0_0.initialMass) p_31_16_0_0_0_pointTab p_31_16_0_0_0_pointRun]; decide +kernel
theorem p_31_16_0_0_0_valid : p_31_16_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_16_0_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_16_0_0_0
section Prof_p_31_17_0_0_0
def p_31_17_0_0_0 : Profile := ⟨HS33, ML89, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def p_31_17_0_0_0_seedTab (i : ℕ) : Mass := ML90.getD i (fun _ => 0)
private theorem p_31_17_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_17_0_0_0.cutWeight 0) i k = p_31_17_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_17_0_0_0.cutWeight 0) p_31_17_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_17_0_0_0_seedLimit_eq : p_31_17_0_0_0.seedLimit = 1572277010 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_17_0_0_0.cutWeight 0) p_31_17_0_0_0.history p_31_17_0_0_0_seedTab p_31_17_0_0_0_seedRun]; decide +kernel
private def p_31_17_0_0_0_pointTab (i : ℕ) : Mass := ML91.getD i (fun _ => 0)
private theorem p_31_17_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_17_0_0_0.cutWeight 2) i k = p_31_17_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_17_0_0_0.cutWeight 2) p_31_17_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_17_0_0_0_pointLimit_eq : p_31_17_0_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_17_0_0_0.cutWeight 2) (fun _ => p_31_17_0_0_0.initialMass) p_31_17_0_0_0_pointTab p_31_17_0_0_0_pointRun]; decide +kernel
theorem p_31_17_0_0_0_valid : p_31_17_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_17_0_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_17_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_17_0_0_0
section Prof_p_31_17_17_0_0
def p_31_17_17_0_0 : Profile := ⟨HS127, ML302, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def p_31_17_17_0_0_seedTab (i : ℕ) : Mass := ML303.getD i (fun _ => 0)
private theorem p_31_17_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_17_17_0_0.cutWeight 0) i k = p_31_17_17_0_0_seedTab i k := running_eq_table_fast 25 (p_31_17_17_0_0.cutWeight 0) p_31_17_17_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_17_17_0_0_seedLimit_eq : p_31_17_17_0_0.seedLimit = 1563513886 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_17_17_0_0.cutWeight 0) p_31_17_17_0_0.history p_31_17_17_0_0_seedTab p_31_17_17_0_0_seedRun]; decide +kernel
private def p_31_17_17_0_0_pointTab (i : ℕ) : Mass := ML304.getD i (fun _ => 0)
private theorem p_31_17_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_17_17_0_0.cutWeight 2) i k = p_31_17_17_0_0_pointTab i k := running_eq_table_fast 25 (p_31_17_17_0_0.cutWeight 2) p_31_17_17_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_17_17_0_0_pointLimit_eq : p_31_17_17_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_17_17_0_0.cutWeight 2) (fun _ => p_31_17_17_0_0.initialMass) p_31_17_17_0_0_pointTab p_31_17_17_0_0_pointRun]; decide +kernel
theorem p_31_17_17_0_0_valid : p_31_17_17_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_17_17_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_17_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_17_17_0_0
section Prof_p_31_19_0_0_0
def p_31_19_0_0_0 : Profile := ⟨HS221, ML305, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def p_31_19_0_0_0_seedTab (i : ℕ) : Mass := ML306.getD i (fun _ => 0)
private theorem p_31_19_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_0_0_0.cutWeight 0) i k = p_31_19_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_19_0_0_0.cutWeight 0) p_31_19_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_19_0_0_0_seedLimit_eq : p_31_19_0_0_0.seedLimit = 1458644296 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_19_0_0_0.cutWeight 0) p_31_19_0_0_0.history p_31_19_0_0_0_seedTab p_31_19_0_0_0_seedRun]; decide +kernel
private def p_31_19_0_0_0_pointTab (i : ℕ) : Mass := ML307.getD i (fun _ => 0)
private theorem p_31_19_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_0_0_0.cutWeight 2) i k = p_31_19_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_19_0_0_0.cutWeight 2) p_31_19_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_19_0_0_0_pointLimit_eq : p_31_19_0_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_19_0_0_0.cutWeight 2) (fun _ => p_31_19_0_0_0.initialMass) p_31_19_0_0_0_pointTab p_31_19_0_0_0_pointRun]; decide +kernel
theorem p_31_19_0_0_0_valid : p_31_19_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_19_0_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_19_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_19_0_0_0
section Prof_p_31_19_16_0_0
def p_31_19_16_0_0 : Profile := ⟨HS314, ML92, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def p_31_19_16_0_0_seedTab (i : ℕ) : Mass := ML93.getD i (fun _ => 0)
private theorem p_31_19_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_16_0_0.cutWeight 0) i k = p_31_19_16_0_0_seedTab i k := running_eq_table_fast 25 (p_31_19_16_0_0.cutWeight 0) p_31_19_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_19_16_0_0_seedLimit_eq : p_31_19_16_0_0.seedLimit = 1449881172 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_19_16_0_0.cutWeight 0) p_31_19_16_0_0.history p_31_19_16_0_0_seedTab p_31_19_16_0_0_seedRun]; decide +kernel
private def p_31_19_16_0_0_pointTab (i : ℕ) : Mass := ML94.getD i (fun _ => 0)
private theorem p_31_19_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_16_0_0.cutWeight 2) i k = p_31_19_16_0_0_pointTab i k := running_eq_table_fast 25 (p_31_19_16_0_0.cutWeight 2) p_31_19_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_19_16_0_0_pointLimit_eq : p_31_19_16_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_19_16_0_0.cutWeight 2) (fun _ => p_31_19_16_0_0.initialMass) p_31_19_16_0_0_pointTab p_31_19_16_0_0_pointRun]; decide +kernel
theorem p_31_19_16_0_0_valid : p_31_19_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_19_16_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_19_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_19_16_0_0
section Prof_p_31_19_17_0_0
def p_31_19_17_0_0 : Profile := ⟨HS34, ML92, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def p_31_19_17_0_0_seedTab (i : ℕ) : Mass := ML93.getD i (fun _ => 0)
private theorem p_31_19_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_17_0_0.cutWeight 0) i k = p_31_19_17_0_0_seedTab i k := running_eq_table_fast 25 (p_31_19_17_0_0.cutWeight 0) p_31_19_17_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_19_17_0_0_seedLimit_eq : p_31_19_17_0_0.seedLimit = 1449881172 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_19_17_0_0.cutWeight 0) p_31_19_17_0_0.history p_31_19_17_0_0_seedTab p_31_19_17_0_0_seedRun]; decide +kernel
private def p_31_19_17_0_0_pointTab (i : ℕ) : Mass := ML94.getD i (fun _ => 0)
private theorem p_31_19_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_17_0_0.cutWeight 2) i k = p_31_19_17_0_0_pointTab i k := running_eq_table_fast 25 (p_31_19_17_0_0.cutWeight 2) p_31_19_17_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_19_17_0_0_pointLimit_eq : p_31_19_17_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_19_17_0_0.cutWeight 2) (fun _ => p_31_19_17_0_0.initialMass) p_31_19_17_0_0_pointTab p_31_19_17_0_0_pointRun]; decide +kernel
theorem p_31_19_17_0_0_valid : p_31_19_17_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_19_17_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_19_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_19_17_0_0
section Prof_p_31_19_1_0_0
def p_31_19_1_0_0 : Profile := ⟨HS128, ML305, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def p_31_19_1_0_0_seedTab (i : ℕ) : Mass := ML306.getD i (fun _ => 0)
private theorem p_31_19_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_1_0_0.cutWeight 0) i k = p_31_19_1_0_0_seedTab i k := running_eq_table_fast 25 (p_31_19_1_0_0.cutWeight 0) p_31_19_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_19_1_0_0_seedLimit_eq : p_31_19_1_0_0.seedLimit = 1458644296 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_19_1_0_0.cutWeight 0) p_31_19_1_0_0.history p_31_19_1_0_0_seedTab p_31_19_1_0_0_seedRun]; decide +kernel
private def p_31_19_1_0_0_pointTab (i : ℕ) : Mass := ML307.getD i (fun _ => 0)
private theorem p_31_19_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_1_0_0.cutWeight 2) i k = p_31_19_1_0_0_pointTab i k := running_eq_table_fast 25 (p_31_19_1_0_0.cutWeight 2) p_31_19_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_19_1_0_0_pointLimit_eq : p_31_19_1_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_19_1_0_0.cutWeight 2) (fun _ => p_31_19_1_0_0.initialMass) p_31_19_1_0_0_pointTab p_31_19_1_0_0_pointRun]; decide +kernel
theorem p_31_19_1_0_0_valid : p_31_19_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_19_1_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_19_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_19_1_0_0
section Prof_p_31_19_3_0_0
def p_31_19_3_0_0 : Profile := ⟨HS222, ML451, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def p_31_19_3_0_0_seedTab (i : ℕ) : Mass := ML147.getD i (fun _ => 0)
private theorem p_31_19_3_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_3_0_0.cutWeight 0) i k = p_31_19_3_0_0_seedTab i k := running_eq_table_fast 25 (p_31_19_3_0_0.cutWeight 0) p_31_19_3_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_19_3_0_0_seedLimit_eq : p_31_19_3_0_0.seedLimit = 1319460558 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_19_3_0_0.cutWeight 0) p_31_19_3_0_0.history p_31_19_3_0_0_seedTab p_31_19_3_0_0_seedRun]; decide +kernel
private def p_31_19_3_0_0_pointTab (i : ℕ) : Mass := ML148.getD i (fun _ => 0)
private theorem p_31_19_3_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_3_0_0.cutWeight 2) i k = p_31_19_3_0_0_pointTab i k := running_eq_table_fast 25 (p_31_19_3_0_0.cutWeight 2) p_31_19_3_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_19_3_0_0_pointLimit_eq : p_31_19_3_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_19_3_0_0.cutWeight 2) (fun _ => p_31_19_3_0_0.initialMass) p_31_19_3_0_0_pointTab p_31_19_3_0_0_pointRun]; decide +kernel
theorem p_31_19_3_0_0_valid : p_31_19_3_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_19_3_0_0 W26 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_19_3_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_19_3_0_0
section Prof_p_31_1_0_0_0
def p_31_1_0_0_0 : Profile := ⟨HS315, ML95, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_31_1_0_0_0_seedTab (i : ℕ) : Mass := ML96.getD i (fun _ => 0)
private theorem p_31_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_1_0_0_0.cutWeight 0) i k = p_31_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_1_0_0_0.cutWeight 0) p_31_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_1_0_0_0_seedLimit_eq : p_31_1_0_0_0.seedLimit = 1581408986 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_1_0_0_0.cutWeight 0) p_31_1_0_0_0.history p_31_1_0_0_0_seedTab p_31_1_0_0_0_seedRun]; decide +kernel
private def p_31_1_0_0_0_pointTab (i : ℕ) : Mass := ML97.getD i (fun _ => 0)
private theorem p_31_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_1_0_0_0.cutWeight 2) i k = p_31_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_1_0_0_0.cutWeight 2) p_31_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_1_0_0_0_pointLimit_eq : p_31_1_0_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_1_0_0_0.cutWeight 2) (fun _ => p_31_1_0_0_0.initialMass) p_31_1_0_0_0_pointTab p_31_1_0_0_0_pointRun]; decide +kernel
theorem p_31_1_0_0_0_valid : p_31_1_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_1_0_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_1_0_0_0
section Prof_p_31_1_1_0_0
def p_31_1_1_0_0 : Profile := ⟨HS35, ML95, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_31_1_1_0_0_seedTab (i : ℕ) : Mass := ML96.getD i (fun _ => 0)
private theorem p_31_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_1_1_0_0.cutWeight 0) i k = p_31_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_31_1_1_0_0.cutWeight 0) p_31_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_1_1_0_0_seedLimit_eq : p_31_1_1_0_0.seedLimit = 1581408986 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_1_1_0_0.cutWeight 0) p_31_1_1_0_0.history p_31_1_1_0_0_seedTab p_31_1_1_0_0_seedRun]; decide +kernel
private def p_31_1_1_0_0_pointTab (i : ℕ) : Mass := ML97.getD i (fun _ => 0)
private theorem p_31_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_1_1_0_0.cutWeight 2) i k = p_31_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_31_1_1_0_0.cutWeight 2) p_31_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_1_1_0_0_pointLimit_eq : p_31_1_1_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_1_1_0_0.cutWeight 2) (fun _ => p_31_1_1_0_0.initialMass) p_31_1_1_0_0_pointTab p_31_1_1_0_0_pointRun]; decide +kernel
theorem p_31_1_1_0_0_valid : p_31_1_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_1_1_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_1_1_0_0
section Prof_p_31_20_0_0_0
def p_31_20_0_0_0 : Profile := ⟨HS129, ML308, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def p_31_20_0_0_0_seedTab (i : ℕ) : Mass := ML90.getD i (fun _ => 0)
private theorem p_31_20_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_20_0_0_0.cutWeight 0) i k = p_31_20_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_20_0_0_0.cutWeight 0) p_31_20_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_20_0_0_0_seedLimit_eq : p_31_20_0_0_0.seedLimit = 1572228190 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_20_0_0_0.cutWeight 0) p_31_20_0_0_0.history p_31_20_0_0_0_seedTab p_31_20_0_0_0_seedRun]; decide +kernel
private def p_31_20_0_0_0_pointTab (i : ℕ) : Mass := ML91.getD i (fun _ => 0)
private theorem p_31_20_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_20_0_0_0.cutWeight 2) i k = p_31_20_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_20_0_0_0.cutWeight 2) p_31_20_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_20_0_0_0_pointLimit_eq : p_31_20_0_0_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_20_0_0_0.cutWeight 2) (fun _ => p_31_20_0_0_0.initialMass) p_31_20_0_0_0_pointTab p_31_20_0_0_0_pointRun]; decide +kernel
theorem p_31_20_0_0_0_valid : p_31_20_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_20_0_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_20_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_20_0_0_0
section Prof_p_31_21_0_0_0
def p_31_21_0_0_0 : Profile := ⟨HS223, ML452, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def p_31_21_0_0_0_seedTab (i : ℕ) : Mass := ML90.getD i (fun _ => 0)
private theorem p_31_21_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_21_0_0_0.cutWeight 0) i k = p_31_21_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_21_0_0_0.cutWeight 0) p_31_21_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_21_0_0_0_seedLimit_eq : p_31_21_0_0_0.seedLimit = 1567237070 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_21_0_0_0.cutWeight 0) p_31_21_0_0_0.history p_31_21_0_0_0_seedTab p_31_21_0_0_0_seedRun]; decide +kernel
private def p_31_21_0_0_0_pointTab (i : ℕ) : Mass := ML91.getD i (fun _ => 0)
private theorem p_31_21_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_21_0_0_0.cutWeight 2) i k = p_31_21_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_21_0_0_0.cutWeight 2) p_31_21_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_21_0_0_0_pointLimit_eq : p_31_21_0_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_21_0_0_0.cutWeight 2) (fun _ => p_31_21_0_0_0.initialMass) p_31_21_0_0_0_pointTab p_31_21_0_0_0_pointRun]; decide +kernel
theorem p_31_21_0_0_0_valid : p_31_21_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_21_0_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_21_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_21_0_0_0
section Prof_p_31_24_0_0_0
def p_31_24_0_0_0 : Profile := ⟨HS316, ML568, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def p_31_24_0_0_0_seedTab (i : ℕ) : Mass := ML310.getD i (fun _ => 0)
private theorem p_31_24_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_24_0_0_0.cutWeight 0) i k = p_31_24_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_24_0_0_0.cutWeight 0) p_31_24_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_24_0_0_0_seedLimit_eq : p_31_24_0_0_0.seedLimit = 1564128176 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_24_0_0_0.cutWeight 0) p_31_24_0_0_0.history p_31_24_0_0_0_seedTab p_31_24_0_0_0_seedRun]; decide +kernel
private def p_31_24_0_0_0_pointTab (i : ℕ) : Mass := ML311.getD i (fun _ => 0)
private theorem p_31_24_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_24_0_0_0.cutWeight 2) i k = p_31_24_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_24_0_0_0.cutWeight 2) p_31_24_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_24_0_0_0_pointLimit_eq : p_31_24_0_0_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_24_0_0_0.cutWeight 2) (fun _ => p_31_24_0_0_0.initialMass) p_31_24_0_0_0_pointTab p_31_24_0_0_0_pointRun]; decide +kernel
theorem p_31_24_0_0_0_valid : p_31_24_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_24_0_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_24_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_24_0_0_0
section Prof_p_31_24_8_0_0
def p_31_24_8_0_0 : Profile := ⟨HS36, ML98, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def p_31_24_8_0_0_seedTab (i : ℕ) : Mass := ML81.getD i (fun _ => 0)
private theorem p_31_24_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_24_8_0_0.cutWeight 0) i k = p_31_24_8_0_0_seedTab i k := running_eq_table_fast 25 (p_31_24_8_0_0.cutWeight 0) p_31_24_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_24_8_0_0_seedLimit_eq : p_31_24_8_0_0.seedLimit = 1548660245 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_24_8_0_0.cutWeight 0) p_31_24_8_0_0.history p_31_24_8_0_0_seedTab p_31_24_8_0_0_seedRun]; decide +kernel
private def p_31_24_8_0_0_pointTab (i : ℕ) : Mass := ML82.getD i (fun _ => 0)
private theorem p_31_24_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_24_8_0_0.cutWeight 2) i k = p_31_24_8_0_0_pointTab i k := running_eq_table_fast 25 (p_31_24_8_0_0.cutWeight 2) p_31_24_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_24_8_0_0_pointLimit_eq : p_31_24_8_0_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_24_8_0_0.cutWeight 2) (fun _ => p_31_24_8_0_0.initialMass) p_31_24_8_0_0_pointTab p_31_24_8_0_0_pointRun]; decide +kernel
theorem p_31_24_8_0_0_valid : p_31_24_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_24_8_0_0 W18 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_24_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_24_8_0_0
section Prof_p_31_25_0_0_0
def p_31_25_0_0_0 : Profile := ⟨HS130, ML309, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def p_31_25_0_0_0_seedTab (i : ℕ) : Mass := ML310.getD i (fun _ => 0)
private theorem p_31_25_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_25_0_0_0.cutWeight 0) i k = p_31_25_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_25_0_0_0.cutWeight 0) p_31_25_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_25_0_0_0_seedLimit_eq : p_31_25_0_0_0.seedLimit = 1559137056 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_25_0_0_0.cutWeight 0) p_31_25_0_0_0.history p_31_25_0_0_0_seedTab p_31_25_0_0_0_seedRun]; decide +kernel
private def p_31_25_0_0_0_pointTab (i : ℕ) : Mass := ML311.getD i (fun _ => 0)
private theorem p_31_25_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_25_0_0_0.cutWeight 2) i k = p_31_25_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_25_0_0_0.cutWeight 2) p_31_25_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_25_0_0_0_pointLimit_eq : p_31_25_0_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_25_0_0_0.cutWeight 2) (fun _ => p_31_25_0_0_0.initialMass) p_31_25_0_0_0_pointTab p_31_25_0_0_0_pointRun]; decide +kernel
theorem p_31_25_0_0_0_valid : p_31_25_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_25_0_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_25_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_25_0_0_0
section Prof_p_31_25_25_0_0
def p_31_25_25_0_0 : Profile := ⟨HS224, ML453, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def p_31_25_25_0_0_seedTab (i : ℕ) : Mass := ML454.getD i (fun _ => 0)
private theorem p_31_25_25_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_25_25_0_0.cutWeight 0) i k = p_31_25_25_0_0_seedTab i k := running_eq_table_fast 25 (p_31_25_25_0_0.cutWeight 0) p_31_25_25_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_25_25_0_0_seedLimit_eq : p_31_25_25_0_0.seedLimit = 1538868604 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_25_25_0_0.cutWeight 0) p_31_25_25_0_0.history p_31_25_25_0_0_seedTab p_31_25_25_0_0_seedRun]; decide +kernel
private def p_31_25_25_0_0_pointTab (i : ℕ) : Mass := ML455.getD i (fun _ => 0)
private theorem p_31_25_25_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_25_25_0_0.cutWeight 2) i k = p_31_25_25_0_0_pointTab i k := running_eq_table_fast 25 (p_31_25_25_0_0.cutWeight 2) p_31_25_25_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_25_25_0_0_pointLimit_eq : p_31_25_25_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_25_25_0_0.cutWeight 2) (fun _ => p_31_25_25_0_0.initialMass) p_31_25_25_0_0_pointTab p_31_25_25_0_0_pointRun]; decide +kernel
theorem p_31_25_25_0_0_valid : p_31_25_25_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_25_25_0_0 W10 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_25_25_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_25_25_0_0
section Prof_p_31_25_8_0_0
def p_31_25_8_0_0 : Profile := ⟨HS317, ML569, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def p_31_25_8_0_0_seedTab (i : ℕ) : Mass := ML81.getD i (fun _ => 0)
private theorem p_31_25_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_25_8_0_0.cutWeight 0) i k = p_31_25_8_0_0_seedTab i k := running_eq_table_fast 25 (p_31_25_8_0_0.cutWeight 0) p_31_25_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_25_8_0_0_seedLimit_eq : p_31_25_8_0_0.seedLimit = 1543669125 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_25_8_0_0.cutWeight 0) p_31_25_8_0_0.history p_31_25_8_0_0_seedTab p_31_25_8_0_0_seedRun]; decide +kernel
private def p_31_25_8_0_0_pointTab (i : ℕ) : Mass := ML82.getD i (fun _ => 0)
private theorem p_31_25_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_25_8_0_0.cutWeight 2) i k = p_31_25_8_0_0_pointTab i k := running_eq_table_fast 25 (p_31_25_8_0_0.cutWeight 2) p_31_25_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_25_8_0_0_pointLimit_eq : p_31_25_8_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_25_8_0_0.cutWeight 2) (fun _ => p_31_25_8_0_0.initialMass) p_31_25_8_0_0_pointTab p_31_25_8_0_0_pointRun]; decide +kernel
theorem p_31_25_8_0_0_valid : p_31_25_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_25_8_0_0 W18 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_25_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_25_8_0_0
section Prof_p_31_27_24_0_0
def p_31_27_24_0_0 : Profile := ⟨HS37, ML99, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def p_31_27_24_0_0_seedTab (i : ℕ) : Mass := ML100.getD i (fun _ => 0)
private theorem p_31_27_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_27_24_0_0.cutWeight 0) i k = p_31_27_24_0_0_seedTab i k := running_eq_table_fast 25 (p_31_27_24_0_0.cutWeight 0) p_31_27_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_27_24_0_0_seedLimit_eq : p_31_27_24_0_0.seedLimit = 1424138970 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_27_24_0_0.cutWeight 0) p_31_27_24_0_0.history p_31_27_24_0_0_seedTab p_31_27_24_0_0_seedRun]; decide +kernel
private def p_31_27_24_0_0_pointTab (i : ℕ) : Mass := ML101.getD i (fun _ => 0)
private theorem p_31_27_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_27_24_0_0.cutWeight 2) i k = p_31_27_24_0_0_pointTab i k := running_eq_table_fast 25 (p_31_27_24_0_0.cutWeight 2) p_31_27_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_27_24_0_0_pointLimit_eq : p_31_27_24_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_27_24_0_0.cutWeight 2) (fun _ => p_31_27_24_0_0.initialMass) p_31_27_24_0_0_pointTab p_31_27_24_0_0_pointRun]; decide +kernel
theorem p_31_27_24_0_0_valid : p_31_27_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_27_24_0_0 W10 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_27_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_27_24_0_0
section Prof_p_31_27_3_0_0
def p_31_27_3_0_0 : Profile := ⟨HS131, ML312, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def p_31_27_3_0_0_seedTab (i : ℕ) : Mass := ML153.getD i (fun _ => 0)
private theorem p_31_27_3_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_27_3_0_0.cutWeight 0) i k = p_31_27_3_0_0_seedTab i k := running_eq_table_fast 25 (p_31_27_3_0_0.cutWeight 0) p_31_27_3_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_27_3_0_0_seedLimit_eq : p_31_27_3_0_0.seedLimit = 1306320604 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_27_3_0_0.cutWeight 0) p_31_27_3_0_0.history p_31_27_3_0_0_seedTab p_31_27_3_0_0_seedRun]; decide +kernel
private def p_31_27_3_0_0_pointTab (i : ℕ) : Mass := ML154.getD i (fun _ => 0)
private theorem p_31_27_3_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_27_3_0_0.cutWeight 2) i k = p_31_27_3_0_0_pointTab i k := running_eq_table_fast 25 (p_31_27_3_0_0.cutWeight 2) p_31_27_3_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_27_3_0_0_pointLimit_eq : p_31_27_3_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_27_3_0_0.cutWeight 2) (fun _ => p_31_27_3_0_0.initialMass) p_31_27_3_0_0_pointTab p_31_27_3_0_0_pointRun]; decide +kernel
theorem p_31_27_3_0_0_valid : p_31_27_3_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_27_3_0_0 W26 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_27_3_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_27_3_0_0
section Prof_p_31_31_0_0_0
def p_31_31_0_0_0 : Profile := ⟨HS225, ML456, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def p_31_31_0_0_0_seedTab (i : ℕ) : Mass := ML156.getD i (fun _ => 0)
private theorem p_31_31_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_0_0_0.cutWeight 0) i k = p_31_31_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_0_0_0.cutWeight 0) p_31_31_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_0_0_0_seedLimit_eq : p_31_31_0_0_0.seedLimit = 1430677702 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_0_0_0.cutWeight 0) p_31_31_0_0_0.history p_31_31_0_0_0_seedTab p_31_31_0_0_0_seedRun]; decide +kernel
private def p_31_31_0_0_0_pointTab (i : ℕ) : Mass := ML157.getD i (fun _ => 0)
private theorem p_31_31_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_0_0_0.cutWeight 2) i k = p_31_31_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_0_0_0.cutWeight 2) p_31_31_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_0_0_0_pointLimit_eq : p_31_31_0_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_0_0_0.cutWeight 2) (fun _ => p_31_31_0_0_0.initialMass) p_31_31_0_0_0_pointTab p_31_31_0_0_0_pointRun]; decide +kernel
theorem p_31_31_0_0_0_valid : p_31_31_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_0_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_0_0_0
section Prof_p_31_31_11_0_0
def p_31_31_11_0_0 : Profile := ⟨HS318, ML570, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def p_31_31_11_0_0_seedTab (i : ℕ) : Mass := ML352.getD i (fun _ => 0)
private theorem p_31_31_11_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_11_0_0.cutWeight 0) i k = p_31_31_11_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_11_0_0.cutWeight 0) p_31_31_11_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_11_0_0_seedLimit_eq : p_31_31_11_0_0.seedLimit = 1269026257 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_11_0_0.cutWeight 0) p_31_31_11_0_0.history p_31_31_11_0_0_seedTab p_31_31_11_0_0_seedRun]; decide +kernel
private def p_31_31_11_0_0_pointTab (i : ℕ) : Mass := ML353.getD i (fun _ => 0)
private theorem p_31_31_11_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_11_0_0.cutWeight 2) i k = p_31_31_11_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_11_0_0.cutWeight 2) p_31_31_11_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_11_0_0_pointLimit_eq : p_31_31_11_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_11_0_0.cutWeight 2) (fun _ => p_31_31_11_0_0.initialMass) p_31_31_11_0_0_pointTab p_31_31_11_0_0_pointRun]; decide +kernel
theorem p_31_31_11_0_0_valid : p_31_31_11_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_11_0_0 W20 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_11_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_11_0_0
section Prof_p_31_31_15_0_0
def p_31_31_15_0_0 : Profile := ⟨HS38, ML102, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def p_31_31_15_0_0_seedTab (i : ℕ) : Mass := ML103.getD i (fun _ => 0)
private theorem p_31_31_15_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_15_0_0.cutWeight 0) i k = p_31_31_15_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_15_0_0.cutWeight 0) p_31_31_15_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_15_0_0_seedLimit_eq : p_31_31_15_0_0.seedLimit = 1250164957 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_15_0_0.cutWeight 0) p_31_31_15_0_0.history p_31_31_15_0_0_seedTab p_31_31_15_0_0_seedRun]; decide +kernel
private def p_31_31_15_0_0_pointTab (i : ℕ) : Mass := ML104.getD i (fun _ => 0)
private theorem p_31_31_15_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_15_0_0.cutWeight 2) i k = p_31_31_15_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_15_0_0.cutWeight 2) p_31_31_15_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_15_0_0_pointLimit_eq : p_31_31_15_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_15_0_0.cutWeight 2) (fun _ => p_31_31_15_0_0.initialMass) p_31_31_15_0_0_pointTab p_31_31_15_0_0_pointRun]; decide +kernel
theorem p_31_31_15_0_0_valid : p_31_31_15_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_15_0_0 W20 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_15_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_15_0_0
section Prof_p_31_31_16_0_0
def p_31_31_16_0_0 : Profile := ⟨HS132, ML313, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def p_31_31_16_0_0_seedTab (i : ℕ) : Mass := ML159.getD i (fun _ => 0)
private theorem p_31_31_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_16_0_0.cutWeight 0) i k = p_31_31_16_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_16_0_0.cutWeight 0) p_31_31_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_16_0_0_seedLimit_eq : p_31_31_16_0_0.seedLimit = 1421832398 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_16_0_0.cutWeight 0) p_31_31_16_0_0.history p_31_31_16_0_0_seedTab p_31_31_16_0_0_seedRun]; decide +kernel
private def p_31_31_16_0_0_pointTab (i : ℕ) : Mass := ML160.getD i (fun _ => 0)
private theorem p_31_31_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_16_0_0.cutWeight 2) i k = p_31_31_16_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_16_0_0.cutWeight 2) p_31_31_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_16_0_0_pointLimit_eq : p_31_31_16_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_16_0_0.cutWeight 2) (fun _ => p_31_31_16_0_0.initialMass) p_31_31_16_0_0_pointTab p_31_31_16_0_0_pointRun]; decide +kernel
theorem p_31_31_16_0_0_valid : p_31_31_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_16_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_16_0_0
section Prof_p_31_31_17_0_0
def p_31_31_17_0_0 : Profile := ⟨HS226, ML313, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def p_31_31_17_0_0_seedTab (i : ℕ) : Mass := ML159.getD i (fun _ => 0)
private theorem p_31_31_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_17_0_0.cutWeight 0) i k = p_31_31_17_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_17_0_0.cutWeight 0) p_31_31_17_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_17_0_0_seedLimit_eq : p_31_31_17_0_0.seedLimit = 1421832398 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_17_0_0.cutWeight 0) p_31_31_17_0_0.history p_31_31_17_0_0_seedTab p_31_31_17_0_0_seedRun]; decide +kernel
private def p_31_31_17_0_0_pointTab (i : ℕ) : Mass := ML160.getD i (fun _ => 0)
private theorem p_31_31_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_17_0_0.cutWeight 2) i k = p_31_31_17_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_17_0_0.cutWeight 2) p_31_31_17_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_17_0_0_pointLimit_eq : p_31_31_17_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_17_0_0.cutWeight 2) (fun _ => p_31_31_17_0_0.initialMass) p_31_31_17_0_0_pointTab p_31_31_17_0_0_pointRun]; decide +kernel
theorem p_31_31_17_0_0_valid : p_31_31_17_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_17_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_17_0_0
section Prof_p_31_31_23_0_0
def p_31_31_23_0_0 : Profile := ⟨HS319, ML571, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def p_31_31_23_0_0_seedTab (i : ℕ) : Mass := ML572.getD i (fun _ => 0)
private theorem p_31_31_23_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_23_0_0.cutWeight 0) i k = p_31_31_23_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_23_0_0.cutWeight 0) p_31_31_23_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_23_0_0_seedLimit_eq : p_31_31_23_0_0.seedLimit = 1261610776 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_23_0_0.cutWeight 0) p_31_31_23_0_0.history p_31_31_23_0_0_seedTab p_31_31_23_0_0_seedRun]; decide +kernel
private def p_31_31_23_0_0_pointTab (i : ℕ) : Mass := ML573.getD i (fun _ => 0)
private theorem p_31_31_23_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_23_0_0.cutWeight 2) i k = p_31_31_23_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_23_0_0.cutWeight 2) p_31_31_23_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_23_0_0_pointLimit_eq : p_31_31_23_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_23_0_0.cutWeight 2) (fun _ => p_31_31_23_0_0.initialMass) p_31_31_23_0_0_pointTab p_31_31_23_0_0_pointRun]; decide +kernel
theorem p_31_31_23_0_0_valid : p_31_31_23_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_23_0_0 W26 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_23_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_23_0_0
section Prof_p_31_31_27_0_0
def p_31_31_27_0_0 : Profile := ⟨HS39, ML105, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def p_31_31_27_0_0_seedTab (i : ℕ) : Mass := ML106.getD i (fun _ => 0)
private theorem p_31_31_27_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_27_0_0.cutWeight 0) i k = p_31_31_27_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_27_0_0.cutWeight 0) p_31_31_27_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_27_0_0_seedLimit_eq : p_31_31_27_0_0.seedLimit = 1264225736 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_27_0_0.cutWeight 0) p_31_31_27_0_0.history p_31_31_27_0_0_seedTab p_31_31_27_0_0_seedRun]; decide +kernel
private def p_31_31_27_0_0_pointTab (i : ℕ) : Mass := ML107.getD i (fun _ => 0)
private theorem p_31_31_27_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_27_0_0.cutWeight 2) i k = p_31_31_27_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_27_0_0.cutWeight 2) p_31_31_27_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_27_0_0_pointLimit_eq : p_31_31_27_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_27_0_0.cutWeight 2) (fun _ => p_31_31_27_0_0.initialMass) p_31_31_27_0_0_pointTab p_31_31_27_0_0_pointRun]; decide +kernel
theorem p_31_31_27_0_0_valid : p_31_31_27_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_27_0_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_27_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_27_0_0
section Prof_p_31_31_30_0_0
def p_31_31_30_0_0 : Profile := ⟨HS133, ML0, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def p_31_31_30_0_0_seedTab (i : ℕ) : Mass := ML1.getD i (fun _ => 0)
private theorem p_31_31_30_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_30_0_0.cutWeight 0) i k = p_31_31_30_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_30_0_0.cutWeight 0) p_31_31_30_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_30_0_0_seedLimit_eq : p_31_31_30_0_0.seedLimit = 1245364436 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_30_0_0.cutWeight 0) p_31_31_30_0_0.history p_31_31_30_0_0_seedTab p_31_31_30_0_0_seedRun]; decide +kernel
private def p_31_31_30_0_0_pointTab (i : ℕ) : Mass := ML2.getD i (fun _ => 0)
private theorem p_31_31_30_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_30_0_0.cutWeight 2) i k = p_31_31_30_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_30_0_0.cutWeight 2) p_31_31_30_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_30_0_0_pointLimit_eq : p_31_31_30_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_30_0_0.cutWeight 2) (fun _ => p_31_31_30_0_0.initialMass) p_31_31_30_0_0_pointTab p_31_31_30_0_0_pointRun]; decide +kernel
theorem p_31_31_30_0_0_valid : p_31_31_30_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_30_0_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_30_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_30_0_0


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
private def vx3:Vec:=![0,30116033668,0,303547141]
private def vx4:Vec:=![482621246039,37037720009,1425446510,272923400]
private def vx5:Vec:=![77414909839,24675086942,0,332436242]
private def vx6:Vec:=![1164446074752,92503952590,14324133014,512602741]
private def vx7:Vec:=![1515229168906,101591303942,15341267816,477363501]
private def vx8:Vec:=![112371998364,45634216425,0,418635165]
private def vx9:Vec:=![26577749408261,0,0,0]
private def vx10:Vec:=![0,0,0,1363705759]
private def vx11:Vec:=![1515229173178,101591036182,15341267243,477363501]
private def vx12:Vec:=![1164446109953,92503946808,14324132447,512602741]
private def vx13:Vec:=![1164446109953,92504100622,14324132831,512602741]
private def vx14:Vec:=![0,21483328443,0,353035080]
private def vx15:Vec:=![1515229173178,101591036182,15341267816,477363501]
private def vx16:Vec:=![1515229173178,101591203387,15341267817,477363501]
private def vx17:Vec:=![1515229173178,101591102565,15341267396,477363501]
private def vx18:Vec:=![1164446074752,92504018972,14324132594,512602741]
private def vx19:Vec:=![1164446074752,92504018973,14324132594,512602741]
private def vx20:Vec:=![1515229173178,101591266259,15341267242,477363501]
private def vx21:Vec:=![1515229173178,101591266260,15341267242,477363501]
private def vx22:Vec:=![1515229184446,101591006747,15341267816,477363203]
private def vx23:Vec:=![1515229184445,101591011677,15341267816,477363203]
private def vx24:Vec:=![1515229171244,101591203387,15341267817,477364264]
private def vx25:Vec:=![1515229171244,101591203387,15341267816,477364264]
private def vx26:Vec:=![1515229168906,101591102565,15341267396,477364264]
private def vx27:Vec:=![1164446070480,92503936971,14324132594,512602741]
private def vx28:Vec:=![1164446075309,92503930682,14324133015,512602561]
private def vx29:Vec:=![1164446075309,92504018970,14324132594,512603364]
private def vx30:Vec:=![1164446075309,92503930682,14324132593,512603364]
private def vx31:Vec:=![0,0,0,1213378495]
private def vx32:Vec:=![1164446109952,92503960328,14324132441,512602741]
private def vx33:Vec:=![1164446109952,92504220350,14324132649,512602741]
private def vx34:Vec:=![26838815956500,0,0,0]
private def vx35:Vec:=![1515229167056,101591303941,15341267451,483263909]
private def vx36:Vec:=![0,170772381823,0,0]
private def vx37:Vec:=![26707074473190,0,0,0]
private def vx38:Vec:=![0,16323588823,0,298271726]
private def vx39:Vec:=![1515229167216,101591043919,15341267451,477363346]
private def vx40:Vec:=![144364331335,45684389393,0,486881543]
private def vx41:Vec:=![26707074473190,149765683629,0,0]
private def vx42:Vec:=![36392978937528,133946748633,54039964812,0]
private def vx43:Vec:=![0,69156709910,128664863964,0]
private def vx44:Vec:=![1437387892707,71788653518,20659673516,147077361]
private def vx45:Vec:=![0,26626959952,0,326185478]
private def rt0:Nat×Nat:=(170456489,1529890)
private def rt1:Nat×Nat:=(202924386,1260898)
private def rt2:Nat×Nat:=(146945252,1798459)
private def rt3:Nat×Nat:=(129133709,2066761)
private def rt4:Nat×Nat:=(58375516,4744722)
private def rt5:Nat×Nat:=(93544212,2910746)
private def rt6:Nat×Nat:=(250671290,991188)
private def rt7:Nat×Nat:=(115173309,2334881)
private def rt8:Nat×Nat:=(87342188,3125620)
private def rt9:Nat×Nat:=(103936890,2602873)
private def rt10:Nat×Nat:=(73291532,3754372)
private def rt11:Nat×Nat:=(94698056,2870771)
private def rt12:Nat×Nat:=(79846092,3432843)
private def rt13:Nat×Nat:=(61759603,4477099)
private def rt14:Nat×Nat:=(152106445,1739503)
private def rt15:Nat×Nat:=(143212513,1854687)
private def rt16:Nat×Nat:=(124250567,2160545)
private def rt17:Nat×Nat:=(98001004,2774995)
private def rt18:Nat×Nat:=(52610033,5279919)
private def rt19:Nat×Nat:=(53571243,5185805)
private def rt20:Nat×Nat:=(134761449,1981988)
private def rt21:Nat×Nat:=(139055090,1917312)
private def rt22:Nat×Nat:=(106932191,2531434)
private def rt23:Nat×Nat:=(149525600,1768984)
private def rt24:Nat×Nat:=(95770931,2839661)
private def rt25:Nat×Nat:=(76011845,3614776)
private def rt26:Nat×Nat:=(146856485,1799796)
private def rt27:Nat×Nat:=(90234144,3025426)
private def rt28:Nat×Nat:=(59992582,4616840)
private def rt29:Nat×Nat:=(106536519,2540871)
private def rt30:Nat×Nat:=(80846704,3388309)
private def rt31:Nat×Nat:=(55343022,5012327)
private def rt32:Nat×Nat:=(119819115,2245655)
private def rt33:Nat×Nat:=(47036479,5924794)
private def rt34:Nat×Nat:=(142081186,1871728)
private def rt35:Nat×Nat:=(99473083,2732310)
private def rt36:Nat×Nat:=(327800896,720094)
private def rt37:Nat×Nat:=(29668532,9470750)
private def rt38:Nat×Nat:=(60187886,4601395)
private def rt39:Nat×Nat:=(47881041,5815068)
private def rt40:Nat×Nat:=(72289746,3809074)
private def rt41:Nat×Nat:=(143212668,1854685)
private def rt42:Nat×Nat:=(56286372,4929080)
private def rt43:Nat×Nat:=(80404011,3406370)
private def rt44:Nat×Nat:=(76242117,3603850)
private def rt45:Nat×Nat:=(68047384,4054600)
private def rt46:Nat×Nat:=(102412691,2647070)
private def rt47:Nat×Nat:=(171311318,1522807)
private def rt48:Nat×Nat:=(150249421,1760716)
private def rt49:Nat×Nat:=(90107131,3029827)
private def rt50:Nat×Nat:=(68400261,4032630)
private def rt51:Nat×Nat:=(156478065,1689566)
private def rt52:Nat×Nat:=(201748293,1270642)
private def rt53:Nat×Nat:=(134761623,1981986)
private def rt54:Nat×Nat:=(124482644,2156088)
private def rt55:Nat×Nat:=(113136710,2383454)
private def rt56:Nat×Nat:=(146256364,1808836)
private def rt57:Nat×Nat:=(106198993,2548921)
private def rt58:Nat×Nat:=(135241943,1974750)
private def rt59:Nat×Nat:=(164645125,1596273)
private def rt60:Nat×Nat:=(76783412,3578165)
private def rt61:Nat×Nat:=(114698469,2346206)
private def rt62:Nat×Nat:=(90057168,3031558)
private def rt63:Nat×Nat:=(98543788,2759256)
private def rt64:Nat×Nat:=(178117552,1466419)
private def rt65:Nat×Nat:=(59424810,4661741)
private def rt66:Nat×Nat:=(89005471,3067994)
private def rt67:Nat×Nat:=(86967603,3138598)
private def rt68:Nat×Nat:=(140117123,1901314)
private def rt69:Nat×Nat:=(72289699,3809077)
private def rt70:Nat×Nat:=(73724571,3730726)
private def rt71:Nat×Nat:=(87001813,3137412)
private def rt72:Nat×Nat:=(59251699,4675431)
private def rt73:Nat×Nat:=(75545841,3636888)
private def rt74:Nat×Nat:=(67360524,4097366)
private def rt75:Nat×Nat:=(59249900,4675573)
private def rt76:Nat×Nat:=(133334488,2003483)
private def rt77:Nat×Nat:=(73756009,3729009)
private def rt78:Nat×Nat:=(112086814,2408495)
private def rt79:Nat×Nat:=(58227580,4757776)
private def rt80:Nat×Nat:=(47805532,5824878)
private def rt81:Nat×Nat:=(203888051,1255455)
private def rt82:Nat×Nat:=(139055228,1917310)
private def rt83:Nat×Nat:=(63624533,4345769)
private def rt84:Nat×Nat:=(149906321,1764635)
private def rt85:Nat×Nat:=(156266565,1691982)
private def rt86:Nat×Nat:=(216674117,1183229)
private def rt87:Nat×Nat:=(210384130,1218760)
private def rt88:Nat×Nat:=(90935839,3001115)
private def rt89:Nat×Nat:=(69859223,3941792)
private def rt90:Nat×Nat:=(38769500,7215822)
private def rt91:Nat×Nat:=(65560194,4209457)
private def rt92:Nat×Nat:=(62955559,4392879)
private def rt93:Nat×Nat:=(134665279,1983437)
private def rt94:Nat×Nat:=(112105746,2408043)
private def rt95:Nat×Nat:=(89752077,3042128)
private def rt96:Nat×Nat:=(61774668,4476038)
private def rt97:Nat×Nat:=(80585074,3398983)
private def rt98:Nat×Nat:=(87666567,3114382)
private def rt99:Nat×Nat:=(72008859,3824412)
private def rt100:Nat×Nat:=(62665559,4413301)
private def rt101:Nat×Nat:=(53607996,5182207)
private def rt102:Nat×Nat:=(56727478,4890154)
private def rt103:Nat×Nat:=(85976924,3179014)
private def rt104:Nat×Nat:=(184935653,1409932)
private def rt105:Nat×Nat:=(72289725,3809075)
private def rt106:Nat×Nat:=(173565768,1504130)
private def rt107:Nat×Nat:=(114633409,2347758)
private def rt108:Nat×Nat:=(81384629,3366364)
private def rt109:Nat×Nat:=(68358103,4035254)
private def rt110:Nat×Nat:=(59579132,4649537)
private def rt111:Nat×Nat:=(63588416,4348312)
private def rt112:Nat×Nat:=(55526124,4996169)
private def rt113:Nat×Nat:=(77481451,3545044)
private def rt114:Nat×Nat:=(66261850,4165771)
private def rt115:Nat×Nat:=(65842341,4191890)
private def rt116:Nat×Nat:=(71765578,3837696)
private def rt117:Nat×Nat:=(123835478,2168517)
private def rt118:Nat×Nat:=(69880897,3940609)
private def rt119:Nat×Nat:=(58667912,4721598)
private def rt120:Nat×Nat:=(58226923,4757834)
private def rt121:Nat×Nat:=(53925839,5151086)
private def rt122:Nat×Nat:=(114533956,2350130)
private def rt123:Nat×Nat:=(82317674,3328299)
private def rt124:Nat×Nat:=(53659327,5177181)
private def rt125:Nat×Nat:=(132657813,2013676)
private def rt126:Nat×Nat:=(139055245,1917309)
private def rt127:Nat×Nat:=(176336329,1481176)
private def rt128:Nat×Nat:=(93877818,2899188)
private def rt129:Nat×Nat:=(98662887,2755803)
private def rt130:Nat×Nat:=(167718630,1561164)
private def rt131:Nat×Nat:=(114855172,2342469)
private def rt132:Nat×Nat:=(89772532,3041419)
private def rt133:Nat×Nat:=(97868086,2778850)
private def rt134:Nat×Nat:=(109939448,2459710)
private def rt135:Nat×Nat:=(108783242,2487286)
private def rt136:Nat×Nat:=(125108261,2144073)
private def rt137:Nat×Nat:=(109575759,2468384)
private def rt138:Nat×Nat:=(108360350,2497372)
private def rt139:Nat×Nat:=(96506143,2818342)
private def rt140:Nat×Nat:=(98561532,2758742)
private def rt141:Nat×Nat:=(148553897,1780084)
private def rt142:Nat×Nat:=(168071184,1557137)
private def rt143:Nat×Nat:=(116414563,2311042)
private def rt144:Nat×Nat:=(111320066,2426782)
private def rt145:Nat×Nat:=(133802233,1996437)
private def rt146:Nat×Nat:=(97863633,2778979)
private def rt147:Nat×Nat:=(216074136,1186619)
private def rt148:Nat×Nat:=(77774342,3531146)
private def rt149:Nat×Nat:=(68431042,4030713)
private def rt150:Nat×Nat:=(59373479,4665800)
private def rt151:Nat×Nat:=(62492961,4425455)
private def rt152:Nat×Nat:=(91742407,2973171)
private def rt153:Nat×Nat:=(192570092,1346682)
private def rt154:Nat×Nat:=(184433319,1414094)
private def rt155:Nat×Nat:=(63296991,4368835)
private def rt156:Nat×Nat:=(74690719,3677970)
private def rt157:Nat×Nat:=(74800436,3672257)
private def rt158:Nat×Nat:=(80484449,3403088)
private def rt159:Nat×Nat:=(71437844,3855592)
private def rt160:Nat×Nat:=(63243111,4372629)
private def rt161:Nat×Nat:=(75985305,3616035)
private def rt162:Nat×Nat:=(68920299,4000251)
private def rt163:Nat×Nat:=(82197540,3333200)
private def rt164:Nat×Nat:=(138742817,1922015)
private def rt165:Nat×Nat:=(78560986,3493820)
private def rt166:Nat×Nat:=(117781435,2284790)
private def rt167:Nat×Nat:=(69199738,3982853)
private def rt168:Nat×Nat:=(81956319,3343041)
private def rt169:Nat×Nat:=(166562581,1574370)
private def rt170:Nat×Nat:=(90985153,2999407)
private def rt171:Nat×Nat:=(158700086,1664183)
private def rt172:Nat×Nat:=(116615283,2307187)
private def rt173:Nat×Nat:=(111612310,2419812)
private def rt174:Nat×Nat:=(112026836,2409925)
private def rt175:Nat×Nat:=(150249559,1760714)
private def rt176:Nat×Nat:=(134497596,1985963)
private def rt177:Nat×Nat:=(176720818,1477991)
private def rt178:Nat×Nat:=(146345530,1807493)
private def rt179:Nat×Nat:=(82176856,3334044)
private def rt180:Nat×Nat:=(65150004,4238343)
private def rt181:Nat×Nat:=(34940414,8021327)
private def rt182:Nat×Nat:=(138730102,1922207)
private def rt183:Nat×Nat:=(110097702,2455936)
private def rt184:Nat×Nat:=(160962844,1638336)
private def rt185:Nat×Nat:=(231454153,1099741)
private def rt186:Nat×Nat:=(152431964,1735784)
private def rt187:Nat×Nat:=(73538811,3740870)
private def rt188:Nat×Nat:=(61530571,4495212)
private def rt189:Nat×Nat:=(83060708,3297986)
private def rt190:Nat×Nat:=(64105500,4311899)
private def rt191:Nat×Nat:=(104049256,2600193)
private def rt192:Nat×Nat:=(79463597,3450992)
private def rt193:Nat×Nat:=(74220019,3703672)
private def rt194:Nat×Nat:=(49419808,5632340)
private def rt195:Nat×Nat:=(48903462,5693656)
private def rt196:Nat×Nat:=(153606039,1722373)
private def rt197:Nat×Nat:=(55188309,5027476)
private def rt198:Nat×Nat:=(43165403,6468074)
private def rt199:Nat×Nat:=(74260108,3701483)
private def rt200:Nat×Nat:=(138615492,1923933)
private def rt201:Nat×Nat:=(97580376,2787192)
private def rt202:Nat×Nat:=(125138845,2143485)
private def rt203:Nat×Nat:=(137376956,1942590)
private def rt204:Nat×Nat:=(44428106,6279946)
private def rt205:Nat×Nat:=(151153828,1750385)
private def rt206:Nat×Nat:=(139270002,1914074)
private def rt207:Nat×Nat:=(127742446,2093481)
private def rt208:Nat×Nat:=(144836853,1830219)
private def rt209:Nat×Nat:=(105961545,2554584)
private def rt210:Nat×Nat:=(134221763,1990118)
private def rt211:Nat×Nat:=(102766700,2636805)
private def rt212:Nat×Nat:=(149906459,1764633)
private def rt213:Nat×Nat:=(210648963,1217264)
private def rt214:Nat×Nat:=(125086008,2144500)
private def rt215:Nat×Nat:=(96899583,2806933)
private def rt216:Nat×Nat:=(125198815,2142333)
private def rt217:Nat×Nat:=(124562283,2154559)
private def rt218:Nat×Nat:=(141344527,1882825)
private def rt219:Nat×Nat:=(128228147,2084153)
private def rt220:Nat×Nat:=(84087083,3256113)
private def rt221:Nat×Nat:=(143427425,1851450)
private def rt222:Nat×Nat:=(152253474,1737823)
private def rt223:Nat×Nat:=(80883928,3386791)
private def rt224:Nat×Nat:=(63620705,4346038)
private def rt225:Nat×Nat:=(132308480,2018938)
private def rt226:Nat×Nat:=(132610871,2014383)
private def rt227:Nat×Nat:=(133384428,2002731)
private def rt228:Nat×Nat:=(88733158,3077429)
private def rt229:Nat×Nat:=(225606828,1132771)
private def rt230:Nat×Nat:=(236828565,1069382)
private def rt231:Nat×Nat:=(124694479,2152020)
private def rt232:Nat×Nat:=(98306135,2766148)
private def rt233:Nat×Nat:=(178282247,1465054)
private def rt234:Nat×Nat:=(149732753,1766618)
private def rt235:Nat×Nat:=(138881522,1919926)
private def rt236:Nat×Nat:=(92867766,2934182)
private def rt237:Nat×Nat:=(134450059,1986679)
private def rt238:Nat×Nat:=(84581128,3235958)
private def rt239:Nat×Nat:=(87171816,3131523)
private def rt240:Nat×Nat:=(134876228,1980259)
private def rt241:Nat×Nat:=(146935010,1798614)
private def rt242:Nat×Nat:=(66340345,4160884)
private def rt243:Nat×Nat:=(169715551,1538353)
private def rt244:Nat×Nat:=(114982763,2339426)
private def rt245:Nat×Nat:=(160233130,1646671)
private def rt246:Nat×Nat:=(92828060,2935558)
private def rt247:Nat×Nat:=(226801536,1126022)
private def rt248:Nat×Nat:=(231454085,1099741)
private def rt249:Nat×Nat:=(91720197,2973941)
private def rt250:Nat×Nat:=(79501845,3449177)
private def rt251:Nat×Nat:=(63326855,4366732)
private def rt252:Nat×Nat:=(68547418,4023467)
private def rt253:Nat×Nat:=(90060913,3031428)
private def rt254:Nat×Nat:=(72319392,3807455)
private def rt255:Nat×Nat:=(71656024,3843678)
private def rt256:Nat×Nat:=(81022421,3381141)
private def rt257:Nat×Nat:=(57507689,4821304)
private def rt258:Nat×Nat:=(59009387,4694593)
private def rt259:Nat×Nat:=(163360397,1610949)
private def rt260:Nat×Nat:=(110446217,2447623)
private def rt261:Nat×Nat:=(68994599,3995625)
private def rt262:Nat×Nat:=(109031994,2481353)
private def rt263:Nat×Nat:=(124104744,2163346)
private def rt264:Nat×Nat:=(163609738,1608100)
private def rt265:Nat×Nat:=(104467062,2590228)
private def rt266:Nat×Nat:=(70665038,3897791)
private def rt267:Nat×Nat:=(109729880,2464708)
private def rt268:Nat×Nat:=(89823777,3039644)
private def rt269:Nat×Nat:=(70526443,3905359)
private def rt270:Nat×Nat:=(160674098,1641634)
private def rt271:Nat×Nat:=(77172567,3559700)
private def rt272:Nat×Nat:=(149672629,1767304)
private def rt273:Nat×Nat:=(79503725,3449088)
private def rt274:Nat×Nat:=(116353692,2312211)
private def rt275:Nat×Nat:=(158597390,1665357)
private def rt276:Nat×Nat:=(181835083,1435620)
private def rt277:Nat×Nat:=(136895438,1949843)
private def rt278:Nat×Nat:=(136967538,1948757)
private def rt279:Nat×Nat:=(203481957,1257749)
private def rt280:Nat×Nat:=(227320630,1123090)
private def rt281:Nat×Nat:=(80500252,3402443)
private def rt282:Nat×Nat:=(73484370,3743842)
private def rt283:Nat×Nat:=(170096628,1534000)
private def rt284:Nat×Nat:=(80989698,3382476)
private def rt285:Nat×Nat:=(74761624,3674098)
private def rt286:Nat×Nat:=(74675988,3678774)
private def rt287:Nat×Nat:=(114560542,2349496)
private def rt288:Nat×Nat:=(141350125,1882741)
private def rt289:Nat×Nat:=(159645671,1653382)
private def rt290:Nat×Nat:=(130454294,2046868)
private def rt291:Nat×Nat:=(68534391,4024278)
private def rt292:Nat×Nat:=(149600654,1768127)
private def rt293:Nat×Nat:=(149652721,1767532)
private def rt294:Nat×Nat:=(102104485,2656007)
private def rt295:Nat×Nat:=(189844333,1369264)
private def rt296:Nat×Nat:=(146231440,1809212)
private def rt297:Nat×Nat:=(59293802,4672101)
private def rt298:Nat×Nat:=(229732727,1109464)
private def rt299:Nat×Nat:=(48850576,5699936)
private def rt300:Nat×Nat:=(67453313,4091588)
private def rt301:Nat×Nat:=(58144057,4765147)
private def rt302:Nat×Nat:=(57483709,4823420)
private def rt303:Nat×Nat:=(53977759,5146003)
private def rt304:Nat×Nat:=(60956748,4540591)
private def rt305:Nat×Nat:=(76827626,3576067)
private def rt306:Nat×Nat:=(72053746,3821961)
private def rt307:Nat×Nat:=(106832207,2533819)
private def rt308:Nat×Nat:=(49934661,5571202)
private def rt309:Nat×Nat:=(50289240,5530749)
private def rt310:Nat×Nat:=(145553027,1819431)
private def rt311:Nat×Nat:=(153707671,1721212)
private def rt312:Nat×Nat:=(144479522,1835601)
private def rt313:Nat×Nat:=(152973249,1729601)
private def rt314:Nat×Nat:=(223296816,1145819)
private def rt315:Nat×Nat:=(80789577,3390640)
private def rt316:Nat×Nat:=(73450575,3745688)
private def rt317:Nat×Nat:=(80840305,3388570)
private def rt318:Nat×Nat:=(73831325,3724897)
private def rt319:Nat×Nat:=(171218382,1523577)
private def rt320:Nat×Nat:=(80848418,3388239)
private def rt321:Nat×Nat:=(73848398,3723965)
private def rt322:Nat×Nat:=(171203519,1523701)
private def rt323:Nat×Nat:=(86962132,3138821)
private def rt324:Nat×Nat:=(126115497,2124728)
private def rt325:Nat×Nat:=(125427118,2137949)
private def rt326:Nat×Nat:=(143374891,1852241)
private def rt327:Nat×Nat:=(98656950,2755975)
private def rt328:Nat×Nat:=(80604348,3398197)
private def rt329:Nat×Nat:=(87286772,3127540)
private def rt330:Nat×Nat:=(66012632,4181288)
private def rt331:Nat×Nat:=(61786933,4475175)
private def rt332:Nat×Nat:=(58312790,4750257)
private def rt333:Nat×Nat:=(74781887,3673137)
private def rt334:Nat×Nat:=(66620760,4143425)
private def rt335:Nat×Nat:=(65879783,4189559)
private def rt336:Nat×Nat:=(62841082,4400940)
private def rt337:Nat×Nat:=(68638599,4017790)
private def rt338:Nat×Nat:=(83412097,3283650)
private def rt339:Nat×Nat:=(79057309,3470270)
private def rt340:Nat×Nat:=(109799496,2463048)
private def rt341:Nat×Nat:=(66770848,4134080)
private def rt342:Nat×Nat:=(68646302,4017311)
private def rt343:Nat×Nat:=(117393991,2292231)
private def rt344:Nat×Nat:=(162136243,1624932)
private def rt345:Nat×Nat:=(58285961,4752624)
private def rt346:Nat×Nat:=(76903048,3572489)
private def rt347:Nat×Nat:=(67595622,4082728)
private def rt348:Nat×Nat:=(66931459,4124080)
private def rt349:Nat×Nat:=(63426929,4359684)
private def rt350:Nat×Nat:=(70336550,3915728)
private def rt351:Nat×Nat:=(85483061,3199162)
private def rt352:Nat×Nat:=(81287251,3370336)
private def rt353:Nat×Nat:=(116282555,2313577)
private def rt354:Nat×Nat:=(75895595,3620292)
private def rt355:Nat×Nat:=(139489145,1910773)
private def rt356:Nat×Nat:=(76406500,3596050)
private def rt357:Nat×Nat:=(76364296,3598052)
private def rt358:Nat×Nat:=(69971869,3935641)
private def rt359:Nat×Nat:=(59844646,4628539)
private def rt360:Nat×Nat:=(82249007,3331100)
private def rt361:Nat×Nat:=(82059267,3338841)
private def rt362:Nat×Nat:=(73134936,3762923)
private def rt363:Nat×Nat:=(97518583,2788984)
private def rt364:Nat×Nat:=(162415742,1621739)
private def rt365:Nat×Nat:=(70196462,3923377)
private def rt366:Nat×Nat:=(97228671,2797391)
private def rt367:Nat×Nat:=(70379469,3913384)
private def rt368:Nat×Nat:=(231454003,1099741)
private def rt369:Nat×Nat:=(81577323,3358503)
private def rt370:Nat×Nat:=(74008610,3715216)
private def rt371:Nat×Nat:=(98490783,2760793)
private def rt372:Nat×Nat:=(65146606,4238583)
private def rt373:Nat×Nat:=(57903438,4786381)
private def rt374:Nat×Nat:=(80228530,3414696)
private def rt375:Nat×Nat:=(68932082,3999518)
private def rt376:Nat×Nat:=(120027658,2241649)
private def rt377:Nat×Nat:=(109087772,2480023)
private def rt378:Nat×Nat:=(72539060,3795461)
private def rt379:Nat×Nat:=(63577816,4349059)
private def rt380:Nat×Nat:=(169020730,1546290)
private def rt381:Nat×Nat:=(229732738,1109464)
private def rt382:Nat×Nat:=(63903701,4326110)
private def rt383:Nat×Nat:=(55381836,5008902)
private def rt384:Nat×Nat:=(55918595,4961535)
private def rt385:Nat×Nat:=(116239413,2314406)
private def rt386:Nat×Nat:=(48970427,5685704)
private def rt387:Nat×Nat:=(57902718,4786444)
private def rt388:Nat×Nat:=(70215689,3922327)
private def rt389:Nat×Nat:=(135578335,1969683)
private def rt390:Nat×Nat:=(66195419,4169907)
private def rt391:Nat×Nat:=(70495880,3907028)
private def rt392:Nat×Nat:=(70637094,3899317)
private def rt393:Nat×Nat:=(65915660,4187325)
private def rt394:Nat×Nat:=(58438175,4739766)
private def rt395:Nat×Nat:=(59413152,4662663)
private def rt396:Nat×Nat:=(69903260,3939387)
private def rt397:Nat×Nat:=(65774423,4196119)
private def rt398:Nat×Nat:=(73600976,3737475)
private def rt399:Nat×Nat:=(69418846,3969211)
private def rt400:Nat×Nat:=(82766523,3309987)
private def rt401:Nat×Nat:=(73412704,3747756)
private def rt402:Nat×Nat:=(73242065,3757073)
private def rt403:Nat×Nat:=(69787586,3946252)
private def rt404:Nat×Nat:=(73575501,3738866)
private def rt405:Nat×Nat:=(65668167,4202735)
private def rt406:Nat×Nat:=(82237342,3331576)
private def rt407:Nat×Nat:=(73854255,3723645)
private def rt408:Nat×Nat:=(70876140,3886264)
private def rt409:Nat×Nat:=(81917112,3344640)
private def rt410:Nat×Nat:=(97031632,2803104)
private def rt411:Nat×Nat:=(69978466,3935281)
private def rt412:Nat×Nat:=(58577946,4728713)
private def rt413:Nat×Nat:=(208594452,1228869)
private def rt414:Nat×Nat:=(150691072,1755671)
private def rt415:Nat×Nat:=(69412958,3969577)
private def rt416:Nat×Nat:=(66352160,4160148)
private def rt417:Nat×Nat:=(82759021,3310293)
private def rt418:Nat×Nat:=(64087138,4313192)
private def rt419:Nat×Nat:=(56097483,4945749)
private def rt420:Nat×Nat:=(114589360,2348808)
private def rt421:Nat×Nat:=(58462381,4737852)
private def rt422:Nat×Nat:=(48731997,5714017)
private def rt423:Nat×Nat:=(69897694,3939691)
private def rt424:Nat×Nat:=(66683706,4139505)
private def rt425:Nat×Nat:=(134575445,1984790)
private def rt426:Nat×Nat:=(60671003,4563189)
private def rt427:Nat×Nat:=(44387632,6285677)
private def rt428:Nat×Nat:=(62985512,4390769)
private def rt429:Nat×Nat:=(53675637,5175584)
private def rt430:Nat×Nat:=(53016580,5240113)
private def rt431:Nat×Nat:=(49510149,5621612)
private def rt432:Nat×Nat:=(56438221,4915680)
private def rt433:Nat×Nat:=(72245350,3811498)
private def rt434:Nat×Nat:=(67779227,4071296)
private def rt435:Nat×Nat:=(102364199,2648476)
private def rt436:Nat×Nat:=(54032195,5140673)
private def rt437:Nat×Nat:=(45574704,6117593)
private def rt438:Nat×Nat:=(45913844,6070649)
private def rt439:Nat×Nat:=(60967728,4539723)
private def rt440:Nat×Nat:=(83947837,3261794)
private def rt441:Nat×Nat:=(82143767,3335394)
private def rt442:Nat×Nat:=(63183786,4376807)
private def rt443:Nat×Nat:=(55907069,4962552)
private def rt444:Nat×Nat:=(62717298,4409657)
private def rt445:Nat×Nat:=(71925026,3828990)
private def rt446:Nat×Nat:=(65646756,4204068)
private def rt447:Nat×Nat:=(88122138,3098598)
private def rt448:Nat×Nat:=(61427781,4503341)
private def rt449:Nat×Nat:=(133220368,2005202)
private def rt450:Nat×Nat:=(134630340,1983963)
private def rt451:Nat×Nat:=(125669615,2133291)
private def rt452:Nat×Nat:=(74292250,3699728)
private def rt453:Nat×Nat:=(48358370,5758385)
private def rt454:Nat×Nat:=(150464333,1758261)
private def rt455:Nat×Nat:=(156625094,1687886)
private def rt456:Nat×Nat:=(60016074,4614982)
private def rt457:Nat×Nat:=(94414961,2880579)
private def rt458:Nat×Nat:=(61432617,4502958)
private def rt459:Nat×Nat:=(152589935,1733980)
private def rt460:Nat×Nat:=(158079291,1671275)
private def rt461:Nat×Nat:=(84266963,3248774)
private def rt462:Nat×Nat:=(54829654,5062592)
private def rt463:Nat×Nat:=(151516430,1746243)
private def rt464:Nat×Nat:=(157344869,1679664)
private def rt465:Nat×Nat:=(73694706,3732357)
private def rt466:Nat×Nat:=(93762049,2903199)
private def rt467:Nat×Nat:=(157853665,1673852)
private def rt468:Nat×Nat:=(196391286,1315024)
private def rt469:Nat×Nat:=(153999448,1717879)
private def rt470:Nat×Nat:=(159043588,1660260)
private def rt471:Nat×Nat:=(131799459,2026606)
private def rt472:Nat×Nat:=(150672808,1755879)
private def rt473:Nat×Nat:=(150021100,1763324)
private def rt474:Nat×Nat:=(95792468,2839036)
private def rt475:Nat×Nat:=(79400792,3453972)
private def rt476:Nat×Nat:=(63510407,4353806)
private def rt477:Nat×Nat:=(68983156,3996338)
private def rt478:Nat×Nat:=(143035749,1857350)
private def rt479:Nat×Nat:=(129852853,2055928)
private def rt480:Nat×Nat:=(120297726,2236463)
private def rt481:Nat×Nat:=(131687981,2028285)
private def rt482:Nat×Nat:=(107143863,2526386)
private def rt483:Nat×Nat:=(139169869,1915583)
private def rt484:Nat×Nat:=(77876775,3526286)
private def rt485:Nat×Nat:=(123283914,2179111)
private def rt486:Nat×Nat:=(93754087,2903475)
private def rt487:Nat×Nat:=(77579096,3540411)
private def rt488:Nat×Nat:=(106296829,2546588)
private def rt489:Nat×Nat:=(82799660,3308635)
private def rt490:Nat×Nat:=(135084049,1977129)
private def rt491:Nat×Nat:=(170171092,1533150)
private def rt492:Nat×Nat:=(168343014,1554032)
private def rt493:Nat×Nat:=(106003973,2553572)
private def rt494:Nat×Nat:=(77270018,3555076)
private def rt495:Nat×Nat:=(140973827,1888409)
private def rt496:Nat×Nat:=(150838274,1753989)
private def rt497:Nat×Nat:=(76221443,3604831)
private def rt498:Nat×Nat:=(88998853,3068224)
private def rt499:Nat×Nat:=(113640142,2371447)
private def rt500:Nat×Nat:=(95476247,2848206)
private def rt501:Nat×Nat:=(87803294,3109645)
private def rt502:Nat×Nat:=(155370591,1702216)
private def rt503:Nat×Nat:=(124763411,2150696)
private def rt504:Nat×Nat:=(104779665,2582772)
private def rt505:Nat×Nat:=(123618987,2172675)
private def rt506:Nat×Nat:=(64837835,4260327)
private def rt507:Nat×Nat:=(139777636,1906428)
private def rt508:Nat×Nat:=(113482694,2375203)
private def rt509:Nat×Nat:=(30343316,9256379)
private def rt510:Nat×Nat:=(99210671,2739919)
private def rt511:Nat×Nat:=(89967961,3034648)
private def rt512:Nat×Nat:=(61556805,4493137)
private def rt513:Nat×Nat:=(30811435,9114469)
private def rt514:Nat×Nat:=(101801359,2664797)
private def rt515:Nat×Nat:=(91469659,2982621)
private def rt516:Nat×Nat:=(62506467,4424504)
private def rt517:Nat×Nat:=(98883375,2749409)
private def rt518:Nat×Nat:=(190534571,1363546)
private def rt519:Nat×Nat:=(79953067,3427767)
private def rt520:Nat×Nat:=(81432428,3364414)
private def rt521:Nat×Nat:=(91385484,2985537)
private def rt522:Nat×Nat:=(56301713,4927727)
private def rt523:Nat×Nat:=(141068516,1886983)
private def rt524:Nat×Nat:=(86396258,3161907)
private def rt525:Nat×Nat:=(110516884,2445938)
private def rt526:Nat×Nat:=(125334042,2139736)
private def rt527:Nat×Nat:=(85437955,3201002)
private def rt528:Nat×Nat:=(109276360,2475525)
private def rt529:Nat×Nat:=(76091369,3611002)
private def rt530:Nat×Nat:=(97542962,2788277)
private def rt531:Nat×Nat:=(115176420,2334821)
private def rt532:Nat×Nat:=(98110951,2771807)
private def rt533:Nat×Nat:=(119713843,2247677)
private def rt534:Nat×Nat:=(189806076,1369581)
private def rt535:Nat×Nat:=(82848545,3306641)
private def rt536:Nat×Nat:=(127285264,2102262)
private def rt537:Nat×Nat:=(105314073,2570027)
private def rt538:Nat×Nat:=(103494090,2615713)
private def rt539:Nat×Nat:=(93831349,2900798)
private def rt540:Nat×Nat:=(124463175,2156462)
private def rt541:Nat×Nat:=(132803124,2011487)
private def rt542:Nat×Nat:=(120361755,2235233)
private def rt543:Nat×Nat:=(198789773,1295153)
private def rt544:Nat×Nat:=(97727552,2782925)
private def rt545:Nat×Nat:=(82688177,3313184)
private def rt546:Nat×Nat:=(83665432,3273315)
private def rt547:Nat×Nat:=(143713293,1847143)
private def rt548:Nat×Nat:=(143563907,1849394)
private def rt549:Nat×Nat:=(148580743,1779777)
private def rt550:Nat×Nat:=(146148741,1810457)
private def rt551:Nat×Nat:=(154115220,1716557)
private def rt552:Nat×Nat:=(145223230,1824399)
private def rt553:Nat×Nat:=(146962540,1798262)
private def rt554:Nat×Nat:=(154671968,1710197)
private def rt555:Nat×Nat:=(135531954,1970382)
private def rt556:Nat×Nat:=(145098620,1826276)
private def rt557:Nat×Nat:=(126176886,2123549)
private def rt558:Nat×Nat:=(115096628,2336710)
private def rt559:Nat×Nat:=(143327292,1852958)
private def rt560:Nat×Nat:=(152184970,1738606)
private def rt561:Nat×Nat:=(152443822,1735649)
private def rt562:Nat×Nat:=(106990275,2530049)
private def rt563:Nat×Nat:=(131485562,2031334)
private def rt564:Nat×Nat:=(96486033,2818925)
private def rt565:Nat×Nat:=(120747095,2227832)
private def rt566:Nat×Nat:=(148070457,1785606)
private def rt567:Nat×Nat:=(96719562,2812153)
private def rt568:Nat×Nat:=(121136293,2220357)
private def rt569:Nat×Nat:=(108390826,2496645)
private def rt570:Nat×Nat:=(98430098,2762553)
private def rt571:Nat×Nat:=(108123560,2503020)
private def rt572:Nat×Nat:=(125063652,2144929)
private def rt573:Nat×Nat:=(102570790,2642486)
private def rt574:Nat×Nat:=(100528585,2701703)
private def rt575:Nat×Nat:=(92153628,2958924)
private def rt576:Nat×Nat:=(119340059,2254855)
private def rt577:Nat×Nat:=(49663536,5603398)
private def rt578:Nat×Nat:=(145165901,1825262)
private def rt579:Nat×Nat:=(50900109,5464727)
private def rt580:Nat×Nat:=(130966055,2039160)
private def rt581:Nat×Nat:=(102984446,2630491)
private def rt582:Nat×Nat:=(80018787,3424648)
private def rt583:Nat×Nat:=(82705917,3312460)
private def rt584:Nat×Nat:=(125315798,2140087)
private def rt585:Nat×Nat:=(113936322,2364383)
private def rt586:Nat×Nat:=(126586931,2115674)
private def rt587:Nat×Nat:=(108704467,2489165)
private def rt588:Nat×Nat:=(92281304,2954501)
private def rt589:Nat×Nat:=(130501145,2046163)
private def rt590:Nat×Nat:=(107187375,2525348)
private def rt591:Nat×Nat:=(131295305,2034200)
private def rt592:Nat×Nat:=(124340910,2158810)
private def rt593:Nat×Nat:=(124996991,2146210)
private def rt594:Nat×Nat:=(91367629,2986156)
private def rt595:Nat×Nat:=(135436853,1971814)
private def rt596:Nat×Nat:=(113643470,2371368)
private def rt597:Nat×Nat:=(119321050,2255220)
private def rt598:Nat×Nat:=(129997214,2053754)
private def rt599:Nat×Nat:=(105257605,2571373)
private def rt600:Nat×Nat:=(103427106,2617655)
private def rt601:Nat×Nat:=(93768280,2902984)
private def rt602:Nat×Nat:=(151962364,1741149)
private def rt603:Nat×Nat:=(99647767,2727244)
private def rt604:Nat×Nat:=(114351590,2354479)
private def rt605:Nat×Nat:=(133510329,2000834)
private def rt606:Nat×Nat:=(120859119,2225681)
private def rt607:Nat×Nat:=(133652688,1998690)
private def rt608:Nat×Nat:=(183990942,1417759)
private def rt609:Nat×Nat:=(81925460,3344300)
private def rt610:Nat×Nat:=(82191409,3333450)
private def rt611:Nat×Nat:=(134988668,1978566)
private def rt612:Nat×Nat:=(147936090,1787141)
private def rt613:Nat×Nat:=(109559008,2468784)
private def rt614:Nat×Nat:=(129976471,2054066)
private def rt615:Nat×Nat:=(105333188,2569571)
private def rt616:Nat×Nat:=(103516764,2615055)
private def rt617:Nat×Nat:=(93852698,2900059)
private def rt618:Nat×Nat:=(146931539,1798666)
private def rt619:Nat×Nat:=(146983606,1798021)
private def rt620:Nat×Nat:=(214667959,1194562)
private def rt621:Nat×Nat:=(105529244,2564895)
private def rt622:Nat×Nat:=(83006228,3300208)
private def rt623:Nat×Nat:=(83940930,3262076)
private def rt624:Nat×Nat:=(127318767,2101618)
private def rt625:Nat×Nat:=(95348332,2851915)
private def rt626:Nat×Nat:=(158683755,1664370)
private def rt627:Nat×Nat:=(101456004,2674811)
private def rt628:Nat×Nat:=(81400662,3365710)
private def rt629:Nat×Nat:=(127425008,2099578)
private def rt630:Nat×Nat:=(146113658,1810986)
private def rt631:Nat×Nat:=(128810134,2072975)
private def rt632:Nat×Nat:=(190754481,1361724)
private def rt633:Nat×Nat:=(30990423,9060209)
private def rt634:Nat×Nat:=(62869577,4398934)
private def rt635:Nat×Nat:=(99568822,2729533)
private def rt636:Nat×Nat:=(178282131,1465055)
private def rt637:Nat×Nat:=(131036263,2038102)
private def rt638:Nat×Nat:=(102605578,2641477)
private def rt639:Nat×Nat:=(112397286,2401090)
private def rt640:Nat×Nat:=(178282195,1465055)
private def rt641:Nat×Nat:=(142230976,1869472)
private def rt642:Nat×Nat:=(98201275,2769188)
private def rt643:Nat×Nat:=(93246021,2921078)
private def rt644:Nat×Nat:=(69702595,3951544)
private def rt645:Nat×Nat:=(104116297,2598594)
private def rt646:Nat×Nat:=(95606709,2844423)
private def rt647:Nat×Nat:=(58902369,4703057)
private def rt648:Nat×Nat:=(66220769,4168329)
private def rt649:Nat×Nat:=(98535106,2759508)
private def rt650:Nat×Nat:=(60706526,4560379)
private def rt651:Nat×Nat:=(68249085,4042042)
private def rt652:Nat×Nat:=(217431541,1178951)
private def rt653:Nat×Nat:=(156920579,1684511)
private def rt654:Nat×Nat:=(226585574,1127242)
private def rt655:Nat×Nat:=(192449856,1347678)
private def rt656:Nat×Nat:=(135086473,1977092)
private def rt657:Nat×Nat:=(186735504,1395021)
private def rt658:Nat×Nat:=(114661163,2347096)
private def rt659:Nat×Nat:=(114703909,2346076)
private def rt660:Nat×Nat:=(148070068,1785611)
private def rt661:Nat×Nat:=(114823751,2343218)
private def rt662:Nat×Nat:=(130201205,2050681)
private def rt663:Nat×Nat:=(118334054,2274176)
private def rt664:Nat×Nat:=(211141553,1214481)
private def rt665:Nat×Nat:=(72106502,3819080)
private def rt666:Nat×Nat:=(78691482,3487628)
private def rt667:Nat×Nat:=(190132998,1366873)
private def rt668:Nat×Nat:=(162617795,1619431)
private def rt669:Nat×Nat:=(231237590,1100964)
private def rt670:Nat×Nat:=(154715499,1709700)
private def rt671:Nat×Nat:=(154597670,1711045)
private def rt672:Nat×Nat:=(91297343,2988591)
private def rt673:Nat×Nat:=(59404088,4663379)
private def rt674:Nat×Nat:=(195829269,1319680)
private def rt675:Nat×Nat:=(107739298,2512184)
private def rt676:Nat×Nat:=(70102318,3928518)
private def rt677:Nat×Nat:=(156345090,1691085)
private def rt678:Nat×Nat:=(104277621,2594746)
private def rt679:Nat×Nat:=(152000916,1740708)
private def rt680:Nat×Nat:=(157699550,1675613)
private def rt681:Nat×Nat:=(216887628,1182023)
private def rt682:Nat×Nat:=(150992070,1752232)
private def rt683:Nat×Nat:=(157009363,1683497)
private def rt684:Nat×Nat:=(123127211,2182120)
private def rt685:Nat×Nat:=(120053880,2241146)
private def rt686:Nat×Nat:=(150014076,1763404)
private def rt687:Nat×Nat:=(156340284,1691140)
private def rt688:Nat×Nat:=(98485911,2760935)
private def rt689:Nat×Nat:=(150350904,1759556)
private def rt690:Nat×Nat:=(156570719,1688507)
private def rt691:Nat×Nat:=(106972531,2530472)
private def rt692:Nat×Nat:=(109636244,2466942)
private def rt693:Nat×Nat:=(153509123,1723480)
private def rt694:Nat×Nat:=(158731366,1663826)
private def rt695:Nat×Nat:=(149604125,1768087)
private def rt696:Nat×Nat:=(140899052,1889535)
private def rt697:Nat×Nat:=(150787118,1754574)
private def rt698:Nat×Nat:=(105972439,2554324)
private def rt699:Nat×Nat:=(140147058,1900863)
private def rt700:Nat×Nat:=(150272653,1760450)
private def rt701:Nat×Nat:=(139151548,1915859)
private def rt702:Nat×Nat:=(149591591,1768230)
private def rt703:Nat×Nat:=(139472855,1911019)
private def rt704:Nat×Nat:=(149811407,1765719)
private def rt705:Nat×Nat:=(41470387,6737871)
private def rt706:Nat×Nat:=(84130044,3254360)
private def rt707:Nat×Nat:=(151899705,1741864)
private def rt708:Nat×Nat:=(140814601,1890807)
private def rt709:Nat×Nat:=(150729342,1755234)
private def rt710:Nat×Nat:=(139915457,1904352)
private def rt711:Nat×Nat:=(150114206,1762260)
private def rt712:Nat×Nat:=(139881837,1904858)
private def rt713:Nat×Nat:=(150091206,1762523)
private def rt714:Nat×Nat:=(139536289,1910063)
private def rt715:Nat×Nat:=(149854805,1765223)
private def rt716:Nat×Nat:=(111856436,2413989)
private def rt717:Nat×Nat:=(97298108,2795377)
private def rt718:Nat×Nat:=(140356528,1897708)
private def rt719:Nat×Nat:=(150415959,1758813)
private def rt720:Nat×Nat:=(141261726,1884072)
private def rt721:Nat×Nat:=(144529437,1834850)
private def rt722:Nat×Nat:=(153270789,1726202)
private def rt723:Nat×Nat:=(101942722,2660698)
private def rt724:Nat×Nat:=(92651182,2941686)
private def rt725:Nat×Nat:=(140824221,1890663)
private def rt726:Nat×Nat:=(150735924,1755158)
private def rt727:Nat×Nat:=(139926708,1904182)
private def rt728:Nat×Nat:=(150121904,1762172)
private def rt729:Nat×Nat:=(139890266,1904731)
private def rt730:Nat×Nat:=(150096972,1762457)
private def rt731:Nat×Nat:=(124362803,2158390)
private def rt732:Nat×Nat:=(139545575,1909923)
private def rt733:Nat×Nat:=(149861157,1765151)
private def rt734:Nat×Nat:=(140361378,1897635)
private def rt735:Nat×Nat:=(150419276,1758775)
private def rt736:Nat×Nat:=(125313177,2140137)
private def rt737:Nat×Nat:=(136918445,1949497)
private def rt738:Nat×Nat:=(141592184,1879094)
private def rt739:Nat×Nat:=(151261313,1749157)
private def rt740:Nat×Nat:=(130913234,2039955)
private def rt741:Nat×Nat:=(167210215,1566972)
private def rt742:Nat×Nat:=(141171961,1885424)
private def rt743:Nat×Nat:=(150973824,1752441)
private def rt744:Nat×Nat:=(152905683,1730373)
private def rt745:Nat×Nat:=(139184459,1915363)
private def rt746:Nat×Nat:=(149614106,1767973)
private def rt747:Nat×Nat:=(66299417,4163432)
private def rt748:Nat×Nat:=(85250466,3208651)
private def rt749:Nat×Nat:=(105552304,2564345)
private def rt750:Nat×Nat:=(106271100,2547201)
private def rt751:Nat×Nat:=(106699619,2536981)
private def rt752:Nat×Nat:=(111730297,2416998)
private def rt753:Nat×Nat:=(148743971,1777913)
private def rt754:Nat×Nat:=(221204360,1157639)
private def rt755:Nat×Nat:=(109193297,2477506)
private def rt756:Nat×Nat:=(146206972,1809580)
private def rt757:Nat×Nat:=(217205526,1180228)
private def rt758:Nat×Nat:=(154434962,1712904)
private def rt759:Nat×Nat:=(111662720,2418610)
private def rt760:Nat×Nat:=(153482045,1723789)
private def rt761:Nat×Nat:=(145187336,1824939)
private def rt762:Nat×Nat:=(153457490,1724070)
private def rt763:Nat×Nat:=(134976361,1978751)
private def rt764:Nat×Nat:=(147003514,1797794)
private def rt765:Nat×Nat:=(73589145,3738121)
private def rt766:Nat×Nat:=(47742469,5833071)
private def rt767:Nat×Nat:=(143428443,1851434)
private def rt768:Nat×Nat:=(93552724,2910452)
private def rt769:Nat×Nat:=(60871588,4547326)
private def rt770:Nat×Nat:=(145461815,1820805)
private def rt771:Nat×Nat:=(153645270,1721925)
private def rt772:Nat×Nat:=(127676024,2094757)
private def rt773:Nat×Nat:=(118009480,2280410)
private def rt774:Nat×Nat:=(83416386,3283475)
private def rt775:Nat×Nat:=(54276212,5116781)
private def rt776:Nat×Nat:=(144389543,1836957)
private def rt777:Nat×Nat:=(152911692,1730304)
private def rt778:Nat×Nat:=(102217679,2652725)
private def rt779:Nat×Nat:=(92822474,2935752)
private def rt780:Nat×Nat:=(73372545,3749948)
private def rt781:Nat×Nat:=(47741020,5833259)
private def rt782:Nat×Nat:=(143327057,1852961)
private def rt783:Nat×Nat:=(152184808,1738608)
private def rt784:Nat×Nat:=(146121951,1810861)
private def rt785:Nat×Nat:=(154096892,1716766)
private def rt786:Nat×Nat:=(145349794,1822492)
private def rt787:Nat×Nat:=(153568633,1722800)
private def rt788:Nat×Nat:=(147049622,1797267)
private def rt789:Nat×Nat:=(154731544,1709516)
private def rt790:Nat×Nat:=(252525400,984671)
private def rt791:Nat×Nat:=(204379534,1252678)
private def rt792:Nat×Nat:=(137010751,1948106)
private def rt793:Nat×Nat:=(148395310,1781895)
private def rt794:Nat×Nat:=(135938479,1964258)
private def rt795:Nat×Nat:=(147661732,1790275)
private def rt796:Nat×Nat:=(134875993,1980263)
private def rt797:Nat×Nat:=(146934848,1798616)
private def rt798:Nat×Nat:=(135206736,1975281)
private def rt799:Nat×Nat:=(147161121,1795993)
private def rt800:Nat×Nat:=(148328506,1782658)
private def rt801:Nat×Nat:=(169076466,1545654)
private def rt802:Nat×Nat:=(100313403,2707943)
private def rt803:Nat×Nat:=(152181499,1738645)
private def rt804:Nat×Nat:=(104047827,2600227)
private def rt805:Nat×Nat:=(152233566,1738051)
private def rt806:Nat×Nat:=(106638515,2538438)
private def rt807:Nat×Nat:=(153145677,1727632)
private def rt808:Nat×Nat:=(158459494,1666932)
private def rt809:Nat×Nat:=(120349745,2235464)
private def rt810:Nat×Nat:=(119928572,2243552)
private def rt811:Nat×Nat:=(112581507,2396696)
private def rt812:Nat×Nat:=(94773722,2868577)
private def rt813:Nat×Nat:=(137432276,1941757)
private def rt814:Nat×Nat:=(118879997,2263691)
private def rt815:Nat×Nat:=(138472098,1926093)
private def rt816:Nat×Nat:=(122463489,2194867)
private def rt817:Nat×Nat:=(107110688,2527177)
private def rt818:Nat×Nat:=(149769241,1766201)
private def rt819:Nat×Nat:=(135963155,1963886)
private def rt820:Nat×Nat:=(178621709,1462242)
private def rt821:Nat×Nat:=(105904570,2555943)
private def rt822:Nat×Nat:=(145392046,1821856)
private def rt823:Nat×Nat:=(153597539,1722470)
private def rt824:Nat×Nat:=(144381262,1837082)
private def rt825:Nat×Nat:=(152906027,1730369)
private def rt826:Nat×Nat:=(121402462,2215245)
private def rt827:Nat×Nat:=(145758659,1816333)
private def rt828:Nat×Nat:=(153848351,1719605)
private def rt829:Nat×Nat:=(133058048,2007647)
private def rt830:Nat×Nat:=(146733550,1801648)
private def rt831:Nat×Nat:=(154515308,1711986)
private def rt832:Nat×Nat:=(142196988,1869984)
private def rt833:Nat×Nat:=(151675080,1744430)
private def rt834:Nat×Nat:=(127061223,2106564)
private def rt835:Nat×Nat:=(94087941,2891909)
private def rt836:Nat×Nat:=(206823861,1238871)
private def rt837:Nat×Nat:=(213959618,1198563)
private def rt838:Nat×Nat:=(114212995,2357785)
private def rt839:Nat×Nat:=(136856044,1950437)
private def rt840:Nat×Nat:=(148289470,1783104)
private def rt841:Nat×Nat:=(135847198,1965633)
private def rt842:Nat×Nat:=(147599283,1790988)
private def rt843:Nat×Nat:=(134869204,1980365)
private def rt844:Nat×Nat:=(146930204,1798686)
private def rt845:Nat×Nat:=(135206032,1975291)
private def rt846:Nat×Nat:=(147160639,1795999)
private def rt847:Nat×Nat:=(138364251,1927718)
private def rt848:Nat×Nat:=(149321286,1771318)
private def rt849:Nat×Nat:=(96545807,2817192)

namespace p_30_8_8_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,0,200357475,0],
vx10,
![0,0,10777268818,0],
![56239748734,89827564007,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![48789013289,326003198132,176701875349,620844068],
![16929621610831,442000367093,0,51357498],
![761813714808,10490688103,0,0],
![27398302367977,364737655629,0,0],
![26707074473191,171010967016,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1515229168906,101591303941,15408134410,477363501]
  | some i => match i.val with
    | 1 => ![720380497281,55813530657,13372966655,223247452]
    | 3 => ![1290863691222,69005280497,23499737827,185897732]
    | 4 => ![1017657429281,70400426209,17899555794,203784192]
    | 5 => vx35
    | 7 => ![1515229168906,101591303941,15857112150,477363501]
    | 9 => ![1515229168906,101591303941,23184818918,477363501]
    | 10 => vx35
    | 12 => ![2381093028909,108633272609,26113190210,403137357]
    | 13 => vx35
    | 15 => ![2194562142760,110491091136,22079392710,415350257]
    | 16 => ![2568960693031,119279212343,33100801310,390838317]
    | 17 => ![2123133215101,107694764130,25365014072,420026637]
    | 18 => ![1515229167056,101591303941,15341267272,483263909]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt7,rt0,rt1,rt2,rt1,rt0,(226368697,1128467),rt173,rt0,rt2,rt174,rt1,rt662,rt0,rt2,rt6,rt0,rt663,rt0,(74109005,3709734),rt633,rt36,rt664,rt206,rt272] [rt17,rt17,rt17,rt17,rt17,rt17,rt60,rt60,rt17,rt17,rt60,rt359,rt359,rt359,rt273,rt359,rt359,rt359,rt273,rt359,rt634,rt206,(139555854,1909768),rt206,rt272],
quote90 11901 69004497966 6462571275 245565459 1020029 170202118 1532795 [rt2,rt1,rt0,rt0,rt2,rt7,rt2,rt0,rt0,rt2,(152286770,1737443),rt2,rt0,rt11,rt7,rt2,rt0,rt2,rt7,(101853584,2663282),(41436539,6743505),rt1,rt0,(140968324,1888492),(150834509,1754032)] [rt449,rt449,rt449,rt449,rt449,rt3,(104377649,2592361),(104377649,2592361),rt3,rt449,(104377649,2592361),rt360,rt360,rt360,(107097962,2527480),rt360,rt360,rt360,(107097962,2527480),rt360,(84061377,3257162),(143536510,1849806),(146491999,1805287),(140968324,1888492),(150834509,1754032)],
quote90 11901 70399640609 6408894249 235520412 1076771 174795122 1493945 [rt3,rt0,rt0,rt0,rt0,rt1,rt0,(143046955,1857181),rt1,rt0,(133006147,2008429),rt0,(153749750,1720731),rt2,rt0,rt0,rt3,(139736274,1907051),rt6,(86510619,3157241),(36433857,7685456),rt6,rt1,(140154992,1900743),(150278081,1760388)] [rt274,rt274,rt274,rt274,rt274,rt274,(91162673,2993257),(91162673,2993257),rt274,rt274,(91162673,2993257),rt89,rt89,rt89,(93882985,2899009),rt89,rt89,rt89,(93882985,2899009),rt89,(73912550,3720462),(141493264,1880585),(142656258,1863066),(140154992,1900743),(150278081,1760388)],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt2,rt1,rt1,rt2,rt2,rt3,rt7,rt29,rt7,rt2,rt22,rt7,rt54,rt9,rt2,rt1,(177830327,1468799),rt55,rt1,rt665,rt37,rt2,rt87,rt21,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt79,rt79,rt79,rt25,rt79,rt79,rt79,rt25,rt79,rt38,rt182,rt82,rt21,rt23],
quote90 11901 101590214412 4952374668 145478022 1820561 0 0 [rt2,rt1,rt1,rt6,rt0,(182265580,1432053),rt1,(110118775,2455433),rt0,rt3,rt22,rt0,rt54,rt2,rt0,rt2,(181315765,1439922),rt55,rt2,(73519775,3741909),rt37,rt6,rt1,rt21,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt25,rt4,rt4,rt4,rt25,rt4,rt38,rt182,(139408547,1911987),rt21,rt23],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt1,rt0,rt0,rt1,rt2,rt1,rt0,(161005629,1637847),rt6,rt0,rt22,rt0,rt54,rt6,rt0,rt2,(230827298,1103281),rt55,(269919084,923536),rt666,rt37,rt6,rt1,rt21,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt25,rt4,rt4,rt4,rt25,rt4,rt38,rt182,(144427524,1836385),rt21,rt23],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt0,rt1,rt0,rt2,rt2,rt1,rt29,rt6,rt3,rt22,rt0,rt54,rt1,rt1,rt1,rt3,rt55,rt0,rt665,rt37,rt6,rt87,rt21,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt79,rt79,rt79,rt25,rt79,rt79,rt79,rt25,rt79,rt38,rt182,rt82,rt21,rt23],
quote90 11901 108632420905 4328442985 239570480 1053893 0 0 [rt0,rt2,rt0,rt1,rt2,rt3,rt2,rt0,rt2,rt11,(168037615,1557520),rt2,rt9,rt3,rt3,rt6,rt3,rt2,rt3,(101618619,2670096),(45523360,6124863),rt1,rt0,(141632756,1878483),(151289070,1748840)] [rt3,rt3,rt3,rt3,rt3,rt3,rt7,rt7,(146999197,1797843),rt2,rt7,rt361,rt361,rt361,(117893622,2282635),rt361,rt361,rt361,(117893622,2282635),rt361,(92352219,2952044),(145205690,1824663),(146433258,1806172),(141632756,1878483),(151289070,1748840)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt1,rt1,(269144973,926257),rt229,rt127,rt147,rt29,rt0,rt2,rt22,rt6,rt54,rt6,rt1,rt6,rt2,rt55,rt3,rt665,rt37,rt36,rt87,rt21,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt79,rt79,rt79,rt25,rt79,rt79,rt79,rt25,rt79,rt38,rt182,rt82,rt21,rt23],
quote90 11901 110490303833 3796902603 202563161 1263891 0 0 [rt1,rt3,rt1,rt1,rt1,rt3,rt3,(153329054,1725537),rt7,rt2,(154873827,1707891),rt0,(178295459,1464945),rt7,rt0,rt7,rt0,(162044771,1625977),rt0,(90567118,3013890),(42107794,6631775),rt0,rt0,(141077456,1886848),rt23] [rt450,rt450,rt450,rt450,rt450,rt450,(106150823,2550070),(106150823,2550070),rt9,rt3,(106150823,2550070),rt362,rt362,rt362,(108871136,2485190),rt362,rt362,rt362,(108871136,2485190),rt362,(85423138,3201607),(143670383,1847790),(143670383,1847790),(141077456,1886848),rt23],
quote90 3723 119278337370 34635199 250671290 991188 0 0 [rt1,rt2,rt6,rt1,rt6,rt1,rt3,(229866614,1108708),rt0,rt0,rt0,rt0,rt2,rt0,rt2,rt6,rt0,rt3,rt0,(120762758,2227531),(48963401,5686538),rt1,rt0,(142192036,1870059),(151671692,1744469)] [rt275,rt275,rt275,rt275,rt275,rt275,(124260449,2160355),(124260449,2160355),rt275,rt275,(124260449,2160355),rt363,rt363,rt363,(126980762,2108110),rt363,rt363,rt363,(126980762,2108110),rt363,(99330954,2736431),(146610706,1803499),(151219293,1749637),(142192036,1870059),(151671692,1744469)],
quote90 11901 107693980530 4704567870 232706480 1092666 0 0 [rt9,rt2,rt3,rt1,rt1,rt1,rt6,rt3,rt0,rt1,rt7,rt0,rt2,rt3,rt7,rt3,rt9,rt7,rt9,rt635,(40799858,6849480),rt2,(220771432,1160085),(140864813,1890051),rt23] [rt451,rt451,rt451,rt451,rt451,rt451,(102695808,2638860),(102695808,2638860),(131073783,2037537),(131073783,2037537),(102695808,2638860),rt43,rt43,rt43,(105416121,2567593),rt43,rt43,rt43,(105416121,2567593),rt43,(82769758,3309855),(143276470,1853723),(145920808,1813891),(140864813,1890051),rt23],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt3,rt0,rt1,(269144973,926257),rt1,rt2,rt1,rt29,rt6,rt0,rt22,(282998814,877563),rt54,rt1,rt1,rt6,rt0,rt55,rt2,rt665,rt37,rt6,rt1,rt21,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt79,rt79,rt79,rt25,rt79,rt79,rt79,rt25,rt79,rt38,rt182,rt82,rt21,rt23],
quote90 11901 101590214412 5208874427 141358960 1882608 0 0 [rt2,rt3,rt0,rt1,rt2,(177104916,1474808),rt1,(107000874,2529796),rt3,rt0,rt22,rt3,rt54,rt2,rt0,rt0,rt636,rt55,rt0,rt69,rt37,rt1,rt1,rt21,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt25,rt4,rt4,rt4,rt25,rt4,rt38,rt182,(139101028,1916620),rt21,rt23]]
private theorem success : checkAll p_30_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22932689893262844,41512573616587168,39526000722387704,52197241291602376,35198655426392048,47343467620833968,48622292605068104,54858461645400384⟩,⟨22932686386677968,35937060530517600,35000548807859676,44997243643448528,32009500881193576,41680903812883536,42371502574133760,49035226197572944⟩,⟨22932685275419644,31948474713389240,29720857887334356,37808931318254816,28084390799333908,36029566623173152,34327955847671504,41063540928332112⟩,⟨21416949644229744,29851758840439232,29720837232516812,35927963353920892,28084370144516364,34181830660486016,34327935192853960,39497105138477216⟩,⟨19767716074570608,29227863920260212,28798162571415368,34791762858532404,27335608973836788,33423533470320016,33275914382703564,38262894652572576⟩,⟨17728416382258958,28739742402391764,27035407894799728,34096255089061884,23102919816346596,32120216019487836,31909763567577252,37201326023945184⟩,⟨13402470232608962,24383501606518528,24376238994046512,32565794424271708,19612830668945440,30617690860751600,28212963431162624,35000432447901224⟩,⟨11417937838714928,21747025419070724,23169626978308524,30599532740785420,19376168347204760,27975493535207408,28212958645842292,33370802234319644⟩,⟨39618990660,11308592221817494,20819285048444324,28829027174497000,10885801504652316,22405322280931860,25363613515760656,31625830773695040⟩,⟨38262214528,9921038398436842,20819283691668192,27846235372806432,10885800147876184,20991882792096888,25363612158984524,30857459201221440⟩,⟨38025987718,9921038162210032,20819283455441384,27846235136579624,10885799911649374,20991882555870080,25363611922757712,30857458964994632⟩,⟨36978369328,8498795836322010,10898870240964620,26838873882923936,10885798864030984,19543107422891376,21784632126626276,30069878446286336⟩,⟨36877064076,8498795735016758,10898870139659368,19397628997612048,10367429149122794,19017187722225676,21266262411718088,29916020984820968⟩]
private theorem credit : claim92 p_30_8_8_0_0 mn introIndices startCap (flat92 56881294088068632) qs92 = true := by decide +kernel
private theorem amount : price p_30_8_8_0_0 lg 56881294088068632 ≤ 94500149765495517 := by decide +kernel
theorem cert : Cert p_30_8_8_0_0 vx1 94500149765495517 := approve _ lg mn tickets _ success 56881294088068632 qs92 credit amount
theorem total : totalFee p_30_8_8_0_0 94500149765495517 ≤ 98115889623119277 := by decide +kernel
end p_30_8_8_0_0_v
namespace p_31_0_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
vx36,
![0,0,11044510445,0],
vx10,
![1053527076890,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,606270432110,10618355,0],
![12759106286692,0,141025856668,1286579279],
![5480082863733,627027626045,51942239433,0],
![29662337954534,0,0,0],
![26360447061981,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx11
  | some i => match i.val with
    | 1 => ![720380497281,55813600654,13372966724,223247959]
    | 3 => ![1434391316022,69078160550,20717756479,154519344]
    | 4 => ![1073790251472,68504106268,17013737295,156831032]
    | 5 => vx11
    | 7 => ![1515229173178,101591036182,15854077580,477363501]
    | 9 => ![1515229173178,101591036182,23178657977,477363501]
    | 10 => vx11
    | 12 => ![2488806184741,116921289446,25341647915,294948944]
    | 13 => vx11
    | 15 => ![2190649109641,113102928455,22279040884,335893184]
    | 16 => ![2774900955170,124369615444,28280353660,249741094]
    | 17 => ![2180079184594,109534305790,22170469402,374159784]
    | 18 => vx11
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt2,rt1,rt1,rt1,rt0,rt1,rt173,rt2,rt276,rt174,rt1,rt2,rt1,(237865678,1063523),rt36,(183220854,1424139),rt667,rt1,rt452,rt453,rt6,(228078054,1118811),rt454,rt455] [rt17,rt17,rt17,rt17,rt17,rt17,rt60,rt60,rt17,rt17,rt60,rt28,rt28,rt28,rt207,rt28,rt28,rt28,rt207,rt28,rt456,rt7,(150750185,1754995),rt454,rt455],
quote90 11901 69077374201 6459767419 202924386 1260898 170456489 1529890 [rt0,rt2,rt2,rt1,rt2,rt3,rt2,rt668,rt0,rt3,rt364,rt9,rt1,rt67,rt9,rt1,rt2,rt3,rt9,rt457,rt458,rt1,rt1,rt459,rt460] [rt34,rt34,rt3,rt34,rt34,rt34,rt144,rt144,rt34,rt34,rt144,rt44,rt44,rt44,rt3,rt44,rt44,rt44,rt7,rt44,rt44,(120203987,2238263),(155780863,1697530),rt459,rt460],
quote90 11901 68503322130 6481853625 223864905 1142610 168452783 1552778 [rt2,rt2,rt2,rt0,rt3,rt1,rt2,rt277,rt0,rt2,rt278,rt0,rt3,rt1,rt2,rt0,rt1,rt1,rt6,rt461,rt462,rt1,(231850873,1097500),rt463,rt464] [rt32,rt32,rt32,rt32,rt32,rt32,rt128,rt128,rt32,rt32,rt128,rt45,rt45,rt45,rt208,rt45,rt45,rt45,rt208,rt45,rt45,(117666987,2286988),(153243864,1726510),rt463,rt464],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt0,rt2,rt1,rt2,rt0,rt9,rt3,rt29,rt2,rt9,rt22,rt2,rt1,rt2,rt3,rt2,rt0,rt104,rt0,rt40,rt33,rt1,rt0,rt48,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt107,rt175,rt48,rt51],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt1,rt1,rt1,rt6,rt0,rt0,rt1,rt183,rt0,rt2,rt22,rt1,rt279,rt1,rt2,rt0,rt2,rt104,rt2,rt465,rt33,rt6,(227852040,1120088),rt48,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt107,(150600799,1756702),rt48,rt51],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt3,rt0,rt2,rt2,rt1,rt230,rt0,rt184,rt6,rt0,rt22,rt1,rt0,rt1,rt3,rt2,rt669,rt2,rt6,rt466,rt33,rt6,(235442279,1077213),rt48,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt107,(155617635,1699394),rt48,rt51],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt1,rt2,rt0,rt0,rt0,rt1,rt29,rt1,rt0,rt22,rt0,rt3,rt6,rt185,rt0,rt3,rt0,rt0,rt40,rt33,rt1,rt280,rt48,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt107,rt175,rt48,rt51],
quote90 11901 116920420565 3964977360 202924386 1260898 0 0 [rt2,rt1,rt1,rt1,rt0,rt2,rt1,rt2,rt0,rt67,rt0,rt3,rt7,rt2,rt9,rt0,rt0,rt1,rt9,(99688049,2726076),(64863639,4258510),rt1,(237683719,1064551),(153147748,1727608),(158460910,1666916)] [(152657599,1733207),(152657599,1733207),(152657599,1733207),rt2,rt2,rt2,(120383381,2234818),(120383381,2234818),(153648970,1721883),(153648970,1721883),(120383381,2234818),rt281,rt281,rt281,rt3,rt281,rt281,rt281,rt11,rt281,rt281,(120884776,2225188),(157099135,1682471),(153147748,1727608),(158460910,1666916)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt1,rt0,rt6,rt229,rt127,rt147,rt29,rt1,rt2,rt22,(283717999,875036),rt0,rt1,rt0,rt1,rt0,rt0,rt0,rt40,rt33,rt1,rt280,rt48,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt107,rt175,rt48,rt51],
quote90 11901 113102075423 3672155673 202924386 1260898 0 0 [rt2,rt0,rt0,rt0,rt1,rt11,rt9,rt670,rt2,rt3,rt671,rt1,rt1,rt7,rt3,rt11,rt1,rt1,rt2,rt672,rt673,rt1,rt1,(152260138,1737747),rt467] [rt58,rt58,rt58,rt58,rt58,rt58,rt209,rt209,rt3,rt7,rt209,rt70,rt70,rt70,rt2,rt70,rt70,rt70,rt3,rt70,rt70,(119424583,2253232),(155001459,1706433),(152260138,1737747),rt467],
quote90 0 124368834049 0 259452716 960323 0 0 [rt0,rt0,rt1,rt0,rt6,rt0,rt0,rt468,rt1,rt3,rt674,rt0,rt1,rt0,rt0,rt1,rt0,rt3,rt3,rt675,rt676,rt1,(240729010,1047349),rt469,rt470] [rt47,rt47,rt47,rt47,rt47,rt47,rt210,rt210,rt47,rt47,rt210,rt71,rt71,rt71,rt3,rt71,rt71,rt71,rt2,rt71,rt71,(123535071,2174287),(159111947,1659479),rt469,rt470],
quote90 11901 109533454913 4629383496 202924386 1260898 0 0 [rt11,rt9,rt7,rt0,rt1,rt2,rt2,rt9,rt2,rt0,rt3,rt0,rt3,rt0,rt7,rt0,rt3,rt3,rt11,(90999888,2998896),(59210543,4678685),rt6,(234397524,1083114),(152228671,1738107),rt51] [rt471,rt471,rt471,rt471,rt471,rt471,(105450283,2566778),(105450283,2566778),(134589403,1984580),(134589403,1984580),(105450283,2566778),rt282,rt282,rt282,(156409317,1690351),rt282,rt282,rt282,(156409317,1690351),rt282,rt282,(118059888,2279442),(154927095,1707282),(152228671,1738107),rt51],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt3,rt0,rt1,rt6,rt0,rt0,rt147,rt29,(247439718,1009442),rt0,rt22,rt1,rt2,rt1,rt185,rt1,rt233,rt2,rt1,rt40,rt33,rt6,rt280,rt48,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt107,rt175,rt48,rt51],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt0,rt1,rt0,rt2,rt0,rt2,rt29,rt2,rt0,rt22,rt0,rt2,rt0,rt0,rt1,rt0,rt0,rt1,rt40,rt33,rt1,rt280,rt48,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt107,rt175,rt48,rt51]]
private theorem success : checkAll p_31_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨19400527485512868,37980411208837184,35993838314637720,48665078883852400,31666493018642068,43811305213083984,45090130197318120,51326299237650400⟩,⟨19400526632243068,32404900776082696,31468389053424784,41465083889013624,28477341126758676,38148744058448640,38839342819698848,45503066443138032⟩,⟨19400525931943820,28416315369913404,26188698543858532,34276771974779004,24552231455858080,32497407279697324,30795796504195684,37531381584856288⟩,⟨17894668461886456,26319616595779844,26188694987857432,32395821109261516,24552227899856980,30649688415826632,30795792948194584,35964962893817832⟩,⟨16236474103190376,25695738728777852,25267133053523684,31259715929449388,23803515025514512,29891408278837664,29743789191221212,34730775051261600⟩,⟨14198146723840962,25207905098097820,23502760742453268,30564215229321244,19570951947979688,28588058399128188,28377795699210352,33669230728338352⟩,⟨9892497321614102,20844099293899404,20844294171180368,29033835483016596,15844228309658964,27160403820793776,24681018608296480,31468373241528368⟩,⟨7348572477731898,18214686394324948,19772034149325820,27067574676743432,15844221011822004,24443459279024680,24681011310459520,29838767978136900⟩,⟨10405874032,10638730762708584,17287341157175138,25296996362427836,9502784946125880,20351557932504392,21831669624491468,28093799961625880⟩,⟨10124805984,9333366020679242,17287340876107090,24314216301574176,9502784665057832,19020419861696648,21831669343423420,27325440129989192⟩,⟨9868601798,9333365764475056,17287340619902904,24314216045369992,9502784408853646,19020419605492464,21831669087219232,27325439873785008⟩,⟨5713081864,7995363036469794,9188046610603652,23306862615569816,9502780253333712,17655999215489342,18690821150855500,26537867178932220⟩,⟨5611950632,7995362935338562,9188046509472420,17183403832860350,9050267078857154,17195968820119084,18238307976378944,26384009717640872⟩]
private theorem credit : claim92 p_31_0_0_0_0 mn introIndices startCap (flat92 53349147928139464) qs92 = true := by decide +kernel
private theorem amount : price p_31_0_0_0_0 lg 53349147928139464 ≤ 96140949980699199 := by decide +kernel
theorem cert : Cert p_31_0_0_0_0 vx1 96140949980699199 := approve _ lg mn tickets _ success 53349147928139464 qs92 credit amount
theorem total : totalFee p_31_0_0_0_0 96140949980699199 ≤ 99577222457581659 := by decide +kernel
end p_31_0_0_0_0_v
namespace p_31_11_0_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx8,
vx0,
![0,0,12061637513,0],
vx0,
vx31,
![840461930408,127645609781,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,167909128072,1893821001,0],
![17903785964123,579296654299,190583975189,446274473],
![194257694993,10016432414,0,0],
![30139708971385,503684432656,0,0],
![26371851282980,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx12
  | some i => match i.val with
    | 1 => ![720380592708,55813616585,13372966819,223248150]
    | 3 => ![1385420452708,70021566747,21666955999,190228790]
    | 4 => ![1046538784810,69765154771,17443783704,207053830]
    | 5 => ![1200642215777,92830003614,14775211749,497176258]
    | 7 => vx12
    | 9 => ![1313785939277,94138923877,16185217670,490670270]
    | 10 => vx12
    | 12 => ![1984662545747,108009066234,24545743449,457361830]
    | 13 => vx12
    | 15 => ![1758770283107,102984055075,21730653860,468577550]
    | 16 => ![2374663354747,123214776315,29405967605,437999310]
    | 17 => ![1745158369138,98159612205,19667200272,471954530]
    | 18 => vx12
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt0,rt1,rt2,rt283,rt2,rt211,rt0,rt472,rt246,rt2,(170772777,1527269),rt1,rt0,rt1,(181486794,1438505),(155207742,1704077),rt3,(73589124,3738122),(39475491,7084544),rt1,(227293019,1123246),rt473,rt677] [rt27,rt27,rt27,rt27,rt27,rt27,rt83,rt83,rt129,rt129,rt83,rt65,rt65,rt65,rt678,rt65,rt65,rt65,rt678,rt65,(59438531,4660656),rt473,(150231309,1760923),rt473,rt677],
quote90 11901 70020689866 6423474083 249784229 996198 173551706 1504246 [rt2,rt1,rt0,rt6,rt6,rt7,rt0,rt2,rt2,rt7,(139761008,1906678),rt9,rt0,rt7,rt11,rt0,rt0,rt1,rt3,(96312381,2823960),(51653032,5383351),rt1,(235887826,1074696),rt679,rt680] [rt68,rt68,rt68,rt3,rt68,rt68,rt474,rt474,(148545866,1780175),rt3,rt474,rt148,rt148,rt148,rt7,rt148,rt148,rt148,rt3,rt148,rt148,(153907722,1718927),(155912124,1696030),rt679,rt680],
quote90 11901 69764371223 6433335743 229523414 1110647 172710670 1511214 [rt0,rt0,rt1,rt1,rt2,rt681,rt2,rt637,rt0,rt0,(115845588,2321969),rt1,(196609150,1313219),rt1,rt0,rt2,rt0,rt0,rt6,(84742047,3229393),(45447775,6135565),rt0,rt1,rt682,rt683] [rt61,rt61,rt61,rt61,rt61,rt61,rt475,rt475,rt684,rt684,rt475,rt149,rt149,rt149,rt685,rt149,rt149,rt149,rt685,rt149,rt149,(152460361,1735460),(153019540,1729073),rt682,rt683],
quote90 11901 92829209769 5424209897 135552330 1970075 0 0 [rt0,rt1,rt3,rt1,rt0,rt3,rt11,rt638,rt7,rt3,(92661550,2941327),rt3,rt2,rt2,rt3,rt2,rt0,(155037876,1706017),rt0,(73525558,3741593),(39432287,7092304),rt1,rt1,rt686,rt687] [rt62,rt62,rt62,rt62,rt62,rt62,rt476,rt476,rt688,rt688,rt476,rt150,rt150,rt150,(104163495,2597468),rt150,rt150,rt150,rt9,rt150,rt150,(150003455,1763525),(150215418,1761104),rt686,rt687],
quote90 11901 92503130820 5323931673 131413989 2032412 0 0 [rt3,rt1,rt0,rt6,rt1,rt59,rt52,rt35,rt2,rt56,rt49,rt1,rt130,rt2,rt3,rt7,rt0,rt186,rt2,rt105,rt90,rt36,rt247,rt84,rt85] [rt8,rt8,rt8,rt8,rt8,rt8,rt13,rt13,rt24,rt24,rt13,rt4,rt4,rt4,rt46,rt4,rt4,rt4,rt46,rt4,rt4,rt234,rt212,rt84,rt85],
quote90 11901 94138102570 5344929128 148488164 1780835 0 0 [rt1,rt1,rt0,rt3,rt0,rt0,rt1,rt639,rt1,(163362862,1610920),(100646279,2698291),rt0,rt0,rt6,rt1,rt0,(190857094,1360874),rt2,rt1,(77388588,3549450),(41504059,6732266),rt1,(228730122,1115128),rt689,rt690] [rt63,rt63,rt63,rt63,rt63,rt63,rt477,rt477,rt691,rt691,rt477,rt151,rt151,rt151,rt692,rt151,rt151,rt151,rt692,rt151,rt151,(150373337,1759300),(151181175,1750072),rt689,rt690],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt1,rt0,rt1,rt0,rt3,rt59,rt2,rt35,rt1,rt56,rt49,rt0,rt130,rt6,rt248,rt1,rt3,rt186,rt0,rt105,rt90,rt1,rt247,rt84,rt85] [rt8,rt8,rt8,rt8,rt8,rt8,rt13,rt13,rt24,rt24,rt13,rt4,rt4,rt4,rt46,rt4,rt4,rt4,rt46,rt4,rt4,rt234,rt212,rt84,rt85],
quote90 11901 108008202874 4355817721 225190231 1135124 0 0 [rt0,rt2,rt2,rt2,rt0,rt3,rt0,rt0,rt0,rt11,(147991139,1786512),rt7,rt7,rt2,rt9,rt0,rt2,rt1,rt2,(100294137,2708502),(53788478,5164535),rt0,(237393879,1066188),(152348095,1736742),(157937067,1672899)] [rt478,rt478,rt478,rt478,rt478,rt478,(101433416,2675466),(101433416,2675466),(157293313,1680253),(157293313,1680253),(101433416,2675466),rt284,rt284,rt284,rt7,rt284,rt284,rt284,rt7,rt284,rt284,(154167540,1715959),(156907563,1684659),(152348095,1736742),(157937067,1672899)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt2,rt6,rt0,rt6,rt213,rt59,rt52,rt35,rt0,rt56,rt49,rt6,rt130,rt6,rt1,rt36,rt2,rt186,rt1,rt105,rt90,rt6,rt1,rt84,rt85] [rt8,rt8,rt8,rt8,rt8,rt8,rt13,rt13,rt24,rt24,rt13,rt4,rt4,rt4,rt46,rt4,rt4,rt4,rt46,rt4,rt4,rt234,rt212,rt84,rt85],
quote90 11901 102983206264 4155466645 199363723 1290398 0 0 [rt1,rt0,rt2,rt2,rt1,rt0,rt0,(150907257,1753201),rt9,rt2,(132049556,2022838),rt1,rt0,rt3,rt1,rt11,rt1,rt0,rt0,(92581563,2944098),(49652166,5604748),rt2,(234476688,1082667),(151675617,1744424),rt85] [rt479,rt479,rt479,rt479,rt479,rt479,(90507023,3015972),(90507023,3015972),rt7,rt9,(90507023,3015972),rt285,rt285,rt285,(131160111,2036236),rt285,rt285,rt285,(131160111,2036236),rt285,rt285,(152792939,1731661),(154979419,1706685),(151675617,1744424),rt85],
quote90 0 123213924811 0 250671290 991188 0 0 [rt1,rt0,rt1,rt2,rt1,rt0,rt2,rt1,rt1,rt0,rt0,rt2,rt0,rt1,rt2,rt6,rt1,rt0,rt1,(113609820,2372171),(60929779,4542724),rt1,(242430381,1037739),rt693,rt694] [rt64,rt64,rt64,rt64,rt64,rt64,rt480,rt480,(186546295,1396588),(186546295,1396588),rt480,rt152,rt152,rt152,(160950814,1638473),rt152,rt152,rt152,rt3,rt152,rt152,(158327107,1668444),(160236483,1646633),rt693,rt694],
quote90 11901 98158711373 5094300531 180432959 1447236 0 0 [rt7,rt7,rt3,rt3,rt1,rt2,rt2,rt7,rt3,rt3,rt7,rt0,rt11,rt2,rt2,rt0,rt3,rt9,rt7,(86928266,3140202),(49402919,5634346),rt0,rt1,(151635094,1744887),(157449278,1678471)] [rt7,rt7,rt7,rt7,rt7,rt7,(89848618,3038783),(89848618,3038783),(139328708,1913190),(139328708,1913190),(89848618,3038783),rt365,rt365,rt365,rt3,rt365,rt365,rt365,(130501706,2046154),rt365,(74386332,3694591),(151473185,1746737),(153566095,1722829),(151635094,1744887),(157449278,1678471)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt2,rt1,rt6,rt1,rt3,rt52,rt35,rt1,rt56,rt49,rt1,rt2,rt1,rt248,rt6,rt0,rt2,rt1,rt105,rt90,rt6,rt247,rt84,rt85] [rt8,rt8,rt8,rt8,rt8,rt8,rt13,rt13,rt24,rt24,rt13,rt4,rt4,rt4,rt46,rt4,rt4,rt4,rt46,rt4,rt4,rt234,rt212,rt84,rt85],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt1,rt0,rt1,rt1,rt2,rt59,rt0,rt35,rt0,rt56,rt49,rt2,rt130,rt2,rt1,rt6,rt0,rt3,rt1,rt105,rt90,rt6,rt247,rt84,rt85] [rt8,rt8,rt8,rt8,rt8,rt8,rt13,rt13,rt24,rt24,rt13,rt4,rt4,rt4,rt46,rt4,rt4,rt4,rt46,rt4,rt4,rt234,rt212,rt84,rt85]]
private theorem success : checkAll p_31_11_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨13707789159588432,32287672882912752,30301099988713284,42972340557927968,25973754692717628,38118566887159552,39397391871393688,45633560911725968⟩,⟨13707775099350060,26712149243189692,25775637520531772,35772332356120620,22784589593865664,32455992525555636,33146591286805848,39810314910245024⟩,⟨13707774840862332,23005439014961452,20495947452777044,28584020883697512,18859480364776596,26804656188615840,25103045413114192,31838630493774800⟩,⟨13707774608278076,20843191300028564,20495947220192788,26703073341596868,18859480132192340,24956940648161992,25103045180529936,30272215126153192⟩,⟨13322363984872126,20333518424252796,19741705563932488,25601241545033920,18463971599228484,24222272565300936,24075914767789224,29040478332018408⟩,⟨8694160050697419,20333517968390508,18939287410687656,24942775699073988,15155875432987030,23723713886227348,22805814492117200,27990070558362268⟩,⟨6769109301107556,17413311818875056,16012103122055600,23625839875958148,11833914431945726,22483719456973452,19535875056782072,26031043739130384⟩,⟨4423333793949590,14857705281801112,14943940915703966,21797827683122180,11833908965571206,19926767795778756,19535869590407552,24471592178858716⟩,⟨14177613652,9709298595171444,12839818879552600,20409802591057472,7449373277572120,17158657695129908,17004004166315330,22956314363637472⟩,⟨12055822340,8517973231961997,12839816757761288,19480968112026300,7449371155780808,15967332331920464,17004002044524018,22225967432358784⟩,⟨11838259804,8517973014399461,12839816540198752,19480967894463764,7449370938218272,15967332114357928,17004001826961482,22225967214796248⟩,⟨4705740680,7296859559426750,6945471748583244,18528907595773784,7301968484044027,14746218659385218,14247435526886592,21477356652552560⟩,⟨4604099360,7296859457785430,6945471646941924,14242326500627996,6954255821531119,14391487172031588,13899722864373684,21336954214874156⟩]
private theorem credit : claim92 p_31_11_0_0_0 mn introIndices startCap (flat92 47656415129221088) qs92 = true := by decide +kernel
private theorem amount : price p_31_11_0_0_0 lg 47656415129221088 ≤ 87713716335419577 := by decide +kernel
theorem cert : Cert p_31_11_0_0_0 vx1 87713716335419577 := approve _ lg mn tickets _ success 47656415129221088 qs92 credit amount
theorem total : totalFee p_31_11_0_0_0 87713716335419577 ≤ 91112049152240337 := by decide +kernel
end p_31_11_0_0_0_v
namespace p_31_11_1_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx8,
vx0,
![0,127645609781,2345312416,0],
vx31,
vx0,
![840461930408,0,9716325098,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,167909128072,192224184207,446274473],
![17903785964123,579296654299,0,0],
![194257694993,356733300577,253611983,0],
![30139708971385,0,0,0],
![26371851282980,156967564493,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx13
  | some i => match i.val with
    | 1 => ![720380592708,55813616585,13372966818,223248150]
    | 3 => ![1385420452708,70021566747,21666955998,190228790]
    | 4 => ![1046538784810,69765154771,17443783704,207053830]
    | 5 => ![1200642215777,92830003614,14775211748,497176258]
    | 7 => vx13
    | 9 => ![1313785939277,94153650249,16185217669,490670270]
    | 10 => vx13
    | 12 => ![2007804976720,109499219400,24281012180,456212810]
    | 13 => vx13
    | 15 => ![1755664192258,103683538059,21691945784,468732310]
    | 16 => ![2374663354747,123214776315,29405967604,437999310]
    | 17 => ![1506726733926,96039538120,17571607161,481625570]
    | 18 => vx13
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt1,rt0,rt0,rt0,rt283,rt1,rt211,rt2,rt2,rt246,rt0,(170772777,1527269),rt0,rt1,rt1,rt0,(155207742,1704077),rt2,(73589124,3738122),(39475491,7084544),rt6,(227293019,1123246),rt473,rt677] [rt27,rt27,rt27,rt27,rt27,rt27,rt83,rt83,rt129,rt129,rt83,rt65,rt65,rt65,rt678,rt65,rt65,rt65,rt678,rt65,(59438531,4660656),rt473,(150231309,1760923),rt473,rt677],
quote90 11901 70020689866 6423474083 249784229 996198 173551706 1504246 [rt2,rt0,rt3,rt0,rt0,rt7,rt1,(160363844,1645178),rt0,rt3,(139761008,1906678),rt7,rt0,rt3,rt7,rt1,rt0,rt2,rt11,(96312381,2823960),(51653032,5383351),rt2,(235887826,1074696),rt679,rt680] [rt68,rt68,rt68,rt68,rt68,rt68,rt474,rt474,(148545866,1780175),rt2,rt474,rt148,rt148,rt148,rt7,rt148,rt148,rt148,rt3,rt148,rt148,(153907722,1718927),(155912124,1696030),rt679,rt680],
quote90 11901 69764371223 6433335743 170456489 1529890 172710670 1511214 [rt1,rt0,rt2,rt0,rt2,rt681,rt1,rt637,rt0,(188033446,1384267),(115845588,2321969),rt3,rt3,rt0,rt0,rt1,rt1,rt2,rt6,(84742047,3229393),(45447775,6135565),rt6,(231511482,1099417),rt682,rt683] [rt61,rt61,rt61,rt61,rt61,rt61,rt475,rt475,rt684,rt684,rt475,rt149,rt149,rt149,rt685,rt149,rt149,rt149,rt685,rt149,rt149,(152460361,1735460),(153019540,1729073),rt682,rt683],
quote90 11901 92829209769 5424209897 135552330 1970075 0 0 [rt3,rt1,rt0,rt2,rt2,rt3,rt2,rt638,rt3,rt7,(92661550,2941327),rt2,rt2,rt2,rt2,rt0,rt0,(155037876,1706017),rt0,(73525558,3741593),(39432287,7092304),rt2,rt2,rt686,rt687] [rt62,rt62,rt62,rt62,rt62,rt62,rt476,rt476,rt688,rt688,rt476,rt150,rt150,rt150,(104163495,2597468),rt150,rt150,rt150,(104163495,2597468),rt150,rt150,(150003455,1763525),(150215418,1761104),rt686,rt687],
quote90 11901 92503130820 5323931673 131413989 2032412 0 0 [rt0,rt1,rt1,rt1,rt0,rt59,rt52,rt35,rt0,rt56,rt49,rt0,rt130,rt0,rt0,rt1,rt3,rt186,rt0,rt105,rt90,rt6,rt247,rt84,rt85] [rt8,rt8,rt8,rt8,rt8,rt8,rt13,rt13,rt24,rt24,rt13,rt4,rt4,rt4,rt46,rt4,rt4,rt4,rt46,rt4,rt4,rt234,rt212,rt84,rt85],
quote90 11901 94152827535 5344340141 148488164 1780835 0 0 [rt2,rt1,rt0,rt2,rt1,rt2,rt0,rt639,rt6,(163362862,1610920),(100646279,2698291),rt0,rt2,rt1,rt0,rt0,(190857094,1360874),(163183564,1612968),rt1,(77388588,3549450),(41504059,6732266),rt1,(228730122,1115128),rt689,rt690] [rt63,rt63,rt63,rt63,rt63,rt63,rt477,rt477,rt691,rt691,rt477,rt151,rt151,rt151,rt692,rt151,rt151,rt151,rt692,rt151,rt151,(150377365,1759254),(151181175,1750072),rt689,rt690],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt1,rt3,rt1,rt1,rt1,rt59,rt52,rt35,rt6,rt56,rt49,rt0,rt2,rt1,rt248,rt1,rt2,rt186,rt0,rt105,rt90,rt36,rt1,rt84,rt85] [rt8,rt8,rt8,rt8,rt8,rt8,rt13,rt13,rt24,rt24,rt13,rt4,rt4,rt4,rt46,rt4,rt4,rt4,rt46,rt4,rt4,rt234,rt212,rt84,rt85],
quote90 11901 109498409536 4290465535 222761509 1148843 0 0 [rt0,rt1,rt0,rt0,rt0,rt7,rt0,(168618081,1550890),rt0,rt67,rt2,rt7,rt7,rt2,rt9,rt0,rt1,rt0,rt7,(99568847,2729533),(54212240,5123044),rt2,(237119546,1067738),(152416990,1735955),(157984200,1672361)] [rt2,rt2,rt2,rt2,rt2,rt2,(102552817,2643007),(102552817,2643007),(159029174,1660424),(159029174,1660424),(102552817,2643007),rt43,rt43,rt43,(143205904,1854786),rt43,rt43,rt43,rt3,rt43,(81627760,3356445),(154575190,1711302),(156726240,1686731),(152416990,1735955),(157984200,1672361)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt1,rt1,rt2,rt1,rt213,rt59,rt52,rt35,rt6,rt56,rt49,rt6,rt130,rt0,rt3,rt6,rt2,rt186,rt1,rt105,rt90,rt6,rt1,rt84,rt85] [rt8,rt8,rt8,rt8,rt8,rt8,rt13,rt13,rt24,rt24,rt13,rt4,rt4,rt4,rt46,rt4,rt4,rt4,rt46,rt4,rt4,rt234,rt212,rt84,rt85],
quote90 11901 103682711874 4122055922 199008606 1293340 0 0 [rt1,rt0,rt1,rt2,rt1,rt2,rt9,(150638453,1756272),rt3,rt7,(131830357,2026140),rt0,rt3,rt2,rt0,rt3,rt0,(194996263,1326581),rt0,(92475514,2947772),(49595291,5611502),rt0,(234436576,1082894),(151666370,1744530),rt85] [rt481,rt481,rt481,rt481,rt481,rt481,(90356784,3021177),(90356784,3021177),rt7,(140116724,1901320),(90356784,3021177),rt286,rt286,rt286,(131009871,2038499),rt286,rt286,rt286,(131009871,2038499),rt286,rt286,(152984291,1729475),(154952907,1706988),(151666370,1744530),rt85],
quote90 0 123213924811 0 250671290 991188 0 0 [rt6,rt1,rt6,rt0,rt6,rt1,rt1,rt1,rt0,rt0,rt0,rt0,rt2,rt1,rt0,rt1,rt0,rt0,rt1,(113609820,2372171),(60929779,4542724),rt6,(242430381,1037739),rt693,rt694] [rt64,rt64,rt64,rt64,rt64,rt64,rt480,rt480,rt0,(186546295,1396588),rt480,rt152,rt152,rt152,rt2,rt152,rt152,rt152,(160950814,1638473),rt152,rt152,(158327107,1668444),(160236483,1646633),rt693,rt694],
quote90 11901 96038713924 5180950654 161207334 1635543 0 0 [rt2,rt11,rt7,rt3,rt0,rt0,rt2,(122024991,2203289),rt0,rt0,(114262436,2356606),rt0,rt9,rt3,rt3,rt0,rt2,rt7,rt3,(81186916,3374430),(45036999,6193729),rt0,(230166795,1107013),(150925286,1752995),(156963674,1684019)] [rt482,rt482,rt482,rt482,rt482,rt482,(78315696,3505459),(78315696,3505459),(121444548,2214437),(121444548,2214437),(78315696,3505459),rt91,rt91,rt91,(118968784,2261986),rt91,rt91,rt91,(118968784,2261986),rt91,(67812534,4069223),(150893254,1753361),(152130757,1739225),(150925286,1752995),(156963674,1684019)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt1,rt2,rt3,rt6,rt1,rt2,rt0,rt35,rt6,rt56,rt49,rt1,rt130,rt6,rt248,rt6,rt640,rt186,rt0,rt105,rt90,rt36,rt247,rt84,rt85] [rt8,rt8,rt8,rt8,rt8,rt8,rt13,rt13,rt24,rt24,rt13,rt4,rt4,rt4,rt46,rt4,rt4,rt4,rt46,rt4,rt4,rt234,rt212,rt84,rt85],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt3,rt2,rt0,rt1,rt2,rt52,rt35,rt1,rt56,rt49,rt2,rt2,rt2,rt2,rt1,rt640,rt186,rt2,rt105,rt90,rt6,rt247,rt84,rt85] [rt8,rt8,rt8,rt8,rt8,rt8,rt13,rt13,rt24,rt24,rt13,rt4,rt4,rt4,rt46,rt4,rt4,rt4,rt46,rt4,rt4,rt234,rt212,rt84,rt85]]
private theorem success : checkAll p_31_11_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨11228606707608070,29808490430932392,27821917536732928,40493158105947608,23494572240737272,35639384435179192,36918209419413328,43154378459745600⟩,⟨11228592647889566,24232966791729200,23296455069071276,33293149904660128,20305407142405176,29976810074095144,30667408835345348,37331132458784544⟩,⟨11228592389401844,20526256563500960,18016765001316560,26104838432237032,16380297913316108,24325473737155352,22623862961653712,29359448042314312⟩,⟨11228592156934180,18364008848684672,18016764768848896,24223890890252976,16380297680848444,22477758196818096,22623862729186048,27793032674809296⟩,⟨10843181478176934,17854335917557604,17262523057237292,23122059038338728,15984789092533290,21743090058605744,21596732261094036,26561295825323216⟩,⟨6214977544046251,17854335461739312,16460104904036454,22463593192422796,12676692926335850,21244531379576156,20326631985466004,25510888051711080⟩,⟨4289912676128628,14934115193895810,13532906497076668,21146643250979216,9354717806966830,20004522831994588,17056678431803140,23551847114151452⟩,⟨1838329632134891,12378512177142638,12491200575334840,19318634578463944,9354715860913004,17447574691120580,17056676485749314,21992399074200480⟩,⟨34689549152748,9168123640405822,10360623707108412,17930607418613244,6550213987888273,15657404642897436,14524808993871154,20477119191193288⟩,⟨34687246661064,8047454578251183,10360621404616728,17001772758881704,6550211685396589,14539955634269658,14524806691379470,19746772079214224⟩,⟨34687029130858,8047454360720977,10360621187086522,17001772541351498,6550211467866383,14539955416739452,14524806473849264,19746771861684016⟩,⟨26004421312,6898768259230380,6732505568059573,16049716702344608,6550208795030313,13394569870113886,13282688358668572,18998165759123388⟩,⟨15118245896,6898757373054964,5772532557450860,12671274812259926,6046116346082456,13085235097705924,11818633785287420,18857752536910888⟩]
private theorem credit : claim92 p_31_11_1_0_0 mn introIndices startCap (flat92 45177232676363232) qs92 = true := by decide +kernel
private theorem amount : price p_31_11_1_0_0 lg 45177232676363232 ≤ 85234533882602009 := by decide +kernel
theorem cert : Cert p_31_11_1_0_0 vx1 85234533882602009 := approve _ lg mn tickets _ success 45177232676363232 qs92 credit amount
theorem total : totalFee p_31_11_1_0_0 85234533882602009 ≤ 88632866699422769 := by decide +kernel
end p_31_11_1_0_0_v
namespace p_31_11_8_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx8,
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
![48789013289,326117195344,6492513274,668572337],
![16949868232975,438589524039,170142495006,0],
![28139869460640,4118517195,0,0],
![0,536444553014,0,0],
vx37] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx32
  | some i => match i.val with
    | 1 => ![720380592707,55813531813,13372966819,223248426]
    | 3 => ![1301230193321,69147315479,23298805299,185218346]
    | 4 => ![1048627922113,69665670846,17410815255,201757226]
    | 5 => ![1196847644746,92795812314,14868167029,498793462]
    | 7 => vx32
    | 9 => ![1304777504896,94006854834,16680363500,489508386]
    | 10 => ![1164446109952,92503960328,14324132650,512602741]
    | 12 => ![2095342292746,104978074628,24281012202,437748466]
    | 13 => vx32
    | 15 => ![1895112457096,102709876872,21177941781,450857806]
    | 16 => ![2268721020356,119479557691,31885759129,426396966]
    | 17 => ![1742417512486,98159499912,19749919389,460854426]
    | 18 => vx32
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt1,rt0,rt0,rt0,rt283,rt1,rt211,rt0,rt472,rt246,rt3,(127536791,2097431),rt0,rt0,rt0,rt0,(115912488,2320684),rt1,(73589098,3738124),(30374523,9246919),rt1,rt1,rt483,rt695] [rt27,rt27,rt27,rt27,rt27,rt27,rt83,rt83,rt129,rt129,rt83,rt65,rt65,rt65,rt484,rt65,rt65,rt65,rt484,rt65,(61620113,4488131),rt483,(139380078,1912416),rt483,rt695],
quote90 11901 69146529303 6457106730 246155109 1016698 170683402 1528010 [rt1,rt3,rt0,rt0,rt0,rt11,rt2,rt0,rt1,rt7,(133819574,1996176),rt3,rt3,rt9,rt2,rt1,rt1,(157730325,1675261),rt2,(100783176,2694321),(41010459,6814426),rt0,rt1,rt696,rt697] [rt145,rt145,rt145,rt145,rt145,rt145,rt249,rt249,rt3,rt641,rt249,rt108,rt108,rt108,rt698,rt108,rt108,rt108,rt698,rt108,(83196999,3292425),(143513906,1850147),(146178598,1810008),rt696,rt697],
quote90 11901 69664889316 6437163232 229089618 1113097 172384249 1513918 [rt1,rt3,rt0,rt3,rt2,rt1,rt2,(130807314,2041551),rt2,rt2,(115993024,2319138),rt1,(153538656,1723143),rt0,rt1,rt0,rt2,(139544420,1909941),rt1,(84651697,3233079),(36385061,7696129),rt6,rt1,rt699,rt700] [rt131,rt131,rt131,rt131,rt131,rt131,rt250,rt250,rt485,rt485,rt250,rt109,rt109,rt109,rt486,rt109,rt109,rt109,rt486,rt109,(73813558,3725867),(141624754,1878604),(142145728,1870756),rt699,rt700],
quote90 11901 92795023979 5425567858 136405131 1957229 0 0 [rt0,rt2,rt2,rt1,rt0,rt7,rt11,(103251101,2622759),rt11,rt2,(92393747,2950605),rt3,(127049291,2106794),rt9,rt3,rt2,(181958040,1434601),(115469420,2329194),rt1,(73780205,3727688),(30261833,9281081),rt3,(210947896,1215575),rt701,rt702] [rt132,rt132,rt132,rt132,rt132,rt132,rt251,rt251,rt642,rt642,rt251,rt110,rt110,rt110,rt487,rt110,rt110,rt110,rt487,rt110,(61391502,4506210),(139123844,1916276),(139427855,1911696),rt701,rt702],
quote90 11901 92503130820 5323931673 131413989 2032412 0 0 [rt3,rt2,rt0,rt0,rt1,rt59,rt52,rt35,rt0,rt3,rt49,rt1,rt54,rt0,rt0,rt0,rt0,rt55,rt0,rt69,rt37,rt6,rt1,rt21,rt23] [rt8,rt8,rt8,rt8,rt8,rt8,rt13,rt13,rt24,rt24,rt13,rt4,rt4,rt4,rt25,rt4,rt4,rt4,rt25,rt4,rt38,rt235,rt82,rt21,rt23],
quote90 11901 94006061759 5350210654 153030786 1728944 0 0 [rt3,rt1,rt1,rt0,rt0,rt3,rt1,(115835798,2322157),rt6,(162330965,1622708),(100010538,2716725),rt1,(135598873,1969374),rt6,rt0,rt2,(194202610,1333157),(123239753,2179959),rt6,(78745126,3485083),(32238137,8704744),rt6,(212825820,1204967),rt703,rt704] [rt133,rt133,rt133,rt133,rt133,rt133,rt252,rt252,rt488,rt488,rt252,rt111,rt111,rt111,rt489,rt111,rt111,rt111,rt489,rt111,(65400786,4220683),(139931026,1904117),(140669085,1892999),rt703,rt704],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt1,rt0,rt2,rt1,rt59,rt52,rt35,rt6,rt3,rt49,rt2,rt54,rt6,rt1,rt3,rt2,rt55,rt1,rt69,rt37,rt6,rt87,rt21,rt23] [rt8,rt8,rt8,rt8,rt8,rt8,rt13,rt13,rt24,rt24,rt13,rt4,rt4,rt4,rt25,rt4,rt4,rt4,rt25,rt4,rt38,rt235,rt82,rt21,rt23],
quote90 11901 104977209581 4488740249 202924386 1260898 0 0 [rt0,rt0,rt0,rt0,rt1,rt7,rt0,(168618081,1550890),rt2,rt9,(155801985,1697289),rt9,rt9,rt2,rt7,rt2,rt0,rt0,rt3,rt635,(46714164,5966670),rt0,rt0,(141826356,1875567),(151421519,1747327)] [rt490,rt490,rt490,rt490,rt490,rt490,(106786984,2534897),(106786984,2534897),rt2,(165595119,1585421),(106786984,2534897),rt43,rt43,rt43,(121039226,2222222),rt43,rt43,rt43,rt7,rt43,(94767978,2868743),(145843470,1815056),(145875009,1814581),(141826356,1875567),(151421519,1747327)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt1,rt6,rt2,rt0,rt213,rt2,rt52,rt35,rt6,rt56,rt49,(283717815,875036),rt54,rt1,rt0,rt36,rt2,rt55,rt6,rt69,rt37,rt6,rt1,rt21,rt23] [rt8,rt8,rt8,rt8,rt8,rt8,rt13,rt13,rt24,rt24,rt13,rt4,rt4,rt4,rt25,rt4,rt4,rt4,rt25,rt4,rt38,rt235,rt82,rt21,rt23],
quote90 11901 102709085939 4168559547 194292974 1332408 0 0 [rt0,rt1,rt2,rt0,rt0,rt1,rt3,(147068982,1797046),rt9,rt3,(141671441,1877901),rt0,(182361785,1431256),rt11,rt0,rt11,rt1,(165740473,1583761),rt0,(91067259,2996562),(43047758,6486165),rt0,rt1,(141230275,1884546),rt23] [rt3,rt3,rt3,rt3,rt3,rt3,(97101882,2801067),(97101882,2801067),rt3,rt3,(97101882,2801067),rt187,rt187,rt187,(111354124,2425970),rt187,rt187,rt187,(111354124,2425970),rt187,(87330021,3126041),(143749618,1846596),(143749618,1846596),(141230275,1884546),rt23],
quote90 3467 119478740150 30012800 202924386 1260898 0 0 [rt1,rt2,rt1,rt2,rt6,rt0,rt2,(221428822,1156371),rt0,rt1,(168037615,1557520),rt6,rt2,rt2,rt2,rt1,rt1,rt2,rt3,(120403744,2234426),(49888904,5576635),rt6,rt1,(142342503,1867792),(151774632,1743293)] [rt491,rt491,rt491,rt491,rt491,rt491,rt7,rt7,(178599835,1462423),(178599835,1462423),rt7,rt366,rt366,rt366,(129425551,2062365),rt366,rt366,rt366,(129425551,2062365),rt366,(101208501,2681988),(147140129,1796233),(151083740,1751185),(142342503,1867792),(151774632,1743293)],
quote90 11901 98158711373 5094300531 181191851 1440949 0 0 [rt7,rt3,rt2,rt0,rt0,rt2,rt1,rt3,rt0,rt1,rt11,rt3,rt7,rt1,rt2,rt3,rt0,rt9,rt3,(87154869,3132110),(40251762,6945102),rt1,rt1,(140775704,1891393),rt23] [rt7,rt7,rt7,rt7,rt7,rt7,(89716040,3043376),(89716040,3043376),(139123119,1916287),rt3,(89716040,3043376),rt367,rt367,rt367,(103968282,2602124),rt367,rt367,rt367,(103968282,2602124),rt367,(81657848,3355217),(142771521,1861330),(142771521,1861330),(140775704,1891393),rt23],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt2,rt3,rt1,rt6,rt1,rt59,rt52,rt35,rt1,rt56,rt49,rt6,rt54,rt6,rt1,rt6,rt2,rt55,rt1,rt69,rt37,rt6,rt1,rt21,rt23] [rt8,rt8,rt8,rt8,rt8,rt8,rt13,rt13,rt24,rt24,rt13,rt4,rt4,rt4,rt25,rt4,rt4,rt4,rt25,rt4,rt38,rt235,rt82,rt21,rt23],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt3,rt1,rt0,rt0,rt2,rt2,rt0,rt35,rt1,rt56,rt49,rt0,rt54,rt2,rt1,rt1,rt0,rt55,rt0,rt69,rt37,rt6,rt1,rt21,rt23] [rt8,rt8,rt8,rt8,rt8,rt8,rt13,rt13,rt24,rt24,rt13,rt4,rt4,rt4,rt25,rt4,rt4,rt4,rt25,rt4,rt38,rt235,rt82,rt21,rt23]]
private theorem success : checkAll p_31_11_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨13707774445705970,32287658169030292,30301085274830832,42972325844045504,25973739978835176,38118552173277096,39397377157511224,45633546197843504⟩,⟨13707772345638602,26712146489478236,25775634766820320,35772329602409168,22784586840154212,32455989771844176,33146588533094392,39810312156533576⟩,⟨13707772176803138,23005436350902260,20495944788717852,28584018219638324,18859477700717400,26804653524556656,25103042749054988,31838627829715604⟩,⟨13707771397077658,20843188088828144,20495944008992372,26703070130396456,18859476920991920,24956937436961580,25103041969329508,30272211914952772⟩,⟨13322360774539554,20333515213920228,19741702353599920,25601238334701352,18463968388895912,24222269354968372,24075911557456648,29040475121685852⟩,⟨8694156779344757,20333514697037844,18939284139334988,24942772427721328,15155872161634366,23723710614874688,22805811220764532,27990067287009620⟩,⟨6769104715746469,17413307233513922,16012098536694502,23625835290597052,11833909846584596,22483714871612404,19535870471420972,26031039153769292⟩,⟨4254893139293477,14857699507950258,14986043862054452,21797821909271348,11833903191720344,19926762021927956,19535863816556720,24471586405007892⟩,⟨8235056396,9709292652614188,12839812936995346,20409796648500216,7449367335014862,17158651752572654,17003998223758078,22956308421080224⟩,⟨6877226364,8517968053366021,12839811579165314,19480962933430324,7449365977184830,15967327153324490,17003996865928046,22225962253762808⟩,⟨6757821274,8517967933960931,12839811459760224,19480962814025232,7449365857779740,15967327033919400,17003996746522956,22225962134357720⟩,⟨5854444124,7296860708130194,6945472897286688,18528908744477228,7301969632747471,14746219808088662,14247436675590036,21477357801256004⟩,⟨5752855288,7296860606541358,6945472795697852,14242327649383924,6954256970287047,14391488320787516,13899724013129612,21336955363630084⟩]
private theorem credit : claim92 p_31_11_8_0_0 mn introIndices startCap (flat92 47656385517992520) qs92 = true := by decide +kernel
private theorem amount : price p_31_11_8_0_0 lg 47656385517992520 ≤ 84025017131292955 := by decide +kernel
theorem cert : Cert p_31_11_8_0_0 vx1 84025017131292955 := approve _ lg mn tickets _ success 47656385517992520 qs92 credit amount
theorem total : totalFee p_31_11_8_0_0 84025017131292955 ≤ 87423349948113715 := by decide +kernel
end p_31_11_8_0_0_v
namespace p_31_11_9_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx8,
vx0,
![0,0,2836752335,1213378495],
![0,83282467629,9224875829,0],
vx0,
![294650848796,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![48789013289,326117195344,5236768490,668572337],
![16949868232975,444921957264,171398239790,0],
![603926071521,0,0,0],
![27535943389120,372306753561,0,0],
![26707074473190,161923883424,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1164446109952,92504220350,14324132440,512602741]
  | some i => match i.val with
    | 1 => ![720380592706,55813531813,13372966818,223248426]
    | 3 => ![1301230193321,69147315479,23298805298,185218346]
    | 4 => ![1048627922113,69665670846,17410815254,201757226]
    | 5 => ![1196847644745,92795812314,14868167028,498793462]
    | 7 => vx33
    | 9 => ![1304777504895,94006854834,16680363499,489508386]
    | 10 => vx33
    | 12 => ![2036419380885,102709876872,24811349568,441605786]
    | 13 => vx33
    | 15 => ![1848389055645,102709876872,21390291109,453916506]
    | 16 => ![2244349103679,118694069693,32456233688,427992746]
    | 17 => ![1531480347745,95738534772,17384665368,474666026]
    | 18 => vx33
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt0,rt0,rt2,rt0,rt2,rt1,rt211,rt0,rt472,rt246,rt0,(127536791,2097431),rt0,rt1,rt6,rt0,(115912488,2320684),rt0,(73589098,3738124),(30374523,9246919),rt1,(210875612,1215984),rt483,rt695] [rt27,rt27,rt27,rt27,rt27,rt27,rt83,rt83,rt129,rt129,rt83,rt65,rt65,rt65,rt484,rt65,rt65,rt65,rt484,rt65,(61620113,4488131),rt483,(139380078,1912416),rt483,rt695],
quote90 11901 69146529303 6457106730 170456489 1529890 170683402 1528010 [rt1,rt2,rt1,rt1,rt0,rt0,rt1,rt2,rt1,rt7,(133819574,1996176),rt3,rt2,rt7,rt11,rt0,rt1,(157730325,1675261),rt11,(100783176,2694321),(41010459,6814426),rt2,rt1,rt696,rt697] [rt145,rt145,rt3,rt145,rt145,rt145,rt249,rt249,rt641,rt641,rt249,rt108,rt108,rt108,rt698,rt108,rt108,rt108,rt698,rt108,(83196999,3292425),(143513906,1850147),(146178598,1810008),rt696,rt697],
quote90 11901 69664889316 6437163232 229089618 1113097 172384249 1513918 [rt6,rt0,rt1,rt0,rt6,(216508680,1184164),rt0,(130807314,2041551),rt0,rt2,(115993024,2319138),rt1,(153538656,1723143),rt2,rt2,rt0,rt0,(139544420,1909941),(305919642,797002),(84651697,3233079),(36385061,7696129),rt6,(215059911,1192348),rt699,rt700] [rt131,rt131,rt131,rt131,rt131,rt131,rt250,rt250,rt485,rt485,rt250,rt109,rt109,rt109,rt486,rt109,rt109,rt109,rt486,rt109,(73813558,3725867),(141624754,1878604),(142145728,1870756),rt699,rt700],
quote90 11901 92795023979 5425567858 136405131 1957229 0 0 [rt1,rt0,rt0,rt0,rt2,rt2,rt7,(103251101,2622759),rt7,rt2,(92393747,2950605),rt2,(127049291,2106794),rt2,rt1,rt3,(181958040,1434601),(115469420,2329194),rt1,(73780205,3727688),(30261833,9281081),rt2,rt1,rt701,rt702] [rt132,rt132,rt132,rt132,rt132,rt132,rt251,rt251,rt642,rt642,rt251,rt110,rt110,rt110,rt487,rt110,rt110,rt110,rt487,rt110,(61391502,4506210),(139123844,1916276),(139427855,1911696),rt701,rt702],
quote90 11901 92503130820 5323931673 131413989 2032412 0 0 [rt2,rt0,rt6,rt6,rt0,rt59,rt52,rt35,rt1,rt56,rt49,rt2,rt54,rt1,rt0,rt2,rt2,rt55,rt0,rt69,rt37,rt36,rt87,rt21,rt23] [rt8,rt8,rt8,rt8,rt8,rt8,rt13,rt13,rt24,rt24,rt13,rt4,rt4,rt4,rt25,rt4,rt4,rt4,rt25,rt4,rt38,rt235,rt82,rt21,rt23],
quote90 11901 94006061759 5350210654 153030786 1728944 0 0 [rt2,rt0,rt2,rt2,rt1,rt2,rt1,(115835798,2322157),rt1,rt2,(100010538,2716725),rt2,(135598873,1969374),rt6,rt1,rt0,(194202610,1333157),(123239753,2179959),rt6,(78745126,3485083),(32238137,8704744),rt6,(212825820,1204967),rt703,rt704] [rt133,rt133,rt133,rt133,rt133,rt133,rt252,rt252,rt488,rt488,rt252,rt111,rt111,rt111,rt489,rt111,rt111,rt111,rt489,rt111,(65400786,4220683),(139931026,1904117),(140669085,1892999),rt703,rt704],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt6,rt1,rt2,rt3,rt59,rt52,rt35,rt6,rt56,rt49,rt3,rt54,rt1,rt368,rt0,rt2,rt55,rt3,rt69,rt37,rt6,rt87,rt21,rt23] [rt8,rt8,rt8,rt8,rt8,rt8,rt13,rt13,rt24,rt24,rt13,rt4,rt4,rt4,rt25,rt4,rt4,rt4,rt25,rt4,rt38,rt235,rt82,rt21,rt23],
quote90 11901 102709085939 4588207553 202924386 1260898 0 0 [rt2,rt2,rt0,rt2,rt1,rt11,rt0,(172300979,1514608),rt1,rt9,(151643703,1744789),rt2,rt9,rt7,rt9,rt1,rt1,rt3,rt9,(101021801,2687402),(45635228,6109023),rt0,rt1,(141650944,1878209),(151301513,1748698)] [rt3,rt3,rt3,rt3,rt3,rt3,rt9,rt9,(161175462,1635907),rt3,rt9,rt369,rt369,rt369,(118189132,2276960),rt369,rt369,rt369,(118189132,2276960),rt369,(92579165,2944181),(145402800,1821694),(146238254,1809109),(141650944,1878209),(151301513,1748698)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt6,rt0,rt1,rt213,rt59,rt52,rt35,rt0,rt56,rt49,rt6,rt54,rt6,rt3,rt6,rt0,rt55,rt1,rt69,rt37,rt6,rt87,rt21,rt23] [rt8,rt8,rt8,rt8,rt8,rt8,rt13,rt13,rt24,rt24,rt13,rt4,rt4,rt4,rt25,rt4,rt4,rt4,rt25,rt4,rt38,rt235,rt82,rt21,rt23],
quote90 11901 102709085939 4168559547 196241131 1316268 0 0 [rt2,rt1,rt2,rt2,rt1,rt2,rt7,(148543628,1780201),rt9,rt2,(138374092,1927570),rt0,rt0,rt3,rt1,rt3,rt0,(162376654,1622186),rt2,(91649037,2976406),(42192205,6617724),rt6,(217706574,1177397),(141091180,1886641),(150918559,1753072)] [rt3,rt3,rt3,rt3,rt3,rt3,(94841873,2866601),(94841873,2866601),rt11,rt3,(94841873,2866601),rt370,rt370,rt370,(109094114,2479872),rt370,rt370,rt370,(109094114,2479872),rt370,(85594381,3194620),(143895063,1844405),(143895063,1844405),(141091180,1886641),(150918559,1753072)],
quote90 4473 118693199991 49957031 250671290 991188 0 0 [rt36,rt1,rt36,rt1,rt1,rt1,rt0,rt1,rt3,rt0,rt3,rt2,rt0,rt2,rt0,rt6,rt1,(190883506,1360655),rt2,(121966688,2204409),(49442629,5629630),rt6,rt1,(142269948,1868885),(151724995,1743860)] [rt492,rt492,rt492,rt492,rt492,rt492,(113994440,2362997),(113994440,2362997),(176771756,1477569),(176771756,1477569),(113994440,2362997),rt371,rt371,rt371,(128246682,2083797),rt371,rt371,rt371,(128246682,2083797),rt371,(100303154,2708240),(146957857,1798315),(151474476,1746722),(142269948,1868885),(151724995,1743860)],
quote90 11901 95737751330 5193251823 159492271 1655134 0 0 [rt9,rt9,rt7,rt0,rt1,rt0,rt2,rt7,rt0,(188299219,1382065),(116009328,2318825),rt0,rt7,rt3,rt0,rt3,rt3,rt7,rt3,(80674720,3395326),(36389292,7695189),rt6,(213555666,1200845),(140147746,1900853),(150273124,1760445)] [rt493,rt493,rt493,rt493,rt493,rt493,(79513020,3448647),(79513020,3448647),(123301243,2178778),(123301243,2178778),(79513020,3448647),rt372,rt372,rt372,(93765262,2903088),rt372,rt372,rt372,(93765262,2903088),rt372,(73822141,3725398),(141151484,1885733),(141151484,1885733),(140147746,1900853),(150273124,1760445)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt1,rt3,rt0,rt6,rt0,rt59,rt52,rt35,rt1,rt56,rt49,rt6,rt54,rt6,rt1,rt1,rt3,rt55,rt2,rt69,rt37,rt1,rt87,rt21,rt23] [rt8,rt8,rt8,rt8,rt8,rt8,rt13,rt13,rt24,rt24,rt13,rt4,rt4,rt4,rt25,rt4,rt4,rt4,rt25,rt4,rt38,rt235,rt82,rt21,rt23],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt3,rt0,rt0,rt0,rt2,rt59,rt0,rt35,rt0,rt56,rt49,rt1,rt54,rt2,rt0,rt6,rt3,rt55,rt0,rt69,rt37,rt6,rt0,rt21,rt23] [rt8,rt8,rt8,rt8,rt8,rt8,rt13,rt13,rt24,rt24,rt13,rt4,rt4,rt4,rt25,rt4,rt4,rt4,rt25,rt4,rt38,rt235,rt82,rt21,rt23]]
private theorem success : checkAll p_31_11_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨11228647450678114,29808531174002432,27821958279802964,40493198849017648,23494612983807312,35639425178249232,36918250162483376,43154419202815648⟩,⟨11228645351130614,24233019494970244,23296507772312328,33293202607901180,20305459845646220,29976862777336192,30667461538586396,37331185162025584⟩,⟨11228645182562434,20526309356661556,18016817794477148,26104891225397616,16380350706476696,24325526530315944,22623915754814308,29359500835474904⟩,⟨11228644402956400,18364061094706888,18016817014871112,24223943136275200,16380349926870662,22477810442840320,22623914975208272,27793084920831520⟩,⟨10843233750436342,17854388189817012,17262575329496702,23122111310598136,15984841364792696,21743142330865152,21596784533353448,26561348097582640⟩,⟨6215029755287992,17854387672981032,16460157115278176,22463645403664516,12676745137577570,21244583590817872,20326684196707732,25510940262952812⟩,⟨4289954105265548,14934156623033042,13532947926213584,21146684680116124,9354759236103714,20004564261131440,17056719860940056,23551888543288360⟩,⟨1994431453576534,12378554077188736,12452227495031756,19318676478509792,9354757760958830,17447616591166378,17056718385795172,21992440974246328⟩,⟨60816038310122,9159504316706456,10360637545499228,17930621257004096,6550227826279075,15657418481288244,14524822832261972,20477133029584096⟩,⟨60815034624950,8043099843279404,10360636541814056,17001787896079062,6550226822593903,14539970771466978,14524821828576800,19746787216411544⟩,⟨60814896921082,8043099705575536,10360636404110188,17001787758375194,6550226684890035,14539970633763110,14524821690872932,19746787078707676⟩,⟨41141840994,6898783396650062,6732520705479257,16049731839764290,6550223932449989,13394585007533568,13282703496088254,18998180896543072⟩,⟨23656668884,6898765911477952,5772541095873848,12671283350682914,6046124884505444,13085243636128912,11818642323710408,18857761075333876⟩]
private theorem credit : claim92 p_31_11_9_0_0 mn introIndices startCap (flat92 45177258522072920) qs92 = true := by decide +kernel
private theorem amount : price p_31_11_9_0_0 lg 45177258522072920 ≤ 81545890135418769 := by decide +kernel
theorem cert : Cert p_31_11_9_0_0 vx1 81545890135418769 := approve _ lg mn tickets _ success 45177258522072920 qs92 credit amount
theorem total : totalFee p_31_11_9_0_0 81545890135418769 ≤ 84944222952239529 := by decide +kernel
end p_31_11_9_0_0_v
namespace p_31_13_9_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx38,
vx0,
![0,0,10100200404,1452311334],
vx0,
![0,105115873811,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![105028762022,324507333173,4773860472,537513908],
![16929621610831,435702618611,172805440766,51357498],
![761249467789,10860691499,0,0],
![27398866614996,541676367730,0,0],
vx37] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1515229167216,101591043919,15341267168,477363346]
  | some i => match i.val with
    | 1 => ![720380497283,55813530657,13372966650,223247452]
    | 3 => ![1292712203953,69030606346,23463908125,185776552]
    | 4 => ![988611873223,68891858585,18357914034,205686572]
    | 5 => vx39
    | 7 => ![1515229167216,101591043919,15854077506,477363346]
    | 9 => ![1515229167216,101591043919,23178657878,477363346]
    | 10 => vx39
    | 12 => ![2289589384682,112762421265,26242439961,409129197]
    | 13 => ![1515229167216,101591043919,15341267168,477363346]
    | 15 => ![2091707855835,108633213898,22687482710,422083777]
    | 16 => ![2585940607622,125431886941,32703348661,389725797]
    | 17 => ![1890805430432,104551261732,18637000330,435236917]
    | 18 => vx39
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt0,rt1,rt0,rt0,rt2,rt0,rt173,rt36,rt2,rt174,rt6,(125746219,2131820),rt6,rt1,rt1,(176840381,1477000),(114285116,2356065),rt0,(71705099,3840999),rt633,rt1,rt664,rt206,rt272] [rt17,rt17,rt17,rt17,rt17,rt17,rt494,rt494,rt17,rt17,rt643,rt373,rt373,rt373,rt643,rt373,rt373,rt373,rt643,rt373,rt634,rt206,(139555854,1909768),rt206,rt272],
quote90 11901 69029824458 6461596858 245670603 1019435 170290519 1531785 [rt0,rt0,rt6,rt2,rt0,rt7,rt0,rt3,rt0,rt7,(152417223,1735953),rt11,rt0,rt7,rt7,rt1,rt2,(155489708,1700856),rt7,(99351514,2735835),rt705,rt2,rt0,rt495,rt496] [rt76,rt76,rt76,rt3,rt76,rt76,(125784160,2131091),(125784160,2131091),rt76,rt3,rt9,rt374,rt374,rt374,(126865134,2110330),rt374,rt374,rt374,(126865134,2110330),rt374,rt706,(143550334,1849598),(146467458,1805657),rt495,rt496],
quote90 11901 68891073079 6466935209 202924386 1260898 169806212 1537318 [rt0,rt2,rt1,rt2,rt2,(242035881,1039967),rt2,(146229998,1809233),rt0,rt0,(130956363,2039306),rt0,rt3,rt1,rt1,rt0,rt0,(133596232,1999540),rt1,(85362488,3204081),(35902007,7803456),rt6,(216307302,1185301),(140068524,1902046),(150218925,1761064)] [rt287,rt287,rt287,rt287,rt287,rt287,(101236110,2681187),(101236110,2681187),rt287,rt287,(109002095,2482066),rt375,rt375,rt375,(109002095,2482066),rt375,rt375,rt375,(109002095,2482066),rt375,(72833596,3779378),(141276040,1883857),(142970202,1858337),(140068524,1902046),(150218925,1761064)],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt0,rt1,rt1,rt1,rt2,rt3,rt9,rt29,rt3,rt3,rt22,rt7,rt376,rt3,rt2,rt0,(171901774,1517916),rt377,rt0,rt644,rt37,rt1,rt87,rt21,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt77,rt77,rt5,rt5,rt66,rt42,rt42,rt42,rt66,rt42,rt42,rt42,rt66,rt42,rt38,rt182,rt82,rt21,rt23],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt2,rt2,rt0,rt6,rt0,rt0,rt1,rt183,rt1,rt106,rt22,rt0,rt376,rt0,rt2,rt0,rt2,rt377,rt1,(71107555,3873627),rt37,rt36,rt1,rt21,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt497,rt497,rt5,rt5,rt66,rt42,rt42,rt42,rt66,rt42,rt42,rt42,rt66,rt42,rt38,rt182,(139406468,1912019),rt21,rt23],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt2,rt2,rt0,rt2,rt1,rt230,rt3,rt184,rt0,rt3,rt22,rt1,rt376,rt0,rt0,rt6,(224857116,1137006),rt377,rt1,(75875270,3621256),rt37,rt6,(218505778,1172883),rt21,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt498,rt498,rt5,rt5,rt66,rt42,rt42,rt42,rt66,rt42,rt42,rt42,rt66,rt42,rt38,rt182,(144423304,1836448),rt21,rt23],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt1,rt0,rt0,rt0,rt127,rt0,rt29,rt36,rt0,rt22,rt0,rt376,rt36,rt1,rt2,rt0,rt377,rt1,rt644,rt37,rt6,rt87,rt21,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt77,rt77,rt5,rt5,rt66,rt42,rt42,rt42,rt66,rt42,rt42,rt42,rt66,rt42,rt38,rt182,rt82,rt21,rt23],
quote90 11901 112761617632 4147359355 240756259 1047195 0 0 [rt0,rt0,rt0,rt1,rt0,rt11,rt0,(182239107,1432272),rt1,rt3,rt2,rt9,rt3,rt3,rt7,rt0,rt0,rt2,rt0,rt635,(43847837,6363135),rt0,rt3,(141360351,1882587),(151102708,1750969)] [rt288,rt288,rt288,rt288,rt288,rt288,(125729627,2132139),(125729627,2132139),rt288,rt288,rt7,rt43,rt43,rt43,rt7,rt43,rt43,rt43,rt11,rt43,(88953123,3069808),(144521356,1834971),(146521785,1804838),(141360351,1882587),(151102708,1750969)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt1,rt1,rt6,rt1,rt127,rt147,rt29,rt6,rt0,rt22,rt1,rt376,rt6,rt2,rt1,rt2,rt377,rt1,rt644,rt37,rt6,rt1,rt21,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt77,rt77,rt5,rt5,rt66,rt42,rt42,rt42,rt66,rt42,rt42,rt42,rt66,rt42,rt38,rt182,rt82,rt21,rt23],
quote90 11901 108632420905 3885641294 208141969 1231425 0 0 [rt0,rt2,rt1,rt2,rt0,rt3,rt7,rt2,rt3,rt7,rt3,rt0,(165692951,1584304),rt3,rt1,rt2,rt1,(150590915,1756815),rt2,(89829212,3039455),(40224429,6950012),rt2,rt1,(140771260,1891460),(150699691,1755572)] [rt3,rt3,rt3,rt3,rt3,rt3,(109074351,2480343),(109074351,2480343),rt3,rt7,(122868175,2187095),rt378,rt378,rt378,(122868175,2187095),rt378,rt378,rt378,(122868175,2187095),rt378,(81602398,3357480),(143041448,1857264),(144086883,1841516),(140771260,1891460),(150699691,1755572)],
quote90 0 125431104651 0 202924386 1260898 0 0 [rt1,rt1,rt1,rt0,rt6,rt2,rt6,(227106527,1124299),rt1,rt0,rt0,rt1,rt2,rt6,rt2,rt2,rt0,rt0,rt1,(117269941,2294614),(49274322,5649616),rt6,(228375924,1117129),(142242585,1869297),(151706275,1744074)] [rt289,rt289,rt289,rt289,rt289,rt289,rt707,rt707,rt289,rt289,rt707,rt11,rt11,rt11,rt2,rt11,rt11,rt11,rt707,rt11,(99961713,2718141),(146737696,1801586),(150947065,1752746),(142242585,1869297),(151706275,1744074)],
quote90 11901 104550479463 4833051400 170981579 1525539 0 0 [rt7,rt3,rt7,rt2,rt1,rt3,rt0,rt3,rt0,rt1,rt9,rt2,rt3,rt0,rt2,rt3,rt7,rt7,rt7,(78731999,3485706),(36545706,7662248),rt2,rt1,(140173176,1900469),rt23] [rt499,rt499,rt499,rt499,rt499,rt499,(89600877,3047366),(89600877,3047366),(116730791,2304968),(116730791,2304968),(111067043,2432817),rt379,rt379,rt379,(111067043,2432817),rt379,rt379,rt379,(111067043,2432817),rt379,(74139454,3708072),(141312580,1883306),(141312580,1883306),(140173176,1900469),rt23],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt3,rt0,rt3,rt6,rt0,rt127,rt147,rt29,rt1,rt0,rt22,rt6,rt376,rt6,rt1,rt0,rt0,rt377,rt2,rt644,rt37,rt0,rt87,rt21,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt77,rt77,rt5,rt5,rt66,rt42,rt42,rt42,rt66,rt42,rt42,rt42,rt66,rt42,rt38,rt182,rt82,rt21,rt23],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt0,rt1,rt3,rt1,rt0,rt0,rt29,rt1,rt0,rt22,(273564127,910724),rt376,rt6,rt2,rt1,rt2,rt377,rt2,rt644,rt37,rt6,rt1,rt21,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt77,rt77,rt5,rt5,rt66,rt42,rt42,rt42,rt66,rt42,rt42,rt42,rt66,rt42,rt38,rt182,rt82,rt21,rt23]]
private theorem success : checkAll p_31_13_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨14595655407311218,33175539130635536,31188966236436068,43860206805650752,26861620940440416,39006433134882336,40285258119116480,46521427159448752⟩,⟨14595652518188322,27600026662027952,26663514939370036,36660209774958880,23672467012703928,33343869944393900,34034468705644104,40698192329083288⟩,⟨14595651905129522,23611441343099112,21383824517044236,29471897947964712,19747357429043784,27692533252883032,25990922477381388,32726507558041984⟩,⟨13089794151451630,21514742285345020,21383820677422604,27590946798826688,19747353589422152,25844814105391808,25990918637759756,31160088583383008⟩,⟨11431599598322192,20890864223909820,20462258548655648,26454841424581356,18998640520646464,25086533773969624,24938914686353176,29925900546393568⟩,⟨9393272088377364,20403030462634236,18697886106989700,25759340593857676,14766077312516122,23783183763664608,23572921063746776,28864356092874788⟩,⟨5087622499275156,16039224471560972,16039419348841404,24228960660677640,11152118285817576,22319900856598108,19876143785957524,26663498419189420⟩,⟨3166418382765825,13409815332857852,14811483846232966,22262703615275932,11039349950354506,19638588217557096,19876140248992024,25033896916669412⟩,⟨8589177580,9737998262204080,12482470026885578,20492125232138360,7795944431079884,17533934104106382,17026798494201908,23288928831336332⟩,⟨7761597040,8543152075969983,12482469199305038,19509344624772200,7795943603499344,16339087917872286,17026797666621368,22520568453187144⟩,⟨7635596774,8543151949969717,12482469073304772,19509344498771936,7795943477499078,16339087791872020,17026797540621102,22520568327186880⟩,⟨7020893660,7318434842646706,7717236227543648,18501994609788564,7638081224028267,15114370684549010,15355310430678254,21732999173150908⟩,⟨4226652520,7318432048405566,6836010395184891,14154438216937938,7274360610590240,14743132850217286,14110366779122614,21579139018749656⟩]
private theorem credit : claim92 p_31_13_9_0_0 mn introIndices startCap (flat92 48544259597758040) qs92 = true := by decide +kernel
private theorem amount : price p_31_13_9_0_0 lg 48544259597758040 ≤ 85671089964056943 := by decide +kernel
theorem cert : Cert p_31_13_9_0_0 vx1 85671089964056943 := approve _ lg mn tickets _ success 48544259597758040 qs92 credit amount
theorem total : totalFee p_31_13_9_0_0 85671089964056943 ≤ 89069422780877703 := by decide +kernel
end p_31_13_9_0_0_v
namespace p_31_15_11_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx40,
vx0,
![0,0,8190520571,0],
![0,97727288058,3729783433,0],
vx0,
![552603681982,0,0,1215705391],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![125494625941,323637500609,178005695648,541010506],
![16973076403597,459369498528,0,0],
![996428689389,0,0,0],
![27120232600630,507767797059,0,0],
vx37] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![884147945936,80593711030,13354928720,551764642]
  | some i => match i.val with
    | 1 => ![720380382378,55813574724,13372967020,223248481]
    | 3 => ![1311417767722,69286896296,23101339760,184551181]
    | 4 => ![1009386254067,69967457110,18030079681,204326881]
    | 5 => ![1075507888489,87856385674,17840461900,537501883]
    | 7 => ![959435041817,84094372732,15891541761,545101183]
    | 9 => ![1234961553936,93970720848,20517764921,527062883]
    | 10 => ![834646798936,80345720850,13094769312,562986998]
    | 12 => ![1817974534029,103269330658,24422336361,488891183]
    | 13 => ![860211695936,80345720850,13094769441,562986998]
    | 15 => ![1539026383696,90071472128,25623163384,507154323]
    | 16 => ![2636683185706,124346595685,44053359486,435290203]
    | 17 => ![1246616056876,83443037402,16964196461,526299303]
    | 18 => ![896208048621,80357890332,13112313240,562154534]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,(272917633,912997),rt2,rt0,rt231,rt0,rt236,(206613950,1240057),(107922063,2507825),(66489739,4151582),rt6,(118406471,2272786),rt1,rt1,rt2,rt0,(107614347,2515164),rt0,(69296576,3976823),rt37,rt6,(210672417,1217131),rt21,rt23] [rt30,rt30,rt30,rt30,rt30,rt30,rt31,rt31,rt500,rt500,rt31,rt112,rt112,rt112,rt501,rt112,rt112,rt112,rt501,rt112,rt38,rt21,(139245775,1914439),rt21,rt23],
quote90 11901 69286109840 6451736478 246734585 1013425 171141395 1524215 [rt3,rt2,rt0,rt2,rt1,rt11,rt0,rt2,rt1,rt7,(108200211,2501191),rt7,(165225021,1589649),rt9,rt2,rt1,rt2,(150165635,1761673),rt2,(95949651,2834478),(40491014,6902125),rt0,rt2,rt708,rt709] [rt214,rt214,rt214,rt214,rt214,rt214,rt253,rt253,rt502,rt502,rt253,rt113,rt113,rt113,rt9,rt113,rt113,rt113,rt9,rt113,(82143212,3335416),(143475317,1850728),(145909044,1814068),rt708,rt709],
quote90 11901 69966671108 6425552413 237237834 1067070 173374459 1505715 [rt1,rt0,rt3,rt0,rt0,(169865741,1536638),rt3,(125208828,2142141),rt2,(141026957,1887609),(86885345,3141954),rt2,(141299827,1883498),rt1,rt0,rt2,rt2,(128421095,2080447),rt1,(82055790,3338983),(34960514,8016556),rt6,(215498441,1189870),rt710,rt711] [rt134,rt134,rt134,rt134,rt134,rt134,rt254,rt254,rt503,rt503,rt254,rt114,rt114,rt114,rt504,rt114,rt114,rt114,rt504,rt114,(70923612,3883671),(141216495,1884754),(142435578,1866390),rt710,rt711],
quote90 11901 87855598969 5621776460 144363468 1837350 0 0 [rt0,rt3,rt0,rt2,rt1,rt3,rt11,(123892037,2167431),rt11,rt7,(86088367,3174467),rt0,(140405248,1896974),rt3,rt0,rt1,rt2,(127608052,2096062),rt1,(81536289,3360177),(34753725,8065642),rt3,(215301946,1190980),rt712,rt713] [rt135,rt135,rt135,rt135,rt135,rt135,rt255,rt255,rt505,rt505,rt255,rt115,rt115,rt115,rt11,rt115,rt115,rt115,rt645,rt115,(70504103,3906579),(141132036,1886026),(142305703,1868346),rt712,rt713],
quote90 11901 84093588811 5667785035 128783220 2073492 0 0 [rt0,rt1,rt3,rt6,rt0,(149958579,1764038),rt1,(110357870,2449731),rt0,(126437493,2118544),(77896917,3525330),rt0,(131210630,2035475),rt0,rt2,rt1,rt0,(119251475,2256557),rt0,(76196782,3606001),(32628316,8599686),rt1,(213282339,1202389),rt714,rt715] [rt215,rt215,rt215,rt215,rt215,rt215,rt506,rt506,rt716,rt716,rt506,rt188,rt188,rt188,rt717,rt188,rt188,rt188,rt717,rt188,(66192333,4170099),(140263955,1899102),(140970826,1888454),rt714,rt715],
quote90 11901 93969930663 5351655868 165766628 1583462 0 0 [rt1,rt6,rt0,rt0,rt2,(193023035,1342929),rt2,(142484420,1865654),rt0,(157998363,1672199),(97341263,2794126),rt2,(153036231,1728882),rt2,rt0,rt3,rt0,(139087789,1916819),rt1,(88871366,3072640),(37673478,7428238),rt1,(218076353,1175308),rt718,rt719] [rt136,rt136,rt136,rt136,rt136,rt136,rt256,rt256,rt507,rt507,rt256,rt116,rt116,rt116,rt508,rt116,rt116,rt116,rt508,rt116,(76427340,3595061),(142324550,1868063),(144139472,1840724),rt718,rt719],
quote90 11901 80344931026 6026267517 112033097 2409776 0 0 [rt0,rt0,rt0,rt0,rt153,rt290,rt154,rt88,rt1,(112143288,2407148),(69090395,3989661),rt3,(121325616,2216721),rt1,rt1,rt2,rt380,(110267428,2451888),rt1,rt291,rt509,rt6,rt1,rt21,rt292] [rt12,rt12,rt12,rt12,rt12,rt12,rt257,rt257,rt510,rt510,rt257,rt31,rt31,rt31,rt511,rt31,rt31,rt31,rt511,rt31,rt512,rt82,rt82,rt21,rt292],
quote90 11901 103268548125 4563672649 224058061 1141519 0 0 [rt2,rt1,rt0,rt1,rt0,rt7,rt2,rt2,rt1,rt9,(138485451,1925892),rt3,rt7,rt7,rt7,rt0,rt0,rt0,rt7,rt635,(48349028,5759494),rt0,rt1,(142092151,1871563),(151603358,1745250)] [rt2,rt2,rt2,rt2,rt2,rt2,(115268964,2333044),(115268964,2333044),(198858822,1294581),rt2,(115268964,2333044),rt43,rt43,rt43,rt2,rt43,rt43,rt43,rt3,rt43,(98084589,2772572),(146684766,1802383),(146813836,1800439),(142092151,1871563),(151603358,1745250)],
quote90 11901 80344931026 6026267517 115464628 2329286 0 0 [rt2,rt381,rt1,rt1,rt153,rt237,rt154,rt88,(220301713,1162738),(115071685,2337305),(70894552,3885258),rt6,(123350720,2177828),rt0,rt0,rt0,rt380,(112107954,2407991),rt2,rt291,rt513,rt1,rt87,rt21,rt293] [rt12,rt12,rt12,rt12,rt12,rt12,rt258,rt258,rt514,rt514,rt258,rt31,rt31,rt31,rt515,rt31,rt31,rt31,rt515,rt31,rt516,rt82,rt82,rt21,rt293],
quote90 11901 90070685530 4772211744 206580706 1240245 0 0 [rt2,rt1,rt0,rt0,rt0,rt2,rt2,rt0,rt7,rt3,(118799618,2265235),rt2,rt0,rt11,rt3,rt3,rt0,(160978709,1638155),rt0,(102858759,2634135),(43241208,6456417),rt2,rt1,rt720,(151035235,1751739)] [rt7,rt7,rt7,rt7,rt7,rt7,rt517,rt517,rt2,(170590858,1528776),rt517,rt189,rt189,rt189,(131343648,2033472),rt189,rt189,rt189,(131343648,2033472),rt189,(87722470,3112445),(144598579,1833808),(147636320,1790565),rt720,(151035235,1751739)],
quote90 0 124345805580 0 202924386 1260898 0 0 [rt6,rt0,rt36,rt2,rt1,rt1,rt6,rt1,rt36,rt1,rt0,rt1,rt0,rt6,rt1,rt3,rt1,rt3,rt2,(153352447,1725270),(63340395,4365778),rt6,rt1,rt721,rt722] [rt518,rt518,rt518,rt518,rt518,rt518,rt259,rt259,rt1,rt1,rt259,rt117,rt117,rt117,rt0,rt117,rt117,rt117,(195820670,1319751),rt117,(128497240,2078985),(152807691,1731492),(160259742,1646367),rt721,rt722],
quote90 11901 83442249007 5695802800 155634759 1699199 0 0 [rt3,rt2,rt2,rt0,rt1,rt7,rt0,(117806861,2284302),rt2,(159333359,1656950),(98163742,2770276),rt0,rt2,rt0,rt9,rt0,rt9,rt7,rt11,(79135562,3466557),(37886884,7386443),rt2,rt1,(140391224,1897185),rt23] [rt11,rt11,rt11,rt11,rt11,rt11,(81558553,3359268),(81558553,3359268),(140958677,1888637),(140958677,1888637),(81707015,3353212),rt382,rt382,rt382,(114167287,2358875),rt382,rt382,rt382,(114167287,2358875),rt382,(76860272,3574518),(141705521,1877387),(141705521,1877387),(140391224,1897185),rt23],
quote90 11901 80357101382 6025799273 120296381 2236488 0 0 [rt0,rt0,rt1,(230040516,1107726),(192828091,1344544),(140076280,1901929),(184680416,1412047),(91057672,2996894),(228195695,1118147),(119195002,2257641),(73434888,3746544),rt1,(126202158,2123063),rt6,rt0,rt2,rt3,(114699499,2346181),rt0,(68582457,4021286),(31470567,8920936),rt1,rt1,(139067106,1917131),(149726033,1766694)] [rt519,rt519,rt519,rt519,rt519,rt519,(61123846,4527377),(61123846,4527377),(105449166,2566805),(105449166,2566805),(61123846,4527377),rt383,rt383,rt383,(93584119,2909364),rt383,rt383,rt383,(93584119,2909364),rt383,(63843635,4330339),(139067245,1917128),(139067245,1917128),(139067106,1917131),(149726033,1766694)],
quote90 11901 80592922540 6016726267 118677549 2267579 0 0 [rt0,(234296933,1083682),rt6,rt0,rt0,(138191269,1930324),rt0,(92742499,2938522),(225550893,1133087),(117813524,2284174),(72583773,3793019),rt6,(125246811,2141412),rt6,rt0,rt0,rt0,(113831227,2366890),rt1,(69247156,3979900),(31249731,8984085),rt1,(210653725,1217237),(139233281,1914627),(149701471,1766975)] [rt520,rt520,rt520,rt520,rt520,rt520,(60415417,4583401),(60415417,4583401),(104227003,2595954),(104227003,2595954),(60415417,4583401),rt384,rt384,rt384,(92875690,2933908),rt384,rt384,rt384,(92875690,2933908),rt384,(63395630,4361888),(139233420,1914625),(139233420,1914625),(139233281,1914627),(149701471,1766975)]]
private theorem success : checkAll p_31_15_11_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨8353924723182787,26933808446507104,24947235552307640,37618476121522320,20619890256311984,32764702450753904,34043527434988036,40279696475320320⟩,⟨8353923394663477,21358297538503104,20421785815845184,30418480651434040,17430737889179080,27102140820869048,27792739582119264,34456463205558448⟩,⟨8353922631749345,17651586805848464,15142095243664056,23230168674584528,13505628155663604,21450803979502848,19749193204001224,26484778284661808⟩,⟨8353922392294221,15489339084044706,15142095004208932,21349221125613016,13505627916208480,19603088432178136,19749192964546096,24918362910169336⟩,⟨8353922125912603,14979666196823768,14387853336503456,20247389317604896,13137648683832986,18868420337871904,18722062540360208,23686626104589412⟩,⟨5493377970939153,14979662144659378,13633607883015210,19588919875342864,11334423766929298,18369858062496216,17461135105730594,22636214734631168⟩,⟨12327624432,14494554391414222,11307826767834990,18271987954846236,9744525022649102,17533888306076952,14674687777685776,20677191818018484⟩,⟨11594559840,11014512090586580,9816978450971062,16599939197860516,9029119488216782,15663714104030848,14674687044621184,19236030441237648⟩,⟨9113785608,8506319751535705,6193620650440580,12786368586948082,6818637934930519,14079257216835956,12450957888402326,17937196731985410⟩,⟨7808661022,7462599349754666,6193619345315994,11977441154644660,6818636629805933,13151368303107940,12450956583277740,17264037286543880⟩,⟨5890343012,7462597431436656,6193617426997984,11977439236326650,5650312270957563,13084120448148466,12450954664959730,17264035368225870⟩,⟨3357029610,6392782824050389,5690699913748427,11148287422654944,5650309737644161,11818541142483056,11341006294362978,16574045741087600⟩,⟨2098514696,6392781565535475,4755506697119244,11148286164140030,5036512676311676,11560170440233252,9792017274916224,16315675038837800⟩]
private theorem credit : claim92 p_31_15_11_0_0 mn introIndices startCap (flat92 42302541545702248) qs92 = true := by decide +kernel
private theorem amount : price p_31_15_11_0_0 lg 42302541545702248 ≤ 76649668851491869 := by decide +kernel
theorem cert : Cert p_31_15_11_0_0 vx1 76649668851491869 := approve _ lg mn tickets _ success 42302541545702248 qs92 credit amount
theorem total : totalFee p_31_15_11_0_0 76649668851491869 ≤ 80048001668312629 := by decide +kernel
end p_31_15_11_0_0_v
namespace p_31_15_15_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx14,
vx0,
![0,131561638663,1782506015,0],
![0,0,6764982973,0],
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
![333332987647,749674058017,181378510663,132613397],
![16973076403597,0,0,33820768],
![987525850119,23912328991,0,0],
![27129135439900,357789435905,0,0],
vx41] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![841251730937,81070005972,13790291961,552839183]
  | some i => match i.val with
    | 1 => ![720380386911,55813542177,13372967021,223248481]
    | 3 => ![1314649459098,69331170021,23038704301,184340941]
    | 4 => ![1013165737992,70165306054,17970434837,204078681]
    | 5 => ![1078339255097,87709791178,17771107580,537316463]
    | 7 => ![962554101287,83977974664,15827018241,544896783]
    | 9 => ![1236590487017,93756437500,20428224612,526956303]
    | 10 => ![834646798937,80346020554,13094769442,562986998]
    | 12 => ![1650030530477,100842232396,27370084841,499886443]
    | 13 => ![860211695937,80346020554,13094769442,562986998]
    | 15 => ![1508873422547,95195209337,24999987217,509128243]
    | 16 => ![2640035382223,123982279846,43992753182,435069743]
    | 17 => ![1180596069937,83443079616,17838271901,530620903]
    | 18 => ![829154472937,80847787160,13587171436,553630503]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt1,rt6,rt2,rt2,rt231,rt0,rt236,rt0,rt521,rt522,(235703784,1075735),rt723,rt0,(192284662,1349047),rt2,(148111152,1785141),rt724,rt0,(60055987,4611826),rt37,rt6,(210672417,1217131),rt21,rt23] [rt30,rt30,rt30,rt30,rt30,rt30,rt155,rt155,rt30,rt30,rt155,rt80,rt80,rt80,rt294,rt80,rt80,rt80,rt294,rt80,rt38,rt21,(139245775,1914439),rt21,rt23],
quote90 11901 69330384091 6450033060 246918391 1012387 171286668 1523012 [rt2,rt2,rt3,rt1,rt3,rt7,rt0,(159990942,1649438),rt2,rt7,(98240234,2768058),rt7,rt3,rt7,rt11,rt0,rt0,(135435116,1971841),rt3,(86537459,3156146),(40550185,6891496),rt0,rt2,rt725,rt726] [rt216,rt216,rt216,rt216,rt216,rt216,rt260,rt260,rt523,rt523,rt260,rt118,rt118,rt118,rt9,rt118,rt118,rt118,rt3,rt118,(82263252,3330519),(143499484,1850364),(145866143,1814714),rt725,rt726],
quote90 11901 70164523262 6417940205 236453031 1071503 174023653 1500336 [rt0,rt0,rt2,rt1,rt0,rt0,rt2,(124794626,2150096),rt0,(124923324,2147624),(76964052,3569594),rt0,(125135477,2143550),rt0,rt3,rt2,rt0,(113730040,2369303),rt6,(72651790,3789305),(35029723,8000128),rt6,(215436633,1190220),rt727,rt728] [rt137,rt137,rt137,rt137,rt137,rt137,rt524,rt524,rt525,rt525,(86526548,3156591),rt119,rt119,rt119,rt526,rt119,rt119,rt119,rt526,rt119,(71064013,3876005),(141244761,1884328),(142394725,1867006),rt727,rt728],
quote90 11901 87709005447 5627599589 144743507 1831625 0 0 [rt0,rt0,rt2,rt2,rt1,rt11,rt9,(123410410,2176681),rt11,(123521091,2174555),(76100150,3610586),rt7,(124165777,2162174),rt9,rt0,rt2,rt0,(112848724,2390323),rt1,(72105688,3819125),(34805569,8053336),rt0,rt1,rt729,rt730] [rt138,rt138,rt138,rt138,rt138,rt138,rt527,rt527,rt528,rt528,(85555310,3196214),rt120,rt120,rt120,rt731,rt120,rt120,rt120,rt731,rt120,(70609277,3900836),(141153210,1885707),(142258200,1869062),rt729,rt730],
quote90 11901 83977186575 5672544545 129201873 2065734 0 0 [rt1,rt1,rt2,rt6,rt1,rt3,(222915691,1147972),(109909786,2460418),rt0,(110258184,2452108),(67929001,4061971),rt0,(114993948,2339159),rt0,rt2,rt2,rt2,(104512858,2589136),rt2,(66779414,4133547),(32685427,8584308),rt6,(213215475,1202766),rt732,rt733] [rt139,rt139,rt139,rt139,rt139,rt139,rt529,rt529,rt530,rt530,(76368926,3597833),rt121,rt121,rt121,rt531,rt121,rt121,rt121,rt531,rt121,(66308194,4162886),(140287281,1898751),(140926632,1889120),rt732,rt733],
quote90 11901 93755646719 5360227053 165985293 1580964 0 0 [rt2,rt0,rt1,rt0,rt0,rt0,rt0,(141862612,1875021),rt1,(141648389,1878248),(87268202,3128183),rt1,(136701527,1952764),rt2,rt2,rt0,(195781814,1320073),(124241906,2160712),rt6,(79385461,3454699),(37703307,7422049),rt6,(217983565,1175833),rt734,rt735] [rt217,rt217,rt217,rt217,rt217,rt217,rt532,rt532,rt736,rt736,rt532,rt190,rt190,rt190,rt737,rt190,rt190,rt190,rt737,rt190,(76487855,3592189),(142336734,1867879),(144078143,1841648),rt734,rt735],
quote90 11901 80344931026 6026267517 112033097 2409776 0 0 [rt1,rt1,rt2,rt1,rt153,rt290,rt2,rt88,(183036530,1425666),rt646,rt647,rt2,(104861868,2580812),rt1,rt295,rt0,rt296,(95304263,2853193),rt1,rt297,rt509,rt6,rt87,rt21,rt292] [rt12,rt12,rt12,rt12,rt12,rt12,rt92,rt92,rt238,rt238,rt648,rt39,rt39,rt39,rt191,rt39,rt39,rt39,rt191,rt39,rt512,rt82,rt82,rt21,rt292],
quote90 11901 100841446438 4670111846 202924386 1260898 0 0 [rt0,rt0,rt2,rt2,rt1,rt2,rt0,rt2,rt3,rt3,(116445335,2310451),rt3,rt7,rt7,rt7,rt0,rt2,(154007203,1717790),rt3,(98404255,2763302),(45273804,6160199),rt0,rt1,rt738,rt739] [rt218,rt218,rt218,rt218,rt218,rt218,rt740,rt740,rt741,rt741,rt7,rt192,rt192,rt192,rt9,rt192,rt192,rt192,rt3,rt192,(91845952,2969584),(145428752,1821303),(148832842,1776897),rt738,rt739],
quote90 11901 80344931026 6026267517 115464628 2329286 0 0 [rt3,rt1,rt0,rt298,rt153,rt237,rt154,rt88,(188642869,1379218),rt649,rt650,rt1,(106886971,2532513),rt0,rt295,rt0,rt296,(97144789,2799823),rt0,rt297,rt513,rt6,rt87,rt21,rt293] [rt12,rt12,rt12,rt12,rt12,rt12,rt92,rt92,rt239,rt239,rt651,rt39,rt39,rt39,rt191,rt39,rt39,rt39,rt191,rt39,rt516,rt82,rt82,rt21,rt293],
quote90 11901 95194415769 4527485282 202533327 1264138 0 0 [rt2,rt2,rt0,rt0,rt2,rt2,rt9,rt0,rt3,rt9,(106483647,2542132),rt0,(158270194,1669094),rt3,rt0,rt9,rt0,(143844703,1845164),rt2,(91910838,2967336),(42689077,6541320),rt1,(222721143,1149071),rt742,rt743] [rt219,rt219,rt219,rt219,rt219,rt219,rt533,rt533,rt744,rt744,rt533,rt193,rt193,rt193,rt11,rt193,rt193,rt193,rt3,rt193,(86602374,3153498),(144373072,1837205),(147209487,1795441),rt742,rt743],
quote90 0 123981379514 0 202924386 1260898 0 0 [rt1,rt0,rt6,rt0,rt6,rt0,rt6,rt0,rt3,rt2,rt0,rt1,rt1,rt0,rt6,rt0,rt2,rt1,rt0,(143945813,1843641),(63401779,4361455),rt6,(242402766,1037895),(144539416,1834699),(153277616,1726125)] [rt534,rt534,rt534,rt534,rt534,rt534,(171065534,1524844),(171065534,1524844),rt0,rt0,(209460121,1223979),rt385,rt385,rt385,(248267615,1004765),rt385,rt385,rt385,rt0,rt385,(128621768,2076593),(152832762,1731206),(160218231,1646842),(144539416,1834699),(153277616,1726125)],
quote90 11901 83442249007 5695802800 158469254 1666820 0 0 [rt7,rt1,rt9,rt0,rt0,rt7,rt2,(123876828,2167723),rt2,(135234357,1974865),(83316580,3287547),rt0,(132265968,2019578),rt1,rt9,rt1,rt9,rt9,rt9,rt69,(36677993,7634799),rt0,(215299676,1190993),(140194683,1900145),(150305235,1760078)] [rt11,rt11,rt11,rt11,rt11,rt11,(85760859,3187829),(85760859,3187829),(119638826,2249117),(119638826,2249117),(93668354,2906446),rt4,rt4,rt4,(126854556,2110534),rt4,rt4,rt4,(126854556,2110534),rt4,(74407822,3693417),(141917964,1874187),(142304203,1868369),(140194683,1900145),(150305235,1760078)],
quote90 11901 80847001536 6006950807 111295874 2427359 0 0 [rt2,rt0,rt1,(229555444,1110466),(199811302,1286690),(129595852,2059799),(191368561,1356636),(94355299,2882646),(181832075,1435645),(94977578,2862665),(58514767,4733709),rt0,(104426799,2591188),rt7,(194163651,1333480),rt2,(149558482,1768608),(94908848,2864658),rt1,(60642849,4565415),(30242746,9286867),rt0,(210894391,1215878),(139148445,1915905),(149589468,1768254)] [rt535,rt535,rt535,rt535,rt535,rt535,(65322878,4226169),(65322878,4226169),(84024550,3258664),(84024550,3258664),(65785009,4195460),rt386,rt386,rt386,(104592503,2587236),rt386,rt386,rt386,(104592503,2587236),rt386,(61352782,4509272),(139289616,1913779),(139392490,1912229),(139148445,1915905),(149589468,1768254)],
quote90 11901 81069219513 5998401171 112919678 2388631 0 0 [rt2,rt0,rt6,rt0,rt0,(131486652,2031318),rt0,(95765856,2839808),rt0,(96363299,2822484),(59368496,4666194),(240191150,1050387),(105385080,2568333),rt2,(195945408,1318718),rt2,(150930916,1752931),(95779787,2839404),rt0,(61199343,4521406),(30464260,9219715),rt6,(211104878,1214689),rt745,rt746] [rt220,rt220,rt220,rt220,rt220,rt220,rt747,rt747,rt748,rt748,(66744811,4135701),rt194,rt194,rt194,rt749,rt194,rt194,rt194,rt749,rt194,(61802163,4474102),(139380089,1912416),(139531614,1910134),rt745,rt746]]
private theorem success : checkAll p_31_15_15_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨8353991684820195,26933875408144516,24947302513945048,37618543083159728,20619957217949396,32764769412391316,34043594396625448,40279763436957728⟩,⟨8353984544476901,21358358688316536,20421846965658616,30418541801247464,17430799038992508,27102201970682480,27792800731932680,34456524355371872⟩,⟨8353984269430197,17651648443529316,15142156881344908,23230230312265384,13505689793344460,21450865617183704,19749254841682064,26484839922342664⟩,⟨8353983805820069,15489400497570556,15142156417734780,21349282539138864,13505689329734332,19603149845703984,19749254378071936,24918424323695184⟩,⟨8353983182365795,14979727253276962,14387914392956648,20247450374058088,13137709740286182,18868481394325100,18722123596813388,23686687161042572⟩,⟨5527038518135260,14979723518695966,13633669257051796,19588981249379452,11324146933839868,18369919436532804,17461196479767180,22636276108667732⟩,⟨4199291994182533,13170864428152860,11317459403308246,18272020826559632,9744557894362494,17533921177790344,14674720649399168,20677224689731864⟩,⟨44112103992,11016849446515904,9205626905682878,16602276553789922,8883584371753241,15663746621575008,14674719562165344,19236062958781800⟩,⟨13822528238,8700730847417166,5626199666077653,12998789183864104,6818642643673149,14044800400735232,12333388738907974,17937644678879050⟩,⟨12359326886,7633156743125149,5626198202876301,12094175509891408,6818641180471797,13139505496415250,12333387275706622,17250004450037076⟩,⟨8053628180,7633152437426443,5626193897177595,12094171204192702,5652237307100778,13139501190716544,12333382970007916,17250000144338370⟩,⟨5361631096,6484386838716540,5626191205180511,11166940996154990,5652234615103694,11862613560121194,11278420458653108,16545167717559646⟩,⟨3377542190,6484384854627634,4682557534980641,11166939012066084,4986979206905738,11606505541679684,9669533364344188,16289059699118136⟩]
private theorem credit : claim92 p_31_15_15_0_0 mn introIndices startCap (flat92 42302602292794584) qs92 = true := by decide +kernel
private theorem amount : price p_31_15_15_0_0 lg 42302602292794584 ≤ 75965326287777424 := by decide +kernel
theorem cert : Cert p_31_15_15_0_0 vx1 75965326287777424 := approve _ lg mn tickets _ success 42302602292794584 qs92 credit amount
theorem total : totalFee p_31_15_15_0_0 75965326287777424 ≤ 79363659104598184 := by decide +kernel
end p_31_15_15_0_0_v
namespace p_31_15_7_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx14,
vx0,
![0,0,9009632394,0],
![0,15691012607,0,0],
![0,0,0,1667654459],
![974015125631,167478883166,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,727775429435,753931655,0],
![18272463716694,0,196005232863,0],
![30310758495756,356948455298,0,0],
vx0,
![26371851282980,144809364698,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![849975818939,80994465570,13721140934,553377404]
  | some i => match i.val with
    | 1 => ![720380393850,55813601453,13372967020,223247962]
    | 3 => ![1395101773100,70150101050,21479301804,189748262]
    | 4 => ![1057454975070,69245349006,17271518102,206511982]
    | 5 => ![1110919241939,89049322586,16973040860,540138124]
    | 7 => ![983758229569,85572777127,15388351396,546451164]
    | 9 => ![1236886273939,93717535448,20411971216,533883484]
    | 10 => ![834646798939,80345900827,13094769218,562986998]
    | 12 => ![1812522962059,97140803761,25716491760,505303984]
    | 13 => ![860211695939,80345900827,13094769218,562986998]
    | 15 => ![1639374278059,92107852011,23558697900,513900464]
    | 16 => ![2900789066161,128476257642,39278562261,451272304]
    | 17 => ![1151634434939,84339369341,17162433520,538116024]
    | 18 => ![837115229989,80819142334,13560871148,554177484]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt2,rt1,rt1,(196661232,1312787),rt231,rt0,rt236,(174955105,1492619),rt521,rt522,(240673068,1047665),(140352535,1897768),rt0,(196338552,1315461),rt3,(151233743,1749472),(127560144,2096982),rt1,(61322133,4511696),(32443609,8649419),rt6,(227089824,1124394),rt84,rt85] [rt30,rt30,rt30,rt30,rt30,rt30,rt155,rt155,rt30,rt30,rt155,rt299,rt299,rt299,(107608587,2515302),rt299,rt299,rt299,(107608587,2515302),rt299,rt299,rt84,(150097006,1762457),rt84,rt85],
quote90 11901 70149268320 6418527127 202924386 1260898 173973599 1500751 [rt0,rt2,rt0,rt2,rt0,rt2,rt2,(149161759,1773140),rt3,rt7,(103917893,2603424),rt7,rt0,rt3,rt3,rt3,rt0,rt0,rt3,(83531270,3278788),(44798426,6227510),rt3,rt1,(151914958,1741690),(157640743,1676284)] [rt536,rt536,rt536,rt536,rt536,rt536,(103265812,2622332),(103265812,2622332),(149221377,1772459),(149221377,1772459),rt9,rt300,rt300,rt300,rt9,rt300,rt300,rt300,rt7,rt300,rt300,(153828116,1719836),(155649290,1699033),(151914958,1741690),(157640743,1676284)],
quote90 11901 69244563056 6453334958 202924386 1260898 171005071 1525345 [rt1,rt2,rt0,rt2,rt1,(177378845,1472539),rt2,(119941040,2243313),rt0,(129996546,2053764),(80089615,3421288),rt1,rt2,rt1,rt1,rt0,rt0,(151827572,1742688),rt1,(72003096,3824727),(38615779,7245538),rt36,(231129773,1101573),(150909788,1753172),(156953071,1684140)] [rt537,rt537,rt537,rt537,rt537,rt537,(83036083,3298990),(83036083,3298990),(115005051,2338894),(115005051,2338894),(90040451,3032137),rt301,rt301,rt301,(126351623,2120193),rt301,rt301,rt301,(126351623,2120193),rt301,rt301,(152427221,1735839),(152767246,1731954),(150909788,1753172),(156953071,1684140)],
quote90 11901 89048440341 5574393265 149116648 1773655 0 0 [rt0,rt3,rt2,rt1,rt0,rt2,rt2,(117868281,2283122),rt7,rt7,(78399366,3501489),rt3,(165156380,1590433),rt3,rt0,rt1,rt0,(150103250,1762385),rt1,(71185350,3869379),(38177216,7330318),rt0,rt3,(150838487,1753987),(156904292,1684697)] [rt538,rt538,rt538,rt538,rt538,rt538,(81601096,3357533),(81601096,3357533),(112577931,2396781),(112577931,2396781),(88140195,3097972),rt302,rt302,rt302,rt7,rt302,rt302,rt302,(124916636,2147753),rt302,rt302,(152248098,1737885),(152562810,1734290),(150838487,1753987),(156904292,1684697)],
quote90 11901 85571942980 5607337385 132048082 2022861 0 0 [rt1,rt0,rt0,rt6,rt1,(153760271,1720611),(216737293,1182872),(106863493,2533073),rt1,(112687080,2394178),(69425420,3968801),rt3,(155083439,1705497),rt1,rt0,rt1,rt2,(140948404,1888792),rt0,(66843735,4129542),(35848775,7815283),rt6,(229178305,1112596),(150459930,1758311),(156645308,1687655)] [rt539,rt539,rt539,rt539,rt539,rt539,(73982397,3716648),(73982397,3716648),(99691752,2725969),(99691752,2725969),(78051270,3518006),rt303,rt303,rt303,(117297937,2294076),rt303,rt303,rt303,(117297937,2294076),rt303,rt303,(151297093,1748748),(151477406,1746688),(150459930,1758311),(156645308,1687655)],
quote90 11901 93716748950 5361782933 166024986 1580511 0 0 [rt0,rt0,rt0,rt0,rt1,rt0,rt1,(141749739,1876721),rt1,(141682262,1877738),(87289071,3127460),rt1,rt2,rt0,rt0,rt0,(198794582,1295113),rt2,rt6,(80607076,3398085),(40483799,6903421),rt36,(234384129,1083190),(151213489,1749703),(157160844,1681766)] [rt540,rt540,rt540,rt540,rt540,rt540,(98134413,2771127),(98134413,2771127),(125343144,2139561),(125343144,2139561),(98134413,2771127),rt304,rt304,rt304,(141449953,1881237),rt304,rt304,rt304,(141449953,1881237),rt304,rt304,(153190176,1727123),(154918241,1707384),(151213489,1749703),(157160844,1681766)],
quote90 11901 80344931026 6026267517 112033097 2409776 0 0 [rt2,rt0,rt0,rt2,rt3,rt290,rt0,rt88,(183036530,1425666),rt646,rt647,rt0,(143271680,1853796),rt1,(193898223,1335679),rt1,(149354030,1770944),(130213225,2050500),rt0,(60559948,4571971),(33118392,8469092),rt6,rt247,rt84,(156341619,1691124)] [rt12,rt12,rt12,rt12,rt12,rt12,rt92,rt92,rt238,rt238,rt648,rt195,rt195,rt195,rt750,rt195,rt195,rt195,rt750,rt195,(49866602,5579284),(149867230,1765081),rt212,rt84,(156341619,1691124)],
quote90 11901 97139987563 4832437271 232336375 1094757 0 0 [rt3,rt0,rt3,rt1,rt0,rt11,rt1,rt2,rt1,rt67,(127912696,2090211),rt2,rt7,rt0,rt3,rt0,rt0,rt0,rt2,(95140009,2857955),(51024280,5451306),rt2,(239881041,1052139),(152927153,1730128),(158333220,1668374)] [rt541,rt541,rt541,rt541,rt541,rt541,(123636916,2172331),(123636916,2172331),rt0,rt3,rt9,rt305,rt305,rt305,rt3,rt305,rt305,rt305,rt9,rt305,rt305,(154461563,1712600),(158551475,1665881),(152927153,1730128),(158333220,1668374)],
quote90 11901 80344931026 6026267517 115464628 2329286 0 0 [rt3,rt381,rt0,rt0,rt153,rt237,rt154,rt88,rt0,rt649,rt650,(237681697,1064563),(145296784,1823291),rt0,(193898223,1335679),rt0,(149354030,1770944),(132053751,2022775),rt0,(60559948,4571971),(33586511,8350628),rt1,rt247,rt84,(156393686,1690530)] [rt12,rt12,rt12,rt12,rt12,rt12,rt92,rt92,rt239,rt239,rt651,rt195,rt195,rt195,rt750,rt195,rt195,rt195,rt750,rt195,(50571452,5500248),(149867230,1765081),rt212,rt84,(156393686,1690530)],
quote90 11901 92107033871 4674948949 202924386 1260898 0 0 [rt0,rt1,rt1,rt2,rt0,rt0,rt3,(163602008,1608189),rt7,rt11,(115693314,2324894),rt2,rt1,rt7,rt0,rt2,rt1,rt3,rt0,(89228245,3060276),(47853756,5818613),rt2,(237644985,1064770),(152411691,1736016),(157980575,1672402)] [rt542,rt542,rt542,rt542,rt542,rt542,(113262907,2380445),(113262907,2380445),(166130347,1579307),rt3,rt7,rt306,rt306,rt306,rt9,rt306,rt306,rt306,(156578447,1688419),rt306,rt306,(153084785,1728327),(157073534,1682764),(152411691,1736016),(157980575,1672402)],
quote90 0 128475430497 0 250671290 991188 0 0 [rt6,rt0,rt6,rt2,rt6,rt2,rt36,rt0,rt0,rt1,rt1,rt6,rt1,rt2,rt1,rt1,rt2,rt2,rt0,(132296368,2019121),(70951515,3882148),rt6,rt6,(156166908,1693120),(160549648,1643056)] [rt543,rt543,rt543,rt543,rt543,rt543,(178158665,1466078),(178158665,1466078),rt0,rt2,rt1,rt307,rt307,rt307,(232154720,1095783),rt307,rt307,rt307,rt3,rt307,rt307,(163033458,1614683),(167840564,1559771),(156166908,1693120),(160549648,1643056)],
quote90 11901 84338550400 5659168498 154581780 1711227 0 0 [rt9,rt0,rt9,rt0,rt0,rt11,rt2,(119183505,2257862),rt0,(131916868,2024837),(81272707,3370930),rt0,rt3,rt3,rt7,rt2,rt3,rt9,rt9,(71704233,3841046),(38922752,7186196),rt1,rt1,(150959695,1752602),(156987215,1683750)] [rt544,rt544,rt544,rt544,rt544,rt544,(82511636,3320386),(82511636,3320386),(116703917,2305484),(116703917,2305484),(91370537,2986055),rt387,rt387,rt387,(125827176,2130265),rt387,rt387,rt387,(125827176,2130265),rt387,(58606268,4726473),(150959695,1752602),(152692531,1732808),(150959695,1752602),(156987215,1683750)],
quote90 11901 80818228493 6008057824 112364437 2401873 0 0 [rt0,rt2,rt2,rt1,rt2,(130840115,2041057),(190998135,1359705),(94172658,2888974),(183577864,1421181),(95889468,2836223),(59076574,4689280),rt1,(143467219,1850850),rt0,(197986837,1301805),rt1,rt3,(130390941,2047823),(223470273,1144840),(61836940,4471653),(33163593,8457654),rt6,(227284543,1123294),(150023376,1763298),(156346646,1691067)] [rt545,rt545,rt545,rt545,rt545,rt545,(65196434,4235074),(65196434,4235074),(84831278,3225752),(84831278,3225752),(66416618,4156135),rt308,rt308,rt308,(108511974,2493756),rt308,rt308,rt308,(108511974,2493756),rt308,rt308,(149996702,1763603),(150225707,1760987),(150023376,1763298),(156346646,1691067)],
quote90 11901 80993567103 6001311829 114090690 2360702 0 0 [rt1,rt1,rt6,rt0,rt0,(132850210,2010778),rt0,(95285643,2853733),rt3,(97362616,2793507),(59984166,4617505),rt0,rt3,rt1,(199392712,1290158),rt1,(153586272,1722599),(131316829,2033876),rt1,(62276035,4440732),(33399083,8398060),rt6,(227450626,1122355),(150061661,1762860),(156372839,1690768)] [rt546,rt546,rt546,rt546,rt546,rt546,(65966962,4184131),(65966962,4184131),(86134540,3172584),(86134540,3172584),(67436975,4092606),rt309,rt309,rt309,(109282502,2475378),rt309,rt309,rt309,(109282502,2475378),rt309,rt309,(150044666,1763055),(150335481,1759733),(150061661,1762860),(156372839,1690768)]]
private theorem success : checkAll p_31_15_7_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨8353988381032040,26933872104356364,24947299210156896,37618539779371576,20619953914161244,32764766108603164,34043591092837296,40279760133169576⟩,⟨8353979879909352,21358354023748984,20421842301091064,30418537136679916,17430794374424962,27102197306114932,27792796067365136,34456519690804324⟩,⟨8353979659132326,17651643833231444,15142152271047040,23230225701967512,13505685183046590,21450861006885832,19749250231384192,26484835312044792⟩,⟨8353978948119686,15489395639870174,15142151560034400,21349277681438488,13505684472033950,19603144988003608,19749249520371552,24918419465994800⟩,⟨8353978807834168,14979722878745334,14387910018425024,20247445999526464,13137705365754556,18868477019793472,18722119222281764,23686682786510960⟩,⟨5519543968971554,14979720686321222,13633666424677056,19588978417004712,11326449245092488,18369916604158060,17461193647392432,22636273276292996⟩,⟨59877449960,14496958705486970,11315333590909256,18272035504671776,9744572572474630,17533935855902486,14674735327511304,20677239367844012⟩,⟨56031339552,11016347448449262,9545838929888690,16601774555723256,8964596315981706,15663758540810564,14674731481400896,19236074878017360⟩,⟨36954280332,8611007755809580,6435321083866577,12734844708293746,6818665775425243,13889620768948948,12398834967769724,17937568980380716⟩,⟨33790797674,7554443757783457,6435317920383919,11961893860832294,6818662611942585,12901179061661722,12398831804287066,17257966551547016⟩,⟨31474069230,7554441441055013,6435315603655475,11961891544103850,5660805352482896,12901176744933278,12398829487558622,17257964234818572⟩,⟨28502026522,6471463613605252,5635506086066939,11169617195982880,5660802380440188,11863218433413418,11296279964480604,16561372015791046⟩,⟨12403624490,6471447515203220,4698165986002117,11169601097580848,5000549813446421,11606452105496710,9698703395824048,16304605687874340⟩]
private theorem credit : claim92 p_31_15_7_0_0 mn introIndices startCap (flat92 42302607779745192) qs92 = true := by decide +kernel
private theorem amount : price p_31_15_7_0_0 lg 42302607779745192 ≤ 79463112579436070 := by decide +kernel
theorem cert : Cert p_31_15_7_0_0 vx1 79463112579436070 := approve _ lg mn tickets _ success 42302607779745192 qs92 credit amount
theorem total : totalFee p_31_15_7_0_0 79463112579436070 ≤ 82861445396256830 := by decide +kernel
end p_31_15_7_0_0_v
namespace p_31_16_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,0,200357475,0],
![0,170772381823,10844152971,0],
vx0,
![1053527076890,0,0,1363705759],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,529973633596,128664863964,0],
![9144780401149,0,0,1581645311],
vx42,
![0,569377675927,0,0],
vx9] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx15
  | some i => match i.val with
    | 1 => ![720380497283,55813585964,13372967070,223247927]
    | 3 => ![1434391316024,71749985565,20717756552,147183512]
    | 4 => ![1073790251474,68504106268,17013737405,156831032]
    | 5 => vx15
    | 7 => ![1515229173178,101591036182,15854077579,477363501]
    | 9 => ![1515229173178,101591041978,23178657926,477363501]
    | 10 => vx15
    | 12 => ![2501537687172,114653679636,25472422934,294948022]
    | 13 => vx15
    | 15 => ![2190649109643,112836804258,22279040356,323859746]
    | 16 => ![2774900955172,124369615444,28280354026,249741094]
    | 17 => ![2178592257172,110446295012,22155194396,339678932]
    | 18 => vx15
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt2,rt0,rt1,rt0,(184737638,1411573),rt3,rt173,rt0,rt0,rt174,rt0,rt1,rt0,rt0,rt1,rt0,rt667,rt2,rt452,rt453,rt6,rt652,rt221,rt222] [rt17,rt17,rt17,rt17,rt17,rt17,rt60,rt60,rt17,rt17,rt60,rt28,rt28,rt28,rt207,rt28,rt28,rt28,rt207,rt28,rt456,rt751,rt547,rt221,rt222],
quote90 11901 71749200679 6356970976 250671290 991188 179223312 1457258 [rt2,rt0,rt2,rt0,rt1,rt2,rt2,rt668,rt1,rt3,rt364,rt11,rt2,rt3,rt2,rt0,rt0,rt1,rt3,rt457,rt458,rt0,rt1,rt310,rt311] [rt34,rt34,rt34,rt34,rt34,rt34,rt144,rt144,rt34,rt34,rt9,rt44,rt44,rt44,rt7,rt44,rt44,rt44,(162279101,1623300),rt44,rt44,rt752,rt753,rt310,rt311],
quote90 11901 68503322130 6481853625 202924386 1260898 168452783 1552778 [rt0,rt0,rt1,rt0,rt0,rt1,rt0,rt277,rt1,rt0,rt278,rt1,rt0,rt1,rt0,rt1,rt1,rt0,rt6,rt461,rt462,rt1,rt754,rt312,rt313] [rt32,rt32,rt32,rt32,rt32,rt32,rt128,rt128,rt32,rt32,rt128,rt45,rt45,rt45,rt208,rt45,rt45,rt45,rt208,rt45,rt45,rt755,rt756,rt312,rt313],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt2,rt1,rt0,rt2,rt3,rt2,rt9,rt29,rt7,rt3,rt22,rt3,rt0,rt11,rt0,rt0,rt2,rt104,rt0,rt40,rt33,rt0,rt1,rt15,rt14] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt57,rt41,rt15,rt14],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt1,rt3,rt0,rt6,rt3,rt2,rt314,rt183,rt1,rt3,rt22,rt0,rt1,rt1,rt3,rt1,(181747181,1436348),rt104,rt2,rt465,rt33,rt1,rt757,rt15,rt14] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt57,rt548,rt15,rt14],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt2,rt3,rt2,rt0,rt1,rt230,rt0,rt184,rt6,rt2,rt22,rt0,rt1,rt6,rt1,rt3,rt669,rt104,rt0,rt466,rt33,rt1,rt1,rt15,rt14] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt57,rt549,rt15,rt14],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt6,rt0,rt1,rt0,rt3,rt127,rt0,rt29,rt6,rt0,rt22,rt0,rt0,rt6,rt185,rt0,rt2,rt2,rt0,rt40,rt33,rt1,rt86,rt15,rt14] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt57,rt41,rt15,rt14],
quote90 11901 114652792563 4064422928 233691884 1087100 0 0 [rt3,rt0,rt0,rt2,rt2,rt3,rt0,(176891768,1476574),rt0,rt9,(176537580,1479509),rt9,rt3,rt7,rt7,rt3,rt1,rt0,rt3,(100046337,2715687),(65096765,4242093),rt3,rt0,rt550,rt551] [rt2,rt2,rt2,rt2,rt2,rt2,(120999202,2222990),(120999202,2222990),rt758,rt758,rt11,rt315,rt315,rt315,rt9,rt315,rt315,rt315,rt9,rt315,rt315,rt759,(150151815,1761831),rt550,rt551],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt1,rt1,rt1,rt229,rt0,rt147,rt29,rt1,rt2,rt22,rt1,rt1,rt6,rt2,rt1,rt2,rt104,rt2,rt40,rt33,rt1,rt1,rt15,rt14] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt57,rt41,rt15,rt14],
quote90 11901 112835951300 3684866649 204394795 1252592 0 0 [rt0,rt0,rt0,rt2,rt3,rt2,rt7,rt670,rt9,rt3,rt671,rt0,rt0,rt11,rt1,rt2,rt0,rt1,rt2,rt672,rt673,rt3,(223863519,1142618),rt552,rt760] [rt58,rt58,rt58,rt58,rt58,rt58,rt209,rt209,rt3,rt7,rt209,rt70,rt70,rt70,rt3,rt70,rt70,rt70,rt653,rt70,rt70,(110950892,2435587),(147964567,1786816),rt552,rt760],
quote90 0 124368834049 0 250671290 991188 0 0 [rt6,rt2,rt6,rt1,rt0,rt2,rt0,rt468,rt0,rt2,rt0,rt2,rt2,rt0,rt2,rt6,rt0,rt0,rt0,rt675,rt676,rt6,(230082497,1107489),rt553,rt554] [rt47,rt47,rt47,rt47,rt47,rt47,rt210,rt210,rt47,rt47,rt210,rt71,rt71,rt71,(185180798,1407901),rt71,rt71,rt71,(185180798,1407901),rt71,rt71,(115061381,2337550),(152075055,1739861),rt553,rt554],
quote90 11901 110445435854 4592108328 203258591 1259010 0 0 [rt7,rt9,rt7,rt1,rt2,rt2,rt2,rt3,rt0,rt0,rt11,rt2,rt3,rt1,rt11,rt0,rt9,rt7,rt7,(90958039,3000346),(59183313,4680839),rt1,rt1,rt761,rt762] [rt176,rt176,rt176,rt176,rt176,rt176,(105378352,2568494),(105378352,2568494),rt176,rt176,(105378352,2568494),rt316,rt316,rt316,(156337387,1691173),rt316,rt316,rt316,(156337387,1691173),rt316,rt316,(110014302,2457925),(147879741,1787785),rt761,rt762],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt1,rt2,rt6,rt1,rt3,rt1,rt29,rt6,rt0,rt22,rt1,rt1,rt1,rt185,rt6,rt0,rt3,rt0,rt40,rt33,rt1,rt86,rt15,rt14] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt57,rt41,rt15,rt14],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt3,rt1,rt6,rt1,rt127,rt3,rt29,rt0,rt0,rt22,rt0,rt0,rt0,rt2,rt36,rt0,rt104,rt1,rt40,rt33,rt1,rt1,rt15,rt14] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt57,rt41,rt15,rt14]]
private theorem success : checkAll p_31_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨19400522144378412,37980405867702728,35993832973503264,48665073542717944,31666487677507612,43811299871949528,45090124856183664,51326293896515944⟩,⟨19400520033507664,32404894177347292,31468382454689380,41465077290278224,28477334528023272,38148737459713232,38839336220963440,45503059844402624⟩,⟨19400519303798300,28416308741767900,26188691915713020,34276765346633492,24552224827712568,32497400651551812,30795789876050172,37531374956710776⟩,⟨17894661662070144,26319609795963524,26188688188041112,32395814309445196,24552221100040660,30649681616010312,30795786148378264,35964956094001512⟩,⟨16236467303665122,25695731929252584,25267126253998416,31259709129924120,23803508225989244,29891401479312396,29743782391695944,34730768251736332⟩,⟨12609302177832732,25207901532675960,24138293569265968,30564211663899392,19570948382557852,28588054833706348,28377792133788500,33669227162916508⟩,⟨7392984509206576,21633823767115996,20844295007055972,29033836318892196,15844229145534562,27160404656669380,24681019444172084,31468374077403980⟩,⟨7392977595694804,18214687614525740,19760934395086084,27067575896944224,15844222232022790,24443460499225472,24681012530660312,29838769198337700⟩,⟨75504873988566,10613772740490600,17287342189303578,25296997394556276,9502785978254320,20351558964632832,21831670656619908,28093800993754324⟩,⟨75504637380962,9320733501858208,17287341952695974,24314217378163060,9502785741646716,19020420938285532,21831670420012304,27325441206578076⟩,⟨75504369354198,9320733233831444,17287341684669210,24314217110136296,9502785473619952,19020420670258768,21831670151985540,27325440938551312⟩,⟨5987566052,7995363310953982,9188046885087840,23306862890054004,9502780527817900,17655999489973530,18690821425339688,26537867453416408⟩,⟨5881423936,7995363204811866,9188046778945724,17183404102333654,9050267348330458,17195969089592388,18238308245852248,26384009987114176⟩]
private theorem credit : claim92 p_31_16_0_0_0 mn introIndices startCap (flat92 53349139886952440) qs92 = true := by decide +kernel
private theorem amount : price p_31_16_0_0_0 lg 53349139886952440 ≤ 94759261612459657 := by decide +kernel
theorem cert : Cert p_31_16_0_0_0 vx1 94759261612459657 := approve _ lg mn tickets _ success 53349139886952440 qs92 credit amount
theorem total : totalFee p_31_16_0_0_0 94759261612459657 ≤ 98195534089342117 := by decide +kernel
end p_31_16_0_0_0_v
namespace p_31_17_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,0,11044510445,1363705759],
vx36,
vx0,
![1053527076890,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx43,
![9144780401149,460816923686,0,1581645311],
vx42,
![0,398878369125,0,0],
![26577749408261,170499306802,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx16
  | some i => match i.val with
    | 1 => ![720380497283,55813585964,13372967071,223247927]
    | 3 => ![1434391316024,71749985565,20717756553,147183512]
    | 4 => ![1073790251474,68504106268,17013737406,156831032]
    | 5 => vx16
    | 7 => ![1515229173178,101591203387,15854077580,477363501]
    | 9 => ![1515229173178,101591203387,23178657878,477363501]
    | 10 => vx16
    | 12 => ![2503769777298,114653679636,25495352195,294948022]
    | 13 => vx16
    | 15 => ![2195346610306,112921187584,22327293357,323143394]
    | 16 => ![2773395549172,124327999152,28264890749,249867374]
    | 17 => ![2148791503172,107832197131,20693026297,375340892]
    | 18 => vx16
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt1,rt2,rt1,rt0,(184737638,1411573),rt2,rt173,rt1,rt276,rt174,rt0,rt1,rt0,rt0,rt1,rt0,rt667,rt2,rt452,rt453,rt6,rt652,rt221,rt222] [rt17,rt17,rt17,rt17,rt17,rt17,rt60,rt60,rt17,rt17,rt60,rt28,rt28,rt28,rt207,rt28,rt28,rt28,rt207,rt28,rt456,rt751,rt547,rt221,rt222],
quote90 11901 71749200679 6356970976 250671290 991188 179223312 1457258 [rt0,rt1,rt0,rt2,rt2,rt2,rt0,rt668,rt0,rt7,rt364,rt7,rt1,rt11,rt3,rt0,rt0,rt0,rt7,rt457,rt458,rt3,rt3,rt310,rt311] [rt34,rt34,rt34,rt34,rt34,rt34,rt144,rt144,rt34,rt34,rt144,rt44,rt44,rt44,rt3,rt44,rt44,rt44,rt7,rt44,rt44,rt752,rt753,rt310,rt311],
quote90 11901 68503322130 6481853625 223864905 1142610 168452783 1552778 [rt0,rt0,rt1,rt2,rt1,rt654,rt0,rt277,rt0,rt0,rt278,rt0,rt1,rt2,rt2,rt0,rt0,rt1,rt6,rt461,rt462,rt6,rt754,rt312,rt313] [rt32,rt32,rt32,rt32,rt32,rt32,rt128,rt128,rt32,rt32,rt128,rt45,rt45,rt45,rt208,rt45,rt45,rt45,rt208,rt45,rt45,rt755,rt756,rt312,rt313],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt2,rt2,rt0,rt1,rt0,rt7,rt9,rt29,rt9,rt11,rt22,rt7,rt1,rt3,rt0,rt0,rt2,rt0,rt3,rt40,rt33,rt2,rt1,rt15,rt14] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt9,rt4,rt4,rt4,rt16,rt4,rt4,rt57,rt41,rt15,rt14],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt2,rt0,rt2,rt6,rt1,(182230701,1432342),rt314,rt183,rt6,rt0,rt22,rt1,rt279,rt1,rt0,rt0,rt2,rt104,rt0,rt465,rt33,rt1,rt1,rt15,rt14] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt57,rt548,rt15,rt14],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt0,rt0,rt0,rt1,rt1,rt230,rt3,rt184,rt6,rt2,rt22,rt2,rt3,rt1,rt1,rt0,rt1,rt0,rt6,rt466,rt33,rt6,rt1,rt15,rt14] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt57,rt549,rt15,rt14],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt2,rt2,rt2,rt0,rt0,rt1,rt29,rt1,rt0,rt22,rt1,rt0,rt1,rt185,rt0,rt2,rt0,rt2,rt40,rt33,rt6,rt86,rt15,rt14] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt57,rt41,rt15,rt14],
quote90 11901 114652792563 4064422928 233902243 1085912 0 0 [rt0,rt0,rt1,rt0,rt2,rt9,rt0,rt3,rt0,rt67,(176695113,1478204),rt7,rt3,rt11,rt2,rt0,rt0,rt2,rt7,(100109157,2713865),(65137640,4239214),rt1,rt0,(146155386,1810357),(154119766,1716505)] [rt2,rt2,rt2,rt2,rt2,rt2,(121107176,2220916),(121107176,2220916),(154572771,1711330),(154572771,1711330),(121107176,2220916),rt317,rt317,rt317,rt7,rt317,rt317,rt317,rt7,rt317,rt317,rt759,(150167520,1761651),(146155386,1810357),(154119766,1716505)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt1,rt2,rt1,rt1,rt127,rt1,rt29,rt6,rt2,rt22,rt6,rt0,rt36,rt0,rt6,rt2,rt104,rt2,rt40,rt33,rt6,rt86,rt15,rt14] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt57,rt41,rt15,rt14],
quote90 11901 112920306438 3680837566 204837482 1250092 0 0 [rt2,rt1,rt1,rt1,rt0,rt3,rt7,(155050588,1705872),rt7,rt9,(154929188,1707259),rt0,rt1,rt7,rt0,rt7,rt2,rt1,rt3,(91429543,2984011),(59490105,4656577),rt0,rt1,(145237214,1824188),rt14] [rt555,rt555,rt555,rt555,rt555,rt555,(106188768,2549165),(106188768,2549165),rt3,rt9,(106188768,2549165),rt318,rt318,rt318,rt3,rt318,rt318,rt318,(157147802,1681915),rt318,rt318,(110983942,2434799),(147997617,1786438),(145237214,1824188),rt14],
quote90 0 124327216835 0 250671290 991188 0 0 [rt1,rt2,rt1,rt0,rt6,rt1,rt3,(196283904,1315914),rt0,rt1,rt0,rt1,rt2,rt1,rt0,rt6,rt2,rt2,rt3,(107696933,2513195),(70074753,3930023),rt1,rt1,(146958059,1798313),(154668902,1710232)] [rt319,rt319,rt319,rt319,rt319,rt319,(134148948,1991214),(134148948,1991214),rt319,rt319,(134148948,1991214),rt67,rt67,rt67,(185107982,1408504),rt67,rt67,rt67,rt2,rt67,rt67,(115050790,2337803),(152064464,1739982),(146958059,1798313),(154668902,1710232)],
quote90 11901 107831402756 4698951046 189844202 1369265 0 0 [rt7,rt7,rt9,rt2,rt0,rt0,rt0,rt11,rt0,rt0,rt7,rt0,rt7,rt0,rt9,rt0,rt7,rt3,rt3,(86952098,3139230),(58637631,4723993),(261241619,954035),(222219981,1151902),rt556,(153396796,1724763)] [rt557,rt557,rt557,rt557,rt557,rt557,(99485600,2731947),(99485600,2731947),rt125,rt125,rt9,rt388,rt388,rt388,(152584208,1734045),rt388,rt388,rt388,rt2,rt388,(72773346,3782667),(108990139,2482351),(146878256,1799469),rt556,(153396796,1724763)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt0,rt1,rt1,rt0,rt127,rt1,rt29,rt6,rt0,rt22,rt6,rt0,rt6,rt1,rt1,rt233,rt104,rt0,rt40,rt33,rt6,rt86,rt15,rt14] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt57,rt41,rt15,rt14],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt2,rt3,rt2,rt3,rt0,rt0,rt29,rt1,rt2,rt22,rt1,rt3,rt0,rt2,rt36,rt3,rt3,rt0,rt40,rt33,rt6,rt86,rt15,rt14] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt57,rt41,rt15,rt14]]
private theorem success : checkAll p_31_17_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17227260850931258,35807144574255576,33820571680056112,46491812249270792,29493226384060460,41638038578502376,42916863562736512,49153032603068792⟩,⟨17227258739540646,30231632883380276,29295121160722356,39291815996311200,26304073234056256,35975476165746220,36666074926996432,43329798550435616⟩,⟨17227258009563998,26243047447533596,24015430621478712,32103504052399184,22378963533478264,30324139357317508,28622528581815864,35358113662476464⟩,⟨15721389345382634,24146337479276024,24015415871353604,30222541992757688,22378948783353156,28476409299322812,28622513831690756,33791683777314004⟩,⟨14063184337400100,23522448962987608,23093843287733436,29086426163659140,21630225259724260,27718118513047412,27570499425430960,32557485285471348⟩,⟨10436018476637102,23034617831480332,21965009868070340,28390927962703760,17397664681362226,26414771132510704,26204508432592872,31495943461720880⟩,⟨7719194639967950,18692082488131172,18670991489534212,26860532801370440,13682574492908722,24978352603878712,22507715926650324,29295070559882220⟩,⟨5204460790941641,16057559947552808,17579203603204772,24894272949001120,13682568148975606,22266306293908516,22507709582717208,27665466250394588⟩,⟨21675617560,10241587130028390,15104252269316462,23126927577275772,8809515521711619,19051080976122444,19658365783145372,25920496120279784⟩,⟨21544500792,8984953200824404,15104252138199694,22142550107759092,8809515390594851,17794447046918460,19658365652028604,25152136438594384⟩,⟨21298750848,8984952955074460,15104251892449750,22142549862009148,8809515144844907,17794446801168516,19658365406278660,25152136192844440⟩,⟨19500169640,7689191364801502,8124199492284674,21133561291568028,8659361856148347,16506395359547912,16783541848263384,24364565854930372⟩,⟨19394018772,7689191258650634,8124199386133806,15813371250765668,8247012113998492,16086528396504358,16371192106113528,24210708388619392⟩]
private theorem credit : claim92 p_31_17_0_0_0 mn introIndices startCap (flat92 51175878594382776) qs92 = true := by decide +kernel
private theorem amount : price p_31_17_0_0_0 lg 51175878594382776 ≤ 92586000319849705 := by decide +kernel
theorem cert : Cert p_31_17_0_0_0 vx1 92586000319849705 := approve _ lg mn tickets _ success 51175878594382776 qs92 credit amount
theorem total : totalFee p_31_17_0_0_0 92586000319849705 ≤ 95984333136670465 := by decide +kernel
end p_31_17_0_0_0_v
namespace p_31_17_17_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,170772381823,200357475,0],
vx10,
vx0,
![1053527076890,0,10844152971,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,434014939143,172706679,1913767782],
![5469566930429,0,116322503525,0],
![37229395500008,145952396402,53871065132,0],
![0,481791330829,0,0],
![26838815956500,171539391781,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx17
  | some i => match i.val with
    | 1 => ![720380497284,55813558955,13372966940,223247716]
    | 3 => ![1434391316024,70235145495,20717756820,151342692]
    | 4 => ![1073790251474,68504106268,17013737162,156831032]
    | 5 => vx17
    | 7 => ![1515229173178,101591102565,15854077796,477363501]
    | 9 => ![1515229173178,101591102565,23178658356,477363501]
    | 10 => vx17
    | 12 => ![2504126775930,114653608377,25499018984,294948022]
    | 13 => vx17
    | 15 => ![2196097905753,114002293019,22335010496,323028758]
    | 16 => ![2773154671563,126548809109,28262417776,249887710]
    | 17 => ![1876150013043,104836266658,18875863426,412023181]
    | 18 => vx17
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt2,rt0,rt0,rt1,rt0,rt0,rt173,rt0,rt276,rt174,rt1,rt1,rt0,rt0,rt6,(183220854,1424139),rt3,rt0,rt452,rt453,(178307924,1464842),(204645475,1251176),rt763,rt764] [rt17,rt17,rt17,rt17,rt17,rt17,rt60,rt60,rt17,rt17,rt60,rt28,rt28,rt28,rt207,rt28,rt28,rt28,rt207,rt28,rt456,(98364259,2764462),(135262249,1974444),rt763,rt764],
quote90 11901 70234359828 6415253298 250671290 991188 174252802 1498438 [rt0,rt0,rt0,rt1,rt0,rt9,rt3,rt2,rt0,rt11,rt364,rt2,rt1,rt7,rt3,rt2,rt1,rt0,rt7,rt457,rt458,rt3,(212256656,1208183),(137101963,1946732),(148457711,1781182)] [rt34,rt34,rt34,rt34,rt34,rt34,rt144,rt144,rt34,rt34,rt144,rt44,rt44,rt44,rt3,rt44,rt44,rt44,rt9,rt44,rt44,(103394937,2618588),(140292927,1898666),(137101963,1946732),(148457711,1781182)],
quote90 11901 68503322130 6481853625 170456489 1529890 168452783 1552778 [rt2,rt1,rt3,rt1,rt3,rt654,rt0,rt277,rt1,rt3,rt278,rt1,rt1,rt2,rt0,rt0,rt2,rt1,rt6,rt461,rt462,(186077562,1400471),(208418294,1229864),(136028458,1962903),(147723289,1789572)] [rt32,rt32,rt32,rt32,rt32,rt32,rt128,rt128,rt32,rt32,rt128,rt45,rt45,rt45,rt208,rt45,rt45,rt45,rt208,rt45,rt45,(100857937,2692153),(137755927,1936881),(136028458,1962903),(147723289,1789572)],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt0,rt0,rt0,rt0,rt2,rt3,rt3,rt29,rt7,rt2,rt22,rt7,rt1,rt67,rt2,rt2,rt2,rt2,rt0,rt40,rt33,rt177,rt81,rt20,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt146,rt53,rt20,rt26],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt1,rt0,rt2,rt6,rt0,(182230701,1432342),rt1,rt183,rt0,rt0,rt22,rt2,rt1,rt0,rt1,rt2,rt2,rt104,rt0,rt465,rt33,rt0,rt1,rt20,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt146,(135112863,1976695),rt20,rt26],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt0,rt0,rt1,rt0,rt2,rt230,rt2,rt184,rt6,rt0,rt22,rt1,rt0,rt6,rt0,rt0,rt0,rt0,rt1,rt466,rt33,rt177,(212009699,1209578),rt20,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt146,(140129699,1901124),rt20,rt26],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt0,rt0,rt2,rt2,rt127,rt3,rt29,rt6,rt2,rt22,rt2,rt1,rt1,rt185,rt0,rt3,rt2,rt0,rt40,rt33,rt177,rt1,rt20,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt146,rt53,rt20,rt26],
quote90 11901 114652792563 4064422928 202924386 1260898 0 0 [rt1,rt0,rt1,rt2,rt0,rt7,rt0,rt0,rt2,rt3,(176720307,1477995),rt3,rt3,rt7,rt7,rt2,rt3,rt0,rt2,(100119203,2713574),(65144177,4238754),rt0,rt1,(137705385,1937643),(148870533,1776467)] [rt2,rt2,rt2,rt2,rt2,rt2,(121124444,2220585),(121124444,2220585),(154594811,1711078),rt3,(121124444,2220585),rt320,rt320,rt320,rt2,rt320,rt320,rt320,rt7,rt320,rt320,(102886392,2633334),(141718987,1877184),(137705385,1937643),(148870533,1776467)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt6,rt1,rt6,rt1,rt0,rt1,rt29,rt6,rt2,rt22,rt6,rt0,rt6,rt1,rt6,rt233,rt0,rt1,rt40,rt33,rt177,rt1,rt20,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt146,rt53,rt20,rt26],
quote90 11901 114001435660 3629199225 202924386 1260898 0 0 [rt2,rt2,rt0,rt0,rt0,rt11,rt7,(155104179,1705260),rt2,rt11,(154982207,1706653),rt2,rt2,rt7,rt0,rt7,rt2,rt2,rt0,(91450685,2983278),(59503862,4655489),rt2,(211135453,1214516),(136788387,1951456),(148243183,1783633)] [rt389,rt389,rt389,rt389,rt389,rt389,(106225107,2548298),(106225107,2548298),rt3,rt389,(106225107,2548298),rt321,rt321,rt321,(157184142,1681500),rt321,rt321,rt321,(157184142,1681500),rt321,rt321,(102653868,2640077),(139551858,1909829),(136788387,1951456),(148243183,1783633)],
quote90 0 126548008813 0 259288165 960901 0 0 [rt1,rt2,rt36,rt0,rt6,rt0,rt2,(196266731,1316056),rt0,rt1,rt0,rt0,rt3,rt0,rt2,rt1,rt3,rt0,rt0,(107690158,2513356),(70070344,3930264),(204376040,1252698),(217277844,1179819),(138506278,1925579),(149418451,1770208)] [rt322,rt322,rt322,rt322,rt322,rt322,(134137302,1991390),(134137302,1991390),rt322,rt322,(134137302,1991390),rt323,rt323,rt323,rt0,rt323,rt323,rt323,rt0,rt323,rt323,(106713736,2536644),(143611726,1848673),(138506278,1925579),(149418451,1770208)],
quote90 11901 104835474305 4821402877 173172989 1507384 0 0 [rt2,rt67,rt3,rt0,rt0,rt1,rt0,rt7,rt0,rt2,(132402953,2017515),rt0,rt2,rt1,rt3,rt0,rt9,rt11,rt7,(81973571,3342337),(53645296,5178555),(184655583,1412252),rt2,(135835906,1965803),(147591558,1791077)] [rt558,rt558,rt558,rt558,rt558,rt558,(90749243,3007580),(90749243,3007580),(115826019,2322345),(115826019,2322345),(90749243,3007580),rt390,rt390,rt390,(141708277,1877346),rt390,rt390,rt390,(141708277,1877346),rt390,(66577513,4146117),(99381770,2734957),(137182579,1945518),(135835906,1965803),(147591558,1791077)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt0,rt0,rt6,rt1,rt127,rt147,rt29,rt1,rt106,rt22,rt6,rt0,rt6,rt1,rt6,rt233,rt2,rt1,rt40,rt33,rt177,rt81,rt20,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt146,rt53,rt20,rt26],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt0,rt0,rt2,rt1,rt0,rt0,rt29,rt0,rt2,rt22,rt0,rt0,rt6,rt0,rt1,rt0,rt0,rt1,rt40,rt33,rt177,rt1,rt20,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt146,rt53,rt20,rt26]]
private theorem success : checkAll p_31_17_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨14595664047114414,33175547770438732,31188974876239268,43860215445453952,26861629580243616,39006441774685536,40285266758919664,46521435799251952⟩,⟨14595663107630014,27600037251469644,26663525528811724,36660220364400576,23672477602145624,33343880533835588,34034479295085800,40698202918524976⟩,⟨14595662442871638,23611451880841236,21383835054786348,29471908485706824,19747367966785904,27692543790625148,25990933015123500,32726518095784104⟩,⟨13089800551008114,21514748684901508,21383827076979084,27590953198383172,19747359988978640,25844820504948296,25990925037316236,31160094982939488⟩,⟨11431601901509806,20890866527097692,20462260851843524,26454843727769232,18998642823834332,25086536077157504,24938916989541048,29925902849581440⟩,⟨7804436489597211,20403035844440344,19333427881030300,25759345975663784,14766082694322232,23783189145470704,23572926445552880,28864361474680888⟩,⟨2570470786501534,16859222744049684,16039428284437572,24228969596273812,11052874284004024,22345390250621476,19876152721553688,26663507354785584⟩,⟨2570468642609806,13428587845781596,14946296737967082,22262713943945880,11052872140112296,19634131359499920,19876150577661960,25033907245339344⟩,⟨18172416248,9765884374729522,12471129646810400,20495887252227796,7775003861940457,17540870064253728,17026808077440570,23288938414574992⟩,⟨16435141020,8567616845759414,12471127909535172,19511252679932028,7775002124665229,16342602535283620,17026806340165342,22520577126731124⟩,⟨16280909238,8567616691527632,12471127755303390,19511252525700248,7775001970433447,16342602381051838,17026806185933560,22520576972499344⟩,⟨14999566634,7318442821319680,7717244206216720,18502002588461536,7638089202701241,15114378663221984,15355318409351326,21733007151823880⟩,⟨8938797816,7318436760550862,6836015107330187,14154442929083234,7274365322735536,14743137562362582,14110371491267910,21579143730894952⟩]
private theorem credit : claim92 p_31_17_17_0_0 mn introIndices startCap (flat92 48544275348338296) qs92 = true := by decide +kernel
private theorem amount : price p_31_17_17_0_0 lg 48544275348338296 ≤ 87969081824074790 := by decide +kernel
theorem cert : Cert p_31_17_17_0_0 vx1 87969081824074790 := approve _ lg mn tickets _ success 48544275348338296 qs92 credit amount
theorem total : totalFee p_31_17_17_0_0 87969081824074790 ≤ 91367414640895550 := by decide +kernel
end p_31_17_17_0_0_v
namespace p_31_19_0_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx8,
vx0,
![0,0,3998102261,0],
vx0,
![0,164341282658,0,0],
![1291938176952,0,8063542987,1213378495],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx43,
![9144780401149,460415901948,0,1581934692],
![36392978937528,122790279457,54039964812,0],
![0,571848083249,0,0],
vx9] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx6
  | some i => match i.val with
    | 1 => ![720380592707,55813552056,13372966816,223247471]
    | 3 => vx44
    | 4 => ![1077201123001,68351420313,16959909744,157445920]
    | 5 => ![1202922538787,92793359892,14719354326,498909738]
    | 7 => vx6
    | 9 => ![1314022419917,94142441994,16172214977,478557431]
    | 10 => vx6
    | 12 => ![2141755540746,110190448524,24362852886,291934522]
    | 13 => vx6
    | 15 => ![1882380371746,104914158419,21698604694,331599671]
    | 16 => ![2453369672746,118577279711,27563688266,255371214]
    | 17 => ![1740673953502,99976293343,19802537734,398965531]
    | 18 => vx6
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt0,rt2,rt2,rt1,rt3,rt0,rt211,rt0,rt472,rt246,rt1,rt0,rt0,rt3,rt1,rt2,rt2,rt0,rt765,rt766,rt1,(217165599,1180453),rt559,rt560] [rt27,rt27,rt27,rt27,rt27,rt27,rt83,rt83,rt129,rt129,rt83,rt72,rt72,rt72,rt324,rt72,rt72,rt72,rt324,rt72,rt72,(106523843,2541173),(143537517,1849791),rt559,rt560],
quote90 11901 71787867688 6355483293 250671290 991188 179350187 1456207 [rt0,rt1,rt2,rt1,rt0,rt7,rt2,rt2,rt3,rt3,rt767,rt11,rt2,rt2,rt3,rt1,rt1,rt0,rt2,rt768,rt769,rt0,rt1,rt770,rt771] [rt93,rt93,rt93,rt93,rt93,rt93,rt232,rt232,rt2,rt561,rt232,rt73,rt73,rt73,rt7,rt73,rt73,rt73,rt7,rt73,rt73,(111514738,2422139),(148528412,1780375),rt770,rt771],
quote90 11901 68350635511 6487728124 223156647 1146611 167919836 1558866 [rt1,rt2,rt0,rt0,rt0,(211325855,1213440),rt1,rt772,rt2,(191545743,1355168),rt773,rt0,rt0,rt0,rt2,rt0,rt1,rt2,rt6,rt774,rt775,rt6,(220882639,1159456),rt776,rt777] [rt94,rt94,rt94,rt94,rt94,rt94,rt223,rt223,rt325,rt325,rt223,rt74,rt74,rt74,rt326,rt74,rt74,rt74,rt326,rt74,rt74,(108980653,2482578),(145994327,1812783),rt776,rt777],
quote90 11901 92792567205 5425665449 135039876 1977794 0 0 [rt1,rt0,rt0,rt0,rt0,rt9,rt7,rt778,rt7,rt2,rt779,rt7,rt0,rt7,rt0,rt2,rt3,rt2,rt3,rt780,rt781,rt2,rt1,rt782,rt783] [rt95,rt95,rt95,rt95,rt95,rt95,rt224,rt224,rt327,rt327,rt224,rt75,rt75,rt75,rt7,rt75,rt75,rt75,rt11,rt75,rt75,(106469693,2542465),(143483367,1850607),rt782,rt783],
quote90 11901 92503130820 5323931673 131413989 2032412 0 0 [rt0,rt0,rt0,rt6,rt0,rt59,rt52,rt35,rt2,rt56,rt49,rt0,rt279,rt0,rt0,rt0,rt0,rt104,rt0,rt40,rt33,rt6,rt1,rt15,rt14] [rt8,rt8,rt8,rt8,rt8,rt8,rt13,rt13,rt24,rt24,rt13,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt57,rt41,rt15,rt14],
quote90 11901 94141569991 5344790434 148368874 1782197 0 0 [rt0,rt0,rt2,rt2,rt1,(185887452,1402047),rt0,(112306990,2403244),rt6,(163389960,1610611),(100662974,2697806),rt2,rt2,rt1,rt0,rt1,(190769291,1361601),rt2,(279543111,889709),(77352986,3551139),(49775370,5590117),(255535306,974092),(218589228,1172411),(143657800,1847979),(152411081,1736023)] [rt140,rt140,rt140,rt140,rt140,rt140,rt261,rt261,rt562,rt562,rt261,rt96,rt96,rt96,rt563,rt96,rt96,rt96,rt563,rt96,rt96,(107029690,2529109),(144478477,1835617),(143657800,1847979),(152411081,1736023)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt2,rt0,rt3,rt1,rt0,rt2,rt0,rt35,rt1,rt56,rt49,rt0,rt3,rt1,rt185,rt0,rt0,rt0,rt3,rt40,rt33,rt1,rt86,rt15,rt14] [rt8,rt8,rt8,rt8,rt8,rt8,rt13,rt13,rt24,rt24,rt13,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt57,rt41,rt15,rt14],
quote90 11901 110189657018 4260151260 223512340 1144602 0 0 [rt3,rt0,rt0,rt2,rt1,rt3,rt1,(169186418,1544398),rt3,rt3,(159077448,1659873),rt3,rt7,rt7,rt11,rt2,rt0,rt2,rt2,(99793089,2723030),(64931985,4253697),rt0,rt1,rt784,rt785] [rt141,rt141,rt141,rt141,rt141,rt141,rt262,rt262,rt2,rt2,rt262,rt97,rt97,rt97,rt9,rt97,rt97,rt97,rt3,rt97,rt97,(113074829,2384930),(150088503,1762554),rt784,rt785],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt2,rt6,rt0,rt6,rt213,rt2,rt52,rt35,rt1,rt56,rt49,rt6,rt3,rt6,rt1,rt6,rt233,rt2,rt2,rt40,rt33,rt1,rt86,rt15,rt14] [rt8,rt8,rt8,rt8,rt8,rt8,rt13,rt13,rt24,rt24,rt13,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt57,rt41,rt15,rt14],
quote90 11901 104913322604 4063277845 199069694 1292834 0 0 [rt3,rt2,rt0,rt2,rt1,rt2,rt9,rt3,rt67,rt7,(140772918,1891435),rt2,rt1,rt7,rt6,rt7,rt0,rt2,rt0,(92493778,2947140),(60182568,4601815),rt0,rt1,rt786,rt787] [rt225,rt225,rt225,rt225,rt225,rt225,rt564,rt564,rt11,rt3,rt564,rt156,rt156,rt156,rt2,rt156,rt156,rt156,(158976996,1661020),rt156,rt156,(111250001,2428453),(148263676,1783399),rt786,rt787],
quote90 4622 118576392496 53344679 250671290 991188 0 0 [rt6,rt3,rt6,rt2,rt6,rt0,rt0,(191414439,1356256),rt0,rt1,rt2,rt2,rt1,rt1,rt3,rt36,rt0,rt3,rt2,(108562500,2492551),(70637948,3899270),rt6,rt1,rt788,rt789] [rt142,rt142,rt142,rt142,rt142,rt142,rt263,rt263,rt655,rt655,rt263,rt98,rt98,rt98,rt2,rt98,rt98,rt98,rt0,rt98,rt98,(115267182,2333078),(152280856,1737511),rt788,rt789],
quote90 11901 99975479916 5020044207 181674583 1436949 0 0 [rt7,rt7,rt7,rt2,rt0,rt1,rt0,(137517561,1940472),rt1,rt3,rt7,rt0,rt7,rt0,rt11,rt0,rt3,rt3,rt3,(87299074,3127114),(57587784,4814236),rt6,rt1,(144927936,1828847),(153280025,1726097)] [rt565,rt565,rt565,rt565,rt565,rt565,(89631708,3046298),(89631708,3046298),(138992344,1918257),(138992344,1918257),(89631708,3046298),rt391,rt391,rt391,(152122671,1739317),rt391,rt391,rt391,rt2,rt391,(71470413,3853814),(109315383,2474594),(146965000,1798234),(144927936,1828847),(153280025,1726097)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt1,rt0,rt3,rt6,rt0,rt59,rt52,rt35,rt6,rt56,rt49,(283717999,875036),rt2,rt1,rt185,rt6,rt0,rt2,rt1,rt40,rt33,rt790,rt1,rt15,rt14] [rt8,rt8,rt8,rt8,rt8,rt8,rt13,rt13,rt24,rt24,rt13,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt57,rt41,rt15,rt14],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt3,rt0,rt2,rt0,rt59,rt0,rt35,rt6,rt56,rt49,rt1,rt0,rt0,rt1,rt1,rt3,rt2,rt3,rt40,rt33,rt6,rt1,rt15,rt14] [rt8,rt8,rt8,rt8,rt8,rt8,rt13,rt13,rt24,rt24,rt13,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt57,rt41,rt15,rt14]]
private theorem success : checkAll p_31_19_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨13707769899714682,32287653623039004,30301080728839544,42972321298054216,25973735432843888,38118547627285808,39397372611519936,45633541651852216⟩,⟨13707767895858162,26712142039697796,25775630317039880,35772325152628728,22784582390373772,32455985322063736,33146584083313952,39810307706753136⟩,⟨13707767597901282,23005431772000404,20495940209815996,28584013640736468,18859473121815544,26804648945654800,25103038170153140,31838623250813748⟩,⟨13707767291462878,20843183983213364,20495939903377592,26703066024781676,18859472815377140,24956933331346800,25103037863714736,30272207809337992⟩,⟨13322356691296660,20333511130677336,19741698270357028,25601234251458460,18463964305653020,24222265271725480,24075907474213760,29040471038442940⟩,⟨10547858614716824,20333510603224140,18197797673846980,24942768333907624,15155868067820664,23723706521060984,22805807126950832,27990063193195896⟩,⟨6769101309726200,17413303827493670,16012095130674250,23625831884576800,11868929445557592,22620342873097488,19535867065400720,26031035747749040⟩,⟨3968776975240658,14857701438895566,15057575316749300,21797823840216660,11833905122665682,19926763952873248,19535865747502032,24471588335953204⟩,⟨10100605860,9709294518163652,12839814802544814,20409798514049680,7449369200564328,17158653618122116,17004000089307544,22956310286629688⟩,⟨7761420988,8517968937560645,12839812463359942,19480963817624948,7449366861379456,15967328037519112,17003997750122672,22225963137957432⟩,⟨7505542228,8517968681681885,12839812207481182,19480963561746188,7449366605500696,15967327781640352,17003997494243912,22225962882078672⟩,⟨5260738520,7296860114424590,6945472303581084,18528908150771624,7301969039041867,14746219214383058,14247436081884432,21477357207550400⟩,⟨5154596396,7296860008282466,6945472197438960,14242327051125032,6954256372028155,14391487722528624,13899723414870720,21336954765371192⟩]
private theorem credit : claim92 p_31_19_0_0_0 mn introIndices startCap (flat92 47656379824885552) qs92 = true := by decide +kernel
private theorem amount : price p_31_19_0_0_0 lg 47656379824885552 ≤ 87811966945823269 := by decide +kernel
theorem cert : Cert p_31_19_0_0_0 vx1 87811966945823269 := approve _ lg mn tickets _ success 47656379824885552 qs92 credit amount
theorem total : totalFee p_31_19_0_0_0 87811966945823269 ≤ 91210299762644029 := by decide +kernel
end p_31_19_0_0_0_v
namespace p_31_19_16_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx8,
vx0,
![0,0,3998102261,0],
vx31,
vx0,
![1291938176952,164341282658,8063542987,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,433570168591,116495210204,1915377961],
![5469566930429,0,0,0],
![8820812445656,134891131886,53871065132,0],
![28408583054353,493297365898,0,0],
![26838815956500,162452308189,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx18
  | some i => match i.val with
    | 1 => ![720380592707,55813562031,13372967084,223247762]
    | 3 => vx44
    | 4 => ![1077201123001,68351420313,16959909684,157445920]
    | 5 => ![1202922538786,92793359892,14719354594,498909738]
    | 7 => vx18
    | 9 => ![1314022419916,94142367919,16172215194,476658262]
    | 10 => vx18
    | 12 => ![2142603598080,109982778594,24371564974,292840130]
    | 13 => vx18
    | 15 => ![1887208374746,104035288887,21748196689,330359558]
    | 16 => ![2453369672746,118609636069,27563688266,255371214]
    | 17 => ![1738558987789,100103174011,19866365742,386573342]
    | 18 => vx18
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt2,rt0,rt0,rt1,rt283,rt2,rt211,rt1,rt472,rt246,rt2,rt2,rt0,rt0,rt1,rt0,(187711431,1386935),rt3,rt765,rt766,(177568454,1470968),rt791,rt240,rt241] [rt27,rt27,rt27,rt27,rt27,rt27,rt83,rt83,rt129,rt129,rt83,rt72,rt72,rt72,rt324,rt72,rt72,rt72,rt324,rt72,rt72,(98188483,2769559),rt656,rt240,rt241],
quote90 11901 71787867688 6355483293 250671290 991188 179350187 1456207 [rt0,rt0,rt2,rt0,rt0,rt7,rt1,(153368826,1725083),rt0,rt3,rt767,rt3,rt2,rt67,rt9,rt3,rt0,rt0,rt9,rt768,rt769,rt0,(211930525,1210025),rt792,rt793] [rt93,rt93,rt93,rt93,rt93,rt93,rt232,rt232,rt561,rt3,rt232,rt73,rt73,rt73,rt11,rt73,rt73,rt73,rt3,rt73,rt73,(103179378,2624838),(140077367,1901913),rt792,rt793],
quote90 11901 68350635511 6487728124 223156647 1146611 167919836 1558866 [rt2,rt1,rt3,rt3,rt0,(211325855,1213440),rt0,rt772,rt1,rt3,rt773,rt1,rt1,rt0,rt0,rt0,rt1,rt2,rt6,rt774,rt775,(185413081,1405977),(208096573,1231682),rt794,rt795] [rt94,rt94,rt94,rt94,rt94,rt94,rt223,rt223,rt325,rt325,rt223,rt74,rt74,rt74,rt326,rt74,rt74,rt74,rt326,rt74,rt74,(100645293,2698319),(137543283,1940084),rt794,rt795],
quote90 11901 92792567205 5425665449 135039876 1977794 0 0 [rt2,rt2,rt0,rt0,rt0,rt3,rt11,rt778,rt9,rt2,rt779,rt7,rt0,rt2,rt0,rt0,rt0,rt3,rt0,rt780,rt781,rt2,(204297607,1253141),rt796,rt797] [rt95,rt95,rt95,rt95,rt95,rt95,rt224,rt224,rt327,rt327,rt224,rt75,rt75,rt75,(126111668,2124801),rt75,rt75,rt75,rt7,rt75,rt75,(98134333,2771129),(135032323,1977908),rt796,rt797],
quote90 11901 92503130820 5323931673 131413989 2032412 0 0 [rt2,rt0,rt2,rt0,rt0,rt59,rt52,rt35,rt0,rt56,rt49,rt0,rt279,rt0,rt0,rt0,rt233,rt104,rt2,rt40,rt33,rt0,rt81,rt20,rt26] [rt8,rt8,rt8,rt8,rt8,rt8,rt13,rt13,rt24,rt24,rt13,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt146,rt53,rt20,rt26],
quote90 11901 94141569991 5344790434 148368874 1782197 0 0 [rt2,rt0,rt0,rt0,rt1,rt2,rt2,(112306990,2403244),rt6,(163389960,1610611),(100662974,2697806),rt2,rt2,rt36,rt0,rt1,rt0,(195704285,1320716),rt6,(77352986,3551139),(49775370,5590117),(180009221,1450747),(205722342,1245093),rt798,rt799] [rt140,rt140,rt140,rt140,rt140,rt140,rt261,rt261,rt562,rt562,rt261,rt96,rt96,rt96,rt563,rt96,rt96,rt96,rt563,rt96,rt96,(98649386,2756194),(136027433,1962918),rt798,rt799],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt2,rt2,rt2,rt2,rt2,rt2,rt3,rt35,rt1,rt56,rt49,rt0,rt2,rt1,rt0,rt1,rt0,rt104,rt1,rt40,rt33,rt177,rt1,rt20,rt26] [rt8,rt8,rt8,rt8,rt8,rt8,rt13,rt13,rt24,rt24,rt13,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt146,rt53,rt20,rt26],
quote90 11901 109981919160 4269261488 202924386 1260898 0 0 [rt3,rt0,rt1,rt1,rt1,rt11,rt0,rt3,rt0,rt3,rt2,rt9,rt67,rt3,rt3,rt1,rt0,rt3,rt3,(99816957,2722338),(64947515,4252603),(198225402,1299829),rt3,(137673412,1938124),(148848659,1776717)] [rt566,rt566,rt566,rt566,rt566,rt566,(109073018,2480375),(109073018,2480375),(169140082,1544927),(169140082,1544927),(109073018,2480375),rt328,rt328,rt328,rt3,rt328,rt328,rt328,rt9,rt328,rt328,(104255977,2595263),(141643426,1878323),(137673412,1938124),(148848659,1776717)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt2,(251300513,988976),rt0,rt6,rt213,rt2,rt52,rt35,rt6,rt56,rt49,rt1,rt0,rt6,rt1,rt6,rt233,rt0,rt3,rt40,rt33,rt177,rt1,rt20,rt26] [rt8,rt8,rt8,rt8,rt8,rt8,rt13,rt13,rt24,rt24,rt13,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt146,rt53,rt20,rt26],
quote90 11901 104034494871 4105253592 199524667 1289064 0 0 [rt0,rt2,rt0,rt1,rt3,rt2,rt7,(151029083,1751810),rt2,rt9,(141113637,1886303),rt0,rt0,rt3,rt0,rt9,rt2,rt2,rt0,(92629647,2942432),(60270973,4594824),(192610590,1346346),(211581382,1211997),rt20,rt800] [rt226,rt226,rt226,rt226,rt226,rt226,rt567,rt567,rt7,rt7,rt567,rt157,rt157,rt157,(159210526,1658353),rt157,rt157,rt157,rt2,rt157,rt157,(102180998,2653788),(139846598,1905389),rt20,rt800],
quote90 4581 118608800119 52398567 250671290 991188 0 0 [rt6,rt1,rt6,rt2,rt6,rt2,rt0,(191414439,1356256),rt0,rt0,(181068559,1441970),rt0,rt1,rt1,rt2,rt6,rt0,rt0,rt0,(108562500,2492551),(70637948,3899270),(205057524,1248849),rt0,(138598558,1924188),(149481584,1769487)] [rt142,rt142,rt142,rt142,rt142,rt142,rt263,rt263,rt655,rt655,rt263,rt98,rt98,rt98,(186595707,1396179),rt98,rt98,rt98,rt2,rt98,rt98,(106931822,2531443),(143829811,1845388),(138598558,1924188),(149481584,1769487)],
quote90 11901 100102338538 5014859146 182260166 1432098 0 0 [rt2,rt7,rt7,rt0,rt1,rt0,rt6,rt11,rt0,rt3,rt9,rt2,rt0,rt1,rt2,rt0,rt7,rt9,rt2,(87473947,3121055),(57549057,4817653),(189342568,1373421),rt2,(136470576,1956243),rt2] [rt568,rt568,rt568,rt568,rt568,rt568,(89529407,3049842),(89529407,3049842),(138833706,1920646),(138833706,1920646),(89529407,3049842),rt392,rt392,rt392,rt3,rt392,rt392,rt392,rt2,rt392,(71422350,3856438),(100777282,2694492),(138557673,1924804),(136470576,1956243),rt2],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt2,rt2,rt1,rt1,rt2,rt2,rt52,rt35,rt6,rt56,rt49,rt6,rt0,rt0,rt1,rt6,rt2,rt2,rt2,rt40,rt33,rt177,rt81,rt20,rt26] [rt8,rt8,rt8,rt8,rt8,rt8,rt13,rt13,rt24,rt24,rt13,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt146,rt53,rt20,rt26],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt2,rt1,rt1,rt0,rt1,rt59,rt0,rt35,rt3,rt56,rt49,rt2,rt1,rt1,rt0,rt6,rt0,rt3,rt1,rt40,rt33,rt177,rt1,rt20,rt26] [rt8,rt8,rt8,rt8,rt8,rt8,rt13,rt13,rt24,rt24,rt13,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt146,rt53,rt20,rt26]]
private theorem success : checkAll p_31_19_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨13707776448711424,32287660172035744,30301087277836276,42972327847050960,25973741981840620,38118554176282544,39397379160516680,45633548200848960⟩,⟨13707774444854908,26712148588694548,25775636866036628,35772331701625484,22784588939370520,32455991871060492,33146590632310696,39810314255749888⟩,⟨13707774162935312,23005438337034436,20495946774850032,28584020205770500,18859479686849580,26804655510688828,25103044735187184,31838629815847784⟩,⟨13707773825253116,20843190517003608,20495946437167836,26703072558571916,18859479349167384,24956939865137040,25103044397504988,30272214343128240⟩,⟨13322363285627384,20333517725008056,19741704864687744,25601240845789184,18463970899983740,24222271866056196,24075914068544488,29040477632773680⟩,⟨8694159546191800,20333517463884860,18939286906182004,24942775194568344,15155874928481394,23723713381721700,22805813987611552,27990070053856632⟩,⟨3973629714856612,18296548433531904,16012104844653010,23625841598555552,11877484588936892,22620352587076256,19535876779379480,26031045461727792⟩,⟨3973624817900884,14857707573817308,15056371024736392,21797829975138376,11833911257587402,19926770087794968,19535871882423752,24471594470874924⟩,⟨15535375296,9709299952933088,12839820237314246,20409803948819116,7449374635333764,17158659052891552,17004005524076980,22956315721399124⟩,⟨14864741696,8517976040881353,12839819566680646,19480970920945656,7449373964700164,15967335140839820,17004004853443380,22225970241278140⟩,⟨14608862936,8517975785002593,12839819310801886,19480970665066896,7449373708821404,15967334884961060,17004004597564620,22225969985399380⟩,⟨10734163568,7296865587849638,6945477777006132,18528913624196672,7301974512466915,14746224687808106,14247441555309480,21477362680975448⟩,⟨10631694348,7296865485380418,6945477674536912,14242332528222984,6954261849126107,14391493199626576,13899728891968672,21336960242469144⟩]
private theorem credit : claim92 p_31_19_16_0_0 mn introIndices startCap (flat92 47656390072667256) qs92 = true := by decide +kernel
private theorem amount : price p_31_19_16_0_0 lg 47656390072667256 ≤ 85833869126231858 := by decide +kernel
theorem cert : Cert p_31_19_16_0_0 vx1 85833869126231858 := approve _ lg mn tickets _ success 47656390072667256 qs92 credit amount
theorem total : totalFee p_31_19_16_0_0 85833869126231858 ≤ 89232201943052618 := by decide +kernel
end p_31_19_16_0_0_v
namespace p_31_19_17_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx8,
vx0,
![0,0,3401327698,0],
vx0,
![0,164341282658,8660317550,0],
![1291938176952,0,0,1213378495],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,433570168591,116495210204,0],
![5469566930429,0,0,1915377961],
![8827494484780,134955766362,53871065132,0],
![28401901015229,493232731421,0,0],
![26838815956500,162452308189,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx19
  | some i => match i.val with
    | 1 => ![720380592707,55813562031,13372967084,223247762]
    | 3 => vx44
    | 4 => ![1077201123001,68351420313,16959909684,157445920]
    | 5 => ![1202922538786,92793359892,14719354594,498909738]
    | 7 => vx19
    | 9 => ![1314022419916,94142367919,16172215194,476658262]
    | 10 => vx19
    | 12 => ![2141755540746,110190499093,24362853154,291934522]
    | 13 => vx19
    | 15 => ![1887208374746,104035288887,21748196689,330359558]
    | 16 => ![2436657014746,119602179973,27954878014,250902706]
    | 17 => ![1500509750364,96368760311,17776108960,443011102]
    | 18 => vx19
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt1,rt1,rt2,rt0,rt283,rt0,rt211,rt0,rt472,rt246,rt1,rt2,rt0,rt1,rt1,rt2,(187711431,1386935),rt0,rt765,rt766,(177568454,1470968),rt791,rt240,rt241] [rt27,rt27,rt27,rt27,rt27,rt27,rt83,rt83,rt129,rt129,rt83,rt72,rt72,rt72,rt324,rt72,rt72,rt72,rt324,rt72,rt72,(98188483,2769559),rt656,rt240,rt241],
quote90 11901 71787867688 6355483293 250671290 991188 179350187 1456207 [rt0,rt0,rt3,rt0,rt2,rt9,rt3,(153368826,1725083),rt0,rt3,rt767,rt3,rt1,rt7,rt2,rt6,rt2,rt0,rt11,rt768,rt769,rt0,(211930525,1210025),rt792,rt793] [rt93,rt93,rt93,rt93,rt93,rt93,rt232,rt232,rt561,rt561,rt11,rt73,rt73,rt73,rt2,rt73,rt73,rt73,rt3,rt73,rt73,(103179378,2624838),(140077367,1901913),rt792,rt793],
quote90 11901 68350635511 6487728124 202924386 1260898 167919836 1558866 [rt2,rt0,rt1,rt1,rt0,rt1,rt0,rt772,rt0,rt0,rt773,rt0,rt0,rt0,rt1,rt0,rt0,rt0,(301455398,812693),rt774,rt775,(185413081,1405977),rt1,rt794,rt795] [rt94,rt94,rt94,rt94,rt94,rt94,rt223,rt223,rt325,rt325,rt223,rt74,rt74,rt74,rt326,rt74,rt74,rt74,rt326,rt74,rt74,(100645293,2698319),(137543283,1940084),rt794,rt795],
quote90 11901 92792567205 5425665449 135039876 1977794 0 0 [rt0,rt3,rt0,rt0,rt0,rt3,rt2,rt778,rt7,rt3,rt779,rt9,rt3,rt3,rt0,rt0,rt0,rt2,rt1,rt780,rt781,rt0,(204297607,1253141),rt796,rt797] [rt95,rt95,rt95,rt95,rt95,rt95,rt224,rt224,rt327,rt327,rt224,rt75,rt75,rt75,rt7,rt75,rt75,rt75,rt7,rt75,rt75,(98134333,2771129),(135032323,1977908),rt796,rt797],
quote90 11901 92503130820 5323931673 131413989 2032412 0 0 [rt0,rt0,rt0,rt1,rt1,rt59,rt52,rt35,rt1,rt56,rt49,rt0,rt279,rt3,rt1,rt0,rt2,rt104,rt2,rt40,rt33,rt177,rt81,rt20,rt26] [rt8,rt8,rt8,rt8,rt8,rt8,rt13,rt13,rt24,rt24,rt13,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt146,rt53,rt20,rt26],
quote90 11901 94141569991 5344790434 148368874 1782197 0 0 [rt0,rt0,rt2,rt3,rt1,rt0,rt0,(112306990,2403244),rt6,(163389960,1610611),(100662974,2697806),rt0,rt3,rt6,rt3,rt1,(190769291,1361601),rt2,rt1,(77352986,3551139),(49775370,5590117),(180009221,1450747),(205803162,1244637),rt798,rt799] [rt140,rt140,rt140,rt140,rt140,rt140,rt261,rt261,rt562,rt562,rt261,rt96,rt96,rt96,rt563,rt96,rt96,rt96,rt563,rt96,rt96,(98649386,2756194),(136027433,1962918),rt798,rt799],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt1,rt2,rt1,rt213,rt59,rt52,rt35,(280003960,888090),rt56,rt49,rt1,rt0,rt36,rt185,rt1,rt233,rt2,rt0,rt40,rt33,rt177,rt81,rt20,rt26] [rt8,rt8,rt8,rt8,rt8,rt8,rt13,rt13,rt24,rt24,rt13,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt146,rt53,rt20,rt26],
quote90 11901 110189657018 4260151260 223512340 1144602 0 0 [rt0,rt0,rt2,rt0,rt1,rt7,rt1,(169186418,1544398),rt2,rt3,(159077448,1659873),rt3,rt9,rt2,rt9,rt1,rt0,rt2,rt2,(99793089,2723030),(64931985,4253697),rt0,rt0,(137670887,1938162),(148846932,1776736)] [rt141,rt141,rt141,rt141,rt141,rt141,rt262,rt262,rt801,rt801,rt262,rt97,rt97,rt97,rt11,rt97,rt97,rt97,rt7,rt97,rt97,(104320412,2593726),(141637459,1878412),(137670887,1938162),(148846932,1776736)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt3,rt6,rt1,rt6,rt1,rt3,rt52,rt35,rt6,rt56,rt49,rt1,rt2,rt6,rt1,rt1,rt233,rt104,rt1,rt40,rt33,rt177,rt81,rt20,rt26] [rt8,rt8,rt8,rt8,rt8,rt8,rt13,rt13,rt24,rt24,rt13,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt146,rt53,rt20,rt26],
quote90 11901 104034494871 4105253592 199524667 1289064 0 0 [rt0,rt1,rt3,rt0,rt0,rt1,rt3,(151029083,1751810),rt3,rt3,(141113637,1886303),rt2,rt0,rt9,rt0,rt2,rt0,rt0,rt0,(92629647,2942432),(60270973,4594824),(192610590,1346346),(211581382,1211997),rt20,rt800] [rt226,rt226,rt226,rt226,rt226,rt226,rt567,rt567,rt7,rt7,rt567,rt157,rt157,rt157,(159210526,1658353),rt157,rt157,rt157,(159210526,1658353),rt157,rt157,(102180998,2653788),(139846598,1905389),rt20,rt800],
quote90 3310 119601377538 27356140 202924386 1260898 0 0 [rt6,rt0,rt1,rt0,rt36,rt2,rt3,(194131037,1333750),rt1,rt2,rt2,rt0,rt0,rt1,rt1,rt1,rt2,rt2,rt1,(109634254,2466989),(70331925,3915980),(204690103,1250924),(218013176,1175665),(138548805,1924938),(149447546,1769876)] [rt0,rt0,rt0,rt0,rt0,rt0,(123296361,2178872),(123296361,2178872),(191196292,1358064),(191196292,1358064),(123296361,2178872),rt329,rt329,rt329,rt0,rt329,rt329,rt329,rt0,rt329,rt329,(107199760,2525052),(144097750,1841352),(138548805,1924938),(149447546,1769876)],
quote90 11901 96367946946 5167493995 163083499 1614112 0 0 [rt9,rt3,rt9,rt2,rt2,rt2,rt2,rt9,rt0,(184751629,1411457),(113823692,2367070),rt0,rt3,rt0,rt3,rt0,rt2,rt9,rt3,(81747216,3351571),(53190139,5223120),(184109106,1416780),rt0,(135761906,1966918),(147540932,1791655)] [rt569,rt569,rt569,rt569,rt569,rt569,(78014981,3519728),(78014981,3519728),(120978227,2223393),(120978227,2223393),(78014981,3519728),rt330,rt330,rt330,(140505944,1895457),rt330,rt330,rt330,rt3,rt330,rt330,(99444166,2733148),(137125990,1946370),(135761906,1966918),(147540932,1791655)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt0,rt0,rt1,rt1,rt3,rt52,rt35,rt1,rt56,rt49,rt6,rt1,rt1,rt185,rt6,rt0,rt0,rt0,rt40,rt33,rt177,rt81,rt20,rt26] [rt8,rt8,rt8,rt8,rt8,rt8,rt13,rt13,rt24,rt24,rt13,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt146,rt53,rt20,rt26],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt2,rt2,rt0,rt2,rt2,rt2,rt52,rt35,rt0,rt56,rt49,rt3,rt0,rt0,rt1,rt1,rt0,rt3,rt0,rt40,rt33,rt177,rt81,rt20,rt26] [rt8,rt8,rt8,rt8,rt8,rt8,rt13,rt13,rt24,rt24,rt13,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt146,rt53,rt20,rt26]]
private theorem success : checkAll p_31_19_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨11228575048525456,29808458771849776,27821885877650312,40493126446864992,23494540581654656,35639352776096576,36918177760330712,43154346800662984⟩,⟨11228573044668928,24232947188508560,23296435465850640,33293130301439488,20305387539184512,29976790470874504,30667389232124708,37331112855563904⟩,⟨11228572762749304,20526236936848420,18016745374664016,26104818805584480,16380278286663554,24325454110502808,22623843335001164,29359428415661768⟩,⟨11228572425067090,18363989116817576,18016745036981800,24223871158385880,16380277948981340,22477738464951000,22623842997318952,27793012942942200⟩,⟨10843161885441340,17854316324821980,17262503464501672,23122039445603104,15984769499797658,21743070465870116,21596712668358404,26561276232587604⟩,⟨6214958146005689,17854316063698780,16460085505995932,22463573794382264,12676673528295314,21244511981535616,20326612587425472,25510868653670556⟩,⟨4289900929773468,14934103447540958,13532894750721506,21146631504624056,9389729065604932,20141142493144756,17056666685447978,23551835367796296⟩,⟨1489573597294469,12378498060949402,12578371938803110,19318620462270468,9354701744719510,17447560574927054,17056662369555842,21992384958007012⟩,⟨18214604572,9179569133248474,10360610724433714,17930594435938588,6550201005213567,15657391660222736,14524796011196448,20477106208518592⟩,⟨17543970972,8053243196523598,10360610053800114,17001761408065126,6550200334579967,14539944283453042,14524795340562848,19746760728397612⟩,⟨17411059310,8053243063611936,10360609920888452,17001761275153464,6550200201668305,14539944150541380,14524795207651186,19746760595485952⟩,⟨15098821452,6898757353630520,6732494662459715,16049705796744748,6550197889430447,13394558964514026,13282677453068712,18998154853523528⟩,⟨8938054412,6898751192863480,5772526377259376,12671268632068442,6046110165890972,13085228917514440,11818627605095936,18857746356719404⟩]
private theorem credit : claim92 p_31_19_17_0_0 mn introIndices startCap (flat92 45177188672481288) qs92 = true := by decide +kernel
private theorem amount : price p_31_19_17_0_0 lg 45177188672481288 ≤ 83354667726041497 := by decide +kernel
theorem cert : Cert p_31_19_17_0_0 vx1 83354667726041497 := approve _ lg mn tickets _ success 45177188672481288 qs92 credit amount
theorem total : totalFee p_31_19_17_0_0 83354667726041497 ≤ 86753000542862257 := by decide +kernel
end p_31_19_17_0_0_v
namespace p_31_19_1_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx8,
vx0,
![0,0,3365701312,0],
![0,0,8695943936,0],
vx31,
![1291938176952,164341282658,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx43,
![9144780401149,460415901948,0,1581934692],
![6206326023637,122790279457,54039964812,0],
![30186652913892,571848083249,0,0],
vx9] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx6
  | some i => match i.val with
    | 1 => ![720380592706,55813552056,13372966816,223247471]
    | 3 => ![1437387892706,70235145495,20659673516,151342692]
    | 4 => ![1077201123001,68351420313,16959909546,157445920]
    | 5 => ![1202922538786,92793359892,14719354326,498909738]
    | 7 => vx6
    | 9 => ![1314562227286,94116762168,16142549874,478907831]
    | 10 => vx6
    | 12 => ![2141755540745,110190448524,24362852886,291934522]
    | 13 => vx6
    | 15 => ![1882380371745,104914158419,21698604694,331599671]
    | 16 => ![2453369672745,118577279711,27563688266,255371214]
    | 17 => ![1502808915718,96298231989,17732277528,449145731]
    | 18 => vx6
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt2,rt0,rt1,rt283,rt1,rt211,rt0,rt2,rt246,rt0,rt1,rt0,rt0,rt6,(181486847,1438505),(187711431,1386935),rt0,rt765,rt766,rt1,rt1,rt559,rt560] [rt27,rt27,rt27,rt27,rt27,rt27,rt83,rt83,rt129,rt129,rt83,rt72,rt72,rt72,rt324,rt72,rt72,rt72,rt324,rt72,rt72,(106523843,2541173),(143537517,1849791),rt559,rt560],
quote90 11901 70234359828 6415253298 250671290 991188 174252802 1498438 [rt2,rt1,rt2,rt1,rt2,rt7,rt0,(153368826,1725083),rt0,rt7,rt767,rt2,rt2,rt7,rt9,rt0,rt1,rt2,rt9,rt768,rt769,rt0,rt0,rt770,rt771] [rt93,rt93,rt93,rt93,rt93,rt93,rt232,rt232,rt561,rt561,rt232,rt73,rt73,rt73,rt7,rt73,rt73,rt73,rt7,rt73,rt73,(111514738,2422139),(148528412,1780375),rt770,rt771],
quote90 11901 68350635511 6487728124 202924386 1260898 167919836 1558866 [rt0,rt1,rt3,rt0,rt2,rt1,rt0,rt772,rt0,rt2,rt773,rt0,rt1,rt6,rt2,rt0,rt0,rt1,rt6,rt774,rt775,rt6,rt1,rt776,rt777] [rt94,rt94,rt94,rt94,rt94,rt94,rt223,rt223,rt325,rt325,rt223,rt74,rt74,rt74,rt326,rt74,rt74,rt74,rt326,rt74,rt74,(108980653,2482578),(145994327,1812783),rt776,rt777],
quote90 11901 92792567205 5425665449 135039876 1977794 0 0 [rt1,rt0,rt1,rt0,rt0,rt11,rt7,rt778,rt9,rt11,rt779,rt7,rt0,rt3,rt1,rt1,rt0,(187705733,1386982),rt6,rt780,rt781,rt3,rt0,rt782,rt783] [rt95,rt95,rt95,rt95,rt95,rt95,rt224,rt224,rt327,rt327,rt224,rt75,rt75,rt75,(126111668,2124801),rt75,rt75,rt75,rt67,rt75,rt75,(106469693,2542465),(143483367,1850607),rt782,rt783],
quote90 11901 92503130820 5323931673 131413989 2032412 0 0 [rt0,rt0,rt2,(251300503,988976),rt0,rt59,rt52,rt35,rt0,rt56,rt49,rt0,rt279,rt1,rt2,rt2,rt2,rt104,rt2,rt40,rt33,rt1,rt86,rt15,rt14] [rt8,rt8,rt8,rt8,rt8,rt8,rt13,rt13,rt24,rt24,rt13,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt57,rt41,rt15,rt14],
quote90 11901 94115886152 5345817767 148096716 1785306 0 0 [rt2,rt2,rt1,rt0,rt1,rt0,rt1,(112100981,2408157),rt6,(163451783,1609905),(100701063,2696702),rt1,rt0,rt6,rt0,rt0,(190568850,1363262),rt2,rt6,(77271711,3554996),(49785252,5588944),rt6,(218558487,1172585),(143659407,1847955),(152412180,1736010)] [rt570,rt570,rt570,rt570,rt570,rt570,(69020705,3994000),(69020705,3994000),(107030758,2529083),(107030758,2529083),(69020705,3994000),rt331,rt331,rt331,(131511668,2030941),rt331,rt331,rt331,(131511668,2030941),rt331,rt331,(107019628,2529349),(144458159,1835923),(143659407,1847955),(152412180,1736010)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt0,rt2,rt1,rt0,rt59,rt52,rt35,rt1,rt56,rt49,rt1,rt1,rt1,rt185,rt2,rt2,rt104,rt1,rt40,rt33,rt790,rt1,rt15,rt14] [rt8,rt8,rt8,rt8,rt8,rt8,rt13,rt13,rt24,rt24,rt13,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt57,rt41,rt15,rt14],
quote90 11901 110189657018 4260151260 223512340 1144602 0 0 [rt1,rt0,rt1,rt1,rt3,rt11,rt0,(169186418,1544398),rt1,rt2,rt2,rt2,rt7,rt2,rt7,rt0,rt2,rt2,rt7,(99793089,2723030),(64931985,4253697),rt2,rt1,rt784,rt785] [rt141,rt141,rt141,rt141,rt141,rt141,rt262,rt262,rt801,rt801,rt262,rt97,rt97,rt97,rt3,rt97,rt97,rt97,rt2,rt97,rt97,(113074829,2384930),(150088503,1762554),rt784,rt785],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt2,rt6,rt0,rt6,rt213,rt2,rt52,rt35,rt6,rt56,rt49,rt6,rt0,rt6,rt2,rt1,rt0,rt104,rt0,rt40,rt33,rt6,rt1,rt15,rt14] [rt8,rt8,rt8,rt8,rt8,rt8,rt13,rt13,rt24,rt24,rt13,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt57,rt41,rt15,rt14],
quote90 11901 104913322604 4063277845 199069694 1292834 0 0 [rt0,rt0,rt1,rt0,rt0,rt0,rt3,(150684693,1755744),rt2,rt11,(140772918,1891435),rt0,rt0,rt3,rt0,rt2,rt0,rt2,rt3,(92493778,2947140),(60182568,4601815),rt2,(224316057,1140062),rt786,rt787] [rt225,rt225,rt225,rt225,rt225,rt225,rt564,rt564,rt7,rt2,rt564,rt156,rt156,rt156,(158976996,1661020),rt156,rt156,rt156,(158976996,1661020),rt156,rt156,(111250001,2428453),(148263676,1783399),rt786,rt787],
quote90 4622 118576392496 53344679 250671290 991188 0 0 [rt6,rt0,rt36,rt6,rt6,rt2,rt2,(191414439,1356256),rt0,rt0,rt0,rt2,rt2,rt1,rt2,rt6,rt1,rt2,rt0,(108562500,2492551),(70637948,3899270),(274088193,908882),(230393863,1105730),rt788,rt789] [rt142,rt142,rt142,rt142,rt142,rt142,rt263,rt263,rt0,rt655,rt263,rt98,rt98,rt98,rt2,rt98,rt98,rt98,rt3,rt98,rt98,(115267182,2333078),(152280856,1737511),rt788,rt789],
quote90 11901 96297381299 5170378207 162681374 1618705 0 0 [rt7,rt2,rt7,rt2,rt0,rt2,rt2,rt7,rt1,rt2,(113985948,2363200),rt0,rt7,rt2,rt2,rt2,rt7,rt3,rt3,(81627129,3356471),(53232239,5218998),rt1,(220205873,1163279),(144219815,1839514),(152795575,1731631)] [rt571,rt571,rt571,rt571,rt571,rt571,(78126192,3514451),(78126192,3514451),(121150682,2220081),(121150682,2220081),(78126192,3514451),rt393,rt393,rt393,(140617155,1893782),rt393,rt393,rt393,(140617155,1893782),rt393,(66064881,4178035),(107874325,2508964),(145547013,1819522),(144219815,1839514),(152795575,1731631)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt1,rt0,rt3,rt1,rt2,rt59,rt52,rt35,rt6,rt56,rt49,rt6,rt0,rt6,rt1,rt6,rt2,rt2,rt0,rt40,rt33,rt6,rt86,rt15,rt14] [rt8,rt8,rt8,rt8,rt8,rt8,rt13,rt13,rt24,rt24,rt13,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt57,rt41,rt15,rt14],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt1,rt0,rt2,rt0,rt59,rt3,rt35,rt0,rt56,rt49,rt1,rt1,rt2,rt0,rt1,rt2,rt0,rt0,rt40,rt33,rt6,rt1,rt15,rt14] [rt8,rt8,rt8,rt8,rt8,rt8,rt13,rt13,rt24,rt24,rt13,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt57,rt41,rt15,rt14]]
private theorem success : checkAll p_31_19_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨11228565237244052,29808448960568372,27821876066368908,40493116635583584,23494530770373252,35639342964815172,36918167949049312,43154336989381584⟩,⟨11228564531269052,24232938675108684,23296426952450764,33293121788039612,20305379025784656,29976781957474628,30667380718724832,37331104342164032⟩,⟨11228564286235188,20526228460334304,18016736898149900,26104810329070364,16380269810149448,24325445633988700,22623834858487056,29359419939147652⟩,⟨11228563979799640,18363980671550128,18016736591714352,24223862713118432,16380269503713900,22477730019683556,22623834552051508,27793004497674756⟩,⟨10843153379633420,17854307819014092,17262494958693784,23122030939795216,15984760993989774,21743061960062232,21596704162550524,26561267726779708⟩,⟨6214949335675327,17854307253368384,16460076695665530,22463564984051868,12676664717964918,21244503171205228,20326603777095080,25510859843340156⟩,⟨4289897959870459,14934100477637930,13532891780818500,21146628534721044,9389726095701874,20141139523241744,17056663715544972,23551832397893280⟩,⟨1489573625388918,12378498089043842,12578371966897570,19318620490364924,9354701772813958,17447560603021490,17056662397650300,21992384986101464⟩,⟨60784865441170,9159473143837496,10360606372630268,17930590084135136,6550196653410115,15657387308419284,14524791659393012,20477101856715136⟩,⟨60782526257514,8043067334911960,10360604033446612,17001755387711618,6550194314226459,14539938263099534,14524789320209356,19746754708044100⟩,⟨60782270379508,8043067079033954,10360603777568606,17001755131833612,6550194058348453,14539938007221528,14524789064331350,19746754452166096⟩,⟨6871017112,6898749125826180,6732486434655375,16049697568940408,6550189661626107,13394550736709686,13282669225264372,18998146625719188⟩,⟨4275979752,6898746530788820,5772521715184716,12671263969993782,6046105503816312,13085224255439780,11818622943021276,18857741694644744⟩]
private theorem credit : claim92 p_31_19_1_0_0 mn introIndices startCap (flat92 45177175162400672) qs92 = true := by decide +kernel
private theorem amount : price p_31_19_1_0_0 lg 45177175162400672 ≤ 85332762283338678 := by decide +kernel
theorem cert : Cert p_31_19_1_0_0 vx1 85332762283338678 := approve _ lg mn tickets _ success 45177175162400672 qs92 credit amount
theorem total : totalFee p_31_19_1_0_0 85332762283338678 ≤ 88731095100159438 := by decide +kernel
end p_31_19_1_0_0_v
namespace p_31_19_3_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![192097386656,75068293107,0,653851517],
vx0,
![0,0,13291008455,0],
vx0,
![0,0,0,937583053],
![1576103373343,147065405771,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,69320763068,128664863964,0],
![9168557462308,460113490844,0,1567677585],
![36371962070494,125684339122,54039964812,0],
![0,407680158320,0,0],
![26577749408260,149254023416,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![869041839939,80822210397,13563780979,551132628]
  | some i => match i.val with
    | 1 => ![720380385326,55813566680,13372966967,223247409]
    | 3 => ![1445086555100,71887990764,20510449299,146804560]
    | 4 => ![1085964328590,67959146675,16821619827,159025560]
    | 5 => ![1130773317939,85932057127,16486698110,481420548]
    | 7 => ![997058305939,83530911286,15113205207,514178568]
    | 9 => ![1252172344189,91706824060,19571779837,412235528]
    | 10 => ![834646798939,80345920000,13094769807,562986998]
    | 12 => ![1902265414939,102498240380,24411304267,299343714]
    | 13 => ![860211695939,80345920000,13094769807,562986998]
    | 15 => ![1710637118378,96344721821,22442940339,339362548]
    | 16 => ![3063416326538,130544629637,36338408762,250902706]
    | 17 => ![1169983679397,85894633342,16889459297,481930088]
    | 18 => ![898853488298,80365361080,13123091659,561643168]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt1,(272917633,912997),rt0,rt0,rt231,rt2,rt236,rt0,(113389767,2377419),(69858339,3941847),rt0,rt0,rt2,rt0,rt1,(180161959,1449481),rt0,rt2,(73051931,3767455),(46985937,5931361),rt6,rt1,rt15,rt14] [rt30,rt30,rt30,rt30,rt30,rt30,rt39,rt39,rt802,rt802,rt39,rt332,rt332,rt332,(124117056,2163109),rt332,rt332,rt332,(124117056,2163109),rt332,rt332,(106389539,2544376),(143403214,1851814),rt15,rt14],
quote90 11901 71887207968 6351661253 202924386 1260898 179676143 1453506 [rt0,rt3,rt0,rt1,rt2,rt7,rt0,rt3,rt2,rt7,(121002034,2222936),rt9,rt2,rt7,rt9,rt2,rt1,rt0,rt3,(92606677,2943228),(60256027,4596006),rt1,rt2,(145369954,1822189),(153582425,1722643)] [rt572,rt572,rt572,rt572,rt572,rt572,(82935030,3303113),(82935030,3303113),rt0,rt2,(82935030,3303113),rt333,rt333,rt333,rt9,rt333,rt333,rt333,rt7,rt333,rt333,(111278226,2427780),(148291900,1783077),(145369954,1822189),(153582425,1722643)],
quote90 11901 67958364891 6502820431 221337045 1156890 166550630 1574506 [rt0,rt1,rt0,rt2,rt2,(181834825,1435622),rt2,(116816745,2303317),rt3,(155266505,1703405),(95658192,2842930),rt0,rt2,rt3,rt1,rt3,rt1,rt0,(298144774,824329),(82500295,3320848),(53680142,5175143),rt6,rt0,(144300852,1838293),(152851015,1730998)] [rt573,rt573,rt573,rt573,rt573,rt573,(65564312,4209201),(65564312,4209201),(137360822,1942833),(137360822,1942833),(65564312,4209201),rt334,rt334,rt334,(141800327,1875959),rt334,rt334,rt334,(141800327,1875959),rt334,rt334,(108751630,2488040),(145765305,1816233),(144300852,1838293),(152851015,1730998)],
quote90 11901 85931231772 5698218029 151254041 1749240 0 0 [rt2,rt0,rt1,rt2,rt0,rt7,rt7,(114490900,2351157),rt11,rt3,(93357137,2917228),rt9,rt0,rt3,rt6,rt3,rt2,rt0,rt2,(81582702,3358283),(53083095,5233601),rt0,rt0,(144203784,1839755),(152784608,1731756)] [rt574,rt574,rt574,rt574,rt574,rt574,(63987164,4320232),(63987164,4320232),(134056611,1992605),(134056611,1992605),(63987164,4320232),rt335,rt335,rt335,(140223179,1899716),rt335,rt335,rt335,rt7,rt335,rt335,(108522232,2493511),(145535906,1819689),(144203784,1839755),(152784608,1731756)],
quote90 11901 83530102635 5690825126 133833321 1995969 0 0 [rt2,rt1,rt1,rt6,rt1,(155839050,1696865),rt1,(104952755,2578644),rt2,(136214849,1960095),(83920651,3262903),rt1,(219047766,1169821),rt1,rt0,rt2,rt2,rt0,rt0,(77819707,3528994),(50634640,5493418),rt6,rt1,(143805716,1845751),(152512276,1734867)] [rt575,rt575,rt575,rt575,rt575,rt575,(57519378,4820272),(57519378,4820272),(120506245,2232458),(120506245,2232458),(57519378,4820272),rt336,rt336,rt336,(133755393,1997143),rt336,rt336,rt336,(133755393,1997143),rt336,rt336,(107581483,2515948),(144595158,1833860),(143805716,1845751),(152512276,1734867)],
quote90 11901 91706041159 5442209622 168076806 1557073 0 0 [rt3,rt1,rt1,rt1,rt1,(195713067,1320643),rt0,(135915079,1964611),(316725788,759020),(165437525,1587221),(101924459,2661227),rt1,rt0,rt6,rt0,rt0,(222045832,1152886),rt0,rt6,(90034980,3032326),(55306030,5015949),rt0,(223386045,1145315),(144565188,1834311),(153031856,1728932)] [rt576,rt576,rt576,rt576,rt576,rt576,rt89,rt89,(146358896,1807292),(146358896,1807292),rt89,rt337,rt337,rt337,(146095238,1811263),rt337,rt337,rt337,(146095238,1811263),rt337,rt337,(110509078,2446124),(147648976,1790421),(144565188,1834311),(153031856,1728932)],
quote90 11901 80344931026 6026267517 112033097 2409776 0 0 [rt2,rt1,rt0,rt0,rt153,rt3,rt154,rt88,rt1,(117610992,2288063),(72458995,3799832),rt2,rt0,rt1,rt185,rt0,rt3,rt0,rt1,rt40,(47660721,5843692),rt0,rt1,rt15,rt803] [rt12,rt12,rt12,rt12,rt12,rt12,rt577,rt577,rt804,rt804,rt577,rt4,rt4,rt4,(125899551,2128875),rt4,rt4,rt4,(125899551,2128875),rt4,(59150243,4683454),rt57,rt41,rt15,rt803],
quote90 11901 102497457280 4597488410 202924386 1260898 0 0 [rt1,rt1,rt1,rt1,rt1,rt0,rt1,(169522884,1540554),rt1,rt7,(147802580,1788666),rt2,rt11,rt7,rt67,rt2,rt2,rt2,rt3,(103293950,2621516),(67209879,4106745),rt1,rt1,(146500507,1805159),(154355875,1713808)] [rt578,rt578,rt578,rt578,rt578,rt578,(101304177,2679213),(101304177,2679213),rt0,rt2,rt11,rt338,rt338,rt338,rt7,rt338,rt338,rt338,rt3,rt338,rt338,(113950044,2364056),(150963719,1752556),(146500507,1805159),(154355875,1713808)],
quote90 11901 80344931026 6026267517 115464628 2329286 0 0 [rt0,rt381,rt1,rt298,rt153,rt237,rt154,rt88,(230769489,1103608),(120539389,2231821),(74263152,3701317),rt6,rt2,rt1,rt1,rt6,rt2,rt2,rt0,rt40,(48128840,5785642),rt1,rt86,rt15,rt805] [rt12,rt12,rt12,rt12,rt12,rt12,rt579,rt579,rt806,rt806,rt579,rt4,rt4,rt4,(126854599,2110533),rt4,rt4,rt4,(126854599,2110533),rt4,(59731211,4637510),rt57,rt41,rt15,rt805],
quote90 11901 96343884646 4472582811 202924386 1260898 0 0 [rt3,rt0,rt1,rt2,rt1,rt1,rt9,rt3,rt3,rt3,rt3,rt3,rt2,rt3,rt3,rt3,rt0,rt0,rt0,(97901172,2777890),(63700978,4340385),rt3,(226361340,1128509),(145930032,1813752),(153965593,1718266)] [rt580,rt580,rt580,rt580,rt580,rt580,(92035140,2963029),(92035140,2963029),rt0,(192818655,1344623),(92035140,2963029),rt339,rt339,rt339,rt3,rt339,rt339,rt339,rt2,rt339,rt339,(112601850,2396211),(149615524,1767957),(145930032,1813752),(153965593,1718266)],
quote90 0 130543750966 0 250671290 991188 0 0 [rt1,rt2,rt6,rt0,rt36,rt0,rt2,rt6,rt3,rt1,rt1,rt3,rt1,rt1,rt0,rt6,rt3,rt1,rt0,(135970949,1963769),(88471710,3086487),rt6,(240760790,1047170),(149957239,1764053),(156720744,1686794)] [rt1,rt1,rt1,rt1,rt0,rt1,(157468980,1678246),(157468980,1678246),rt1,rt6,(157468980,1678246),rt340,rt340,rt340,rt1,rt340,rt340,rt340,rt2,rt340,rt340,(122119294,2201478),(159132968,1659239),(149957239,1764053),(156720744,1686794)],
quote90 11901 85893845604 5595599308 154949098 1707031 0 0 [rt7,rt1,rt3,rt2,rt1,rt3,rt1,(117287853,2294270),rt2,rt3,(96124280,2829415),rt0,rt3,rt0,rt11,rt1,rt2,rt2,rt9,(82686157,3313266),(53801076,5163302),rt6,rt1,(144320513,1837997),(152864466,1730844)] [rt581,rt581,rt581,rt581,rt581,rt581,(65883769,4189311),(65883769,4189311),(138030102,1932751),rt3,(65883769,4189311),rt341,rt341,rt341,(142119784,1871147),rt341,rt341,rt341,(142119784,1871147),rt341,rt341,(108507584,2493860),(145811770,1815533),(144320513,1837997),(152864466,1730844)],
quote90 11901 80364578163 6025511611 120395261 2234589 0 0 [rt1,rt0,rt1,(230229603,1106658),(192986591,1343231),(140489758,1895701),(184832219,1410789),(91132519,2994301),rt0,(124965734,2146810),(76990180,3568354),rt6,rt0,rt6,(231702591,1098337),rt6,rt0,rt0,rt1,(72367340,3804837),(48836413,5701618),(252571527,984509),rt1,(143231912,1854395),(152312266,1737152)] [rt582,rt582,rt582,rt582,rt582,rt582,(52769220,5264333),(52769220,5264333),(110554404,2445043),(110554404,2445043),(52769220,5264333),rt394,rt394,rt394,(126990763,2107918),rt394,rt394,rt394,(126990763,2107918),rt394,(60609358,4568064),(106218392,2548458),(143232066,1854392),(143231912,1854395),(152312266,1737152)],
quote90 11901 80821411428 6007935364 116649906 2306522 0 0 [rt2,rt0,rt1,rt1,rt0,(135830228,1965889),rt3,(94192862,2888274),rt1,(121550880,2212395),(74886322,3668181),rt1,rt0,rt2,rt3,rt36,rt2,(189866274,1369083),rt0,(73574709,3738909),(48290532,5766441),rt1,(217160139,1180484),(143424613,1851492),(152251550,1737845)] [rt583,rt583,rt583,rt583,rt583,rt583,(51327231,5418564),(51327231,5418564),(107533359,2517096),(107533359,2517096),(51327231,5418564),rt395,rt395,rt395,(127563246,2096923),rt395,rt395,rt395,(127563246,2096923),rt395,(59931882,4621640),(106520234,2541259),(143533908,1849846),(143424613,1851492),(152251550,1737845)]]
private theorem success : checkAll p_31_19_3_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨8353951707685730,26933835431010052,24947262536810584,37618503106025264,20619917240814932,32764729435256852,34043554419490988,40279723459823264⟩,⟨8353951010953558,21358325154793192,20421813432135268,30418508267724120,17430765505469208,27102168437159136,27792767198409340,34456490821848536⟩,⟨8353950747157412,17651614921256534,15142123359072124,23230196789992600,13505656271071700,21450832094910928,19749221319409304,26484806400069880⟩,⟨8353950468996796,15489367160747284,15142123080911508,21349249202315592,13505655992911084,19603116508880728,19749221041248688,24918390986871920⟩,⟨8353950173243178,14979694244154348,14387881383834036,20247417364935472,13137676731163590,18868448385202496,18722090587690804,23686654151919984⟩,⟨6070804230125032,14979692669032702,13633638407388534,19588950399716184,11156794065206462,18369888586869552,17461165630103920,22636245259004488⟩,⟨30647363660,14352113607665128,11472815297520658,18272006274585460,9744543342388326,17533906625816186,14674706097425004,20677210137757712⟩,⟨29292295896,10906274152571604,10041204763154860,16639565127821484,9082520189392772,15663731801766908,14674704742357240,19236048138973704⟩,⟨8164009006,8561335762472965,6681420174527461,12648836834559986,6818636985153917,13711478245138860,12494073979865672,17939125678099144⟩,⟨3978315271,7510861932795922,6681415988833726,11916634285672076,6818632799460182,12865726665581940,12494069794171936,17271016989554680⟩,⟨3849226030,7510861803706681,6681415859744485,11916634156582834,5809777237946258,12865726536492700,12494069665082696,17271016860465438⟩,⟨3325056692,6434129894454453,5694734248302340,11166130310139468,5658842295144346,11854208805189082,11353573218389994,16586209220874100⟩,⟨2213288556,6434128782686317,4732002628973572,11166129198371332,5029057079484115,11596108697671678,9761057495169130,16328109113356696⟩]
private theorem credit : claim92 p_31_19_3_0_0 mn introIndices startCap (flat92 42302561304443392) qs92 = true := by decide +kernel
private theorem amount : price p_31_19_3_0_0 lg 42302561304443392 ≤ 80928010644357224 := by decide +kernel
theorem cert : Cert p_31_19_3_0_0 vx1 80928010644357224 := approve _ lg mn tickets _ success 42302561304443392 qs92 credit amount
theorem total : totalFee p_31_19_3_0_0 80928010644357224 ≤ 84326343461177984 := by decide +kernel
end p_31_19_3_0_0_v
namespace p_31_1_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,0,1276583669,1363705759],
vx0,
vx0,
![1053527076890,170772381823,9767926777,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,606270432110,141036475023,0],
![12759106286692,0,0,1286579279],
![35142420818266,125045720342,51942239433,0],
![0,336389031584,0,0],
![26360447061981,165592874120,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx20
  | some i => match i.val with
    | 1 => ![720380497282,55813600654,13372966723,223247959]
    | 3 => ![1434391316023,70235144496,20717756478,154519344]
    | 4 => ![1073790251473,68504106268,17013737294,156831032]
    | 5 => vx20
    | 7 => ![1515229173178,101591266259,15854077579,477363501]
    | 9 => ![1515229173178,101591266259,23178657976,477363501]
    | 10 => vx20
    | 12 => ![2488110801171,117297824106,25334505050,290912044]
    | 13 => vx20
    | 15 => ![2190649031578,113102928455,22279040883,335893184]
    | 16 => ![2774900955171,124369615444,28280353659,249741094]
    | 17 => ![2155951310954,107598960224,20551807850,394912224]
    | 18 => vx20
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt2,rt3,rt2,rt0,rt0,rt1,rt173,rt2,rt276,rt174,rt0,rt3,rt3,rt0,rt1,rt3,rt2,rt3,rt452,rt453,rt0,rt1,rt454,rt455] [rt17,rt17,rt17,rt17,rt17,rt17,rt60,rt60,rt17,rt17,rt60,rt28,rt28,rt28,rt207,rt28,rt28,rt28,rt207,rt28,rt456,rt7,(150750185,1754995),rt454,rt455],
quote90 11901 70234359828 6415253298 250671290 991188 170456489 1529890 [rt0,rt0,rt1,rt0,rt3,rt3,rt1,rt668,rt1,rt7,rt364,rt9,rt0,rt7,rt67,rt2,rt1,(241537663,1042781),rt2,rt457,rt458,rt0,(235689235,1075818),rt459,rt460] [rt34,rt34,rt34,rt34,rt34,rt34,rt144,rt144,rt34,rt3,rt144,rt44,rt44,rt44,rt9,rt44,rt44,rt44,rt9,rt44,rt44,(120203987,2238263),(155780863,1697530),rt459,rt460],
quote90 11901 68503322130 6481853625 202924386 1260898 168452783 1552778 [rt1,rt2,rt0,rt0,rt0,rt654,rt0,rt277,rt1,rt1,rt278,rt0,rt2,rt1,rt2,rt3,rt2,rt0,rt6,rt461,rt462,rt0,rt1,rt463,rt464] [rt32,rt32,rt32,rt32,rt32,rt32,rt128,rt128,rt32,rt32,rt128,rt45,rt45,rt45,rt208,rt45,rt45,rt45,rt208,rt45,rt45,(117666987,2286988),(153243864,1726510),rt463,rt464],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt1,rt0,rt0,rt0,rt1,rt7,rt9,rt29,rt2,rt3,rt22,rt7,rt0,rt2,rt0,rt1,rt3,rt104,rt0,rt40,rt33,rt0,rt0,rt48,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt11,rt4,rt4,rt107,rt175,rt48,rt51],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt2,rt0,rt2,rt6,rt2,rt0,rt314,rt183,rt1,rt2,rt22,rt3,rt279,rt1,rt2,rt2,rt0,rt104,rt0,rt465,rt33,rt1,(227852040,1120088),rt48,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt107,(150600799,1756702),rt48,rt51],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt0,rt1,rt0,rt0,rt2,rt230,rt0,rt184,rt6,rt106,rt22,rt0,rt0,rt6,rt0,rt0,rt669,rt0,rt1,rt466,rt33,rt6,(235442279,1077213),rt48,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt107,(155617635,1699394),rt48,rt51],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt1,rt0,rt0,rt1,rt3,rt1,rt29,rt6,rt2,rt22,rt0,rt1,rt1,rt185,rt1,rt2,rt0,rt0,rt40,rt33,(272674603,913851),rt1,rt48,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt107,rt175,rt48,rt51],
quote90 11901 117296922732 3948466067 232426580 1094248 0 0 [rt3,rt2,rt3,rt1,rt0,rt7,rt2,rt2,rt0,rt2,rt0,rt2,rt7,rt3,rt9,rt0,rt0,rt2,rt3,(99668479,2726644),(64850906,4259406),rt1,(237676317,1064593),rt807,rt808] [rt196,rt196,rt196,rt196,rt196,rt196,rt809,rt809,rt196,rt3,rt11,rt158,rt158,rt158,rt9,rt158,rt158,rt158,rt7,rt158,rt158,(121028756,2222423),(157094243,1682527),rt807,rt808],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt1,rt0,rt1,rt1,rt3,rt147,rt29,rt6,rt0,rt22,rt6,rt0,rt1,rt0,rt1,rt233,rt0,rt2,rt40,rt33,rt6,rt280,rt48,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt107,rt175,rt48,rt51],
quote90 11901 113102075423 3672155673 204394795 1252592 0 0 [rt0,rt0,rt0,rt1,rt0,rt2,rt3,rt2,rt7,rt7,rt2,rt0,rt1,rt3,rt6,rt9,rt2,(233561992,1087834),rt0,rt672,rt673,rt0,(234510033,1082479),rt48,rt467] [rt58,rt58,rt58,rt58,rt58,rt58,rt209,rt209,rt9,rt3,rt209,rt70,rt70,rt70,rt653,rt70,rt70,rt70,rt653,rt70,rt70,(119424583,2253232),(155001459,1706433),rt48,rt467],
quote90 0 124368834049 0 250671290 991188 0 0 [rt6,rt0,rt36,rt0,rt1,rt1,rt1,rt468,rt1,rt3,rt674,rt0,rt1,rt3,rt1,rt6,rt0,rt1,rt0,rt675,rt676,rt6,rt1,rt469,rt470] [rt47,rt47,rt47,rt47,rt47,rt47,rt210,rt210,rt47,rt47,rt210,rt71,rt71,rt71,rt0,rt71,rt71,rt71,rt0,rt71,rt71,(123535071,2174287),(159111947,1659479),rt469,rt470],
quote90 11901 107598129912 4708485549 188548622 1379999 0 0 [rt7,rt7,rt9,rt0,rt1,rt1,rt1,rt3,rt0,rt2,rt7,rt0,rt3,rt2,rt3,rt2,rt9,rt3,rt67,(86565198,3155014),(58768738,4713625),rt6,(232720154,1092589),(152156843,1738927),(157782998,1674659)] [rt584,rt584,rt584,rt584,rt584,rt584,(98806666,2751634),(98806666,2751634),(133099845,2007017),(133099845,2007017),(104283220,2594613),rt396,rt396,rt396,(151905273,1741801),rt396,rt396,rt396,rt2,rt396,(72936059,3773783),(117319790,2293656),(153818423,1719947),(152156843,1738927),(157782998,1674659)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt2,rt0,rt6,rt1,rt2,rt1,rt29,rt6,rt2,rt22,rt1,rt1,rt6,rt185,rt1,rt0,rt0,rt1,rt40,rt33,rt6,rt1,rt48,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt107,rt175,rt48,rt51],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt3,rt2,rt1,rt0,rt1,rt127,rt0,rt29,rt6,rt106,rt22,rt1,rt2,rt0,rt1,rt1,rt0,rt0,rt0,rt40,rt33,rt1,rt1,rt48,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt107,rt175,rt48,rt51]]
private theorem success : checkAll p_31_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17227300723132636,35807184446456956,33820611552257492,46491852121472176,29493266256261840,41638078450703760,42916903434937888,49153072475270176⟩,⟨17227299870110740,30231674013950372,29295162291292452,39291857126881296,26304114364626344,35975517296316316,36666116057566528,43329839681005712⟩,⟨17227299170074560,26243088608044156,24015471781989272,32103545212909748,22379004693988824,30324180517828068,28622569742326424,35358154822987024⟩,⟨15721426533640952,24146374667534344,24015453059611924,30222579181016012,22378985971611476,28476446487581128,28622551019949076,33791720965572328⟩,⟨14063217521631802,23522482147219532,23093876471965364,29086459347891072,21630258443956176,27718151697279340,27570532609662904,32557518469703280⟩,⟨12024875629783166,23034634004040100,21329489648395616,28390944135263544,17397680853922006,26414787305070492,26204524605152664,31495959634280664⟩,⟨7719205357473194,18670807329759024,18671002207039460,26860543518875680,13670936345518030,24987111856652736,22507726644155576,29295081277387464⟩,⟨5164455783182302,16041391927936480,17601445239977132,24894280210354560,13670926545433110,22270164812635708,22507716844070656,27665473511748036⟩,⟨28146410972,10231334382614998,15114043786622454,23123698991875232,8817232141157382,19048538377361412,19658372253938788,25920502591073200⟩,⟨27960507872,8975959198404657,15114043600719354,22140919026186512,8817231955254282,17793163193151070,19658372068035688,25152142854601464⟩,⟨27704335166,8975958942231951,15114043344546648,22140918770013808,8817231699081576,17793162936978364,19658371811862984,25152142598428760⟩,⟨24608573804,7689196473205666,8124204600688838,21133566399972192,8659366964552511,16506400467952076,16783546956667548,24364570963334536⟩,⟨24507451312,7689196372083174,8124204499566346,15813376364198208,8247017227431032,16086533509936898,16371197219546068,24210713502051932⟩]
private theorem credit : claim92 p_31_1_0_0_0 mn introIndices startCap (flat92 51175921164895984) qs92 = true := by decide +kernel
private theorem amount : price p_31_1_0_0_0 lg 51175921164895984 ≤ 93967723217501598 := by decide +kernel
theorem cert : Cert p_31_1_0_0_0 vx1 93967723217501598 := approve _ lg mn tickets _ success 51175921164895984 qs92 credit amount
theorem total : totalFee p_31_1_0_0_0 93967723217501598 ≤ 97366056034322358 := by decide +kernel
end p_31_1_0_0_0_v
namespace p_31_1_1_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,0,441997340,0],
vx36,
vx10,
![1053527076890,0,10602513106,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,69156709910,497002877,1286579279],
![12759106286692,537113722200,140539472146,0],
![35142420818266,461434751925,51942239433,0],
vx0,
![26360447061981,165592874120,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx21
  | some i => match i.val with
    | 1 => ![720380497282,55813600654,13372966723,223247959]
    | 3 => ![1434391316023,70235145495,20717756478,151342692]
    | 4 => ![1073790251473,68504106268,17013737294,156831032]
    | 5 => vx21
    | 7 => ![1515229173178,101591266260,15854077579,477363501]
    | 9 => ![1515229173178,101591266260,23178657926,477363501]
    | 10 => vx21
    | 12 => ![2488110801171,117297824106,25334505050,290912044]
    | 13 => vx21
    | 15 => ![2190649031578,113102928455,22279040883,335893184]
    | 16 => ![2774900955171,124369615444,28280353659,249741094]
    | 17 => ![1889195891062,104609258505,18685573257,426970904]
    | 18 => vx21
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt0,rt1,rt1,rt2,rt2,rt0,rt173,rt2,rt276,rt174,rt1,rt0,rt0,rt1,rt6,(183220854,1424139),rt667,rt2,rt452,rt453,rt1,rt1,rt454,rt455] [rt17,rt17,rt17,rt17,rt17,rt17,rt60,rt60,rt17,rt17,rt60,rt28,rt28,rt28,rt207,rt28,rt28,rt28,rt207,rt28,rt456,rt7,(150750185,1754995),rt454,rt455],
quote90 11901 70234359828 6415253298 250671290 991188 174252802 1498438 [rt0,rt3,rt0,rt1,rt0,rt11,rt3,rt2,rt2,rt2,rt364,rt3,rt0,rt3,rt3,rt1,rt7,rt0,rt7,rt457,rt458,rt1,rt0,rt459,rt460] [rt34,rt34,rt34,rt34,rt34,rt34,rt144,rt144,rt34,rt34,rt144,rt44,rt44,rt44,rt9,rt44,rt44,rt44,rt3,rt44,rt44,(120203987,2238263),(155780863,1697530),rt459,rt460],
quote90 11901 68503322130 6481853625 202924386 1260898 168452783 1552778 [rt2,rt0,rt2,rt0,rt1,rt654,rt1,rt277,rt0,rt0,rt278,rt2,rt0,rt1,rt0,rt0,rt2,rt0,rt6,rt461,rt462,(279794610,888826),(231850873,1097500),rt463,rt464] [rt32,rt32,rt32,rt32,rt32,rt32,rt128,rt128,rt32,rt32,rt128,rt45,rt45,rt45,rt208,rt45,rt45,rt45,rt208,rt45,rt45,(117666987,2286988),(153243864,1726510),rt463,rt464],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt0,rt0,rt0,rt0,rt0,rt7,rt3,rt29,rt3,rt7,rt22,rt7,rt2,rt2,rt3,rt1,rt0,rt0,rt0,rt40,rt33,rt0,rt0,rt48,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt107,rt175,rt48,rt51],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt1,rt2,rt0,rt6,rt1,rt0,rt314,rt183,rt0,rt0,rt22,rt0,rt279,rt1,rt0,rt1,rt0,rt104,rt1,rt465,rt33,rt6,(227852040,1120088),rt48,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt107,(150600799,1756702),rt48,rt51],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt1,rt1,rt2,rt1,rt0,rt1,rt3,rt184,rt1,rt0,rt22,rt1,rt1,rt6,rt0,rt3,rt669,rt0,rt1,rt466,rt33,rt6,rt1,rt48,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt107,(155617635,1699394),rt48,rt51],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt0,rt1,rt3,rt0,rt0,rt3,rt29,rt6,rt3,rt22,rt3,rt0,rt6,rt1,rt1,rt3,rt104,rt1,rt40,rt33,rt6,rt280,rt48,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt107,rt175,rt48,rt51],
quote90 11901 117296922732 3948466067 232426580 1094248 0 0 [rt0,rt0,rt2,rt3,rt2,rt3,rt1,rt0,rt0,rt3,rt0,rt9,rt3,rt3,rt2,rt0,rt1,rt3,rt7,(99668479,2726644),(64850906,4259406),rt2,rt1,rt807,rt808] [rt196,rt196,rt196,rt196,rt196,(149100324,1773842),rt809,rt809,rt196,rt196,rt7,rt158,rt158,rt158,rt7,rt158,rt158,rt158,rt2,rt158,rt158,(121028756,2222423),(157094243,1682527),rt807,rt808],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt6,rt6,rt6,rt229,rt0,rt1,rt29,rt6,rt2,rt22,rt6,rt1,rt6,rt0,rt6,rt0,rt0,rt2,rt40,rt33,(272674603,913851),rt1,rt48,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt107,rt175,rt48,rt51],
quote90 11901 113102075423 3672155673 204394795 1252592 0 0 [rt1,rt0,rt3,rt0,rt0,rt9,rt7,rt670,rt7,rt3,rt671,rt2,rt1,rt9,rt1,rt7,rt0,rt3,rt1,rt672,rt673,rt0,(234510033,1082479),rt48,rt467] [rt58,rt58,rt58,rt58,rt58,rt58,rt209,rt209,rt7,rt58,rt209,rt70,rt70,rt70,rt653,rt70,rt70,rt70,rt653,rt70,rt70,(119424583,2253232),(155001459,1706433),rt48,rt467],
quote90 0 124368834049 0 250671290 991188 0 0 [rt6,rt3,rt6,rt0,rt6,rt2,rt0,rt468,rt0,rt0,rt2,rt2,rt1,rt3,rt1,rt6,rt2,rt2,rt2,rt675,rt676,rt6,(240729010,1047349),rt469,rt470] [rt47,rt47,rt47,rt47,rt47,rt47,rt210,rt210,rt47,rt47,rt210,rt71,rt71,rt71,rt0,rt71,rt71,rt71,(185180798,1407901),rt71,rt71,(123535071,2174287),(159111947,1659479),rt469,rt470],
quote90 11901 104608433775 4830682648 171427207 1521847 0 0 [rt9,rt2,rt3,rt0,rt0,rt2,rt3,(129760866,2057314),rt0,rt1,rt9,rt0,rt7,rt0,rt7,rt2,rt3,rt2,rt3,(81452228,3363606),(53884181,5155165),rt6,rt1,(151362715,1747998),(157239708,1680865)] [rt585,rt585,rt585,rt585,rt585,rt585,(89834386,3039276),(89834386,3039276),(116631427,2306877),(116631427,2306877),(91380277,2985718),rt397,rt397,rt397,(142339312,1867840),rt397,rt397,rt397,(142339312,1867840),rt397,(66873987,4127658),(116176485,2315614),(152540180,1734548),(151362715,1747998),(157239708,1680865)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt2,rt0,rt1,rt1,rt127,rt0,rt29,rt6,rt106,rt22,rt1,rt0,rt1,rt1,rt6,rt2,rt0,rt0,rt40,rt33,(272674603,913851),rt280,rt48,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt107,rt175,rt48,rt51],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt2,rt0,rt2,rt0,rt127,rt2,rt29,rt2,rt0,rt22,rt0,rt2,rt0,rt0,rt36,rt3,rt0,rt2,rt40,rt33,rt6,rt280,rt48,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt16,rt4,rt4,rt4,rt16,rt4,rt4,rt107,rt175,rt48,rt51]]
private theorem success : checkAll p_31_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨14595740679093942,33175624402418260,31189051508218796,43860292077433472,26861706212223144,39006518406665064,40285343390899192,46521512431231472⟩,⟨14595739826072042,27600113969911672,26663602247253760,36660297082842608,23672554320587652,33343957252277616,34034556013527820,40698279636967008⟩,⟨14595739126035866,23611528564005460,21383911737950580,29471985168871052,19747444649950132,27692620473789372,25991009698287736,32726594778948332⟩,⟨13089866489536340,21514814623429724,21383893015507308,27591019136911392,19747425927506860,25844886443476508,25990990975844464,31160160921467716⟩,⟨11431657477463500,20890922103051240,20462316427797076,26454899303722776,18998698399787888,25086591653111044,24938972565494600,29925958425534984⟩,⟨7804491328905539,20403090683748688,19333482720338668,25759400814972128,14766137533630580,23783243984779080,23572981284861232,28864416313989244⟩,⟨5087662037091063,16039264009376896,16039458886657316,24229000198493540,11039393025135914,22355568536270588,19876183323773432,26663537957005328⟩,⟨2532912462800166,13409848607554368,14969901919595008,22262736889972436,11039383225051010,19638621492253584,19876173523688528,25033930191365912⟩,⟨39028519704,9738028701546204,12482500466227702,20492155671480484,7795974870422007,17533964543448510,17026828933544032,23288959270678448⟩,⟨38842616600,8543183156989543,12482500280324598,19509375705791760,7795974684518903,16339118998891846,17026828747640928,22520599534206704⟩,⟨38586443886,8543182900816829,12482500024151884,19509375449619048,7795974428346189,16339118742719132,17026828491468214,22520599278033992⟩,⟨35903331816,7318463725084862,7717265109981804,18502023492226720,7638110106466423,15114399566987166,15355339313116410,21733028055589064⟩,⟨20747668700,7318448569421746,6836026916201071,14154454737954118,7274377131606420,14743149371233466,14110383300138794,21579155539765836⟩]
private theorem credit : claim92 p_31_1_1_0_0 mn introIndices startCap (flat92 48544361120857296) qs92 = true := by decide +kernel
private theorem amount : price p_31_1_1_0_0 lg 48544361120857296 ≤ 91336163173457033 := by decide +kernel
theorem cert : Cert p_31_1_1_0_0 vx1 91336163173457033 := approve _ lg mn tickets _ success 48544361120857296 qs92 credit amount
theorem total : totalFee p_31_1_1_0_0 91336163173457033 ≤ 94734495990277793 := by decide +kernel
end p_31_1_1_0_0_v
namespace p_31_20_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx38,
vx0,
![0,7095301087,4982393018,0],
![0,0,3890586145,0],
![0,0,0,1568350988],
![842119858802,189168113183,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,518275045996,10618355,1382275497],
![9356187619236,0,130825776892,0],
vx42,
![0,569377675927,0,0],
vx9] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx22
  | some i => match i.val with
    | 1 => ![720380497284,55813585962,13372967070,223247927]
    | 3 => ![1434391316025,71749985565,20717756552,147183512]
    | 4 => ![1073790251475,68504106268,17013737405,156831032]
    | 5 => vx22
    | 7 => ![1515229184446,101591006747,15854077506,477363203]
    | 9 => ![1515229184446,101591041976,23178657878,477363203]
    | 10 => vx22
    | 12 => ![2501537687173,114653679634,25472423153,294948022]
    | 13 => vx22
    | 15 => ![2190649109644,112836804256,22279040441,323859746]
    | 16 => ![2774900955173,124369625024,28280354026,249741094]
    | 17 => ![2178592257173,110446295010,22155194396,339678932]
    | 18 => vx22
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt2,rt0,rt0,rt0,(184737638,1411573),rt3,rt173,rt1,rt276,rt174,rt6,(192454066,1347643),rt6,rt0,rt3,rt3,(174912896,1492969),rt1,(68342849,4036204),(44487294,6271565),rt6,rt652,rt221,rt222] [rt17,rt17,rt17,rt17,rt17,rt17,rt494,rt494,rt17,rt17,rt643,rt197,rt197,rt197,rt810,rt197,rt197,rt197,rt810,rt197,(55211801,5025175),rt751,rt547,rt221,rt222],
quote90 11901 71749200679 6356970976 250671290 991188 179223312 1457258 [rt6,rt0,rt1,rt3,rt0,rt7,rt1,rt2,rt0,rt7,rt364,rt7,rt2,rt7,rt2,rt3,rt1,rt0,rt7,(88465561,3086700),(57561541,4816552),rt1,rt2,rt310,rt311] [rt34,rt34,rt34,rt34,rt34,rt34,rt811,rt811,rt34,rt3,(135187445,1975571),rt159,rt159,rt159,rt3,rt159,rt159,rt159,rt11,rt159,rt159,rt752,rt753,rt310,rt311],
quote90 11901 68503322130 6481853625 223864905 1142610 168452783 1552778 [rt3,rt2,rt0,rt0,rt1,rt1,rt2,rt277,rt2,rt0,rt278,rt0,rt1,rt0,rt0,rt0,rt0,rt0,rt1,(78317562,3505371),(50958578,5458407),rt6,rt754,rt312,rt313] [rt32,rt32,rt32,rt32,rt32,rt32,rt812,rt812,rt32,rt32,(114005523,2362733),rt160,rt160,rt160,rt813,rt160,rt160,rt160,rt813,rt160,rt160,rt755,rt756,rt312,rt313],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt3,rt0,rt1,rt0,rt0,rt3,rt2,rt29,rt7,rt3,rt22,rt7,rt2,rt9,rt0,rt2,rt264,rt2,rt1,rt242,rt198,rt0,rt1,rt15,rt14] [rt5,rt5,rt5,rt5,rt5,rt5,rt77,rt77,rt5,rt5,rt66,rt19,rt19,rt19,rt11,rt19,rt19,rt19,rt143,rt19,rt19,rt57,rt41,rt15,rt14],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt1,rt0,rt1,rt1,rt2,rt0,rt1,rt183,rt2,rt0,rt22,rt0,rt657,rt0,rt0,rt2,(167074673,1568520),rt243,rt1,(67745305,4073408),rt198,rt1,rt757,rt15,rt14] [rt5,rt5,rt5,rt5,rt5,rt5,rt497,rt497,rt5,rt5,rt66,rt19,rt19,rt19,rt814,rt19,rt19,rt19,rt814,rt19,rt19,rt57,rt548,rt15,rt14],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt2,rt2,rt0,rt1,rt6,rt1,rt0,rt184,rt1,rt0,rt22,rt1,rt0,rt2,rt1,rt2,rt1,rt243,rt6,(87812648,3109320),rt198,rt6,(224795765,1137352),rt15,rt14] [rt5,rt5,rt5,rt5,rt5,rt5,rt498,rt498,rt5,rt5,rt66,rt19,rt19,rt19,rt815,rt19,rt19,rt19,rt815,rt19,rt19,rt57,rt549,rt15,rt14],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt3,rt0,rt0,rt0,rt0,rt127,rt1,rt29,rt36,rt106,rt22,rt0,rt3,rt6,rt1,rt0,rt264,rt243,rt0,rt242,rt198,rt6,rt86,rt15,rt14] [rt5,rt5,rt5,rt5,rt5,rt5,rt77,rt77,rt5,rt5,rt66,rt19,rt19,rt19,rt143,rt19,rt19,rt19,rt143,rt19,rt19,rt57,rt41,rt15,rt14],
quote90 11901 114652792563 4064422928 202924386 1260898 0 0 [rt2,rt3,rt0,rt1,rt1,rt9,rt2,rt2,rt0,rt7,rt0,rt7,rt9,rt3,rt2,rt3,rt2,rt1,rt3,(94096936,2891597),(61225689,4519323),rt0,rt0,rt550,rt551] [rt2,rt2,rt2,rt2,rt2,rt2,rt816,rt816,rt758,rt758,rt3,rt161,rt161,rt161,rt2,rt161,rt161,rt161,rt7,rt161,rt161,rt759,(150151815,1761831),rt550,rt551],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt1,rt1,rt6,rt229,rt0,rt147,rt29,rt1,rt0,rt22,rt6,rt0,rt6,rt1,rt1,rt264,rt243,rt0,rt242,rt198,rt6,rt1,rt15,rt14] [rt5,rt5,rt5,rt5,rt5,rt5,rt77,rt77,rt5,rt5,rt66,rt19,rt19,rt19,rt143,rt19,rt19,rt19,rt143,rt19,rt19,rt57,rt41,rt15,rt14],
quote90 11901 112835951300 3684866649 204394795 1252592 0 0 [rt0,rt0,rt1,rt1,rt2,rt7,rt7,rt2,rt2,rt2,rt3,rt0,rt1,rt9,rt1,rt3,rt0,rt0,rt0,(85347943,3204674),(55533011,4995562),rt2,rt0,rt552,rt760] [rt58,rt58,rt58,rt58,rt58,rt58,rt817,rt817,rt58,rt3,(128680039,2075474),rt162,rt162,rt162,rt818,rt162,rt162,rt162,rt818,rt162,rt162,(110950892,2435587),(147964567,1786816),rt552,rt760],
quote90 0 124368834049 0 250671290 991188 0 0 [rt36,rt2,rt6,rt0,rt36,rt0,rt0,rt468,rt1,rt0,rt674,rt36,rt2,rt6,rt0,rt1,rt0,rt2,rt0,(101789897,2665129),(66231241,4167677),rt1,(230082497,1107489),rt553,rt554] [rt47,rt47,rt47,rt47,rt47,rt47,rt819,rt819,rt0,rt47,(162999338,1615073),rt163,rt163,rt163,rt820,rt163,rt163,rt163,rt820,rt163,rt163,(115061381,2337550),(152075055,1739861),rt553,rt554],
quote90 11901 110445435854 4592108328 203258591 1259010 0 0 [rt3,rt2,rt3,rt0,rt1,rt2,rt2,rt3,rt1,rt0,rt7,rt0,rt3,rt2,rt7,rt0,rt2,rt9,rt2,(85008638,3218517),(55312237,5015342),rt1,(223735181,1143343),rt761,rt762] [rt176,rt176,rt176,rt176,rt3,rt176,(106515273,2541378),(106515273,2541378),rt176,rt176,(127971808,2089076),rt342,rt342,rt342,(149173826,1773002),rt342,rt342,rt342,(149173826,1773002),rt342,rt342,(110014302,2457925),(147879741,1787785),rt761,rt762],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt3,rt1,rt0,rt6,rt0,rt0,rt147,rt29,rt1,rt3,rt22,(260368200,957105),rt2,rt6,rt1,rt0,rt264,rt243,rt0,rt242,rt198,rt6,rt86,rt15,rt14] [rt5,rt5,rt5,rt5,rt5,rt5,rt77,rt77,rt5,rt5,rt66,rt19,rt19,rt19,rt143,rt19,rt19,rt19,rt143,rt19,rt19,rt57,rt41,rt15,rt14],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt0,rt2,rt2,rt1,rt2,rt0,rt29,rt1,rt0,rt22,rt1,rt657,rt6,rt1,rt2,rt264,rt2,rt1,rt242,rt198,rt1,rt86,rt15,rt14] [rt5,rt5,rt5,rt5,rt5,rt5,rt77,rt77,rt5,rt5,rt66,rt19,rt19,rt19,rt143,rt19,rt19,rt19,rt143,rt19,rt19,rt57,rt41,rt15,rt14]]
private theorem success : checkAll p_31_20_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨19400512797542508,37980396520866824,35993823626667360,48665064195882040,31666478330671708,43811290525113624,45090115509347760,51326284549680040⟩,⟨19400510686663056,32404884830502684,31468373107844764,41465067943433616,28477325181178664,38148728112868624,38839326874118832,45503050497558016⟩,⟨19400509956949476,28416299394919060,26188682568864188,34276755999784660,24552215480863736,32497391304702980,30795780529201340,37531365609861944⟩,⟨17894654697465166,26319602831358548,26188681223436136,32395807344840220,24552214135435684,30649674651405336,30795779183773288,35964949129396544⟩,⟨16236462648876772,25695727274464760,25267121599210592,31259704475136300,23803503571201408,29891396824524572,29743777736908128,34730763596948508⟩,⟨12609297521365386,25207896876208456,24138288912798412,30564207007431904,19570943726090360,28588050177238832,28377787477321008,33669222506449016⟩,⟨7392980357704868,21633819615614276,20844290855554252,29033832167390480,15844224994032866,27160400505167660,24681015292670368,31468369925902264⟩,⟨7392973384873624,18214683403704552,19760930184264900,27067571686123036,15844218021201622,24443456288404284,24681008319839124,29838764987516512⟩,⟨75501026754563,10613768893256564,17287338342069552,25296993547322248,9502782131020292,20351555117398804,21831666809385880,28093797146520296⟩,⟨75500782987891,9320729647465108,17287338098302880,24314213523769964,9502781887253620,19020417083892436,21831666565619208,27325437352184980⟩,⟨75500514960371,9320729379437588,17287337830275360,24314213255742444,9502781619226100,19020416815864916,21831666297591688,27325437084157460⟩,⟨2133256852,7995359456644782,9188043030778640,23306859035744804,9502776673508700,17655995635664330,18690817571030488,26537863599107208⟩,⟨2026968252,7995359350356182,9188042924490040,17183400247877970,9050263493874774,17195965235136704,18238304391396564,26384006132658492⟩]
private theorem credit : claim92 p_31_20_0_0_0 mn introIndices startCap (flat92 53349130539744880) qs92 = true := by decide +kernel
private theorem amount : price p_31_20_0_0_0 lg 53349130539744880 ≤ 94129289621759289 := by decide +kernel
theorem cert : Cert p_31_20_0_0_0 vx1 94129289621759289 := approve _ lg mn tickets _ success 53349130539744880 qs92 credit amount
theorem total : totalFee p_31_20_0_0_0 94129289621759289 ≤ 97565562098641749 := by decide +kernel
end p_31_20_0_0_0_v
namespace p_31_21_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx38,
vx0,
![0,0,417671508,1568350988],
vx0,
![0,196263414269,8455307655,0],
![842119858803,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,83171485407,1022802058,1382275497],
![9356187619236,435103560589,129813593189,0],
![6200646070829,133946748633,54039964812,0],
![30192332866700,569377675927,0,0],
vx9] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx23
  | some i => match i.val with
    | 1 => ![720380497282,55813585963,13372967070,223247927]
    | 3 => ![1434391316023,71749985565,20717756552,147183512]
    | 4 => ![1073790251473,68504106268,17013737405,156831032]
    | 5 => vx23
    | 7 => ![1515229184445,101591011677,15854077506,477363203]
    | 9 => ![1515229184445,101591041977,23178657878,477363203]
    | 10 => vx23
    | 12 => ![2501537687171,114653679635,25472423153,294948022]
    | 13 => vx23
    | 15 => ![2190649109642,112836804257,22279040441,323859746]
    | 16 => ![2774900955171,124369615444,28280353608,249741094]
    | 17 => ![2142364841325,107943282332,20760273247,373825412]
    | 18 => vx23
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt0,rt0,rt0,rt1,rt0,rt1,rt173,rt1,rt2,rt174,rt1,rt0,rt6,rt0,rt6,rt2,rt2,(246981725,1012029),(68342849,4036204),(44487294,6271565),rt1,rt652,rt221,rt222] [rt17,rt17,rt17,rt17,rt17,rt17,rt494,rt494,rt17,rt17,rt643,rt197,rt197,rt197,rt810,rt197,rt197,rt197,rt810,rt197,(55211801,5025175),rt751,rt547,rt221,rt222],
quote90 11901 71749200679 6356970976 202924386 1260898 179223312 1457258 [rt0,rt2,rt1,rt2,rt1,rt9,rt2,rt3,rt2,rt3,rt2,rt3,rt0,rt9,rt3,rt0,rt0,rt1,rt3,(88465561,3086700),(57561541,4816552),rt1,rt2,rt310,rt311] [rt34,rt34,rt34,rt34,rt34,rt34,rt811,rt811,rt34,rt3,(135187445,1975571),rt159,rt159,rt159,rt2,rt159,rt159,rt159,rt3,rt159,rt159,rt752,rt753,rt310,rt311],
quote90 11901 68503322130 6481853625 223864905 1142610 168452783 1552778 [rt0,rt0,rt2,rt0,rt1,rt654,rt1,rt277,rt0,rt2,rt278,rt0,rt1,rt2,rt0,rt2,rt2,(200356363,1282174),rt0,(78317562,3505371),(50958578,5458407),rt6,rt754,rt312,rt313] [rt32,rt32,rt32,rt32,rt32,rt32,rt812,rt812,rt32,rt32,(114005523,2362733),rt160,rt160,rt160,rt813,rt160,rt160,rt160,rt813,rt160,rt160,rt755,rt756,rt312,rt313],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt0,rt2,rt0,rt1,rt1,rt11,rt9,rt29,rt7,rt9,rt22,rt9,rt657,rt3,rt0,rt2,rt264,rt243,rt1,rt242,rt198,rt0,rt2,rt15,rt14] [rt5,rt5,rt5,rt5,rt5,rt5,rt77,rt77,rt5,rt5,rt66,rt19,rt19,rt19,rt143,rt19,rt19,rt19,rt7,rt19,rt19,rt57,rt41,rt15,rt14],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt3,rt2,rt1,rt6,rt1,(182230701,1432342),rt314,rt183,rt6,rt106,rt22,rt1,rt657,rt0,rt1,rt2,(167074673,1568520),rt243,rt0,(67745305,4073408),rt198,rt1,rt1,rt15,rt14] [rt5,rt5,rt5,rt5,rt5,rt5,rt497,rt497,rt5,rt5,rt66,rt19,rt19,rt19,rt814,rt19,rt19,rt19,rt814,rt19,rt19,rt57,rt548,rt15,rt14],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt1,rt0,rt2,rt2,rt2,rt230,rt0,rt184,rt0,rt106,rt22,rt3,rt657,rt2,rt1,rt0,(216565081,1183845),rt243,rt6,(87812648,3109320),rt198,rt6,rt86,rt15,rt14] [rt5,rt5,rt5,rt5,rt5,rt5,rt498,rt498,rt5,rt5,rt66,rt19,rt19,rt19,rt815,rt19,rt19,rt19,rt815,rt19,rt19,rt57,rt549,rt15,rt14],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt1,rt3,rt1,rt0,rt0,rt0,rt29,rt1,rt106,rt22,rt1,rt0,rt6,rt1,rt0,rt264,rt243,rt0,rt242,rt198,rt1,rt1,rt15,rt14] [rt5,rt5,rt5,rt5,rt5,rt5,rt77,rt77,rt5,rt5,rt66,rt19,rt19,rt19,rt143,rt19,rt19,rt19,rt143,rt19,rt19,rt57,rt41,rt15,rt14],
quote90 11901 114652792563 4064422928 233691884 1087100 0 0 [rt0,rt1,rt3,rt2,rt1,rt2,rt0,rt0,rt0,rt2,rt2,rt2,rt7,rt9,rt3,rt0,rt2,rt2,rt2,(94096936,2891597),(61225689,4519323),rt3,rt1,rt550,rt551] [rt2,rt2,rt2,rt2,rt2,rt2,rt816,rt816,rt2,rt3,rt3,rt161,rt161,rt161,(165122043,1590825),rt161,rt161,rt161,rt9,rt161,rt161,rt759,(150151815,1761831),rt550,rt551],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt1,rt1,rt1,rt229,rt0,rt147,rt29,rt6,rt0,rt22,rt6,rt2,rt6,rt2,rt0,rt3,rt243,rt0,rt242,rt198,rt1,rt1,rt15,rt14] [rt5,rt5,rt5,rt5,rt5,rt5,rt77,rt77,rt5,rt5,rt66,rt19,rt19,rt19,rt143,rt19,rt19,rt19,rt143,rt19,rt19,rt57,rt41,rt15,rt14],
quote90 11901 112835951300 3684866649 204394795 1252592 0 0 [rt1,rt0,rt2,rt1,rt0,rt3,rt3,rt670,rt7,rt2,rt671,rt2,rt0,rt9,rt3,rt7,rt0,rt2,rt1,(85347943,3204674),(55533011,4995562),rt0,rt1,rt552,rt14] [rt58,rt58,rt58,rt58,rt58,rt58,rt817,rt817,rt9,rt3,(128680039,2075474),rt162,rt162,rt162,rt818,rt162,rt162,rt162,rt818,rt162,rt162,(110950892,2435587),(147964567,1786816),rt552,rt14],
quote90 0 124368834049 0 250671290 991188 0 0 [rt1,rt0,rt6,rt3,rt1,rt2,rt6,rt468,rt6,rt3,rt674,rt1,rt0,rt1,rt2,rt0,rt0,rt0,rt0,(101789897,2665129),(66231241,4167677),rt0,rt1,rt553,rt554] [rt47,rt47,rt47,rt47,rt47,rt47,rt819,rt819,rt47,rt47,(162999338,1615073),rt163,rt163,rt163,rt820,rt163,rt163,rt163,rt820,rt163,rt163,(115061381,2337550),(152075055,1739861),rt553,rt554],
quote90 11901 107942486121 4694410764 190461151 1364154 0 0 [rt67,rt9,rt9,rt3,rt0,rt2,rt2,rt11,rt1,rt0,rt3,rt1,rt3,rt0,rt11,rt2,rt3,rt11,rt2,(81186937,3374429),(54648880,5080292),rt0,rt0,(145079488,1826564),(153383707,1724913)] [rt586,rt586,rt586,rt586,rt586,rt586,(99808922,2722571),(99808922,2722571),rt3,rt3,(125843797,2129946),rt91,rt91,rt91,(142467476,1865910),rt91,rt91,rt91,(142467476,1865910),rt91,(67823031,4068569),(109033661,2481313),(146924315,1798775),(145079488,1826564),(153383707,1724913)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt3,rt0,rt0,rt1,rt2,rt3,rt147,rt29,(254176355,978868),rt0,rt22,rt6,rt0,(318608449,752403),(212405633,1207341),rt3,rt264,rt2,rt0,rt242,rt198,rt790,rt86,rt15,rt14] [rt5,rt5,rt5,rt5,rt5,rt5,rt77,rt77,rt5,rt5,rt66,rt19,rt19,rt19,rt143,rt19,rt19,rt19,rt143,rt19,rt19,rt57,rt41,rt15,rt14],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt0,rt2,rt0,rt2,rt0,rt0,rt29,rt6,rt106,rt22,rt1,rt0,rt1,rt0,rt2,rt264,rt2,rt0,rt242,rt198,rt790,rt86,rt15,rt14] [rt5,rt5,rt5,rt5,rt5,rt5,rt77,rt77,rt5,rt5,rt66,rt19,rt19,rt19,rt143,rt19,rt19,rt19,rt143,rt19,rt19,rt57,rt41,rt15,rt14]]
private theorem success : checkAll p_31_21_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17227196586974166,35807080310298484,33820507416099020,46491747985313696,29493162120103364,41637974314545280,42916799298779416,49152968339111696⟩,⟨17227194476112122,30231568619951748,29295056897293832,39291751732882688,26304008970627728,35975411902317696,36666010663567904,43329734287007088⟩,⟨17227193746406974,26242983184376572,24015366358321684,32103439789242160,22378899270321236,30324075094160484,28622464318658836,35358049399319440⟩,⟨15721338161942042,24146286295835428,24015364687913008,30222490809317096,22378897599912560,28476358115882212,28622462648250160,33791632593873416⟩,⟨14063145799367150,23522410424954884,23093804749700716,29086387625626424,21630186721691532,27718079975014688,27570460887398236,32557446747438632⟩,⟨10435980671851096,23034580026694268,21964972063284236,28390890157917700,17397626876576150,26414733327724624,26204470627806800,31495905656934792⟩,⟨7719175296124577,18670777268409784,18670972145690852,26860513457527084,13670906284169432,24987081795304256,22507696582806964,29295051216038852⟩,⟨5219654674960425,16041364693791282,17587611474351702,24894252976209848,13670899311288404,22270137578491088,22507689609925936,27665446277603316⟩,⟨3929709272,10258931227204824,15114019569920756,23123674775173444,8796449764896100,19055377062391656,19658348037237088,25920478374371500⟩,⟨3685945036,9000166897858313,15114019326156520,22140894751623604,8796449521131864,17796612733045142,19658347793472852,25152118580038628⟩,⟨3431419602,9000166643332879,15114019071631086,22140894497098168,8796449266606430,17796612478519708,19658347538947416,25152118325513192⟩,⟨2326609100,7689174191240962,8124182318724134,21133544118007488,8659344682587807,16506378185987372,16783524674702844,24364548681369832⟩,⟨2220320508,7689174084952370,8124182212435542,15813354077067404,8246994940300228,16086511222806094,16371174932415264,24210691214921128⟩]
private theorem credit : claim92 p_31_21_0_0_0 mn introIndices startCap (flat92 51175814329340992) qs92 = true := by decide +kernel
private theorem amount : price p_31_21_0_0_0 lg 51175814329340992 ≤ 91955973411346463 := by decide +kernel
theorem cert : Cert p_31_21_0_0_0 vx1 91955973411346463 := approve _ lg mn tickets _ success 51175814329340992 qs92 credit amount
theorem total : totalFee p_31_21_0_0_0 91955973411346463 ≤ 95354306228167223 := by decide +kernel
end p_31_21_0_0_0_v
namespace p_31_24_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,0,11044502711,1363705759],
![0,134076708946,0,0],
vx0,
![602050830346,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,167909128072,1412959279,0],
![10515586429813,420388086300,139623500064,1286579279],
![5952797937145,112318840734,41668377167,0],
![29520851218264,398878369125,0,0],
![26577749408260,170499306802,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx24
  | some i => match i.val with
    | 1 => ![720380497283,55813587535,13372967071,223247959]
    | 3 => ![1380316412283,71052312425,21765885401,149099280]
    | 4 => ![1040784020283,70039192470,17534601528,151880618]
    | 5 => vx24
    | 7 => ![1515229171244,101591203387,15854077649,477364264]
    | 9 => ![1515229183633,101591203387,23178657878,477364264]
    | 10 => vx24
    | 12 => ![2370505065032,114450946104,25999790497,341051364]
    | 13 => vx24
    | 15 => ![2148791364542,109824472562,22521102902,383382604]
    | 16 => ![2697980895172,131391085820,30080823377,258197426]
    | 17 => ![2180837210606,108633213898,22223175163,394280044]
    | 18 => vx24
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt0,rt3,rt0,rt0,rt0,rt0,rt173,rt2,rt0,rt174,rt2,rt2,rt1,rt0,rt0,rt0,(157629309,1676415),rt2,(74292228,3699729),(40091391,6973909),rt6,rt652,rt221,rt222] [rt17,rt17,rt17,rt17,rt17,rt17,rt60,rt60,rt17,rt17,rt60,rt28,rt28,rt28,rt821,rt28,rt28,rt28,rt821,rt28,(60365897,4587317),rt7,rt547,rt221,rt222],
quote90 11901 71051447201 6383816498 202924386 1260898 176933837 1476226 [rt1,rt2,rt1,rt0,rt0,rt11,rt1,(169896468,1536287),rt1,rt3,(158599588,1665331),rt11,rt0,rt7,rt7,rt0,rt0,rt0,rt7,(97286526,2795713),(52175473,5326886),rt1,rt0,rt822,rt823] [rt164,rt164,rt164,rt164,rt164,rt164,rt587,rt587,rt164,rt164,rt587,rt165,rt165,rt165,rt7,rt165,rt165,rt165,rt3,rt165,rt165,(120145733,2239382),(149461868,1769712),rt822,rt823],
quote90 11901 70038411223 6422792268 230718381 1103897 173609853 1503764 [rt0,rt2,rt0,rt3,rt3,(232572517,1093423),rt1,(140512550,1895357),rt0,rt2,(134638227,1983844),rt1,rt2,rt1,rt0,rt0,rt0,rt2,rt0,(85693967,3190558),(45958296,6064873),rt6,rt1,rt824,rt825] [rt166,rt166,rt166,rt166,rt166,rt166,rt588,rt588,rt166,rt166,rt588,rt167,rt167,rt167,rt826,rt167,rt167,rt167,rt826,rt167,rt167,(118023744,2280136),(146563728,1804206),rt824,rt825],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt0,rt0,rt0,rt0,rt3,rt2,rt7,rt29,rt3,rt2,rt22,rt3,rt2,rt7,rt0,rt2,rt640,rt186,rt3,rt105,rt90,rt1,rt0,rt15,rt14] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt46,rt4,rt4,rt4,rt46,rt4,rt4,rt122,rt41,rt15,rt14],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt0,rt2,rt1,rt1,rt1,rt2,rt314,rt183,rt1,rt0,rt22,rt0,rt130,rt2,rt0,rt2,rt0,rt186,rt2,(73694685,3732358),rt90,rt6,rt757,rt15,rt14] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt46,rt4,rt4,rt4,rt46,rt4,rt4,rt122,rt548,rt15,rt14],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt0,rt2,rt0,rt0,rt1,rt230,rt1,rt184,rt6,rt106,rt22,rt2,rt130,rt6,rt2,rt1,rt1,rt186,rt6,(93762028,2903200),rt90,(277730871,896079),(224795765,1137352),rt15,rt14] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt46,rt4,rt4,rt4,rt46,rt4,rt4,rt122,rt549,rt15,rt14],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt2,rt2,rt0,rt0,rt0,rt0,rt29,rt6,rt0,rt22,rt0,rt3,rt6,rt248,rt3,rt640,rt186,rt1,rt105,rt90,rt6,rt86,rt15,rt14] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt46,rt4,rt4,rt4,rt46,rt4,rt4,rt122,rt41,rt15,rt14],
quote90 11901 114450084056 4073312597 238530118 1059770 0 0 [rt2,rt0,rt0,rt6,rt0,rt9,rt0,(180554042,1446233),rt1,rt3,rt2,rt3,rt7,rt3,rt7,rt3,rt0,rt0,rt7,(101491158,2673792),(54430449,5101679),rt0,rt0,rt827,rt828] [rt178,rt178,rt178,rt178,rt178,rt178,rt658,rt658,rt178,rt178,rt9,rt168,rt168,rt168,(143782322,1846104),rt168,rt168,rt168,rt7,rt168,rt168,(119240639,2256765),(150513026,1757705),rt827,rt828],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt0,rt2,(269144973,926257),rt229,rt0,rt1,rt29,rt6,rt0,rt22,(283717916,875036),rt130,rt6,rt0,rt6,rt2,rt3,rt0,rt105,rt90,rt6,rt1,rt15,rt14] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt46,rt4,rt4,rt4,rt46,rt4,rt4,rt122,rt41,rt15,rt14],
quote90 11901 109823582171 3828747456 206615553 1240048 0 0 [rt1,rt1,rt0,rt0,rt0,rt7,rt7,(156396490,1690497),rt7,rt3,(151643703,1744789),rt2,rt2,rt2,rt0,rt7,rt0,rt0,rt3,(91960507,2965615),(50370652,5521950),rt2,(224114361,1141201),rt556,rt14] [rt125,rt125,rt125,rt125,rt125,rt125,rt9,rt9,rt7,rt9,rt9,rt199,rt199,rt199,rt829,rt199,rt199,rt199,rt829,rt199,(75843454,3622766),(117731001,2285759),(148130363,1784922),rt556,rt14],
quote90 0 131390293899 0 275970784 902265 0 0 [rt6,rt1,rt6,rt0,rt6,rt0,rt0,rt1,rt3,rt1,rt0,rt0,rt0,rt0,rt1,rt36,rt0,rt3,rt1,(112672070,2394536),(60426856,4582496),rt6,rt1,rt830,rt831] [rt169,rt169,rt169,rt169,rt169,rt169,rt589,rt589,rt169,rt169,rt589,rt170,rt170,rt170,(159622304,1653649),rt170,rt170,rt170,rt2,rt170,rt170,(124768269,2150602),(153308254,1725775),rt830,rt831],
quote90 11901 108632420905 4666211233 203882270 1255487 0 0 [rt3,rt3,rt7,rt2,rt0,rt0,rt1,rt9,rt1,(249809529,996056),rt2,rt1,rt3,rt6,rt7,rt3,rt2,rt3,rt2,(91144267,2993894),(50957445,5458530),rt1,rt1,(145194020,1824839),rt14] [rt3,rt3,rt3,rt3,rt3,rt3,(105486948,2565904),(105486948,2565904),(134636201,1983875),(134636201,1983875),(105486948,2565904),rt398,rt398,rt398,(134608107,1984298),rt398,rt398,rt398,(134608107,1984298),rt398,(76726992,3580842),(117342322,2293223),(147926303,1787253),(145194020,1824839),rt14],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt0,rt1,rt1,rt1,rt0,rt1,rt29,rt6,rt106,rt22,rt6,rt130,rt1,rt248,rt6,rt640,rt2,rt1,rt105,rt90,rt6,rt1,rt15,rt14] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt46,rt4,rt4,rt4,rt46,rt4,rt4,rt122,rt41,rt15,rt14],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt0,rt0,rt1,rt0,rt3,rt0,rt29,rt0,rt2,rt22,rt0,rt130,rt0,rt0,rt36,rt2,rt2,rt0,rt105,rt90,rt6,rt86,rt15,rt14] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt46,rt4,rt4,rt4,rt46,rt4,rt4,rt122,rt41,rt15,rt14]]
private theorem success : checkAll p_31_24_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨19400614780815412,37980498504139728,35993925609940264,48665166179154944,31666580313944612,43811392508386528,45090217492620664,51326386532952944⟩,⟨19400603554648088,32404977698487716,31468465975829804,41465160811418640,28477418049163696,38148820980853664,38839419742103872,45503143365543056⟩,⟨19400602378393940,28416391816363540,26188774990308660,34276848421229132,24552307902308208,32497483726147452,30795872950645812,37531458031306416⟩,⟨17894732448754926,26319680582648308,26188758974725896,32395885096129980,24552291886725444,30649752402695096,30795856935063048,35965026880686296⟩,⟨16236526220955128,25695790846542908,25267185171288740,31259768047214444,23803567143279560,29891460396602720,29743841308986276,34730827169026656⟩,⟨14198186788063406,25207945162320300,23502800806675772,30564255293543732,19570992012202176,28588098463350688,28377835763432840,33669270792560848⟩,⟨9892519121097186,20844121093382516,20844315970663448,29033857282499672,15877115322966088,27150041825725080,24681040407779560,31468395041011456⟩,⟨7718406897451057,18214708376867724,19679603022574460,27067596659286180,15844242994364758,24443481261567420,24681033293002268,29838789960679656⟩,⟨30090593432,10638750447427984,17287360841894532,25297016047147240,9502804630845280,20351577617223792,21831689309210868,28093819646345284⟩,⟨25917244960,9333381813118218,17287356668546060,24314232094013164,9502800457496808,19020435654135624,21831685135862396,27325455922428168⟩,⟨25655479586,9333381551352844,17287356406780686,24314231832247792,9502800195731434,19020435392370248,21831684874097024,27325455660662792⟩,⟨24775871720,7995382099259650,9188065673393508,23306881678359672,9502799316123568,17656018278279198,18690840213645356,26537886241722076⟩,⟨24669746000,7995381993133930,9188065567267788,17183422890655718,9050286136652522,17195987877914452,18238327034174312,26384028775436240⟩]
private theorem credit : claim92 p_31_24_0_0_0 mn introIndices startCap (flat92 53349232996622944) qs92 = true := by decide +kernel
private theorem amount : price p_31_24_0_0_0 lg 53349232996622944 ≤ 93525533457583277 := by decide +kernel
theorem cert : Cert p_31_24_0_0_0 vx1 93525533457583277 := approve _ lg mn tickets _ success 53349232996622944 qs92 credit amount
theorem total : totalFee p_31_24_0_0_0 93525533457583277 ≤ 96961805934465737 := by decide +kernel
end p_31_24_0_0_0_v
namespace p_31_24_8_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,89713566794,200357475,0],
vx0,
![0,0,10844135887,0],
![56239748734,0,0,1363705759],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![48789013289,737496937705,176635008280,620844068],
![13668753758714,0,0,51357498],
![2776609120671,0,0,0],
![28644374814230,405848968464,0,0],
![26707074473190,171010967016,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx7
  | some i => match i.val with
    | 1 => ![720380497283,55813530657,13372966658,223247452]
    | 3 => ![1292712203953,69030606346,23463908242,185776552]
    | 4 => ![1034508058283,70338039456,17633638640,202681892]
    | 5 => vx7
    | 7 => ![1515229168906,101591303942,15854077508,477363501]
    | 9 => ![1515229168906,101591303942,23178657878,477363501]
    | 10 => vx7
    | 12 => ![2397382903682,104851268858,26366002683,402071557]
    | 13 => vx7
    | 15 => ![2200395112172,109363839692,22138076218,414967737]
    | 16 => ![2570624119352,119319912554,33061864516,390728817]
    | 17 => ![2183909296172,108633213898,22060947390,416048137]
    | 18 => vx7
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt0,rt2,rt1,rt2,rt0,rt0,rt173,rt6,rt276,rt174,rt2,rt662,rt0,rt0,rt6,rt0,rt663,rt2,(74292203,3699731),rt633,rt6,rt664,rt206,rt272] [rt17,rt17,rt17,rt17,rt17,rt17,rt60,rt60,rt17,rt17,rt60,rt28,rt28,rt28,rt273,rt28,rt28,rt28,rt273,rt28,rt634,rt206,(139555870,1909768),rt206,rt272],
quote90 11901 69029824458 6461596858 245670603 1019435 170290519 1531785 [rt3,rt2,rt6,rt1,rt1,rt9,rt0,rt2,rt1,rt3,(152417223,1735953),rt11,rt0,rt3,rt2,rt1,rt0,(159538646,1654605),rt3,(101938618,2660817),rt705,rt0,rt2,rt495,rt496] [rt76,rt76,rt76,rt76,rt76,rt76,rt265,rt265,rt76,rt76,rt265,rt123,rt123,rt123,rt590,rt123,rt123,rt123,rt590,rt123,rt706,(144458961,1835911),(146467474,1805656),rt495,rt496],
quote90 11901 70337253539 6411294543 232021499 1096536 174590417 1495641 [rt0,rt0,rt0,rt2,rt0,(233710874,1086993),rt0,(141200307,1884997),rt2,rt2,(134195333,1990516),rt1,rt2,rt0,rt1,rt0,rt0,(140949432,1888776),rt6,(85965275,3179489),(36742412,7621432),rt1,rt1,(140205156,1899988),(150312400,1759996)] [rt343,rt343,rt343,rt343,rt343,rt343,(91977743,2965018),(91977743,2965018),rt343,rt343,(91977743,2965018),rt399,rt399,rt399,rt11,rt399,rt399,rt399,rt11,rt399,(74538507,3686281),(142117992,1871174),(142474139,1865809),(140205156,1899988),(150312400,1759996)],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt2,rt2,rt1,rt1,rt0,rt7,rt2,rt29,rt9,rt3,rt22,rt11,rt54,rt7,rt2,rt0,rt636,rt55,rt2,rt69,rt37,rt2,rt87,rt21,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt25,rt4,rt4,rt4,rt25,rt4,rt38,rt200,rt126,rt21,rt23],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt1,rt2,rt1,rt1,rt2,rt0,rt314,rt183,rt0,rt0,rt22,rt1,rt54,rt1,rt0,rt1,rt0,rt55,rt1,(73694659,3732359),rt37,rt6,(210915539,1215758),rt21,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt25,rt4,rt4,rt4,rt25,rt4,rt38,rt200,(139406484,1912018),rt21,rt23],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt0,rt0,rt0,rt1,rt1,rt1,rt0,rt184,rt6,rt0,rt22,rt1,rt54,rt1,rt0,rt0,(231237474,1100965),rt55,rt6,rt666,rt37,rt1,(218505778,1172883),rt21,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt25,rt4,rt4,rt4,rt25,rt4,rt38,rt200,(144423320,1836448),rt21,rt23],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt3,rt0,rt0,rt2,rt127,rt0,rt29,rt1,rt0,rt22,rt3,rt54,rt6,rt368,rt0,rt0,rt55,rt0,rt69,rt37,rt6,rt87,rt21,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt25,rt4,rt4,rt4,rt25,rt4,rt38,rt200,rt126,rt21,rt23],
quote90 11901 104850478713 4494297961 202924386 1260898 0 0 [rt3,rt0,rt1,rt2,rt3,rt2,rt0,rt2,rt6,rt9,(169187211,1544389),rt7,rt7,rt3,rt2,rt0,rt0,rt2,rt7,(102494454,2644699),(45821642,6082628),rt1,rt0,(141681251,1877753),(151322247,1748461)] [rt7,rt7,rt7,rt7,rt7,rt7,(115961245,2319748),(115961245,2319748),rt2,(148004864,1786355),(115961245,2319748),rt400,rt400,rt400,(118681558,2267502),rt400,rt400,rt400,rt7,rt400,(92957338,2931079),(146606433,1803563),(146606433,1803563),(141681251,1877753),(151322247,1748461)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt6,rt1,rt1,rt229,rt0,rt147,rt29,rt1,rt2,rt22,rt1,rt54,rt1,rt1,rt6,rt2,rt55,rt2,rt69,rt37,rt6,rt1,rt21,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt25,rt4,rt4,rt4,rt25,rt4,rt38,rt200,rt126,rt21,rt23],
quote90 11901 109363049030 3850744056 203101545 1259898 0 0 [rt0,rt0,rt2,rt1,rt2,rt9,rt3,rt3,rt7,rt7,(155285460,1703189),rt1,rt0,rt3,rt0,rt3,rt2,(162464702,1621180),rt0,(90911093,3001973),(42214599,6614281),rt0,(217427455,1178974),(141094820,1886586),(150921050,1753044)] [rt591,rt591,rt591,rt591,rt591,rt591,(106432957,2543341),(106432957,2543341),rt3,rt3,(106432957,2543341),rt401,rt401,rt401,(109153270,2478461),rt401,rt401,rt401,(109153270,2478461),rt401,(85639811,3192767),(143710593,1847184),(143710593,1847184),(141094820,1886586),(150921050,1753044)],
quote90 3671 119319104393 33663919 250671290 991188 0 0 [rt0,rt1,rt1,rt1,rt6,rt0,rt6,(229596220,1110236),rt2,rt1,rt0,rt1,rt0,rt2,rt0,rt1,rt0,(189119060,1375273),rt1,(120839279,2226062),(48993860,5682921),rt1,rt1,rt832,rt833] [rt171,rt171,rt171,rt171,rt171,rt171,rt592,rt592,rt171,rt171,rt592,rt201,rt201,rt201,rt834,rt201,rt201,rt201,rt834,rt201,(99392747,2734639),(148184069,1784308),(151192640,1749941),rt832,rt833],
quote90 11901 108632420905 4666211233 202393942 1265293 0 0 [rt7,rt7,rt3,rt2,rt1,rt2,rt0,rt3,rt2,rt0,rt9,rt2,rt7,rt0,rt3,rt2,rt9,rt3,rt9,(90699781,3009294),(41912726,6664244),rt0,rt1,(141045742,1887326),(150887474,1753427)] [rt3,rt3,rt3,rt3,rt3,rt3,(105635535,2562360),(105635535,2562360),(134825846,1981018),(134825846,1981018),(105635535,2562360),rt402,rt402,rt402,(108355848,2497479),rt402,rt402,rt402,(108355848,2497479),rt402,(85027407,3217751),(143657765,1847980),(143657765,1847980),(141045742,1887326),(150887474,1753427)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt2,rt1,rt6,rt0,rt0,rt147,rt29,rt6,rt106,rt22,rt1,rt54,rt6,rt368,rt6,rt2,rt55,rt2,rt69,rt37,rt6,rt87,rt21,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt25,rt4,rt4,rt4,rt25,rt4,rt38,rt200,rt126,rt21,rt23],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt6,rt0,rt0,rt2,rt229,rt3,rt0,rt29,rt1,rt0,rt22,rt1,rt54,rt2,rt0,rt6,rt0,rt55,rt3,rt69,rt37,rt6,rt87,rt21,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt25,rt4,rt4,rt4,rt25,rt4,rt38,rt200,rt126,rt21,rt23]]
private theorem success : checkAll p_31_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨19400609940642124,37980493663966440,35993920769766976,48665161338981656,31666575473771324,43811387668213240,45090212652447376,51326381692779656⟩,⟨19400606990694896,32404981134534524,31468469411876612,41465164247465456,28477421485210504,38148824416900464,38839423178150672,45503146801589856⟩,⟨19400606390564492,28416395828534092,26188779002479212,34276852433399684,24552311914478760,32497487738318004,30795876962816364,37531462043476968⟩,⟨17894731119371694,26319679253265076,26188757645342664,32395883766746748,24552290557342212,30649751073311864,30795855605679816,35965025551303064⟩,⟨16236519750233286,25695784375820816,25267178700566648,31259761576492352,23803560672557480,29891453925880628,29743834838264176,34730820698304564⟩,⟨12609353431994724,25207952786837932,24138344823427932,30564262918061364,19570999636719824,28588106087868320,28377843387950472,33669278417078480⟩,⟨9892520491661062,20844122463946384,20844317341227320,29033858653063544,16229975127031154,27038557249507900,24681041778343432,31468396411575328⟩,⟨7972098222165111,18214714243571052,19616187524775116,27067602525989504,15844248861068082,24443487128270756,24681039159705600,29838795827382988⟩,⟨34689878644,10638755046713196,17287365441179750,25297020646432448,9502809230130492,20351582216509004,21831693908496080,28093824245630496⟩,⟨34044002752,9333389939876010,17287364795303858,24314240220770944,9502808584254600,19020443780893416,21831693262620188,27325464049185960⟩,⟨33838049890,9333389733923148,17287364589350996,24314240014818080,9502808378301738,19020443574940552,21831693056667328,27325463843233096⟩,⟨31570358756,7995388893746686,9188072467880544,23306888472846708,9502806110610604,17656025072766234,18690847008132392,26537893036209112⟩,⟨31464272176,7995388787660106,9188072361793964,17183429685181894,9050292931178698,17195994672440628,18238333828700488,26384035569962416⟩]
private theorem credit : claim92 p_31_24_8_0_0 mn introIndices startCap (flat92 53349214138108880) qs92 = true := by decide +kernel
private theorem amount : price p_31_24_8_0_0 lg 53349214138108880 ≤ 91077278702300467 := by decide +kernel
theorem cert : Cert p_31_24_8_0_0 vx1 91077278702300467 := approve _ lg mn tickets _ success 53349214138108880 qs92 credit amount
theorem total : totalFee p_31_24_8_0_0 91077278702300467 ≤ 94513551179182927 := by decide +kernel
end p_31_24_8_0_0_v
namespace p_31_25_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,0,1346408623,0],
vx10,
![0,134076708946,0,0],
![602050830346,0,9698094089,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,167909128072,141036459343,1286579279],
![10515586429813,420388086300,0,0],
![5952797937145,112318840734,41668377167,0],
![29520851218264,398878369125,0,0],
![26577749408261,170499306802,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx25
  | some i => match i.val with
    | 1 => ![720380497282,55813587535,13372966658,223247959]
    | 3 => ![1380316412282,71052312425,21765885400,149099280]
    | 4 => ![1040784020282,70039192470,17534601527,151880618]
    | 5 => vx25
    | 7 => ![1515229171244,101591203387,15854077648,477364264]
    | 9 => ![1515229171244,101591203387,23178657878,477364264]
    | 10 => vx25
    | 12 => ![2370505065032,114450946104,25999790496,341051364]
    | 13 => vx25
    | 15 => ![2148791364542,109824472562,22521102826,383382604]
    | 16 => ![2697980895171,123506212629,30080823376,258197824]
    | 17 => ![2157684004171,107512558924,20499523321,404533624]
    | 18 => vx25
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt0,rt2,rt1,rt0,rt2,rt1,rt173,rt0,rt0,rt174,rt1,rt2,rt0,rt0,rt6,rt0,(157629309,1676415),rt0,(74292228,3699729),(40091391,6973909),rt6,rt1,rt221,rt222] [rt17,rt17,rt17,rt17,rt17,rt17,rt60,rt60,rt17,rt17,rt60,rt28,rt28,rt28,rt821,rt28,rt28,rt28,rt821,rt28,(60365897,4587317),rt7,rt547,rt221,rt222],
quote90 11901 71051447201 6383816498 170456489 1529890 176933837 1476226 [rt1,rt0,rt1,rt3,rt1,rt7,rt0,rt2,rt0,rt7,(158599588,1665331),rt2,rt0,rt2,rt3,rt2,rt1,(205140892,1248378),rt7,(97286526,2795713),(52175473,5326886),rt1,rt0,rt822,rt823] [rt164,rt164,rt164,rt164,rt164,rt164,rt587,rt587,rt164,rt164,rt587,rt165,rt165,rt165,(137825626,1935831),rt165,rt165,rt165,rt9,rt165,rt165,(120145733,2239382),(149461868,1769712),rt822,rt823],
quote90 11901 70038411223 6422792268 202924386 1260898 173609853 1503764 [rt1,rt0,rt0,rt1,rt0,rt1,rt1,(140512550,1895357),rt2,rt1,(134638227,1983844),rt1,rt2,rt3,rt3,rt1,rt1,(180696509,1445053),rt6,(85693967,3190558),(45958296,6064873),rt6,(221744115,1154590),rt824,rt825] [rt166,rt166,rt166,rt166,rt166,rt166,rt588,rt588,rt166,rt166,rt588,rt167,rt167,rt167,rt826,rt167,rt167,rt167,rt826,rt167,rt167,(118023744,2280136),(146563728,1804206),rt824,rt825],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt0,rt2,rt2,rt1,rt3,rt3,rt9,rt29,rt3,rt9,rt22,rt3,rt130,rt11,rt3,rt2,rt2,rt186,rt0,rt105,rt90,rt1,rt0,rt15,rt14] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt46,rt4,rt4,rt4,rt46,rt4,rt4,rt122,rt41,rt15,rt14],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt0,rt2,rt0,rt6,rt1,rt0,rt314,rt183,rt2,rt0,rt22,rt0,rt130,rt0,rt2,rt0,rt2,rt186,rt0,(73694685,3732358),rt90,rt1,rt757,rt15,rt14] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt46,rt4,rt4,rt4,rt46,rt4,rt4,rt122,rt548,rt15,rt14],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt1,rt2,rt0,rt0,rt0,rt230,rt1,rt184,rt1,rt106,rt22,rt0,rt130,rt6,rt2,rt0,(231237537,1100964),rt2,rt6,(93762028,2903200),rt90,rt6,(224795765,1137352),rt15,rt14] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt46,rt4,rt4,rt4,rt46,rt4,rt4,rt122,rt549,rt15,rt14],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt0,rt0,rt0,rt0,rt2,rt0,rt29,rt6,rt106,rt22,rt0,rt130,rt1,rt248,rt2,rt3,rt2,rt3,rt105,rt90,rt1,rt86,rt15,rt14] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt46,rt4,rt4,rt4,rt46,rt4,rt4,rt122,rt41,rt15,rt14],
quote90 11901 114450084056 4073312597 238530118 1059770 0 0 [rt0,rt0,rt0,rt0,rt0,rt7,rt2,rt2,rt2,rt7,(167290395,1566056),rt3,rt7,rt7,rt7,rt0,rt0,rt1,rt7,(101491158,2673792),(54430449,5101679),rt1,rt2,rt827,rt828] [rt178,rt178,rt178,rt178,rt178,rt3,rt658,rt658,rt178,rt178,rt658,rt168,rt168,rt168,(143782322,1846104),rt168,rt168,rt168,rt7,rt168,rt168,(119240639,2256765),(150513026,1757705),rt827,rt828],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt6,rt2,rt1,rt229,rt127,rt147,rt29,rt6,rt0,rt22,rt1,rt2,rt1,rt0,rt6,rt0,rt2,rt1,rt105,rt90,(272674565,913851),rt86,rt15,rt14] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt46,rt4,rt4,rt4,rt46,rt4,rt4,rt122,rt41,rt15,rt14],
quote90 11901 109823582171 3828747456 202924386 1260898 0 0 [rt2,rt0,rt3,rt1,rt0,rt9,rt3,rt2,rt7,rt7,(151643703,1744789),rt0,rt3,rt11,rt0,rt7,rt0,rt0,rt3,(91960507,2965615),(50370652,5521950),rt2,(224114361,1141201),rt556,rt14] [rt125,rt125,rt125,rt125,rt125,rt125,rt9,rt9,rt7,rt3,rt9,rt199,rt199,rt199,rt829,rt199,rt199,rt199,rt829,rt199,(75843454,3622766),(117731001,2285759),(148130363,1784922),rt556,rt14],
quote90 0 123505393767 0 250671290 991188 0 0 [rt0,rt0,rt6,rt2,rt6,rt1,rt1,(208894547,1227174),rt3,rt0,rt0,rt0,rt0,rt0,rt3,rt1,rt0,rt2,rt1,(112672070,2394536),(60426856,4582496),rt6,(231948268,1096949),rt830,rt831] [rt169,rt169,rt169,rt169,rt169,rt169,rt589,rt589,rt169,rt169,rt589,rt170,rt170,rt170,rt2,rt170,rt170,rt170,(159622304,1653649),rt170,rt170,(122195408,2200016),(153308254,1725775),rt830,rt831],
quote90 11901 107511763414 4712015585 188068948 1383973 0 0 [rt9,rt7,rt7,rt0,rt0,rt2,rt1,rt11,rt2,rt0,rt7,rt0,rt67,rt0,rt2,rt1,rt3,rt9,rt9,(86421932,3160859),(50533482,5504352),rt2,(222019460,1153035),(145125093,1825877),(153414907,1724556)] [rt593,rt593,rt593,rt593,rt593,rt593,(98555298,2758923),(98555298,2758923),(133206800,2005406),rt3,(104367018,2592614),rt403,rt403,rt403,(133488177,2001168),rt403,rt403,rt403,(133488177,2001168),rt403,(76088628,3611133),(116976649,2300246),(146745719,1801465),(145125093,1825877),(153414907,1724556)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt3,rt2,rt0,rt1,rt1,rt2,rt1,rt29,rt0,rt0,rt22,rt1,rt130,rt6,rt248,rt6,rt0,rt2,rt0,rt105,rt90,rt6,rt1,rt15,rt14] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt46,rt4,rt4,rt4,rt46,rt4,rt4,rt122,rt41,rt15,rt14],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt3,rt0,rt2,rt0,rt0,rt0,rt29,rt0,rt106,rt22,rt2,rt130,rt1,rt3,rt36,rt0,rt3,rt2,rt105,rt90,rt6,rt1,rt15,rt14] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt46,rt4,rt4,rt4,rt46,rt4,rt4,rt122,rt41,rt15,rt14]]
private theorem success : checkAll p_31_25_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17227283006874512,35807166730198836,33820593835999372,46491834405214048,29493248540003716,41638060734445632,42916885718679768,49153054759012048⟩,⟨17227271781235760,30231645925075392,29295134202417472,39291829038006328,26304086275751368,35975489207441340,36666087968691544,43329811592130736⟩,⟨17227270605253118,26243060043222724,24015443217167836,32103516648088304,22378976129167388,30324151953006636,28622541177504992,35358126258165592⟩,⟨15721400675913706,24146348809807092,24015427201884672,30222553323288752,22378960113884224,28476420629853880,28622525162221828,33791695107845080⟩,⟨14063194448404974,23522459073992612,23093853398738440,29086436274664144,21630235370729260,27718128624052416,27570509536435964,32557495396476356⟩,⟨10436028588119846,23034627942963032,21965019979553024,28390938074186464,17397674792844926,26414781243993400,26204518544075576,31495953573203576⟩,⟨7719201902171442,18670803874457256,18670998751737708,26860540063573932,13703798104040348,24976724606799204,22507723188853824,29295077822085712⟩,⟨5545089678796688,16041391158213708,17506285803920088,24894279440631800,13670925775710378,22270164042912948,22507716074347896,27665472742025276⟩,⟨27983356900,10231334219560926,15114043623568386,23123698828821160,8817231978103311,19048538214307340,19658372090884716,25920502428019128⟩,⟨23828945036,8975955066841821,15114039469156522,22140914894623676,8817227823691447,17793159061588232,19658367936472852,25152138723038628⟩,⟨23567212664,8975954805109449,15114039207424150,22140914632891304,8817227561959075,17793158799855860,19658367674740480,25152138461306256⟩,⟨21809195652,7689193673827514,8124201801310686,21133563600594040,8659364165174359,16506397668573924,16783544157289396,24364568163956384⟩,⟨21703078672,7689193567710534,8124201695193706,15813373559825568,8247014423058392,16086530705564258,16371194415173428,24210710697679292⟩]
private theorem credit : claim92 p_31_25_0_0_0 mn introIndices startCap (flat92 51175900860263600) qs92 = true := by decide +kernel
private theorem amount : price p_31_25_0_0_0 lg 51175900860263600 ≤ 91352201321264474 := by decide +kernel
theorem cert : Cert p_31_25_0_0_0 vx1 91352201321264474 := approve _ lg mn tickets _ success 51175900860263600 qs92 credit amount
theorem total : totalFee p_31_25_0_0_0 91352201321264474 ≤ 94750534138085234 := by decide +kernel
end p_31_25_0_0_0_v
namespace p_31_25_25_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,0,506137540,0],
![0,0,10538355822,1363705759],
![0,89713566794,0,0],
![56239748734,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![48789013289,566910123340,6921845137,620844068],
![7787332260554,0,134114595396,665735211],
![35860128484751,94116027234,29329851887,0],
![0,481791330829,0,0],
![26838815956500,171539391781,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx26
  | some i => match i.val with
    | 1 => ![720380497283,55813571759,13372966940,223247959]
    | 3 => ![1292712203953,69921842488,23463908780,152202909]
    | 4 => ![1021894507843,70622233655,17832688780,150279869]
    | 5 => vx26
    | 7 => ![1515229168906,101591102565,15854077796,477364264]
    | 9 => ![1515229168906,101591102565,23178658356,477364264]
    | 10 => vx26
    | 12 => ![2471695265252,114653643879,25298147003,356582844]
    | 13 => vx26
    | 15 => ![2193806383172,110763697833,22211660936,386834044]
    | 16 => ![2626283111172,126237806784,31759055438,266490624]
    | 17 => ![1890787291292,104551993494,18637545896,435145444]
    | 18 => vx26
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt1,rt0,rt3,rt2,rt2,rt0,rt173,rt2,rt0,rt174,rt0,rt662,rt0,rt1,rt1,rt0,rt663,rt2,(74292203,3699731),rt633,rt1,(204645475,1251176),rt763,rt764] [rt17,rt17,rt17,rt17,rt17,rt17,rt60,rt60,rt17,rt17,rt60,rt28,rt28,rt28,rt273,rt28,rt28,rt28,rt273,rt28,rt634,rt7,(135262249,1974444),rt763,rt764],
quote90 11901 69921050692 6427307623 202924386 1260898 173224769 1506955 [rt0,rt0,rt3,rt0,rt2,rt3,rt2,rt2,rt2,rt7,rt2,rt9,rt0,rt3,rt7,rt0,rt1,(159538646,1654605),rt3,(101938618,2660817),rt705,rt2,(215102409,1192108),(136680186,1953086),(148169159,1784479)] [rt76,rt76,rt76,rt76,rt76,rt76,rt265,rt265,rt76,rt76,rt265,rt123,rt123,rt123,rt590,rt123,rt123,rt123,rt590,rt123,rt706,(119086330,2259728),(142173853,1870333),(136680186,1953086),(148169159,1784479)],
quote90 11901 70621449524 6400360323 202924386 1260898 175522924 1487915 [rt0,rt0,rt0,rt0,rt0,rt1,rt1,(142582601,1864175),rt1,rt0,(133305177,2003925),rt0,(154085402,1716897),rt1,rt0,rt0,rt1,(140041332,1902455),rt6,(86510619,3157241),(36511446,7669357),(215039690,1192462),(209266948,1225071),(135873965,1965230),(147617595,1790779)] [rt172,rt172,rt172,rt172,rt172,rt172,rt594,rt594,rt172,rt172,rt594,rt89,rt89,rt89,rt835,rt89,rt89,rt89,rt835,rt89,(74069952,3711867),(118227913,2276215),(138316853,1928432),(135873965,1965230),(147617595,1790779)],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt3,rt0,rt0,rt0,rt0,rt9,rt3,rt29,rt9,rt7,rt22,rt2,rt54,rt2,rt0,rt0,rt3,rt55,rt0,rt69,rt37,rt1,rt81,rt20,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt25,rt4,rt4,rt4,rt25,rt4,rt38,rt122,rt53,rt20,rt26],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt1,rt0,rt0,rt1,rt0,rt2,rt0,rt183,rt0,rt106,rt22,rt0,rt54,rt0,rt0,rt1,(181747066,1436349),rt55,rt0,(73694659,3732359),rt37,rt1,(204419461,1252453),rt20,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt25,rt4,rt4,rt4,rt25,rt4,rt38,rt122,(135112863,1976695),rt20,rt26],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt1,rt0,rt2,rt6,rt2,rt230,rt0,rt184,rt6,rt106,rt22,rt0,rt54,rt1,rt1,rt1,(231237474,1100965),rt55,rt6,rt666,rt37,rt836,rt1,rt20,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt25,rt4,rt4,rt4,rt25,rt4,rt38,rt122,(140129699,1901124),rt20,rt26],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt1,rt1,rt0,rt2,rt2,rt2,rt29,rt1,rt106,rt22,rt2,rt54,rt1,rt368,rt0,rt0,rt55,rt0,rt69,rt37,rt836,rt81,rt20,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt25,rt4,rt4,rt4,rt25,rt4,rt38,rt122,rt53,rt20,rt26],
quote90 11901 114652792563 4064422928 232093021 1096132 0 0 [rt2,rt0,rt3,rt0,rt0,rt7,rt1,rt0,rt1,rt3,rt0,rt9,rt7,rt7,rt2,rt2,rt0,(181996754,1434280),rt7,rt635,(47182375,5905839),rt1,rt1,(137608837,1939097),(148804481,1777221)] [rt2,rt2,rt2,rt2,rt2,rt2,(119555730,2250713),(119555730,2250713),(152592614,1733949),(152592614,1733949),rt7,rt43,rt43,rt43,(122276043,2198467),rt43,rt43,rt43,(122276043,2198467),rt43,(95717827,2841201),(118686748,2267403),(141581403,1879257),(137608837,1939097),(148804481,1777221)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,(269144984,926257),rt1,rt1,rt229,rt0,rt147,rt29,rt1,rt0,rt22,rt6,rt54,rt6,rt3,rt6,rt3,rt55,rt1,rt69,rt37,rt836,rt81,rt20,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt25,rt4,rt4,rt4,rt25,rt4,rt38,rt122,rt53,rt20,rt26],
quote90 11901 110762908448 3783882097 203776630 1256084 0 0 [rt2,rt0,rt0,rt2,rt0,rt9,rt7,(154247583,1715045),rt7,rt3,rt2,rt2,rt0,rt9,rt1,rt3,rt0,(161990345,1626599),rt0,(91112694,2994988),(42093951,6634079),rt1,(211007629,1215238),(136781565,1951558),(148238516,1783686)] [rt595,rt595,rt595,rt595,rt595,rt595,(106114257,2550942),(106114257,2550942),rt3,rt9,(106114257,2550942),rt404,rt404,rt404,(108834570,2486062),rt404,rt404,rt404,(108834570,2486062),rt404,(85395056,3202752),(117607866,2288123),(139467372,1911101),(136781565,1951558),(148238516,1783686)],
quote90 0 126236962785 0 202924386 1260898 0 0 [rt6,rt0,rt1,rt0,rt6,rt2,rt0,(220548937,1161341),rt0,rt1,(185341064,1406573),rt0,rt0,rt2,rt2,rt6,rt0,(193126179,1342075),rt0,(117269941,2294614),(50013030,5561895),rt1,(220901303,1159351),(138069042,1932165),(149119324,1773625)] [rt344,rt344,rt344,rt344,rt344,rt344,(127033127,2107104),(127033127,2107104),rt344,rt344,(127033127,2107104),rt11,rt11,rt11,(129753440,2057426),rt11,rt11,rt11,(129753440,2057426),rt11,(101460313,2674686),(121899685,2205696),(146006683,1812597),(138069042,1932165),(149119324,1773625)],
quote90 11901 104551130611 4833024786 170986586 1525498 0 0 [rt11,rt7,rt7,rt1,rt0,rt1,rt1,rt9,rt2,rt0,rt3,rt0,rt7,rt3,rt7,rt1,rt2,rt7,rt7,(81320598,3368976),(36545374,7662317),rt2,rt0,(135879481,1965147),(147621369,1790736)] [rt596,rt596,rt596,rt596,rt596,rt596,(89603483,3047276),(89603483,3047276),(116729674,2304990),(116729674,2304990),(91457254,2983051),rt405,rt405,rt405,(94177566,2888804),rt405,rt405,rt405,(94177566,2888804),rt405,(74138782,3708108),(115884993,2321213),(137019348,1947977),(135879481,1965147),(147621369,1790736)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt1,rt1,rt6,rt2,rt2,rt1,rt29,rt1,rt0,rt22,rt6,rt54,rt1,rt1,rt6,rt3,rt55,rt1,rt69,rt37,rt836,rt81,rt20,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt25,rt4,rt4,rt4,rt25,rt4,rt38,rt122,rt53,rt20,rt26],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt0,rt0,rt2,rt2,rt0,rt3,rt29,rt1,rt0,rt22,rt0,rt54,rt0,rt2,rt36,rt0,rt55,rt0,rt69,rt37,rt1,rt1,rt20,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt25,rt4,rt4,rt4,rt25,rt4,rt38,rt122,rt53,rt20,rt26]]
private theorem success : checkAll p_31_25_25_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨14595689612281454,33175573335605772,31189000441406308,43860241010620984,26861655145410656,39006467339852576,40285292324086704,46521461364418984⟩,⟨14595687322423690,27600061466263320,26663549743605408,36660244579194256,23672501816939300,33343904748629264,34034503509879468,40698227133318656⟩,⟨14595686964228886,23611476402198480,21383859576143600,29471933007064072,19747392488143152,27692568311982392,25990957536480756,32726542617141352⟩,⟨13089823818550942,21514771952444332,21383850344521916,27590976465926000,19747383256521468,25844843772491116,25990948304859072,31160118250482324⟩,⟨11431623981487808,20890888607075128,20462282931820960,26454865807746664,18998664903811788,25086558157134932,24938939069518488,29925924929558872⟩,⟨7804458570629702,20403057925472968,19333449962062988,25759368056696396,14766104775354854,23783211226503344,23572948526585508,28864383555713512⟩,⟨5087641221081354,16039243193367162,16039438070647612,24228979382483840,11039372209126204,22355547720260880,19876162507763728,26663517140995620⟩,⟨2660697728280089,13409831155901320,14937933788658750,22262719438319412,11039365773397980,19638604040600556,19876156072035504,25033912739712888⟩,⟨23595838980,9738013268865480,12482485033546982,20492140238799760,7795959437741283,17533949110767786,17026813500863314,23288943837997728⟩,⟨22745821052,8543167060193995,12482484183529054,19509359608996212,7795958587723355,16339102902096298,17026812650845386,22520583437411156⟩,⟨22469653438,8543166784026381,12482483907361440,19509359332828600,7795958311555741,16339102625928684,17026812374677772,22520583161243544⟩,⟨16698739468,7318444520492514,7717245905389456,18502004287634372,7638090901874075,15114380362394818,15355320108524062,21733008850996716⟩,⟨10643814648,7318438465567694,6836016812347019,14154444634100066,7274367027752368,14743139267379414,14110373196284742,21579145435911784⟩]
private theorem credit : claim92 p_31_25_25_0_0 mn introIndices startCap (flat92 48544304669126776) qs92 = true := by decide +kernel
private theorem amount : price p_31_25_25_0_0 lg 48544304669126776 ≤ 85416724232512443 := by decide +kernel
theorem cert : Cert p_31_25_25_0_0 vx1 85416724232512443 := approve _ lg mn tickets _ success 48544304669126776 qs92 credit amount
theorem total : totalFee p_31_25_25_0_0 85416724232512443 ≤ 88815057049333203 := by decide +kernel
end p_31_25_25_0_0_v
namespace p_31_25_8_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,0,689315589,0],
vx0,
![0,89713566794,0,0],
![56239748734,0,10355177773,1363705759],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![48789013289,326117195344,5682295703,620844068],
![13668753758714,403633566686,170952712577,51357498],
![31420983934901,7746175675,0,0],
![0,405848968464,0,0],
![26707074473191,171010967016,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx7
  | some i => match i.val with
    | 1 => ![720380497282,55813530657,13372966658,223247452]
    | 3 => ![1292712203953,69030606346,23463908242,185776552]
    | 4 => ![1021894508604,70622233655,17832688640,203506792]
    | 5 => vx7
    | 7 => ![1515229168906,101591303942,15854077508,477363501]
    | 9 => ![1515229168906,101591303942,23178657878,477363501]
    | 10 => vx7
    | 12 => ![2378544151171,108633266461,26126812708,403305257]
    | 13 => vx7
    | 15 => ![2148791503171,109824371596,22337657896,418346177]
    | 16 => ![2570624119352,119319912554,33061864516,390728817]
    | 17 => ![2141380518122,104851268858,20991549576,418832357]
    | 18 => vx7
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt2,rt0,rt0,rt0,rt0,rt173,rt2,rt276,rt174,rt0,rt662,rt2,rt1,rt6,rt0,rt663,rt0,(74292203,3699731),rt633,rt6,rt664,rt206,rt272] [rt17,rt17,rt17,rt17,rt17,rt17,rt60,rt60,rt17,rt17,rt60,rt28,rt28,rt28,rt273,rt28,rt28,rt28,rt273,rt28,rt634,rt206,(139555870,1909768),rt206,rt272],
quote90 11901 69029824458 6461596858 245670603 1019435 170290519 1531785 [rt0,rt3,rt0,rt2,rt0,rt7,rt0,rt2,rt0,rt3,(152417223,1735953),rt2,(175538006,1487790),rt11,rt7,rt0,rt0,(159538646,1654605),rt11,(101938618,2660817),rt705,rt1,rt0,rt495,rt496] [rt76,rt76,rt76,rt76,rt76,rt76,rt265,rt265,rt76,rt76,rt265,rt123,rt123,rt123,rt590,rt123,rt123,rt123,rt590,rt123,rt706,(144458961,1835911),(146467474,1805656),rt495,rt496],
quote90 11901 70621449524 6400360323 234640582 1081741 175522924 1487915 [rt0,rt2,rt0,rt0,rt3,(235998809,1074069),rt0,(142582601,1864175),rt1,rt0,(133305177,2003925),rt0,rt2,rt0,rt1,rt0,rt0,(140041332,1902455),rt6,(86510619,3157241),(36511446,7669357),rt1,(215763027,1188376),(140167606,1900553),(150286710,1760290)] [rt172,rt172,rt172,rt172,rt172,rt172,rt594,rt594,rt172,rt172,rt594,rt89,rt89,rt89,rt835,rt89,rt89,rt89,rt835,rt89,(74069952,3711867),(142003634,1872897),(142610474,1863756),(140167606,1900553),(150286710,1760290)],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt1,rt2,rt2,rt1,rt1,rt3,rt2,rt29,rt7,rt7,rt22,rt3,rt54,rt0,rt3,rt0,rt3,rt55,rt2,rt69,rt37,rt1,rt87,rt21,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt25,rt4,rt4,rt4,rt25,rt4,rt38,rt200,rt126,rt21,rt23],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt0,rt2,rt0,rt1,rt1,rt0,rt1,rt183,rt2,rt106,rt22,rt2,rt54,rt0,rt3,rt0,(181747066,1436349),rt55,rt0,(73694659,3732359),rt37,rt1,(210915539,1215758),rt21,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt25,rt4,rt4,rt4,rt25,rt4,rt38,rt200,(139406484,1912018),rt21,rt23],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt0,rt1,rt0,rt2,rt1,rt230,rt1,rt184,rt36,rt106,rt22,rt1,rt54,rt6,rt0,rt3,rt1,rt55,rt1,rt666,rt37,rt6,(218505778,1172883),rt21,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt25,rt4,rt4,rt4,rt25,rt4,rt38,rt200,(144423320,1836448),rt21,rt23],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt2,rt3,rt1,rt3,rt127,rt0,rt29,rt6,rt0,rt22,rt3,rt54,rt1,rt368,rt2,rt0,rt55,rt0,rt69,rt37,rt6,rt1,rt21,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt25,rt4,rt4,rt4,rt25,rt4,rt38,rt200,rt126,rt21,rt23],
quote90 11901 108632420905 4328442985 239695459 1053187 0 0 [rt2,rt0,rt1,rt6,rt3,rt7,rt0,rt2,rt1,rt3,(167857724,1559575),rt7,rt9,rt67,rt7,rt0,rt0,rt0,rt11,(101839139,2663701),(45476684,6131472),rt1,rt0,(141625168,1878598),(151283879,1748899)] [rt3,rt3,rt3,rt3,rt3,rt3,(115050012,2337822),(115050012,2337822),(146841829,1800017),(146841829,1800017),(115050012,2337822),rt406,rt406,rt406,(117770325,2285003),rt406,rt406,rt406,(117770325,2285003),rt406,(92257530,2955324),(146442604,1806031),(146442604,1806031),(141625168,1878598),(151283879,1748899)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt6,rt1,rt6,rt1,rt2,rt0,rt29,rt6,rt106,rt22,rt1,rt54,rt6,rt0,rt6,rt636,rt55,rt0,rt69,rt37,rt1,rt87,rt21,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt25,rt4,rt4,rt4,rt25,rt4,rt38,rt200,rt126,rt21,rt23],
quote90 11901 109823582171 3828747456 204932567 1249555 0 0 [rt1,rt0,rt0,rt0,rt0,rt2,rt3,(155122563,1705050),rt3,rt3,rt3,rt0,rt0,rt7,rt3,rt3,rt0,(158749533,1663619),rt2,(91457891,2983029),(41269684,6771278),rt2,rt1,(140941197,1888900),(150815951,1754244)] [rt125,rt125,rt125,rt125,rt125,rt125,rt9,rt9,rt9,rt11,rt9,rt407,rt407,rt407,(106657203,2537993),rt407,rt407,rt407,(106657203,2537993),rt407,(83722883,3270971),(143847293,1845125),(143847293,1845125),(140941197,1888900),(150815951,1754244)],
quote90 3671 119319104393 33663919 250671290 991188 0 0 [rt1,rt0,rt1,rt0,rt1,rt3,rt0,(229596220,1110236),rt3,rt2,rt3,rt2,rt1,rt3,rt1,rt1,rt3,rt2,rt1,(120839279,2226062),(48993860,5682921),rt6,(228747442,1115030),rt832,rt833] [rt171,rt171,rt171,rt171,rt171,rt171,rt592,rt592,rt171,rt171,rt592,rt201,rt201,rt201,rt834,rt201,rt201,rt201,rt834,rt201,(99392747,2734639),(148184069,1784308),(151192640,1749941),rt832,rt833],
quote90 11901 104850478713 4820789606 192582951 1346575 0 0 [rt2,rt11,rt7,rt3,rt2,rt2,rt2,rt3,rt2,rt2,rt3,rt1,rt3,rt0,rt2,rt0,rt9,rt3,rt11,(87769924,3110801),(41133984,6793865),rt0,rt1,(140919135,1889233),(150800857,1754417)] [rt7,rt7,rt7,rt7,rt7,rt7,(100920809,2690330),(100920809,2690330),(132200295,2020568),(132200295,2020568),(103578426,2613267),rt408,rt408,rt408,(106298739,2546542),rt408,rt408,rt408,(106298739,2546542),rt408,(83447591,3282202),(142925301,1859013),(142925301,1859013),(140919135,1889233),(150800857,1754417)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt2,rt2,rt6,rt0,rt2,rt1,rt29,rt1,rt106,rt22,rt6,rt54,rt1,rt0,rt1,rt636,rt55,rt1,rt69,rt37,rt1,rt87,rt21,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt25,rt4,rt4,rt4,rt25,rt4,rt38,rt200,rt126,rt21,rt23],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt3,rt2,rt0,rt3,rt1,rt0,rt0,rt29,rt0,rt3,rt22,rt1,rt54,rt0,rt0,rt6,rt0,rt55,rt0,rt69,rt37,rt6,rt1,rt21,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt5,rt5,rt10,rt4,rt4,rt4,rt25,rt4,rt4,rt4,rt25,rt4,rt38,rt200,rt126,rt21,rt23]]
private theorem success : checkAll p_31_25_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17227313937899510,35807197661223828,33820624767024368,46491865336239040,29493279471028712,41638091665470632,42916916649704760,49153085690037040⟩,⟨17227310987952278,30231685131791920,29295173409134004,39291868244722864,26304125482467896,35975528414157868,36666127175408080,43329850798847264⟩,⟨17227310663967902,26243100101937508,24015483275882624,32103556706803096,22379016187882172,30324192011721424,28622581236219752,35358166316880376⟩,⟨15721435392775106,24146383526668500,24015461918746080,30222588040150164,22378994830745628,28476455346715288,28622559879083208,33791729824706480⟩,⟨14063224023636702,23522488649224500,23093882973970332,29086465849896032,21630264945961116,27718158199284308,27570539111667828,32557524971708236⟩,⟨12024879801723780,23034638175980668,21329493820336096,28390948307204100,17397685025862524,26414791477011032,26204528777093180,31495963806221208⟩,⟨7719205880803792,18670807853089592,18671002730370028,26860544042206284,13908901635596548,24911927192943352,22507727167486148,29295081800718060⟩,⟨5718899036840035,16041395652670788,17462839082480586,24894283935088884,13670930270167442,22270168537370040,22507720568804960,27665477236482360⟩,⟨31210067640,10231337446271666,15114046850279110,23123702055531900,8817235204814054,19048541441018080,19658375317595440,25920505654729872⟩,⟨30554859200,8975961792755985,15114046195070670,22140921620537840,8817234549605614,17793165787502396,19658374662387000,25152145448952792⟩,⟨30348906272,8975961586803057,15114045989117742,22140921414584912,8817234343652686,17793165581549468,19658374456434072,25152145242999864⟩,⟨28040545588,7689199905177450,8124208032660622,21133569831943976,8659370396524295,16506403899923860,16783550388639332,24364574395306320⟩,⟨27934459000,7689199799090862,8124207926574034,15813379791205896,8247020654438720,16086536936944586,16371200646553756,24210716929059620⟩]
private theorem credit : claim92 p_31_25_8_0_0 mn introIndices startCap (flat92 51175918135352024) qs92 = true := by decide +kernel
private theorem amount : price p_31_25_8_0_0 lg 51175918135352024 ≤ 88903982699543864 := by decide +kernel
theorem cert : Cert p_31_25_8_0_0 vx1 88903982699543864 := approve _ lg mn tickets _ success 51175918135352024 qs92 credit amount
theorem total : totalFee p_31_25_8_0_0 88903982699543864 ≤ 92302315516364624 := by decide +kernel
end p_31_25_8_0_0_v
namespace p_31_27_24_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx8,
vx0,
![0,0,3321418862,1213378495],
vx0,
![0,83282467629,0,0],
![294650848796,0,8740209302,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![48789013289,566957745487,141293073637,1280747884],
![7801291864929,0,0,0],
![7824418113680,86428761911,29073218783,0],
![28021750766696,651883282194,0,0],
![26838815956501,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx27
  | some i => match i.val with
    | 1 => ![720380592706,55813571758,13372967084,223247959]
    | 3 => ![1301230155706,70031801650,23298805006,151901121]
    | 4 => ![1048627930197,69665670846,17410815427,152906172]
    | 5 => ![1196847644745,92795812314,14868166996,498793462]
    | 7 => vx27
    | 9 => ![1304777504896,94582348863,16680363814,482708699]
    | 10 => vx27
    | 12 => ![1974070202745,109982546010,24964933871,362937599]
    | 13 => vx27
    | 15 => ![1928769295456,102709930015,21177941994,419499459]
    | 16 => ![2272526025745,126183184840,31796697299,250902706]
    | 17 => ![1748423320595,99511470638,19568665840,444373479]
    | 18 => vx27
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt1,rt0,rt2,rt0,rt3,rt2,rt211,rt0,rt2,rt246,rt0,(127536791,2097431),rt0,rt2,rt1,(181486731,1438506),(115912488,2320684),rt1,(73589098,3738124),(30374523,9246919),(207978396,1232349),rt791,rt240,rt241] [rt27,rt27,rt27,rt27,rt27,rt27,rt83,rt83,rt129,rt129,rt83,rt65,rt65,rt65,rt484,rt65,rt65,rt65,rt484,rt65,(61620113,4488131),rt7,rt656,rt240,rt241],
quote90 11901 70030962178 6423078864 202924386 1260898 173585411 1503967 [rt3,rt0,rt1,rt2,rt1,rt3,rt2,rt3,rt0,rt3,rt3,rt67,rt2,rt3,rt67,rt1,rt1,(157730325,1675261),rt3,(100783176,2694321),(41010459,6814426),rt3,(214665376,1194576),(136605411,1954212),(148118003,1785063)] [rt145,rt145,rt145,rt145,rt145,rt145,rt249,rt249,rt641,rt641,rt249,rt108,rt108,rt108,rt67,rt108,rt108,rt108,rt11,rt108,(83196999,3292425),(119116814,2259143),(141884992,1874684),(136605411,1954212),(148118003,1785063)],
quote90 11901 69664889316 6437163232 229089618 1113097 172384249 1513918 [rt0,rt0,rt0,rt1,rt0,rt1,rt0,(130807314,2041551),rt2,rt0,(115993024,2319138),rt1,rt3,rt1,rt1,rt0,rt2,(139544420,1909941),rt1,(84651697,3233079),(36385061,7696129),(215194848,1191585),(208563833,1229042),(135853417,1965539),(147603538,1790940)] [rt131,rt131,rt131,rt131,rt131,rt131,rt250,rt250,rt485,rt485,rt250,rt109,rt109,rt109,rt486,rt109,rt109,rt109,rt486,rt109,(73813558,3725867),(117938959,2281765),(137852122,1935432),(135853417,1965539),(147603538,1790940)],
quote90 11901 92795023979 5425567858 136405131 1957229 0 0 [rt0,rt2,rt3,rt0,rt0,rt9,rt7,(103251101,2622759),rt7,rt67,(92393747,2950605),rt7,(127049291,2106794),rt9,rt0,rt0,rt3,(115469420,2329194),rt1,(73780205,3727688),(30261833,9281081),rt1,(204451817,1252270),(134857907,1980535),(146922476,1798802)] [rt132,rt132,rt132,rt132,rt132,rt132,rt251,rt251,rt11,rt642,rt251,rt110,rt110,rt110,rt487,rt110,rt110,rt110,rt487,rt110,(61391502,4506210),(115098384,2336668),(135134249,1976373),(134857907,1980535),(146922476,1798802)],
quote90 11901 92503130820 5323931673 131413989 2032412 0 0 [rt2,rt3,rt2,rt6,rt1,rt59,rt52,rt35,rt1,rt56,rt49,rt0,rt54,rt1,rt0,rt2,rt0,rt55,rt0,rt69,rt37,(207130760,1237137),rt81,rt20,rt26] [rt8,rt8,rt8,rt8,rt8,rt8,rt13,rt13,rt24,rt24,rt13,rt4,rt4,rt4,rt25,rt4,rt4,rt4,rt25,rt4,rt38,rt659,rt53,rt20,rt26],
quote90 11901 94581519503 5327192808 153030786 1728944 0 0 [rt0,rt2,rt0,rt0,rt0,rt0,rt2,(115835798,2322157),rt6,rt2,(100010538,2716725),rt1,(135598873,1969374),rt6,rt3,rt2,(194202610,1333157),(123239753,2179959),rt1,(78745126,3485083),(32238137,8704744),(210215913,1219710),(206329741,1241662),(135179214,1975695),(147142292,1796209)] [rt133,rt133,rt133,rt133,rt133,rt133,rt252,rt252,rt488,rt488,rt252,rt111,rt111,rt111,rt489,rt111,rt111,rt111,rt489,rt111,(65400786,4220683),(115653427,2325660),(136375480,1957675),(135179214,1975695),(147142292,1796209)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt1,rt2,rt0,rt213,rt3,rt2,rt35,rt1,rt7,rt49,rt0,rt54,rt6,rt368,rt2,rt0,rt55,rt0,rt69,rt37,rt1,rt1,rt20,rt26] [rt8,rt8,rt8,rt8,rt8,rt8,rt13,rt13,rt24,rt24,rt13,rt4,rt4,rt4,rt25,rt4,rt4,rt4,rt25,rt4,rt38,rt659,rt53,rt20,rt26],
quote90 11901 109981752085 4269268815 202924386 1260898 0 0 [rt0,rt3,rt1,rt0,rt0,rt7,rt0,rt0,rt3,rt67,(147243624,1795051),rt9,rt7,rt11,rt11,rt1,rt3,rt0,rt2,(101442580,2675200),(44493554,6270679),rt0,rt1,(137171690,1945682),(148505414,1780638)] [rt660,rt660,rt3,rt660,rt660,rt660,(100921067,2690322),(100921067,2690322),rt2,rt2,(100921067,2690322),rt409,rt409,rt409,rt7,rt409,rt409,rt409,rt7,rt409,(90263076,3024424),(119924771,2243625),(142049843,1872201),(137171690,1945682),(148505414,1780638)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt2,rt1,rt1,rt1,rt1,rt59,rt52,rt35,rt1,rt56,rt49,rt6,rt54,rt6,rt1,rt1,rt2,rt55,rt0,rt69,rt37,rt1,rt81,rt20,rt26] [rt8,rt8,rt8,rt8,rt8,rt8,rt13,rt13,rt24,rt24,rt13,rt4,rt4,rt4,rt25,rt4,rt4,rt4,rt25,rt4,rt38,rt659,rt53,rt20,rt26],
quote90 11901 102709085939 4168559547 194292974 1332408 0 0 [rt1,rt3,rt6,rt2,rt0,rt0,rt9,(147068982,1797046),rt11,rt3,(144046661,1842122),rt3,rt0,rt2,rt1,rt2,rt1,(168163573,1556082),rt0,(91067259,2996562),(43664048,6391397),rt0,(210990444,1215335),(137036830,1947713),(148413151,1781691)] [rt3,rt3,rt3,rt3,rt3,rt3,(98729863,2753861),(98729863,2753861),rt2,rt7,(98729863,2753861),rt187,rt187,rt187,(112982105,2387142),rt187,rt187,rt187,(112982105,2387142),rt187,(88580276,3082725),(117907655,2282366),(139456013,1911272),(137036830,1947713),(148413151,1781691)],
quote90 0 126182338982 0 250671290 991188 0 0 [rt1,rt0,rt1,rt1,rt36,rt0,rt0,(220810338,1159865),rt2,rt0,(168306134,1554453),rt0,rt2,rt3,rt0,rt6,rt1,rt0,rt0,(120159739,2239113),(49958576,5568362),rt1,(221994336,1153177),(138060189,1932298),(149113267,1773694)] [rt0,rt0,rt0,rt0,rt0,rt0,(115357352,2331346),(115357352,2331346),(178885232,1460059),(178885232,1460059),(115357352,2331346),rt410,rt410,rt410,(129609594,2059592),rt410,rt410,rt410,(129609594,2059592),rt410,(101349843,2677889),(124418098,2157328),(146729133,1801715),(138060189,1932298),(149113267,1773694)],
quote90 11901 99510662285 5039042581 179528974 1454725 0 0 [rt2,rt9,rt7,rt1,rt0,rt1,rt1,rt7,rt2,rt0,(131319357,2033838),rt1,rt7,rt1,rt11,rt0,rt9,rt7,rt11,(86658284,3151217),(40361736,6925347),rt1,rt1,(136499942,1955801),(148045848,1785887)] [rt597,rt597,rt597,rt597,rt597,rt597,(90006544,3033311),(90006544,3033311),(139573604,1909501),(139573604,1909501),(90006544,3033311),rt411,rt411,rt411,(104258785,2595196),rt411,rt411,rt411,(104258785,2595196),rt411,(81880949,3346116),(117020554,2299403),(138353769,1927876),(136499942,1955801),(148045848,1785887)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt2,rt2,rt6,rt0,rt59,rt52,rt35,rt6,rt56,rt49,(283717815,875036),rt54,rt6,rt368,rt1,rt0,rt55,rt1,rt69,rt37,rt1,rt1,rt20,rt26] [rt8,rt8,rt8,rt8,rt8,rt8,rt13,rt13,rt24,rt24,rt13,rt4,rt4,rt4,rt25,rt4,rt4,rt4,rt25,rt4,rt38,rt659,rt53,rt20,rt26],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt1,rt1,rt1,rt0,rt3,rt0,rt35,rt0,rt56,rt49,rt0,rt54,rt2,rt0,rt6,rt636,rt55,rt2,rt69,rt37,(207130760,1237137),rt81,rt20,rt26] [rt8,rt8,rt8,rt8,rt8,rt8,rt13,rt13,rt24,rt24,rt13,rt4,rt4,rt4,rt25,rt4,rt4,rt4,rt25,rt4,rt38,rt659,rt53,rt20,rt26]]
private theorem success : checkAll p_31_27_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨13707771949346226,32287655672670544,30301082778471084,42972323347685760,25973737482475428,38118549676917344,39397374661151480,45633543701483760⟩,⟨13707764751461910,26712138895301540,25775627172643624,35772322008232472,22784579245977516,32455982177667488,33146580938917692,39810304562356880⟩,⟨13707764502554594,23005428676653716,20495937114469308,28584010545389780,18859470026468856,26804645850308108,25103035074806452,31838620155467060⟩,⟨13707763726679506,20843180418429992,20495936338594220,26703062459998300,18859469250593768,24956929766563428,25103034298931364,30272204244554624⟩,⟨13322353199792874,20333507639173548,19741694778853236,25601230759954664,18463960814149228,24222261780221688,24075903982709968,29040467546939160⟩,⟨8694149190784601,20333507108477672,18939276550774812,24942764839161148,15155864573074190,23723703026314512,22805803632204360,27990059698449432⟩,⟨6769099430384357,17413301948151884,16012093251332400,23625830005234944,11833904561222540,22483709586250240,19535865186058868,26031033868407184⟩,⟨4383495897871340,14857699806822202,14953893545999860,21797822208143244,11833903490592288,19926762320799816,19535864115428616,24471586703879784⟩,⟨8806593912,9709293224151704,12839813508532856,20409797220037736,7449367906552378,17158652324110170,17003998795295590,22956308992617728⟩,⟨5874440412,8517967050580069,12839810576379356,19480961930644376,7449364974398878,15967326150538538,17003995863142090,22225961250976856⟩,⟨5689946574,8517966866086231,12839810391885518,19480961746150536,7449364789905040,15967325966044700,17003995678648252,22225961066483016⟩,⟨3729775120,7296858583461190,6945470772617684,18528906619808224,7301967508078467,14746217683419658,14247434550921032,21477355676587000⟩,⟨3627361432,7296858481047502,6945470670203996,14242325523890068,6954254844793191,14391486195293660,13899721887635756,21336953238136228⟩]
private theorem credit : claim92 p_31_27_24_0_0 mn introIndices startCap (flat92 47656388491944352) qs92 = true := by decide +kernel
private theorem amount : price p_31_27_24_0_0 lg 47656388491944352 ≤ 83281962177770031 := by decide +kernel
theorem cert : Cert p_31_27_24_0_0 vx1 83281962177770031 := approve _ lg mn tickets _ success 47656388491944352 qs92 credit amount
theorem total : totalFee p_31_27_24_0_0 83281962177770031 ≤ 86680294994590791 := by decide +kernel
end p_31_27_24_0_0_v
namespace p_31_27_3_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![192097386656,75068293107,0,653851517],
vx0,
![0,110369732893,6947944147,938653176],
vx0,
![0,0,6343056575,0],
![1124139172281,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,588549269790,141489175749,1260744009],
![10589353915580,0,0,0],
![35403129818286,105331530410,41215660761,0],
![0,554867647446,0,0],
vx9] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![895082024936,80409194144,13186268006,560137201]
  | some i => match i.val with
    | 1 => ![720380381305,55813587536,13372966966,223247959]
    | 3 => ![1395622233097,71249776754,21469213696,148557011]
    | 4 => ![1058041809838,69217400981,17262257507,154136958]
    | 5 => ![1111367605847,88022440244,16962055766,486753221]
    | 7 => ![984258426936,84697351258,15378008326,517175241]
    | 9 => ![1234870291907,93982718352,20522781146,444569441]
    | 10 => ![834646798936,80345745725,13094769806,562986998]
    | 12 => ![1784234103829,105623811315,25347380346,325706461]
    | 13 => ![860211695936,80345745725,13094769806,562986998]
    | 15 => ![1632052086913,95550652657,23450873926,417871881]
    | 16 => ![2901331894667,136352009475,39268750973,206788018]
    | 17 => ![1209289737677,84907535204,16342244251,515253881]
    | 18 => ![898114440936,80345745725,13094769806,562986998]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt1,rt1,rt0,rt0,rt231,rt3,rt236,rt0,(113389767,2377419),(69858339,3941847),rt0,(167461330,1564103),rt3,rt2,rt36,(180161907,1449482),(152198116,1738456),rt1,(73051910,3767457),(38710023,7227320),rt6,(216962404,1181601),rt15,rt14] [rt30,rt30,rt30,rt30,rt30,rt30,rt39,rt39,rt802,rt802,rt39,rt345,rt345,rt345,(102255578,2651626),rt345,rt345,rt345,(102255578,2651626),rt345,rt345,rt7,(143403214,1851814),rt15,rt14],
quote90 11901 71248945550 6376217902 250671290 991188 177581870 1470857 [rt0,rt1,rt3,rt2,rt3,rt9,rt2,rt2,rt0,rt9,(117511249,2289979),rt3,rt1,rt3,rt3,rt1,rt0,rt2,rt7,(95233408,2855247),(51074371,5445893),rt3,rt0,(145222699,1824407),(153481683,1723793)] [rt598,rt598,rt598,rt598,rt598,rt598,(80542439,3400722),(80542439,3400722),(168740818,1549488),(168740818,1549488),(80542439,3400722),rt346,rt346,rt346,rt7,rt346,rt346,rt346,rt9,rt346,rt346,(120210177,2238144),(148948588,1775575),(145222699,1824407),(153481683,1723793)],
quote90 11901 69216618786 6454410092 227134910 1124139 170913380 1526104 [rt0,rt0,rt0,rt2,rt2,(177470568,1471779),rt2,(119876729,2244548),rt2,rt2,(93687655,2905777),rt1,rt2,rt2,rt3,rt0,rt1,rt2,(302507446,808995),(83707500,3271599),(44892939,6214128),rt0,(220992757,1158834),(144217727,1839545),(152794146,1731647)] [rt599,rt599,rt599,rt599,rt599,rt599,(64213702,4304279),(64213702,4304279),rt3,(134531220,1985456),(64213702,4304279),rt347,rt347,rt347,(118588238,2269295),rt347,rt347,rt347,(118588238,2269295),rt347,rt347,(117837207,2283719),(146067111,1811687),(144217727,1839545),(152794146,1731647)],
quote90 11901 88021581539 5615183140 149176844 1772968 0 0 [rt2,rt1,rt1,rt2,rt3,rt2,rt7,(117791994,2284587),rt11,rt67,(91987640,2964675),rt7,(192300700,1348914),rt2,rt3,rt2,rt0,rt0,rt1,(82885030,3305153),(44451842,6276585),rt0,rt3,(144146014,1840625),(152745085,1732208)] [rt600,rt600,rt600,rt600,rt600,rt600,(63048508,4386333),(63048508,4386333),(132090076,2022228),rt3,(63048508,4386333),rt348,rt348,rt348,rt7,rt348,rt348,rt348,rt7,rt348,rt348,(117631589,2287668),(145861494,1814784),(144146014,1840625),(152745085,1732208)],
quote90 11901 84696554729 5643130677 132115193 2021850 0 0 [rt1,rt1,rt3,(269789549,923991),rt1,(153838417,1719718),rt1,(106791664,2534786),rt2,(134748634,1982181),(83017330,3299755),rt1,(182231840,1432333),rt1,rt0,rt1,rt0,(165622372,1585110),rt1,(78545174,3494571),(42124344,6629020),rt6,rt1,(143767611,1846325),(152486207,1735165)] [rt601,rt601,rt601,rt601,rt601,rt601,(56900240,4874909),(56900240,4874909),(119209118,2257370),(119209118,2257370),(56900240,4874909),rt349,rt349,rt349,(111274777,2427862),rt349,rt349,rt349,(111274777,2427862),rt349,rt349,(116546625,2308505),(144776530,1831128),(143767611,1846325),(152486207,1735165)],
quote90 11901 93981934159 5351175738 165754379 1583602 0 0 [rt1,rt0,rt3,rt2,rt0,rt0,rt3,(142519252,1865130),rt6,(163455614,1609861),(100703423,2696634),rt1,(202083862,1267862),rt6,rt1,rt0,(228471461,1116589),rt0,rt6,(92640441,2942058),(46713298,5966782),rt6,rt0,(144513680,1835087),(152996618,1729334)] [rt202,rt202,rt202,rt202,rt202,rt202,(69022323,3993899),(69022323,3993899),(144605544,1833703),rt3,(69022323,3993899),rt350,rt350,rt350,(123396859,2176941),rt350,rt350,rt350,(123396859,2176941),rt350,rt350,(119135982,2258775),(148300347,1782980),(144513680,1835087),(152996618,1729334)],
quote90 11901 80344931026 6026267517 112033097 2409776 0 0 [rt3,rt0,rt1,rt1,rt0,rt290,rt0,rt88,(225163150,1135277),(117610992,2288063),(72458995,3799832),rt0,(170380476,1530758),rt1,rt1,rt0,rt2,(154851197,1708149),rt0,rt105,(39384807,7100833),rt1,rt86,rt15,rt803] [rt12,rt12,rt12,rt12,rt12,rt12,rt577,rt577,rt804,rt804,rt577,rt4,rt4,rt4,(104038073,2600460),rt4,rt4,rt4,(104038073,2600460),rt4,(59301988,4671454),rt244,rt41,rt15,rt803],
quote90 11901 105622965676 4460420974 232544698 1093580 0 0 [rt2,rt1,rt2,rt0,rt3,rt9,rt0,(176023412,1483769),rt2,rt2,(139472934,1911017),rt2,rt7,rt9,rt7,rt0,rt1,rt0,rt11,(105858521,2557041),(56772698,4886164),rt1,rt0,(146149129,1810452),(154115485,1716553)] [rt602,rt602,rt602,rt602,rt602,rt602,(95595021,2844762),(95595021,2844762),rt0,rt0,(95595021,2844762),rt351,rt351,rt351,rt3,rt351,rt351,rt351,(149969558,1763913),rt351,rt351,(123374962,2177362),(151604867,1745232),(146149129,1810452),(154115485,1716553)],
quote90 11901 80344931026 6026267517 115464628 2329286 0 0 [rt0,rt381,rt0,rt298,rt153,rt237,rt154,rt88,(230769489,1103608),(120539389,2231821),(74263152,3701317),rt1,rt2,rt36,rt2,rt6,rt0,rt3,rt0,rt105,(39852926,7016745),rt6,rt86,rt15,rt805] [rt12,rt12,rt12,rt12,rt12,rt12,rt579,rt579,rt806,rt806,rt579,rt4,rt4,rt4,(105274646,2570967),rt4,rt4,rt4,(105274646,2570967),rt4,(60006838,4615712),rt244,rt41,rt15,rt805],
quote90 11901 95549828326 4510509592 202924386 1260898 0 0 [rt0,rt2,rt2,rt2,rt2,rt1,rt67,(162853231,1616742),rt2,rt3,(128733201,2074453),rt0,rt1,rt3,rt1,rt2,rt2,rt2,rt2,(100662614,2697817),(53986094,5145186),rt0,rt1,(145696085,1817276),(153805542,1720094)] [rt3,rt3,rt3,rt3,rt3,rt3,(88233987,3094723),(88233987,3094723),(184855032,1410600),(184855032,1410600),(88233987,3094723),rt352,rt352,rt352,(142608524,1863785),rt352,rt352,rt352,rt3,rt352,rt352,(120088074,2240489),(150305890,1760071),(145696085,1817276),(153805542,1720094)],
quote90 0 136351130960 0 250671290 991188 0 0 [rt6,rt1,rt6,rt0,rt36,rt2,rt2,(272699601,913763),rt0,rt0,rt3,rt2,rt0,rt0,rt1,rt1,rt0,rt0,rt0,(143999264,1842836),(77227867,3557076),rt1,rt1,(149474716,1769565),(156390633,1690564)] [rt837,rt837,rt837,rt837,rt1,rt1,(149628960,1767803),(149628960,1767803),rt6,rt6,rt3,rt353,rt353,rt353,rt1,rt353,rt353,rt353,rt0,rt353,rt353,(132847894,2010813),(161140052,1636312),(149474716,1769565),(156390633,1690564)],
quote90 11901 84906661600 5635948232 149928773 1764378 0 0 [rt0,rt3,rt3,rt1,rt1,rt2,rt1,(113487746,2375082),rt0,(160525435,1643332),(98898168,2748980),rt0,rt7,rt1,rt3,rt1,rt3,rt7,rt7,(81186916,3374430),(46244894,6027638),rt1,(220039376,1164220),(144437527,1836234),(152944519,1729929)] [rt603,rt603,rt603,rt603,rt603,rt603,(67784997,4070937),(67784997,4070937),(142013280,1872751),(142013280,1872751),(67784997,4070937),rt91,rt91,rt91,(122159534,2200705),rt91,rt91,rt91,(122159534,2200705),rt91,(69631271,3955985),(116615183,2307189),(145436965,1821179),(144437527,1836234),(152944519,1729929)],
quote90 11901 80344931026 6026267517 120135427 2239580 0 0 [rt1,rt0,rt2,rt1,rt0,(140374233,1897441),rt154,rt88,(239081519,1056655),(124881068,2148436),(76938018,3570829),rt1,rt0,rt6,rt248,rt36,rt0,(159420511,1655954),rt1,rt105,(40546965,6892074),rt6,rt1,rt15,(152310761,1737169)] [rt12,rt12,rt12,rt12,rt12,rt12,(52733468,5267833),(52733468,5267833),(110479502,2446830),(110479502,2446830),(52733468,5267833),rt4,rt4,rt4,(107108004,2527241),rt4,rt4,rt4,(107108004,2527241),rt4,(61051857,4533070),rt244,rt41,rt15,(152310761,1737169)],
quote90 11901 80408404319 6023825439 120145218 2239392 0 0 [rt1,rt1,rt6,rt1,rt2,(139900262,1904580),rt2,(91571246,2979101),rt3,(124533707,2155107),(76724012,3580984),rt1,(175167809,1490857),rt0,rt0,rt36,(178900429,1459933),(159202190,1658448),rt2,(72540406,3795387),(40491438,6902049),rt1,(216768934,1182694),(143275183,1853743),(152304585,1737239)] [rt43,rt43,rt43,rt43,rt43,rt43,(52586788,5282431),(52586788,5282431),(110172199,2454159),(110172199,2454159),(52586788,5282431),rt412,rt412,rt412,(106961324,2530739),rt412,rt412,rt412,(106961324,2530739),rt412,(60968249,4539682),(115045433,2337931),(143275338,1853741),(143275183,1853743),(152304585,1737239)]]
private theorem success : checkAll p_31_27_3_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨8353952222602772,26933835945927092,24947263051727624,37618503620942304,20619917755731972,32764729950173892,34043554934408024,40279723974740304⟩,⟨8353945086903556,21358319230743188,20421807508085268,30418502343674124,17430759581419164,27102162513109132,27792761274359344,34456484897798524⟩,⟨8353944842991464,17651609017090582,15142117454906178,23230190885826648,13505650366905728,21450826190744972,19749215415243332,26484800495903928⟩,⟨8353944378737224,15489361070487710,15142116990651938,21349243112056020,13505649902651488,19603110418621140,19749214950989092,24918384896612336⟩,⟨8353943541385392,14979687612296558,14387874751976248,20247410733077684,13137670099305780,18868441753344696,18722083955832988,23686647520062180⟩,⟨5652906198860680,14979684440880898,13633630179236730,19588942171564384,11285367314935414,18369880358717736,17461157401952102,22636237030852672⟩,⟨4199277689309485,13182215939344404,11353418458018188,18272006521686576,9744543589489426,17533906872917288,14674706344526104,20677210384858812⟩,⟨25582450336,11025467877321596,9812235825897952,16610894984595572,9028000949211184,15663728091921350,14674701032511686,19236044429128144⟩,⟨20624917706,8485574054591869,5692648818042719,12952976273688844,6818649446062617,13847622998195592,12450054666272196,17939312435203000⟩,⟨17395088890,7444398624803033,5692645588213903,12062135319240872,6818646216233801,12833520205662432,12450051436443380,17265780644769178⟩,⟨13767054840,7444394996768983,5692641960179853,12062131691206822,5649085894403418,12833516577628382,12450047808409330,17265777016735128⟩,⟨7640487918,6377187365243041,5692635833612931,11149016896905264,5649079767836496,11803574583885852,11341707960961510,16575404115548074⟩,⟨3789784998,6377183514540121,4771833321447220,11149013046202344,5038766192744652,11545171341818990,9810595724406874,16317000873481208⟩]
private theorem credit : claim92 p_31_27_3_0_0 mn introIndices startCap (flat92 42302568694012048) qs92 = true := by decide +kernel
private theorem amount : price p_31_27_3_0_0 lg 42302568694012048 ≤ 79695416005808972 := by decide +kernel
theorem cert : Cert p_31_27_3_0_0 vx1 79695416005808972 := approve _ lg mn tickets _ success 42302568694012048 qs92 credit amount
theorem total : totalFee p_31_27_3_0_0 79695416005808972 ≤ 83093748822629732 := by decide +kernel
end p_31_27_3_0_0_v
namespace p_31_31_0_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx45,
vx0,
![0,0,1217492277,0],
vx0,
![0,0,0,1547737406],
![743719868671,156810876066,8238147024,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,197828056990,222863584,0],
![10756664269645,380358769717,143676227075,1038838660],
![35441685375678,102246665345,41411744063,0],
![0,570315145578,0,0],
vx9] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx28
  | some i => match i.val with
    | 1 => ![720380592706,55813587534,13372966715,223247959]
    | 3 => ![1385420452706,71118142020,21666955945,148918389]
    | 4 => ![1046538764297,69765154771,17443783704,152633068]
    | 5 => ![1200642223546,92830003614,14775211695,497176258]
    | 7 => vx28
    | 9 => ![1313785939276,94153643679,16185217533,484254839]
    | 10 => vx28
    | 12 => ![2009013491716,111108860185,24849206429,329121079]
    | 13 => vx28
    | 15 => ![1781857713316,104432423064,21919054475,390207479]
    | 16 => ![2374663354745,123513591599,29405967254,240493462]
    | 17 => ![1680756333557,98159572294,20535574080,447602999]
    | 18 => vx28
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt2,rt1,rt1,rt0,rt283,rt2,rt211,rt6,(137800872,1936204),(84897785,3223039),rt6,rt3,rt1,rt0,rt1,(163878698,1605028),(140152734,1900777),rt1,(66449403,4154094),(35646404,7860247),rt6,(217165599,1180453),rt559,rt560] [rt27,rt27,rt27,rt27,rt27,rt27,rt266,rt266,rt27,rt27,rt266,rt124,rt124,rt124,rt604,rt124,rt124,rt124,rt604,rt124,(53673048,5175837),rt7,(143537517,1849791),rt559,rt560],
quote90 11901 71117306225 6381282623 202924386 1260898 177149934 1474435 [rt2,rt2,rt1,rt2,rt1,rt3,rt0,rt3,rt1,rt2,(131830733,2026135),rt3,rt1,rt3,rt7,rt1,rt0,rt0,rt2,(89172660,3062202),(47823945,5822486),rt0,rt0,(145307108,1823135),(153539430,1723134)] [rt68,rt68,rt68,rt68,rt68,rt68,rt267,rt267,rt68,rt68,rt267,rt99,rt99,rt99,rt9,rt99,rt99,rt99,rt7,rt99,rt99,(120167223,2238969),(149218332,1772494),(145307108,1823135),(153539430,1723134)],
quote90 11901 69764371223 6433335743 229523414 1110647 172710670 1511214 [rt0,rt0,rt0,rt3,rt0,rt681,rt0,rt637,rt0,rt0,(107915313,2507986),rt2,rt0,rt2,rt2,rt2,(191384219,1356507),(163634259,1607820),rt1,(77602326,3539308),(41618688,6713186),rt6,rt1,(144298262,1838332),(152849243,1731018)] [rt61,rt61,rt61,rt61,rt61,rt61,rt268,rt268,rt61,rt61,rt268,rt100,rt100,rt100,rt605,rt100,rt100,rt100,rt605,rt100,rt100,(117961540,2281331),(146325748,1807791),(144298262,1838332),(152849243,1731018)],
quote90 11901 92829209769 5424209897 135552330 1970075 0 0 [rt1,rt3,rt2,rt3,rt2,rt2,rt11,rt638,rt9,rt11,(84731275,3229832),rt2,rt2,rt3,rt1,rt0,rt2,rt3,rt3,(66385837,4158051),(35603201,7869846),rt0,rt2,(143320268,1853064),(152180164,1738661)] [rt62,rt62,rt62,rt62,rt62,rt62,rt269,rt269,rt62,rt62,rt269,rt101,rt101,rt101,rt838,rt101,rt101,rt101,rt11,rt101,rt101,(115151918,2335391),(143521626,1850031),(143320268,1853064),(152180164,1738661)],
quote90 11901 92503130820 5323931673 131413989 2032412 0 0 [rt0,rt2,rt2,rt6,rt1,rt59,rt52,rt35,rt0,rt227,rt179,rt3,rt205,rt3,rt0,rt2,rt270,rt203,rt0,rt180,rt181,rt1,rt86,rt15,rt14] [rt8,rt8,rt8,rt8,rt8,rt8,rt50,rt50,rt8,rt8,rt50,rt18,rt18,rt18,rt78,rt18,rt18,rt18,rt78,rt18,rt18,rt661,rt41,rt15,rt14],
quote90 11901 94152827535 5344340141 148488164 1780835 0 0 [rt0,rt3,rt1,rt2,rt1,rt2,rt2,rt639,rt2,(150490926,1757957),(92716004,2939440),rt1,rt2,rt0,rt3,rt0,(173248998,1506754),rt2,(253869811,979946),(70248867,3920516),(37674973,7427928),rt0,(218602702,1172335),(143657096,1847990),(152410599,1736028)] [rt63,rt63,rt63,rt63,rt63,rt63,rt271,rt271,rt63,rt63,rt271,rt102,rt102,rt102,rt606,rt102,rt102,rt102,rt606,rt102,rt102,(115598273,2326719),(144487383,1835483),(143657096,1847990),(152410599,1736028)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt0,rt3,rt3,rt1,rt59,rt0,rt35,rt6,rt227,rt179,rt0,rt3,rt6,rt413,rt2,rt270,rt203,rt1,rt180,rt181,rt6,rt86,rt15,rt14] [rt8,rt8,rt8,rt8,rt8,rt8,rt50,rt50,rt8,rt8,rt50,rt18,rt18,rt18,rt78,rt18,rt18,rt18,rt78,rt18,rt18,rt661,rt41,rt15,rt14],
quote90 11901 111108018593 4219877023 202924386 1260898 0 0 [rt0,rt0,rt1,rt1,rt1,rt2,rt1,rt0,rt2,rt11,(141779349,1876275),rt3,rt9,rt7,rt3,rt0,rt3,(198180939,1300197),rt7,(93985823,2895447),(50405281,5518207),rt0,rt0,(145726780,1816814),(153826541,1719854)] [rt414,rt414,rt414,rt414,rt414,rt414,(118010654,2280388),(118010654,2280388),rt414,rt2,(118010654,2280388),rt354,rt354,rt354,rt9,rt354,rt354,rt354,rt3,rt354,rt354,(121130791,2220463),(150421622,1758749),(145726780,1816814),(153826541,1719854)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt2,rt6,rt3,rt6,rt1,rt59,rt52,rt35,rt1,rt227,rt179,rt6,rt205,rt6,rt0,rt1,rt2,rt3,rt0,rt180,rt181,rt6,rt1,rt15,rt14] [rt8,rt8,rt8,rt8,rt8,rt8,rt50,rt50,rt8,rt8,rt50,rt18,rt18,rt18,rt78,rt18,rt18,rt18,rt78,rt18,rt18,rt661,rt41,rt15,rt14],
quote90 11901 104431610153 4086286040 201092173 1276078 0 0 [rt1,rt2,rt2,rt1,rt2,rt2,rt2,(152215597,1738256),rt9,rt3,(125748598,2131774),rt0,rt0,rt9,rt0,rt7,rt2,rt2,rt1,(85958009,3179786),(46245834,6027516),rt3,rt1,(145050540,1827000),(153363902,1725139)] [rt607,rt607,rt607,rt607,rt607,rt607,(104667389,2585450),(104667389,2585450),rt7,rt3,(104667389,2585450),rt415,rt415,rt415,(148353942,1782368),rt415,rt415,rt415,(148353942,1782368),rt415,(69632685,3955897),(118952264,2262303),(148414669,1781674),(145050540,1827000),(153363902,1725139)],
quote90 0 123512746703 0 250671290 991188 0 0 [rt6,rt0,rt6,rt2,rt36,rt0,rt2,(204208048,1253647),rt36,rt2,(167583853,1562704),rt36,rt3,rt1,rt0,rt2,rt7,rt0,rt0,(106470099,2542455),(57100693,4857220),rt6,rt1,(146815315,1800417),(154571246,1711347)] [rt64,rt64,rt64,rt64,rt64,rt64,rt355,rt355,rt64,rt64,rt3,rt103,rt103,rt103,rt0,rt103,rt103,rt103,(183175697,1424513),rt103,rt103,(125178483,2142724),(153542691,1723097),(146815315,1800417),(154571246,1711347)],
quote90 11901 98158711373 5094300531 188399689 1381233 0 0 [rt7,rt9,rt3,rt0,rt0,rt1,rt3,rt7,rt3,(192526497,1347043),(118613713,2268805),rt0,rt7,rt0,rt7,rt3,rt67,rt7,rt9,(82167651,3334419),(44394568,6284695),rt3,(223110844,1146870),(144749562,1831534),rt14] [rt7,rt7,rt7,rt7,rt7,rt7,(98728636,2753896),(98728636,2753896),(126069330,2125615),(126069330,2125615),(98728636,2753896),rt416,rt416,rt416,(142415189,1866697),rt416,rt416,rt416,(142415189,1866697),rt416,(66845221,4129449),(116905402,2301615),(147467079,1792498),(144749562,1831534),rt14],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt0,rt1,rt6,rt213,rt2,rt52,rt35,rt1,rt227,rt179,rt1,rt205,rt1,rt413,rt2,rt270,rt203,rt1,rt180,rt181,(273092535,912382),rt1,rt15,rt14] [rt8,rt8,rt8,rt8,rt8,rt8,rt50,rt50,rt8,rt8,rt50,rt18,rt18,rt18,rt78,rt18,rt18,rt18,rt78,rt18,rt18,rt661,rt41,rt15,rt14],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt0,rt1,rt3,rt3,rt59,rt52,rt35,rt0,rt227,rt179,rt6,rt205,rt1,rt1,rt3,rt270,rt203,rt3,rt180,rt181,rt6,rt86,rt15,rt14] [rt8,rt8,rt8,rt8,rt8,rt8,rt50,rt50,rt8,rt8,rt50,rt18,rt18,rt18,rt78,rt18,rt18,rt18,rt78,rt18,rt18,rt661,rt41,rt15,rt14]]
private theorem success : checkAll p_31_31_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨13707774215926306,32287657939250628,30301085045051168,42972325614265840,25973739749055512,38118551943497432,39397376927731560,45633545968063840⟩,⟨13707765761332194,26712139905171828,25775628182513912,35772323018102760,22784580255847804,32455983187537768,33146581948787984,39810305572227168⟩,⟨13707765589368306,23005429763467428,20495938201283020,28584011632203492,18859471113282568,26804646937121824,25103036161620156,31838621242280772⟩,⟨13707765340891750,20843182032642236,20495937952806464,26703064074210548,18859470864806012,24956931380775672,25103035913143600,30272205858766864⟩,⟨13322354738920414,20333509178301084,19741696317980776,25601232299082208,18463962353276768,24222263319349228,24075905521837504,29040469086066692⟩,⟨8694150810775047,20333508728468124,18939278170765268,24942766459151608,15155866193064654,23723704646304968,22805805252194816,27990061318439888⟩,⟨4261087487434123,18205717253610496,16012098285028830,23625835038931380,11833909594918942,22483714619946780,19535870219755300,26031038902103612⟩,⟨4261082162701303,14857700586415750,14984497954284698,21797822987737108,11833904270186122,19926763100393756,19535864895022480,24471587483473652⟩,⟨9523969212,9856636537052994,12839814225908162,20409797937412980,7338635691707228,17195262704791004,17003999512670896,22956309709993040⟩,⟨8201625700,8647233127214539,12839812903564650,19480964257829612,7338634369363716,15985859294952552,17003998190327384,22225963578162144⟩,⟨7995401320,8647232920990159,12839812697340270,19480964051605232,7338634163139336,15985859088728172,17003997984103004,22225963371937764⟩,⟨2851321368,7296857705007438,6945469894163932,18528905741354472,7301966629624715,14746216804965906,14247433672467280,21477354798133248⟩,⟨2745163260,7296857598849330,6945469788005824,14242324641691896,6954253962595019,14391485313095488,13899721005437584,21336952355938056⟩]
private theorem credit : claim92 p_31_31_0_0_0 mn introIndices startCap (flat92 47656393478740632) qs92 = true := by decide +kernel
private theorem amount : price p_31_31_0_0_0 lg 47656393478740632 ≤ 85924602279695569 := by decide +kernel
theorem cert : Cert p_31_31_0_0_0 vx1 85924602279695569 := approve _ lg mn tickets _ success 47656393478740632 qs92 credit amount
theorem total : totalFee p_31_31_0_0_0 85924602279695569 ≤ 89322935096516329 := by decide +kernel
end p_31_31_0_0_0_v
namespace p_31_31_11_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx40,
vx0,
![0,0,4184024642,0],
![0,97727288058,0,0],
![0,0,7736279362,1215705391],
![552603681982,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![125494625941,747732446317,178005695648,541010506],
![13717240502923,0,0,0],
![31372497190692,0,0,0],
![0,393276666249,0,0],
vx41] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![876254791367,80682170702,13435785698,550546983]
  | some i => match i.val with
    | 1 => ![720380382378,55813530657,13372966966,223248481]
    | 3 => ![1311417764684,69286896296,23101339706,184551181]
    | 4 => ![1009386254068,69967457110,18030079681,204326881]
    | 5 => ![1075507890959,87856385674,17840461881,537501883]
    | 7 => ![959435018573,84094372732,15891541761,545101183]
    | 9 => ![1234961553937,93970720848,20517764921,527062883]
    | 10 => ![834646798937,80346020556,13094769806,562986998]
    | 12 => ![1685460436937,103269330658,25486801586,497567963]
    | 13 => ![860211695937,80346020556,13094769806,562986998]
    | 15 => ![1539026383697,90071472128,25623163721,507154323]
    | 16 => ![2636683185707,121073199678,44053360246,435290203]
    | 17 => ![1241041677522,83443037402,17047110291,526664303]
    | 18 => ![895312794937,80346020556,13094769806,562986998]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt2,rt6,rt1,rt2,rt231,rt2,rt236,rt1,(107922063,2507825),(66489739,4151582),(271970612,916325),(118406471,2272786),rt0,rt0,rt0,rt0,(107614347,2515164),rt2,(69296576,3976823),rt37,rt36,(210672417,1217131),rt21,rt23] [rt30,rt30,rt30,rt30,rt30,rt30,rt31,rt31,rt500,rt500,rt31,rt112,rt112,rt112,rt501,rt112,rt112,rt112,rt501,rt112,rt38,rt21,(139245791,1914439),rt21,rt23],
quote90 11901 69286109840 6451736478 246734585 1013425 171141395 1524215 [rt0,rt2,rt0,rt2,rt2,rt7,rt2,(160425908,1644469),rt2,rt3,(108200211,2501191),rt2,(165225021,1589649),rt3,rt7,rt0,rt0,rt2,rt3,(95949651,2834478),(40491014,6902125),rt1,rt0,rt708,rt709] [rt214,rt214,rt214,rt214,rt214,rt214,rt253,rt253,rt502,rt502,rt253,rt113,rt113,rt113,(122521186,2193759),rt113,rt113,rt113,rt7,rt113,(82143212,3335416),(144413640,1836594),(145909060,1814068),rt708,rt709],
quote90 11901 69966671108 6425552413 237237834 1067070 173374459 1505715 [rt0,rt0,rt0,rt0,rt0,(169865741,1536638),rt1,(125208828,2142141),rt1,(141026957,1887609),(86885345,3141954),rt1,rt3,rt0,rt0,rt3,rt0,(128421095,2080447),(296538392,829975),(82055790,3338983),(34960514,8016556),rt1,rt0,rt710,rt711] [rt134,rt134,rt134,rt134,rt134,rt134,rt254,rt254,rt503,rt503,rt254,rt114,rt114,rt114,rt504,rt114,rt114,rt114,rt504,rt114,(70923612,3883671),(141675316,1877842),(142435594,1866390),rt710,rt711],
quote90 11901 87855598969 5621776460 144363468 1837350 0 0 [rt0,rt1,rt2,rt1,rt3,rt2,rt3,(123892037,2167431),rt3,rt7,(86088367,3174467),rt7,(140405248,1896974),rt9,rt0,rt1,rt3,(127608052,2096062),rt0,(81536289,3360177),(34753725,8065642),rt2,(215301946,1190980),rt712,rt713] [rt135,rt135,rt135,rt135,rt135,rt135,rt255,rt255,rt505,rt505,rt255,rt115,rt115,rt115,rt645,rt115,rt115,rt115,rt645,rt115,(70504103,3906579),(141572929,1879385),(142305719,1868346),rt712,rt713],
quote90 11901 84093588811 5667785035 128783220 2073492 0 0 [rt2,rt1,rt0,rt6,rt1,rt2,(223824480,1142839),(110357870,2449731),rt0,(126437493,2118544),(77896917,3525330),rt1,(131210630,2035475),rt1,rt1,rt6,rt0,(119251475,2256557),rt2,(76196782,3606001),(32628316,8599686),rt6,(213282339,1202389),rt714,rt715] [rt215,rt215,rt215,rt215,rt215,rt215,rt506,rt506,rt716,rt716,rt506,rt188,rt188,rt188,rt717,rt188,rt188,rt188,rt717,rt188,(66192333,4170099),(140520572,1895237),(140970842,1888454),rt714,rt715],
quote90 11901 93969930663 5351655868 165766628 1583462 0 0 [rt1,rt1,rt1,rt2,rt0,rt0,rt1,(142484420,1865654),rt1,(157998363,1672199),(97341263,2794126),rt0,(153036231,1728882),rt0,rt0,rt0,(219176107,1169096),(139087789,1916819),rt6,(88871366,3072640),(37673478,7428238),rt1,rt1,rt718,rt719] [rt136,rt136,rt136,rt136,rt136,rt136,rt256,rt256,rt507,rt507,rt256,rt116,rt116,rt116,rt508,rt116,rt116,rt116,rt508,rt116,(76427340,3595061),(143018590,1857608),(144139488,1840724),rt718,rt719],
quote90 11901 80344931026 6026267517 112033097 2409776 0 0 [rt2,rt1,rt3,rt2,rt153,rt290,rt154,rt88,(214695374,1194407),(112143288,2407148),(69090395,3989661),rt1,(121325616,2216721),rt1,rt1,rt1,rt380,(110267428,2451888),rt0,rt291,rt509,rt1,rt87,rt21,rt292] [rt12,rt12,rt12,rt12,rt12,rt12,rt257,rt257,rt510,rt510,rt257,rt31,rt31,rt31,rt511,rt31,rt31,rt31,rt511,rt31,rt512,rt126,rt126,rt21,rt292],
quote90 11901 103268548125 4563672649 226236285 1129215 0 0 [rt1,rt0,rt0,rt0,rt1,rt9,rt0,rt2,rt0,rt3,rt3,rt3,rt3,rt2,rt9,rt0,rt1,rt2,rt3,(102485163,2644969),(45922561,6069516),rt1,rt1,(141697658,1877506),(151333472,1748333)] [rt2,rt2,rt2,rt2,rt2,rt2,(107485001,2518249),(107485001,2518249),rt0,rt2,(107485001,2518249),rt417,rt417,rt417,rt9,rt417,rt417,rt417,rt3,rt417,(93162071,2923986),(147102970,1796658),(147542938,1791632),(141697658,1877506),(151333472,1748333)],
quote90 11901 80344931026 6026267517 115464628 2329286 0 0 [rt1,rt381,rt3,rt298,rt153,rt237,rt154,rt88,(220301713,1162738),(115071685,2337305),(70894552,3885258),rt6,(123350720,2177828),rt6,rt2,rt1,rt380,(112107954,2407991),rt0,rt291,rt513,rt6,rt87,rt21,rt293] [rt12,rt12,rt12,rt12,rt12,rt12,rt258,rt258,rt514,rt514,rt258,rt31,rt31,rt31,rt515,rt31,rt31,rt31,rt515,rt31,rt516,rt126,rt126,rt21,rt293],
quote90 11901 90070685530 4772211744 206580706 1240245 0 0 [rt0,rt0,rt1,rt1,rt0,rt1,rt9,rt2,rt2,rt9,(118799618,2265235),rt0,rt2,rt2,rt0,rt7,rt1,rt2,rt2,(102858759,2634135),(43241208,6456417),rt2,(223366922,1145423),rt720,rt23] [rt7,rt7,rt7,rt7,rt7,rt7,rt517,rt517,rt0,rt0,rt517,rt189,rt189,rt189,rt3,rt189,rt189,rt189,(131343648,2033472),rt189,(87722470,3112445),(145775348,1816082),(147636336,1790565),rt720,rt23],
quote90 1427 121072386389 5084483 250671290 991188 0 0 [rt6,rt0,rt6,rt1,rt6,rt1,rt0,rt6,rt1,rt0,rt2,rt1,rt2,rt36,rt1,rt2,rt1,rt0,rt1,(153352447,1725270),(63340395,4365778),rt36,rt1,rt721,rt722] [rt608,rt608,rt608,rt608,rt608,rt608,rt259,rt259,rt6,rt0,rt259,rt117,rt117,rt117,rt0,rt117,rt117,rt117,(195820670,1319751),rt117,(128497240,2078985),(155727086,1698144),(160259759,1646367),rt721,rt722],
quote90 11901 83442249007 5695802800 156395435 1690510 0 0 [rt2,rt1,rt2,rt2,rt1,rt7,rt0,(118382650,2273243),rt1,rt2,(97770359,2781683),rt0,rt11,rt3,rt3,rt0,rt2,rt7,rt2,(79362722,3455778),(37784814,7406174),rt1,(214479820,1195624),(140374629,1897435),(150428342,1758672)] [rt11,rt11,rt11,rt11,rt11,rt11,(81379581,3366570),(81379581,3366570),(129458076,2061875),(129458076,2061875),(81379581,3366570),rt418,rt418,rt418,(113839853,2366684),rt418,rt418,rt418,(113839853,2366684),rt418,(76653205,3584344),(141762327,1876532),(141762327,1876532),(140374629,1897435),(150428342,1758672)],
quote90 11901 80344931026 6026267517 120135427 2239580 0 0 [rt1,rt3,rt2,rt298,rt3,rt3,rt154,rt88,(227999356,1119256),(119092447,2259611),(73371705,3749994),(268979241,926839),(126131237,2124426),rt6,(219430430,1167660),rt6,rt380,(114635042,2347719),rt0,rt291,(31454174,8925624),rt36,rt87,rt21,(149724210,1766715)] [rt12,rt12,rt12,rt12,rt12,rt12,(61071255,4531536),(61071255,4531536),(105358437,2568969),(105358437,2568969),(61071255,4531536),rt31,rt31,rt31,(93531528,2911186),rt31,rt31,rt31,(93531528,2911186),rt31,(63810377,4332681),rt126,rt126,rt21,(149724210,1766715)],
quote90 11901 80681382090 6013322866 117618085 2287927 0 0 [rt0,rt0,rt1,rt2,(197585039,1305134),(136957601,1948907),rt3,(93304008,2919069),(223819970,1142864),(116909400,2301538),(72026751,3823435),rt6,(124621573,2153420),rt6,rt1,rt0,rt2,(113262976,2380443),rt2,(69468683,3966108),(31105203,9025413),rt1,rt1,(139288663,1913793),(149685395,1767159)] [rt609,rt609,rt609,rt609,rt609,rt609,(59951777,4620067),(59951777,4620067),(103427144,2617654),(103427144,2617654),(59951777,4620067),rt419,rt419,rt419,(92412050,2949971),rt419,rt419,rt419,(92412050,2949971),rt419,(63102428,4382536),(139288817,1913791),(139288817,1913791),(139288663,1913793),(149685395,1767159)]]
private theorem success : checkAll p_31_31_11_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨8354006729493960,26933890452818284,24947317558618816,37618558127833496,20619972262623164,32764784457065084,34043609441299216,40279778481631496⟩,⟨8354005455496244,21358379599335880,20421867876677956,30418562712266808,17430819950011854,27102222881701824,27792821642952028,34456545266391216⟩,⟨8354004692577902,17651668866677024,15142177304492616,23230250735413088,13505710216492166,21450886040331408,19749275264829752,26484860345490368⟩,⟨8354004448283710,15489421140034200,15142177060198424,21349303181602512,13505709972197974,19603170488167632,19749275020535560,24918444966158824⟩,⟨8354004251215704,14979748322126874,14387935461806560,20247471442908000,13137730809136092,18868502463175008,18722144665663288,23686708229892504⟩,⟨5493460096238093,14979744269958342,13633690008314172,19589002000641828,11334505892228218,18369940187795176,17461217231029538,22636296859930116⟩,⟨4199312588188029,13167851967964354,11307880233553860,18272041420565116,9744578488367958,17533941771795826,14674741243404634,20677245283737356⟩,⟨63524610160,11014564020636900,9645723467760204,16599991127910854,8988384057966814,15663766034081168,14674738974671494,19236082371287968⟩,⟨33066604398,8524712791901242,5688828660787853,12953838268621824,6818661887749309,14079281169654686,12418038204055496,17937220684804202⟩,⟨31677506910,7478738430374694,5688827271690365,12062424657704218,6818660498651821,13091475507087228,12418036814958008,17260018991320370⟩,⟨29429065776,7478736181933560,5688825023249231,12062422409263084,5643394682113220,13091473258646094,12418034566516874,17260016742879236⟩,⟨27522328608,6406611978456604,5688823116512063,11148722975160294,5643392775376052,11823773527442378,11332188369559506,16565884524146072⟩,⟨2002040516,6406586458168512,4742112998744206,11148697454872202,5027532779680283,11565787933393058,9769643776383974,16307898930096752⟩]
private theorem credit : claim92 p_31_31_11_0_0 mn introIndices startCap (flat92 42302615001813072) qs92 = true := by decide +kernel
private theorem amount : price p_31_31_11_0_0 lg 42302615001813072 ≤ 76758203917307935 := by decide +kernel
theorem cert : Cert p_31_31_11_0_0 vx1 76758203917307935 := approve _ lg mn tickets _ success 42302615001813072 qs92 credit amount
theorem total : totalFee p_31_31_11_0_0 76758203917307935 ≤ 80156536734128695 := by decide +kernel
end p_31_31_11_0_0_v
namespace p_31_31_15_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx14,
vx0,
![0,0,1386556788,0],
![0,15630770266,0,0],
vx0,
![489129651610,115930868398,7160932200,1724128195],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![333332987647,726460889815,6846980563,166434164],
![13717240502923,0,174531530101,0],
![31372497190692,0,0,0],
![0,404914933097,0,0],
vx41] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![841251730938,81070005972,13790291906,552839184]
  | some i => match i.val with
    | 1 => ![720380386911,55813542176,13372966966,223248482]
    | 3 => ![1314649459099,69331170021,23038704246,184340942]
    | 4 => ![1013165754311,70165306054,17970434697,204078682]
    | 5 => ![1078339255098,87709791178,17771107580,537316464]
    | 7 => ![962554101288,83977974664,15827018186,544896784]
    | 9 => ![1236590487018,93756437500,20428224612,526956304]
    | 10 => ![834646798938,80346020554,13094769806,562986998]
    | 12 => ![1650030530478,100842232396,27370084786,499886444]
    | 13 => ![860211695938,80346020554,13094769806,562986998]
    | 15 => ![1508873422548,95195209337,24999987217,509128244]
    | 16 => ![2595615955704,130544616854,43246929246,437978064]
    | 17 => ![1159134007848,83443037402,17877534604,532026884]
    | 18 => ![845614425931,80729885220,13479401108,552553024]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt2,rt6,rt1,rt2,rt231,(188351593,1381632),rt236,(174955105,1492619),rt521,rt522,(235703784,1075735),rt723,rt0,(192284662,1349047),rt2,rt2,rt724,rt0,(60055987,4611826),rt37,rt6,rt1,rt21,rt23] [rt30,rt30,rt30,rt30,rt30,rt30,rt155,rt155,rt30,rt30,rt155,rt80,rt80,rt80,rt294,rt80,rt80,rt80,rt294,rt80,rt38,rt21,(139245791,1914439),rt21,rt23],
quote90 11901 69330384091 6450033060 202924386 1260898 171286668 1523012 [rt1,rt2,rt0,rt0,rt2,rt7,rt1,rt2,rt0,rt7,(98240234,2768058),rt11,(149017250,1774791),rt3,rt7,rt0,rt2,(135435116,1971841),rt3,(86537459,3156146),(40550185,6891496),rt2,rt1,rt725,rt726] [rt216,rt216,rt216,rt216,rt216,rt216,rt260,rt260,rt523,rt523,rt260,rt118,rt118,rt118,rt7,rt118,rt118,rt118,rt3,rt118,(82263252,3330519),(144442938,1836153),(145866159,1814714),rt725,rt726],
quote90 11901 70164523262 6417940205 236453031 1071503 174023653 1500336 [rt1,rt0,rt0,rt2,rt1,rt0,rt1,(124794626,2150096),rt0,(124923324,2147624),(76964052,3569594),rt1,(125135477,2143550),rt0,rt0,rt0,rt2,(113730040,2369303),(262553640,949424),(72651790,3789305),(35029723,8000128),rt36,rt1,rt727,rt728] [rt137,rt137,rt137,rt137,rt137,rt137,rt524,rt524,rt525,rt525,(86526548,3156591),rt119,rt119,rt119,rt526,rt119,rt119,rt119,rt526,rt119,(71064013,3876005),(141709584,1877326),(142394741,1867005),rt727,rt728],
quote90 11901 87709005447 5627599589 144743507 1831625 0 0 [rt1,rt3,rt1,rt2,rt0,rt3,rt7,(123410410,2176681),rt3,(123521091,2174555),(76100150,3610586),rt7,(124165777,2162174),rt9,rt1,rt1,rt2,(112848724,2390323),rt1,(72105688,3819125),(34805569,8053336),rt0,(215230076,1191386),rt729,rt730] [rt138,rt138,rt138,rt138,rt138,rt138,rt527,rt527,rt528,rt528,(85555310,3196214),rt120,rt120,rt120,rt7,rt120,rt120,rt120,rt731,rt120,(70609277,3900836),(141598598,1878998),(142258216,1869062),rt729,rt730],
quote90 11901 83977186575 5672544545 129201873 2065734 0 0 [rt0,rt2,rt2,rt1,rt3,rt2,(222915691,1147972),(109909786,2460418),rt1,(110258184,2452108),(67929001,4061971),rt0,(114993948,2339159),rt2,rt2,rt0,(164692578,1595731),(104512858,2589136),rt0,(66779414,4133547),(32685427,8584308),rt6,(213215475,1202766),rt732,rt733] [rt139,rt139,rt139,rt139,rt139,rt139,rt529,rt529,rt530,rt530,(76368926,3597833),rt121,rt121,rt121,rt531,rt121,rt121,rt121,rt531,rt121,(66308194,4162886),(140548849,1894811),(140926648,1889120),rt732,rt733],
quote90 11901 93755646719 5360227053 165985293 1580964 0 0 [rt0,rt1,rt0,rt1,rt0,(193277655,1340820),rt0,(141862612,1875021),rt0,(141648389,1878248),(87268202,3128183),rt3,(136701527,1952764),rt2,rt1,rt1,(195781814,1320073),(124241906,2160712),rt6,(79385461,3454699),(37703307,7422049),rt6,(217983565,1175833),rt734,rt735] [rt217,rt217,rt217,rt217,rt217,rt217,rt532,rt532,rt736,rt736,rt532,rt190,rt190,rt190,rt737,rt190,rt190,rt190,rt737,rt190,(76487855,3592189),(143033359,1857386),(144078159,1841647),rt734,rt735],
quote90 11901 80344931026 6026267517 112033097 2409776 0 0 [rt0,rt1,rt3,rt1,rt153,rt290,rt0,rt88,rt2,rt646,rt647,rt1,(104861868,2580812),rt3,rt295,rt1,rt296,(95304263,2853193),rt1,rt297,rt509,rt1,rt0,rt21,rt292] [rt12,rt12,rt12,rt12,rt12,rt12,rt92,rt92,rt238,rt238,rt648,rt39,rt39,rt39,rt191,rt39,rt39,rt39,rt191,rt39,rt512,rt126,rt126,rt21,rt292],
quote90 11901 100841446438 4670111846 221480591 1156079 0 0 [rt0,rt1,rt1,rt0,rt2,rt7,rt1,rt0,rt0,rt3,(116445335,2310451),rt0,rt7,rt2,rt11,rt2,rt0,(154007203,1717790),rt3,(98404255,2763302),(45273804,6160199),rt0,rt1,rt738,rt739] [rt218,rt218,rt218,rt218,rt218,rt218,rt740,rt740,rt741,rt741,rt7,rt192,rt192,rt192,rt3,rt192,rt192,rt192,rt2,rt192,(91845952,2969584),(146781750,1800922),(148832858,1776897),rt738,rt739],
quote90 11901 80344931026 6026267517 115464628 2329286 0 0 [rt0,rt381,rt2,rt298,rt153,rt237,rt154,rt88,rt0,rt649,rt650,(232712413,1092633),(106886971,2532513),rt1,rt295,rt2,rt296,(97144789,2799823),rt2,rt297,rt513,rt6,rt87,rt21,rt293] [rt12,rt12,rt12,rt12,rt12,rt12,rt92,rt92,rt239,rt239,rt651,rt39,rt39,rt39,rt191,rt39,rt39,rt39,rt191,rt39,rt516,rt126,rt126,rt21,rt293],
quote90 11901 95194415769 4527485282 202533327 1264138 0 0 [rt1,rt1,rt2,rt0,rt3,rt0,rt11,rt2,rt3,rt2,(106483647,2542132),rt0,(158270194,1669094),rt3,rt0,rt3,rt0,(143844703,1845164),rt1,(91910838,2967336),(42689077,6541320),rt0,rt1,rt742,rt743] [rt219,rt219,rt219,rt219,rt219,rt219,rt533,rt533,rt744,rt744,rt533,rt193,rt193,rt193,rt7,rt193,rt193,rt193,rt2,rt193,(86602374,3153498),(145501970,1820200),(147209503,1795441),rt742,rt743],
quote90 0 130543750966 0 250671290 991188 0 0 [rt6,rt0,rt6,rt0,rt6,rt1,rt6,rt1,rt0,rt2,rt0,rt6,rt2,rt0,rt6,rt1,rt2,rt0,rt0,(141902459,1874421),(62588415,4418733),rt6,rt1,(144407180,1836691),(153187149,1727158)] [rt1,rt1,rt1,rt1,rt1,rt1,(181423174,1439032),(181423174,1439032),rt2,rt2,(205935887,1243887),rt420,rt420,rt420,rt1,rt420,rt420,rt420,rt0,rt420,(126971714,2108284),(155354757,1702397),(159707409,1652677),(144407180,1836691),(153187149,1727158)],
quote90 11901 83442249007 5695802800 155588439 1699728 0 0 [rt3,rt0,rt3,rt2,rt2,rt9,rt0,(124149487,2162487),rt0,(132775930,2011897),(81801966,3349338),rt0,rt7,rt1,rt7,rt0,rt2,(118665480,2267811),rt2,(72397269,3803203),(36285001,7718361),rt1,(215340363,1190763),(140130791,1901108),(150261524,1760577)] [rt11,rt11,rt11,rt11,rt11,rt11,(85949624,3180128),(85949624,3180128),(117463910,2290888),(117463910,2290888),(91965556,2965440),rt421,rt421,rt421,(127043321,2106908),rt421,rt421,rt421,(127043321,2106908),rt421,(73610568,3736951),(142331111,1867964),(142331111,1867964),(140130791,1901108),(150261524,1760577)],
quote90 11901 80729098502 6011487020 113505288 2374664 0 0 [rt0,rt0,rt1,(234112514,1084724),rt2,(132168552,2021046),(189850670,1369212),(93606894,2908575),rt2,(96863046,2807993),(59676386,4641845),rt0,(105730675,2560091),rt0,(193218298,1341312),rt0,(148830304,1776926),(96093883,2830296),(218087962,1175243),(60347588,4588765),(30544148,9195497),rt6,(210782712,1216508),(139197447,1915167),(149622991,1767871)] [rt610,rt610,rt610,rt610,rt610,rt610,(64804751,4262657),(64804751,4262657),(85692581,3190614),(85692581,3190614),(67090954,4114149),rt422,rt422,rt422,(105898448,2556089),rt422,rt422,rt422,(105898448,2556089),rt422,(61964228,4462689),(139318691,1913341),(139318691,1913341),(139197447,1915167),(149622991,1767871)],
quote90 11901 81069219513 5998401171 112919678 2388631 0 0 [rt0,rt1,rt6,rt1,(202798364,1261942),(131486652,2031318),rt2,(95765856,2839808),rt3,(96363299,2822484),(59368496,4666194),rt1,(105385080,2568333),rt0,(195945408,1318718),rt2,rt2,(95779787,2839404),rt2,(61199343,4521406),(30464260,9219715),rt6,(211104878,1214689),rt745,rt746] [rt220,rt220,rt220,rt220,rt220,rt220,rt747,rt747,rt748,rt748,(66744811,4135701),rt194,rt194,rt194,rt749,rt194,rt194,rt194,rt749,rt194,(61802163,4474102),(139449080,1911377),(139531630,1910133),rt745,rt746]]
private theorem success : checkAll p_31_31_15_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨8353990477650219,26933874200974540,24947301306775072,37618541875989752,20619956010779420,32764768205221340,34043593189455472,40279762229787752⟩,⟨8353983362849669,21358357506689304,20421845784031384,30418540619620232,17430797857365276,27102200789055248,27792799550305448,34456523173744640⟩,⟨8353983056389741,17651647230488860,15142155668304456,23230229099224928,13505688580304004,21450864404143248,19749253628641608,26484838709302208⟩,⟨8353982592776757,15489399284527244,15142155204691472,21349281326095552,13505688116691020,19603148632660672,19749253165028624,24918423110651872⟩,⟨8353981977247419,14979726048158586,14387913187838276,20247449168939712,13137708535167806,18868480189206720,18722122391695016,23686685955924208⟩,⟨5527037311056503,14979722311617182,13633668049973014,19588980042300668,11324145726761066,18369918229454020,17461195272688388,22636274901588952⟩,⟨4199290630024225,13170863063994558,11317458039149940,18272019462401316,9744556530204170,17533919813632028,14674719285240844,20677223325573552⟩,⟨42761327168,11016848095739092,9205625554906046,16602275203013098,8883583020976407,15663745270798182,14674718211388512,19236061608004976⟩,⟨12303503010,8711397981444970,6214782855794551,12804194352969030,6703496812428864,14044798881710016,12333387219882738,17937643159853822⟩,⟨10838990436,7642514838657309,6214781391281977,11995676140336890,6703495347916290,13086202942119530,12333385755370164,17250002929700626⟩,⟨7433564254,7642511433231127,6214777985855795,11995672734910708,5654330469055206,13086199536693348,12333382349943982,17249999524274444⟩,⟨5433441124,6484386910526568,5642158049549326,11166941067965020,5654328468932076,11862613631931224,11296481085040278,16545167789369674⟩,⟨3360311458,6484384837396902,4682557517749910,11166938994835354,4986979189675007,11606505524448956,9669533347113460,16289059681887406⟩]
private theorem credit : claim92 p_31_31_15_0_0 mn introIndices startCap (flat92 42302601042457984) qs92 = true := by decide +kernel
private theorem amount : price p_31_31_15_0_0 lg 42302601042457984 ≤ 76073786647049354 := by decide +kernel
theorem cert : Cert p_31_31_15_0_0 vx1 76073786647049354 := approve _ lg mn tickets _ success 42302601042457984 qs92 credit amount
theorem total : totalFee p_31_31_15_0_0 76073786647049354 ≤ 79472119463870114 := by decide +kernel
end p_31_31_15_0_0_v
namespace p_31_31_16_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx45,
vx0,
![0,156810876066,743211493,0],
![0,0,0,1547737406],
![0,0,8712427808,0],
![743719868671,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,197828056990,105770722650,2106526735],
![5380198281524,239319891114,0,0],
![37979354455558,160249475371,67201558633,0],
![0,490898905967,0,0],
![26838815956501,162452308189,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx29
  | some i => match i.val with
    | 1 => ![720380592707,55813556528,13372967084,223247664]
    | 3 => ![1385420452707,71118087625,21666955614,148918389]
    | 4 => ![1046538764298,69765154771,17443784344,152633068]
    | 5 => ![1200642198953,92830003614,14775211874,497176258]
    | 7 => vx29
    | 9 => ![1313785939277,94153647792,16185217954,467985764]
    | 10 => vx29
    | 12 => ![2027544030746,109499256839,25080135421,294948022]
    | 13 => vx29
    | 15 => ![1799669005157,104941647270,22138155109,324485570]
    | 16 => ![2374663354746,123214713954,29405967699,240493462]
    | 17 => ![1693021802746,98159509614,20685432894,382921230]
    | 18 => vx29
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt1,rt3,rt2,rt3,rt2,rt1,rt211,rt6,(137800872,1936204),(84897785,3223039),rt1,(154207975,1715497),rt1,rt0,rt1,(163878698,1605028),(140152734,1900777),rt3,(66449403,4154094),(35646404,7860247),(161080766,1636989),rt791,rt240,rt241] [rt27,rt27,rt27,rt27,rt27,rt27,rt266,rt266,rt27,rt27,rt266,rt124,rt124,rt124,rt604,rt124,rt124,rt124,rt604,rt124,(53673048,5175837),(89058008,3066174),rt656,rt240,rt241],
quote90 11901 71117306225 6381282623 250671290 991188 177149934 1474435 [rt0,rt1,rt0,rt6,rt1,rt11,rt3,(160363844,1645178),rt1,rt2,(131830733,2026135),rt9,rt2,rt3,rt3,rt0,rt1,(188031775,1384281),rt7,(89172660,3062202),(47823945,5822486),(175701526,1486435),(212974341,1204128),rt839,rt840] [rt68,rt68,rt68,rt68,rt68,rt68,rt267,rt267,rt68,rt68,rt267,rt99,rt99,rt99,rt7,rt99,rt99,rt99,rt7,rt99,rt99,(94738822,2869589),(140767287,1891520),rt839,rt840],
quote90 11901 69764371223 6433335743 202924386 1260898 172710670 1511214 [rt0,rt3,rt1,rt2,rt1,rt1,rt2,rt637,rt2,(175161511,1490909),(107915313,2507986),rt1,rt2,rt0,rt3,rt0,(191384219,1356507),rt2,(280444193,886542),(77602326,3539308),(41618688,6713186),(168251288,1555080),(208597997,1228849),rt841,rt842] [rt61,rt61,rt61,rt61,rt61,rt61,rt268,rt268,rt61,rt61,rt268,rt100,rt100,rt100,rt605,rt100,rt100,rt100,rt605,rt100,rt100,(91846239,2969574),(137874704,1935092),rt841,rt842],
quote90 11901 92829209769 5424209897 135552330 1970075 0 0 [rt0,rt0,rt3,rt3,rt1,rt3,rt7,rt638,rt3,rt3,(84731275,3229832),rt7,rt3,rt3,rt1,rt2,(163721931,1606819),(139982868,1903336),rt1,(66385837,4158051),(35603201,7869846),(161028894,1637581),(204355491,1252814),rt843,rt844] [rt62,rt62,rt62,rt62,rt62,rt62,rt269,rt269,rt62,rt62,rt269,rt101,rt101,rt101,rt11,rt101,rt101,rt101,rt838,rt101,rt101,(89042116,3066725),(135070581,1977332),rt843,rt844],
quote90 11901 92503130820 5323931673 131413989 2032412 0 0 [rt0,rt0,rt1,rt6,rt1,rt59,rt52,rt35,rt2,rt3,rt179,rt0,rt205,rt0,rt0,rt0,rt3,rt203,rt0,rt180,rt181,rt245,rt81,rt20,rt26] [rt8,rt8,rt8,rt8,rt8,rt8,rt50,rt50,rt8,rt8,rt50,rt18,rt18,rt18,rt78,rt18,rt18,rt18,rt78,rt18,rt18,rt228,rt53,rt20,rt26],
quote90 11901 94152827535 5344340141 148488164 1780835 0 0 [rt2,rt0,rt3,rt0,rt2,rt0,rt0,rt639,rt3,rt2,(92716004,2939440),rt1,(162983654,1615252),rt0,rt0,rt1,(173248998,1506754),rt3,rt6,(70248867,3920516),(37674973,7427928),(163516333,1609167),rt1,rt845,rt846] [rt63,rt63,rt63,rt63,rt63,rt63,rt271,rt271,rt63,rt63,rt271,rt102,rt102,rt102,rt606,rt102,rt102,rt102,rt606,rt102,rt102,(89615223,3046869),(136036339,1962784),rt845,rt846],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt1,rt2,rt2,rt1,rt2,rt2,rt52,rt35,rt1,rt227,rt179,rt0,rt205,rt1,rt413,rt0,rt2,rt203,rt1,rt180,rt181,rt245,rt1,rt20,rt26] [rt8,rt8,rt8,rt8,rt8,rt8,rt50,rt50,rt8,rt8,rt50,rt18,rt18,rt18,rt78,rt18,rt18,rt18,rt78,rt18,rt18,rt228,rt53,rt20,rt26],
quote90 11901 109498409536 4290465535 230092916 1107430 0 0 [rt0,rt0,rt0,rt2,rt1,rt7,rt2,rt0,rt1,rt9,(143087079,1856576),rt0,rt11,rt9,rt7,rt2,rt7,rt0,rt7,(94618505,2873527),(50744593,5481535),rt0,rt2,(137330881,1943284),(148614322,1779393)] [rt2,rt2,rt2,rt2,rt2,rt2,(119099148,2259482),(119099148,2259482),(152081001,1739793),(152081001,1739793),rt11,rt356,rt356,rt356,rt7,rt356,rt356,rt356,rt2,rt356,rt356,(95935224,2834897),(142128748,1871012),(137330881,1943284),(148614322,1779393)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt1,rt1,rt6,rt213,rt59,rt52,rt35,rt0,rt227,rt179,rt6,rt205,rt6,rt0,rt3,rt3,rt203,rt2,rt180,rt181,rt245,rt81,rt20,rt26] [rt8,rt8,rt8,rt8,rt8,rt8,rt50,rt50,rt8,rt8,rt50,rt18,rt18,rt18,rt78,rt18,rt18,rt18,rt78,rt18,rt18,rt228,rt53,rt20,rt26],
quote90 11901 104940852669 4061962918 203102270 1259893 0 0 [rt0,rt1,rt1,rt0,rt1,rt2,rt9,rt2,rt9,rt3,(127005569,2107633),rt3,(201472496,1272927),rt9,rt1,rt9,(213471549,1201320),rt0,rt1,(86558285,3155296),(46571976,5985143),(174198369,1498889),rt1,(136652500,1953503),(148150218,1784695)] [rt611,rt611,rt611,rt611,rt611,rt611,(105713634,2560497),(105713634,2560497),rt9,rt7,(105713634,2560497),rt423,rt423,rt423,rt2,rt423,rt423,rt423,(149400187,1770417),rt423,(70123760,3927347),(94085228,2892003),(140113693,1901365),(136652500,1953503),(148150218,1784695)],
quote90 0 123213924811 0 269779447 924027 0 0 [rt6,rt0,rt6,rt3,rt1,rt0,rt1,(204208048,1253647),rt0,rt6,rt2,rt6,rt0,rt1,rt1,rt3,rt0,(224505621,1138991),rt3,(106470099,2542455),(57100693,4857220),(186839496,1394159),(219516896,1167171),rt847,rt848] [rt64,rt64,rt64,rt64,rt64,rt64,rt355,rt355,rt64,rt64,rt355,rt103,rt103,rt103,rt2,rt103,rt103,rt103,rt0,rt103,rt103,(99063182,2744195),(145091647,1826381),rt847,rt848],
quote90 11901 98158711373 5094300531 189774542 1369843 0 0 [rt0,rt9,rt3,rt1,rt0,rt2,rt0,rt9,rt0,rt2,(119479301,2252181),rt1,rt3,rt0,rt2,rt2,rt3,rt2,rt3,(82578224,3317669),(44619159,6252894),rt0,rt1,(136335012,1958285),(147933014,1787176)] [rt7,rt7,rt7,rt7,rt7,rt7,(99449113,2733005),(99449113,2733005),(126989326,2107945),(126989326,2107945),(99449113,2733005),rt424,rt424,rt424,(143135665,1855844),rt424,rt424,rt424,(143135665,1855844),rt424,(67183390,4108394),(91329137,2987489),(139118678,1916354),(136335012,1958285),(147933014,1787176)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt1,rt1,rt1,rt0,rt59,rt52,rt35,rt1,rt227,rt179,rt6,rt205,rt6,rt413,rt2,rt270,rt203,rt1,rt180,rt181,rt245,rt81,rt20,rt26] [rt8,rt8,rt8,rt8,rt8,rt8,rt50,rt50,rt8,rt8,rt50,rt18,rt18,rt18,rt78,rt18,rt18,rt18,rt78,rt18,rt18,rt228,rt53,rt20,rt26],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt2,rt0,rt1,rt0,rt59,rt0,rt35,rt1,rt227,rt179,rt6,rt205,rt6,rt2,rt0,rt270,rt203,rt1,rt180,rt181,rt245,rt1,rt20,rt26] [rt8,rt8,rt8,rt8,rt8,rt8,rt50,rt50,rt8,rt8,rt50,rt18,rt18,rt18,rt78,rt18,rt18,rt18,rt78,rt18,rt18,rt228,rt53,rt20,rt26]]
private theorem success : checkAll p_31_31_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨13707786498074048,32287670221398368,30301097327198900,42972337896413584,25973752031203244,38118564225645168,39397389209879304,45633558250211584⟩,⟨13707784447201272,26712158591040904,25775646868382984,35772341703971832,22784598941716876,32456001873406848,33146600634657060,39810324258096240⟩,⟨13707784104168840,23005448278267960,20495956716083552,28584030147004020,18859489628083104,26804665451922348,25103054676420716,31838639757081308⟩,⟨13707783905059928,20843200596810416,20495956516974640,26703082638378720,18859489428974192,24956949944943844,25103054477311804,30272224422935052⟩,⟨13322373363773218,20333527803153884,19741714942833576,25601250923935008,18463980978129572,24222281944202024,24075924146690324,29040487710919496⟩,⟨8694169417104810,20333527334797868,18939296777095016,24942785065481348,15155884799394404,23723723252634708,22805823858524564,27990079924769628⟩,⟨6769109865641788,17413312383409288,16012103686589840,23625840440492380,11833914996479972,22483720021507704,19535875621316312,26031044303664616⟩,⟨4269519189417800,14857706897091848,14982396585950344,21797829298412916,11833910580861956,19926769411069508,19535871205698296,24471593794149460⟩,⟨14858279616,9785382394591466,12839819560218572,20409803271723436,7392194927272613,17177562463584460,17004004846981306,22956315044303440⟩,⟨14165374804,8584723108274158,12839818867313760,19480970221578764,7392194234367801,15976903177267152,17004004154076494,22225969541911248⟩,⟨13944777008,8584722887676362,12839818646715964,19480970000980968,7392194013770005,15976902956669356,17004003933478698,22225969321313452⟩,⟨12630572508,7296867484258578,6945479673415072,18528915520605612,7301976408875855,14746226584217046,14247443451718420,21477364577384388⟩,⟨12528096044,7296867381782114,6945479570938608,14242334424624680,6954263745527803,14391495096028272,13899730788370368,21336962138870840⟩]
private theorem credit : claim92 p_31_31_16_0_0 mn introIndices startCap (flat92 47656398541953000) qs92 = true := by decide +kernel
private theorem amount : price p_31_31_16_0_0 lg 47656398541953000 ≤ 84025001013629057 := by decide +kernel
theorem cert : Cert p_31_31_16_0_0 vx1 84025001013629057 := approve _ lg mn tickets _ success 47656398541953000 qs92 credit amount
theorem total : totalFee p_31_31_16_0_0 84025001013629057 ≤ 87423333830449817 := by decide +kernel
end p_31_31_16_0_0_v
namespace p_31_31_17_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx45,
vx0,
![0,0,1508252924,0],
vx0,
![0,156810876066,7947386378,0],
![743719868671,0,0,1547737406],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,437147948103,105770722650,0],
![5380198281524,0,0,2106526735],
![9611330411116,159772150062,67201558633,0],
![28368024044443,653828539464,0,0],
vx34] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx30
  | some i => match i.val with
    | 1 => ![720380592707,55813556529,13372967083,223247664]
    | 3 => ![1385420452707,71118087625,21666955523,148918389]
    | 4 => ![1046538764297,69765154771,17443784343,152633068]
    | 5 => ![1200642198953,92830003614,14775211873,497176258]
    | 7 => vx30
    | 9 => ![1313785939276,94153647793,16185217953,467985764]
    | 10 => vx30
    | 12 => ![2026013224996,109925015648,25061059212,293091870]
    | 13 => vx30
    | 15 => ![1794159856229,104784129852,22171682233,325506306]
    | 16 => ![2374663354746,123214713954,29405967633,240493462]
    | 17 => ![1491736352746,96677191544,17967691073,413371544]
    | 18 => vx30
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt0,rt1,rt1,rt0,rt283,(208428304,1229808),rt211,rt6,(137800872,1936204),(84897785,3223039),rt1,(154207975,1715497),rt6,rt0,rt3,(163878698,1605028),(140152734,1900777),rt0,(66449403,4154094),(35646404,7860247),(161080766,1636989),rt1,rt240,rt241] [rt27,rt27,rt27,rt27,rt27,rt27,rt266,rt266,rt27,rt27,rt266,rt124,rt124,rt124,rt604,rt124,rt124,rt124,rt604,rt124,(53673048,5175837),(89058008,3066174),rt656,rt240,rt241],
quote90 11901 71117306225 6381282623 250671290 991188 177149934 1474435 [rt2,rt0,rt2,rt2,rt0,rt7,rt1,rt2,rt2,rt3,(131830733,2026135),rt3,rt0,rt3,rt7,rt0,rt3,(188031775,1384281),rt3,(89172660,3062202),(47823945,5822486),rt0,rt1,rt839,rt840] [rt68,rt68,rt68,rt3,rt68,rt68,rt267,rt267,rt68,rt68,rt267,rt99,rt99,rt99,rt7,rt99,rt99,rt99,rt2,rt99,rt99,(94738822,2869589),(140767287,1891520),rt839,rt840],
quote90 11901 69764371223 6433335743 229523414 1110647 172710670 1511214 [rt1,rt0,rt1,rt2,rt1,rt681,rt1,rt637,rt3,(175161511,1490909),(107915313,2507986),rt1,rt0,rt1,rt2,rt2,(191384219,1356507),(163634259,1607820),rt6,(77602326,3539308),(41618688,6713186),(168251288,1555080),(208597997,1228849),rt841,rt842] [rt61,rt61,rt61,rt61,rt61,rt61,rt268,rt268,rt61,rt61,rt268,rt100,rt100,rt100,rt605,rt100,rt100,rt100,rt605,rt100,rt100,(91846239,2969574),(137874704,1935092),rt841,rt842],
quote90 11901 92829209769 5424209897 135552330 1970075 0 0 [rt1,rt1,rt0,rt3,rt2,rt7,rt2,rt638,rt7,rt9,(84731275,3229832),rt3,(154021074,1717632),rt9,rt1,rt0,(163721931,1606819),(139982868,1903336),rt0,(66385837,4158051),(35603201,7869846),rt2,(204355491,1252814),rt843,rt844] [rt62,rt62,rt62,rt62,rt62,rt62,rt269,rt269,rt62,rt62,rt269,rt101,rt101,rt101,rt838,rt101,rt101,rt101,rt838,rt101,rt101,(89042116,3066725),(135070581,1977332),rt843,rt844],
quote90 11901 92503130820 5323931673 131413989 2032412 0 0 [rt1,rt2,rt2,rt0,rt2,rt2,rt52,rt35,rt0,rt227,rt179,rt0,rt205,rt0,rt0,rt1,rt3,rt203,rt2,rt180,rt181,rt245,rt81,rt20,rt26] [rt8,rt8,rt8,rt8,rt8,rt8,rt50,rt50,rt8,rt8,rt50,rt18,rt18,rt18,rt78,rt18,rt18,rt18,rt78,rt18,rt18,rt228,rt53,rt20,rt26],
quote90 11901 94152827535 5344340141 148488164 1780835 0 0 [rt0,rt1,rt1,rt2,rt3,rt2,rt2,rt639,rt0,rt2,(92716004,2939440),rt3,(162983654,1615252),rt0,rt0,rt0,(173248998,1506754),rt2,rt6,(70248867,3920516),(37674973,7427928),(163516333,1609167),(205816637,1244561),rt845,rt846] [rt63,rt63,rt63,rt63,rt63,rt63,rt271,rt271,rt63,rt63,rt271,rt102,rt102,rt102,rt606,rt102,rt102,rt102,rt606,rt102,rt102,(89615223,3046869),(136036339,1962784),rt845,rt846],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt1,rt1,rt2,rt1,rt1,rt2,rt0,rt35,(255360978,974704),rt227,rt179,rt2,rt205,rt6,rt413,rt1,rt270,rt203,rt0,rt180,rt181,rt245,rt1,rt20,rt26] [rt8,rt8,rt8,rt8,rt8,rt8,rt50,rt50,rt8,rt8,rt50,rt18,rt18,rt18,rt78,rt18,rt18,rt18,rt78,rt18,rt18,rt228,rt53,rt20,rt26],
quote90 11901 109924180338 4271793592 229917905 1108418 0 0 [rt0,rt3,rt1,rt3,rt0,rt2,rt0,rt3,rt0,rt7,(142979052,1858204),rt2,rt7,rt3,rt3,rt1,rt0,rt2,rt9,(94566241,2875338),(50716564,5484564),rt0,rt0,(137326324,1943353),(148611204,1779429)] [rt612,rt612,rt612,rt612,rt612,rt612,(119009232,2261209),(119009232,2261209),(151966184,1741105),(151966184,1741105),rt9,rt357,rt357,rt357,rt7,rt357,rt357,rt357,rt3,rt357,rt357,(96087217,2830489),(142115682,1871209),(137326324,1943353),(148611204,1779429)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt1,rt1,(251300503,988976),rt213,rt59,rt52,rt35,rt6,rt227,rt179,rt1,rt205,rt6,rt413,rt1,rt270,rt203,rt0,rt180,rt181,rt245,rt81,rt20,rt26] [rt8,rt8,rt8,rt8,rt8,rt8,rt50,rt50,rt8,rt8,rt50,rt18,rt18,rt18,rt78,rt18,rt18,rt18,rt78,rt18,rt18,rt228,rt53,rt20,rt26],
quote90 11901 104783342212 4069486143 202924386 1260898 0 0 [rt2,rt3,rt0,rt3,rt2,rt0,rt9,(153969956,1718216),rt3,rt3,(126616784,2115100),rt2,(201036098,1276542),rt7,rt1,rt9,rt2,rt2,rt2,(86650140,3151549),(46471099,5998249),rt0,(212020227,1209518),rt20,rt2] [rt425,rt425,rt425,rt425,rt425,rt425,(105390027,2568215),(105390027,2568215),rt9,rt425,(105390027,2568215),rt358,rt358,rt358,rt2,rt358,rt358,rt358,rt2,rt358,rt358,(94108192,2891207),(140136657,1901020),rt20,rt2],
quote90 0 123213924811 0 250671290 991188 0 0 [rt6,rt0,rt36,rt1,rt6,rt0,rt3,(204208048,1253647),rt1,rt0,(167583853,1562704),rt6,rt1,rt6,rt6,rt0,rt2,rt1,rt1,(106470099,2542455),(57100693,4857220),(186839496,1394159),rt0,rt847,rt848] [rt64,rt64,rt64,rt64,rt64,rt64,rt355,rt355,rt64,rt64,rt355,rt103,rt103,rt103,rt2,rt103,rt103,rt103,rt0,rt103,rt103,(99063182,2744195),(145091647,1826381),rt847,rt848],
quote90 11901 96676379652 5154887503 164841131 1594034 0 0 [rt9,rt11,rt7,rt1,rt1,rt0,rt1,rt9,rt2,rt3,rt67,rt2,rt7,rt2,rt7,rt0,rt11,rt2,rt3,(75132356,3656507),(40933423,6827249),(167428536,1564478),rt2,(135735788,1967311),(147523064,1791859)] [rt613,rt613,rt613,rt613,rt613,rt613,(86383046,3162446),(86383046,3162446),(111891410,2413155),(111891410,2413155),(87625486,3115805),rt426,rt426,rt426,(131312039,2033948),rt426,rt426,rt426,(131312039,2033948),rt426,(61633750,4487052),(90694922,3009462),(137257211,1944394),(135735788,1967311),(147523064,1791859)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt3,rt0,rt0,rt6,rt1,rt2,rt52,rt35,rt6,rt3,rt179,rt6,rt2,rt1,rt413,rt3,rt270,rt203,rt2,rt180,rt181,rt245,rt81,rt20,rt26] [rt8,rt8,rt8,rt8,rt8,rt8,rt50,rt50,rt8,rt8,rt50,rt18,rt18,rt18,rt78,rt18,rt18,rt18,rt78,rt18,rt18,rt228,rt53,rt20,rt26],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt1,rt2,rt0,rt2,rt0,rt2,rt2,rt35,rt1,rt3,rt179,rt6,rt205,rt6,rt2,rt2,rt2,rt203,rt2,rt180,rt181,rt245,rt1,rt20,rt26] [rt8,rt8,rt8,rt8,rt8,rt8,rt50,rt50,rt8,rt8,rt50,rt18,rt18,rt18,rt78,rt18,rt18,rt18,rt78,rt18,rt18,rt228,rt53,rt20,rt26]]
private theorem success : checkAll p_31_31_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨11228552353762166,29808436077086488,27821863182887024,40493103752101704,23494517886891368,35639330081333288,36918155065567424,43154324105899696⟩,⟨11228550350197182,24232924494036816,23296412771378892,33293107606967744,20305364844712792,29976767776402760,30667366537652964,37331090161092160⟩,⟨11228550007436260,20526214181535376,18016722619350976,26104796050271448,16380255531350524,24325431355189768,22623820579688136,29359405660348728⟩,⟨11228549808443940,18363966500194432,18016722420358656,24223848541762736,16380255332358204,22477715848327856,22623820380695816,27792990326319056⟩,⟨10843139267301374,17854293706682044,17262480846361732,23122016827463168,15984746881657730,21743047847730184,21596690050218480,26561253614447660⟩,⟨6214935320679389,17854293238372440,16460062680669582,22463550969055924,12676650702968974,21244489156209284,20326589762099136,25510845828344212⟩,⟨1779874681284024,15727132982194026,13532882920191192,21146619674093736,9354694230081330,20004499255109044,17056654854917664,23551823537265976⟩,⟨1779871123230030,12378486988257212,12505783716454004,19318609389578296,9354690672027336,17447549502234876,17056651296863670,21992373885314832⟩,⟨8256430732,9179559175074634,10360600766259880,17930584477764748,6550191047039727,15657381702048896,14524786053022614,20477096250344752⟩,⟨7859537828,8053233512090454,10360600369366976,17001751723631982,6550190650146823,14539934599019898,14524785656129710,19746751043964464⟩,⟨7641071702,8053233293624328,10360600150900850,17001751505165856,6550190431680697,14539934380553772,14524785437663584,19746750825498336⟩,⟨5208629280,6898747463438348,6732484772267534,16049695906552576,6550187999238275,13394549074321854,13282667562876532,18998144963331356⟩,⟨3951705296,6898746206514364,5772521390910260,12671263645719326,6046105179541856,13085223931165324,11818622618746820,18857741370370288⟩]
private theorem credit : claim92 p_31_31_17_0_0 mn introIndices startCap (flat92 45177164396956576) qs92 = true := by decide +kernel
private theorem amount : price p_31_31_17_0_0 lg 45177164396956576 ≤ 81545766868657670 := by decide +kernel
theorem cert : Cert p_31_31_17_0_0 vx1 81545766868657670 := approve _ lg mn tickets _ success 45177164396956576 qs92 credit amount
theorem total : totalFee p_31_31_17_0_0 81545766868657670 ≤ 84944099685478430 := by decide +kernel
end p_31_31_17_0_0_v
namespace p_31_31_23_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx14,
vx0,
![0,0,6986771636,0],
![0,197251687886,0,0],
![0,0,0,1932409271],
![812144163971,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![123890027382,413791609270,2303470596,1644620743],
![5566394368994,0,107165482928,0],
![37967494824215,164506648527,67201558633,0],
![0,637153199521,0,0],
vx34] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![853151115938,81043805763,13766322704,543669169]
  | some i => match i.val with
    | 1 => ![720380403162,55813552484,13372966985,223247468]
    | 3 => ![1394925612929,71240743050,21482716529,148581655]
    | 4 => ![1057256457099,69254808813,17274653055,154034342]
    | 5 => ![1110767334678,86365711291,16976759485,428869766]
    | 7 => ![983589193938,83828505455,15391853085,483403289]
    | 9 => ![1234870291908,93982718352,20522780764,351532286]
    | 10 => ![834646798938,80345736826,13094769385,562987889]
    | 12 => ![1808194761708,103269330658,25668163825,294948022]
    | 13 => ![860211695938,80345736826,13094769385,562987889]
    | 15 => ![1646208546498,95550677826,23649475884,338949550]
    | 16 => ![2900605403938,136724690536,39281883180,195908914]
    | 17 => ![1147603815938,86728414611,17435818045,420643729]
    | 18 => ![840850583938,80876115398,13613031516,547298729]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt3,rt6,rt0,(196661232,1312787),rt231,rt3,rt236,rt0,rt521,rt522,(218921877,1170532),(127530057,2097560),rt0,(178594159,1462470),rt2,(137565765,1939746),(115906367,2320802),(201581508,1272024),(55780049,4973761),(31748140,8841564),(160493862,1643693),(204176339,1253826),rt20,rt26] [rt30,rt30,rt30,rt30,rt30,rt30,rt155,rt155,rt30,rt30,rt155,rt427,rt427,rt427,(97883295,2778409),rt427,rt427,rt427,(97883295,2778409),rt427,(47803403,5825154),(88877545,3072426),(134952169,1979115),rt20,rt26],
quote90 11901 71239956543 6376563747 250671290 991188 177552375 1471101 [rt2,rt1,rt2,rt1,rt1,rt0,rt0,(149185473,1772869),rt3,rt2,(103905460,2603784),rt7,rt0,rt7,rt7,rt2,(192361372,1348411),rt2,rt7,(77998542,3520508),(44099731,6326442),rt0,rt1,(136769562,1951739),(148230304,1783780)] [rt614,rt614,rt614,rt614,rt614,rt614,(103282229,2621856),(103282229,2621856),(149203524,1772663),(149203524,1772663),rt7,rt428,rt428,rt428,(136872477,1950189),rt428,rt428,rt428,rt3,rt428,(66401283,4157090),(94478327,2878383),(140506792,1895444),(136769562,1951739),(148230304,1783780)],
quote90 11901 69254022128 6452971027 202924386 1260898 171036108 1525088 [rt2,rt0,rt2,rt1,rt1,(177347797,1472796),rt0,(119962809,2242895),rt0,(129973792,2054106),(80075596,3421953),rt0,rt3,rt1,rt2,rt1,rt3,(140159493,1900676),(240212065,1050269),(66469600,4152836),(37916673,7380684),(167900007,1559092),(208219537,1230987),(135764325,1966882),(147542587,1791636)] [rt615,rt615,rt615,rt615,rt615,rt615,(83051154,3298375),(83051154,3298375),(114984921,2339374),(114984921,2339374),(90024691,3032683),rt429,rt429,rt429,(116641402,2306685),rt429,rt429,rt429,(116641402,2306685),rt429,(57091408,4858039),(91596092,2978240),(137624557,1938860),(135764325,1966882),(147542587,1791636)],
quote90 11901 86364927871 5680990334 149096271 1773888 0 0 [rt1,rt2,rt0,rt0,rt3,rt2,rt3,(117894104,2282626),rt7,rt7,(78388653,3501997),rt2,(152321877,1737042),rt9,rt1,rt0,(161915715,1627451),(138438544,1926599),rt1,(65653454,4203651),(37478967,7468599),rt2,(207910839,1232731),(135693163,1967953),(147493902,1792192)] [rt616,rt616,rt616,rt616,rt616,rt616,(81618973,3356803),(81618973,3356803),(112562548,2397148),(112562548,2397148),(88128151,3098390),rt430,rt430,rt430,(115209222,2334191),rt430,rt430,rt430,(115209222,2334191),rt430,(56432351,4916198),(91392055,2985309),(137420520,1941934),(135693163,1967953),(147493902,1792192)],
quote90 11901 83827696092 5678656983 132025366 2023203 0 0 [rt0,rt1,rt0,rt6,rt2,(153733819,1720913),rt1,(106887807,2532493),rt1,(112667694,2394641),(69413477,3969545),rt0,(142247555,1869222),rt0,(196303684,1315750),rt0,rt3,(129282443,2064520),rt2,(61311243,4512557),(35150207,7971528),(164578497,1597034),(206268448,1242008),(135314555,1973657),(147234884,1795151)] [rt617,rt617,rt617,rt617,rt617,rt617,(73999229,3715729),(73999229,3715729),(99674602,2726466),(99674602,2726466),(78037843,3518643),rt431,rt431,rt431,(107589477,2515758),rt431,rt431,rt431,(107589477,2515758),rt431,(52925920,5248990),(90306503,3022919),(136334968,1958286),(135314555,1973657),(147234884,1795151)],
quote90 11901 93981934159 5351175738 165754379 1583602 0 0 [rt2,rt6,rt0,rt1,rt1,rt0,rt0,(142519252,1865130),rt0,(141451331,1881216),(87146797,3132389),rt0,rt2,rt1,rt0,rt0,(185875319,1402147),(147373238,1793570),rt6,(75368581,3645298),(39751415,7034979),(170102859,1533929),(211585472,1211974),(136062616,1962388),(147746658,1789305)] [rt202,rt202,rt202,rt202,rt202,rt202,(97974462,2775765),(97974462,2775765),rt202,rt202,(97974462,2775765),rt432,rt432,rt432,(132257401,2019708),rt432,rt432,rt432,(132257401,2019708),rt432,(59853992,4627800),(93820837,2901163),(139849302,1905348),(136062616,1962388),(147746658,1789305)],
quote90 11901 80344931026 6026267517 112033097 2409776 0 0 [rt2,rt3,rt1,rt2,rt3,rt290,rt0,rt88,rt0,rt646,rt647,rt0,rt3,rt2,(176153830,1482688),rt0,(135686052,1968061),(118559448,2269848),rt0,(55017864,5044164),(32422924,8654989),(161304030,1634438),rt1,rt20,rt618] [rt12,rt12,rt12,rt12,rt12,rt12,rt92,rt92,rt238,rt238,rt648,rt204,rt204,rt204,rt849,rt204,rt204,rt204,rt849,rt204,(48819430,5703635),rt228,rt53,rt20,rt618],
quote90 11901 103268548125 4563672649 202924386 1260898 0 0 [rt0,rt2,rt0,rt0,rt0,rt7,rt1,rt0,rt2,rt9,(127607249,2096078),rt9,rt7,rt2,rt2,rt1,rt1,rt2,rt2,(89465520,3052056),(50249558,5535038),rt0,rt1,(137769396,1936678),(148914325,1775967)] [rt2,rt2,rt2,rt2,rt2,rt2,(123404570,2176793),(123404570,2176793),rt0,rt0,(143461974,1850929),rt433,rt433,rt433,rt7,rt433,rt433,rt433,rt7,rt433,(75661122,3631417),(97345072,2794015),(143373537,1852261),(137769396,1936678),(148914325,1775967)],
quote90 11901 80344931026 6026267517 115464628 2329286 0 0 [rt2,rt1,rt1,rt298,rt153,rt237,rt154,rt88,(188642869,1379218),rt649,rt650,(215930506,1187430),(132474306,2016440),rt0,(176153830,1482688),rt3,(135686052,1968061),(120399974,2234499),rt3,(55017864,5044164),(32891043,8528945),(161866069,1628018),rt81,rt20,rt619] [rt12,rt12,rt12,rt12,rt12,rt12,rt92,rt92,rt239,rt239,rt651,rt204,rt204,rt204,rt849,rt204,rt204,rt204,rt849,rt204,(49524280,5619934),rt228,rt53,rt20,rt619],
quote90 11901 95549828326 4510509592 216967598 1181572 0 0 [rt2,rt2,rt0,rt1,rt2,rt0,rt7,(164232412,1600987),rt3,rt11,(116175612,2315631),rt2,rt3,rt2,rt0,rt7,rt2,rt2,rt6,(83934869,3262323),(47283428,5892710),rt2,(214825571,1193671),(137287165,1943942),(148584414,1779735)] [rt3,rt3,rt3,rt3,rt3,rt3,(113699341,2370036),(113699341,2370036),rt2,(166822905,1571396),(130609999,2044523),rt434,rt434,rt434,rt3,rt434,rt434,rt434,rt7,rt434,(71194998,3868853),(95218494,2855680),(141990874,1873089),(137287165,1943942),(148584414,1779735)],
quote90 0 136723901082 0 202924386 1260898 0 0 [rt1,rt0,rt1,rt0,rt6,rt1,rt6,rt1,rt2,rt1,rt2,rt1,rt3,rt1,rt1,rt0,rt0,rt6,rt2,(126763382,2112285),(70252683,3920307),rt1,rt1,(141021489,1887691),(151139194,1750552)] [rt620,rt620,rt620,rt620,rt620,rt620,(188855146,1377460),(188855146,1377460),rt0,rt6,rt1,rt435,rt435,rt435,rt1,rt435,rt435,rt435,rt0,rt435,(105779971,2558915),(106669537,2537698),(152698002,1732745),(141021489,1887691),(151139194,1750552)],
quote90 11901 86727616054 5561520818 154040751 1717407 0 0 [rt9,rt0,rt2,rt2,rt0,rt7,rt3,(121082007,2221400),rt1,(131455165,2031792),(80988256,3382534),rt0,rt9,rt1,rt3,rt0,rt3,rt9,rt3,(66911147,4125345),(38153478,7334907),(168184323,1555845),rt1,(135802824,1966302),(147568926,1791335)] [rt621,rt621,rt621,rt621,rt621,rt621,(83825984,3266765),(83825984,3266765),(116295459,2313329),(116295459,2313329),(91050745,2997134),rt436,rt436,rt436,(117416232,2291804),rt436,rt436,rt436,(117416232,2291804),rt436,(57447967,4826574),(91547231,2979933),(137734944,1937197),(135802824,1966302),(147568926,1791335)],
quote90 11901 80875293078 6005862316 112865825 2389915 0 0 [rt3,rt2,rt0,(232793576,1092174),rt0,(131423944,2032262),(191732788,1353619),(94534883,2876424),rt0,(96317342,2823816),(59340183,4668433),rt2,(130940633,2039542),rt0,(180699991,1445024),rt0,(139187825,1915312),(119006087,2261270),(203958388,1255057),(56437761,4915721),(32536522,8624402),(161440419,1632881),rt1,(134889624,1980057),(146944174,1798476)] [rt622,rt622,rt622,rt622,rt622,rt622,(65447205,4217414),(65447205,4217414),(85209809,3210310),(85209809,3210310),(66712979,4137683),rt437,rt437,rt437,(99037453,2744942),rt437,rt437,rt437,(99037453,2744942),rt437,(48990476,5683323),(89043320,3066683),(135116597,1976638),(134889624,1980057),(146944174,1798476)],
quote90 11901 81042996937 5999410061 114516912 2350536 0 0 [rt0,rt2,rt6,rt0,(202445879,1264863),(133346513,2003302),rt3,(95599405,2844634),rt3,(97726345,2782960),(60208256,4599784),rt1,(131915015,2024865),rt2,(182044650,1433884),rt1,(140223576,1899710),(119891659,2244261),rt1,(56857737,4878660),(32761758,8563755),(161710845,1629791),rt1,(134926242,1979506),(146969226,1798185)] [rt623,rt623,rt623,rt623,rt623,rt623,(66184182,4170607),(66184182,4170607),(86456322,3159456),(86456322,3159456),(67688907,4076920),rt438,rt438,rt438,(99774430,2723571),rt438,rt438,rt438,(99774430,2723571),rt438,(49329615,5643050),(89115071,3064197),(135221591,1975057),(134926242,1979506),(146969226,1798185)]]
private theorem success : checkAll p_31_31_23_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨8353942434138363,26933826157462684,24947253263263216,37618493832477896,20619907967267564,32764720161709484,34043545145943616,40279714186275896⟩,⟨8353940391134241,21358314534973872,20421802812315952,30418497647904800,17430754885649848,27102157817339816,27792756578590024,34456480202029208⟩,⟨8353939583841425,17651603757940544,15142112195756140,23230185626676608,13505645107755688,21450820931594928,19749210156093280,26484795236753888⟩,⟨8353939158040201,15489355849790688,15142111769954916,21349237891359000,13505644681954464,19603105197924120,19749209730292056,24918379675915312⟩,⟨8353938334547107,14979682405458274,14387869545137964,20247405526239400,13137664892467494,18868436546506408,18722078748994696,23686642313223896⟩,⟨5834904109772285,14979681297145002,13633627035500834,19588939027828488,11229363846692586,18369877214981836,17461154258216202,22636233887116776⟩,⟨4199272197528630,13198639990621140,11405413267565180,18272001029905712,9744538097708560,17533901381136422,14674700852745238,20677204893077948⟩,⟨24966173004,11037952181875916,9787261235602408,16623379289149894,9022054148643794,15663727475644016,14674700416234346,19236043812850812⟩,⟨17362082684,8597095681639626,5643775393863939,12990833881635292,6818646183227595,13827823512666016,12445248716125972,17941710118681758⟩,⟨12997556434,7542235081584917,5643771029337689,12089349948057344,6818641818701345,12904597292689010,12445244351599722,17267293312124124⟩,⟨12423685932,7542234507714415,5643770455467187,12089349374186842,5683609840900426,12904596718818508,12445243777729220,17267292738253622⟩,⟨10275183480,6458730960512743,5643768306964735,11165330667406398,5683607692397974,11869418129775354,11327365724179230,16576017836669000⟩,⟨3937084890,6458724622414153,4706603643978545,11165324329307808,5018129374614189,11611760021711876,9724729081507844,16318359728605524⟩]
private theorem credit : claim92 p_31_31_23_0_0 mn introIndices startCap (flat92 42302549873686512) qs92 = true := by decide +kernel
private theorem amount : price p_31_31_23_0_0 lg 42302549873686512 ≤ 76437745996579056 := by decide +kernel
theorem cert : Cert p_31_31_23_0_0 vx1 76437745996579056 := approve _ lg mn tickets _ success 42302549873686512 qs92 credit amount
theorem total : totalFee p_31_31_23_0_0 76437745996579056 ≤ 79836078813399816 := by decide +kernel
end p_31_31_23_0_0_v
namespace p_31_31_27_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx40,
vx0,
![0,0,6330258882,0],
vx0,
![0,97727288058,5590045122,0],
![552603681982,0,0,1215705391],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![125494625941,323637500609,142859844307,507189738],
![7839847422321,241187884548,0,643472030],
![35807613322984,108848725119,28877135481,0],
![0,617100685919,0,0],
vx34] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![881284924937,80588012146,13349718966,556239001]
  | some i => match i.val with
    | 1 => ![720380394524,55813574724,13372966986,223247959]
    | 3 => ![1311417764684,70163265909,23101339461,151540147]
    | 4 => ![1009386254068,69967457110,18030080267,152077669]
    | 5 => ![1075507869707,91521179540,17840461816,469882921]
    | 7 => ![971732525937,86080062091,15637136836,512199561]
    | 9 => ![1234961553937,95892341018,20517765226,435886821]
    | 10 => ![834646798937,80345720850,13094769386,562986998]
    | 12 => ![1689530003579,108777949152,26024145852,335672421]
    | 13 => ![860211695937,80345720850,13094769386,562986998]
    | 15 => ![1514342373257,95550628902,25208706231,438544021]
    | 16 => ![2636683185707,130544613601,44053359826,206788018]
    | 17 => ![1237699997747,85442482483,16638795286,517157721]
    | 18 => ![895615250937,80345720850,13094769386,562986998]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt0,rt1,rt2,(196661232,1312787),rt231,rt0,rt236,(206613950,1240057),(107922063,2507825),(66489739,4151582),rt6,(118406471,2272786),rt6,rt0,rt1,rt0,(107614347,2515164),rt0,(69296576,3976823),rt37,(207978396,1232349),(204176339,1253826),rt20,rt26] [rt30,rt30,rt30,rt30,rt30,rt30,rt31,rt31,rt500,rt500,rt31,rt112,rt112,rt112,rt501,rt112,rt112,rt112,rt501,rt112,rt38,rt7,(134952169,1979115),rt20,rt26],
quote90 11901 70162417767 6418021213 202924386 1260898 174016745 1500393 [rt1,rt3,rt1,rt1,rt0,rt3,rt2,(160425908,1644469),rt0,rt7,(108200211,2501191),rt7,(165225021,1589649),rt11,rt7,rt0,rt0,rt2,rt7,(95949651,2834478),(40491014,6902125),rt0,(214257554,1196880),(136520960,1955484),(148060227,1785723)] [rt624,rt624,rt624,rt624,rt624,rt624,rt253,rt253,rt502,rt502,rt253,rt113,rt113,rt113,(122521186,2193759),rt113,rt113,rt113,(122521186,2193759),rt113,(82143212,3335416),(119153274,2258443),(141615438,1878744),(136520960,1955484),(148060227,1785723)],
quote90 11901 69966671108 6425552413 237237834 1067070 173374459 1505715 [rt2,rt1,rt0,rt0,rt0,(169865741,1536638),rt0,(125208828,2142141),rt1,(141026957,1887609),(86885345,3141954),rt2,(141299827,1883498),rt0,rt2,rt0,rt0,(128421095,2080447),rt1,(82055790,3338983),(34960514,8016556),(214332125,1196459),(209002362,1226565),(135621816,1969028),(147445091,1792750)] [rt134,rt134,rt134,rt134,rt134,rt134,rt254,rt254,rt503,rt503,rt254,rt114,rt114,rt114,rt504,rt114,rt114,rt114,rt504,rt114,(70923612,3883671),(118363113,2273618),(138141972,1931066),(135621816,1969028),(147445091,1792750)],
quote90 11901 91520332292 5476202390 144363468 1837350 0 0 [rt0,rt3,rt3,rt0,rt2,rt7,rt9,(123892037,2167431),rt7,rt9,(86088367,3174467),rt2,(140405248,1896974),rt7,rt3,rt0,rt3,(127608052,2096062),rt0,(81536289,3360177),(34753725,8065642),rt2,(208805867,1227675),(135588196,1969535),(147422091,1793012)] [rt135,rt135,rt135,rt135,rt135,rt135,rt255,rt255,rt505,rt505,rt255,rt115,rt115,rt115,rt645,rt115,rt115,rt115,rt645,rt115,(70504103,3906579),(118233237,2276113),(138012097,1933023),(135588196,1969535),(147422091,1793012)],
quote90 11901 86079210478 5586595990 130433882 2047176 0 0 [rt2,rt2,rt1,rt1,rt1,rt2,rt1,(108591168,2491867),rt2,(127846135,2091490),(78764767,3484151),rt3,(132184762,2020802),rt1,rt3,rt0,rt0,(120136820,2239553),rt1,(75499781,3639073),(32853494,8539055),(211802367,1210749),(206522629,1240573),(135279258,1974188),(147210736,1795427)] [rt625,rt625,rt625,rt625,rt625,rt625,rt91,rt91,(113102630,2384267),(113102630,2384267),rt91,rt439,rt439,rt439,(98020467,2774431),rt439,rt439,rt439,(98020467,2774431),rt439,(66649147,4141657),(116724110,2305097),(136502970,1955755),(135279258,1974188),(147210736,1795427)],
quote90 11901 95891524810 5274793653 165766628 1583462 0 0 [rt0,rt0,rt0,rt0,rt0,rt0,rt2,(142484420,1865654),rt1,(157998363,1672199),(97341263,2794126),rt2,(153036231,1728882),rt2,rt0,rt1,(219176107,1169096),(139087789,1916819),rt6,(88871366,3072640),(37673478,7428238),(217589399,1178059),(211580275,1212003),(136062887,1962384),(147746844,1789303)] [rt136,rt136,rt136,rt136,rt136,rt136,rt256,rt256,rt507,rt507,rt256,rt116,rt116,rt116,rt508,rt116,rt116,rt116,rt508,rt116,(76427340,3595061),(119445613,2252828),(139845866,1905400),(136062887,1962384),(147746844,1789303)],
quote90 11901 80344931026 6026267517 112033097 2409776 0 0 [rt0,rt0,rt0,rt0,rt2,rt290,rt0,rt88,(214695374,1194407),(112143288,2407148),(69090395,3989661),rt1,(121325616,2216721),rt6,(219430430,1167660),rt0,rt380,(110267428,2451888),rt0,rt291,rt509,(208788563,1227773),rt81,rt20,rt618] [rt12,rt12,rt12,rt12,rt12,rt12,rt257,rt257,rt510,rt510,rt257,rt31,rt31,rt31,rt511,rt31,rt31,rt31,rt511,rt31,rt512,rt244,rt53,rt20,rt618],
quote90 11901 108777162864 4322095407 226782549 1126129 0 0 [rt3,rt1,rt0,rt0,rt0,rt7,rt0,rt2,rt3,rt3,(129420911,2062435),rt11,rt2,rt7,rt9,rt0,rt2,rt0,rt3,(103957341,2602385),(45997081,6059834),rt0,rt0,(137416132,1942000),(148672645,1778727)] [rt626,rt626,rt626,rt626,rt626,rt626,(107724055,2512548),(107724055,2512548),rt2,(185842553,1402418),(107724055,2512548),rt440,rt440,rt440,rt9,rt440,rt440,rt440,(140184328,1900301),rt440,(93313247,2918748),(123019520,2184188),(143617360,1848589),(137416132,1942000),(148672645,1778727)],
quote90 11901 80344931026 6026267517 115464628 2329286 0 0 [rt1,rt1,rt1,rt0,rt153,rt237,rt0,rt88,rt1,(115071685,2337305),(70894552,3885258),rt6,(123350720,2177828),rt6,rt0,rt2,rt2,(112107954,2407991),rt2,rt291,rt513,(209350602,1224598),rt81,rt20,rt619] [rt12,rt12,rt12,rt12,rt12,rt12,rt258,rt258,rt514,rt514,rt258,rt31,rt31,rt31,rt515,rt31,rt31,rt31,rt515,rt31,rt516,rt244,rt53,rt20,rt619],
quote90 11901 95549828326 4510509592 202924386 1260898 0 0 [rt2,rt0,rt2,rt0,rt3,rt2,rt9,rt2,rt7,rt3,(117057625,2298691),rt2,(175167160,1490862),rt11,rt1,rt2,rt0,(159201600,1658455),rt0,(101723260,2667061),(42789219,6525921),rt1,rt1,(136894601,1949856),(148315847,1782803)] [rt3,rt3,rt3,rt3,rt3,rt3,(97433420,2791454),(97433420,2791454),rt3,rt3,(97433420,2791454),rt441,rt441,rt441,(129893693,2055313),rt441,rt441,rt441,(129893693,2055313),rt441,(86805529,3145210),(119350841,2254648),(143058840,1857002),(136894601,1949856),(148315847,1782803)],
quote90 0 130543750966 0 250671290 991188 0 0 [rt0,rt2,rt0,rt2,rt6,rt0,rt6,rt1,rt1,rt0,(196263049,1316086),rt1,rt0,rt6,rt1,rt0,rt3,rt0,rt2,(153352447,1725270),(63340395,4365778),(248405951,1003984),(235969492,1074234),(140235796,1899526),(150601674,1756692)] [rt1,rt1,rt1,rt1,rt1,rt1,rt259,rt259,rt6,rt6,rt259,rt117,rt117,rt117,rt0,rt117,rt117,rt117,(195820670,1319751),rt117,(128497240,2078985),(129056610,2068242),(155966137,1695413),(140235796,1899526),(150601674,1756692)],
quote90 11901 85441643340 5614082058 152649423 1733300 0 0 [rt7,rt0,rt3,rt0,rt1,rt3,rt0,(115547127,2327701),rt0,rt3,(97534520,2788522),rt1,rt3,rt0,rt2,rt2,rt2,rt9,rt9,(78244050,3508859),(37723621,7418004),rt3,rt0,(136071040,1962261),(147752421,1789239)] [rt627,rt627,rt627,rt627,rt627,rt627,(79994122,3425819),(79994122,3425819),(140055143,1902247),(140055143,1902247),(81183279,3374578),rt442,rt442,rt442,(113643552,2371366),rt442,rt442,rt442,(113643552,2371366),rt442,(76529066,3590234),(116547278,2308493),(137189038,1945421),(136071040,1962261),(147752421,1789239)],
quote90 11901 80344931026 6026267517 120135427 2239580 0 0 [rt2,rt0,rt2,rt298,rt2,(139983608,1903325),rt154,rt88,(228065671,1118881),(119127085,2258946),(73393045,3748829),rt6,(126155191,2123965),rt0,rt1,rt1,rt380,(114656813,2347200),rt0,rt291,(31459711,8924041),(210128944,1220201),rt81,rt20,(147055711,1797198)] [rt12,rt12,rt12,rt12,rt12,rt12,(61089018,4530131),(61089018,4530131),(105389081,2568238),(105389081,2568238),(61089018,4530131),rt31,rt31,rt31,(93549291,2910571),rt31,rt31,rt31,(93549291,2910571),rt31,(63821610,4331890),rt244,rt53,rt20,(147055711,1797198)],
quote90 11901 80587223080 6016945549 118293275 2274960 0 0 [rt1,rt0,(272443184,914664),rt1,rt0,(137743811,1937064),rt0,(92706321,2939776),rt1,(117485593,2290472),(72381738,3804051),rt6,(125020034,2145767),rt6,rt0,rt0,(170743362,1527513),(113625119,2371806),rt2,(69232883,3980789),(31197310,8999075),rt1,(204152247,1253962),(134936072,1979358),(147026525,1797531)] [rt628,rt628,rt628,rt628,rt628,rt628,(60247252,4596700),(60247252,4596700),rt9,rt9,(60247252,4596700),rt443,rt443,rt443,(92707525,2939734),rt443,rt443,rt443,(92707525,2939734),rt443,(63289284,4369377),(115157386,2335261),(134936246,1979355),(134936072,1979358),(147026525,1797531)]]
private theorem success : checkAll p_31_31_27_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨8353937896167015,26933821619491332,24947248725291868,37618489294506544,20619903429296212,32764715623738132,34043540607972272,40279709648304544⟩,⟨8353929845986597,21358303989826224,20421792267168312,30418487102757160,17430744340502204,27102147272192176,27792746033442384,34456469656881568⟩,⟨8353928926437483,17651593100536600,15142101538352196,23230174969272668,13505634450351748,21450810274190992,19749199498689364,26484784579349944⟩,⟨8353928750417483,15489345442167968,15142101362332196,21349227483736280,13505634274331748,19603094790301404,19749199322669364,24918369268292600⟩,⟨8353928329899231,14979672400810396,14387859540490086,20247395521591520,13137654887819620,18868426541858536,18722068744346836,23686632308576032⟩,⟨5550534386618282,14979668058823976,13633613797179808,19588925789507460,11316844911397086,18369863976660816,17461141019895196,22636220648795760⟩,⟨4199263744925562,13172962197143554,11324160105009828,18271992577302636,9744529645105506,17533892928533354,14674692400142172,20677196440474880⟩,⟨16428570112,11018437338620126,9655367297742446,16603864445894116,8990644325265405,15663718938041126,14674691878631456,19236035275247920⟩,⟨13973213464,8518375174670271,5689223242650104,12956913213898508,6818642794358375,14030835131742350,12419882750284240,17937955517186982⟩,⟨11720594934,7473175228621458,5689220990031574,12065169860513302,6818640541739845,13033475932178416,12419880497665710,17260889121390202⟩,⟨9911589012,7473173419615536,5689219181025652,12065168051507380,5643991141603369,13033474123172494,12419878688659788,17260887312384280⟩,⟨5271976978,6401841144237463,5689214541413618,11151128783609504,5643986501991335,11817604286642504,11333195771427974,16566891926014542⟩,⟨3483090338,6401839355350823,4749291122462378,11151126994722864,5027045900101426,11559709014784194,9776333539473466,16308996654156232⟩]
private theorem credit : claim92 p_31_31_27_0_0 mn introIndices startCap (flat92 42302552101369416) qs92 = true := by decide +kernel
private theorem amount : price p_31_31_27_0_0 lg 42302552101369416 ≤ 75912168659962365 := by decide +kernel
theorem cert : Cert p_31_31_27_0_0 vx1 75912168659962365 := approve _ lg mn tickets _ success 42302552101369416 qs92 credit amount
theorem total : totalFee p_31_31_27_0_0 75912168659962365 ≤ 79310501476783125 := by decide +kernel
end p_31_31_27_0_0_v
namespace p_31_31_30_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx14,
vx0,
![0,0,3083180592,0],
![0,2957592405,0,0],
![0,0,5464308396,0],
![489129651610,128604046259,0,1724128195],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![333332987647,314004210955,146232659323,776085426],
![7839847422321,241187884548,0,0],
![35807613322984,85022747439,28877135481,0],
![0,640926663599,0,0],
vx34] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![864300252938,80345735863,13094769386,562986998]
  | some i => match i.val with
    | 1 => ![720380394525,55813574722,13372966986,223247960]
    | 3 => ![1314649459099,70204972666,23038703990,151425714]
    | 4 => ![1013165737992,70165306054,17970435006,151534390]
    | 5 => ![1078339255098,91349881345,17771107580,471214442]
    | 7 => ![962554101288,86548961613,15827017766,508552482]
    | 9 => ![1199220190938,90071530730,19800757681,481157042]
    | 10 => ![834646798938,80345735863,13094769386,562986998]
    | 12 => ![1447092211938,102909028892,23962650226,381317862]
    | 13 => ![860211695938,80345735863,13094769386,562986998]
    | 15 => ![1280085435938,95423675517,21124872096,439532442]
    | 16 => ![1883118479478,124456641726,31283744916,223323482]
    | 17 => ![1341871485451,86176457309,19217895562,511449122]
    | 18 => ![797795296750,80488661664,13094769386,562986998]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt1,rt6,rt1,rt2,rt231,rt2,rt236,rt3,rt521,rt522,rt1,rt723,rt1,(192284662,1349047),rt1,(148111152,1785141),rt724,rt0,(60055987,4611826),rt37,(207978396,1232349),(204176339,1253826),rt20,rt26] [rt30,rt30,rt30,rt30,rt30,rt30,rt155,rt155,rt30,rt30,rt155,rt80,rt80,rt80,rt294,rt80,rt80,rt80,rt294,rt80,rt38,rt7,(134952169,1979115),rt20,rt26],
quote90 11901 70204114825 6416416951 250545726 991897 174153561 1499260 [rt0,rt0,rt1,rt2,rt1,rt9,rt1,(159990942,1649438),rt0,rt7,(98240234,2768058),rt2,(149017250,1774791),rt9,rt2,rt2,rt2,(135435116,1971841),rt2,(86537459,3156146),(40550185,6891496),rt0,rt1,(136530580,1955339),(148066809,1785648)] [rt629,rt629,rt629,rt629,rt629,rt629,rt260,rt260,rt523,rt523,rt260,rt118,rt118,rt118,rt3,rt118,rt118,rt118,rt3,rt118,(82263252,3330519),(119164839,2258221),(141572537,1879390),(136530580,1955339),(148066809,1785648)],
quote90 11901 70164523262 6417940205 236453031 1071503 174023653 1500336 [rt0,rt1,rt1,rt2,rt0,rt0,rt2,(124794626,2150096),rt0,(124923324,2147624),(76964052,3569594),rt1,(125135477,2143550),rt0,rt1,rt0,rt2,(113730040,2369303),rt6,(72651790,3789305),(35029723,8000128),(214415219,1195989),rt1,(135633067,1968859),(147452789,1792662)] [rt137,rt137,rt137,rt137,rt137,rt137,rt524,rt524,rt525,rt525,(86526548,3156591),rt119,rt119,rt119,rt526,rt119,rt119,rt119,rt526,rt119,(71064013,3876005),(118322260,2274403),(138101120,1931682),(135633067,1968859),(147452789,1792662)],
quote90 11901 91349061543 5483005772 144743507 1831625 0 0 [rt0,rt0,rt2,rt1,rt1,rt2,rt2,(123410410,2176681),rt3,(123521091,2174555),(76100150,3610586),rt11,(124165777,2162174),rt3,rt2,rt0,rt0,(112848724,2390323),rt0,(72105688,3819125),(34805569,8053336),rt2,(208733997,1228081),(135596625,1969408),(147427857,1792947)] [rt138,rt138,rt138,rt138,rt138,rt138,rt527,rt527,rt528,rt528,(85555310,3196214),rt120,rt120,rt120,rt11,rt120,rt120,rt120,rt731,rt120,(70609277,3900836),(118185734,2277025),(137964594,1933738),(135596625,1969408),(147427857,1792947)],
quote90 11901 86548122507 5567422891 129201873 2065734 0 0 [rt2,rt2,rt2,rt6,rt1,(150446069,1758469),(222915691,1147972),(109909786,2460418),rt2,(110258184,2452108),(67929001,4061971),rt1,(114993948,2339159),rt3,rt0,rt2,rt2,(104512858,2589136),rt0,(66779414,4133547),(32685427,8584308),rt1,rt1,(135251934,1974600),(147192042,1795640)] [rt139,rt139,rt139,rt139,rt139,rt139,rt529,rt529,rt530,rt530,(76368926,3597833),rt121,rt121,rt121,rt531,rt121,rt121,rt121,rt531,rt121,(66308194,4162886),(116854166,2302599),(136633026,1953796),(135251934,1974600),(147192042,1795640)],
quote90 11901 90070685530 5507622528 160969133 1638264 0 0 [rt1,rt1,rt1,rt1,rt0,rt2,rt2,(137505201,1940658),rt3,(137367702,1942729),(84630913,3233927),rt0,(133741262,1997356),rt0,rt0,rt0,(191542170,1355198),(121551453,2212384),rt6,(77666372,3536269),(37019018,7564037),(216803633,1182498),(210837262,1216200),(135956486,1963987),(147674051,1790134)] [rt7,rt7,rt7,rt7,rt7,rt7,(95145988,2857782),(95145988,2857782),(121526149,2212870),(121526149,2212870),(95145988,2857782),rt444,rt444,rt444,(133953482,1994159),rt444,rt444,rt444,(133953482,1994159),rt444,(75099653,3658059),(117831169,2283835),(139354765,1912797),(135956486,1963987),(147674051,1790134)],
quote90 11901 80344931026 6026267517 112033097 2409776 0 0 [rt0,rt1,rt2,rt0,rt153,rt3,rt0,rt88,rt0,rt646,rt647,rt0,(104861868,2580812),rt0,rt295,rt2,rt296,(95304263,2853193),rt1,rt297,rt509,(208788563,1227773),rt0,rt20,rt618] [rt12,rt12,rt12,rt12,rt12,rt12,rt92,rt92,rt238,rt238,rt648,rt39,rt39,rt39,rt191,rt39,rt39,rt39,rt191,rt39,rt512,rt244,rt53,rt20,rt618],
quote90 11901 102908172845 4579476707 194240545 1332842 0 0 [rt2,rt1,rt2,rt1,rt2,rt3,rt3,(166407234,1576144),rt0,rt3,(102123645,2655451),rt3,rt7,rt9,rt3,rt1,rt2,(139396811,1912164),rt11,(89068818,3065800),(41557801,6723321),rt0,rt0,(136694398,1952872),(148178882,1784368)] [rt630,rt630,rt630,rt630,rt630,rt630,(114812128,2343495),(114812128,2343495),(146644919,1802983),(146644919,1802983),(114812128,2343495),rt445,rt445,rt445,rt2,rt445,rt445,rt445,rt2,rt445,(84307380,3247126),(121391721,2215452),(142205377,1869858),(136694398,1952872),(148178882,1784368)],
quote90 11901 80344931026 6026267517 115464628 2329286 0 0 [rt0,rt381,rt3,rt1,rt153,rt237,rt154,rt88,rt2,rt649,rt650,(232712413,1092633),(106886971,2532513),rt0,rt295,rt2,rt296,(97144789,2799823),rt1,rt297,rt513,(209350602,1224598),rt1,rt20,rt619] [rt12,rt12,rt12,rt12,rt12,rt12,rt92,rt92,rt239,rt239,rt651,rt39,rt39,rt39,rt191,rt39,rt39,rt39,rt191,rt39,rt516,rt244,rt53,rt20,rt619],
quote90 11901 95422832496 4516575337 171823520 1518564 0 0 [rt1,rt1,rt0,rt1,rt0,rt0,rt9,(146700442,1802147),rt2,rt3,(90337700,3021838),rt1,(140146932,1900865),rt9,rt0,rt9,rt2,(127373281,2100571),rt1,(81294084,3370058),(38499740,7267970),rt0,(212209401,1208449),rt20,(147838746,1788253)] [rt631,rt631,rt631,rt631,rt631,rt631,(101561823,2671743),(101561823,2671743),(129720837,2057917),(129720837,2057917),(101561823,2671743),rt446,rt446,rt446,rt7,rt446,rt446,rt446,rt9,rt446,(78103560,3515525),(119315618,2255325),(140261693,1899136),rt20,(147838746,1788253)],
quote90 0 124455814432 0 250671290 991188 0 0 [rt6,rt0,rt6,rt0,rt36,rt1,rt6,rt0,rt0,rt0,rt3,rt1,rt2,rt0,rt6,rt2,rt2,rt0,rt1,(109126612,2479096),(49541876,5617845),(231838991,1097567),rt1,(137992443,1933319),(149066919,1774223)] [rt632,rt632,rt632,rt632,rt632,rt632,(149406405,1770345),(149406405,1770345),rt0,(190830799,1361092),(149406405,1770345),rt447,rt447,rt447,(188213899,1382772),rt447,rt447,rt447,rt3,rt447,(100504493,2702402),(127368085,2100671),(147219825,1795323),(137992443,1933319),(149066919,1774223)],
quote90 11901 86175633844 5584081848 176310898 1481387 0 0 [rt7,rt2,rt9,rt1,rt3,rt3,rt1,(133457549,2001629),rt0,rt3,rt11,rt0,rt7,rt0,rt9,rt1,rt3,rt7,rt9,(76069491,3612041),(39631108,7056590),rt0,rt3,(136381157,1957590),(147964583,1786815)] [rt9,rt9,rt9,rt9,rt9,rt9,(92393666,2950608),(92393666,2950608),(135982109,1963601),(135982109,1963601),(106463936,2542602),rt448,rt448,rt448,(133487363,2001180),rt448,rt448,rt448,(133487363,2001180),rt448,(80398740,3406620),(116750854,2304583),(138955545,1918811),(136381157,1957590),(147964583,1786815)],
quote90 11901 80487832158 6020769525 107086614 2527751 0 0 [rt0,rt0,rt0,rt1,rt0,rt231,rt154,rt88,(174955105,1492619),rt521,rt522,rt2,rt723,rt0,rt295,rt0,rt296,rt724,(214279725,1196755),rt297,rt37,rt1,rt81,rt20,rt26] [rt12,rt12,rt12,rt12,rt12,rt12,rt92,rt92,rt30,rt30,rt155,rt80,rt80,rt80,rt294,rt80,rt80,rt80,rt294,rt80,rt38,rt244,rt53,rt20,rt26],
quote90 11901 80344931026 6026267517 116013424 2318746 0 0 [rt3,rt0,rt6,rt1,rt0,(135089092,1977053),rt2,rt88,rt0,(99003437,2745928),(60995060,4537561),rt1,(107210841,2524788),rt0,rt295,rt0,rt296,(97439140,2791288),rt0,rt297,(30886300,9091774),rt1,rt81,rt20,(146991933,1797926)] [rt12,rt12,rt12,rt12,rt12,rt12,rt92,rt92,(87586138,3117168),(87586138,3117168),(68573469,4021845),rt39,rt39,rt39,rt191,rt39,rt39,rt39,rt191,rt39,(62658344,4413809),rt244,rt53,rt20,(146991933,1797926)]]
private theorem success : checkAll p_31_31_30_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨10303433292088942,28883317015413260,26896744121213800,39567984690428472,22569398825218140,34714211019660064,35993036003894196,42229205044226472⟩,⟨10303422122704902,23307796266544512,22371284543886616,32367979379475468,19380236617220512,29051639548910480,29742238310160684,36405961933599880⟩,⟨10303421802486526,19601085976585632,17091594414401240,25179667845321708,15455127326400792,23400303150240032,21698692374738392,28434277455398992⟩,⟨10303421338873544,17438838030624020,17091593950788258,23298720072192344,15455126862787810,21552587378757456,21698691911125408,26867861856748664⟩,⟨10303420783884690,16929164854795848,16337351994475546,22196887975576980,15087147341805080,20817918995843992,20671561198332288,25636124762561484⟩,⟨8140434088590399,16929157708936400,15583103447292242,21538415439619892,13069285314783462,20319353626773244,19410630670007616,24585710298908184⟩,⟨6148752033189679,16269900768380826,13456622693805296,20221480865566760,10872884231810214,19483381216797476,16624180688406296,22626684728739004⟩,⟨3754682947211645,13839874234174326,12429195328986920,18597277007428456,10184543305832244,17416051955949950,16624173547497436,21185516944113900⟩,⟨10283606208,9097896807121060,10694292353762200,17645795953907966,6149682537898895,15247569061413746,14443563414423094,19895887391130008⟩,⟨7242525238,7981588671130292,10694289312681230,16792847685815246,6149679496817925,14131260925422978,14443560373342124,19226887543091136⟩,⟨7035645324,7981588464250378,10694289105801316,16792847478935332,6149679289938011,14131260718543064,14443560166462210,19226887336211224⟩,⟨3972840972,6803474785578880,5723692212328688,15918575558443956,6048828946473462,12987044933456170,11772517185961178,18541162546275020⟩,⟨3870361276,6803474683099184,5723692109848992,12527162922586902,5760789559535075,12692589109648982,11484477799022792,18416277349136700⟩]
private theorem credit : claim92 p_31_31_30_0_0 mn introIndices startCap (flat92 44252047502208080) qs92 = true := by decide +kernel
private theorem amount : price p_31_31_30_0_0 lg 44252047502208080 ≤ 77177260749897536 := by decide +kernel
theorem cert : Cert p_31_31_30_0_0 vx1 77177260749897536 := approve _ lg mn tickets _ success 44252047502208080 qs92 credit amount
theorem total : totalFee p_31_31_30_0_0 77177260749897536 ≤ 80575593566718296 := by decide +kernel
end p_31_31_30_0_0_v

end
end Band78A1.Early80

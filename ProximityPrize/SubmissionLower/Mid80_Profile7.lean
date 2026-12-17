import ProximityPrize.SubmissionLower.Mid80_Profile3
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

section Prof_pk2_21_16_0_0
def pk2_21_16_0_0 : Profile := ⟨HS161, ML369, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk2_21_16_0_0_seedTab (i : ℕ) : Mass := ML370.getD i (fun _ => 0)
private theorem pk2_21_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_16_0_0.cutWeight 0) i k = pk2_21_16_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_16_0_0.cutWeight 0) pk2_21_16_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_16_0_0_seedLimit_eq : pk2_21_16_0_0.seedLimit = (15816469052 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_16_0_0.cutWeight 0) pk2_21_16_0_0.history pk2_21_16_0_0_seedTab pk2_21_16_0_0_seedRun]; decide +kernel
private def pk2_21_16_0_0_pointTab (i : ℕ) : Mass := ML371.getD i (fun _ => 0)
private theorem pk2_21_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_16_0_0.cutWeight 2) i k = pk2_21_16_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_16_0_0.cutWeight 2) pk2_21_16_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_16_0_0_pointLimit_eq : pk2_21_16_0_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_16_0_0.cutWeight 2) (fun _ => pk2_21_16_0_0.initialMass) pk2_21_16_0_0_pointTab pk2_21_16_0_0_pointRun]; decide +kernel
theorem pk2_21_16_0_0_valid : pk2_21_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_16_0_0 W33 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_16_0_0
section Prof_pk2_21_17_0_0
def pk2_21_17_0_0 : Profile := ⟨HS255, ML504, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk2_21_17_0_0_seedTab (i : ℕ) : Mass := ML370.getD i (fun _ => 0)
private theorem pk2_21_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_17_0_0.cutWeight 0) i k = pk2_21_17_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_17_0_0.cutWeight 0) pk2_21_17_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_17_0_0_seedLimit_eq : pk2_21_17_0_0.seedLimit = (15759501932 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_17_0_0.cutWeight 0) pk2_21_17_0_0.history pk2_21_17_0_0_seedTab pk2_21_17_0_0_seedRun]; decide +kernel
private def pk2_21_17_0_0_pointTab (i : ℕ) : Mass := ML371.getD i (fun _ => 0)
private theorem pk2_21_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_17_0_0.cutWeight 2) i k = pk2_21_17_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_17_0_0.cutWeight 2) pk2_21_17_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_17_0_0_pointLimit_eq : pk2_21_17_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_17_0_0.cutWeight 2) (fun _ => pk2_21_17_0_0.initialMass) pk2_21_17_0_0_pointTab pk2_21_17_0_0_pointRun]; decide +kernel
theorem pk2_21_17_0_0_valid : pk2_21_17_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_17_0_0 W33 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_17_0_0
section Prof_pk2_21_17_16_0
def pk2_21_17_16_0 : Profile := ⟨HS348, ML617, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def pk2_21_17_16_0_seedTab (i : ℕ) : Mass := ML499.getD i (fun _ => 0)
private theorem pk2_21_17_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_17_16_0.cutWeight 0) i k = pk2_21_17_16_0_seedTab i k := running_eq_table_fast 25 (pk2_21_17_16_0.cutWeight 0) pk2_21_17_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_17_16_0_seedLimit_eq : pk2_21_17_16_0.seedLimit = (15734148740 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_17_16_0.cutWeight 0) pk2_21_17_16_0.history pk2_21_17_16_0_seedTab pk2_21_17_16_0_seedRun]; decide +kernel
private def pk2_21_17_16_0_pointTab (i : ℕ) : Mass := ML500.getD i (fun _ => 0)
private theorem pk2_21_17_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_17_16_0.cutWeight 2) i k = pk2_21_17_16_0_pointTab i k := running_eq_table_fast 25 (pk2_21_17_16_0.cutWeight 2) pk2_21_17_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_17_16_0_pointLimit_eq : pk2_21_17_16_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_17_16_0.cutWeight 2) (fun _ => pk2_21_17_16_0.initialMass) pk2_21_17_16_0_pointTab pk2_21_17_16_0_pointRun]; decide +kernel
theorem pk2_21_17_16_0_valid : pk2_21_17_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_17_16_0 W33 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_17_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_17_16_0
section Prof_pk2_21_1_0_0
def pk2_21_1_0_0 : Profile := ⟨HS68, ML188, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def pk2_21_1_0_0_seedTab (i : ℕ) : Mass := ML186.getD i (fun _ => 0)
private theorem pk2_21_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_1_0_0.cutWeight 0) i k = pk2_21_1_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_1_0_0.cutWeight 0) pk2_21_1_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_1_0_0_seedLimit_eq : pk2_21_1_0_0.seedLimit = (15798766256 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_1_0_0.cutWeight 0) pk2_21_1_0_0.history pk2_21_1_0_0_seedTab pk2_21_1_0_0_seedRun]; decide +kernel
private def pk2_21_1_0_0_pointTab (i : ℕ) : Mass := ML187.getD i (fun _ => 0)
private theorem pk2_21_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_1_0_0.cutWeight 2) i k = pk2_21_1_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_1_0_0.cutWeight 2) pk2_21_1_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_1_0_0_pointLimit_eq : pk2_21_1_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_1_0_0.cutWeight 2) (fun _ => pk2_21_1_0_0.initialMass) pk2_21_1_0_0_pointTab pk2_21_1_0_0_pointRun]; decide +kernel
theorem pk2_21_1_0_0_valid : pk2_21_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_1_0_0 W33 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_1_0_0
section Prof_pk2_21_20_0_0
def pk2_21_20_0_0 : Profile := ⟨HS162, ML372, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk2_21_20_0_0_seedTab (i : ℕ) : Mass := ML373.getD i (fun _ => 0)
private theorem pk2_21_20_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_20_0_0.cutWeight 0) i k = pk2_21_20_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_20_0_0.cutWeight 0) pk2_21_20_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_20_0_0_seedLimit_eq : pk2_21_20_0_0.seedLimit = (14164947832 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_0_0.cutWeight 0) pk2_21_20_0_0.history pk2_21_20_0_0_seedTab pk2_21_20_0_0_seedRun]; decide +kernel
private def pk2_21_20_0_0_pointTab (i : ℕ) : Mass := ML374.getD i (fun _ => 0)
private theorem pk2_21_20_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_20_0_0.cutWeight 2) i k = pk2_21_20_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_20_0_0.cutWeight 2) pk2_21_20_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_20_0_0_pointLimit_eq : pk2_21_20_0_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_0_0.cutWeight 2) (fun _ => pk2_21_20_0_0.initialMass) pk2_21_20_0_0_pointTab pk2_21_20_0_0_pointRun]; decide +kernel
theorem pk2_21_20_0_0_valid : pk2_21_20_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_20_0_0 W32 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_20_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_20_0_0
section Prof_pk2_21_20_16_0
def pk2_21_20_16_0 : Profile := ⟨HS256, ML505, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def pk2_21_20_16_0_seedTab (i : ℕ) : Mass := ML183.getD i (fun _ => 0)
private theorem pk2_21_20_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_20_16_0.cutWeight 0) i k = pk2_21_20_16_0_seedTab i k := running_eq_table_fast 25 (pk2_21_20_16_0.cutWeight 0) pk2_21_20_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_20_16_0_seedLimit_eq : pk2_21_20_16_0.seedLimit = (14139594640 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_16_0.cutWeight 0) pk2_21_20_16_0.history pk2_21_20_16_0_seedTab pk2_21_20_16_0_seedRun]; decide +kernel
private def pk2_21_20_16_0_pointTab (i : ℕ) : Mass := ML184.getD i (fun _ => 0)
private theorem pk2_21_20_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_20_16_0.cutWeight 2) i k = pk2_21_20_16_0_pointTab i k := running_eq_table_fast 25 (pk2_21_20_16_0.cutWeight 2) pk2_21_20_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_20_16_0_pointLimit_eq : pk2_21_20_16_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_16_0.cutWeight 2) (fun _ => pk2_21_20_16_0.initialMass) pk2_21_20_16_0_pointTab pk2_21_20_16_0_pointRun]; decide +kernel
theorem pk2_21_20_16_0_valid : pk2_21_20_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_20_16_0 W32 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_20_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_20_16_0
section Prof_pk2_21_20_20_0
def pk2_21_20_20_0 : Profile := ⟨HS349, ML618, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def pk2_21_20_20_0_seedTab (i : ℕ) : Mass := ML376.getD i (fun _ => 0)
private theorem pk2_21_20_20_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_20_20_0.cutWeight 0) i k = pk2_21_20_20_0_seedTab i k := running_eq_table_fast 25 (pk2_21_20_20_0.cutWeight 0) pk2_21_20_20_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_20_20_0_seedLimit_eq : pk2_21_20_20_0.seedLimit = (11760570752 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_20_0.cutWeight 0) pk2_21_20_20_0.history pk2_21_20_20_0_seedTab pk2_21_20_20_0_seedRun]; decide +kernel
private def pk2_21_20_20_0_pointTab (i : ℕ) : Mass := ML377.getD i (fun _ => 0)
private theorem pk2_21_20_20_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_20_20_0.cutWeight 2) i k = pk2_21_20_20_0_pointTab i k := running_eq_table_fast 25 (pk2_21_20_20_0.cutWeight 2) pk2_21_20_20_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_20_20_0_pointLimit_eq : pk2_21_20_20_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_20_0.cutWeight 2) (fun _ => pk2_21_20_20_0.initialMass) pk2_21_20_20_0_pointTab pk2_21_20_20_0_pointRun]; decide +kernel
theorem pk2_21_20_20_0_valid : pk2_21_20_20_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_20_20_0 W59 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_20_20_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_20_20_0
section Prof_pk2_21_21_17_0
def pk2_21_21_17_0 : Profile := ⟨HS69, ML189, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def pk2_21_21_17_0_seedTab (i : ℕ) : Mass := ML183.getD i (fun _ => 0)
private theorem pk2_21_21_17_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_21_17_0.cutWeight 0) i k = pk2_21_21_17_0_seedTab i k := running_eq_table_fast 25 (pk2_21_21_17_0.cutWeight 0) pk2_21_21_17_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_21_17_0_seedLimit_eq : pk2_21_21_17_0.seedLimit = (14120605600 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_21_17_0.cutWeight 0) pk2_21_21_17_0.history pk2_21_21_17_0_seedTab pk2_21_21_17_0_seedRun]; decide +kernel
private def pk2_21_21_17_0_pointTab (i : ℕ) : Mass := ML184.getD i (fun _ => 0)
private theorem pk2_21_21_17_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_21_17_0.cutWeight 2) i k = pk2_21_21_17_0_pointTab i k := running_eq_table_fast 25 (pk2_21_21_17_0.cutWeight 2) pk2_21_21_17_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_21_17_0_pointLimit_eq : pk2_21_21_17_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_21_17_0.cutWeight 2) (fun _ => pk2_21_21_17_0.initialMass) pk2_21_21_17_0_pointTab pk2_21_21_17_0_pointRun]; decide +kernel
theorem pk2_21_21_17_0_valid : pk2_21_21_17_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_21_17_0 W34 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_21_17_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_21_17_0
section Prof_pk2_21_21_21_0
def pk2_21_21_21_0 : Profile := ⟨HS163, ML375, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def pk2_21_21_21_0_seedTab (i : ℕ) : Mass := ML376.getD i (fun _ => 0)
private theorem pk2_21_21_21_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_21_21_0.cutWeight 0) i k = pk2_21_21_21_0_seedTab i k := running_eq_table_fast 25 (pk2_21_21_21_0.cutWeight 0) pk2_21_21_21_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_21_21_0_seedLimit_eq : pk2_21_21_21_0.seedLimit = (11741581712 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_21_21_0.cutWeight 0) pk2_21_21_21_0.history pk2_21_21_21_0_seedTab pk2_21_21_21_0_seedRun]; decide +kernel
private def pk2_21_21_21_0_pointTab (i : ℕ) : Mass := ML377.getD i (fun _ => 0)
private theorem pk2_21_21_21_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_21_21_0.cutWeight 2) i k = pk2_21_21_21_0_pointTab i k := running_eq_table_fast 25 (pk2_21_21_21_0.cutWeight 2) pk2_21_21_21_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_21_21_0_pointLimit_eq : pk2_21_21_21_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_21_21_0.cutWeight 2) (fun _ => pk2_21_21_21_0.initialMass) pk2_21_21_21_0_pointTab pk2_21_21_21_0_pointRun]; decide +kernel
theorem pk2_21_21_21_0_valid : pk2_21_21_21_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_21_21_0 W59 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_21_21_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_21_21_0
section Prof_pk2_21_21_4_0
def pk2_21_21_4_0 : Profile := ⟨HS257, ML506, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk2_21_21_4_0_seedTab (i : ℕ) : Mass := ML367.getD i (fun _ => 0)
private theorem pk2_21_21_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_21_4_0.cutWeight 0) i k = pk2_21_21_4_0_seedTab i k := running_eq_table_fast 25 (pk2_21_21_4_0.cutWeight 0) pk2_21_21_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_21_4_0_seedLimit_eq : pk2_21_21_4_0.seedLimit = (11766934904 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_21_4_0.cutWeight 0) pk2_21_21_4_0.history pk2_21_21_4_0_seedTab pk2_21_21_4_0_seedRun]; decide +kernel
private def pk2_21_21_4_0_pointTab (i : ℕ) : Mass := ML368.getD i (fun _ => 0)
private theorem pk2_21_21_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_21_4_0.cutWeight 2) i k = pk2_21_21_4_0_pointTab i k := running_eq_table_fast 25 (pk2_21_21_4_0.cutWeight 2) pk2_21_21_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_21_4_0_pointLimit_eq : pk2_21_21_4_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_21_4_0.cutWeight 2) (fun _ => pk2_21_21_4_0.initialMass) pk2_21_21_4_0_pointTab pk2_21_21_4_0_pointRun]; decide +kernel
theorem pk2_21_21_4_0_valid : pk2_21_21_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_21_4_0 W59 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_21_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_21_4_0
section Prof_pk2_21_5_0_0
def pk2_21_5_0_0 : Profile := ⟨HS350, ML619, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def pk2_21_5_0_0_seedTab (i : ℕ) : Mass := ML502.getD i (fun _ => 0)
private theorem pk2_21_5_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_5_0_0.cutWeight 0) i k = pk2_21_5_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_5_0_0.cutWeight 0) pk2_21_5_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_5_0_0_seedLimit_eq : pk2_21_5_0_0.seedLimit = (14185223116 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_5_0_0.cutWeight 0) pk2_21_5_0_0.history pk2_21_5_0_0_seedTab pk2_21_5_0_0_seedRun]; decide +kernel
private def pk2_21_5_0_0_pointTab (i : ℕ) : Mass := ML503.getD i (fun _ => 0)
private theorem pk2_21_5_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_5_0_0.cutWeight 2) i k = pk2_21_5_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_5_0_0.cutWeight 2) pk2_21_5_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_5_0_0_pointLimit_eq : pk2_21_5_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_5_0_0.cutWeight 2) (fun _ => pk2_21_5_0_0.initialMass) pk2_21_5_0_0_pointTab pk2_21_5_0_0_pointRun]; decide +kernel
theorem pk2_21_5_0_0_valid : pk2_21_5_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_5_0_0 W34 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_5_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_5_0_0
section Prof_pk2_21_5_4_0
def pk2_21_5_4_0 : Profile := ⟨HS70, ML190, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def pk2_21_5_4_0_seedTab (i : ℕ) : Mass := ML191.getD i (fun _ => 0)
private theorem pk2_21_5_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_5_4_0.cutWeight 0) i k = pk2_21_5_4_0_seedTab i k := running_eq_table_fast 25 (pk2_21_5_4_0.cutWeight 0) pk2_21_5_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_5_4_0_seedLimit_eq : pk2_21_5_4_0.seedLimit = (11806199228 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_5_4_0.cutWeight 0) pk2_21_5_4_0.history pk2_21_5_4_0_seedTab pk2_21_5_4_0_seedRun]; decide +kernel
private def pk2_21_5_4_0_pointTab (i : ℕ) : Mass := ML192.getD i (fun _ => 0)
private theorem pk2_21_5_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_5_4_0.cutWeight 2) i k = pk2_21_5_4_0_pointTab i k := running_eq_table_fast 25 (pk2_21_5_4_0.cutWeight 2) pk2_21_5_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_5_4_0_pointLimit_eq : pk2_21_5_4_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_5_4_0.cutWeight 2) (fun _ => pk2_21_5_4_0.initialMass) pk2_21_5_4_0_pointTab pk2_21_5_4_0_pointRun]; decide +kernel
theorem pk2_21_5_4_0_valid : pk2_21_5_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_5_4_0 W35 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_5_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_5_4_0
section Prof_pk2_24_16_0_0
def pk2_24_16_0_0 : Profile := ⟨HS164, ML378, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk2_24_16_0_0_seedTab (i : ℕ) : Mass := ML197.getD i (fun _ => 0)
private theorem pk2_24_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_16_0_0.cutWeight 0) i k = pk2_24_16_0_0_seedTab i k := running_eq_table_fast 25 (pk2_24_16_0_0.cutWeight 0) pk2_24_16_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_24_16_0_0_seedLimit_eq : pk2_24_16_0_0.seedLimit = 6113993792 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_24_16_0_0.cutWeight 0) pk2_24_16_0_0.history pk2_24_16_0_0_seedTab pk2_24_16_0_0_seedRun]; decide +kernel
private def pk2_24_16_0_0_pointTab (i : ℕ) : Mass := ML198.getD i (fun _ => 0)
private theorem pk2_24_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_16_0_0.cutWeight 2) i k = pk2_24_16_0_0_pointTab i k := running_eq_table_fast 25 (pk2_24_16_0_0.cutWeight 2) pk2_24_16_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_24_16_0_0_pointLimit_eq : pk2_24_16_0_0.pointLimit = 1012171416347 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_24_16_0_0.cutWeight 2) (fun _ => pk2_24_16_0_0.initialMass) pk2_24_16_0_0_pointTab pk2_24_16_0_0_pointRun]; decide +kernel
theorem pk2_24_16_0_0_valid : pk2_24_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_24_16_0_0 W60 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_24_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_24_16_0_0
section Prof_pk2_24_24_8_0
def pk2_24_24_8_0 : Profile := ⟨HS258, ML507, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk2_24_24_8_0_seedTab (i : ℕ) : Mass := ML197.getD i (fun _ => 0)
private theorem pk2_24_24_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_24_8_0.cutWeight 0) i k = pk2_24_24_8_0_seedTab i k := running_eq_table_fast 25 (pk2_24_24_8_0.cutWeight 0) pk2_24_24_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_24_24_8_0_seedLimit_eq : pk2_24_24_8_0.seedLimit = (152321518743 / 25 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_24_24_8_0.cutWeight 0) pk2_24_24_8_0.history pk2_24_24_8_0_seedTab pk2_24_24_8_0_seedRun]; decide +kernel
private def pk2_24_24_8_0_pointTab (i : ℕ) : Mass := ML198.getD i (fun _ => 0)
private theorem pk2_24_24_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_24_8_0.cutWeight 2) i k = pk2_24_24_8_0_pointTab i k := running_eq_table_fast 25 (pk2_24_24_8_0.cutWeight 2) pk2_24_24_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_24_24_8_0_pointLimit_eq : pk2_24_24_8_0.pointLimit = 1012171416347 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_24_24_8_0.cutWeight 2) (fun _ => pk2_24_24_8_0.initialMass) pk2_24_24_8_0_pointTab pk2_24_24_8_0_pointRun]; decide +kernel
theorem pk2_24_24_8_0_valid : pk2_24_24_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_24_24_8_0 W36 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_24_24_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_24_24_8_0
section Prof_pk2_24_8_0_0
def pk2_24_8_0_0 : Profile := ⟨HS351, ML620, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def pk2_24_8_0_0_seedTab (i : ℕ) : Mass := ML194.getD i (fun _ => 0)
private theorem pk2_24_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_8_0_0.cutWeight 0) i k = pk2_24_8_0_0_seedTab i k := running_eq_table_fast 25 (pk2_24_8_0_0.cutWeight 0) pk2_24_8_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_24_8_0_0_seedLimit_eq : pk2_24_8_0_0.seedLimit = 6115829914 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_24_8_0_0.cutWeight 0) pk2_24_8_0_0.history pk2_24_8_0_0_seedTab pk2_24_8_0_0_seedRun]; decide +kernel
private def pk2_24_8_0_0_pointTab (i : ℕ) : Mass := ML195.getD i (fun _ => 0)
private theorem pk2_24_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_8_0_0.cutWeight 2) i k = pk2_24_8_0_0_pointTab i k := running_eq_table_fast 25 (pk2_24_8_0_0.cutWeight 2) pk2_24_8_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_24_8_0_0_pointLimit_eq : pk2_24_8_0_0.pointLimit = 1012171416347 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_24_8_0_0.cutWeight 2) (fun _ => pk2_24_8_0_0.initialMass) pk2_24_8_0_0_pointTab pk2_24_8_0_0_pointRun]; decide +kernel
theorem pk2_24_8_0_0_valid : pk2_24_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_24_8_0_0 W80 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_24_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_24_8_0_0
section Prof_pk2_24_8_8_0
def pk2_24_8_8_0 : Profile := ⟨HS71, ML193, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def pk2_24_8_8_0_seedTab (i : ℕ) : Mass := ML194.getD i (fun _ => 0)
private theorem pk2_24_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_8_8_0.cutWeight 0) i k = pk2_24_8_8_0_seedTab i k := running_eq_table_fast 25 (pk2_24_8_8_0.cutWeight 0) pk2_24_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_24_8_8_0_seedLimit_eq : pk2_24_8_8_0.seedLimit = (152376236843 / 25 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_24_8_8_0.cutWeight 0) pk2_24_8_8_0.history pk2_24_8_8_0_seedTab pk2_24_8_8_0_seedRun]; decide +kernel
private def pk2_24_8_8_0_pointTab (i : ℕ) : Mass := ML195.getD i (fun _ => 0)
private theorem pk2_24_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_8_8_0.cutWeight 2) i k = pk2_24_8_8_0_pointTab i k := running_eq_table_fast 25 (pk2_24_8_8_0.cutWeight 2) pk2_24_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_24_8_8_0_pointLimit_eq : pk2_24_8_8_0.pointLimit = 1012171416347 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_24_8_8_0.cutWeight 2) (fun _ => pk2_24_8_8_0.initialMass) pk2_24_8_8_0_pointTab pk2_24_8_8_0_pointRun]; decide +kernel
theorem pk2_24_8_8_0_valid : pk2_24_8_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_24_8_8_0 W36 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_24_8_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_24_8_8_0
section Prof_pk2_25_16_16_0
def pk2_25_16_16_0 : Profile := ⟨HS165, ML379, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def pk2_25_16_16_0_seedTab (i : ℕ) : Mass := ML380.getD i (fun _ => 0)
private theorem pk2_25_16_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_16_16_0.cutWeight 0) i k = pk2_25_16_16_0_seedTab i k := running_eq_table_fast 25 (pk2_25_16_16_0.cutWeight 0) pk2_25_16_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_25_16_16_0_seedLimit_eq : pk2_25_16_16_0.seedLimit = 6015658444 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_25_16_16_0.cutWeight 0) pk2_25_16_16_0.history pk2_25_16_16_0_seedTab pk2_25_16_16_0_seedRun]; decide +kernel
private def pk2_25_16_16_0_pointTab (i : ℕ) : Mass := ML381.getD i (fun _ => 0)
private theorem pk2_25_16_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_16_16_0.cutWeight 2) i k = pk2_25_16_16_0_pointTab i k := running_eq_table_fast 25 (pk2_25_16_16_0.cutWeight 2) pk2_25_16_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_25_16_16_0_pointLimit_eq : pk2_25_16_16_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_25_16_16_0.cutWeight 2) (fun _ => pk2_25_16_16_0.initialMass) pk2_25_16_16_0_pointTab pk2_25_16_16_0_pointRun]; decide +kernel
theorem pk2_25_16_16_0_valid : pk2_25_16_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_25_16_16_0 W60 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_25_16_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_25_16_16_0
section Prof_pk2_25_24_0_0
def pk2_25_24_0_0 : Profile := ⟨HS259, ML508, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk2_25_24_0_0_seedTab (i : ℕ) : Mass := ML197.getD i (fun _ => 0)
private theorem pk2_25_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_24_0_0.cutWeight 0) i k = pk2_25_24_0_0_seedTab i k := running_eq_table_fast 25 (pk2_25_24_0_0.cutWeight 0) pk2_25_24_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_25_24_0_0_seedLimit_eq : pk2_25_24_0_0.seedLimit = 6017216478 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_25_24_0_0.cutWeight 0) pk2_25_24_0_0.history pk2_25_24_0_0_seedTab pk2_25_24_0_0_seedRun]; decide +kernel
private def pk2_25_24_0_0_pointTab (i : ℕ) : Mass := ML198.getD i (fun _ => 0)
private theorem pk2_25_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_24_0_0.cutWeight 2) i k = pk2_25_24_0_0_pointTab i k := running_eq_table_fast 25 (pk2_25_24_0_0.cutWeight 2) pk2_25_24_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_25_24_0_0_pointLimit_eq : pk2_25_24_0_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_25_24_0_0.cutWeight 2) (fun _ => pk2_25_24_0_0.initialMass) pk2_25_24_0_0_pointTab pk2_25_24_0_0_pointRun]; decide +kernel
theorem pk2_25_24_0_0_valid : pk2_25_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_25_24_0_0 W71 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_25_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_25_24_0_0
section Prof_pk2_25_24_24_0
def pk2_25_24_24_0 : Profile := ⟨HS352, ML621, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def pk2_25_24_24_0_seedTab (i : ℕ) : Mass := ML380.getD i (fun _ => 0)
private theorem pk2_25_24_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_24_24_0.cutWeight 0) i k = pk2_25_24_24_0_seedTab i k := running_eq_table_fast 25 (pk2_25_24_24_0.cutWeight 0) pk2_25_24_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_25_24_24_0_seedLimit_eq : pk2_25_24_24_0.seedLimit = (149966644018 / 25 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_25_24_24_0.cutWeight 0) pk2_25_24_24_0.history pk2_25_24_24_0_seedTab pk2_25_24_24_0_seedRun]; decide +kernel
private def pk2_25_24_24_0_pointTab (i : ℕ) : Mass := ML381.getD i (fun _ => 0)
private theorem pk2_25_24_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_24_24_0.cutWeight 2) i k = pk2_25_24_24_0_pointTab i k := running_eq_table_fast 25 (pk2_25_24_24_0.cutWeight 2) pk2_25_24_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_25_24_24_0_pointLimit_eq : pk2_25_24_24_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_25_24_24_0.cutWeight 2) (fun _ => pk2_25_24_24_0.initialMass) pk2_25_24_24_0_pointTab pk2_25_24_24_0_pointRun]; decide +kernel
theorem pk2_25_24_24_0_valid : pk2_25_24_24_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_25_24_24_0 W61 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_25_24_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_25_24_24_0
section Prof_pk2_25_24_8_0
def pk2_25_24_8_0 : Profile := ⟨HS72, ML196, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk2_25_24_8_0_seedTab (i : ℕ) : Mass := ML197.getD i (fun _ => 0)
private theorem pk2_25_24_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_24_8_0.cutWeight 0) i k = pk2_25_24_8_0_seedTab i k := running_eq_table_fast 25 (pk2_25_24_8_0.cutWeight 0) pk2_25_24_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_25_24_8_0_seedLimit_eq : pk2_25_24_8_0.seedLimit = (150075904743 / 25 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_25_24_8_0.cutWeight 0) pk2_25_24_8_0.history pk2_25_24_8_0_seedTab pk2_25_24_8_0_seedRun]; decide +kernel
private def pk2_25_24_8_0_pointTab (i : ℕ) : Mass := ML198.getD i (fun _ => 0)
private theorem pk2_25_24_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_24_8_0.cutWeight 2) i k = pk2_25_24_8_0_pointTab i k := running_eq_table_fast 25 (pk2_25_24_8_0.cutWeight 2) pk2_25_24_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_25_24_8_0_pointLimit_eq : pk2_25_24_8_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_25_24_8_0.cutWeight 2) (fun _ => pk2_25_24_8_0.initialMass) pk2_25_24_8_0_pointTab pk2_25_24_8_0_pointRun]; decide +kernel
theorem pk2_25_24_8_0_valid : pk2_25_24_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_25_24_8_0 W36 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_25_24_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_25_24_8_0
section Prof_pk2_25_25_24_0
def pk2_25_25_24_0 : Profile := ⟨HS166, ML382, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def pk2_25_25_24_0_seedTab (i : ℕ) : Mass := ML380.getD i (fun _ => 0)
private theorem pk2_25_25_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_25_24_0.cutWeight 0) i k = pk2_25_25_24_0_seedTab i k := running_eq_table_fast 25 (pk2_25_25_24_0.cutWeight 0) pk2_25_25_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_25_25_24_0_seedLimit_eq : pk2_25_25_24_0.seedLimit = (149491918018 / 25 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_25_25_24_0.cutWeight 0) pk2_25_25_24_0.history pk2_25_25_24_0_seedTab pk2_25_25_24_0_seedRun]; decide +kernel
private def pk2_25_25_24_0_pointTab (i : ℕ) : Mass := ML381.getD i (fun _ => 0)
private theorem pk2_25_25_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_25_24_0.cutWeight 2) i k = pk2_25_25_24_0_pointTab i k := running_eq_table_fast 25 (pk2_25_25_24_0.cutWeight 2) pk2_25_25_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_25_25_24_0_pointLimit_eq : pk2_25_25_24_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_25_25_24_0.cutWeight 2) (fun _ => pk2_25_25_24_0.initialMass) pk2_25_25_24_0_pointTab pk2_25_25_24_0_pointRun]; decide +kernel
theorem pk2_25_25_24_0_valid : pk2_25_25_24_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_25_25_24_0 W61 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_25_25_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_25_25_24_0
section Prof_pk2_25_25_8_0
def pk2_25_25_8_0 : Profile := ⟨HS260, ML509, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk2_25_25_8_0_seedTab (i : ℕ) : Mass := ML197.getD i (fun _ => 0)
private theorem pk2_25_25_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_25_8_0.cutWeight 0) i k = pk2_25_25_8_0_seedTab i k := running_eq_table_fast 25 (pk2_25_25_8_0.cutWeight 0) pk2_25_25_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_25_25_8_0_seedLimit_eq : pk2_25_25_8_0.seedLimit = (149601178743 / 25 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_25_25_8_0.cutWeight 0) pk2_25_25_8_0.history pk2_25_25_8_0_seedTab pk2_25_25_8_0_seedRun]; decide +kernel
private def pk2_25_25_8_0_pointTab (i : ℕ) : Mass := ML198.getD i (fun _ => 0)
private theorem pk2_25_25_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_25_8_0.cutWeight 2) i k = pk2_25_25_8_0_pointTab i k := running_eq_table_fast 25 (pk2_25_25_8_0.cutWeight 2) pk2_25_25_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_25_25_8_0_pointLimit_eq : pk2_25_25_8_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_25_25_8_0.cutWeight 2) (fun _ => pk2_25_25_8_0.initialMass) pk2_25_25_8_0_pointTab pk2_25_25_8_0_pointRun]; decide +kernel
theorem pk2_25_25_8_0_valid : pk2_25_25_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_25_25_8_0 W36 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_25_25_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_25_25_8_0
section Prof_pk2_28_0_0_0
def pk2_28_0_0_0 : Profile := ⟨HS353, ML622, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def pk2_28_0_0_0_seedTab (i : ℕ) : Mass := ML209.getD i (fun _ => 0)
private theorem pk2_28_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_0_0_0.cutWeight 0) i k = pk2_28_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_28_0_0_0.cutWeight 0) pk2_28_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_0_0_0_seedLimit_eq : pk2_28_0_0_0.seedLimit = (15996632492 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_0_0_0.cutWeight 0) pk2_28_0_0_0.history pk2_28_0_0_0_seedTab pk2_28_0_0_0_seedRun]; decide +kernel
private def pk2_28_0_0_0_pointTab (i : ℕ) : Mass := ML210.getD i (fun _ => 0)
private theorem pk2_28_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_0_0_0.cutWeight 2) i k = pk2_28_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_28_0_0_0.cutWeight 2) pk2_28_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_0_0_0_pointLimit_eq : pk2_28_0_0_0.pointLimit = 1012171416347 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_0_0_0.cutWeight 2) (fun _ => pk2_28_0_0_0.initialMass) pk2_28_0_0_0_pointTab pk2_28_0_0_0_pointRun]; decide +kernel
theorem pk2_28_0_0_0_valid : pk2_28_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_0_0_0 W40 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_0_0_0
section Prof_pk2_28_12_0_0
def pk2_28_12_0_0 : Profile := ⟨HS73, ML199, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def pk2_28_12_0_0_seedTab (i : ℕ) : Mass := ML200.getD i (fun _ => 0)
private theorem pk2_28_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_12_0_0.cutWeight 0) i k = pk2_28_12_0_0_seedTab i k := running_eq_table_fast 25 (pk2_28_12_0_0.cutWeight 0) pk2_28_12_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_12_0_0_seedLimit_eq : pk2_28_12_0_0.seedLimit = (14146917538 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_12_0_0.cutWeight 0) pk2_28_12_0_0.history pk2_28_12_0_0_seedTab pk2_28_12_0_0_seedRun]; decide +kernel
private def pk2_28_12_0_0_pointTab (i : ℕ) : Mass := ML201.getD i (fun _ => 0)
private theorem pk2_28_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_12_0_0.cutWeight 2) i k = pk2_28_12_0_0_pointTab i k := running_eq_table_fast 25 (pk2_28_12_0_0.cutWeight 2) pk2_28_12_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_12_0_0_pointLimit_eq : pk2_28_12_0_0.pointLimit = 1012171416347 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_12_0_0.cutWeight 2) (fun _ => pk2_28_12_0_0.initialMass) pk2_28_12_0_0_pointTab pk2_28_12_0_0_pointRun]; decide +kernel
theorem pk2_28_12_0_0_valid : pk2_28_12_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_12_0_0 W37 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_12_0_0
section Prof_pk2_28_12_12_0
def pk2_28_12_12_0 : Profile := ⟨HS167, ML383, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def pk2_28_12_12_0_seedTab (i : ℕ) : Mass := ML212.getD i (fun _ => 0)
private theorem pk2_28_12_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_12_12_0.cutWeight 0) i k = pk2_28_12_12_0_seedTab i k := running_eq_table_fast 25 (pk2_28_12_12_0.cutWeight 0) pk2_28_12_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_12_12_0_seedLimit_eq : pk2_28_12_12_0.seedLimit = (11726719031 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_12_12_0.cutWeight 0) pk2_28_12_12_0.history pk2_28_12_12_0_seedTab pk2_28_12_12_0_seedRun]; decide +kernel
private def pk2_28_12_12_0_pointTab (i : ℕ) : Mass := ML213.getD i (fun _ => 0)
private theorem pk2_28_12_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_12_12_0.cutWeight 2) i k = pk2_28_12_12_0_pointTab i k := running_eq_table_fast 25 (pk2_28_12_12_0.cutWeight 2) pk2_28_12_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_12_12_0_pointLimit_eq : pk2_28_12_12_0.pointLimit = 1012171416347 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_12_12_0.cutWeight 2) (fun _ => pk2_28_12_12_0.initialMass) pk2_28_12_12_0_pointTab pk2_28_12_12_0_pointRun]; decide +kernel
theorem pk2_28_12_12_0_valid : pk2_28_12_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_12_12_0 W39 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_12_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_12_12_0
section Prof_pk2_28_16_0_0
def pk2_28_16_0_0 : Profile := ⟨HS261, ML510, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk2_28_16_0_0_seedTab (i : ℕ) : Mass := ML215.getD i (fun _ => 0)
private theorem pk2_28_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_16_0_0.cutWeight 0) i k = pk2_28_16_0_0_seedTab i k := running_eq_table_fast 25 (pk2_28_16_0_0.cutWeight 0) pk2_28_16_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_16_0_0_seedLimit_eq : pk2_28_16_0_0.seedLimit = (15969236564 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_16_0_0.cutWeight 0) pk2_28_16_0_0.history pk2_28_16_0_0_seedTab pk2_28_16_0_0_seedRun]; decide +kernel
private def pk2_28_16_0_0_pointTab (i : ℕ) : Mass := ML216.getD i (fun _ => 0)
private theorem pk2_28_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_16_0_0.cutWeight 2) i k = pk2_28_16_0_0_pointTab i k := running_eq_table_fast 25 (pk2_28_16_0_0.cutWeight 2) pk2_28_16_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_16_0_0_pointLimit_eq : pk2_28_16_0_0.pointLimit = 1012171416347 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_16_0_0.cutWeight 2) (fun _ => pk2_28_16_0_0.initialMass) pk2_28_16_0_0_pointTab pk2_28_16_0_0_pointRun]; decide +kernel
theorem pk2_28_16_0_0_valid : pk2_28_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_16_0_0 W40 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_16_0_0
section Prof_pk2_28_20_20_0
def pk2_28_20_20_0 : Profile := ⟨HS354, ML623, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def pk2_28_20_20_0_seedTab (i : ℕ) : Mass := ML624.getD i (fun _ => 0)
private theorem pk2_28_20_20_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_20_20_0.cutWeight 0) i k = pk2_28_20_20_0_seedTab i k := running_eq_table_fast 25 (pk2_28_20_20_0.cutWeight 0) pk2_28_20_20_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_20_20_0_seedLimit_eq : pk2_28_20_20_0.seedLimit = (11795363222 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_20_20_0.cutWeight 0) pk2_28_20_20_0.history pk2_28_20_20_0_seedTab pk2_28_20_20_0_seedRun]; decide +kernel
private def pk2_28_20_20_0_pointTab (i : ℕ) : Mass := ML625.getD i (fun _ => 0)
private theorem pk2_28_20_20_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_20_20_0.cutWeight 2) i k = pk2_28_20_20_0_pointTab i k := running_eq_table_fast 25 (pk2_28_20_20_0.cutWeight 2) pk2_28_20_20_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_20_20_0_pointLimit_eq : pk2_28_20_20_0.pointLimit = 1012171416347 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_20_20_0.cutWeight 2) (fun _ => pk2_28_20_20_0.initialMass) pk2_28_20_20_0_pointTab pk2_28_20_20_0_pointRun]; decide +kernel
theorem pk2_28_20_20_0_valid : pk2_28_20_20_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_20_20_0 W38 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_20_20_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_20_20_0
section Prof_pk2_28_20_4_0
def pk2_28_20_4_0 : Profile := ⟨HS74, ML202, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk2_28_20_4_0_seedTab (i : ℕ) : Mass := ML203.getD i (fun _ => 0)
private theorem pk2_28_20_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_20_4_0.cutWeight 0) i k = pk2_28_20_4_0_seedTab i k := running_eq_table_fast 25 (pk2_28_20_4_0.cutWeight 0) pk2_28_20_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_20_4_0_seedLimit_eq : pk2_28_20_4_0.seedLimit = (11821652594 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_20_4_0.cutWeight 0) pk2_28_20_4_0.history pk2_28_20_4_0_seedTab pk2_28_20_4_0_seedRun]; decide +kernel
private def pk2_28_20_4_0_pointTab (i : ℕ) : Mass := ML204.getD i (fun _ => 0)
private theorem pk2_28_20_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_20_4_0.cutWeight 2) i k = pk2_28_20_4_0_pointTab i k := running_eq_table_fast 25 (pk2_28_20_4_0.cutWeight 2) pk2_28_20_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_20_4_0_pointLimit_eq : pk2_28_20_4_0.pointLimit = 1012171416347 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_20_4_0.cutWeight 2) (fun _ => pk2_28_20_4_0.initialMass) pk2_28_20_4_0_pointTab pk2_28_20_4_0_pointRun]; decide +kernel
theorem pk2_28_20_4_0_valid : pk2_28_20_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_20_4_0 W38 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_20_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_20_4_0
section Prof_pk2_28_24_0_0
def pk2_28_24_0_0 : Profile := ⟨HS168, ML384, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk2_28_24_0_0_seedTab (i : ℕ) : Mass := ML220.getD i (fun _ => 0)
private theorem pk2_28_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_24_0_0.cutWeight 0) i k = pk2_28_24_0_0_seedTab i k := running_eq_table_fast 25 (pk2_28_24_0_0.cutWeight 0) pk2_28_24_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_24_0_0_seedLimit_eq : pk2_28_24_0_0.seedLimit = (15942003902 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_24_0_0.cutWeight 0) pk2_28_24_0_0.history pk2_28_24_0_0_seedTab pk2_28_24_0_0_seedRun]; decide +kernel
private def pk2_28_24_0_0_pointTab (i : ℕ) : Mass := ML221.getD i (fun _ => 0)
private theorem pk2_28_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_24_0_0.cutWeight 2) i k = pk2_28_24_0_0_pointTab i k := running_eq_table_fast 25 (pk2_28_24_0_0.cutWeight 2) pk2_28_24_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_24_0_0_pointLimit_eq : pk2_28_24_0_0.pointLimit = 1012171416347 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_24_0_0.cutWeight 2) (fun _ => pk2_28_24_0_0.initialMass) pk2_28_24_0_0_pointTab pk2_28_24_0_0_pointRun]; decide +kernel
theorem pk2_28_24_0_0_valid : pk2_28_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_24_0_0 W40 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_24_0_0
section Prof_pk2_28_24_24_0
def pk2_28_24_24_0 : Profile := ⟨HS262, ML511, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def pk2_28_24_24_0_seedTab (i : ℕ) : Mass := ML223.getD i (fun _ => 0)
private theorem pk2_28_24_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_24_24_0.cutWeight 0) i k = pk2_28_24_24_0_seedTab i k := running_eq_table_fast 25 (pk2_28_24_24_0.cutWeight 0) pk2_28_24_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_24_24_0_seedLimit_eq : pk2_28_24_24_0.seedLimit = (15890311430 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_24_24_0.cutWeight 0) pk2_28_24_24_0.history pk2_28_24_24_0_seedTab pk2_28_24_24_0_seedRun]; decide +kernel
private def pk2_28_24_24_0_pointTab (i : ℕ) : Mass := ML224.getD i (fun _ => 0)
private theorem pk2_28_24_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_24_24_0.cutWeight 2) i k = pk2_28_24_24_0_pointTab i k := running_eq_table_fast 25 (pk2_28_24_24_0.cutWeight 2) pk2_28_24_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_24_24_0_pointLimit_eq : pk2_28_24_24_0.pointLimit = 1012171416347 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_24_24_0.cutWeight 2) (fun _ => pk2_28_24_24_0.initialMass) pk2_28_24_24_0_pointTab pk2_28_24_24_0_pointRun]; decide +kernel
theorem pk2_28_24_24_0_valid : pk2_28_24_24_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_24_24_0 W42 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_24_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_24_24_0
section Prof_pk2_28_24_8_0
def pk2_28_24_8_0 : Profile := ⟨HS355, ML626, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk2_28_24_8_0_seedTab (i : ℕ) : Mass := ML220.getD i (fun _ => 0)
private theorem pk2_28_24_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_24_8_0.cutWeight 0) i k = pk2_28_24_8_0_seedTab i k := running_eq_table_fast 25 (pk2_28_24_8_0.cutWeight 0) pk2_28_24_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_24_8_0_seedLimit_eq : pk2_28_24_8_0.seedLimit = (15904682861 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_24_8_0.cutWeight 0) pk2_28_24_8_0.history pk2_28_24_8_0_seedTab pk2_28_24_8_0_seedRun]; decide +kernel
private def pk2_28_24_8_0_pointTab (i : ℕ) : Mass := ML221.getD i (fun _ => 0)
private theorem pk2_28_24_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_24_8_0.cutWeight 2) i k = pk2_28_24_8_0_pointTab i k := running_eq_table_fast 25 (pk2_28_24_8_0.cutWeight 2) pk2_28_24_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_24_8_0_pointLimit_eq : pk2_28_24_8_0.pointLimit = 1012171416347 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_24_8_0.cutWeight 2) (fun _ => pk2_28_24_8_0.initialMass) pk2_28_24_8_0_pointTab pk2_28_24_8_0_pointRun]; decide +kernel
theorem pk2_28_24_8_0_valid : pk2_28_24_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_24_8_0 W41 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_24_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_24_8_0
section Prof_pk2_28_28_12_0
def pk2_28_28_12_0 : Profile := ⟨HS75, ML205, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk2_28_28_12_0_seedTab (i : ℕ) : Mass := ML206.getD i (fun _ => 0)
private theorem pk2_28_28_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_28_12_0.cutWeight 0) i k = pk2_28_28_12_0_seedTab i k := running_eq_table_fast 25 (pk2_28_28_12_0.cutWeight 0) pk2_28_28_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_28_12_0_seedLimit_eq : pk2_28_28_12_0.seedLimit = (11720152859 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_28_12_0.cutWeight 0) pk2_28_28_12_0.history pk2_28_28_12_0_seedTab pk2_28_28_12_0_seedRun]; decide +kernel
private def pk2_28_28_12_0_pointTab (i : ℕ) : Mass := ML207.getD i (fun _ => 0)
private theorem pk2_28_28_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_28_12_0.cutWeight 2) i k = pk2_28_28_12_0_pointTab i k := running_eq_table_fast 25 (pk2_28_28_12_0.cutWeight 2) pk2_28_28_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_28_12_0_pointLimit_eq : pk2_28_28_12_0.pointLimit = 1012171416347 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_28_12_0.cutWeight 2) (fun _ => pk2_28_28_12_0.initialMass) pk2_28_28_12_0_pointTab pk2_28_28_12_0_pointRun]; decide +kernel
theorem pk2_28_28_12_0_valid : pk2_28_28_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_28_12_0 W39 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_28_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_28_12_0
section Prof_pk2_28_28_24_0
def pk2_28_28_24_0 : Profile := ⟨HS169, ML385, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def pk2_28_28_24_0_seedTab (i : ℕ) : Mass := ML386.getD i (fun _ => 0)
private theorem pk2_28_28_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_28_24_0.cutWeight 0) i k = pk2_28_28_24_0_seedTab i k := running_eq_table_fast 25 (pk2_28_28_24_0.cutWeight 0) pk2_28_28_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_28_24_0_seedLimit_eq : pk2_28_28_24_0.seedLimit = (14063564050 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_28_24_0.cutWeight 0) pk2_28_28_24_0.history pk2_28_28_24_0_seedTab pk2_28_28_24_0_seedRun]; decide +kernel
private def pk2_28_28_24_0_pointTab (i : ℕ) : Mass := ML387.getD i (fun _ => 0)
private theorem pk2_28_28_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_28_24_0.cutWeight 2) i k = pk2_28_28_24_0_pointTab i k := running_eq_table_fast 25 (pk2_28_28_24_0.cutWeight 2) pk2_28_28_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_28_24_0_pointLimit_eq : pk2_28_28_24_0.pointLimit = 1012171416347 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_28_24_0.cutWeight 2) (fun _ => pk2_28_28_24_0.initialMass) pk2_28_28_24_0_pointTab pk2_28_28_24_0_pointRun]; decide +kernel
theorem pk2_28_28_24_0_valid : pk2_28_28_24_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_28_24_0 W62 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_28_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_28_24_0
section Prof_pk2_28_8_0_0
def pk2_28_8_0_0 : Profile := ⟨HS263, ML512, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def pk2_28_8_0_0_seedTab (i : ℕ) : Mass := ML242.getD i (fun _ => 0)
private theorem pk2_28_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_8_0_0.cutWeight 0) i k = pk2_28_8_0_0_seedTab i k := running_eq_table_fast 25 (pk2_28_8_0_0.cutWeight 0) pk2_28_8_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_8_0_0_seedLimit_eq : pk2_28_8_0_0.seedLimit = (15968370530 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_8_0_0.cutWeight 0) pk2_28_8_0_0.history pk2_28_8_0_0_seedTab pk2_28_8_0_0_seedRun]; decide +kernel
private def pk2_28_8_0_0_pointTab (i : ℕ) : Mass := ML243.getD i (fun _ => 0)
private theorem pk2_28_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_8_0_0.cutWeight 2) i k = pk2_28_8_0_0_pointTab i k := running_eq_table_fast 25 (pk2_28_8_0_0.cutWeight 2) pk2_28_8_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_8_0_0_pointLimit_eq : pk2_28_8_0_0.pointLimit = 1012171416347 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_8_0_0.cutWeight 2) (fun _ => pk2_28_8_0_0.initialMass) pk2_28_8_0_0_pointTab pk2_28_8_0_0_pointRun]; decide +kernel
theorem pk2_28_8_0_0_valid : pk2_28_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_8_0_0 W47 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_8_0_0
section Prof_pk2_28_8_8_0
def pk2_28_8_8_0 : Profile := ⟨HS356, ML627, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def pk2_28_8_8_0_seedTab (i : ℕ) : Mass := ML242.getD i (fun _ => 0)
private theorem pk2_28_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_8_8_0.cutWeight 0) i k = pk2_28_8_8_0_seedTab i k := running_eq_table_fast 25 (pk2_28_8_8_0.cutWeight 0) pk2_28_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_8_8_0_seedLimit_eq : pk2_28_8_8_0.seedLimit = (15911249033 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_8_8_0.cutWeight 0) pk2_28_8_8_0.history pk2_28_8_8_0_seedTab pk2_28_8_8_0_seedRun]; decide +kernel
private def pk2_28_8_8_0_pointTab (i : ℕ) : Mass := ML243.getD i (fun _ => 0)
private theorem pk2_28_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_8_8_0.cutWeight 2) i k = pk2_28_8_8_0_pointTab i k := running_eq_table_fast 25 (pk2_28_8_8_0.cutWeight 2) pk2_28_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_8_8_0_pointLimit_eq : pk2_28_8_8_0.pointLimit = 1012171416347 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_8_8_0.cutWeight 2) (fun _ => pk2_28_8_8_0.initialMass) pk2_28_8_8_0_pointTab pk2_28_8_8_0_pointRun]; decide +kernel
theorem pk2_28_8_8_0_valid : pk2_28_8_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_8_8_0 W41 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_8_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_8_8_0
section Prof_pk2_29_0_0_0
def pk2_29_0_0_0 : Profile := ⟨HS76, ML208, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def pk2_29_0_0_0_seedTab (i : ℕ) : Mass := ML209.getD i (fun _ => 0)
private theorem pk2_29_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_0_0_0.cutWeight 0) i k = pk2_29_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_0_0_0.cutWeight 0) pk2_29_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_0_0_0_seedLimit_eq : pk2_29_0_0_0.seedLimit = (15727158812 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_0_0_0.cutWeight 0) pk2_29_0_0_0.history pk2_29_0_0_0_seedTab pk2_29_0_0_0_seedRun]; decide +kernel
private def pk2_29_0_0_0_pointTab (i : ℕ) : Mass := ML210.getD i (fun _ => 0)
private theorem pk2_29_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_0_0_0.cutWeight 2) i k = pk2_29_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_0_0_0.cutWeight 2) pk2_29_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_0_0_0_pointLimit_eq : pk2_29_0_0_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_0_0_0.cutWeight 2) (fun _ => pk2_29_0_0_0.initialMass) pk2_29_0_0_0_pointTab pk2_29_0_0_0_pointRun]; decide +kernel
theorem pk2_29_0_0_0_valid : pk2_29_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_0_0_0 W40 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_0_0_0
section Prof_pk2_29_12_0_0
def pk2_29_12_0_0 : Profile := ⟨HS170, ML388, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def pk2_29_12_0_0_seedTab (i : ℕ) : Mass := ML200.getD i (fun _ => 0)
private theorem pk2_29_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_12_0_0.cutWeight 0) i k = pk2_29_12_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_12_0_0.cutWeight 0) pk2_29_12_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_12_0_0_seedLimit_eq : pk2_29_12_0_0.seedLimit = (14057092978 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_12_0_0.cutWeight 0) pk2_29_12_0_0.history pk2_29_12_0_0_seedTab pk2_29_12_0_0_seedRun]; decide +kernel
private def pk2_29_12_0_0_pointTab (i : ℕ) : Mass := ML201.getD i (fun _ => 0)
private theorem pk2_29_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_12_0_0.cutWeight 2) i k = pk2_29_12_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_12_0_0.cutWeight 2) pk2_29_12_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_12_0_0_pointLimit_eq : pk2_29_12_0_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_12_0_0.cutWeight 2) (fun _ => pk2_29_12_0_0.initialMass) pk2_29_12_0_0_pointTab pk2_29_12_0_0_pointRun]; decide +kernel
theorem pk2_29_12_0_0_valid : pk2_29_12_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_12_0_0 W37 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_12_0_0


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
private def vx2:Vec:=![1856443296684,80683537023,12552338184,224588257]
private def vx3:Vec:=![3002692850831,98105984448,15840853138,171181102]
private def vx4:Vec:=![574946430655,53264214917,8003432515,325182630]
private def vx5:Vec:=![1233111520834,68792617745,10494902534,264512445]
private def vx6:Vec:=![26577749408261,0,0,0]
private def vx7:Vec:=![1889963920996,123367438429,23091681626,506272114]
private def vx8:Vec:=![1278710297148,108586729021,21102182588,556381394]
private def vx9:Vec:=![3486888649679,150901758936,27360553740,422345313]
private def vx10:Vec:=![3486888656964,150902016499,27360553739,422345251]
private def vx11:Vec:=![3486888656964,150901726548,27360553192,422345360]
private def vx12:Vec:=![3486888649679,150901771663,27360553319,422345770]
private def vx13:Vec:=![3486888656964,150901728055,27360553739,422344929]
private def vx14:Vec:=![3486888664453,150901750622,27360553443,422345371]
private def vx15:Vec:=![3486888656964,150901720326,27360553739,422345251]
private def vx16:Vec:=![3486888664453,150901815123,27360553443,422345372]
private def vx17:Vec:=![3486888656964,150901720326,27360553740,422345251]
private def vx18:Vec:=![2458473910207,134545368401,24734594246,470704328]
private def vx19:Vec:=![1889963923369,123367520078,23091681526,506272128]
private def vx20:Vec:=![2458473881262,134545535606,24734594497,470704587]
private def vx21:Vec:=![1278710313107,108586676017,21102182167,556382361]
private def vx22:Vec:=![2458473886440,134545398938,24734594496,470704863]
private def vx23:Vec:=![2458473898898,134545636161,24734594497,470705022]
private def vx24:Vec:=![1278710298670,108586673747,21102182587,556381643]
private def vx25:Vec:=![1889963940102,123367336465,23091681862,506273204]
private def vx26:Vec:=![2458473886440,134545516433,24734594011,470704114]
private def vx27:Vec:=![2458473910207,134545368401,24734594246,470704329]
private def vx28:Vec:=![1889963923369,123367350139,23091681526,506272128]
private def vx29:Vec:=![2458473870258,134545399948,24734593862,470704116]
private def vx30:Vec:=![2458473870258,134545434783,24734593862,470704117]
private def vx31:Vec:=![26360447061981,0,0,0]
private def vx32:Vec:=![1889963920996,123367401671,23091681626,506272114]
private def vx33:Vec:=![2458473870258,134545535606,24734593862,470704116]
private def vx34:Vec:=![2458473870258,134545427860,24734593862,470704116]
private def vx35:Vec:=![26838815956500,0,0,0]
private def vx36:Vec:=![1278710297148,108586638138,21102181910,556381394]
private def vx37:Vec:=![3486888656964,150901726548,27360553373,422345251]
private def vx38:Vec:=![1278710298670,108586673747,21102182222,556381641]
private def vx39:Vec:=![1278710314110,108586676204,21102182587,556381394]
private def vx40:Vec:=![2458473872520,134545347450,24734594076,470704197]
private def vx41:Vec:=![1449242105464,0,0,0]
private def vx42:Vec:=![1889963920996,123367358496,23091681369,506272113]
private def vx43:Vec:=![1278710297148,108586642624,21102182167,556381394]
private def vx44:Vec:=![1278710308010,108586642624,21102182167,556381394]
private def vx45:Vec:=![1278710308010,108586642624,21102182165,556381394]
private def vx46:Vec:=![1889963920996,123367367146,23091681360,506272113]
private def vx47:Vec:=![1889963920996,123367367146,23091681519,506272113]
private def vx48:Vec:=![0,0,0,1052528817]
private def vx49:Vec:=![26707074473190,0,0,0]
private def vx50:Vec:=![0,0,10570639032,0]
private def vx51:Vec:=![2458473872520,134545636162,24734593862,470704114]
private def rt0:Nat×Nat:=(170456489,1529890)
private def rt1:Nat×Nat:=(202924386,1260898)
private def rt2:Nat×Nat:=(146945252,1798459)
private def rt3:Nat×Nat:=(129133709,2066761)
private def rt4:Nat×Nat:=(250671290,991188)
private def rt5:Nat×Nat:=(118916216,2262996)
private def rt6:Nat×Nat:=(131540992,2030499)
private def rt7:Nat×Nat:=(101452736,2674906)
private def rt8:Nat×Nat:=(115173309,2334881)
private def rt9:Nat×Nat:=(111017616,2433995)
private def rt10:Nat×Nat:=(83918506,3262990)
private def rt11:Nat×Nat:=(103936890,2602873)
private def rt12:Nat×Nat:=(124640788,2153051)
private def rt13:Nat×Nat:=(64122264,4310718)
private def rt14:Nat×Nat:=(59588243,4648816)
private def rt15:Nat×Nat:=(54449544,5099809)
private def rt16:Nat×Nat:=(61759603,4477099)
private def rt17:Nat×Nat:=(94698056,2870771)
private def rt18:Nat×Nat:=(327800896,720094)
private def rt19:Nat×Nat:=(58375516,4744722)
private def rt20:Nat×Nat:=(134761449,1981988)
private def rt21:Nat×Nat:=(146856485,1799796)
private def rt22:Nat×Nat:=(140450928,1896286)
private def rt23:Nat×Nat:=(152106445,1739503)
private def rt24:Nat×Nat:=(102771088,2636678)
private def rt25:Nat×Nat:=(114749288,2344994)
private def rt26:Nat×Nat:=(149525600,1768984)
private def rt27:Nat×Nat:=(143212513,1854687)
private def rt28:Nat×Nat:=(139055090,1917312)
private def rt29:Nat×Nat:=(124840903,2149207)
private def rt30:Nat×Nat:=(52610033,5279919)
private def rt31:Nat×Nat:=(95996894,2833108)
private def rt32:Nat×Nat:=(48324238,5762438)
private def rt33:Nat×Nat:=(67782571,4071088)
private def rt34:Nat×Nat:=(90528956,3015212)
private def rt35:Nat×Nat:=(47881041,5815068)
private def rt36:Nat×Nat:=(190458905,1364173)
private def rt37:Nat×Nat:=(171767955,1519024)
private def rt38:Nat×Nat:=(156478065,1689566)
private def rt39:Nat×Nat:=(150249421,1760716)
private def rt40:Nat×Nat:=(134761623,1981986)
private def rt41:Nat×Nat:=(190003783,1367943)
private def rt42:Nat×Nat:=(86967603,3138598)
private def rt43:Nat×Nat:=(63848396,4330004)
private def rt44:Nat×Nat:=(146542872,1804521)
private def rt45:Nat×Nat:=(149906321,1764635)
private def rt46:Nat×Nat:=(156266565,1691982)
private def rt47:Nat×Nat:=(90240669,3025200)
private def rt48:Nat×Nat:=(203888051,1255455)
private def rt49:Nat×Nat:=(160358840,1645235)
private def rt50:Nat×Nat:=(88018654,3102183)
private def rt51:Nat×Nat:=(115760809,2323598)
private def rt52:Nat×Nat:=(199860939,1286278)
private def rt53:Nat×Nat:=(129527809,2060824)
private def rt54:Nat×Nat:=(178764292,1461061)
private def rt55:Nat×Nat:=(133377833,2002830)
private def rt56:Nat×Nat:=(143212668,1854685)
private def rt57:Nat×Nat:=(103921018,2603333)
private def rt58:Nat×Nat:=(146473114,1805571)
private def rt59:Nat×Nat:=(100721865,2696099)
private def rt60:Nat×Nat:=(104066322,2599786)
private def rt61:Nat×Nat:=(246075415,1017149)
private def rt62:Nat×Nat:=(141708579,1877341)
private def rt63:Nat×Nat:=(66234220,4167491)
private def rt64:Nat×Nat:=(146071824,1811616)
private def rt65:Nat×Nat:=(81633830,3356197)
private def rt66:Nat×Nat:=(76657855,3584123)
private def rt67:Nat×Nat:=(66308048,4162895)
private def rt68:Nat×Nat:=(102768534,2636752)
private def rt69:Nat×Nat:=(60721902,4559163)
private def rt70:Nat×Nat:=(136180324,1960615)
private def rt71:Nat×Nat:=(76121512,3609572)
private def rt72:Nat×Nat:=(71145536,3871553)
private def rt73:Nat×Nat:=(54746066,5070776)
private def rt74:Nat×Nat:=(124202124,2161476)
private def rt75:Nat×Nat:=(70145676,3926150)
private def rt76:Nat×Nat:=(65169701,4236956)
private def rt77:Nat×Nat:=(55339904,5012633)
private def rt78:Nat×Nat:=(124250567,2160545)
private def rt79:Nat×Nat:=(45017099,6196547)
private def rt80:Nat×Nat:=(196146969,1317048)
private def rt81:Nat×Nat:=(139055245,1917309)
private def rt82:Nat×Nat:=(210384130,1218760)
private def rt83:Nat×Nat:=(138488848,1925841)
private def rt84:Nat×Nat:=(149603685,1768092)
private def rt85:Nat×Nat:=(190539295,1363507)
private def rt86:Nat×Nat:=(147798014,1788718)
private def rt87:Nat×Nat:=(139940978,1903967)
private def rt88:Nat×Nat:=(65796591,4194739)
private def rt89:Nat×Nat:=(154757403,1709221)
private def rt90:Nat×Nat:=(61144180,4525769)
private def rt91:Nat×Nat:=(64516387,4282963)
private def rt92:Nat×Nat:=(98217273,2768724)
private def rt93:Nat×Nat:=(105411318,2567707)
private def rt94:Nat×Nat:=(159357452,1656674)
private def rt95:Nat×Nat:=(149906459,1764633)
private def rt96:Nat×Nat:=(195931937,1318830)
private def rt97:Nat×Nat:=(159154060,1658998)
private def rt98:Nat×Nat:=(77280097,3554598)
private def rt99:Nat×Nat:=(69083845,3990068)
private def rt100:Nat×Nat:=(61159058,4524592)
private def rt101:Nat×Nat:=(216816129,1182427)
private def rt102:Nat×Nat:=(104370944,2592521)
private def rt103:Nat×Nat:=(102265761,2651330)
private def rt104:Nat×Nat:=(76480405,3592543)
private def rt105:Nat×Nat:=(179934074,1451369)
private def rt106:Nat×Nat:=(112086814,2408495)
private def rt107:Nat×Nat:=(105012439,2577221)
private def rt108:Nat×Nat:=(167211117,1566962)
private def rt109:Nat×Nat:=(55871302,4965709)
private def rt110:Nat×Nat:=(188195205,1382927)
private def rt111:Nat×Nat:=(148490964,1780803)
private def rt112:Nat×Nat:=(152465178,1735405)
private def rt113:Nat×Nat:=(152315718,1737112)
private def rt114:Nat×Nat:=(133888681,1995135)
private def rt115:Nat×Nat:=(125424878,2137992)
private def rt116:Nat×Nat:=(160153304,1647583)
private def rt117:Nat×Nat:=(61009832,4536393)
private def rt118:Nat×Nat:=(236582318,1070773)
private def rt119:Nat×Nat:=(64393920,4291588)
private def rt120:Nat×Nat:=(173498508,1504687)
private def rt121:Nat×Nat:=(166671470,1573126)
private def rt122:Nat×Nat:=(91325180,2987626)
private def rt123:Nat×Nat:=(106198993,2548921)
private def rt124:Nat×Nat:=(202958918,1260703)
private def rt125:Nat×Nat:=(154024516,1717593)
private def rt126:Nat×Nat:=(152791366,1731679)
private def rt127:Nat×Nat:=(216674117,1183229)
private def rt128:Nat×Nat:=(150249559,1760714)
private def rt129:Nat×Nat:=(139055228,1917310)
private def rt130:Nat×Nat:=(72289746,3809074)
private def rt131:Nat×Nat:=(47036479,5924794)
private def rt132:Nat×Nat:=(74761624,3674098)
private def rt133:Nat×Nat:=(180036781,1450518)
private def rt134:Nat×Nat:=(139413842,1911908)
private def rt135:Nat×Nat:=(91388149,2985445)
private def rt136:Nat×Nat:=(144993681,1827857)
private def rt137:Nat×Nat:=(91647011,2976476)
private def rt138:Nat×Nat:=(117159486,2296735)
private def rt139:Nat×Nat:=(130125379,2051823)
private def rt140:Nat×Nat:=(106207553,2548717)
private def rt141:Nat×Nat:=(139019037,1917855)
private def rt142:Nat×Nat:=(143197237,1854917)
private def rt143:Nat×Nat:=(152725082,1732436)
private def rt144:Nat×Nat:=(75757487,3626845)
private def rt145:Nat×Nat:=(138024354,1932838)
private def rt146:Nat×Nat:=(80267837,3412831)
private def rt147:Nat×Nat:=(146421227,1806353)
private def rt148:Nat×Nat:=(72689321,3787256)
private def rt149:Nat×Nat:=(63344993,4365454)
private def rt150:Nat×Nat:=(57994466,4778348)
private def rt151:Nat×Nat:=(131186367,2035841)
private def rt152:Nat×Nat:=(48701852,5717597)
private def rt153:Nat×Nat:=(135908863,1964704)
private def rt154:Nat×Nat:=(65015374,4247824)
private def rt155:Nat×Nat:=(119942357,2243288)
private def rt156:Nat×Nat:=(56832736,4880866)
private def rt157:Nat×Nat:=(49458089,5627794)
private def rt158:Nat×Nat:=(156386504,1690612)
private def rt159:Nat×Nat:=(89140738,3063308)
private def rt160:Nat×Nat:=(79766743,3436608)
private def rt161:Nat×Nat:=(71159659,3870782)
private def rt162:Nat×Nat:=(210838010,1216196)
private def rt163:Nat×Nat:=(120178247,2238757)
private def rt164:Nat×Nat:=(135338158,1973301)
private def rt165:Nat×Nat:=(181850646,1435491)
private def rt166:Nat×Nat:=(115603318,2326622)
private def rt167:Nat×Nat:=(100097042,2714217)
private def rt168:Nat×Nat:=(100956139,2689306)
private def rt169:Nat×Nat:=(94629104,2873160)
private def rt170:Nat×Nat:=(122290071,2198198)
private def rt171:Nat×Nat:=(107801522,2510700)
private def rt172:Nat×Nat:=(113947647,2364113)
private def rt173:Nat×Nat:=(54327263,5111782)
private def rt174:Nat×Nat:=(48487717,5743025)
private def rt175:Nat×Nat:=(70248016,3920562)
private def rt176:Nat×Nat:=(58912470,4702258)
private def rt177:Nat×Nat:=(49734458,5594976)
private def rt178:Nat×Nat:=(80246159,3413860)
private def rt179:Nat×Nat:=(111148993,2430862)
private def rt180:Nat×Nat:=(74379678,3694954)
private def rt181:Nat×Nat:=(70416887,3911341)
private def rt182:Nat×Nat:=(194746028,1328655)
private def rt183:Nat×Nat:=(76416195,3595590)
private def rt184:Nat×Nat:=(99448305,2733028)
private def rt185:Nat×Nat:=(84787359,3227544)
private def rt186:Nat×Nat:=(85079876,3215610)
private def rt187:Nat×Nat:=(144754505,1831459)
private def rt188:Nat×Nat:=(133828425,1996043)
private def rt189:Nat×Nat:=(153839137,1719710)
private def rt190:Nat×Nat:=(149453131,1769812)
private def rt191:Nat×Nat:=(151032575,1751770)
private def rt192:Nat×Nat:=(114717170,2345760)
private def rt193:Nat×Nat:=(151166003,1750246)
private def rt194:Nat×Nat:=(147382897,1793460)
private def rt195:Nat×Nat:=(188386042,1381346)
private def rt196:Nat×Nat:=(151218415,1749647)
private def rt197:Nat×Nat:=(135067653,1977376)
private def rt198:Nat×Nat:=(186561299,1396464)
private def rt199:Nat×Nat:=(149418907,1770203)
private def rt200:Nat×Nat:=(121476031,2213832)
private def rt201:Nat×Nat:=(152894615,1730500)
private def rt202:Nat×Nat:=(143831323,1845366)
private def rt203:Nat×Nat:=(163842035,1605447)
private def rt204:Nat×Nat:=(165749033,1583663)
private def rt205:Nat×Nat:=(149060826,1774293)
private def rt206:Nat×Nat:=(148447158,1781303)
private def rt207:Nat×Nat:=(118878412,2263722)
private def rt208:Nat×Nat:=(77350167,3551273)
private def rt209:Nat×Nat:=(112107136,2408010)
private def rt210:Nat×Nat:=(96136989,2829046)
private def rt211:Nat×Nat:=(226801536,1126022)
private def rt212:Nat×Nat:=(97863633,2778979)
private def rt213:Nat×Nat:=(161038676,1637470)
private def rt214:Nat×Nat:=(146904355,1799075)
private def rt215:Nat×Nat:=(178513698,1463137)
private def rt216:Nat×Nat:=(164247512,1600815)
private def rt217:Nat×Nat:=(115028976,2338323)
private def rt218:Nat×Nat:=(65150004,4238343)
private def rt219:Nat×Nat:=(34940414,8021327)
private def rt220:Nat×Nat:=(149620332,1767902)
private def rt221:Nat×Nat:=(102103743,2656029)
private def rt222:Nat×Nat:=(146231440,1809212)
private def rt223:Nat×Nat:=(92797527,2936616)
private def rt224:Nat×Nat:=(59293802,4672101)
private def rt225:Nat×Nat:=(29668532,9470750)
private def rt226:Nat×Nat:=(60187886,4601395)
private def rt227:Nat×Nat:=(59842684,4628694)
private def rt228:Nat×Nat:=(38937592,7183328)
private def rt229:Nat×Nat:=(83939009,3262154)
private def rt230:Nat×Nat:=(137521610,1940411)
private def rt231:Nat×Nat:=(241665550,1042059)
private def rt232:Nat×Nat:=(80404011,3406370)
private def rt233:Nat×Nat:=(151419449,1747350)
private def rt234:Nat×Nat:=(149229146,1772370)
private def rt235:Nat×Nat:=(162404270,1621870)
private def rt236:Nat×Nat:=(165649006,1584806)
private def rt237:Nat×Nat:=(176720818,1477991)
private def rt238:Nat×Nat:=(151364338,1747980)
private def rt239:Nat×Nat:=(153088178,1728288)
private def rt240:Nat×Nat:=(152636754,1733445)
private def rt241:Nat×Nat:=(137376956,1942590)
private def rt242:Nat×Nat:=(151153828,1750385)
private def rt243:Nat×Nat:=(176995958,1475711)
private def rt244:Nat×Nat:=(151341567,1748240)
private def rt245:Nat×Nat:=(188617318,1379430)
private def rt246:Nat×Nat:=(173806881,1502132)
private def rt247:Nat×Nat:=(202873690,1261318)
private def rt248:Nat×Nat:=(172384929,1513913)
private def rt249:Nat×Nat:=(162002090,1626465)
private def rt250:Nat×Nat:=(163374362,1610789)
private def rt251:Nat×Nat:=(207154705,1237002)
private def rt252:Nat×Nat:=(160674098,1641634)
private def rt253:Nat×Nat:=(123502060,2174921)
private def rt254:Nat×Nat:=(168445802,1552858)
private def rt255:Nat×Nat:=(134704443,1982847)
private def rt256:Nat×Nat:=(183304327,1423447)
private def rt257:Nat×Nat:=(139407416,1912004)
private def rt258:Nat×Nat:=(284305601,872970)
private def rt259:Nat×Nat:=(127239615,2103138)
private def rt260:Nat×Nat:=(227320630,1123090)
private def rt261:Nat×Nat:=(189844333,1369264)
private def rt262:Nat×Nat:=(193542686,1338624)
private def rt263:Nat×Nat:=(204936886,1249530)
private def rt264:Nat×Nat:=(190807261,1361287)
private def rt265:Nat×Nat:=(143564839,1849380)
private def rt266:Nat×Nat:=(152347483,1736749)
private def rt267:Nat×Nat:=(143577155,1849194)
private def rt268:Nat×Nat:=(152355909,1736653)
private def rt269:Nat×Nat:=(89330555,3056732)
private def rt270:Nat×Nat:=(147422640,1793006)
private def rt271:Nat×Nat:=(82513552,3320308)
private def rt272:Nat×Nat:=(154361941,1713738)
private def rt273:Nat×Nat:=(140998231,1888041)
private def rt274:Nat×Nat:=(83062164,3297926)
private def rt275:Nat×Nat:=(91052644,2997069)
private def rt276:Nat×Nat:=(138975233,1918514)
private def rt277:Nat×Nat:=(91388318,2985439)
private def rt278:Nat×Nat:=(141225277,1884621)
private def rt279:Nat×Nat:=(83042837,3298715)
private def rt280:Nat×Nat:=(157833736,1674080)
private def rt281:Nat×Nat:=(95871686,2836739)
private def rt282:Nat×Nat:=(139455813,1911275)
private def rt283:Nat×Nat:=(91388133,2985445)
private def rt284:Nat×Nat:=(141051033,1887246)
private def rt285:Nat×Nat:=(83057669,3298110)
private def rt286:Nat×Nat:=(139472855,1911019)
private def rt287:Nat×Nat:=(87957514,3104302)
private def rt288:Nat×Nat:=(129530021,2060791)
private def rt289:Nat×Nat:=(90695355,3009447)
private def rt290:Nat×Nat:=(203540093,1257420)
private def rt291:Nat×Nat:=(98119637,2771555)
private def rt292:Nat×Nat:=(140933608,1889015)
private def rt293:Nat×Nat:=(82400762,3324909)
private def rt294:Nat×Nat:=(129437205,2062189)
private def rt295:Nat×Nat:=(90695390,3009446)
private def rt296:Nat×Nat:=(140993420,1888114)
private def rt297:Nat×Nat:=(82395557,3325121)
private def rt298:Nat×Nat:=(202458081,1264761)
private def rt299:Nat×Nat:=(91413323,2984573)
private def rt300:Nat×Nat:=(149115076,1773673)
private def rt301:Nat×Nat:=(162064438,1625752)
private def rt302:Nat×Nat:=(152188346,1738567)
private def rt303:Nat×Nat:=(93761768,2903209)
private def rt304:Nat×Nat:=(137438835,1941658)
private def rt305:Nat×Nat:=(88451247,3087196)
private def rt306:Nat×Nat:=(119841898,2245217)
private def rt307:Nat×Nat:=(88809274,3074792)
private def rt308:Nat×Nat:=(125095473,2144318)
private def rt309:Nat×Nat:=(63999056,4319395)
private def rt310:Nat×Nat:=(128821548,2072756)
private def rt311:Nat×Nat:=(90695627,3009438)
private def rt312:Nat×Nat:=(73281470,3754922)
private def rt313:Nat×Nat:=(148036034,1785999)
private def rt314:Nat×Nat:=(86487080,3158201)
private def rt315:Nat×Nat:=(119311387,2255406)
private def rt316:Nat×Nat:=(209935133,1221296)
private def rt317:Nat×Nat:=(126216318,2122792)
private def rt318:Nat×Nat:=(68464176,4028650)
private def rt319:Nat×Nat:=(56137412,4942225)
private def rt320:Nat×Nat:=(54830381,5062521)
private def rt321:Nat×Nat:=(137509785,1940589)
private def rt322:Nat×Nat:=(88451497,3087187)
private def rt323:Nat×Nat:=(120257889,2237228)
private def rt324:Nat×Nat:=(88809115,3074797)
private def rt325:Nat×Nat:=(183683988,1420302)
private def rt326:Nat×Nat:=(120494997,2232674)
private def rt327:Nat×Nat:=(73560437,3739689)
private def rt328:Nat×Nat:=(146007652,1812583)
private def rt329:Nat×Nat:=(93726662,2904425)
private def rt330:Nat×Nat:=(129299916,2064257)
private def rt331:Nat×Nat:=(90695443,3009444)
private def rt332:Nat×Nat:=(133986395,1993663)
private def rt333:Nat×Nat:=(78563714,3493691)
private def rt334:Nat×Nat:=(139210784,1914966)
private def rt335:Nat×Nat:=(119883433,2244419)
private def rt336:Nat×Nat:=(88809258,3074792)
private def rt337:Nat×Nat:=(75082020,3658896)
private def rt338:Nat×Nat:=(120601273,2230633)
private def rt339:Nat×Nat:=(110382253,2449149)
private def rt340:Nat×Nat:=(107971672,2506642)
private def rt341:Nat×Nat:=(68173170,4046769)
private def rt342:Nat×Nat:=(139758209,1906720)
private def rt343:Nat×Nat:=(150006628,1763489)
private def rt344:Nat×Nat:=(143704538,1847275)
private def rt345:Nat×Nat:=(152706447,1732649)
private def rt346:Nat×Nat:=(140270702,1899000)
private def rt347:Nat×Nat:=(150357242,1759484)
private def rt348:Nat×Nat:=(118399542,2272919)
private def rt349:Nat×Nat:=(107395223,2520391)
private def rt350:Nat×Nat:=(105409729,2567745)
private def rt351:Nat×Nat:=(107938473,2507434)
private def rt352:Nat×Nat:=(117695429,2286442)
private def rt353:Nat×Nat:=(107365333,2521103)
private def rt354:Nat×Nat:=(149528869,1768947)
private def rt355:Nat×Nat:=(84180031,3252321)
private def rt356:Nat×Nat:=(80552827,3400298)
private def rt357:Nat×Nat:=(145833476,1815206)
private def rt358:Nat×Nat:=(71607833,3846310)
private def rt359:Nat×Nat:=(224846130,1137068)
private def rt360:Nat×Nat:=(106037566,2552771)
private def rt361:Nat×Nat:=(165823069,1582817)
private def rt362:Nat×Nat:=(84388808,3243804)
private def rt363:Nat×Nat:=(152260533,1737743)
private def rt364:Nat×Nat:=(75775325,3625999)
private def rt365:Nat×Nat:=(147585101,1791150)
private def rt366:Nat×Nat:=(75370854,3645191)
private def rt367:Nat×Nat:=(191601718,1354705)
private def rt368:Nat×Nat:=(145728823,1816783)
private def rt369:Nat×Nat:=(68699075,4014025)
private def rt370:Nat×Nat:=(94732026,2869786)
private def rt371:Nat×Nat:=(115511868,2328379)
private def rt372:Nat×Nat:=(75023092,3661692)
private def rt373:Nat×Nat:=(144918270,1828992)
private def rt374:Nat×Nat:=(68326077,4037248)
private def rt375:Nat×Nat:=(95054124,2860446)
private def rt376:Nat×Nat:=(167529301,1563327)
private def rt377:Nat×Nat:=(95492163,2847744)
private def rt378:Nat×Nat:=(86265110,3167257)
private def rt379:Nat×Nat:=(88242082,3094442)
private def rt380:Nat×Nat:=(154436451,1712887)
private def rt381:Nat×Nat:=(140773910,1891420)
private def rt382:Nat×Nat:=(149766638,1766231)
private def rt383:Nat×Nat:=(148992023,1775079)
private def rt384:Nat×Nat:=(142478090,1865750)
private def rt385:Nat×Nat:=(90102043,3030003)
private def rt386:Nat×Nat:=(152268066,1737657)
private def rt387:Nat×Nat:=(96293148,2824518)
private def rt388:Nat×Nat:=(129600503,2059729)
private def rt389:Nat×Nat:=(166463936,1575497)
private def rt390:Nat×Nat:=(94884902,2865353)
private def rt391:Nat×Nat:=(86054496,3175849)
private def rt392:Nat×Nat:=(144364489,1837334)
private def rt393:Nat×Nat:=(160130155,1647848)
private def rt394:Nat×Nat:=(166593057,1574022)
private def rt395:Nat×Nat:=(84354113,3245219)
private def rt396:Nat×Nat:=(130190223,2050846)
private def rt397:Nat×Nat:=(80251152,3413623)
private def rt398:Nat×Nat:=(131470822,2031556)
private def rt399:Nat×Nat:=(72107341,3819034)
private def rt400:Nat×Nat:=(225301192,1134497)
private def rt401:Nat×Nat:=(106251158,2547677)
private def rt402:Nat×Nat:=(179731568,1453047)
private def rt403:Nat×Nat:=(137861107,1935297)
private def rt404:Nat×Nat:=(234190179,1084285)
private def rt405:Nat×Nat:=(242085337,1039688)
private def rt406:Nat×Nat:=(126529398,2116779)
private def rt407:Nat×Nat:=(135614030,1969145)
private def rt408:Nat×Nat:=(71325436,3861730)
private def rt409:Nat×Nat:=(114651771,2347320)
private def rt410:Nat×Nat:=(116542205,2308590)
private def rt411:Nat×Nat:=(108482407,2494461)
private def rt412:Nat×Nat:=(110205338,2453369)
private def rt413:Nat×Nat:=(116441246,2310529)
private def rt414:Nat×Nat:=(104263021,2595095)
private def rt415:Nat×Nat:=(114881048,2341851)
private def rt416:Nat×Nat:=(160497302,1643654)
private def rt417:Nat×Nat:=(96886296,2807319)
private def rt418:Nat×Nat:=(107478725,2518399)
private def rt419:Nat×Nat:=(100518133,2702006)
private def rt420:Nat×Nat:=(113353204,2378291)
private def rt421:Nat×Nat:=(96749625,2811282)
private def rt422:Nat×Nat:=(103293528,2621528)
private def rt423:Nat×Nat:=(149450130,1769846)
private def rt424:Nat×Nat:=(94173401,2888948)
private def rt425:Nat×Nat:=(114154966,2359169)
private def rt426:Nat×Nat:=(115268244,2333058)
private def rt427:Nat×Nat:=(94101917,2891424)
private def rt428:Nat×Nat:=(184935653,1409932)
private def rt429:Nat×Nat:=(76470739,3593002)
private def rt430:Nat×Nat:=(71777911,3837023)
private def rt431:Nat×Nat:=(203000372,1260469)
private def rt432:Nat×Nat:=(72297220,3808666)
private def rt433:Nat×Nat:=(47184202,5905602)
private def rt434:Nat×Nat:=(99899075,2719957)
private def rt435:Nat×Nat:=(81544397,3359846)
private def rt436:Nat×Nat:=(114516572,2350544)
private def rt437:Nat×Nat:=(95952370,2834400)
private def rt438:Nat×Nat:=(88021958,3102069)
private def rt439:Nat×Nat:=(84980365,3219670)
private def rt440:Nat×Nat:=(97712247,2783368)
private def rt441:Nat×Nat:=(88370706,3089986)
private def rt442:Nat×Nat:=(70683857,3896763)
private def rt443:Nat×Nat:=(63476833,4356170)
private def rt444:Nat×Nat:=(75320734,3647569)
private def rt445:Nat×Nat:=(68885862,4002395)
private def rt446:Nat×Nat:=(82082560,3337891)
private def rt447:Nat×Nat:=(88177767,3096671)
private def rt448:Nat×Nat:=(138522306,1925337)
private def rt449:Nat×Nat:=(91267588,2989622)
private def rt450:Nat×Nat:=(85880932,3182930)
private def rt451:Nat×Nat:=(135600446,1969350)
private def rt452:Nat×Nat:=(74863163,3669280)
private def rt453:Nat×Nat:=(71047094,3876929)
private def rt454:Nat×Nat:=(155572958,1699905)
private def rt455:Nat×Nat:=(207785281,1233440)
private def rt456:Nat×Nat:=(234140763,1084565)
private def rt457:Nat×Nat:=(205752987,1244920)
private def rt458:Nat×Nat:=(150601747,1756691)
private def rt459:Nat×Nat:=(156719103,1686812)
private def rt460:Nat×Nat:=(150614063,1756550)
private def rt461:Nat×Nat:=(156727529,1686716)
private def rt462:Nat×Nat:=(134950571,1979139)
private def rt463:Nat×Nat:=(146985870,1797995)
private def rt464:Nat×Nat:=(135293258,1973977)
private def rt465:Nat×Nat:=(135293084,1973980)
private def rt466:Nat×Nat:=(148376495,1782110)
private def rt467:Nat×Nat:=(134810916,1981243)
private def rt468:Nat×Nat:=(146890327,1799287)
private def rt469:Nat×Nat:=(208754900,1227963)
private def rt470:Nat×Nat:=(134909983,1979751)
private def rt471:Nat×Nat:=(146958102,1798313)
private def rt472:Nat×Nat:=(314489041,766882)
private def rt473:Nat×Nat:=(155421079,1701640)
private def rt474:Nat×Nat:=(108998461,2482153)
private def rt475:Nat×Nat:=(140324605,1898188)
private def rt476:Nat×Nat:=(143353131,1852569)
private def rt477:Nat×Nat:=(92446434,2948780)
private def rt478:Nat×Nat:=(148913273,1775979)
private def rt479:Nat×Nat:=(144696313,1832336)
private def rt480:Nat×Nat:=(142781669,1861177)
private def rt481:Nat×Nat:=(152075081,1739861)
private def rt482:Nat×Nat:=(148935557,1775724)
private def rt483:Nat×Nat:=(135464568,1971397)
private def rt484:Nat×Nat:=(147337513,1793979)
private def rt485:Nat×Nat:=(115146753,2335514)
private def rt486:Nat×Nat:=(129975139,2054086)
private def rt487:Nat×Nat:=(147042930,1797344)
private def rt488:Nat×Nat:=(130175254,2051072)
private def rt489:Nat×Nat:=(150095443,1762475)
private def rt490:Nat×Nat:=(122489266,2194372)
private def rt491:Nat×Nat:=(139104557,1916566)
private def rt492:Nat×Nat:=(138980286,1918438)
private def rt493:Nat×Nat:=(161632833,1630683)
private def rt494:Nat×Nat:=(153092858,1728235)
private def rt495:Nat×Nat:=(114736379,2345302)
private def rt496:Nat×Nat:=(138367583,1927668)
private def rt497:Nat×Nat:=(138953906,1918836)
private def rt498:Nat×Nat:=(136066515,1962330)
private def rt499:Nat×Nat:=(34607117,8100443)
private def rt500:Nat×Nat:=(70206682,3922819)
private def rt501:Nat×Nat:=(114641674,2347561)
private def rt502:Nat×Nat:=(149373537,1770721)
private def rt503:Nat×Nat:=(217610084,1177942)
private def rt504:Nat×Nat:=(199878641,1286132)
private def rt505:Nat×Nat:=(265421550,939344)
private def rt506:Nat×Nat:=(204172214,1253850)
private def rt507:Nat×Nat:=(134949443,1979156)
private def rt508:Nat×Nat:=(124729562,2151346)
private def rt509:Nat×Nat:=(128871191,2071803)
private def rt510:Nat×Nat:=(147166553,1795931)
private def rt511:Nat×Nat:=(152228098,1738113)
private def rt512:Nat×Nat:=(178282247,1465054)
private def rt513:Nat×Nat:=(155913229,1696018)
private def rt514:Nat×Nat:=(162462913,1621201)
private def rt515:Nat×Nat:=(95721532,2841093)
private def rt516:Nat×Nat:=(118220332,2276361)
private def rt517:Nat×Nat:=(185860454,1402270)
private def rt518:Nat×Nat:=(67963694,4059811)
private def rt519:Nat×Nat:=(229073441,1113189)
private def rt520:Nat×Nat:=(83765410,3269236)
private def rt521:Nat×Nat:=(146133870,1810681)
private def rt522:Nat×Nat:=(154105046,1716673)
private def rt523:Nat×Nat:=(158626147,1665028)
private def rt524:Nat×Nat:=(78659504,3489146)
private def rt525:Nat×Nat:=(145303756,1823186)
private def rt526:Nat×Nat:=(153537136,1723160)
private def rt527:Nat×Nat:=(186067624,1400554)
private def rt528:Nat×Nat:=(68039449,4055094)
private def rt529:Nat×Nat:=(155218310,1703956)
private def rt530:Nat×Nat:=(105451972,2566738)
private def rt531:Nat×Nat:=(149659656,1767453)
private def rt532:Nat×Nat:=(156517157,1689119)
private def rt533:Nat×Nat:=(97170762,2799070)
private def rt534:Nat×Nat:=(135113775,1976681)
private def rt535:Nat×Nat:=(147097523,1796720)
private def rt536:Nat×Nat:=(170392288,1530623)
private def rt537:Nat×Nat:=(62307441,4438520)
private def rt538:Nat×Nat:=(213605275,1200564)
private def rt539:Nat×Nat:=(78109157,3515259)
private def rt540:Nat×Nat:=(199642144,1288091)
private def rt541:Nat×Nat:=(73003252,3770113)
private def rt542:Nat×Nat:=(240403600,1049187)
private def rt543:Nat×Nat:=(204692391,1250911)
private def rt544:Nat×Nat:=(137519602,1940441)
private def rt545:Nat×Nat:=(148743433,1777919)
private def rt546:Nat×Nat:=(148175523,1784406)
private def rt547:Nat×Nat:=(139601875,1909075)
private def rt548:Nat×Nat:=(150863580,1753700)
private def rt549:Nat×Nat:=(141205716,1884916)
private def rt550:Nat×Nat:=(151265230,1749112)
private def rt551:Nat×Nat:=(153623440,1722174)
private def rt552:Nat×Nat:=(56175567,4938858)
private def rt553:Nat×Nat:=(179403099,1455768)
private def rt554:Nat×Nat:=(152314054,1737131)
private def rt555:Nat×Nat:=(71977284,3826136)
private def rt556:Nat×Nat:=(137379948,1942545)
private def rt557:Nat×Nat:=(148647890,1779010)
private def rt558:Nat×Nat:=(132635597,2014011)
private def rt559:Nat×Nat:=(66871378,4127821)
private def rt560:Nat×Nat:=(134949269,1979159)
private def rt561:Nat×Nat:=(148079980,1785497)
private def rt562:Nat×Nat:=(155289812,1703139)
private def rt563:Nat×Nat:=(56784910,4885086)
private def rt564:Nat×Nat:=(297213780,827601)
private def rt565:Nat×Nat:=(143261980,1853942)
private def rt566:Nat×Nat:=(152140287,1739116)
private def rt567:Nat×Nat:=(143361047,1852449)
private def rt568:Nat×Nat:=(152208062,1738342)
private def rt569:Nat×Nat:=(143915632,1844096)
private def rt570:Nat×Nat:=(152587473,1734008)
private def rt571:Nat×Nat:=(168267388,1554896)
private def rt572:Nat×Nat:=(216011665,1186971)
private def rt573:Nat×Nat:=(176307424,1481416)
private def rt574:Nat×Nat:=(140706301,1892439)
private def rt575:Nat×Nat:=(150655250,1756080)
private def rt576:Nat×Nat:=(242747660,1035946)
private def rt577:Nat×Nat:=(140480489,1895840)
private def rt578:Nat×Nat:=(150500765,1757845)
private def rt579:Nat×Nat:=(138301382,1928665)
private def rt580:Nat×Nat:=(139410897,1911952)
private def rt581:Nat×Nat:=(150037332,1763138)
private def rt582:Nat×Nat:=(135977061,1963677)
private def rt583:Nat×Nat:=(147688127,1789973)
private def rt584:Nat×Nat:=(136400866,1957293)
private def rt585:Nat×Nat:=(147978066,1786661)
private def rt586:Nat×Nat:=(276211077,901421)
private def rt587:Nat×Nat:=(140829355,1890585)
private def rt588:Nat×Nat:=(150739436,1755118)
private def rt589:Nat×Nat:=(152725909,1732427)
private def rt590:Nat×Nat:=(158172316,1670212)
private def rt591:Nat×Nat:=(151652205,1744692)
private def rt592:Nat×Nat:=(157437758,1678603)
private def rt593:Nat×Nat:=(152526448,1734705)
private def rt594:Nat×Nat:=(156274793,1691888)
private def rt595:Nat×Nat:=(160600230,1642478)
private def rt596:Nat×Nat:=(165513377,1586355)
private def rt597:Nat×Nat:=(156395950,1690504)
private def rt598:Nat×Nat:=(115818486,2322490)
private def rt599:Nat×Nat:=(152074389,1739869)
private def rt600:Nat×Nat:=(157749815,1675038)
private def rt601:Nat×Nat:=(151065432,1751394)
private def rt602:Nat×Nat:=(157059553,1682923)
private def rt603:Nat×Nat:=(134957879,1979029)
private def rt604:Nat×Nat:=(150487707,1757994)
private def rt605:Nat×Nat:=(156664311,1687438)
private def rt606:Nat×Nat:=(123558464,2173838)
private def rt607:Nat×Nat:=(149559442,1768597)
private def rt608:Nat×Nat:=(103584113,2613102)
private def rt609:Nat×Nat:=(140847591,1890311)
private def rt610:Nat×Nat:=(150751912,1754976)
private def rt611:Nat×Nat:=(139954572,1903762)
private def rt612:Nat×Nat:=(150140966,1761955)
private def rt613:Nat×Nat:=(126237903,2122377)
private def rt614:Nat×Nat:=(139203624,1915074)
private def rt615:Nat×Nat:=(149627217,1767823)
private def rt616:Nat×Nat:=(106224343,2548316)
private def rt617:Nat×Nat:=(141648847,1878241)
private def rt618:Nat×Nat:=(151300079,1748714)
private def rt619:Nat×Nat:=(144125416,1840936)
private def rt620:Nat×Nat:=(152994385,1729360)
private def rt621:Nat×Nat:=(106330791,2545778)
private def rt622:Nat×Nat:=(119708660,2247776)
private def rt623:Nat×Nat:=(157107571,1682375)
private def rt624:Nat×Nat:=(185516462,1405120)
private def rt625:Nat×Nat:=(48885048,5695842)
private def rt626:Nat×Nat:=(135390297,1972516)
private def rt627:Nat×Nat:=(147286702,1794559)
private def rt628:Nat×Nat:=(99172002,2741040)
private def rt629:Nat×Nat:=(206792469,1239048)
private def rt630:Nat×Nat:=(140065799,1902087)
private def rt631:Nat×Nat:=(150217061,1761085)
private def rt632:Nat×Nat:=(139683938,1907839)
private def rt633:Nat×Nat:=(149955817,1764070)
private def rt634:Nat×Nat:=(149711969,1766855)

namespace pk2_21_16_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,10711355902,5876796066,76633390],
![0,0,0,1401109087],
vx0,
![1134809615812,199223541938,6432604062,0],
vx0,
vx0,
![0,0,4984654336,0],
![0,0,0,561593296],
vx0,
![0,0,45202886817,0],
vx0,
vx0,
![0,646150985002,0,0],
![13476148660323,0,138714385050,0],
![2288857956736,11129937887,0,212929066],
![28748225474613,363517013897,0,0],
![26577749408260,203453639022,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2458473872530,134545535606,24734593862,470704116]
  | some i => match i.val with
    | 1 => ![720380400232,55813597440,13372966993,223248347]
    | 3 => ![1583343732622,70932431072,17830622178,167023493]
    | 4 => ![1304500022032,58484905128,13372966682,223247297]
    | 5 => vx33
    | 7 => ![2458473872530,134545535606,24734593862,470704116]
    | 9 => ![2580960855438,136565322714,29628438462,447565044]
    | 10 => vx33
    | 12 => ![3871096092896,145627010704,30564633687,409023710]
    | 13 => vx33
    | 15 => ![3986399585256,142414282474,28998100407,422682010]
    | 16 => ![4624133675386,175826029560,42208293170,328223184]
    | 17 => ![3489084879836,145866538144,30663930086,408004630]
    | 18 => vx33
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt1,rt2,rt1,rt2,rt1,rt1,rt133,rt2,rt2,rt165,rt0,rt2,rt2,rt0,rt18,rt1,rt1,rt1,rt517,rt518,rt4,(235374661,1077595),rt265,rt266] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt63,rt63,rt63,rt2,rt63,rt63,rt63,rt0,rt63,rt63,(155254906,1703538),rt454,rt265,rt266],
quote90 11901 70931649322 6388425628 202924386 1260898 176540755 1479482 [rt0,rt0,rt3,rt2,rt2,rt0,rt0,rt0,rt1,rt2,rt0,rt8,rt1,rt8,rt2,rt0,rt1,rt2,rt8,rt519,rt520,rt4,rt1,rt521,rt522] [rt64,rt64,rt64,rt64,rt64,rt64,rt64,rt64,rt3,rt2,(166382268,1576430),rt65,rt65,rt65,rt3,rt65,rt65,rt65,rt8,rt65,rt65,rt523,rt523,rt521,rt522],
quote90 11901 58484120499 6867334605 175960032 1484294 132405551 2017476 [rt2,rt1,rt1,rt2,rt1,rt4,rt4,rt133,rt0,rt1,rt0,rt0,rt0,rt2,rt2,rt1,rt1,rt2,rt4,rt1,rt524,rt18,rt1,rt525,rt526] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt201,rt201,rt201,rt66,rt66,rt66,rt455,rt66,rt66,rt66,rt455,rt66,rt66,rt454,rt454,rt525,rt526],
quote90 11901 134544546632 3767153075 202924386 1260898 0 0 [rt0,rt2,rt1,rt1,rt3,rt0,rt1,rt37,rt3,rt11,rt0,rt11,rt0,rt3,rt1,rt2,rt0,rt0,rt1,rt105,rt88,rt1,rt3,rt27,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,(102952219,2631425),rt5,rt8,rt13,rt13,rt13,rt8,rt13,rt13,rt13,rt8,rt13,rt13,rt89,rt89,rt27,rt23],
quote90 11901 134544546632 3604922226 226922810 1125337 0 0 [rt1,rt2,rt0,rt4,rt2,rt258,rt0,rt37,rt1,rt2,rt120,rt1,rt1,rt0,rt0,rt1,rt2,rt4,rt0,rt105,rt88,rt18,rt1,rt27,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt13,rt246,rt13,rt13,rt13,rt0,rt13,rt13,rt89,rt89,rt27,rt23],
quote90 11901 136564509477 3647907074 271820467 916853 0 0 [rt0,rt3,rt0,rt0,rt2,rt4,rt0,rt1,rt1,rt1,rt2,rt1,rt1,rt4,rt2,rt1,rt4,rt0,rt18,rt527,rt528,rt4,rt0,rt267,rt268] [rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt67,rt67,rt67,rt0,rt67,rt67,rt67,rt402,rt67,rt67,(155272297,1703339),(158109351,1670931),rt267,rt268],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt1,rt1,rt2,rt0,rt1,rt1,rt0,rt37,rt4,rt0,rt0,rt1,rt1,rt1,rt4,rt2,rt1,rt1,rt3,rt105,rt88,rt4,rt1,rt27,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt13,rt0,rt13,rt13,rt13,rt2,rt13,rt13,rt89,rt89,rt27,rt23],
quote90 11901 145626153843 2706103360 202924386 1260898 0 0 [rt2,rt2,rt2,rt2,rt2,rt1,rt0,(212254340,1208196),rt1,rt3,rt2,rt2,rt11,rt8,rt8,rt3,rt2,rt1,rt11,rt4,(91663108,2975919),rt1,rt0,(147417872,1793061),(154983476,1706638)] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt8,rt8,rt11,rt269,rt269,rt269,rt3,rt269,rt269,rt269,rt17,rt269,rt269,(157582137,1676954),(158750581,1663607),(147417872,1793061),(154983476,1706638)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt2,rt4,rt3,rt4,rt2,rt1,rt4,rt37,rt1,rt3,rt2,rt4,rt2,rt4,rt1,rt4,rt0,rt0,rt1,rt105,rt88,rt1,rt456,rt27,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt13,rt246,rt13,rt13,rt13,rt2,rt13,rt13,rt89,rt89,rt27,rt23],
quote90 11901 142413401700 2272148874 202924386 1260898 0 0 [rt2,rt2,rt1,rt1,rt1,rt1,rt2,(201375636,1273729),rt17,rt17,rt1,rt1,rt4,rt17,rt1,rt8,rt1,rt0,rt0,rt4,(93774429,2902770),rt4,rt1,rt2,rt529] [rt134,rt134,rt134,rt134,rt134,rt134,rt134,rt134,rt3,rt2,(161887469,1627774),rt135,rt135,rt135,rt2,rt135,rt135,rt135,rt0,rt135,rt135,(156763197,1686309),(157677613,1675863),rt2,rt529],
quote90 0 175825216210 0 202924386 1260898 0 0 [rt1,rt1,rt4,rt3,rt1,rt4,rt2,rt4,rt3,rt0,rt1,rt1,rt0,rt2,rt1,rt4,rt1,rt0,rt1,rt1,rt530,rt18,rt0,rt531,rt532] [rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt0,rt0,rt0,rt68,rt68,rt68,rt2,rt68,rt68,rt68,rt0,rt68,rt68,(165279967,1589021),(166725690,1572507),rt531,rt532],
quote90 11901 145865726315 3144383695 250671290 991188 0 0 [rt3,rt3,rt0,rt8,rt1,rt1,rt0,(212943901,1204300),rt1,rt1,rt2,rt0,rt8,rt2,rt2,rt2,rt2,rt3,rt8,rt0,(84668103,3232409),rt2,(240285153,1049856),(146280629,1808471),rt23] [rt270,rt270,rt270,rt270,rt270,rt270,rt270,rt270,(168766801,1549191),(168766801,1549191),(168766801,1549191),rt271,rt271,rt271,rt1,rt271,rt271,rt271,rt0,rt271,rt271,(157643205,1676256),(158818592,1662830),(146280629,1808471),rt23],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt2,rt0,rt1,rt0,rt4,rt0,rt37,rt1,rt1,rt0,rt4,rt2,rt4,rt4,rt18,rt0,rt2,rt0,rt0,rt88,rt18,rt456,rt27,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt13,rt246,rt13,rt13,rt13,rt0,rt13,rt13,rt89,rt89,rt27,rt23],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt2,rt0,rt0,rt1,rt1,rt0,rt4,rt37,rt1,rt0,rt120,rt0,rt0,rt1,rt0,rt4,rt0,rt0,rt0,rt105,rt88,rt4,rt456,rt27,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt13,rt0,rt13,rt13,rt13,rt3,rt13,rt13,rt89,rt89,rt27,rt23]]
private theorem success : checkAll pk2_21_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨34587935129083868,53167818852408200,51181245958208728,63852486527423400,46853900662213072,58998712856654984,60277537840889128,66513706881221408⟩,⟨34587934985766876,47592309129606512,46655797406948592,56652492242537440,43664749480282488,53336152411972456,54026751173222664,60690474796661848⟩,⟨30431082034061076,40466591570677384,41376107447124280,49464180878044752,39739640359123832,47684816182963152,45983205407461376,52718790488122032⟩,⟨23409246361172836,38132737993226608,41376093296793576,47583219418197656,37066840315477448,45837086724762840,45983191257130672,51152361202753968⟩,⟨21841207628951720,37081046338382920,39379763289487936,46022195891414312,35524740978125640,44629942547748136,44585096539405264,49868115130434016⟩,⟨15425743459804306,36611023899953120,37187443425518848,44904551790883328,30245111689825260,41278646194757832,42649332679852944,48660934002438176⟩,⟨14035824149951440,26060910811527992,30969795139445524,42534952669034088,25662977307026732,39005169945390152,37191025185767048,45606574714546600⟩,⟨6208586217913469,23173765773473764,30483501173451020,39758233506492128,24764962885416952,35801796665822992,37191022166692736,43586055141942464⟩,⟨26889150312,14267730439166904,25628515441558320,36441337219103264,19269361301908904,28686813598586856,32960174468095804,40954611573850664⟩,⟨23003179296,12517088080801216,25628511555587304,35114606734660476,19269357415937888,27531294093391552,32960170582124788,39973695159566168⟩,⟨22816688512,12517087894310432,25628511369096520,35114606548169692,19269357229447104,27531293906900768,32960170395634004,39973694973075384⟩,⟨20846948312,10722681490365690,13117135752271838,33754709814995932,15369708813733394,26346888427455672,28486823719056924,38968257661813864⟩,⟨20746493576,10722681389910954,13117135651817102,23839796295234480,14637818810098414,25602878472853792,27754933715421944,38719993378177320⟩]
private theorem credit : claim92 pk2_21_16_0_0 mn introIndices startCap (flat92 68536555856748480) qs92 = true := by decide +kernel
private theorem amount : price pk2_21_16_0_0 lg 68536555856748480 ≤ 121824058022446092 := by decide +kernel
theorem cert : Cert pk2_21_16_0_0 vx1 121824058022446092 := approve _ lg mn tickets _ success 68536555856748480 qs92 credit amount
theorem total : totalFee pk2_21_16_0_0 121824058022446092 ≤ 125267986983678471 := by decide +kernel
end pk2_21_16_0_0_v
namespace pk2_21_17_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,209934897840,11108871922,148198563],
vx0,
![0,0,6185182540,1329543914],
![1134809615812,0,0,0],
vx0,
vx0,
vx0,
vx0,
![0,0,0,561593296],
vx0,
vx0,
![0,0,183917271867,0],
vx0,
![13476148660323,646150985002,0,0],
![31037083431348,11129937887,0,212929066],
![0,566970652918,0,0],
vx6] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2458473872530,134545399948,24734593862,470704116]
  | some i => match i.val with
    | 1 => ![720380400233,55813597440,13372966995,223248347]
    | 3 => ![1583343724244,70005037574,17830622126,280042510]
    | 4 => ![1304500022032,58484905128,13372966995,223247297]
    | 5 => vx29
    | 7 => vx29
    | 9 => ![2580960855438,136565322714,29628438639,447565044]
    | 10 => vx29
    | 12 => ![4171880239157,149348956681,32107304729,393200230]
    | 13 => vx29
    | 15 => ![3986399585256,142414282474,28998100409,422682010]
    | 16 => ![4624133675387,175826029560,42208293170,328223184]
    | 17 => ![3519827986458,143090148433,29327653069,419808730]
    | 18 => vx29
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt0,rt0,rt0,rt4,rt4,rt133,rt0,rt0,rt165,rt1,rt0,rt3,rt2,rt1,rt0,rt0,rt1,rt517,rt518,rt1,(235374661,1077595),rt265,rt266] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt63,rt63,rt63,rt2,rt63,rt63,rt63,rt2,rt63,rt63,(155254906,1703538),rt454,rt265,rt266],
quote90 11901 70004253549 6424106458 202924386 1260898 173497775 1504693 [rt0,rt2,rt0,rt0,rt3,rt0,rt1,(210992722,1215322),rt2,rt2,rt0,rt42,rt0,rt11,rt8,rt2,rt0,rt1,rt11,rt519,rt520,rt1,rt2,rt521,rt522] [rt64,rt64,rt64,rt64,rt64,rt64,rt64,rt64,rt42,rt42,rt11,rt65,rt65,rt65,rt3,rt65,rt65,rt65,rt3,rt65,rt65,rt523,rt523,rt521,rt522],
quote90 11901 58484120499 6867334605 175960032 1484294 132405551 2017476 [rt2,rt0,rt0,rt0,rt4,rt1,rt4,rt133,rt2,rt0,rt2,rt0,rt2,rt1,rt0,rt3,rt1,rt1,rt4,(215110310,1192063),rt524,rt18,(235374661,1077595),rt525,rt526] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt201,rt201,rt201,rt66,rt66,rt66,rt455,rt66,rt66,rt66,rt455,rt66,rt66,rt454,rt454,rt525,rt526],
quote90 11901 134544546632 3767153075 202924386 1260898 0 0 [rt2,rt0,rt2,rt1,rt0,rt0,rt1,rt37,rt2,rt3,rt2,rt8,rt2,rt42,rt0,rt1,rt2,rt0,rt3,rt105,rt88,rt18,rt2,rt27,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt11,rt8,rt5,rt13,rt13,rt13,rt2,rt13,rt13,rt13,rt8,rt13,rt13,rt89,rt89,rt27,rt23],
quote90 11901 134544546632 3604922226 226922810 1125337 0 0 [rt1,rt0,rt0,rt4,rt3,rt4,rt0,rt37,rt1,rt0,rt2,rt2,rt4,rt0,rt3,rt1,rt1,rt4,rt0,rt105,rt88,rt18,rt1,rt27,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt13,rt2,rt13,rt13,rt13,rt0,rt13,rt13,rt89,rt89,rt27,rt23],
quote90 11901 136564509477 3647907074 271820467 916853 0 0 [rt0,rt2,rt2,rt0,rt2,rt4,rt1,rt1,rt1,rt2,rt2,rt2,rt2,rt1,rt0,rt2,rt4,rt2,rt18,rt527,rt528,(375960454,629413),(239212105,1055918),rt267,rt268] [rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt67,rt67,rt67,rt402,rt67,rt67,rt67,rt402,rt67,rt67,(155272297,1703339),(158109351,1670931),rt267,rt268],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt2,rt0,rt2,rt1,rt1,rt0,rt37,rt1,rt0,rt3,rt2,rt1,rt4,rt4,rt2,rt0,rt0,rt3,rt105,rt88,rt18,rt456,rt27,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt13,rt246,rt13,rt13,rt13,rt0,rt13,rt13,rt89,rt89,rt27,rt23],
quote90 11901 149348145706 2542877473 202924386 1260898 0 0 [rt1,rt2,rt0,rt1,rt2,rt1,rt2,(222967335,1147681),rt0,rt3,rt2,rt2,rt8,rt11,rt8,rt0,rt1,rt0,rt3,(265733084,938249),rt533,rt4,rt3,(148313303,1782832),(155596071,1699641)] [rt272,rt272,rt272,rt272,rt272,rt272,rt272,rt272,rt11,rt2,rt8,rt17,rt17,rt17,rt3,rt17,rt17,rt17,rt3,rt17,rt17,(158530884,1666116),(159807205,1651537),(148313303,1782832),(155596071,1699641)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt18,rt2,rt4,rt1,rt4,rt1,rt37,rt4,rt3,rt3,rt4,rt2,rt4,rt2,rt4,rt0,rt0,rt0,rt105,rt88,rt1,rt456,rt27,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt13,rt0,rt13,rt13,rt13,rt0,rt13,rt13,rt89,rt89,rt27,rt23],
quote90 11901 142413401700 2272148874 250671290 991188 0 0 [rt0,rt0,rt0,rt2,rt0,rt1,rt2,(201375636,1273729),rt2,rt8,rt2,rt0,rt0,rt11,rt1,rt8,rt2,rt2,rt0,rt1,(93774429,2902770),rt18,(238558904,1059608),(147761129,1789140),rt529] [rt134,rt134,rt134,rt134,rt134,rt134,rt134,rt134,(192821880,1344596),rt0,rt3,rt135,rt135,rt135,rt0,rt135,rt135,rt135,rt0,rt135,rt135,(156763197,1686309),(157677613,1675863),(147761129,1789140),rt529],
quote90 0 175825216210 0 327800896 720094 0 0 [rt1,rt0,rt4,rt0,rt1,rt4,rt0,rt4,rt0,rt0,rt0,rt0,rt1,rt2,rt0,rt4,rt2,rt0,rt0,rt0,rt530,rt4,rt1,rt531,rt532] [rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt2,rt3,rt68,rt68,rt68,rt0,rt68,rt68,rt68,rt0,rt68,rt68,(165279967,1589021),(166725690,1572507),rt531,rt532],
quote90 11901 143089271072 3257865053 250671290 991188 0 0 [rt8,rt11,rt3,rt17,rt3,rt1,rt3,(203664198,1256719),rt3,rt2,rt8,rt1,rt0,rt2,rt8,rt3,rt2,rt3,rt3,rt1,(85231039,3209443),rt0,(238900410,1057678),(146372151,1807092),(154268062,1714811)] [rt273,rt273,rt273,rt273,rt273,rt273,rt273,rt273,(170253843,1532204),rt2,(170253843,1532204),rt274,rt274,rt274,rt0,rt274,rt274,rt274,rt2,rt274,rt274,(156935478,1684341),(157903334,1673285),(146372151,1807092),(154268062,1714811)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt1,rt2,rt0,rt4,rt2,rt4,rt2,rt37,rt1,rt2,rt0,rt4,rt1,rt4,rt1,rt4,rt0,rt0,rt1,rt105,rt88,rt1,rt1,rt27,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt13,rt0,rt13,rt13,rt13,rt246,rt13,rt13,rt89,rt89,rt27,rt23],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt2,rt2,rt1,rt4,rt4,rt4,rt37,rt0,rt1,rt120,rt1,rt2,rt2,rt2,rt1,rt0,rt3,rt0,rt105,rt88,rt4,rt456,rt27,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt13,rt0,rt13,rt13,rt13,rt0,rt13,rt13,rt89,rt89,rt27,rt23]]
private theorem success : checkAll pk2_21_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨31581916702419860,50161800425744184,48175227531544712,60846468100759384,43847882235549056,55992694429990968,57271519414225112,63507688454557392⟩,⟨31581915768812012,44586289912651640,43649778189993720,53646473025582568,40658730263327616,50330133195017584,51020731956267792,57684455579706992⟩,⟨27425062780928404,37460572317544720,38370088193991616,46458161624912088,36733621105991168,44678796929830552,42977186154328760,49712771234989368⟩,⟨20403236050615536,35126727682669300,38370082986236272,44577209107640352,34060830004920140,42831076414205584,42977180946573416,48146350892196672⟩,⟨18835205970278204,34075044679709400,36373761630814416,43016194232740784,32518739319452124,41623940889074664,41579094880731784,46862113471760520⟩,⟨12530653495250234,33605022233493044,34181441759058952,41898550124423416,27204983345855932,38272644528298000,39643331013393072,45654932335978280⟩,⟨11029834789164378,24620034822983648,26725390828777300,39528963308246976,22656987946239416,35999180584603092,34185035824980004,42600585353759536⟩,⟨6211094517868539,21357118293172496,26725389458601080,36454910736706240,21758975173527976,32795808953933960,34185034454803800,40580067430053488⟩,⟨17092874456,13865989913107058,22622529442215980,33435351219760896,14009846561173358,28214485439852480,29954188468753492,37948625574508280⟩,⟨13206405048,12164639668326902,22622525555746584,32108620734819720,14009842674703950,26471581077471524,29954184582284084,36967709159725400⟩,⟨13019913494,12164639481835348,22622525369255032,32108620548328168,14009842488212396,26471580890979968,29954184395792528,36967708973233848⟩,⟨6987805232,10420753432458568,11708163220717896,30748719752786344,14009836456104134,24685101871062372,25717992689016796,35962267599604280⟩,⟨6887350496,10420753332003832,11708163120263160,22128909564916496,13342701619063736,24005847083055072,25050857851976400,35714003315967736⟩]
private theorem credit : claim92 pk2_21_17_0_0 mn introIndices startCap (flat92 65530537431853696) qs92 = true := by decide +kernel
private theorem amount : price pk2_21_17_0_0 lg 65530537431853696 ≤ 118818039597465495 := by decide +kernel
theorem cert : Cert pk2_21_17_0_0 vx1 118818039597465495 := approve _ lg mn tickets _ success 65530537431853696 qs92 credit amount
theorem total : totalFee pk2_21_17_0_0 118818039597465495 ≤ 122224028898636174 := by decide +kernel
end pk2_21_17_0_0_v
namespace pk2_21_17_16_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,12176375632,11200197451,126417247],
![0,197758522208,0,0],
![0,0,0,1351325229],
![1134809615812,0,5082790966,0],
vx0,
vx0,
vx0,
![0,0,0,757783234],
vx0,
vx0,
vx0,
![0,0,168976232952,0],
![0,552572119698,0,0],
![8220733804643,0,0,0],
![6474350761351,11277079685,0,202599027],
![26979350617438,455908652424,0,0],
![26838815956500,204493724001,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2458473872530,134545434783,24734593862,470704117]
  | some i => match i.val with
    | 1 => ![720380400232,55813605036,13372966720,223248576]
    | 3 => ![1583343724244,69352529389,17830622126,190393026]
    | 4 => ![1304500022032,58484905128,13372966622,223247297]
    | 5 => vx30
    | 7 => vx30
    | 9 => ![2580960855438,136565328477,29628438470,447564606]
    | 10 => vx30
    | 12 => ![3967598704256,145626973998,30564633689,396948533]
    | 13 => vx30
    | 15 => ![3986409004310,145249472063,28906869389,399052393]
    | 16 => ![4624133675386,184416507883,42208293199,313796486]
    | 17 => ![3518745162256,143186932634,29374878498,410548433]
    | 18 => vx30
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt0,rt3,rt1,rt1,rt4,rt4,rt133,rt0,rt0,rt165,rt2,rt1,rt2,rt2,rt4,rt0,rt2,rt0,rt517,rt518,rt4,(218843982,1170972),rt534,rt535] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt63,rt63,rt63,(179531453,1454705),rt63,rt63,rt63,rt3,rt63,rt63,(144325968,1837915),(144646878,1833081),rt534,rt535],
quote90 11901 69351712983 6449212448 202924386 1260898 170456489 1529890 [rt2,rt1,rt2,rt2,rt1,rt0,rt0,(210992722,1215322),rt1,rt3,rt3,rt3,rt0,rt3,rt8,rt3,rt1,rt0,rt3,rt519,rt520,rt1,rt1,(137682806,1937983),(148855086,1776643)] [rt64,rt64,rt64,rt64,rt64,rt64,rt64,rt64,rt11,rt2,rt2,rt65,rt65,rt65,rt3,rt65,rt65,rt65,rt17,rt65,rt65,(147700067,1789837),(147700067,1789837),(137682806,1937983),(148855086,1776643)],
quote90 11901 58484120499 6867334605 175960032 1484294 132405551 2017476 [rt3,rt1,rt0,rt0,rt4,rt4,rt4,rt133,rt2,rt2,rt0,rt1,rt4,rt0,rt0,rt2,rt3,rt4,rt4,(215110310,1192063),rt524,(275172288,905072),rt1,(136852692,1950487),(148287176,1783130)] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt201,rt201,rt201,rt66,rt66,rt66,rt1,rt66,rt66,rt66,rt1,rt66,rt66,(144646878,1833081),(144646878,1833081),(136852692,1950487),(148287176,1783130)],
quote90 11901 134544546632 3767153075 226922810 1125337 0 0 [rt0,rt2,rt0,rt2,rt1,rt0,rt0,rt37,rt2,rt11,rt0,rt8,rt0,rt3,rt2,rt1,rt1,rt0,rt1,rt105,rt88,rt4,rt503,rt20,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt8,rt13,rt13,rt13,rt2,rt13,rt13,rt13,rt11,rt13,rt13,rt202,rt202,rt20,rt21],
quote90 11901 134544546632 3604922226 226922810 1125337 0 0 [rt0,rt2,rt0,rt4,rt3,rt1,rt0,rt37,rt0,rt2,rt0,rt1,rt4,rt1,rt0,rt3,rt3,rt1,rt0,rt105,rt88,(259728647,959353),rt503,rt20,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt13,rt2,rt13,rt13,rt13,rt0,rt13,rt13,rt202,rt202,rt20,rt21],
quote90 11901 136564509477 3647907074 271820467 916853 0 0 [rt0,rt0,rt1,rt0,rt0,rt18,rt0,rt457,rt0,rt2,(182142614,1433072),rt0,rt1,rt18,rt1,rt0,rt1,rt2,rt4,rt527,rt528,(262421497,949888),(222681426,1149296),(135126091,1976495),(147105949,1796624)] [rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt67,rt67,rt67,rt402,rt67,rt67,rt67,rt402,rt67,rt67,(144343260,1837654),(147183271,1795740),(135126091,1976495),(147105949,1796624)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt2,rt0,rt0,rt0,rt0,rt4,rt0,rt37,rt4,rt0,rt0,rt0,rt0,rt0,rt4,rt2,rt2,rt1,rt4,rt105,rt88,rt1,rt0,rt20,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt13,rt0,rt13,rt13,rt13,rt246,rt13,rt13,rt202,rt202,rt20,rt21],
quote90 11901 145626153843 2706103360 202924386 1260898 0 0 [rt1,rt2,rt2,rt2,rt0,rt3,rt0,(212254340,1208196),rt1,rt3,rt1,rt17,rt42,rt3,rt3,rt2,rt0,rt2,rt8,rt4,(93430163,2914698),rt1,rt0,(139254095,1914314),(149930059,1764364)] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,(107572014,2516174),rt3,rt11,rt275,rt275,rt275,rt8,rt275,rt275,rt275,rt3,rt275,rt275,(146639831,1803060),(147824501,1788416),(139254095,1914314),(149930059,1764364)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt4,rt2,rt4,rt0,rt0,rt4,rt37,rt1,rt2,rt0,rt4,rt2,rt1,rt2,rt4,rt2,rt0,rt0,rt105,rt88,rt4,rt503,rt20,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt13,rt3,rt13,rt13,rt13,rt3,rt13,rt13,rt202,rt202,rt20,rt21],
quote90 11901 145248660089 2136727468 170456489 1529890 0 0 [rt0,rt3,rt1,rt1,rt1,rt1,rt1,(200742090,1278978),rt2,rt3,rt0,rt0,rt0,rt3,rt0,rt3,rt0,rt1,rt2,rt4,(93774602,2902764),rt1,(221933686,1153519),(139310093,1913470),(149968369,1763926)] [rt276,rt276,rt276,rt276,rt276,rt276,rt276,rt276,rt0,rt0,(192822336,1344592),rt277,rt277,rt277,rt2,rt277,rt277,rt277,rt2,rt277,rt277,(146544160,1804501),(146689046,1802319),(139310093,1913470),(149968369,1763926)],
quote90 0 184415660124 0 202924386 1260898 0 0 [rt1,rt0,rt4,rt0,rt18,rt4,rt0,rt1,rt2,rt0,rt1,rt0,rt1,rt3,rt1,rt18,rt0,rt2,rt2,rt1,rt530,rt1,(235717545,1075658),(141208592,1884873),(151267197,1749090)] [rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt0,rt0,rt68,rt68,rt68,rt1,rt68,rt68,rt68,rt0,rt68,rt68,(155799610,1697316),(155799610,1697316),(141208592,1884873),(151267197,1749090)],
quote90 11901 143186124355 3253906393 269494228 925029 0 0 [rt8,rt17,rt3,rt17,rt0,rt0,rt2,(203992153,1254867),rt0,rt0,rt17,rt1,rt17,rt1,rt17,rt2,rt8,rt17,rt17,rt0,(85211209,3210252),rt1,rt0,(137917863,1934442),(149015897,1774806)] [rt278,rt278,rt278,rt278,rt278,rt278,rt278,rt278,rt3,rt3,rt3,rt279,rt279,rt279,rt0,rt279,rt279,rt279,(219508875,1167217),rt279,rt279,(146021433,1812375),(147009600,1797724),(137917863,1934442),(149015897,1774806)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt0,rt2,rt4,rt0,rt4,rt0,rt37,rt18,rt0,rt0,rt1,rt2,rt4,rt4,rt4,rt0,rt2,rt1,rt105,rt88,rt1,rt503,rt20,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt13,rt2,rt13,rt13,rt13,rt246,rt13,rt13,rt202,rt202,rt20,rt21],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt0,rt2,rt0,rt1,rt1,rt1,rt37,rt0,rt0,rt120,rt2,rt0,rt0,rt0,rt18,rt2,rt0,rt1,rt105,rt88,rt1,rt503,rt20,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt13,rt246,rt13,rt13,rt13,rt246,rt13,rt13,rt202,rt202,rt20,rt21]]
private theorem success : checkAll pk2_21_17_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨31581921200515116,50161804923839440,48175232029639968,60846472598854640,43847886733644312,55992698928086224,57271523912320368,63507692952652648⟩,⟨31581921100515108,44586295244354736,43649783521696816,53646478357285664,40658735595030712,50330138526720680,51020737287970888,57684460911410088⟩,⟨27425068155744332,37460577692360648,38370093568807544,46458166999728016,36733626480807096,44678802304646528,42977191529144672,49712776609805296⟩,⟨20403239127437116,35126730759490884,38370086063057856,44577212184461936,34060833081741724,42831079491027208,42977184023394984,48146353969018256⟩,⟨18835206826873044,34075045536304240,36373762487409256,43016195089335624,32518740176046964,41623941745669536,41579095737326608,46862114328355360⟩,⟨11029843019956472,33605023045517224,34181442571083288,41898550936447752,27666772246285828,38272645340322392,39643331825417408,45654933148002608⟩,⟨11029832437525856,23556793445456840,27566689259759296,39528960956608416,22656985594601008,35999178232964568,34185033473341488,42600583002121016⟩,⟨3509586495725360,20549152662445548,27400762579689688,36656898259940784,21758972065970216,32795805846376224,34185031347246048,40580064322495744⟩,⟨13545559664,13865986365792266,22622525894901188,33435347672446104,14009843013858566,28214481892537688,29954184921438700,37948622027193488⟩,⟨12143382416,12164638605304270,22622524492723952,32108619671797088,14009841611681318,26471580014448892,29954183519261452,36967708096702768⟩,⟨11955954978,12164638417876832,22622524305296512,32108619484369648,14009841424253880,26471579827021456,29954183331834016,36967707909275328⟩,⟨9957149704,10420756401803040,11708166190062368,30748722722130816,14009839425448606,24685104840406844,25717995658361268,35962270568948752⟩,⟨9856694968,10420756301348304,11708166089607632,22128912534260972,13342704588408208,24005850052399544,25050860821320872,35714006285312208⟩]
private theorem credit : claim92 pk2_21_17_16_0 mn introIndices startCap (flat92 65530544365328656) qs92 = true := by decide +kernel
private theorem amount : price pk2_21_17_16_0 lg 65530544365328656 ≤ 115943577175104452 := by decide +kernel
theorem cert : Cert pk2_21_17_16_0 vx1 115943577175104452 := approve _ lg mn tickets _ success 65530544365328656 qs92 credit amount
theorem total : totalFee pk2_21_17_16_0 115943577175104452 ≤ 119349566476275131 := by decide +kernel
end pk2_21_17_16_0_v
namespace pk2_21_1_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,209934897840,6071650468,104402282],
![0,0,11222403995,167173080],
vx0,
![1134809615812,0,0,1206167115],
vx0,
vx0,
vx0,
![0,0,0,409476063],
vx0,
vx0,
![0,0,45194156661,0],
vx0,
![0,719380476152,151986701341,0],
![18314362831562,0,0,0],
![325708745816,504871099654,0,0],
![28236928280573,0,0,229720925],
vx31] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2458473872530,134545427860,24734593862,470704116]
  | some i => match i.val with
    | 1 => ![720380400233,55813600598,13372966622,223247926]
    | 3 => ![1583343724244,70932431072,17830622178,180402621]
    | 4 => ![1304500022032,58484905128,13372966683,223247297]
    | 5 => vx34
    | 7 => ![2458473872530,134545427860,24734593862,470704116]
    | 9 => ![2580960855438,136565387294,29628438470,447630178]
    | 10 => vx34
    | 12 => ![4237648213256,151091260617,32829438247,381254343]
    | 13 => vx34
    | 15 => ![3986398681556,142432127872,29006830070,420759023]
    | 16 => ![4624133675387,175826082781,42208293170,346189378]
    | 17 => ![3519576124736,143112671610,29338635746,417655063]
    | 18 => vx34
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt1,rt0,rt2,rt4,rt1,rt133,rt0,rt3,rt165,rt1,rt0,rt0,rt1,rt4,rt1,rt3,rt2,rt517,rt518,rt4,(249119309,999954),rt458,rt459] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt63,rt63,rt63,rt2,rt63,rt63,rt63,rt2,rt63,rt63,(164375938,1599348),(164657590,1596131),rt458,rt459],
quote90 11901 70931649322 6388425628 234613394 1081895 176540755 1479482 [rt0,rt0,rt0,rt1,rt0,rt3,rt0,(210992722,1215322),rt0,rt17,rt0,rt2,rt2,rt11,rt8,rt0,rt1,rt0,rt3,rt519,rt520,rt4,rt4,(153170778,1727345),(158476666,1666736)] [rt64,rt64,rt64,rt64,rt64,rt64,rt64,rt64,rt2,rt11,rt8,rt65,rt65,rt65,rt42,rt65,rt65,rt65,rt2,rt65,rt65,(167710779,1561254),(167710779,1561254),(153170778,1727345),(158476666,1666736)],
quote90 11901 58484120499 6867334605 175960032 1484294 132405551 2017476 [rt0,rt0,rt0,rt1,rt4,rt1,rt1,rt133,rt0,rt0,rt1,rt1,rt0,rt2,rt0,rt2,rt3,rt0,rt1,(215110310,1192063),rt524,rt4,(249119309,999954),(152340664,1736827),(157908756,1673223)] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt201,rt201,rt201,rt66,rt66,rt66,rt455,rt66,rt66,rt66,rt455,rt66,rt66,(164657590,1596131),(164657590,1596131),(152340664,1736827),(157908756,1673223)],
quote90 11901 134544546632 3767153075 226922810 1125337 0 0 [rt3,rt3,rt3,rt2,rt0,rt2,rt0,rt37,rt11,rt3,rt0,rt3,rt0,rt11,rt3,rt0,rt0,rt2,rt3,rt105,rt88,rt18,rt3,rt39,rt38] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt8,rt5,rt11,rt13,rt13,rt13,rt8,rt13,rt13,rt13,rt8,rt13,rt13,rt203,rt203,rt39,rt38],
quote90 11901 134544546632 3604922226 226922810 1125337 0 0 [rt2,rt2,rt0,rt1,rt0,rt1,rt1,rt37,rt3,rt1,rt120,rt0,rt4,rt1,rt0,rt0,rt1,rt1,rt1,rt105,rt88,rt18,(247885412,1006924),rt39,rt38] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt13,rt2,rt13,rt13,rt13,rt0,rt13,rt13,rt203,rt203,rt39,rt38],
quote90 11901 136564509477 3647907074 271820467 916853 0 0 [rt3,rt1,rt0,rt2,rt2,rt1,rt3,rt457,rt4,rt2,rt0,rt3,rt0,rt4,rt1,rt2,rt4,rt1,rt4,rt527,rt528,rt18,rt4,rt460,rt461] [rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt67,rt67,rt67,rt402,rt67,rt67,rt67,rt402,rt67,rt67,(164394601,1599135),(167193983,1567157),rt460,rt461],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt1,rt0,rt2,rt2,rt4,rt0,rt37,rt18,rt0,rt0,rt0,rt0,rt4,rt4,rt2,rt2,rt0,rt1,rt105,rt88,rt4,rt1,rt39,rt38] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt13,rt0,rt13,rt13,rt13,rt2,rt13,rt13,rt203,rt203,rt39,rt38],
quote90 11901 151090431612 2466470492 301187434 813634 0 0 [rt2,rt3,rt2,rt2,rt2,rt2,rt0,(227982150,1119353),rt2,rt3,rt2,rt2,rt8,rt8,rt2,rt1,rt2,rt0,rt8,rt4,(98375037,2764150),rt1,rt4,(155546001,1700213),(160101638,1648173)] [rt280,rt280,rt280,rt280,rt280,rt280,rt280,rt280,rt8,rt42,rt11,rt281,rt281,rt281,rt2,rt281,rt281,rt281,rt11,rt281,rt281,(168368206,1553744),(169386449,1542113),(155546001,1700213),(160101638,1648173)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt3,rt1,rt0,rt1,rt2,rt4,rt4,rt37,rt1,rt0,rt0,rt1,rt2,rt4,rt1,rt4,rt2,rt0,rt1,rt105,rt88,rt4,rt1,rt39,rt38] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt13,rt0,rt13,rt13,rt13,rt2,rt13,rt13,rt203,rt203,rt39,rt38],
quote90 11901 142431306092 2271293700 202924386 1260898 0 0 [rt0,rt0,rt1,rt2,rt1,rt0,rt2,(201436262,1273227),rt3,rt3,rt0,rt0,rt1,rt3,rt0,rt42,rt2,rt1,rt0,rt4,(93774413,2902771),rt4,rt4,(152225289,1738145),rt38] [rt282,rt282,rt282,rt282,rt282,rt282,rt282,rt282,rt2,rt2,(192821836,1344596),rt283,rt283,rt283,rt0,rt283,rt283,rt283,rt1,rt283,rt283,(165999479,1580802),(166768224,1572021),(152225289,1738145),rt38],
quote90 0 175825216210 0 202924386 1260898 0 0 [rt4,rt0,rt1,rt3,rt4,rt1,rt0,rt1,rt0,rt0,rt0,rt0,rt0,rt0,rt3,rt4,rt0,rt0,rt0,rt4,rt530,rt4,rt1,(156696564,1687070),(160888777,1639182)] [rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt0,rt68,rt68,rt68,rt0,rt68,rt68,rt68,rt0,rt68,rt68,(174652794,1495124),(175810322,1485534),(156696564,1687070),(160888777,1639182)],
quote90 11901 143111795366 3256944423 250671290 991188 0 0 [rt3,rt2,rt8,rt11,rt0,rt0,rt2,(203740468,1256288),rt2,rt2,rt8,rt0,rt17,rt0,rt0,rt1,rt3,rt2,rt17,rt3,(85226428,3209632),rt0,rt1,(153408309,1724632),(158639169,1664879)] [rt284,rt284,rt284,rt284,rt284,rt284,rt284,rt284,(170241660,1532344),(170241660,1532344),(170241660,1532344),rt285,rt285,rt285,rt1,rt285,rt285,rt285,rt1,rt285,rt285,(166185629,1578676),(166995488,1569425),(153408309,1724632),(158639169,1664879)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt1,rt0,rt0,rt4,rt0,rt4,rt2,rt37,rt4,rt2,rt0,rt4,rt3,rt4,rt4,rt1,rt2,rt0,rt1,rt105,rt88,rt1,(247885412,1006924),rt39,rt38] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt13,rt246,rt13,rt13,rt13,rt2,rt13,rt13,rt203,rt203,rt39,rt38],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt3,rt2,rt0,rt18,rt258,rt1,rt37,rt3,rt1,rt120,rt1,rt1,rt1,rt0,rt18,rt1,rt0,rt0,rt105,rt88,rt4,(247885412,1006924),rt39,rt38] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt13,rt0,rt13,rt13,rt13,rt2,rt13,rt13,rt203,rt203,rt39,rt38]]
private theorem success : checkAll pk2_21_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨31581918492400160,50161802215724488,48175229321525016,60846469890739688,43847884025529360,55992696219971272,57271521204205416,63507690244537696⟩,⟨31581918390135360,44586292533974992,43649780811317072,53646475646905920,40658732884650968,50330135816340936,51020734577591144,57684458201030344⟩,⟨27425065438313964,37460574974930280,38370090851377176,46458164282297648,36733623763376728,44678799587216112,42977188811714328,49712773892374928⟩,⟨20403236868042052,35126728500095820,38370083803662792,44577209925066872,34060830822346660,42831077231632104,42977181763999944,48146351709623200⟩,⟨18835204998163688,34075043707594876,36373760658699896,43016193260626272,32518738347337612,41623939916960152,41579093908617272,46862112499646008⟩,⟨7294910272765591,33605020686043260,34118258291336636,41898548576973912,28864580714011720,38272642980848576,39643329465943576,45654930788528760⟩,⟨7294907661627015,26142523073394716,26454441960606332,39528966568426584,22656991206419156,35999183844782760,34185039085159696,42600588613939208⟩,⟨7294902927555087,21617333287080192,26454437226534404,36389856858584288,21758975069811992,32795808850217940,34185034351087768,40580067326337464⟩,⟨16636797344,13865989457029946,22622528986138860,33435350763683788,14009846105096246,28214484983775368,29954188012676380,37948625118431168⟩,⟨15139522072,12164641601443926,22622527488863588,32108622667936752,14009844607820974,26471583010588548,29954186515401108,36967711092842424⟩,⟨14953030514,12164641414952368,22622527302372032,32108622481445192,14009844421329416,26471582824096992,29954186328909552,36967710906350864⟩,⟨9364595768,10420755809249104,11708165597508432,30748722129576880,14009838832894670,24685104247852908,25717995065807332,35962269976394816⟩,⟨9264141032,10420755708794368,11708165497053696,22128911941707032,13342703995854272,24005849459845608,25050860228766936,35714005692758272⟩]
private theorem credit : claim92 pk2_21_1_0_0 mn introIndices startCap (flat92 65530537277460552) qs92 = true := by decide +kernel
private theorem amount : price pk2_21_1_0_0 lg 65530537277460552 ≤ 120990859499091319 := by decide +kernel
theorem cert : Cert pk2_21_1_0_0 vx1 120990859499091319 := approve _ lg mn tickets _ success 65530537277460552 qs92 credit amount
theorem total : totalFee pk2_21_1_0_0 120990859499091319 ≤ 124396848800261998 := by decide +kernel
end pk2_21_1_0_0_v
namespace pk2_21_20_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,21165668081,24843705345,35126504],
vx0,
![0,211616456051,0,1559868272],
vx41,
vx0,
vx0,
vx0,
vx0,
![0,596119394247,0,0],
vx0,
vx0,
![0,0,163406302354,0],
vx0,
![12626926485516,0,0,583445619],
![32140383074952,4422642645,0,0],
![0,600862312623,0,37489516],
vx6] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx42
  | some i => match i.val with
    | 1 => ![720380425973,55813545077,13372966935,223247767]
    | 3 => ![1583343858973,70932431072,17830622208,166748687]
    | 4 => ![1304500048973,58484905128,13372966935,223247253]
    | 5 => ![1889963911808,123367358496,23091681360,506272113]
    | 7 => vx42
    | 9 => ![2166127352807,123367437496,24925269184,506271906]
    | 10 => ![1889963920996,123367358496,23091681360,506272113]
    | 12 => ![3479721256807,135464199775,29010371075,428688248]
    | 13 => vx42
    | 15 => ![3633144254064,130676068899,26942262004,449852408]
    | 16 => ![4049186337698,171618982888,42336356576,364877852]
    | 17 => ![3168331896068,136167668018,29314207879,425698168]
    | 18 => ![1889963920996,123367358496,23091681360,506272113]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt1,rt0,rt0,rt0,rt4,rt4,rt204,rt4,rt0,rt403,rt0,rt1,rt4,rt2,rt2,rt0,rt0,rt0,rt536,rt537,rt1,(219811185,1165509),(143401635,1851838),(152235830,1738025)] [rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt69,rt69,rt69,rt0,rt69,rt69,rt69,rt504,rt69,rt69,(145106286,1826160),(145286140,1823451),(143401635,1851838),(152235830,1738025)],
quote90 11901 70931649322 6388425628 202924386 1260898 176540755 1479482 [rt0,rt1,rt0,rt1,rt1,rt0,rt1,(196704975,1312425),rt0,rt3,rt0,rt3,rt1,rt17,rt8,rt0,rt2,rt1,rt11,rt538,rt539,rt1,rt1,(145970666,1813140),(153993393,1717948)] [rt70,rt70,rt70,rt70,rt70,rt70,rt70,rt70,rt3,rt2,rt17,rt71,rt71,rt71,rt8,rt71,rt71,rt71,rt3,rt71,rt71,(148339329,1782535),(148339329,1782535),(145970666,1813140),(153993393,1717948)],
quote90 11901 58484120499 6867334605 175960032 1484294 132405551 2017476 [rt0,rt0,rt0,rt2,rt4,rt4,rt1,rt204,rt0,rt0,rt3,rt2,rt2,rt0,rt1,rt1,rt1,rt1,rt0,rt540,rt541,rt18,(219811185,1165509),(145140552,1825644),(153425483,1724435)] [rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt205,rt205,rt205,rt72,rt72,rt72,rt404,rt72,rt72,rt72,rt404,rt72,rt72,(145286140,1823451),(145286140,1823451),(145140552,1825644),(153425483,1724435)],
quote90 11901 123366550277 4211176221 211850218 1210478 0 0 [rt1,rt3,rt0,rt0,rt2,rt1,rt2,rt49,rt11,rt17,rt55,rt8,rt2,rt3,rt1,rt0,rt0,rt0,rt0,rt2,rt90,rt1,rt0,rt27,rt23] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt11,rt9,rt9,rt14,rt14,rt14,rt8,rt14,rt14,rt14,rt3,rt14,rt14,rt187,rt187,rt27,rt23],
quote90 11901 123366550277 4061973469 202924386 1260898 0 0 [rt0,rt2,rt1,rt0,rt1,rt1,rt1,rt49,rt0,rt1,rt55,rt0,rt4,rt2,rt1,rt2,rt1,rt542,rt1,rt108,rt90,(344204630,689207),(219006845,1170052),rt27,rt23] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt14,rt14,rt14,rt2,rt14,rt14,rt14,rt0,rt14,rt14,rt187,rt187,rt27,rt23],
quote90 11901 123366550277 4175814796 228672124 1115456 0 0 [rt0,rt2,rt1,rt0,rt0,rt4,rt2,(173092089,1508054),rt0,rt1,rt2,rt0,rt1,rt0,rt2,rt3,rt4,rt0,rt18,(181040025,1442207),(66201005,4169559),rt4,(220906936,1159319),(144034648,1842303),(152668896,1733078)] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt259,rt259,rt259,rt91,rt91,rt91,rt1,rt91,rt91,rt91,rt1,rt91,rt91,rt187,(146010387,1812542),(144034648,1842303),(152668896,1733078)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt1,rt2,rt1,rt0,rt4,rt0,rt49,rt18,rt2,rt55,rt0,rt0,rt1,rt1,rt0,rt0,rt2,rt1,rt108,rt90,rt4,rt1,rt27,rt23] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt14,rt14,rt14,rt80,rt14,rt14,rt14,rt80,rt14,rt14,rt187,rt187,rt27,rt23],
quote90 11901 135463359419 3151787069 266150124 936783 0 0 [rt1,rt0,rt1,rt2,rt2,rt2,rt2,(201460852,1273023),rt2,rt8,rt2,rt2,rt8,rt11,rt17,rt2,rt2,rt3,rt8,(246818387,1012952),(90254214,3024731),rt4,rt1,(147945201,1787037),(155344240,1702517)] [rt286,rt286,rt286,rt286,rt286,rt286,rt286,rt286,rt3,(120640937,2229871),rt8,rt287,rt287,rt287,rt3,rt287,rt287,rt287,rt2,rt287,rt287,(148062237,1785700),(148808402,1777177),(147945201,1787037),(155344240,1702517)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt2,rt1,rt0,rt1,rt0,rt1,rt4,rt49,rt1,rt1,rt55,rt1,rt1,rt18,rt2,rt1,rt2,rt0,rt2,rt108,rt90,rt4,(219006845,1170052),rt27,rt23] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt14,rt14,rt14,rt80,rt14,rt14,rt14,rt80,rt14,rt14,rt187,rt187,rt27,rt23],
quote90 11901 130675272458 2832801114 202924386 1260898 0 0 [rt1,rt2,rt0,rt2,rt2,rt1,rt0,(187098981,1392009),rt3,rt8,rt2,rt0,rt0,rt2,rt0,rt42,rt0,rt2,rt1,rt2,(93063544,2927400),rt4,(222997084,1147512),(147391734,1793359),(155656710,1698948)] [rt288,rt288,rt288,rt288,rt288,rt288,rt288,rt288,rt2,rt0,rt3,rt289,rt289,rt289,rt0,rt289,rt289,rt289,rt0,rt289,rt289,(146829937,1800196),(147391889,1793357),(147391734,1793359),(155656710,1698948)],
quote90 0 171618122186 0 202924386 1260898 0 0 [rt4,rt1,rt4,rt0,rt4,rt1,rt2,rt4,rt4,rt4,rt1,rt4,rt2,rt1,rt3,rt0,rt2,rt2,rt1,rt4,(100681686,2697264),rt1,rt1,(149640492,1767672),(156504046,1689269)] [rt290,rt290,rt290,rt290,rt290,rt290,rt290,rt290,rt1,rt0,rt2,rt291,rt291,rt291,rt1,rt291,rt291,rt291,(322980984,737035),rt291,rt291,(157278192,1680426),(157935789,1672914),(149640492,1767672),(156504046,1689269)],
quote90 11901 136166801846 3540805398 250671290 991188 0 0 [rt3,rt17,rt8,rt8,rt0,rt0,rt2,(203570828,1257247),rt0,rt2,rt3,rt1,rt11,rt2,rt8,rt0,rt3,rt8,rt11,rt0,(84552368,3237131),rt18,(225455059,1133628),(147018199,1797626),rt23] [rt292,rt292,rt292,rt292,rt292,rt292,rt292,rt292,rt0,rt2,(186109719,1400205),rt293,rt293,rt293,rt2,rt293,rt293,rt293,rt2,rt293,rt293,(148241546,1783652),(149016509,1774799),(147018199,1797626),rt23],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt0,rt1,rt4,rt4,rt4,rt0,rt49,rt4,rt2,rt55,rt1,rt3,rt4,rt1,rt2,rt2,rt3,rt3,rt108,rt90,rt4,rt0,rt27,rt23] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt14,rt14,rt14,rt80,rt14,rt14,rt14,rt80,rt14,rt14,rt187,rt187,rt27,rt23],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt1,rt2,rt0,rt0,rt4,rt4,rt49,rt1,rt2,rt55,rt4,rt0,rt1,rt0,rt0,rt3,rt0,rt2,rt108,rt90,rt0,(219006845,1170052),rt27,rt23] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt14,rt14,rt14,rt0,rt14,rt14,rt14,rt80,rt14,rt14,rt187,rt187,rt27,rt23]]
private theorem success : checkAll pk2_21_20_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨28806558999566556,47386442722890880,45399869828691416,58071110397906088,41072524532695760,53217336727137680,54496161711371808,60732330751704096⟩,⟨28806558229545660,41810932373385296,40874420650727376,50871115486316224,37883372724061264,47554775655751240,48245374417001448,54909098040440632⟩,⟨27224476409894788,36501823013766608,35594730612519940,43682804043440416,33958263524519472,41903439348358736,40201828572857088,46937413653517696⟩,⟨21628691611017364,34344298300105352,35594728364875388,41801854486279472,33105333568453448,40055721792844592,40201826325212536,45370996270835792⟩,⟨20152665158161240,33436038460318804,34042944284198200,40478214153913824,31549549932873676,39121890071133088,38982527912703008,44117128437539000⟩,⟨13047930431747708,32787681399677328,32306658774937956,39597941573708816,26536376972645364,36805148290700648,37316642704182720,42993392068165472⟩,⟨12266736008470484,22836945862707396,26804161556416072,37652149546375152,22520864288788424,34953812784956492,32487762946871944,40384573254831352⟩,⟨5224846199603674,20299107543476388,26205354660268584,35047618574511548,21676872342186120,31968743509737352,32487760560010172,38488600094729904⟩,⟨9923507608,13538519074548412,22009252516790852,32097915916959768,13080903064071640,26935583516293568,28726288244271808,36206414401496864⟩,⟨9182650648,11877351566692580,22009251775933876,30860042366266128,13080902323214680,25235621983752936,28726287503414848,35288606770182844⟩,⟨8970576028,11877351354617960,22009251563859256,30860042154191508,13080902111140060,25235621771678316,28726287291340228,35288606558108224⟩,⟨3639079412,10174650086947502,11262404487146482,29591217192612296,13080896779643444,23493156628705936,24343297627710512,34347849163893116⟩,⟨3538959972,10174649986828062,11262404387027042,21437050834895132,12457997006163810,22858941931359904,23720397854230880,34121342779426968⟩]
private theorem credit : claim92 pk2_21_20_0_0 mn introIndices startCap (flat92 62755166872283776) qs92 = true := by decide +kernel
private theorem amount : price pk2_21_20_0_0 lg 62755166872283776 ≤ 111282435500255799 := by decide +kernel
theorem cert : Cert pk2_21_20_0_0 vx1 111282435500255799 := approve _ lg mn tickets _ success 62755166872283776 qs92 credit amount
theorem total : totalFee pk2_21_20_0_0 111282435500255799 ≤ 114726364461488178 := by decide +kernel
end pk2_21_20_0_0_v
namespace pk2_21_20_16_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,232782124132,7136799921,1594994775],
![0,0,17706905424,0],
vx0,
vx41,
![0,501434186089,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,41990187803,0],
![0,0,105464009592,0],
![7653193237517,0,0,824568984],
![5867630323556,8637511203,1362468812,0],
![28407689091157,691332652222,0,0],
vx35] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx32
  | some i => match i.val with
    | 1 => ![720380425972,55813541415,13372966872,223247419]
    | 3 => ![1583343858972,70932431072,17830622252,151313219]
    | 4 => ![1304500048972,58484905128,13372966602,223247253]
    | 5 => ![1889963911808,123367401671,23091681626,506272114]
    | 7 => vx32
    | 9 => ![2166127352806,123367401671,24925269346,506271906]
    | 10 => vx32
    | 12 => ![3857447612702,138122817244,30158703586,412422404]
    | 13 => vx32
    | 15 => ![3633146234720,130631375910,26922956418,454176944]
    | 16 => ![4054657706806,171223726355,42208289811,332420244]
    | 17 => ![3168040348806,136196426202,29326648592,423159244]
    | 18 => vx32
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt1,rt0,rt0,rt4,rt4,rt204,rt4,rt1,rt403,rt1,rt1,rt1,rt0,rt1,rt0,rt2,rt1,rt536,rt537,(243062199,1034170),rt543,rt462,rt463] [rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt69,rt69,rt69,rt504,rt69,rt69,rt69,rt504,rt69,rt69,(134142388,1991313),rt464,rt462,rt463],
quote90 11901 70931649322 6388425628 234613394 1081895 176540755 1479482 [rt0,rt2,rt1,rt2,rt2,rt2,rt3,(196704974,1312425),rt0,rt11,(198761837,1295384),rt3,rt0,rt3,rt3,rt0,rt2,rt3,rt11,rt538,rt539,rt1,(209311723,1224818),rt544,rt545] [rt70,rt70,rt70,rt70,rt70,rt70,rt70,rt70,rt11,rt8,rt17,rt71,rt71,rt71,rt8,rt71,rt71,rt71,rt11,rt71,rt71,(137413249,1942043),(138346447,1927986),rt544,rt545],
quote90 11901 58484120499 6867334605 175960032 1484294 132405551 2017476 [rt0,rt2,rt3,rt2,rt1,rt4,rt4,rt204,rt0,rt0,(179083381,1458417),rt2,rt0,rt1,rt0,rt0,rt1,rt1,rt1,rt540,rt541,(255903944,972796),rt1,rt465,rt546] [rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt205,rt205,rt205,rt72,rt72,rt72,rt404,rt72,rt72,rt72,rt404,rt72,rt72,(134360060,1988034),rt464,rt465,rt546],
quote90 11901 123366550277 4211176221 211850218 1210478 0 0 [rt1,rt0,rt2,rt0,rt1,rt1,rt0,rt49,rt2,rt17,rt55,rt11,rt0,rt3,rt1,rt2,rt0,rt1,rt0,rt2,rt90,rt231,rt48,rt20,rt21] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt14,rt14,rt14,rt2,rt14,rt14,rt14,rt3,rt14,rt14,rt188,rt40,rt20,rt21],
quote90 11901 123366550277 4061973469 211850218 1210478 0 0 [rt0,rt2,rt1,rt4,rt0,rt505,rt2,rt49,rt0,rt0,rt55,rt0,rt0,rt0,rt2,rt2,rt2,rt542,rt1,rt108,rt90,rt231,rt48,rt20,rt21] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt14,rt14,rt14,rt80,rt14,rt14,rt14,rt2,rt14,rt14,rt188,rt40,rt20,rt21],
quote90 11901 123366550277 4175814796 228672124 1115456 0 0 [rt0,rt1,rt0,rt1,rt2,rt4,rt0,(173092089,1508054),rt0,rt0,rt3,rt0,rt0,rt2,rt0,rt1,rt4,rt3,rt4,(181040025,1442207),(66201005,4169559),rt1,rt1,(135583584,1969604),(147418936,1793048)] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt259,rt259,rt259,rt91,rt91,rt91,rt1,rt91,rt91,rt91,(212368968,1207548),rt91,rt91,rt188,(136017505,1963068),(135583584,1969604),(147418936,1793048)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt1,rt0,rt0,rt2,rt2,rt1,rt1,rt49,rt4,rt2,rt55,rt3,rt0,rt4,rt4,rt0,rt0,rt0,rt2,rt108,rt90,rt231,rt1,rt20,rt21] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt14,rt14,rt14,rt80,rt14,rt14,rt14,rt80,rt14,rt14,rt188,rt40,rt20,rt21],
quote90 11901 138121977320 3035194857 202924386 1260898 0 0 [rt3,rt2,rt1,rt2,rt1,rt2,rt0,rt0,rt2,rt2,rt0,rt8,rt11,rt42,rt0,rt0,rt0,rt1,rt3,(265733084,938249),rt533,rt4,rt1,rt547,rt548] [rt136,rt136,rt136,rt136,rt136,rt136,rt136,rt136,rt3,rt2,rt8,rt17,rt17,rt17,rt2,rt17,rt17,rt17,rt2,rt17,rt17,(137568022,1939712),(139602049,1909073),rt547,rt548],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt1,rt4,rt2,rt4,rt0,rt505,rt4,rt49,rt4,rt3,rt55,rt4,rt1,rt4,rt2,rt1,rt0,rt0,rt0,rt108,rt90,rt231,rt0,rt20,rt21] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt14,rt14,rt14,rt80,rt14,rt14,rt14,rt80,rt14,rt14,rt188,rt40,rt20,rt21],
quote90 11901 130630575679 2834935982 246999525 1011929 0 0 [rt1,rt0,rt1,rt0,rt0,rt0,rt2,(186964913,1393120),rt11,rt3,rt0,rt2,rt1,rt3,rt2,rt11,rt0,rt0,rt1,rt2,(93063581,2927398),rt4,(207858284,1233028),(137385610,1942460),rt2] [rt294,rt294,rt294,rt294,rt294,rt294,rt294,rt294,rt2,rt2,rt0,rt295,rt295,rt295,rt2,rt295,rt295,rt295,rt0,rt295,rt295,(135669410,1968311),(137385783,1942457),(137385610,1942460),rt2],
quote90 0 171222939503 0 250671290 991188 0 0 [rt4,rt1,rt4,rt0,rt1,rt4,rt1,rt4,rt4,rt2,rt0,rt4,rt0,rt1,rt1,rt0,rt0,rt2,rt1,rt4,(100781871,2694359),rt4,(223698008,1143553),rt549,rt550] [rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt3,rt0,rt3,rt92,rt92,rt92,rt3,rt92,rt92,rt92,rt0,rt92,rt92,(145957087,1813344),(147855190,1788065),rt549,rt550],
quote90 11901 136195604970 3539628136 250671290 991188 0 0 [rt3,rt0,rt8,rt8,rt3,rt0,rt0,rt1,rt1,rt0,rt11,rt1,rt2,rt1,rt3,rt2,rt8,rt8,rt11,rt0,(84547027,3237349),rt4,rt2,(138566267,1924675),(149459492,1769739)] [rt296,rt296,rt296,rt296,rt296,rt296,rt296,rt296,rt0,rt2,rt0,rt297,rt297,rt297,rt2,rt297,rt297,rt297,rt0,rt297,rt297,(137079804,1947066),(139032148,1917657),(138566267,1924675),(149459492,1769739)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt0,rt0,rt1,rt2,rt4,rt1,rt49,rt18,rt3,rt55,rt1,rt0,rt1,rt4,rt1,rt3,rt1,rt0,rt108,rt90,rt231,rt48,rt20,rt21] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt14,rt14,rt14,rt80,rt14,rt14,rt14,rt80,rt14,rt14,rt188,rt40,rt20,rt21],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt2,rt2,rt2,rt2,rt4,rt1,rt1,rt49,rt4,rt0,rt55,rt4,rt2,rt4,rt0,rt1,rt0,rt542,rt2,rt108,rt90,rt231,rt1,rt20,rt21] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt14,rt14,rt14,rt0,rt14,rt14,rt14,rt80,rt14,rt14,rt188,rt40,rt20,rt21]]
private theorem success : checkAll pk2_21_20_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨28806574296878008,47386458020202328,45399885126002864,58071125695217536,41072539830007208,53217352024449136,54496177008683264,60732346049015544⟩,⟨28806573515738808,41810947659578440,40874435936920520,50871130772509368,37883388010254416,47554790941944376,48245389703194592,54909113326633776⟩,⟨27224491734579228,36501838338451056,35594745937204388,43682819368124864,33958278849203916,41903454673043184,40201843897541528,46937428978202144⟩,⟨21628704008241052,34344310697329040,35594740762099076,41801866883503160,33105345965677132,40055734190068280,40201838722436216,45371008668059480⟩,⟨20152674729181176,33436048031338740,34042953855218136,40478223724933760,31549559503893608,39121899642153024,38982537483722936,44117138008558936⟩,⟨12266749145340922,32507970089621248,30796462432033628,39597951304397424,27938450149819372,36891226033926104,37316652434871296,42993401798854096⟩,⟨12266741704180602,24801999053575452,25502251194675392,37572234944729624,22520869984498720,34953818480666604,32487768642582016,40384578950541472⟩,⟨8037295203188958,21792363229509912,25502245923028660,34674308166659612,21676875153111168,31968746320662548,32487763370935284,38488602905655072⟩,⟨12105037984,13538521256078788,22009254698321196,32097918098490148,13080905245602016,26935585697823944,28726290425802144,36206416583027248⟩,⟨11009487984,11877353393529916,22009253602771176,30860044193103472,13080904150052016,25235623810590272,28726289330252144,35288608597020184⟩,⟨10742743684,11877353126785616,22009253336026876,30860043926359172,13080903883307716,25235623543845972,28726289063507844,35288608330275884⟩,⟨7894559328,10174654342427418,11262408742626398,29591221448092212,13080901035123360,23493160884185852,24343301883190428,34347853419373032⟩,⟨7792113716,10174654239981806,11262408640180786,21437055088048876,12458001259317554,22858946184513648,23720402107384624,34121347032580712⟩]
private theorem credit : claim92 pk2_21_20_16_0 mn introIndices startCap (flat92 62755179567349744) qs92 = true := by decide +kernel
private theorem amount : price pk2_21_20_16_0 lg 62755179567349744 ≤ 108563224795568890 := by decide +kernel
theorem cert : Cert pk2_21_20_16_0 vx1 108563224795568890 := approve _ lg mn tickets _ success 62755179567349744 qs92 credit amount
theorem total : totalFee pk2_21_20_16_0 108563224795568890 ≤ 112007153756801269 := by decide +kernel
end pk2_21_20_16_0_v
namespace pk2_21_20_20_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,19364255613,29251581051,40739930],
![0,26938857301,0,92166444],
![0,9284017559,0,0],
![1772533305563,209000847856,0,1615828016],
vx0,
vx0,
vx0,
![0,0,118427164928,1095890801],
vx0,
vx0,
vx0,
vx0,
vx0,
![6444181813313,417101459260,0,0],
![35772293253478,79250923148,27971125032,0],
![0,494729371570,0,0],
![26838815956501,178516741340,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx43
  | some i => match i.val with
    | 1 => ![720380383398,55813551861,13372966852,223247582]
    | 3 => ![1583343865581,70932431072,17830622792,149428136]
    | 4 => ![1304500024458,58484905128,13372966852,223247340]
    | 5 => vx43
    | 7 => vx44
    | 9 => ![1328604353086,108586873175,24158995942,556381394]
    | 10 => vx43
    | 12 => ![3184097729861,127071143613,28587291187,408492156]
    | 13 => vx44
    | 15 => ![3204160881241,118032427312,24927128127,478789672]
    | 16 => ![3363182057145,165650560475,42208285267,262267730]
    | 17 => ![2733146718893,119347462551,26019871196,468560912]
    | 18 => vx44
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt0,rt1,rt0,rt298,(301075995,814026),rt206,rt2,rt466,rt299,rt1,rt1,rt0,rt1,rt2,rt0,rt2,rt1,rt551,rt552,(209120210,1225900),rt506,rt467,rt468] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt73,rt73,rt73,(243403689,1032241),rt73,rt73,rt73,rt3,rt73,rt73,(115739532,2324006),rt507,rt467,rt468],
quote90 11901 70931649322 6388425628 202924386 1260898 176540755 1479482 [rt1,rt0,rt0,rt2,rt0,rt1,rt1,rt553,rt2,rt3,rt554,rt3,rt3,rt3,rt8,rt2,rt3,rt1,rt8,rt3,rt555,(228092275,1118731),(208791546,1227756),rt556,rt557] [rt74,rt74,rt74,rt74,rt74,rt74,rt74,rt74,rt3,rt11,rt2,rt75,rt75,rt75,rt8,rt75,rt75,rt75,rt2,rt75,rt75,(118844327,2264376),(138002632,1933165),rt556,rt557],
quote90 11901 58484120499 6867334605 175960032 1484294 132405551 2017476 [rt3,rt0,rt2,rt1,rt4,(245705662,1019237),rt1,rt206,rt2,rt1,rt558,rt0,rt2,rt2,rt2,rt1,rt0,rt0,rt4,(182873296,1427018),rt559,(221961955,1153360),rt506,rt560,rt561] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt2,rt300,rt300,rt76,rt76,rt76,rt2,rt76,rt76,rt76,rt1,rt76,rt76,(115791138,2323015),rt507,rt560,rt561],
quote90 11901 108585844240 4798309674 171638965 1520093 0 0 [rt1,rt0,rt1,rt1,rt0,rt52,rt0,rt44,rt8,rt11,rt47,rt8,rt2,rt17,rt0,rt0,rt2,rt0,rt0,rt126,rt109,rt1,rt48,rt20,rt21] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt17,rt7,rt7,rt15,rt15,rt15,rt3,rt15,rt15,rt15,rt8,rt15,rt15,rt166,rt40,rt20,rt21],
quote90 11901 108585844240 4666334022 171638965 1520093 0 0 [rt0,rt3,rt0,rt4,rt0,rt52,rt2,rt44,rt1,rt3,rt47,rt2,(241701805,1041854),rt0,rt1,rt0,rt2,(219671965,1166295),rt0,rt126,rt109,rt469,rt48,rt20,rt21] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt15,rt15,rt15,rt0,rt15,rt15,rt15,rt0,rt15,rt15,rt166,rt40,rt20,rt21],
quote90 11901 108585844240 4767031115 178336142 1464608 0 0 [rt2,rt2,rt0,rt0,rt1,rt1,rt0,rt301,rt1,rt302,rt303,rt0,rt2,rt2,rt1,rt0,rt1,rt0,rt4,rt562,rt563,rt1,(207055734,1237561),rt470,rt471] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt93,rt93,rt93,rt77,rt77,rt77,rt0,rt77,rt77,rt77,rt2,rt77,rt77,rt166,(136855331,1950447),rt470,rt471],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt1,rt0,rt0,rt2,rt2,rt52,rt0,rt44,rt2,rt58,rt47,rt1,rt2,rt0,rt4,rt0,rt0,rt2,rt2,rt126,rt109,rt1,rt48,rt20,rt21] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt15,rt15,rt15,rt405,rt15,rt15,rt15,rt2,rt15,rt15,rt166,rt40,rt20,rt21],
quote90 11901 127070355025 3519857618 250671290 991188 0 0 [rt0,rt1,rt4,rt3,rt8,rt0,rt3,(198522793,1297365),rt3,rt3,rt0,rt3,rt8,rt2,rt8,rt0,rt0,rt3,rt8,rt0,(90760839,3007178),rt0,rt0,(139888236,1904762),(150737111,1755145)] [rt304,rt304,rt304,rt304,rt304,rt304,rt304,rt304,rt3,rt11,rt2,rt305,rt305,rt305,rt3,rt305,rt305,rt305,rt2,rt305,rt305,(120730105,2228158),(139888410,1904759),(139888236,1904762),(150737111,1755145)],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt0,rt1,rt0,rt1,rt2,rt52,rt564,rt44,rt0,rt58,rt47,rt4,rt2,rt2,rt4,rt3,rt1,rt3,rt0,rt126,rt109,rt469,rt48,rt20,rt21] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt15,rt15,rt15,rt1,rt15,rt15,rt15,rt2,rt15,rt15,rt166,rt40,rt20,rt21],
quote90 11901 118031565308 3436706779 228689174 1115359 0 0 [rt1,rt0,rt1,rt0,rt1,rt0,rt0,(173104994,1507947),rt11,rt3,rt0,rt0,rt0,rt8,rt1,rt17,rt0,rt2,rt0,rt0,(91128216,2994450),rt4,(207851725,1233065),(137381275,1942525),rt21] [rt306,rt306,rt306,rt306,rt306,rt306,rt306,rt306,rt3,rt2,rt3,rt307,rt307,rt307,rt11,rt307,rt307,rt307,rt8,rt307,rt307,(118223144,2276307),(137381449,1942522),(137381275,1942525),rt21],
quote90 0 165649771546 0 250671290 991188 0 0 [rt4,rt0,rt4,rt1,rt4,rt4,rt0,rt1,rt2,rt0,rt2,rt4,rt2,rt3,rt1,rt1,rt2,rt0,rt0,rt1,(94040050,2893568),rt4,rt1,(140966896,1888513),(151101845,1750978)] [rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,(231964827,1096856),rt1,rt1,rt137,rt137,rt137,rt4,rt137,rt137,rt137,rt2,rt137,rt137,(130059553,2052814),(149217858,1772499),(140966896,1888513),(151101845,1750978)],
quote90 11901 119346658633 4228290886 238714345 1058729 0 0 [rt11,rt3,rt2,rt17,rt1,rt1,rt0,(180693492,1445078),rt2,rt0,rt8,rt3,rt8,rt1,rt17,rt0,rt8,rt8,rt8,rt1,(82503478,3320719),(240730374,1047341),rt0,(138129729,1931251),rt2] [rt308,rt308,rt308,rt308,rt308,rt308,rt308,rt308,rt3,rt1,(216847563,1182250),rt232,rt232,rt232,rt0,rt232,rt232,rt232,rt0,rt232,rt232,(118587893,2269301),(138129903,1931248),(138129729,1931251),rt2],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt2,rt1,rt2,rt4,rt2,rt52,rt0,rt44,rt0,rt58,rt47,rt2,rt0,rt0,rt4,rt0,rt2,rt0,rt3,rt126,rt109,rt469,rt48,rt20,rt21] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt15,rt15,rt15,rt0,rt15,rt15,rt15,rt8,rt15,rt15,rt166,rt40,rt20,rt21],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt0,rt2,rt2,rt4,rt1,rt52,rt4,rt44,rt2,rt58,rt47,rt4,rt0,rt1,rt4,rt0,rt0,rt0,rt2,rt126,rt109,rt1,rt1,rt20,rt21] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt15,rt15,rt15,rt405,rt15,rt15,rt15,rt1,rt15,rt15,rt166,rt40,rt20,rt21]]
private theorem success : checkAll pk2_21_20_20_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22233116655719672,40813000379043992,38826427484844528,51497668054059200,34499082188848872,46643894383290792,47922719367524920,54158888407857208⟩,⟨22233115705684372,35237489849524000,34300978126866084,44297672962454928,31309930200199980,40981333131889952,41671931893140144,48335655516579344⟩,⟨22233115433098760,31530779607197884,29021288045013468,37109361475933944,27384820957013028,35329996780852272,33628386005350624,40363971086011224⟩,⟨19585950567861016,29368530539113376,29021286459277596,35228412580681680,27384819371277156,33482279887246808,33628384419614752,38797554365238000⟩,⟨18201793265572268,28669773239115752,27972914216910440,34105570218912864,26827755726124972,32734104536457384,32580243441668168,37564315578818864⟩,⟨8396100189142791,28458735615365988,26751522845662068,33426094344107120,22939162221436212,31607613261897148,31206096817300328,36507404151053408⟩,⟨5814678680341812,21648101646423680,21507115832309408,32006848452976792,18721879261217904,30281162198087168,27117762227234752,34377906908954256⟩,⟨5814677708243652,17846602852632206,20773505114276100,29485932655869912,18373905081474688,27505855532521564,27117761255136592,32634794276676348⟩,⟨968844162262815,12309200954089004,17781738437642386,27158065499795148,11174258411464996,23263093826089928,23909902212028028,30753055364606048⟩,⟨968840506748843,10917742477492064,17781734782128414,26007592266102924,11174254755951024,21779797481664920,23909898556514056,29913401015524224⟩,⟨968840323414955,10917742294158176,17781734598794526,26007592082769036,11174254572617136,21779797298331032,23909898373180168,29913400832190336⟩,⟨2569511020,9491499458147082,9104935485906700,24828359120735276,10550782307409112,20259420647796172,19655715223804788,29052757226882232⟩,⟨2467034904,9491499355670966,9104935383430584,18596432272066644,10048364122175942,19746662393432004,19153297038571620,28851595309827688⟩]
private theorem credit : claim92 pk2_21_20_20_0 mn introIndices startCap (flat92 56181724179631048) qs92 = true := by decide +kernel
private theorem amount : price pk2_21_20_20_0 lg 56181724179631048 ≤ 96394224424049124 := by decide +kernel
theorem cert : Cert pk2_21_20_20_0 vx1 96394224424049124 := approve _ lg mn tickets _ success 56181724179631048 qs92 credit amount
theorem total : totalFee pk2_21_20_20_0 96394224424049124 ≤ 99838153385281503 := by decide +kernel
end pk2_21_20_20_0_v
namespace pk2_21_21_17_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,232782124132,24843705345,73234684],
vx0,
![0,0,0,1521760091],
vx41,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,24796715523,0],
![0,501434186089,0,0],
![7653193237517,0,122657481872,824568984],
![34275319414712,8025714616,1362468812,0],
![0,498628721164,0,0],
![26838815956500,193315727646,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx7
  | some i => match i.val with
    | 1 => ![720380425973,55813541415,13372966872,223247419]
    | 3 => ![1583343858973,69078160550,17830622308,154519344]
    | 4 => ![1304500048973,58484905128,13372966872,223247253]
    | 5 => vx7
    | 7 => vx7
    | 9 => ![2137137239807,124746954579,24963414766,486975844]
    | 10 => vx7
    | 12 => ![3857447612702,138122838387,30158703586,412422404]
    | 13 => vx7
    | 15 => ![3633159505436,133375498500,26794899818,438881984]
    | 16 => ![4054657706807,175031035278,42208289520,332420244]
    | 17 => ![2657304995444,124606159160,23867869136,487759864]
    | 18 => vx7
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt1,rt2,rt0,rt0,rt4,rt1,rt204,rt1,rt0,rt403,rt18,rt1,rt4,rt3,rt1,rt0,rt0,rt0,rt536,rt537,(243062199,1034170),rt543,rt462,rt463] [rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt69,rt69,rt69,rt0,rt69,rt69,rt69,rt504,rt69,rt69,(134142388,1991313),rt464,rt462,rt463],
quote90 11901 69077374201 6459767419 202924386 1260898 170456489 1529890 [rt1,rt0,rt0,rt1,rt2,rt0,rt0,(196704975,1312425),rt0,rt17,rt0,rt11,rt1,rt8,rt3,rt0,rt1,rt2,rt8,rt538,rt539,rt1,(209311723,1224818),rt544,rt545] [rt70,rt70,rt70,rt70,rt70,rt70,rt70,rt70,rt3,rt3,rt3,rt71,rt71,rt71,rt11,rt71,rt71,rt71,rt11,rt71,rt71,(137413249,1942043),(138346447,1927986),rt544,rt545],
quote90 11901 58484120499 6867334605 175960032 1484294 132405551 2017476 [rt2,rt1,rt2,rt0,rt4,rt4,rt4,rt204,rt2,rt1,rt2,rt1,rt0,rt1,rt1,rt2,rt1,rt1,rt4,rt540,rt541,(255903944,972796),rt543,rt465,rt546] [rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt205,rt205,rt205,rt72,rt72,rt72,rt404,rt72,rt72,rt72,rt404,rt72,rt72,(134360060,1988034),rt464,rt465,rt546],
quote90 11901 123366550277 4211176221 211850218 1210478 0 0 [rt1,rt2,rt2,rt0,rt1,rt2,rt0,rt49,rt3,rt8,rt3,rt8,rt0,rt2,rt2,rt0,rt0,rt0,rt0,rt108,rt90,rt231,rt48,rt20,rt21] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt11,rt9,rt14,rt14,rt14,rt8,rt14,rt14,rt14,rt2,rt14,rt14,rt188,rt40,rt20,rt21],
quote90 11901 123366550277 4061973469 202924386 1260898 0 0 [rt0,rt0,rt1,rt18,rt2,rt505,rt0,rt49,rt2,rt2,rt55,rt0,rt1,rt1,rt1,rt2,rt0,rt1,rt0,rt108,rt90,rt231,rt0,rt20,rt21] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt14,rt14,rt14,rt2,rt14,rt14,rt14,rt0,rt14,rt14,rt188,rt40,rt20,rt21],
quote90 11901 124746126335 4120632867 229022078 1113479 0 0 [rt2,rt2,rt3,rt2,rt0,rt1,rt1,(173356984,1505859),rt2,rt3,rt2,rt2,rt3,rt2,rt0,rt3,rt4,rt1,rt4,(179588339,1454234),(65670166,4202610),rt0,(205827670,1244498),(135497280,1970904),(147359893,1793723)] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,(125536715,2135844),(125536715,2135844),(125536715,2135844),rt309,rt309,rt309,(210666068,1217167),rt309,rt309,rt309,(210666068,1217167),rt309,rt309,(134178063,1990776),(136043632,1962674),(135497280,1970904),(147359893,1793723)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt2,rt1,rt0,rt2,rt1,rt4,rt2,rt49,rt18,rt2,rt55,rt2,rt0,rt1,rt1,rt0,rt0,rt0,rt0,rt108,rt90,rt231,rt48,rt20,rt21] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt14,rt14,rt14,rt80,rt14,rt14,rt14,rt80,rt14,rt14,rt188,rt40,rt20,rt21],
quote90 11901 138121977320 3035194857 202924386 1260898 0 0 [rt1,rt0,rt2,rt0,rt0,rt3,rt0,(209435379,1224119),rt1,rt8,rt3,rt8,rt17,rt2,rt11,rt2,rt1,rt1,rt2,rt1,rt533,(284920259,870810),rt1,rt547,rt548] [rt136,rt136,rt136,rt136,rt136,rt136,rt136,rt136,rt8,rt8,rt11,rt17,rt17,rt17,rt8,rt17,rt17,rt17,rt8,rt17,rt17,(137568022,1939712),(139602049,1909073),rt547,rt548],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt2,rt1,rt0,rt4,rt4,rt4,rt4,rt49,rt1,rt3,rt55,rt1,rt2,rt18,rt0,rt0,rt2,rt2,rt2,rt108,rt90,rt1,rt1,rt20,rt21] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt14,rt14,rt14,rt80,rt14,rt14,rt14,rt80,rt14,rt14,rt188,rt40,rt20,rt21],
quote90 11901 133374691836 2703867833 245824695 1018565 0 0 [rt0,rt2,rt0,rt0,rt2,rt1,rt1,(186075632,1400487),rt11,rt8,rt0,rt0,rt0,rt11,rt0,rt42,rt4,rt0,rt0,rt1,(93063824,2927390),rt4,rt1,(137297900,1943781),(150406781,1758918)] [rt310,rt310,rt310,rt310,rt310,rt310,rt310,rt310,rt0,rt2,rt1,rt311,rt311,rt311,rt0,rt311,rt311,rt311,rt3,rt311,rt311,(136364876,1957835),(137298073,1943778),(137297900,1943781),(150406781,1758918)],
quote90 0 175030190754 0 250671290 991188 0 0 [rt4,rt0,rt4,rt0,rt1,rt4,rt2,rt1,rt4,rt3,rt2,rt1,rt3,rt0,rt0,rt2,rt0,rt3,rt1,rt1,(100781871,2694359),rt1,rt1,rt549,rt550] [rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt0,rt0,rt0,rt92,rt92,rt92,rt0,rt92,rt92,rt92,rt1,rt92,rt92,(146921992,1798810),(147855190,1788065),rt549,rt550],
quote90 11901 124605362961 4013353185 218971207 1170254 0 0 [rt3,rt3,rt3,rt11,rt2,rt0,rt0,rt204,rt2,rt0,rt3,rt3,rt3,rt2,rt17,rt1,rt17,rt3,rt3,rt2,(75194958,3653537),rt4,rt0,rt465,rt2] [rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt2,(156091692,1693979),(156091692,1693979),rt312,rt312,rt312,rt0,rt312,rt312,rt312,rt2,rt312,rt312,(134142388,1991313),rt464,rt465,rt2],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt1,rt0,rt0,rt1,rt2,rt4,rt0,rt49,rt4,rt3,rt55,rt18,rt1,rt4,rt18,rt4,rt1,rt2,rt2,rt108,rt90,rt231,rt48,rt20,rt21] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt14,rt14,rt14,rt0,rt14,rt14,rt14,rt80,rt14,rt14,rt188,rt40,rt20,rt21],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt3,rt3,rt3,rt1,rt4,rt4,rt4,rt49,rt4,(216490711,1184265),rt55,rt1,rt3,rt4,rt2,rt3,rt1,rt2,rt2,rt108,rt90,rt231,rt48,rt20,rt21] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt14,rt14,rt14,rt0,rt14,rt14,rt14,rt80,rt14,rt14,rt188,rt40,rt20,rt21]]
private theorem success : checkAll pk2_21_21_17_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22559363989222016,41139247712546336,39152674818346880,51823915387561536,34825329522351216,46970141716793136,48248966701027264,54485135741359552⟩,⟨22559363193921116,35563737337760744,34627225615102828,44623920450691680,31636177688436720,41307580620126688,41998179381376904,48661903004816088⟩,⟨20977281381552000,30254627985423828,29347535584177160,37435609015097632,27711068496176720,35656244320015960,33954633544514316,40690218625174920⟩,⟨15381491186370230,28097097875458212,29347527940228248,35554654061632332,26858133143806316,33808521368197456,33954625900565404,39123795846188656⟩,⟨13905459566193332,27188832868350892,27795738692230284,34231008561945900,25302344340905768,32874684479165176,32735322320735096,37869922845571080⟩,⟨2244018879445065,26260755007707612,26059453423712948,33350736222483804,21691235067905820,30644010952012500,31069437352957728,36746186716940480⟩,⟨2244016067730905,19747666097887632,19255040742207964,31325024492262160,16273659532031240,28706608028199148,26240558190114604,34137368498074016⟩,⟨1790083527662382,15545151553983288,19255034247502088,28427096491133016,15429663477584644,25721534645135944,26240551695408728,32241391230128468⟩,⟨17381613732,12583248167176836,15762042558761650,25850705958930576,12806665788596328,22336288436684988,22479078286242616,29959204443467680⟩,⟨16092605088,11039292180553088,15762041269753006,24612831860085256,12806664499587684,21167008295150128,22479076997233972,29041396264001968⟩,⟨15835258748,11039291923206748,15762041012406666,24612831602738916,12806664242241344,21167008037803788,22479076739887632,29041396006655628⟩,⟨14644277948,9456737167170466,9439774209063232,23344010781675524,10585483668529244,19968496022983616,20025243233314528,28100642752956340⟩,⟨8489719968,9456731012612486,8406208880860900,17862931403753418,9784908922690208,19467929922910724,18191109313831140,27874130314051656⟩]
private theorem credit : claim92 pk2_21_21_17_0 mn introIndices startCap (flat92 56507969259708000) qs92 = true := by decide +kernel
private theorem amount : price pk2_21_21_17_0 lg 56507969259708000 ≤ 102316014487931250 := by decide +kernel
theorem cert : Cert pk2_21_21_17_0 vx1 102316014487931250 := approve _ lg mn tickets _ success 56507969259708000 qs92 credit amount
theorem total : totalFee pk2_21_21_17_0 102316014487931250 ≤ 105722003789101929 := by decide +kernel
end pk2_21_21_17_0_v
namespace pk2_21_21_21_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,31591176663,12443721329,113640442],
![0,0,17160049818,0],
![0,232996801666,0,0],
![1772533305563,0,0,1635093948],
vx0,
vx0,
vx0,
![0,0,0,1095890801],
![0,0,118074974833,0],
vx0,
vx0,
vx0,
vx0,
![6444181813313,417101459260,0,0],
![7503233405622,77030212671,27971125033,0],
![28269059847857,675466823387,0,0],
![26838815956501,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1300051680457,108586642624,21102182165,556381394]
  | some i => match i.val with
    | 1 => ![720380383398,55813551861,13372966850,223247582]
    | 3 => ![1583343865580,70932431072,17830622790,158298242]
    | 4 => ![1304500024458,58484905128,13372966850,223247340]
    | 5 => ![1278710297148,108586642624,21102182165,556381394]
    | 7 => vx45
    | 9 => ![1328604353085,108586652184,23337287825,556381394]
    | 10 => vx45
    | 12 => ![3074029769281,131761395509,30791507884,372016952]
    | 13 => vx45
    | 15 => ![3100957308121,116478951940,24816781430,490869712]
    | 16 => ![5300376894144,170325343676,43666520476,254030514]
    | 17 => ![2064062342144,109512084300,21618886385,545053232]
    | 18 => ![1373295064144,108586642624,21102182165,556381394]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt3,rt1,rt1,rt0,rt0,rt298,rt4,rt206,rt3,rt2,rt299,rt18,rt1,rt0,rt1,rt2,rt1,rt3,rt2,rt551,rt552,(209120210,1225900),rt506,rt467,rt468] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt73,rt73,rt73,(243403689,1032241),rt73,rt73,rt73,rt3,rt73,rt73,(115739532,2324006),rt507,rt467,rt468],
quote90 11901 70931649322 6388425628 234613394 1081895 176540755 1479482 [rt4,rt1,rt2,rt0,rt1,rt1,rt2,rt553,rt2,rt2,rt554,rt11,rt1,rt8,rt8,rt1,rt1,rt1,rt3,rt0,rt555,rt1,rt1,rt556,rt557] [rt74,rt74,rt74,rt74,rt74,rt74,rt74,rt74,rt3,rt3,rt17,rt75,rt75,rt75,rt17,rt75,rt75,rt75,rt8,rt75,rt75,(118844327,2264376),(138002632,1933165),rt556,rt557],
quote90 11901 58484120499 6867334605 175960032 1484294 132405551 2017476 [rt1,rt2,rt1,rt0,(314358769,767340),rt1,rt4,rt206,rt1,(215285959,1191071),rt558,rt1,rt1,rt2,rt2,rt3,rt0,rt1,rt18,rt0,rt559,rt1,rt506,rt560,rt561] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt300,rt300,rt2,rt76,rt76,rt76,rt0,rt76,rt76,rt76,rt1,rt76,rt76,(115791138,2323015),rt507,rt560,rt561],
quote90 11901 108585844240 4798309674 171638965 1520093 0 0 [rt0,rt2,rt3,rt2,rt2,rt0,rt0,rt44,rt2,rt8,rt47,rt8,rt2,rt3,rt0,rt2,rt1,rt0,rt0,rt126,rt109,rt1,rt48,rt20,rt21] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt15,rt15,rt15,rt17,rt15,rt15,rt15,rt2,rt15,rt15,rt166,rt40,rt20,rt21],
quote90 11901 108585844240 4666334022 170456489 1529890 0 0 [rt1,rt1,rt4,rt4,rt1,rt52,rt4,rt44,rt3,rt58,rt47,rt0,(241701805,1041854),rt0,rt0,rt2,rt3,(219671965,1166295),rt0,rt126,rt109,rt469,rt48,rt20,rt21] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt15,rt15,rt15,rt2,rt15,rt15,rt15,rt1,rt15,rt15,rt166,rt40,rt20,rt21],
quote90 11901 108585844240 4767031115 178336142 1464608 0 0 [rt0,rt0,rt3,rt3,rt2,rt1,rt2,rt301,rt0,rt302,rt303,rt2,rt1,rt0,rt1,rt0,rt1,rt2,rt18,rt562,rt563,(209851808,1221767),(206204223,1242371),rt470,rt471] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt93,rt93,rt93,rt77,rt77,rt77,rt0,rt77,rt77,rt77,rt2,rt77,rt77,rt166,(136292517,1958925),rt470,rt471],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt1,rt1,rt1,rt1,rt0,rt52,rt0,rt44,rt0,rt58,rt47,rt0,rt2,rt1,rt1,rt2,rt0,rt2,rt1,rt126,rt109,rt469,rt1,rt20,rt21] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt15,rt15,rt15,rt405,rt15,rt15,rt15,rt1,rt15,rt15,rt166,rt40,rt20,rt21],
quote90 11901 131760541303 3314172102 250671290 991188 0 0 [rt2,rt0,rt3,rt2,rt0,rt2,rt3,(213829857,1199296),rt2,rt2,rt0,rt11,rt8,rt3,rt11,rt0,rt0,rt1,rt8,rt0,(88745386,3077005),rt1,rt0,(140106093,1901480),(150512940,1757706)] [rt313,rt313,rt313,rt313,rt313,rt313,rt313,rt313,rt8,rt3,rt8,rt314,rt314,rt314,rt8,rt314,rt314,rt314,rt3,rt314,rt314,(122030955,2203175),(141398147,1882017),(140106093,1901480),(150512940,1757706)],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt1,rt4,rt3,rt1,rt2,rt52,rt564,rt44,rt1,rt58,rt47,rt1,rt0,rt2,rt18,rt0,rt2,rt2,rt2,rt126,rt109,rt469,rt1,rt20,rt21] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt15,rt15,rt15,rt405,rt15,rt15,rt15,rt0,rt15,rt15,rt166,rt40,rt20,rt21],
quote90 11901 116478154162 3510902881 227676824 1121078 0 0 [rt2,rt0,rt1,rt0,rt0,rt0,rt1,(172338702,1514296),rt2,rt3,rt3,rt0,rt0,rt11,rt0,rt3,rt1,rt2,rt1,rt2,(89238456,3059922),(248816611,1001664),rt1,(137305695,1943663),(150567782,1757079)] [rt315,rt315,rt315,rt315,rt315,rt315,rt315,rt315,rt3,rt8,rt8,rt42,rt42,rt42,rt8,rt42,rt42,rt42,rt2,rt42,rt42,(117792296,2284581),(137305869,1943661),(137305695,1943663),(150567782,1757079)],
quote90 0 170324559313 0 250671290 991188 0 0 [rt4,rt0,rt4,rt2,rt4,rt1,rt1,rt4,rt3,rt2,rt1,rt4,rt0,rt0,rt4,rt2,rt1,rt2,rt2,rt4,(129512013,2061062),rt1,rt1,(146733901,1801643),(155047252,1705910)] [rt316,rt316,rt316,rt316,rt316,rt316,rt316,rt316,rt1,rt4,rt1,rt317,rt317,rt317,rt1,rt317,rt317,rt317,rt2,rt317,rt317,(131058344,2037769),(150216649,1761090),(146733901,1801643),(155047252,1705910)],
quote90 11901 109511247610 4630291170 198338333 1298893 0 0 [rt2,rt3,rt3,rt3,rt0,rt0,rt0,(150131094,1762067),rt1,(236433243,1071615),(145664235,1817756),rt0,rt11,rt0,rt3,rt3,rt8,rt3,rt2,rt0,(70251876,3920351),rt1,rt2,(135115356,1976657),(148455980,1781202)] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,(163762473,1606356),rt3,rt2,rt318,rt318,rt318,rt0,rt318,rt318,rt318,rt1,rt318,rt318,(115859984,2321693),(135115530,1976655),(135115356,1976657),(148455980,1781202)],
quote90 11901 108585844240 4939723887 184334905 1414909 0 0 [rt1,rt1,rt0,rt1,rt3,(214644427,1194695),rt0,rt44,rt3,(157307565,1680090),(96915669,2806467),rt0,rt1,rt0,rt1,rt0,rt4,rt3,rt2,(157527708,1677576),(57603243,4812872),(210834325,1216217),rt48,rt20,(147049122,1797273)] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,(108957080,2483140),(108957080,2483140),(108957080,2483140),rt319,rt319,rt319,rt2,rt319,rt319,rt319,rt1,rt319,rt319,rt166,rt40,rt20,(147049122,1797273)],
quote90 11901 108585844240 4939723887 174503578 1496360 0 0 [rt1,rt4,rt2,rt3,rt4,(203196570,1259361),rt1,rt44,rt2,(148917715,1775928),(91746764,2973020),rt4,rt3,rt1,rt4,rt1,rt0,rt1,rt3,(153860037,1719471),(56262084,4931224),(209224085,1225313),rt48,rt20,(146899950,1799142)] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,(103145958,2625807),(103145958,2625807),(103145958,2625807),rt320,rt320,rt320,(243778559,1030123),rt320,rt320,rt320,rt0,rt320,rt320,rt166,rt40,rt20,(146899950,1799142)]]
private theorem success : checkAll pk2_21_21_21_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨16788409048087470,35368292771411788,33381719877212328,46052960446427000,29054374581216672,41199186775658592,42478011759892728,48714180800225000⟩,⟨16788408098562674,29792782242402304,28856270519744388,38852965355333232,25865222593078280,35536625524768252,36227224286018464,42890947909457648⟩,⟨16788407826511638,26086072000610756,23576580438426352,31664653869346816,21940113350425900,29885289174265148,28183678398763504,34919263479424104⟩,⟨14141242961873094,23923822933125448,23576578853289676,29783704974693756,21940111765289224,28037572281258880,28183676813626828,33352846759250080⟩,⟨12757085660166470,23225065633709964,22528206611504656,28660862613507076,21383048120719180,27289396931051592,27135535836262380,32119607973413072⟩,⟨8623057165962095,23050177539294660,19106555158767020,27981387668059132,17441836737465214,26151783939702496,25761390141252316,31062697475005408⟩,⟨3418685648980856,14158171601010486,16111269453337324,26572469923783856,14014867693335570,24836455497472320,21673055526619888,28933200208339412⟩,⟨14271701200,11579687182014606,14281329005572716,24060799967732168,14014861253498318,22238258978786384,21673049086782636,27190082108322412⟩,⟨11743738580,11579684654051986,7911752275848376,17793579530374902,10369887286016224,19856973199803572,18465188711138664,25308341863716716⟩,⟨10248429052,10158864396740814,7911750780538848,16581083893405678,10369885790706696,18692912083170444,18465187215829136,24468689674839328⟩,⟨9762944648,10158863911256410,7911750295054444,16581083407921274,8952707214740461,18314348461356472,18465186730344732,24468689189354924⟩,⟨4075402984,8702518992663060,7911744607512780,15338271225178420,8952701527198797,16972289308390836,16864442059308592,23608041540906200⟩,⟨1900029956,8702516817290032,6635754132545319,15338269049805392,7669172246674508,16578488546554582,14304924479189870,23214240779069944⟩]
private theorem credit : claim92 pk2_21_21_21_0 mn introIndices startCap (flat92 50737016570243864) qs92 = true := by decide +kernel
private theorem amount : price pk2_21_21_21_0 lg 50737016570243864 ≤ 90949516814709723 := by decide +kernel
theorem cert : Cert pk2_21_21_21_0 vx1 90949516814709723 := approve _ lg mn tickets _ success 50737016570243864 qs92 credit amount
theorem total : totalFee pk2_21_21_21_0 90949516814709723 ≤ 94355506115880402 := by decide +kernel
end pk2_21_21_21_0_v
namespace pk2_21_21_4_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,28013688229,163630850938,119137619],
![0,236574290100,0,0],
![0,0,0,1629596771],
![1772533305563,0,0,0],
vx0,
vx0,
![0,0,0,789114131],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![10904696048192,516103657809,0,0],
![34150575926838,64934024821,24357573512,0],
![0,588560812688,0,0],
vx6] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx8
  | some i => match i.val with
    | 1 => ![720380383398,55813538277,13372967273,223247592]
    | 3 => ![1583343865582,70932431072,17830622525,149428136]
    | 4 => ![1304500024458,58484905128,13372967273,223247340]
    | 5 => vx8
    | 7 => vx8
    | 9 => ![1328604353087,108586729021,24158996268,556381394]
    | 10 => vx8
    | 12 => ![3184111902146,125941405824,28602048600,423931642]
    | 13 => vx8
    | 15 => ![3204151936845,116948344532,25013653988,477983762]
    | 16 => ![3534156604146,153460270290,38206282608,295423762]
    | 17 => ![2349646534957,117065934951,25062972788,477242082]
    | 18 => vx8
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt4,rt0,rt1,rt2,rt1,rt298,rt4,rt206,rt2,rt2,rt299,rt4,rt0,rt1,rt0,rt0,rt1,rt1,rt0,rt551,rt552,rt0,(216958280,1181624),rt565,rt566] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt73,rt73,rt73,rt0,rt73,rt73,rt73,rt2,rt73,rt73,(126680049,2113885),(143400488,1851855),rt565,rt566],
quote90 11901 70931649322 6388425628 234613394 1081895 176540755 1479482 [rt0,rt1,rt0,rt2,rt0,rt1,rt0,rt553,rt0,rt3,rt554,rt8,rt0,rt8,rt3,rt2,rt2,rt2,rt3,rt3,rt555,rt1,rt0,(145831012,1815244),(153897850,1719040)] [rt74,rt74,rt74,rt74,rt74,rt74,rt74,rt74,rt11,rt11,rt3,rt75,rt75,rt75,rt8,rt75,rt75,rt75,rt3,rt75,rt75,(129770407,2057170),(146453676,1805864),(145831012,1815244),(153897850,1719040)],
quote90 11901 58484120499 6867334605 175960032 1484294 132405551 2017476 [rt1,rt1,rt2,rt0,rt4,(245705662,1019237),rt4,rt206,rt1,(215285959,1191071),rt558,rt3,rt0,rt0,rt1,rt2,rt2,rt0,rt1,(182873296,1427018),rt559,rt4,(216958280,1181624),(143400333,1851858),(153329940,1725527)] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt300,rt300,rt3,rt76,rt76,rt76,rt3,rt76,rt76,rt76,rt2,rt76,rt76,(126717218,2113171),(143400488,1851855),(143400333,1851858),(153329940,1725527)],
quote90 11901 108585844240 4798309674 171638965 1520093 0 0 [rt2,rt0,rt1,rt1,rt1,rt2,rt0,rt44,rt3,rt58,rt47,rt3,rt2,rt8,rt2,rt2,rt1,rt0,rt2,rt2,rt109,(300868057,814757),rt0,rt27,rt23] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt15,rt15,rt15,rt8,rt15,rt15,rt15,rt17,rt15,rt15,rt406,rt56,rt27,rt23],
quote90 11901 108585844240 4666334022 171638965 1520093 0 0 [rt1,rt0,rt1,rt4,rt0,rt52,rt0,rt44,rt3,rt58,rt47,rt0,rt1,rt0,rt0,rt0,rt2,rt1,rt0,rt2,rt109,(300868057,814757),rt127,rt27,rt23] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt15,rt15,rt15,rt1,rt15,rt15,rt15,rt2,rt15,rt15,rt406,rt56,rt27,rt23],
quote90 11901 108585844240 4767031115 178336142 1464608 0 0 [rt3,rt0,rt0,rt1,rt0,(207659310,1234152),rt2,rt301,rt3,rt302,rt303,rt0,rt3,rt0,rt2,rt1,rt1,rt1,rt4,rt562,rt563,rt1,(219841800,1165336),rt567,rt568] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt93,rt93,rt93,rt77,rt77,rt77,rt0,rt77,rt77,rt77,rt0,rt77,rt77,rt406,(145306376,1823146),rt567,rt568],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt0,rt1,rt1,rt3,rt2,rt52,rt2,rt44,rt0,rt58,rt47,rt0,rt0,rt2,rt18,rt0,rt2,rt3,rt0,rt126,rt109,rt0,rt127,rt27,rt23] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt15,rt15,rt15,rt405,rt15,rt15,rt15,rt2,rt15,rt15,rt406,rt56,rt27,rt23],
quote90 11901 125940619226 3569401555 250671290 991188 0 0 [rt1,rt3,rt2,rt2,rt0,rt1,rt1,(198625277,1296516),rt2,rt17,rt0,rt8,rt8,rt3,rt3,rt2,rt2,rt0,rt2,rt1,(90761096,3007169),rt4,rt1,(148349408,1782420),(155987100,1695174)] [rt321,rt321,rt321,rt321,rt321,rt321,rt321,rt321,rt11,rt11,rt11,rt322,rt322,rt322,rt3,rt322,rt322,rt322,rt3,rt322,rt322,(131666293,2028612),(148349562,1782418),(148349408,1782420),(155987100,1695174)],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt1,rt4,rt0,rt4,rt0,rt52,rt4,rt44,rt2,rt3,rt47,rt1,rt0,rt2,rt1,rt2,rt0,rt2,rt0,rt126,rt109,rt4,rt127,rt27,rt23] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt15,rt15,rt15,rt1,rt15,rt15,rt15,rt0,rt15,rt15,rt406,rt56,rt27,rt23],
quote90 11901 116947553040 3488482823 229482992 1110875 0 0 [rt3,rt1,rt2,rt2,rt1,rt0,rt1,(173705870,1502969),rt8,rt8,rt1,rt2,rt2,rt11,rt0,rt8,rt0,rt4,rt1,rt1,(91128052,2994456),(307238532,792366),rt1,(145891603,1814331),rt23] [rt323,rt323,rt323,rt323,rt323,rt323,rt323,rt323,rt17,rt2,rt11,rt324,rt324,rt324,rt3,rt324,rt324,rt324,rt42,rt324,rt324,(129208488,2065634),(145891758,1814328),(145891603,1814331),rt23],
quote90 0 153459481266 0 202924386 1260898 0 0 [rt1,rt1,rt4,rt0,rt4,rt4,rt1,rt4,rt1,rt0,(249411178,998306),rt1,rt0,rt0,rt4,rt2,rt0,rt1,rt0,rt1,rt533,rt0,rt1,(149926949,1764399),(156700022,1687030)] [rt325,rt325,rt325,rt325,rt325,rt325,rt325,rt325,rt1,rt4,rt4,rt17,rt17,rt17,rt4,rt17,rt17,rt17,rt0,rt17,rt17,(138244535,1929521),(154927805,1707274),(149926949,1764399),(156700022,1687030)],
quote90 11901 117065142527 4321542721 229935456 1108319 0 0 [rt8,rt3,rt8,rt8,rt0,rt0,rt4,(174048361,1500132),rt0,rt2,rt8,rt2,rt3,rt2,rt2,rt0,rt3,rt8,rt17,rt0,(75481209,3639954),rt4,(220778563,1160044),(145925383,1813822),rt23] [rt326,rt326,rt326,rt326,rt326,rt326,rt326,rt326,rt0,rt0,rt0,rt327,rt327,rt327,rt0,rt327,rt327,rt327,rt0,rt327,rt327,(129242268,2065126),(145925538,1813820),(145925383,1813822),rt23],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt0,rt0,rt0,rt4,rt1,rt52,rt3,rt44,rt2,rt58,rt47,rt2,rt0,rt0,rt1,rt3,rt2,rt3,rt0,rt126,rt109,rt4,rt1,rt27,rt23] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt15,rt15,rt15,rt0,rt15,rt15,rt15,rt0,rt15,rt15,rt406,rt56,rt27,rt23],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt2,rt2,rt1,rt1,rt4,rt52,rt1,rt44,rt1,rt58,rt47,rt18,rt0,rt0,rt4,rt3,rt0,rt0,rt2,rt126,rt109,rt4,rt127,rt27,rt23] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt15,rt15,rt15,rt0,rt15,rt15,rt15,rt0,rt15,rt15,rt406,rt56,rt27,rt23]]
private theorem success : checkAll pk2_21_21_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨19634241288256740,38214125011581056,36227552117381600,48898792686596272,31900206821385940,44045019015827856,45323844000061992,51560013040394280⟩,⟨19634240405714140,32638614549553776,31702102826895852,41698797662484704,28711054900229752,38382457831919712,39073056593169920,45736780216609112⟩,⟨19634240020600284,28931904194699408,26422412632515000,34510486063435472,24785945544514552,32731121368353820,31029510592852152,37765095673512752⟩,⟨16987069333940702,26769649305193060,26422405225357288,32629531346761372,24785938137356840,30883398653326512,31029503185694440,36198673131317688⟩,⟨15602906463027482,26070886436570964,25374027414365660,31506683416368076,24228868923580188,30135217733912612,29981356639123388,34965428776274072⟩,⟨11297642062032492,25859849462730140,21952375682179456,30827208191471564,20340345146213640,29008727109261708,28607210664664740,33908517998417864⟩,⟨7559361813730227,17676938978628932,18908163357979188,29407960121958596,16122990930199740,27682273867069068,24518873896216612,31779018577936160⟩,⟨3253300933405526,15247773910946628,18165236129000212,26887026712305868,15775014538286308,24906964989333212,24518870711948216,30035903733488012⟩,⟨13681492580,12154662085691554,15182846194418602,24559173256571348,9883800277395068,21671171542585800,21311009968804208,28154163121382260⟩,⟨12988681844,10663293490525116,15182845501607866,23408702985582360,9883799584584332,20224867627052272,21311009275993472,27314511735003664⟩,⟨12729695588,10663293231538860,15182845242621610,23408702726596104,9883799325598076,20224867368066016,21311009017007216,27314511476017408⟩,⟨9808169884,9134638210098562,7967823583600501,22229468487437696,9390633789569776,18742403643249456,17358447565000392,26453866593584648⟩,⟨9702153328,9134638104082006,7967823477583945,17102451879512626,8943461113010368,18284890897559048,16911274888440984,26252704672989664⟩]
private theorem credit : claim92 pk2_21_21_4_0 mn introIndices startCap (flat92 53582846613416160) qs92 = true := by decide +kernel
private theorem amount : price pk2_21_21_4_0 lg 53582846613416160 ≤ 96279424325774169 := by decide +kernel
theorem cert : Cert pk2_21_21_4_0 vx1 96279424325774169 := approve _ lg mn tickets _ success 53582846613416160 qs92 credit amount
theorem total : totalFee pk2_21_21_4_0 96279424325774169 ≤ 99685413626944848 := by decide +kernel
end pk2_21_21_4_0_v
namespace pk2_21_5_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,21276477932,8560567265,90849267],
![0,0,10686926143,82405651],
vx0,
![1449242105464,211505646200,0,1421739858],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,5791127707,0],
![0,0,176474972719,0],
![0,671144624496,0,0],
![17230932802985,0,0,422376765],
![7558056903,530259725018,0,0],
![29892586466862,0,0,62365592],
vx31] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx46
  | some i => match i.val with
    | 1 => ![720380425971,55813570472,13372966614,223247597]
    | 3 => ![1583343858971,70932431072,17830622465,180402205]
    | 4 => ![1304500048971,58484905128,13372966602,223247253]
    | 5 => vx46
    | 7 => vx47
    | 9 => ![2166127352805,123367367146,24925269334,506271906]
    | 10 => vx46
    | 12 => ![3803012841805,138611166130,30369609229,423867522]
    | 13 => vx47
    | 15 => ![3633149427805,130565285306,26894400278,460573382]
    | 16 => ![4054657706805,171223725158,42208289520,383439890]
    | 17 => ![2953311374096,132822135528,27869187446,450277462]
    | 18 => vx47
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt0,rt2,rt0,(274343249,907986),rt4,rt204,rt4,rt2,rt403,rt1,rt3,rt4,rt3,rt0,rt3,rt2,rt0,rt536,rt537,rt1,(233555833,1087869),(150438543,1758555),(156607450,1688088)] [rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt69,rt69,rt69,rt0,rt69,rt69,rt69,rt504,rt69,rt69,(154178018,1715839),(154370772,1713637),(150438543,1758555),(156607450,1688088)],
quote90 11901 70931649322 6388425628 234613394 1081895 176540755 1479482 [rt1,rt1,rt1,rt1,rt0,rt1,rt1,(196704975,1312425),rt0,rt8,(198761837,1295384),rt8,rt0,rt8,rt2,rt2,rt0,rt1,rt17,rt538,rt539,rt0,(238175166,1061775),(153007574,1729209),(158365013,1668011)] [rt70,rt70,rt70,rt70,rt70,rt70,rt70,rt70,rt8,rt3,rt8,rt71,rt71,rt71,rt3,rt71,rt71,rt71,rt8,rt71,rt71,(157423961,1678761),(157423961,1678761),(153007574,1729209),(158365013,1668011)],
quote90 11901 58484120499 6867334605 175960032 1484294 132405551 2017476 [rt0,rt1,rt1,rt2,rt4,rt4,rt4,rt204,rt2,rt2,(179083381,1458417),rt1,rt0,rt1,rt3,rt0,rt1,rt4,rt4,rt540,rt541,rt18,rt1,(152177460,1738692),(157797103,1674498)] [rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt205,rt205,rt205,rt72,rt72,rt72,rt1,rt72,rt72,rt72,rt404,rt72,rt72,(154370772,1713637),(154370772,1713637),(152177460,1738692),(157797103,1674498)],
quote90 11901 123366550277 4211176221 202924386 1260898 0 0 [rt1,rt0,rt4,rt2,rt0,rt3,rt3,rt49,rt11,rt3,rt55,rt8,rt0,rt3,rt2,rt4,rt1,rt0,rt0,rt108,rt90,rt4,rt0,rt39,rt38] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt17,rt9,rt17,rt14,rt14,rt14,rt17,rt14,rt14,rt14,rt3,rt14,rt14,rt189,rt189,rt39,rt38],
quote90 11901 123366550277 4061973469 211850218 1210478 0 0 [rt2,rt0,rt1,rt1,rt0,rt4,rt0,rt49,rt1,rt1,rt55,rt2,rt1,rt1,rt0,rt1,rt1,rt542,rt0,rt108,rt90,rt18,(232751494,1092412),rt39,rt38] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt14,rt14,rt14,rt80,rt14,rt14,rt14,rt80,rt14,rt14,rt189,rt189,rt39,rt38],
quote90 11901 123366550277 4175814796 228672124 1115456 0 0 [rt0,rt1,rt2,rt0,rt0,rt1,rt1,(173092089,1508054),rt2,rt1,rt2,rt1,rt1,rt1,rt0,rt1,rt4,rt1,rt4,(181040025,1442207),(66201005,4169559),rt4,(234651585,1081679),(151071556,1751324),(157040516,1683141)] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt259,rt259,rt259,rt91,rt91,rt91,(212368968,1207548),rt91,rt91,rt91,(212368968,1207548),rt91,rt91,rt189,(155095019,1705364),(151071556,1751324),(157040516,1683141)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt1,rt0,rt2,rt0,rt4,rt1,rt49,rt4,rt2,rt55,rt0,rt2,rt4,rt4,rt0,rt0,rt0,rt2,rt108,rt90,rt1,rt1,rt39,rt38] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt14,rt14,rt14,rt80,rt14,rt14,rt14,rt80,rt14,rt14,rt189,rt189,rt39,rt38],
quote90 11901 138610266954 3013781186 250671290 991188 0 0 [rt0,rt1,rt2,rt0,rt0,rt3,rt3,(210900004,1215846),rt0,rt2,rt0,rt11,rt17,rt17,rt11,rt0,rt0,rt1,rt3,rt4,(96174003,2827973),rt1,(240293388,1049810),(155944544,1695660),(160374295,1645059)] [rt328,rt328,rt328,rt328,rt328,rt328,rt328,rt328,rt3,rt8,rt17,rt329,rt329,rt329,rt11,rt329,rt329,rt329,rt8,rt329,rt329,(158009097,1672077),(158824019,1662768),(155944544,1695660),(160374295,1645059)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt2,rt4,rt2,rt4,rt0,rt1,rt4,rt49,rt0,rt1,rt3,rt0,rt1,rt4,rt1,rt1,rt1,rt0,rt1,rt108,rt90,rt4,(232751494,1092412),rt39,rt38] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt14,rt14,rt14,rt80,rt14,rt14,rt14,rt80,rt14,rt14,rt189,rt189,rt39,rt38],
quote90 11901 130564462606 2838093763 246737543 1013408 0 0 [rt2,rt8,rt2,rt2,rt0,rt0,rt1,(186766607,1394763),rt3,rt11,rt1,rt0,rt0,rt3,rt2,rt8,rt1,rt0,rt1,rt0,(93063635,2927396),rt4,(236692135,1070152),(155438862,1701437),(160028341,1649011)] [rt330,rt330,rt330,rt330,rt330,rt330,rt330,rt330,rt0,rt0,rt0,rt331,rt331,rt331,rt2,rt331,rt331,rt331,rt0,rt331,rt331,(155808145,1697218),(156443739,1689958),(155438862,1701437),(160028341,1649011)],
quote90 0 171222939503 0 250671290 991188 0 0 [rt1,rt1,rt4,rt0,rt18,rt1,rt0,rt4,rt4,rt0,rt1,rt4,rt2,rt0,rt0,rt2,rt0,rt0,rt3,rt4,(100781871,2694359),rt18,rt1,(156693688,1687103),(160886810,1639204)] [rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt2,rt0,rt1,rt92,rt92,rt92,rt2,rt92,rt92,rt92,(323302372,735905),rt92,rt92,(166930381,1570168),(166932704,1570142),(156693688,1687103),(160886810,1639204)],
quote90 11901 132821291087 3677545619 250671290 991188 0 0 [rt2,rt8,rt3,rt17,rt2,rt0,rt1,(193535966,1338680),rt3,rt0,rt8,rt1,rt8,rt4,rt8,rt2,rt3,rt2,rt2,rt0,(80615129,3397757),rt1,(237702277,1064446),(153414993,1724555),(158643742,1664827)] [rt332,rt332,rt332,rt332,rt332,rt332,rt332,rt332,rt0,rt0,rt2,rt333,rt333,rt333,rt0,rt333,rt333,rt333,rt1,rt333,rt333,(156425507,1690166),(157111401,1682331),(153414993,1724555),(158643742,1664827)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt3,rt0,rt4,rt2,rt1,rt2,rt49,rt18,rt1,rt55,rt1,rt0,rt4,rt4,rt1,rt0,rt1,rt2,rt108,rt90,rt1,(232751494,1092412),rt39,rt38] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt14,rt14,rt14,rt80,rt14,rt14,rt14,rt80,rt14,rt14,rt189,rt189,rt39,rt38],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt0,rt3,rt0,rt18,rt505,rt1,rt49,rt4,rt1,rt3,rt4,rt1,rt1,rt2,rt0,rt2,rt0,rt0,rt108,rt90,rt4,rt1,rt39,rt38] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt14,rt14,rt14,rt80,rt14,rt14,rt14,rt80,rt14,rt14,rt189,rt189,rt39,rt38]]
private theorem success : checkAll pk2_21_5_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨25980857545378024,44560741268702336,42574168374502872,55245408943717544,38246823078507216,50391635272949128,51670460257183272,57906629297515552⟩,⟨25980856710397320,38985230854236944,38048719131579024,48045413967167880,35057671204912924,44729074136602888,45419672897853096,52083396521292280⟩,⟨24398774929239536,33676121533111364,32769029131864700,40857102562785176,31132562043864252,39077737867703496,37376127092201872,44111712172862448⟩,⟨18802989514397872,31518596203485860,32769026268255900,38976152389659984,30279631471833984,37230019696225104,37376124228593072,42545294174216304⟩,⟨17326962466964256,30610335769121832,31217241593001208,37652511462716832,28723847241676708,36296187379936096,36156825221506040,41291425746342016⟩,⟨11619928973536780,29961978892312276,27058538378529392,36772239066343896,25144010980189744,33979445783335780,34490940196817800,40167689560800560⟩,⟨9441032716455424,21693308822632456,22647502929128116,34826446254360044,19695160996773520,32128109492941428,29662059654856884,37558869962816296⟩,⟨5327738695076350,18751610250460764,22647493025805456,31902354387170516,18851161533710080,29143032701261436,29662049751534224,35662889286253956⟩,⟨9944064588,13106432232489528,19183541549883704,29272204950052636,12048982028012942,25155404316437884,25900577277364672,33380703434589736⟩,⟨8012116812,11498280326501882,19183539617935928,28034330208268184,12048980096065166,23547252410450236,25900575345416896,32462894612184900⟩,⟨7754771988,11498280069157058,19183539360591104,28034329950923360,12048979838720342,23547252153105412,25900575088072072,32462894354840076⟩,⟨3950095820,9849922541090024,9970502103582270,26765506516164596,11811362632849770,21898894625038380,21781860786336224,31522138487445416⟩,⟨3848585924,9849922439580128,9970502002072374,19820420593066576,11248916879780162,21325133948102368,21219415033266612,31295632101588812⟩]
private theorem credit : claim92 pk2_21_5_0_0 mn introIndices startCap (flat92 59929469137381904) qs92 = true := by decide +kernel
private theorem amount : price pk2_21_5_0_0 lg 59929469137381904 ≤ 110526907922578000 := by decide +kernel
theorem cert : Cert pk2_21_5_0_0 vx1 110526907922578000 := approve _ lg mn tickets _ success 59929469137381904 qs92 credit amount
theorem total : totalFee pk2_21_5_0_0 110526907922578000 ≤ 113932897223748679 := by decide +kernel
end pk2_21_5_0_0_v
namespace pk2_21_5_4_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,31837782757,11498901463,96447925],
![0,232750195572,165395535610,0],
vx0,
![1772533305563,0,0,1652286465],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,0,575061096],
![0,593011229714,0,0],
![15081979710363,0,0,0],
![32337060030948,53582518071,21367873058,0],
![0,523004747533,0,0],
vx31] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx36
  | some i => match i.val with
    | 1 => ![720380390443,55813538277,13372967326,223248567]
    | 3 => ![1583343865581,70932431072,17830622524,154703027]
    | 4 => ![1304500024458,58484905128,13372967326,223247340]
    | 5 => ![1278710297148,108586638138,21102181910,556381405]
    | 7 => ![1278710302177,108586638138,21102181910,556381394]
    | 9 => ![1328604353086,108586740775,23337287881,556381394]
    | 10 => vx36
    | 12 => ![3100957308121,126873790794,28955856239,432860517]
    | 13 => vx36
    | 15 => ![3204159952837,116907279815,24935767421,493416937]
    | 16 => ![3363182057145,165650563553,42208285741,262267730]
    | 17 => ![2434913169145,114426791463,23956061419,510631797]
    | 18 => vx36
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt1,rt0,rt0,rt1,rt298,(301075995,814026),rt206,rt0,rt466,rt299,rt4,rt1,rt1,rt4,rt3,rt1,rt1,rt2,rt551,rt552,rt1,(227604793,1121485),(150298888,1760151),(156511907,1689179)] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt73,rt73,rt73,(243403689,1032241),rt73,rt73,rt73,rt0,rt73,rt73,(135738301,1967274),(150437380,1758569),(150298888,1760151),(156511907,1689179)],
quote90 11901 70931649322 6388425628 202924386 1260898 176540755 1479482 [rt1,rt0,rt0,rt1,rt1,rt0,rt2,rt553,rt0,rt11,rt554,rt2,rt1,rt8,rt2,rt0,rt0,rt1,rt3,rt0,rt555,rt0,rt1,(152867920,1730804),(158269470,1669102)] [rt74,rt74,rt74,rt74,rt74,rt74,rt74,rt74,rt11,rt2,rt2,rt75,rt75,rt75,rt17,rt75,rt75,rt75,rt17,rt75,rt75,(138855039,1920325),(153490568,1723692),(152867920,1730804),(158269470,1669102)],
quote90 11901 58484120499 6867334605 170456489 1529890 132405551 2017476 [rt0,rt0,rt0,rt2,rt0,rt1,(301075995,814026),rt206,rt1,(215285959,1191071),rt558,rt2,rt1,rt2,rt2,rt3,rt0,rt3,rt18,(182873296,1427018),rt559,rt1,(227604793,1121485),(150437241,1758570),(157701560,1675590)] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt300,rt300,rt2,rt76,rt76,rt76,rt0,rt76,rt76,rt76,rt1,rt76,rt76,(135801850,1966316),(150437380,1758569),(150437241,1758570),(157701560,1675590)],
quote90 11901 108585844240 4798309674 171638965 1520093 0 0 [rt0,rt0,rt1,rt0,rt1,rt0,rt2,rt44,rt2,rt3,rt47,rt8,rt0,rt3,rt0,rt0,rt0,rt1,rt2,rt2,rt109,rt4,rt3,rt39,rt38] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt42,rt17,rt7,rt15,rt15,rt15,rt3,rt15,rt15,rt15,rt3,rt15,rt15,rt407,rt128,rt39,rt38],
quote90 11901 108585844240 4666334022 171638965 1520093 0 0 [rt0,rt0,rt0,rt1,rt1,rt52,rt2,rt44,rt0,rt58,rt47,rt0,rt1,rt0,rt3,rt0,rt2,(219671965,1166295),rt3,rt2,rt109,rt4,rt1,rt39,rt38] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt15,rt15,rt15,rt3,rt15,rt15,rt15,rt2,rt15,rt15,rt407,rt128,rt39,rt38],
quote90 11901 108585844240 4767031115 178336142 1464608 0 0 [rt0,rt1,rt1,rt2,rt2,rt1,rt0,rt301,rt1,rt302,rt303,rt1,rt0,rt2,rt1,rt0,rt4,rt2,rt1,rt562,rt563,rt1,rt1,(150397955,1759019),(156579682,1688405)] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt93,rt93,rt93,rt77,rt77,rt77,rt0,rt77,rt77,rt77,rt2,rt77,rt77,rt407,(151780454,1743227),(150397955,1759019),(156579682,1688405)],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt1,rt0,rt2,rt2,rt1,rt52,rt0,rt44,rt0,rt3,rt47,rt1,rt1,rt2,rt4,rt1,rt1,rt1,rt1,rt126,rt109,rt1,rt1,rt39,rt38] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt15,rt15,rt15,rt405,rt15,rt15,rt15,rt0,rt15,rt15,rt407,rt128,rt39,rt38],
quote90 11901 126873007043 3528512205 202924386 1260898 0 0 [rt0,rt1,rt2,rt0,rt2,rt0,rt2,(201082274,1276160),rt1,rt2,rt2,rt42,rt11,rt2,rt42,rt1,rt2,rt2,rt8,rt0,(89238456,3059922),rt4,(235459153,1077117),(155628650,1699269),(160189362,1647171)] [rt334,rt334,rt334,rt334,rt334,rt334,rt334,rt334,rt3,(106374023,2544747),rt3,rt42,rt42,rt42,rt3,rt42,rt42,rt42,rt3,rt42,rt42,(140993259,1888116),(155628788,1699267),(155628650,1699269),(160189362,1647171)],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt2,rt18,rt0,rt18,rt2,rt52,rt4,rt44,rt0,rt58,rt47,rt4,rt3,rt0,rt1,rt0,rt0,rt1,rt0,rt126,rt109,rt4,rt1,rt39,rt38] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt15,rt15,rt15,rt405,rt15,rt15,rt15,rt0,rt15,rt15,rt407,rt128,rt39,rt38],
quote90 11901 116906430144 3490446990 170456489 1529890 0 0 [rt8,rt1,rt1,rt0,rt1,rt1,rt0,(173164990,1507450),rt3,rt8,rt0,rt1,rt2,rt11,rt2,rt11,rt0,rt2,rt1,rt1,(91128199,2994451),rt4,(231293257,1100649),(152875164,1730722),(160399551,1644770)] [rt335,rt335,rt335,rt335,rt335,rt335,rt335,rt335,rt2,rt3,rt3,rt336,rt336,rt336,rt8,rt336,rt336,rt336,rt11,rt336,rt336,(138239773,1929593),(152875303,1730720),(152875164,1730722),(160399551,1644770)],
quote90 0 165649771546 0 327800896 720094 0 0 [rt4,rt1,rt4,rt3,rt4,rt4,rt3,rt1,rt0,rt0,rt0,rt4,rt0,rt1,rt1,rt2,rt2,rt0,rt2,rt1,(94040050,2893568),rt4,(249192240,999542),(156454868,1689831),(160723425,1641071)] [rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt4,rt4,rt4,rt137,rt137,rt137,rt1,rt137,rt137,rt137,rt2,rt137,rt137,(150070265,1762762),(164705795,1595580),(156454868,1689831),(160723425,1641071)],
quote90 11901 114425954791 4429413578 219780308 1165683 0 0 [rt2,rt8,rt3,rt2,rt0,rt2,rt1,(166361478,1576667),rt1,rt0,rt3,rt0,rt17,rt1,rt11,rt3,rt2,rt8,rt3,rt2,(77042522,3565871),(327118000,722494),rt0,(152204133,1738387),(158832857,1662667)] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt0,(193185733,1341581),(193185733,1341581),rt337,rt337,rt337,rt2,rt337,rt337,rt337,rt2,rt337,rt337,(137457005,1941384),(152204271,1738385),(152204133,1738387),(158832857,1662667)],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt1,rt2,rt1,rt1,rt0,rt52,rt2,rt44,rt1,rt58,rt47,rt2,rt2,rt1,rt4,rt0,rt3,rt1,rt0,rt126,rt109,(322469988,738831),rt260,rt39,rt38] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt15,rt15,rt15,rt2,rt15,rt15,rt15,rt2,rt15,rt15,rt407,rt128,rt39,rt38],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt3,rt2,rt0,rt0,rt4,rt52,rt4,rt44,rt3,rt58,rt47,rt4,rt1,rt0,rt4,rt0,rt1,rt0,rt0,rt126,rt109,rt4,rt260,rt39,rt38] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt15,rt15,rt15,rt1,rt15,rt15,rt15,rt0,rt15,rt15,rt407,rt128,rt39,rt38]]
private theorem success : checkAll pk2_21_5_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨19634218980156312,38214102703480640,36227529809281176,48898770378495848,31900184513285520,44044996707727440,45323821691961568,51559990732293856⟩,⟨19634218097871420,32638592241711052,31702080519053132,41698775354641984,28711032592387028,38382435524077008,39073034285327200,45736757908766400⟩,⟨19634217698591296,28931881872690416,26422390310506008,34510463741426480,24785923222505560,32731099046344832,31029488270843160,37765073351503760⟩,⟨16987053187685198,26769633158937556,26422389079101784,32629515200505868,24785921991101336,30883382507071012,31029487039438936,36198656985062184⟩,⟨15602896276272986,26070876249816468,25374017227611164,31506673229613580,24228858736825692,30135207547158124,29981346452368892,34965418589519584⟩,⟨7154728625545193,25895987833914604,24152626464233672,30827197962678728,19922565896059900,28997594234321984,28607200435871932,33908507769625008⟩,⟨7154728205330309,17372510308669768,19217499287429152,29418280362816952,16122982999636094,27682265936505320,24518865965652912,31779010647372416⟩,⟨3424538036505017,14919288925205148,18122419705722272,26969140811238164,15775008820283812,24906959271330756,24518864993945784,30035898015485544⟩,⟨9868593348,12154658272792322,15182842381519376,24559169443672116,10034810431761334,21621240662957976,21311006155904992,28154159308483024⟩,⟨7375976004,10663287877819276,15182839888902032,23408697372876520,10034807939143990,20199590289212208,21311003663287648,27314506122297824⟩,⟨7177332872,10663287679176144,15182839690258900,23408697174233388,10034807740500858,20199590090569076,21311003464644516,27314505923654692⟩,⟨1779927524,9134630181856202,7967815555358141,22229460459195336,9390625761327416,18742395615007096,17358439536758032,26453858565342288⟩,⟨1679840080,9134630081768758,7967815455270697,17102443857199378,8943453090697120,18284882875245800,16911266866127736,26252696650676416⟩]
private theorem credit : claim92 pk2_21_5_4_0 mn introIndices startCap (flat92 53582829608378272) qs92 = true := by decide +kernel
private theorem amount : price pk2_21_5_4_0 lg 53582829608378272 ≤ 98104231437771560 := by decide +kernel
theorem cert : Cert pk2_21_5_4_0 vx1 98104231437771560 := approve _ lg mn tickets _ success 53582829608378272 qs92 credit amount
theorem total : totalFee pk2_21_5_4_0 98104231437771560 ≤ 101510220738942239 := by decide +kernel
end pk2_21_5_4_0_v
namespace pk2_24_16_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,127841390278,16030087492,40573],
![0,0,0,858181633],
vx0,
![737358725137,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,111660000994,0],
![7489289272633,552827125146,0,2440863784],
![36392978937528,130575609114,54039964812,0],
![0,622942349108,0,0],
vx6] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx9
  | some i => match i.val with
    | 1 => ![720380539610,55813550442,13372966810,223247332]
    | 3 => ![1415434738610,71288369804,21085192134,156030052]
    | 4 => ![1985985669817,77440750918,26945775902,131559014]
    | 5 => vx9
    | 7 => vx9
    | 9 => ![3936198503399,156791859410,35675498138,370407970]
    | 10 => vx9
    | 12 => ![4569579741479,170343666102,38481732900,314894850]
    | 13 => vx9
    | 15 => ![4119902045441,162268875622,33862736052,374080418]
    | 16 => ![5380035077782,187122868482,46806562380,262227170]
    | 17 => ![4013826896441,160364048654,32773153340,363449746]
    | 18 => vx9
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt0,rt1,rt2,rt0,rt4,rt2,rt247,rt0,rt0,rt4,rt3,rt0,rt2,rt0,rt0,rt0,rt1,rt0,(123955855,2166205),(81674941,3354520),rt4,rt1,rt569,rt570] [rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt167,rt167,rt167,rt571,rt167,rt167,rt167,rt571,rt167,(101364238,2677472),(107381351,2520721),(144482028,1835564),rt569,rt570],
quote90 11901 71287583380 6374731342 202924386 1260898 177708649 1469807 [rt0,rt0,rt0,rt2,rt0,rt0,rt0,(256430809,970944),rt0,rt8,rt0,rt17,rt0,rt11,rt2,rt0,rt0,rt1,rt2,(145085238,1826477),(94402073,2881025),rt1,rt3,(145984799,1812927),(154003062,1717838)] [rt121,rt121,rt121,rt121,rt121,rt121,rt121,rt121,rt121,rt121,rt121,rt138,rt138,rt138,rt0,rt138,rt138,rt138,rt0,rt138,rt138,(112750700,2392661),(149764374,1766256),(145984799,1812927),(154003062,1717838)],
quote90 11901 77439915889 6138025140 250671290 991188 197895741 1302560 [rt0,rt1,rt0,rt3,rt4,rt4,rt1,(297129306,827898),rt2,rt2,rt2,rt2,rt1,rt2,rt0,rt1,rt2,rt1,rt18,(161141632,1636294),(104849432,2581108),rt4,rt1,(147683323,1790028),(155165080,1704564)] [rt110,rt110,rt110,rt110,rt110,rt110,rt110,rt110,rt110,rt110,rt110,rt139,rt139,rt139,rt572,rt139,rt139,rt139,rt572,rt139,rt139,(115740843,2323981),(153778473,1720403),(147683323,1790028),(155165080,1704564)],
quote90 11901 150900926971 3117429168 250671290 991188 0 0 [rt1,rt2,rt0,rt0,rt3,rt2,rt1,rt41,rt11,rt8,rt2,rt11,rt0,rt3,rt1,rt0,rt1,rt1,rt2,rt207,rt208,rt0,rt1,rt27,rt23] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt31,rt94,rt31,rt31,rt31,rt94,rt31,rt31,rt123,rt56,rt27,rt23],
quote90 11901 150900926971 2936134752 202924386 1260898 0 0 [rt2,rt0,rt0,rt1,rt3,rt472,rt1,rt41,rt1,rt3,rt61,rt1,rt18,rt0,rt2,rt2,rt0,rt1,rt0,rt207,rt208,rt0,rt127,rt27,rt23] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt31,rt94,rt31,rt31,rt31,rt94,rt31,rt31,rt123,rt56,rt27,rt23],
quote90 11901 156791053432 2838861632 327298078 721861 0 0 [rt1,rt2,rt1,rt2,rt2,rt4,rt0,(247746456,1007709),rt4,rt0,rt4,rt2,rt1,rt4,rt0,rt1,rt4,rt1,rt4,(141659083,1878087),(85577477,3195310),rt1,(225290640,1134557),(144550103,1834538),(153021536,1729050)] [rt111,rt111,rt111,rt111,rt111,rt111,rt111,rt111,rt111,rt111,rt111,rt140,rt140,rt140,rt573,rt140,rt140,rt140,rt573,rt140,rt140,(108506711,2493881),(148907835,1776041),(144550103,1834538),(153021536,1729050)],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt0,rt2,rt1,rt2,rt0,rt4,rt1,rt41,rt0,rt2,rt1,rt2,rt4,rt1,rt0,rt1,rt2,(304121480,803322),rt1,rt207,rt208,rt4,rt127,rt27,rt23] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt31,rt94,rt31,rt31,rt31,rt94,rt31,rt31,rt123,rt56,rt27,rt23],
quote90 11901 170342881004 1622165010 250671290 991188 0 0 [rt1,rt0,rt3,rt0,rt1,rt2,rt0,rt4,rt1,rt3,rt1,rt11,rt11,rt11,rt8,rt3,rt3,rt0,rt8,(149347395,1771020),(97175317,2798938),rt2,rt2,(146435671,1806135),(154311518,1714314)] [rt248,rt248,rt248,rt248,rt248,rt248,rt248,rt248,rt248,rt248,rt3,rt338,rt338,rt338,rt0,rt338,rt338,rt338,(200201389,1283458),rt338,rt338,(113816239,2367247),(150829914,1754085),(146435671,1806135),(154311518,1714314)],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt1,rt4,rt1,rt4,rt0,rt1,rt1,rt41,rt2,rt1,rt1,rt18,rt4,rt0,rt2,rt4,rt0,rt4,rt0,rt207,rt208,rt1,rt127,rt27,rt23] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt31,rt94,rt31,rt31,rt31,rt94,rt31,rt31,rt123,rt56,rt27,rt23],
quote90 11901 162267988632 1323827517 202924386 1260898 0 0 [rt2,rt0,rt2,rt0,rt2,rt1,rt0,rt1,rt3,rt3,rt0,rt1,rt3,rt11,rt0,rt11,rt0,rt0,rt0,(136692610,1952898),(88941270,3070219),rt0,rt1,(145096986,1826300),(153395678,1724776)] [rt473,rt2,rt2,rt473,rt2,rt2,rt473,rt2,rt473,rt473,rt473,rt339,rt339,rt339,rt0,rt339,rt339,rt339,rt0,rt339,rt339,(110652543,2442703),(147666217,1790224),(145096986,1826300),(153395678,1724776)],
quote90 0 187122079168 0 250671290 991188 0 0 [rt4,rt0,rt1,rt0,rt4,rt4,rt3,rt1,rt3,rt0,rt1,rt1,rt1,rt1,rt2,rt2,rt2,rt4,rt2,(172155147,1515816),(112015559,2410194),(284196424,873354),(236825421,1069400),(148848387,1776720),(155962140,1695459)] [rt124,rt124,rt124,rt124,rt124,rt124,rt124,rt124,rt1,rt124,rt1,rt141,rt141,rt141,(230775378,1103575),rt141,rt141,rt141,(230775378,1103575),rt141,rt141,(119518177,2251434),(156531852,1688951),(148848387,1776720),(155962140,1695459)],
quote90 11901 160363189471 2551832526 202924386 1260898 0 0 [rt17,rt3,rt2,rt2,rt0,rt2,rt0,(227591281,1121561),rt1,rt1,rt8,rt3,rt2,rt1,rt8,rt0,rt0,rt3,rt8,(133707452,1997865),(86998928,3137512),rt4,rt1,(144781201,1831057),(153179639,1727244)] [rt233,rt233,rt233,rt233,rt233,rt233,rt233,rt233,rt233,rt233,rt233,rt340,rt340,rt340,(179235909,1457153),rt340,rt340,rt340,(179235909,1457153),rt340,rt340,(109906253,2460502),(146919928,1798841),(144781201,1831057),(153179639,1727244)],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt0,rt2,rt0,rt1,rt4,rt4,rt2,rt41,rt3,rt1,rt61,rt18,rt1,rt4,rt4,rt18,rt1,rt1,rt0,rt207,rt208,rt4,rt127,rt27,rt23] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt31,rt94,rt31,rt31,rt31,rt94,rt31,rt31,rt123,rt56,rt27,rt23],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt0,rt2,rt2,rt0,rt4,rt1,rt4,rt41,rt1,rt3,rt61,rt0,rt0,rt0,rt1,rt0,rt1,rt4,rt0,rt207,rt208,rt4,rt1,rt27,rt23] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt31,rt94,rt31,rt31,rt31,rt94,rt31,rt31,rt123,rt56,rt27,rt23]]
private theorem success : checkAll pk2_24_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨50080642598392520,68660526321716848,66673953427517376,79345193996732048,62346608131521728,74491420325963632,75770245310197776,82006414350530064⟩,⟨50080639314740136,63085013458579768,62148501735921848,72145196571510704,59157453809255752,68828856740945712,69519455502195928,76183179125635104⟩,⟨39651229516975240,50836758938967000,56868810371745056,64956883802665544,49295604491504216,62154297626640528,61475908332082216,68211493412742776⟩,⟨31996318773265656,48235468213096784,55986374693486592,63075931679370048,49295599677725112,59163899060504152,61475903518303112,66645073463926336⟩,⟨30251658173381104,47075524328611496,53320808285790088,60847973914755832,47512867688340120,57645909353967712,59636694393241608,65081639535771048⟩,⟨26523239801748328,45746344599248864,50437164166314784,59126417361063624,41934463483394744,54837732482634392,57136080887731720,63507845273447376⟩,⟨20495019112389336,40210708516238248,43604612937315808,55303538018565128,36533416143006408,51035313873090376,50630843211390672,59683108600690912⟩,⟨20495018275840104,35477103930046968,41463468069286968,52494704353650672,35526904731086292,47553505423024480,50630842374841440,57509720036640680⟩,⟨12556561072,15981121281188368,37269777138003528,49091183296335856,21821602070375428,38177331487390704,45621539116670840,54282458286518080⟩,⟨10155100400,14020246643577108,37269774736542856,47640701611644224,21821599668914756,36170491120652080,45621536715210168,53219766416364496⟩,⟨9989268240,14020246477744948,37269774570710696,47640701445812064,21821599503082596,36170490954819920,45621536549378008,53219766250532336⟩,⟨9502089712,12010351948512066,18784969399187380,46153959693321808,21821599015904068,34113481553231496,40606558913001744,52130509057943568⟩,⟨9395979096,12010351842401450,18784969293076764,30795311739499120,20782475599611816,33060951465943768,39567435496709488,51845911363041440⟩]
private theorem credit : claim92 pk2_24_16_0_0 mn introIndices startCap (flat92 84029250715261920) qs92 = true := by decide +kernel
private theorem amount : price pk2_24_16_0_0 lg 84029250715261920 ≤ 135838369350849808 := by decide +kernel
theorem cert : Cert pk2_24_16_0_0 vx1 135838369350849808 := approve _ lg mn tickets _ success 84029250715261920 qs92 credit amount
theorem total : totalFee pk2_24_16_0_0 135838369350849808 ≤ 139461765692823487 := by decide +kernel
end pk2_24_16_0_0_v
namespace pk2_24_24_8_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx48,
vx0,
![0,71627181768,2906737267,0],
![0,0,7663901766,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,79194331866,165089576686,0],
![11788154413324,640162661261,0,1336860435],
![31434952562043,864675051,0,0],
![0,422015944128,0,0],
![26707074473190,220321679574,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx10
  | some i => match i.val with
    | 1 => ![720380539612,55813550442,13372966809,223247489]
    | 3 => ![1038854119273,77974992854,25646871069,202397229]
    | 4 => ![2045991869292,78614271541,25912421481,136457789]
    | 5 => vx10
    | 7 => vx10
    | 9 => ![3895224869363,162610398242,34955671759,383157391]
    | 10 => vx10
    | 12 => ![3955766264573,175578766692,41251989459,379194951]
    | 13 => vx10
    | 15 => ![3486888656964,165385505767,36467366519,422345251]
    | 16 => ![4738683928556,229771875012,61818682419,327935811]
    | 17 => ![3965694657443,162803540452,35061563179,378543791]
    | 18 => vx10
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt1,rt0,rt0,rt3,rt4,rt0,rt247,rt4,rt2,rt0,rt2,rt1,rt3,rt2,rt0,rt2,rt1,rt1,rt474,rt341,rt4,(212304613,1207912),rt342,rt343] [rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt50,rt50,rt50,rt22,rt50,rt50,rt50,rt22,rt50,rt3,rt475,rt475,rt342,rt343],
quote90 11901 77974196825 6117469097 250671290 991188 178435952 1463781 [rt1,rt3,rt0,rt0,rt0,rt2,rt0,rt4,rt2,rt3,rt3,rt11,rt3,rt3,rt8,rt2,rt2,rt1,rt8,(142625597,1863528),(74004741,3715428),rt3,rt2,rt574,rt575] [rt112,rt112,rt112,rt112,rt112,rt112,rt112,rt112,rt2,rt2,rt2,rt8,rt8,rt8,rt112,rt8,rt8,rt8,rt112,rt8,rt2,(143517573,1850092),(148731389,1778056),rt574,rt575],
quote90 11901 78613385305 6092876818 202924386 1260898 201746141 1270660 [rt0,rt1,rt3,rt1,rt4,rt0,rt4,rt1,rt2,rt2,rt1,rt0,rt1,rt0,rt0,rt0,rt0,rt1,rt4,rt476,rt477,rt4,(225298866,1134510),rt344,rt345] [rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt51,rt51,rt51,rt36,rt51,rt51,rt51,rt36,rt51,rt0,rt478,rt478,rt344,rt345],
quote90 11901 150900926971 3117429168 250671290 991188 0 0 [rt0,rt1,rt1,rt0,rt0,rt0,rt2,rt41,rt8,rt8,rt0,rt2,rt1,rt11,rt0,rt0,rt0,rt2,rt1,rt57,rt43,rt0,rt82,rt28,rt26] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt10,rt10,rt10,rt6,rt10,rt10,rt10,rt6,rt10,rt53,rt83,rt81,rt28,rt26],
quote90 11901 150900926971 2936134752 250671290 991188 0 0 [rt0,rt2,rt0,rt4,rt0,rt0,rt1,rt41,rt1,rt2,rt61,rt0,rt4,rt0,rt1,rt0,rt2,rt1,rt2,rt57,rt43,rt4,rt82,rt28,rt26] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt10,rt10,rt10,rt6,rt10,rt10,rt10,rt6,rt10,rt53,rt83,rt81,rt28,rt26],
quote90 11901 162609596894 2606124587 320694163 745073 0 0 [rt0,rt2,rt0,rt1,rt1,rt4,rt2,rt576,rt1,rt3,(274892361,906056),rt0,rt4,rt4,rt0,rt0,rt4,rt2,rt4,rt508,rt408,rt4,(218254719,1174301),rt346,rt347] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt59,rt59,rt59,rt2,rt59,rt59,rt59,rt2,rt59,rt479,(142190965,1870075),(144257380,1838948),rt346,rt347],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt2,rt0,rt0,rt2,rt2,rt472,rt0,rt41,rt4,rt2,rt61,rt2,rt1,rt1,rt1,rt1,rt0,rt0,rt2,rt57,rt43,rt1,rt1,rt28,rt26] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt10,rt10,rt10,rt6,rt10,rt10,rt10,rt6,rt10,rt53,rt83,rt81,rt28,rt26],
quote90 11901 175577966251 1392583252 250671290 991188 0 0 [rt2,rt0,rt2,rt2,rt4,rt3,rt1,rt1,rt1,rt2,rt0,rt8,rt8,rt3,rt8,rt0,rt3,rt1,rt8,(141979747,1873256),(72434010,3801197),rt2,rt0,(140450933,1896286),(150480544,1758076)] [rt234,rt234,rt234,rt234,rt234,rt234,rt234,rt234,rt234,rt234,rt234,rt409,rt409,rt409,rt2,rt409,rt409,rt409,rt2,rt409,rt2,(142739855,1861807),(148569927,1779901),(140450933,1896286),(150480544,1758076)],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt0,rt4,rt2,rt4,rt1,rt4,rt1,rt41,rt0,rt0,rt1,rt4,rt4,rt2,rt2,rt0,rt1,rt1,rt2,rt57,rt43,rt4,rt1,rt28,rt26] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt10,rt10,rt10,rt6,rt10,rt10,rt10,rt6,rt10,rt53,rt83,rt81,rt28,rt26],
quote90 11901 165384707887 1174962601 250671290 991188 0 0 [rt2,rt2,rt2,rt0,rt2,rt2,rt1,rt4,rt2,rt8,rt2,rt1,rt0,rt2,rt1,rt3,rt1,rt0,rt2,rt509,rt43,rt1,(219821241,1165452),rt28,rt26] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt3,rt6,rt60,rt60,rt60,rt6,rt60,rt60,rt60,rt6,rt60,rt53,rt83,(145292788,1823351),rt28,rt26],
quote90 0 229771020006 0 202924386 1260898 0 0 [rt4,rt1,rt1,rt1,rt1,rt4,rt0,rt1,rt3,rt2,rt4,rt3,rt1,rt0,rt2,rt1,rt2,rt1,rt1,(198326851,1298988),(86770011,3146659),rt1,(246092035,1017055),rt480,rt481] [rt54,rt54,rt54,rt54,rt54,rt54,rt54,rt54,rt54,rt54,rt54,rt116,rt116,rt116,rt54,rt116,rt116,rt116,rt54,rt116,rt0,(149838059,1765415),(162656703,1618987),rt480,rt481],
quote90 11901 162802732796 2452121685 250671290 991188 0 0 [rt3,rt2,rt2,rt17,rt2,rt0,rt0,(243483019,1031792),rt2,rt2,rt2,rt0,rt2,rt0,rt2,rt1,rt8,rt8,rt3,(125019676,2145774),(72615807,3791270),rt2,(218364451,1173681),rt577,rt578] [rt84,rt84,rt84,rt84,rt84,rt84,rt84,rt84,rt84,rt84,rt84,rt168,rt168,rt168,rt84,rt168,rt168,rt168,rt84,rt168,(147314060,1794246),(142829868,1860451),(144329909,1837855),rt577,rt578],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt0,rt1,rt2,rt18,rt0,rt4,rt0,rt41,rt2,rt1,rt61,rt4,rt1,rt4,rt18,rt4,rt1,rt0,rt1,rt57,rt43,rt1,rt82,rt28,rt26] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt10,rt10,rt10,rt6,rt10,rt10,rt10,rt6,rt10,rt53,rt83,rt81,rt28,rt26],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt1,rt1,rt1,rt0,rt4,rt1,rt4,rt41,rt1,rt2,rt61,rt0,rt4,rt0,rt0,rt1,rt3,rt0,rt0,rt57,rt43,rt1,rt82,rt28,rt26] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt10,rt10,rt10,rt6,rt10,rt10,rt10,rt6,rt10,rt53,rt83,rt81,rt28,rt26]]
private theorem success : checkAll pk2_24_24_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨50080745264741656,68660628988065984,66674056093866512,79345296663081184,62346710797870864,74491522992312768,75770347976546912,82006517016879200⟩,⟨50080740358519768,63085114502359400,62148602779701480,72145297615290336,59157554853035384,68828957784725344,69519556545975552,76183280169414736⟩,⟨39651329228305240,50836858650296992,56868910083075016,64956983513995504,49295704202834216,62154397337970536,61476008043412176,68211593124072768⟩,⟨31996401573674412,48235551013505544,55986457493895344,63076014479778768,49295682478133872,59163981860912904,61475986318711832,66645156264335080⟩,⟨30251724630281224,47075590785511632,53320874742690216,60848040371655928,47512934145240240,57645975810867832,59636760850141704,65081705992671168⟩,⟨26523305926274288,45895775639579528,50437230290840992,59126483485589800,41934529607920888,54791840171528472,57136147012257864,63507911397973568⟩,⟨22270638566938596,39479045614543352,43604649762317512,55346250533796720,36533452968008928,51035350698092136,50630880036392368,59683145425692664⟩,⟨21813853319739760,35347419653958816,41133801690648520,52527167805009232,35526938636955444,47553539328893896,50630876280710608,57509753942509896⟩,⟨43206110840,15981151930738136,37269807787553256,49091213945885640,26165449124652664,36741243243948936,45621569766220480,54282488936067888⟩,⟨41828505472,14020278316982180,37269806409947888,47640733285049304,26165447747047296,35443598416123168,45621568388615112,53219798089769592⟩,⟨39859381632,14020276347858340,37269804440824048,47640731315925464,26165445777923456,35443596446999328,45621566419491272,53219796120645752⟩,⟨38213272128,12010380659694482,18784998110369796,46153988404504224,21821627727086484,34113510264413912,40606587624184160,52130537769125984⟩,⟨38107075552,12010380553497906,18784998004173220,30795340450595576,20782504310708272,33060980177040224,39567464207805944,51845940074137896⟩]
private theorem credit : claim92 pk2_24_24_8_0 mn introIndices startCap (flat92 84029354211038976) qs92 = true := by decide +kernel
private theorem amount : price pk2_24_24_8_0 lg 84029354211038976 ≤ 131561999174914897 := by decide +kernel
theorem cert : Cert pk2_24_24_8_0 vx1 131561999174914897 := approve _ lg mn tickets _ success 84029354211038976 qs92 credit amount
theorem total : totalFee pk2_24_24_8_0 131561999174914897 ≤ 135185395516888576 := by decide +kernel
end pk2_24_24_8_0_v
namespace pk2_24_8_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,103758993504,0,8544907],
![0,0,2906737267,0],
![0,0,0,931988163],
![0,0,10651834516,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,47062520130,177117525530,1229685253],
![16427582743162,710746564978,0,0],
![603190117926,17605813806,826915667,0],
![29837371119489,555012581229,0,0],
![26371851282981,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx11
  | some i => match i.val with
    | 1 => ![720380539611,55813569979,13372967121,223247598]
    | 3 => ![1302319712562,68917898482,23277688509,194355658]
    | 4 => ![2048122882332,78655859556,25875724434,157327138]
    | 5 => vx11
    | 7 => vx11
    | 9 => ![3917830013442,160325539911,35167753412,384759120]
    | 10 => vx11
    | 12 => ![4294351451813,168711125452,39958057923,366065280]
    | 13 => vx11
    | 15 => ![3895224869363,160024922586,35069390787,385881860]
    | 16 => ![5193763913213,193350493471,51166616063,321411180]
    | 17 => ![3961703809442,160829371806,35475512928,382580800]
    | 18 => vx11
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt1,rt2,rt1,rt1,rt1,rt0,rt247,rt0,rt1,rt4,rt3,rt4,rt0,rt2,rt1,rt2,rt1,rt2,(117184579,2296253),rt341,rt1,(228722020,1115174),(150609440,1756603),(156747593,1686487)] [rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt169,rt169,rt169,rt22,rt169,rt169,rt169,rt22,rt169,(102648833,2640223),(150609440,1756603),(151175820,1750133),(150609440,1756603),(156747593,1686487)],
quote90 11901 68917031561 6465936477 202924386 1260898 169896819 1536283 [rt1,rt1,rt1,rt2,rt0,rt2,rt0,rt4,rt0,rt17,rt2,rt3,rt3,rt11,rt3,rt0,rt0,rt2,rt11,(144320803,1837992),(78829055,3481101),rt2,(238985980,1057195),(152341866,1736814),(157932805,1672948)] [rt235,rt235,rt235,rt235,rt235,rt235,rt235,rt235,rt2,rt235,rt235,rt410,rt410,rt410,rt235,rt410,rt410,rt410,rt2,rt410,(118693476,2267273),(154194153,1715655),(157959876,1672639),(152341866,1736814),(157932805,1672948)],
quote90 11901 78655057985 6091273494 250671290 991188 201882877 1269527 [rt2,rt0,rt0,rt0,rt18,rt1,rt1,rt1,rt0,rt0,rt2,rt3,rt4,rt1,rt1,rt1,rt3,rt0,rt4,(151438708,1747130),(92485454,2947428),rt1,rt1,(154562113,1711452),(159451752,1655597)] [rt85,rt85,rt85,rt85,rt85,rt85,rt85,rt85,rt85,rt85,rt85,rt170,rt170,rt170,rt85,rt170,rt170,rt170,rt85,rt170,(139256013,1914285),(156858016,1685225),(159739353,1652312),(154562113,1711452),(159451752,1655597)],
quote90 11901 150900926971 3117429168 202924386 1260898 0 0 [rt1,rt2,rt2,rt1,rt2,rt3,rt0,rt41,rt8,rt2,rt2,rt8,rt0,rt3,rt0,rt1,rt0,rt0,rt2,rt209,rt43,rt0,rt1,rt45,rt46] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt3,rt34,rt34,rt34,rt6,rt34,rt34,rt34,rt6,rt34,rt210,rt482,rt95,rt45,rt46],
quote90 11901 150900926971 2936134752 202924386 1260898 0 0 [rt0,rt0,rt2,rt4,rt1,rt1,rt2,rt41,rt2,rt1,rt1,rt0,rt4,rt1,rt3,rt8,rt2,rt1,rt2,rt209,rt43,rt0,rt211,rt45,rt46] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt34,rt34,rt34,rt6,rt34,rt34,rt34,rt6,rt34,rt210,rt482,rt95,rt45,rt46],
quote90 11901 160324749959 2697516621 322639867 738234 0 0 [rt2,rt3,rt8,rt1,rt3,rt4,rt1,(244220450,1027627),rt4,rt3,rt4,rt1,rt1,rt1,rt0,rt1,rt4,rt1,rt1,(133496725,2001039),(71739356,3839128),rt4,rt0,(151189228,1749980),(157144246,1681956)] [rt86,rt86,rt86,rt86,rt86,rt86,rt86,rt86,rt86,rt86,rt86,rt171,rt171,rt171,rt86,rt171,rt171,rt171,rt86,rt171,(108018466,2505526),(152158463,1738909),(155253857,1703550),(151189228,1749980),(157144246,1681956)],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt0,rt1,rt2,rt0,rt0,rt4,rt0,rt41,rt4,rt1,rt61,rt0,rt1,rt1,rt18,rt2,rt1,rt2,rt1,rt209,rt43,rt1,rt211,rt45,rt46] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt34,rt34,rt34,rt6,rt34,rt34,rt34,rt6,rt34,rt210,rt482,rt95,rt45,rt46],
quote90 11901 168710233742 1693763849 250671290 991188 0 0 [rt0,rt0,rt1,rt3,rt4,rt3,rt0,rt1,rt0,rt11,rt0,rt11,rt3,rt8,rt17,rt0,rt0,rt0,rt3,(146620847,1803346),(78633842,3490363),rt0,rt1,(152310128,1737176),(157911092,1673196)] [rt249,rt249,rt249,rt249,rt249,rt249,rt249,rt249,rt2,(146776315,1801004),rt249,rt348,rt348,rt348,rt2,rt348,rt348,rt348,rt249,rt348,rt348,(154655695,1710383),(158534887,1666071),(152310128,1737176),(157911092,1673196)],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt2,rt4,rt0,rt18,rt3,rt1,rt4,rt41,rt0,rt2,rt61,rt4,rt4,rt3,rt2,rt1,rt0,rt1,rt1,rt209,rt43,rt1,rt1,rt45,rt46] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt34,rt34,rt34,rt6,rt34,rt34,rt34,rt6,rt34,rt210,rt482,rt95,rt45,rt46],
quote90 11901 160024108809 1431002709 250671290 991188 0 0 [rt1,rt0,rt3,rt0,rt0,rt0,rt0,rt1,rt3,rt2,rt1,rt0,rt2,rt8,rt0,rt2,rt1,rt2,rt3,(133227239,2005099),rt408,rt0,(234789969,1080897),(151121933,1750749),(157098207,1682482)] [rt2,rt2,rt2,rt2,rt2,rt2,(143178886,1855193),rt2,rt2,rt2,rt2,rt349,rt349,rt349,rt2,rt349,rt349,rt349,rt2,rt349,rt349,(151989405,1740840),(155186485,1704319),(151121933,1750749),(157098207,1682482)],
quote90 0 193349613136 0 250671290 991188 0 0 [rt18,rt2,rt18,rt4,rt1,rt18,rt0,rt4,rt2,rt0,rt1,rt4,rt4,rt2,rt0,rt3,rt1,rt4,rt1,(177329226,1472950),(95102977,2859029),rt4,(251471031,988377),(154987668,1706591),(159742889,1652271)] [rt96,rt96,rt96,rt96,rt96,rt96,rt96,rt96,rt96,rt96,rt96,rt142,rt142,rt142,rt0,rt142,rt142,rt142,rt96,rt142,rt142,(161395864,1633389),(166211982,1578375),(154987668,1706591),(159742889,1652271)],
quote90 11901 160828570013 2532811144 202924386 1260898 0 0 [rt8,rt17,rt0,rt2,rt0,rt1,rt2,(246357669,1015554),rt2,rt2,rt8,rt1,rt11,rt0,rt3,rt1,rt17,rt0,rt3,(134339902,1988338),(72542730,3795260),rt1,(235210821,1078520),(151319839,1748488),(157233602,1680935)] [rt190,rt190,rt190,rt190,rt190,rt190,rt190,rt190,rt190,rt190,rt190,rt411,rt411,rt411,rt190,rt411,rt411,rt411,rt190,rt411,(109228111,2476676),(152486585,1735160),(155464651,1701142),(151319839,1748488),(157233602,1680935)],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt2,rt0,rt1,rt18,rt0,rt4,rt0,rt41,rt1,rt0,rt1,rt1,rt4,rt1,rt4,rt18,rt3,rt3,rt1,rt209,rt43,rt18,rt211,rt45,rt46] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt34,rt34,rt34,rt6,rt34,rt34,rt34,rt6,rt34,rt210,rt482,rt95,rt45,rt46],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt1,rt2,rt2,rt0,rt1,rt4,rt1,rt41,rt2,rt0,rt61,rt0,rt4,rt0,rt0,rt1,rt1,rt4,rt1,rt209,rt43,rt4,rt1,rt45,rt46] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt34,rt34,rt34,rt6,rt34,rt34,rt34,rt6,rt34,rt210,rt482,rt95,rt45,rt46]]
private theorem success : checkAll pk2_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨50080657303572864,68660541026897184,66673968132697712,79345208701912384,62346622836702064,74491435031143968,75770260015378112,82006429055710400⟩,⟨50080642202513384,63085016346353024,62148504623695088,72145199459283936,59157456697028992,68828859628718952,69519458389969168,76183182013408352⟩,⟨39651233156900200,50836762578891952,56868814011669992,64956887442590464,49295608131429176,62154301266565496,61475911972007136,68211497052667728⟩,⟨31996324597564924,48235474037396056,55986380517785856,63075937503669280,49295605502024384,59163904884803416,61475909342602344,66645079288225592⟩,⟨30251666107532088,47075532262762496,53320816219941080,60847981848906792,47512875622491104,57645917288118712,59636702327392568,65081647469922032⟩,⟨27477789066243340,45813102739661456,50055352702861048,59126423248452424,41934469370783544,54817199215246696,57136086775120488,63507851160836192⟩,⟨22270604459367568,39573425978721696,43604615654746480,55322612808288344,36533418860437064,51035316590521104,50630845928821336,59683111318121632⟩,⟨21218632328962096,35419128109611900,41282559763765072,52509193516518088,35526900897293140,47553501589231400,50630838541048312,57509716202847600⟩,⟨9306328496,15981118030955792,37269773887770912,49091180046103296,21821598820142852,38177328237158128,45621535866438200,54282455036285512⟩,⟨7482565632,14020243971042340,37269772064008048,47640698939109464,21821596996379988,36170488448117312,45621534042675336,53219763743829736⟩,⟨7303294108,14020243791770816,37269771884736528,47640698759837936,21821596817108464,36170488268845792,45621533863403808,53219763564558208⟩,⟨5809516784,12010348255939138,18784965706614452,46153956000748880,21821595323331140,34113477860658568,40606555220428816,52130505365370640⟩,⟨5708103720,12010348154526074,18784965605201388,30795308051623744,20782471911736440,33060947778068392,39567431808834112,51845907675166064⟩]
private theorem credit : claim92 pk2_24_8_0_0 mn introIndices startCap (flat92 84029270869770960) qs92 = true := by decide +kernel
private theorem amount : price pk2_24_8_0_0 lg 84029270869770960 ≤ 135361294899817943 := by decide +kernel
theorem cert : Cert pk2_24_8_0_0 vx1 135361294899817943 := approve _ lg mn tickets _ success 84029270869770960 qs92 credit amount
theorem total : totalFee pk2_24_8_0_0 135361294899817943 ≤ 138984691241791622 := by decide +kernel
end pk2_24_8_0_0_v
namespace pk2_24_8_8_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,3103626102,0],
vx0,
vx48,
![0,71627181768,7467012931,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,79194331866,24722447508,1336860435],
![15030732321425,681745353127,140367129179,0],
![28192374653942,0,0,0],
![0,601619606886,0,0],
vx49] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx37
  | some i => match i.val with
    | 1 => ![720380539612,55813550442,13372966809,223247489]
    | 3 => ![1038854174016,77974992854,25646871069,202397229]
    | 4 => ![2045991869292,78614269053,25912421534,136457789]
    | 5 => vx37
    | 7 => vx37
    | 9 => ![3895224869363,162610398242,34955671758,383157391]
    | 10 => vx37
    | 12 => ![4391023998443,171297080807,39242201692,350697211]
    | 13 => ![3486888656964,150901726548,27360553094,422345251]
    | 15 => ![3486888656964,165385505767,36467366572,422345251]
    | 16 => ![4738683895344,229771807117,61818682472,327935811]
    | 17 => ![3965694657443,162803540452,35061563232,378543791]
    | 18 => ![3486888656964,150901726548,27360553094,422345251]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt0,rt2,rt0,rt0,rt4,rt0,rt247,rt0,rt1,(262743346,948757),rt0,rt4,rt0,rt1,rt0,rt2,rt2,rt0,rt474,rt341,rt18,rt1,rt342,rt343] [rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt50,rt50,rt50,rt22,rt50,rt50,rt50,rt22,rt50,rt3,(140255216,1899234),(140324589,1898189),rt342,rt343],
quote90 11901 77974196825 6117469097 253750395 980365 178435952 1463781 [rt2,rt3,rt1,rt0,rt1,rt1,rt3,rt0,rt0,rt3,rt2,rt8,rt1,rt3,rt3,rt0,rt1,rt0,rt8,(142625597,1863528),(74004741,3715428),rt2,rt2,rt574,rt575] [rt112,rt112,rt112,rt112,rt112,rt112,rt112,rt112,rt112,rt112,rt112,rt8,rt8,rt8,rt112,rt8,rt8,rt8,rt2,rt8,rt3,(142637005,1863356),(148731373,1778056),rt574,rt575],
quote90 11901 78613385305 6092876818 250671290 991188 201746141 1270660 [rt4,rt0,rt0,rt1,rt18,rt4,rt1,rt4,rt0,rt2,rt1,rt3,rt4,rt2,rt2,rt1,rt1,rt2,rt0,rt476,rt477,rt1,rt1,rt344,rt345] [rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt51,rt51,rt51,rt36,rt51,rt51,rt51,rt36,rt51,rt0,(148913257,1775979),(148913257,1775979),rt344,rt345],
quote90 11901 150900926971 3117429168 250671290 991188 0 0 [rt0,rt0,rt0,rt1,rt0,rt0,rt0,rt41,rt2,rt11,rt0,rt8,rt2,rt11,rt3,rt0,rt4,rt0,rt3,rt57,rt43,rt0,rt82,rt28,rt26] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt10,rt10,rt10,rt6,rt10,rt10,rt10,rt6,rt10,rt53,rt83,rt129,rt28,rt26],
quote90 11901 150900926971 2936134752 250671290 991188 0 0 [rt0,rt0,rt0,rt1,rt1,rt4,rt1,rt41,rt0,rt2,rt61,rt2,rt4,rt0,rt4,rt1,rt2,rt4,rt3,rt57,rt43,rt4,rt82,rt28,rt26] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt10,rt10,rt10,rt6,rt10,rt10,rt10,rt6,rt10,rt53,rt83,rt129,rt28,rt26],
quote90 11901 162609596894 2606124587 320694163 745073 0 0 [rt1,rt0,rt2,rt2,rt2,rt1,rt0,rt576,rt4,rt3,(274892361,906056),rt2,rt4,rt1,rt0,rt0,rt4,rt1,rt4,rt508,rt408,rt1,(218254719,1174301),rt346,rt347] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt59,rt59,rt59,rt2,rt59,rt59,rt59,rt2,rt59,rt479,(141542696,1879840),(144257364,1838948),rt346,rt347],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt0,rt0,rt0,rt2,rt1,rt4,rt3,rt41,rt4,rt1,rt61,rt2,rt4,rt4,rt4,rt2,rt1,rt0,rt0,rt57,rt43,rt4,rt82,rt28,rt26] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt10,rt10,rt10,rt6,rt10,rt10,rt10,rt6,rt10,rt53,rt83,rt129,rt28,rt26],
quote90 11901 171296273664 1580354504 250671290 991188 0 0 [rt3,rt1,rt0,rt0,rt2,rt0,rt3,rt1,rt2,rt2,rt1,rt11,rt8,rt3,rt3,rt2,rt0,rt1,rt2,(136473479,1956199),rt232,rt1,rt2,(141746690,1876767),(151367016,1747949)] [rt236,rt236,rt236,rt236,rt236,rt236,rt236,rt236,(156786944,1686037),rt236,rt2,rt412,rt412,rt412,rt236,rt412,rt412,rt412,rt236,rt412,(163113814,1613765),(145250659,1823986),(147193344,1795625),(141746690,1876767),(151367016,1747949)],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt0,rt4,rt3,rt18,rt0,rt1,rt4,rt41,rt0,rt2,rt1,rt4,rt1,rt2,rt0,rt4,rt3,rt0,rt1,rt57,rt43,rt4,rt1,rt28,rt26] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt10,rt10,rt10,rt6,rt10,rt10,rt10,rt6,rt10,rt3,rt83,rt129,rt28,rt26],
quote90 11901 165384707887 1174962601 250671290 991188 0 0 [rt2,rt3,rt1,rt1,rt2,rt1,rt0,rt4,rt11,rt8,rt0,rt2,rt1,rt2,rt3,rt8,rt2,rt0,rt2,rt509,rt43,rt1,rt1,rt28,rt26] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt60,rt60,rt60,rt6,rt60,rt60,rt60,rt6,rt60,rt53,rt83,(145292772,1823351),rt28,rt26],
quote90 0 229771020006 0 250671290 991188 0 0 [rt18,rt0,rt4,rt0,rt1,rt4,rt1,rt18,rt1,rt0,rt1,rt0,rt1,rt1,rt1,rt2,rt3,rt1,rt3,(198326851,1298988),(86770011,3146659),rt1,rt1,rt480,rt481] [rt54,rt54,rt54,rt54,rt54,rt54,rt54,rt54,rt54,rt54,rt54,rt116,rt116,rt116,rt54,rt116,rt116,rt116,rt0,rt116,rt0,(147850724,1788116),(162656687,1618987),rt480,rt481],
quote90 11901 162802732796 2452121685 250671290 991188 0 0 [rt8,rt3,rt11,rt2,rt1,rt0,rt2,rt1,rt1,rt1,rt2,rt0,rt8,rt0,rt17,rt1,rt3,rt3,rt8,(125019676,2145774),(72615807,3791270),rt0,rt1,rt577,rt578] [rt84,rt84,rt84,rt84,rt84,rt84,rt84,rt84,rt84,rt84,rt84,rt168,rt168,rt168,rt84,rt168,rt168,rt168,rt84,rt168,(147314060,1794246),(142069722,1871901),(144329893,1837855),rt577,rt578],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt1,rt1,rt2,rt4,rt0,rt4,rt0,rt41,rt0,rt3,rt61,rt18,rt1,rt1,rt1,rt4,rt0,rt2,rt0,rt57,rt43,rt4,rt1,rt28,rt26] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt10,rt10,rt10,rt6,rt10,rt10,rt10,rt6,rt10,rt53,rt83,rt129,rt28,rt26],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt1,rt0,rt1,rt0,rt18,rt4,rt1,rt41,rt1,rt0,rt61,rt1,rt4,rt2,rt0,rt0,rt0,rt0,rt0,rt57,rt43,rt1,rt82,rt28,rt26] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt10,rt10,rt10,rt6,rt10,rt10,rt10,rt6,rt10,rt53,rt83,rt129,rt28,rt26]]
private theorem success : checkAll pk2_24_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨50080643393961048,68660527117285352,66673954223085896,79345194792300560,62346608927090240,74491421121532160,75770246105766288,82006415146098576⟩,⟨50080638011146592,63085012154986216,62148500432328296,72145195267917152,59157452505662192,68828855437352168,69519454198602368,76183177822041568⟩,⟨39651226937712744,50836756359704496,56868807792482480,64956881223402960,49295601912241720,62154295047378048,61475905752819632,68211490833480272⟩,⟨31996318506305440,48235467946136568,55986374426526368,63075931412409744,49295599410764896,59163898793543928,61475903251342808,66645073196966096⟩,⟨30251660136419396,47075526291649816,53320810248828408,60847975877794088,47512869651378424,57645911317006024,59636696356279848,65081641498809344⟩,⟨26523241432456216,45895711145761696,50437165797023296,59126418991772080,41934465114103080,54791775677710832,57136082518440056,63507846904155872⟩,⟨22270600532804576,39479007580409560,43604611728183384,55346212499662656,36533414933874128,51035312663958112,50630842002258240,59683107391558648⟩,⟨20897575626588008,35347382271306688,41362824385620928,52527130422356856,35526901254303144,47553501946241400,50630838898058192,57509716559857584⟩,⟨9695504392,15981118420131688,37269774276946744,49091180435279216,21821599209318748,38177328626334024,45621536255614032,54282455425461440⟩,⟨8304693288,14020244793169996,37269772886135640,47640699761237128,21821597818507644,36170489270244968,45621534864802928,53219764565957408⟩,⟨7051434340,14020243539911048,37269771632876688,47640698507978176,21821596565248696,36170488016986016,45621533611543984,53219763312698464⟩,⟨5395350872,12010347841773226,18784965292448540,46153955586582968,21821594909165228,34113477446492656,40606554806262904,52130504951204728⟩,⟨5294794824,12010347741217178,18784965191892492,30795307638314848,20782471498427544,33060947364759496,39567431395525216,51845907261857168⟩]
private theorem credit : claim92 pk2_24_8_8_0 mn introIndices startCap (flat92 84029252340258368) qs92 = true := by decide +kernel
private theorem amount : price pk2_24_8_8_0 lg 84029252340258368 ≤ 131453089232413544 := by decide +kernel
theorem cert : Cert pk2_24_8_8_0 vx1 131453089232413544 := approve _ lg mn tickets _ success 84029252340258368 qs92 credit amount
theorem total : totalFee pk2_24_8_8_0 131453089232413544 ≤ 135076485574387223 := by decide +kernel
end pk2_24_8_8_0_v
namespace pk2_25_16_16_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,16030087492,46869333],
vx0,
![0,0,0,55806701],
![737358725137,127841390278,0,755546172],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,572772576,2776748007],
![3814075801913,456743830183,98917574659,0],
![37229395500008,142823664507,53871065132,0],
![0,706777588678,0,0],
vx35] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx12
  | some i => match i.val with
    | 1 => ![720380539611,55813555231,13372967241,223247332]
    | 3 => ![1415434738611,71288435931,21085191916,156030098]
    | 4 => ![1985985678733,77440725899,26945775481,131559014]
    | 5 => vx12
    | 7 => vx12
    | 9 => ![3936198503399,156791915739,35675498599,370407970]
    | 10 => vx12
    | 12 => ![4330727625442,167532190827,36028292999,335045058]
    | 13 => vx12
    | 15 => ![3901091036483,165027778059,34722985839,374080557]
    | 16 => ![5380035077782,191275182823,46806561959,262227170]
    | 17 => ![4012365914411,161257953631,32758147039,363580786]
    | 18 => vx12
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt4,rt0,rt2,rt1,rt2,rt1,rt4,rt247,rt1,rt3,rt4,rt0,rt1,rt1,rt0,rt0,rt2,rt4,rt0,(123955855,2166205),(81674941,3354520),(181913286,1434972),(205808535,1244606),rt483,rt484] [rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt167,rt167,rt167,rt571,rt167,rt167,rt167,rt571,rt167,(101364238,2677472),(98940939,2747740),(136030984,1962865),rt483,rt484],
quote90 11901 71287583380 6374731342 254890758 976357 177708649 1469807 [rt0,rt1,rt2,rt2,rt0,rt1,rt0,(256430809,970944),rt0,rt42,rt0,rt3,rt2,rt3,rt2,rt2,rt0,rt1,rt11,(145085238,1826477),(94402073,2881025),(197193902,1308374),(213800478,1199462),(137533735,1940228),(148753102,1777808)] [rt121,rt121,rt121,rt121,rt121,rt121,rt121,rt121,rt2,rt121,rt3,rt138,rt138,rt138,rt0,rt138,rt138,rt138,rt0,rt138,rt138,(104395929,2591925),(141313329,1883295),(137533735,1940228),(148753102,1777808)],
quote90 11901 77439915889 6138025140 250671290 991188 197895741 1302560 [rt0,rt3,rt2,rt2,rt1,rt18,rt4,rt4,rt2,rt1,rt0,rt0,rt2,rt2,rt0,rt1,rt3,rt1,rt4,(161141632,1636294),(104849432,2581108),(209737348,1222413),rt0,(139232259,1914643),(149915120,1764534)] [rt110,rt110,rt110,rt110,rt110,rt110,rt110,rt110,rt110,rt110,rt110,rt139,rt139,rt139,rt572,rt139,rt139,rt139,rt572,rt139,rt139,(106304229,2546411),(145327428,1822829),(139232259,1914643),(149915120,1764534)],
quote90 11901 150900926971 3117429168 250671290 991188 0 0 [rt1,rt0,rt2,rt1,rt0,rt3,rt2,rt41,rt2,rt11,rt0,rt3,rt1,rt8,rt1,rt0,rt0,rt1,rt0,rt207,rt208,rt237,rt48,rt20,rt21] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt31,rt94,rt31,rt31,rt31,rt94,rt31,rt31,rt212,rt40,rt20,rt21],
quote90 11901 150900926971 2936134752 250671290 991188 0 0 [rt0,rt0,rt3,rt18,rt1,rt4,rt0,rt41,rt1,rt0,rt61,rt0,rt4,rt0,rt0,rt0,rt0,rt4,rt3,rt207,rt208,rt237,rt48,rt20,rt21] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt31,rt94,rt31,rt31,rt31,rt94,rt31,rt31,rt212,rt40,rt20,rt21],
quote90 11901 156791053432 2838861632 327298078 721861 0 0 [rt2,rt0,rt0,rt0,rt2,rt1,rt0,(247746456,1007709),rt1,rt2,rt4,rt0,rt4,rt4,rt2,rt1,rt4,rt18,rt4,(141659083,1878087),(85577477,3195310),(186598799,1396153),rt1,(136099039,1961840),(147771576,1789020)] [rt111,rt111,rt111,rt111,rt111,rt111,rt111,rt111,rt111,rt111,rt111,rt140,rt140,rt140,rt573,rt140,rt140,rt140,rt573,rt140,rt140,(99966311,2718008),(140456791,1896197),(136099039,1961840),(147771576,1789020)],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt0,rt1,rt0,rt3,rt0,rt1,rt1,rt41,rt4,rt4,rt61,rt2,rt4,rt1,rt4,rt2,rt0,rt4,rt2,rt207,rt208,rt237,rt48,rt20,rt21] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt31,rt94,rt31,rt31,rt31,rt94,rt31,rt31,rt212,rt40,rt20,rt21],
quote90 11901 167531406987 1745460642 250671290 991188 0 0 [rt0,rt0,rt2,rt1,rt1,rt2,rt2,rt0,rt1,rt3,rt0,rt2,rt3,rt3,rt17,rt1,rt0,rt1,rt0,(142625643,1863527),(92801697,2936471),rt2,rt0,(137273547,1944148),(148575098,1779842)] [rt250,rt250,rt250,rt250,rt250,rt250,rt250,rt250,rt250,rt2,rt250,rt8,rt8,rt8,(191190822,1358109),rt8,rt8,rt8,rt2,rt8,rt8,(103800441,2606829),(140698431,1892557),(137273547,1944148),(148575098,1779842)],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt1,rt4,rt1,rt4,rt1,rt1,rt4,rt41,rt0,rt1,rt61,rt4,rt18,rt0,rt0,rt4,rt0,rt4,rt1,rt207,rt208,rt237,rt48,rt20,rt21] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt31,rt94,rt31,rt31,rt31,rt94,rt31,rt31,rt212,rt40,rt20,rt21],
quote90 11901 165026961100 1192049782 202924386 1260898 0 0 [rt0,rt1,rt1,rt0,rt0,rt2,rt1,(241131786,1045074),rt8,rt8,rt0,rt2,rt2,rt17,rt0,rt17,rt0,rt0,rt0,(139049459,1917396),(84934624,3221536),rt0,rt1,(135994524,1963414),(147700074,1789837)] [rt2,rt510,rt510,rt2,rt2,rt510,rt510,rt2,(131986203,2023793),rt510,rt2,rt350,rt350,rt350,(174983014,1492388),rt350,rt350,rt350,rt2,rt350,rt350,(102906395,2632754),(139804385,1906025),(135994524,1963414),(147700074,1789837)],
quote90 0 191274390097 0 250671290 991188 0 0 [rt0,rt0,rt18,rt1,rt4,rt1,rt0,rt4,rt0,rt0,rt4,rt0,rt4,rt1,rt0,rt0,rt0,rt4,rt0,(172155147,1515816),(112015559,2410194),(218341237,1173812),(224039355,1141625),(140397323,1897093),(150712180,1755430)] [rt124,rt124,rt124,rt124,rt124,rt124,rt124,rt124,rt124,rt124,rt1,rt141,rt141,rt141,(230775378,1103575),rt141,rt141,rt141,rt1,rt141,rt141,(111182817,2430055),(148080807,1785488),(140397323,1897093),(150712180,1755430)],
quote90 11901 161257096065 2515296107 250671290 991188 0 0 [rt8,rt2,rt42,rt8,rt0,rt1,rt0,(227487074,1122150),rt1,rt2,rt8,rt0,rt11,rt1,rt8,rt0,rt11,rt8,rt3,(133666340,1998484),(86972178,3138439),(188273323,1382280),rt0,(136325788,1958424),(147926703,1787248)] [rt238,rt238,rt238,rt238,rt238,rt238,rt238,rt238,rt238,rt238,rt238,rt351,rt351,rt351,(179180798,1457610),rt351,rt351,rt351,(179180798,1457610),rt351,rt351,(101560615,2671778),(138458605,1926297),(136325788,1958424),(147926703,1787248)],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt1,rt3,rt0,rt4,rt3,rt4,rt0,rt41,rt0,rt1,rt0,rt4,rt1,rt1,rt1,rt18,rt1,rt4,rt0,rt207,rt208,rt237,rt48,rt20,rt21] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt31,rt94,rt31,rt31,rt31,rt94,rt31,rt31,rt212,rt40,rt20,rt21],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt2,rt2,rt0,rt2,rt1,rt1,rt1,rt41,rt0,rt0,rt61,rt1,rt1,rt2,rt0,rt1,rt0,rt4,rt1,rt207,rt208,rt237,rt1,rt20,rt21] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt31,rt94,rt31,rt31,rt31,rt94,rt31,rt31,rt212,rt40,rt20,rt21]]
private theorem success : checkAll pk2_25_16_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨44800090503026728,63379974226351032,61393401332151576,74064641901366240,57066056036155920,69210868230597848,70489693214831976,76725862255164256⟩,⟨44800079617094440,57804453760934064,56867942038276144,66864636873865008,53876894111610040,63548297043300008,64238895804550224,70902619427989400⟩,⟨34370670487232508,45556199909224264,51588251342002288,59676324772922760,44015045461761480,56873738596897808,56195349302339440,62930934383000040⟩,⟨26715758266974216,42954907706805344,50705814187195144,57795371173078552,44015039171433664,53883338554212704,56195343012011624,61364512957634880⟩,⟨24971096254431396,41794962409661800,48040246366840392,55567411995806096,42232305769390408,52365347435018008,54356132474291872,59801077616821344⟩,⟨21242677354205752,40465782151705952,45156601718772440,53845854913521232,36653901035852336,49557170035092184,51855518440189312,58227282825904992⟩,⟨16990030471270482,34369140279795140,38324041666649424,50022966747898616,31252844872340164,45754742602424016,45350271940724280,54402537330024552⟩,⟨11548099156019032,30196533094130492,37099484304346096,47214133517733664,30246333895169360,42272934587107616,45350271538924520,52229149200723800⟩,⟨12410828864,15401470007907994,31989206279603264,43810612437935616,23501216100900752,33823699374299852,40340968258270528,49001887428117848⟩,⟨11310863488,13511719509528000,31989205179637888,42360132054739280,23501215000935376,32557135909500232,40340967158305152,47939196859459560⟩,⟨11158628792,13511719357293304,31989205027403192,42360131902504584,23501214848700680,32557135757265536,40340967006070456,47939196707224864⟩,⟨10593895520,11574725659185052,16243785726436380,40873390072459576,19402653612382556,31258908768577164,35646428744923412,46849939437081344⟩,⟨10491466552,11574725556756084,16243785624007412,27818500689296944,18478718128120868,30321566613320000,34722493260661732,46565341745860864⟩]
private theorem credit : claim92 pk2_25_16_16_0 mn introIndices startCap (flat92 78748699922156560) qs92 = true := by decide +kernel
private theorem amount : price pk2_25_16_16_0 lg 78748699922156560 ≤ 128532484778908785 := by decide +kernel
theorem cert : Cert pk2_25_16_16_0 vx1 128532484778908785 := approve _ lg mn tickets _ success 78748699922156560 qs92 credit amount
theorem total : totalFee pk2_25_16_16_0 128532484778908785 ≤ 131976413740141164 := by decide +kernel
end pk2_25_16_16_0_v
namespace pk2_25_24_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,103758993504,13558571782,940533070],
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
![0,599747427595,127195246817,0],
![9213568068956,0,0,2046979084],
![5546475355692,112451257022,40976234700,0],
![29859583510650,618228795525,0,0],
vx6] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx13
  | some i => match i.val with
    | 1 => ![720380539610,55813550442,13372966810,223247332]
    | 3 => ![1266120656610,69965438538,23798945921,169413604]
    | 4 => ![2048122882331,78655859556,25875724381,128222681]
    | 5 => vx13
    | 7 => vx13
    | 9 => ![3917830013441,160325622052,35167753359,372054290]
    | 10 => vx13
    | 12 => ![4518460636920,166932123280,39072908132,318218066]
    | 13 => vx13
    | 15 => ![3894140736441,162203733214,34970595542,374208546]
    | 16 => ![5193763913212,193350491548,51166616064,274317586]
    | 17 => ![4003571632132,157897980919,33568351099,364369106]
    | 18 => vx13
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt0,rt2,rt1,rt3,rt4,rt1,rt247,rt0,rt0,rt4,rt2,rt4,rt1,rt1,rt3,rt0,(268039828,930141),rt0,(117184579,2296253),rt341,rt1,(218594600,1172381),rt569,rt570] [rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt169,rt169,rt169,rt22,rt169,rt169,rt169,rt22,rt169,(102648833,2640223),(116135908,2316393),(144482028,1835564),rt569,rt570],
quote90 11901 69964628681 6425630994 249551488 997513 173367757 1505770 [rt0,rt0,rt2,rt0,rt1,rt0,rt1,rt1,rt1,rt8,rt0,rt8,rt0,rt11,rt17,rt2,rt2,rt1,rt2,(145748905,1816480),(78166213,3512552),rt1,rt0,(145540293,1819623),(153698960,1721311)] [rt213,rt213,rt213,rt213,rt213,rt213,rt213,rt213,rt213,rt3,rt213,rt352,rt352,rt352,rt213,rt352,rt352,rt352,rt213,rt352,rt352,(120753701,2227705),(151623110,1745024),(145540293,1819623),(153698960,1721311)],
quote90 11901 78655057985 6091273494 202924386 1260898 201882877 1269527 [rt0,rt1,rt2,rt0,rt4,rt18,rt1,rt4,rt0,rt0,rt1,rt0,rt0,rt2,rt1,rt0,rt0,rt1,rt4,(151438708,1747130),(92485454,2947428),(297182980,827709),rt1,(147868305,1787915),(155291632,1703118)] [rt85,rt85,rt85,rt85,rt85,rt85,rt85,rt85,rt85,rt85,rt85,rt170,rt170,rt170,rt85,rt170,rt170,rt170,rt85,rt170,(139256013,1914285),(123589408,2173243),(153045561,1728775),(147868305,1787915),(155291632,1703118)],
quote90 11901 150900926971 3117429168 202924386 1260898 0 0 [rt2,rt1,rt0,rt1,rt0,rt1,rt0,rt41,rt3,rt8,rt1,rt17,rt3,rt8,rt4,rt0,rt0,rt0,rt0,rt209,rt43,rt2,rt0,rt27,rt23] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt34,rt34,rt34,rt6,rt34,rt34,rt34,rt6,rt34,rt210,rt485,rt56,rt27,rt23],
quote90 11901 150900926971 2936134752 251014179 989982 0 0 [rt0,rt2,rt2,rt4,rt0,rt4,rt0,rt41,rt1,rt0,rt61,rt1,rt4,rt0,rt2,rt2,rt0,rt4,rt0,rt209,rt43,rt1,rt1,rt27,rt23] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt34,rt34,rt34,rt6,rt34,rt34,rt34,rt6,rt34,rt210,rt485,rt56,rt27,rt23],
quote90 11901 160324749959 2697516621 322639867 738234 0 0 [rt0,rt0,rt4,rt1,rt2,rt4,rt3,(244220450,1027627),rt1,rt0,rt4,rt2,(310347733,781438),rt18,rt0,rt1,rt18,rt0,rt4,(133496725,2001039),(71739356,3839128),rt4,rt1,(144495420,1835362),(152984126,1729477)] [rt86,rt86,rt86,rt86,rt86,rt86,rt86,rt86,rt86,rt86,rt86,rt171,rt171,rt171,rt86,rt171,rt171,rt171,rt86,rt171,(108018466,2505526),(118226208,2276248),(148560065,1780013),(144495420,1835362),(152984126,1729477)],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt3,rt1,rt0,rt0,rt1,rt4,rt1,rt41,rt18,rt0,rt61,rt1,rt4,rt4,rt1,rt0,rt2,rt0,rt2,rt209,rt43,rt4,rt127,rt27,rt23] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt34,rt34,rt34,rt6,rt34,rt34,rt34,rt6,rt34,rt210,rt485,rt56,rt27,rt23],
quote90 11901 166931303838 1771777833 250671290 991188 0 0 [rt0,rt0,rt1,rt1,rt0,rt1,rt2,rt4,rt1,rt8,rt0,rt2,rt11,rt2,rt3,rt0,rt2,rt2,rt11,(144195779,1839876),(82737504,3311171),rt2,rt3,(146283490,1808428),(154207406,1715503)] [rt0,rt0,rt0,rt0,rt0,rt0,rt0,rt0,rt0,rt3,rt2,rt413,rt413,rt413,rt2,rt413,rt413,rt413,rt0,rt413,(124578456,2154248),(120381942,2234845),(151234828,1749459),(146283490,1808428),(154207406,1715503)],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt1,rt1,rt0,rt4,rt2,rt1,rt1,rt41,rt3,rt0,rt61,rt4,rt4,rt0,rt0,rt1,rt2,rt4,rt1,rt209,rt43,(273801833,909889),rt1,rt27,rt23] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt34,rt34,rt34,rt6,rt34,rt34,rt34,rt6,rt34,rt210,rt485,rt56,rt27,rt23],
quote90 11901 162202866837 1326937952 170456489 1529890 0 0 [rt0,rt0,rt0,rt1,rt0,rt0,rt1,(242851300,1035361),rt8,rt3,rt0,rt0,rt0,rt8,rt0,rt2,rt1,rt0,rt2,(132956567,2009176),(71305585,3862814),rt2,(224560171,1138683),(144424897,1836424),(152935879,1730028)] [rt214,rt214,rt214,rt214,rt214,rt214,rt214,rt214,rt3,rt214,rt214,rt353,rt353,rt353,rt214,rt353,rt353,rt353,rt214,rt353,rt353,(118839042,2264478),(148425025,1781556),(144424897,1836424),(152935879,1730028)],
quote90 0 193349613136 0 202924386 1260898 0 0 [rt4,rt1,rt1,rt0,rt4,rt1,rt1,rt4,rt0,rt2,rt4,rt0,rt1,rt0,rt0,rt0,rt1,rt4,rt2,(177329226,1472950),(95102977,2859029),rt1,(241343612,1043877),(148293860,1783054),(155582769,1699793)] [rt96,rt96,rt96,rt96,rt96,rt96,rt96,rt96,rt96,rt96,rt96,rt142,rt142,rt142,rt96,rt142,rt142,rt142,rt0,rt142,rt142,(129002298,2069285),(159518190,1654838),(148293860,1783054),(155582769,1699793)],
quote90 11901 157897158016 2652626010 250671290 991188 0 0 [rt17,rt8,rt3,rt17,rt0,rt2,rt2,rt1,rt1,rt1,rt8,rt0,rt2,rt0,rt3,rt0,rt8,rt8,rt3,(129114800,2067124),(73309373,3753398),rt3,rt1,(144750672,1831517),(153158752,1727482)] [rt191,rt191,rt191,rt191,rt191,rt191,rt191,rt191,rt191,rt191,rt191,rt414,rt414,rt414,rt191,rt414,rt414,rt414,rt191,rt414,(110382451,2449144),(117434079,2291461),(147464584,1792527),(144750672,1831517),(153158752,1727482)],
quote90 11901 150900926971 3311689297 250671290 991188 0 0 [rt0,rt0,rt0,rt4,rt1,rt1,rt2,rt41,rt1,rt0,rt61,rt18,rt1,rt18,rt18,rt1,rt2,rt0,rt2,rt209,rt43,rt4,rt1,rt27,rt23] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt34,rt34,rt34,rt6,rt34,rt34,rt34,rt6,rt34,rt210,rt485,rt56,rt27,rt23],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt1,rt0,rt0,rt3,rt4,rt4,rt4,rt41,rt0,rt1,rt61,rt1,rt4,rt0,rt1,rt0,rt2,rt1,rt2,rt209,rt43,rt4,rt127,rt27,rt23] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt34,rt34,rt34,rt6,rt34,rt34,rt34,rt6,rt34,rt210,rt485,rt56,rt27,rt23]]
private theorem success : checkAll pk2_25_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨44800068817278136,63379952540602440,61393379646402984,74064620215617648,57066034350407328,69210846544849256,70489671529083384,76725840569415664⟩,⟨44800062735706384,57804436879546008,56867925156888088,66864619992476952,53876877230221984,63548280161911952,64238878923162168,70902602546601344⟩,⟨34370653696220632,45556183118212392,51588234550990432,59676307981910904,44015028670749608,56873721805885920,56195332511327584,62930917591988168⟩,⟨26715745593929240,42954895033760368,50705801514150176,57795358500033600,44015026498388696,53883325881167728,56195330338966672,61364500284589904⟩,⟨24971087532092452,41794953687322856,48040237644501448,55567403273467176,42232297047051464,52365338712679072,54356123751952952,59801068894482424⟩,⟨21242667648957628,40532524699482136,45156592013524336,53845845208273152,36653891330604216,49536621175067456,51855508734941208,58227273120656936⟩,⟨16990027660610384,34292849179964516,38324038855989272,50042036009531144,31252842061679972,45754739791763920,45350269130064128,54402534519364456⟩,⟨15452151168523774,30138556061272784,36123464993450712,47228621468178952,30246328848953976,42272929540892296,45350266492709168,52229144154508488⟩,⟨7772094504,15401465369173634,31989201640868872,43810607799201264,19402650790581540,35178729080048652,40340963619536144,49001882789383504⟩,⟨5943351752,13511714142016264,31989199812126120,42360126687227544,19402648961838788,33243012123763924,40340961790793392,47939191491947824⟩,⟨5764048692,13511713962713204,31989199632823060,42360126507924480,19402648782535728,33243011944460864,40340961611490336,47939191312644768⟩,⟨3566349496,11574718631639028,16243778698890356,40873383044913552,19402646584836532,31258901741031140,35646421717377388,46849932409535320⟩,⟨3460152920,11574718525442452,16243778592693780,27818493657983312,18478711096807236,30321559582006368,34722486229348100,46565334714547232⟩]
private theorem credit : claim92 pk2_25_24_0_0 mn introIndices startCap (flat92 78748676934147536) qs92 = true := by decide +kernel
private theorem amount : price pk2_25_24_0_0 lg 78748676934147536 ≤ 128905514246153847 := by decide +kernel
theorem cert : Cert pk2_25_24_0_0 vx1 128905514246153847 := approve _ lg mn tickets _ success 78748676934147536 qs92 credit amount
theorem total : totalFee pk2_25_24_0_0 128905514246153847 ≤ 132349443207386226 := by decide +kernel
end pk2_25_24_0_0_v
namespace pk2_25_24_24_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,71627181768,10570639032,70402243],
![0,0,0,982126575],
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
![0,79194331866,129555959323,0],
![5935750327145,485531867917,0,1949942054],
![35845079699912,91685249699,29264901504,0],
![0,706147842398,0,0],
vx35] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx14
  | some i => match i.val with
    | 1 => ![720380539612,55813554703,13372967241,223247609]
    | 3 => ![1055368757862,77693583315,25514768898,188303889]
    | 4 => ![2045991869292,78614205783,25912421066,128337114]
    | 5 => vx14
    | 7 => vx14
    | 9 => ![3895224869363,162610398242,34955671879,374080418]
    | 10 => vx14
    | 12 => ![4037585206913,174900764071,40933725099,361320242]
    | 13 => vx14
    | 15 => ![3486888664453,165385505767,36467366099,422345371]
    | 16 => ![4732041174083,230218216636,61974169079,304333442]
    | 17 => ![4007108543443,159448359080,33221994879,364052114]
    | 18 => vx14
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt3,rt0,rt0,rt1,rt4,rt1,rt247,rt0,rt0,(262743346,948757),rt2,rt1,rt0,rt1,rt3,rt1,rt0,rt2,rt474,rt341,(212347173,1207671),rt1,rt483,rt484] [rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt50,rt50,rt50,rt22,rt50,rt50,rt50,rt22,rt50,rt579,(115602439,2326639),(136030984,1962865),rt483,rt484],
quote90 11901 77692763574 6128297022 250671290 991188 181272519 1440281 [rt1,rt2,rt2,rt0,rt0,rt1,rt2,rt1,rt2,rt3,rt3,rt11,rt0,rt3,rt3,rt0,rt2,rt1,rt3,(142263673,1868980),(74307138,3698915),rt1,(218390713,1173533),(136461824,1956375),(148019770,1786185)] [rt239,rt239,rt239,rt239,rt239,rt239,rt239,rt239,rt3,rt239,rt239,rt415,rt415,rt415,rt2,rt415,rt415,rt415,rt239,rt415,rt2,(121670989,2210088),(144347286,1837593),(136461824,1956375),(148019770,1786185)],
quote90 11901 78613385305 6092876818 202924386 1260898 201746141 1270660 [rt2,rt1,rt0,rt2,rt4,rt4,rt4,(289953233,853120),rt3,rt0,rt0,rt1,rt1,rt0,rt0,rt0,rt0,rt2,rt4,rt476,rt477,(241490458,1043048),(218802788,1171205),rt580,rt581] [rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt51,rt51,rt51,rt36,rt51,rt51,rt51,rt36,rt51,rt0,(121926329,2205184),(144619651,1833491),rt580,rt581],
quote90 11901 150900926971 3117429168 202924386 1260898 0 0 [rt2,rt3,rt2,rt0,rt1,rt1,rt2,rt41,rt3,rt3,rt0,rt11,rt3,rt11,rt3,rt0,rt0,rt2,rt1,rt57,rt43,rt1,rt0,rt20,rt21] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt10,rt10,rt10,rt6,rt10,rt10,rt10,rt3,rt10,rt53,rt192,rt40,rt20,rt21],
quote90 11901 150900926971 2936134752 250671290 991188 0 0 [rt1,rt2,rt0,rt4,rt0,rt472,rt2,rt41,rt0,rt0,rt61,rt3,rt4,rt2,rt1,rt0,rt0,rt4,rt0,rt57,rt43,rt251,rt48,rt20,rt21] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt10,rt10,rt10,rt6,rt10,rt10,rt10,rt6,rt10,rt53,rt192,rt40,rt20,rt21],
quote90 11901 162609596894 2606124587 320694163 745073 0 0 [rt0,rt0,rt0,rt0,rt3,rt1,rt2,rt576,rt18,rt3,rt4,rt3,rt4,rt1,rt1,rt0,rt1,rt0,rt1,rt508,rt408,(216131888,1186292),(211758640,1210996),rt582,rt583] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt59,rt59,rt59,rt2,rt59,rt59,rt59,rt2,rt59,rt479,(118012901,2280344),(139963759,1903624),rt582,rt583],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt2,rt1,rt2,rt0,rt0,rt4,rt0,rt41,rt1,rt0,rt61,rt1,rt1,rt4,rt4,rt1,rt1,rt0,rt0,rt57,rt43,rt251,rt48,rt20,rt21] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt10,rt10,rt10,rt6,rt10,rt10,rt10,rt6,rt10,rt53,rt192,rt40,rt20,rt21],
quote90 11901 174899930179 1422318147 327800896 720094 0 0 [rt1,rt1,rt1,rt0,rt0,rt0,rt1,rt4,rt0,rt42,rt0,rt11,rt3,rt3,rt2,rt0,rt3,rt3,rt17,(141107791,1886391),(73932195,3719389),rt0,rt0,rt584,rt585] [rt113,rt113,rt113,rt113,rt113,rt113,rt113,rt113,rt113,rt2,rt2,rt172,rt172,rt172,rt2,rt172,rt172,rt172,rt113,rt172,rt3,(121421697,2214876),(144058316,1841946),rt584,rt585],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt1,rt4,rt0,rt18,rt1,rt4,rt1,rt41,rt0,rt0,rt61,rt1,rt4,rt3,rt2,rt4,rt1,rt2,rt0,rt57,rt43,rt251,rt48,rt20,rt21] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt10,rt10,rt10,rt6,rt10,rt10,rt10,rt6,rt10,rt53,rt192,rt40,rt20,rt21],
quote90 11901 165384707887 1174962601 327800896 720094 0 0 [rt0,rt0,rt0,rt3,rt0,rt1,rt0,rt4,rt3,rt17,rt0,rt0,rt0,rt3,rt1,rt8,rt0,rt0,rt0,rt509,rt43,rt3,rt1,rt20,rt21] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt60,rt60,rt60,rt6,rt60,rt60,rt60,rt6,rt60,rt53,rt192,(140999166,1888027),rt20,rt21],
quote90 0 230217354181 0 250671290 991188 0 0 [rt4,rt0,rt4,rt1,rt4,rt1,rt0,rt18,rt0,rt2,rt4,rt0,rt1,rt2,rt0,rt2,rt1,rt2,rt2,(198752843,1295459),(86648376,3151621),rt0,rt1,(138468253,1926151),(149392437,1770505)] [rt215,rt215,rt215,rt215,rt215,rt215,rt215,rt215,rt215,rt0,rt215,rt416,rt416,rt416,rt215,rt416,rt416,rt416,rt215,rt416,rt3,(129876444,2055573),(158469579,1666817),(138468253,1926151),(149392437,1770505)],
quote90 11901 159447544588 2589257450 202924386 1260898 0 0 [rt3,rt11,rt17,rt3,rt2,rt1,rt0,(230708235,1103954),rt2,rt0,rt3,rt2,rt8,rt0,rt3,rt0,rt11,rt3,rt3,(119979761,2242569),(73374137,3749861),rt3,rt1,(136310137,1958660),(147915996,1787370)] [rt193,rt193,rt193,rt193,rt193,rt193,rt193,rt193,rt193,rt193,rt193,rt417,rt417,rt417,rt193,rt417,rt417,rt417,rt193,rt417,(148852466,1776673),(117135888,2297188),(138776309,1921511),(136310137,1958660),(147915996,1787370)],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt3,rt0,rt1,rt4,rt2,rt472,rt0,rt41,rt2,rt0,rt61,rt4,rt4,rt4,rt4,rt0,rt1,rt3,rt2,rt57,rt43,rt251,rt48,rt20,rt21] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt10,rt10,rt10,rt6,rt10,rt10,rt10,rt6,rt10,rt53,rt192,rt40,rt20,rt21],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt2,rt0,rt1,rt1,rt4,rt0,rt4,rt41,rt1,rt3,rt1,rt3,rt1,rt1,rt2,rt2,rt2,rt3,rt1,rt57,rt43,rt251,rt48,rt20,rt21] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt10,rt10,rt10,rt6,rt10,rt10,rt10,rt6,rt10,rt53,rt192,rt40,rt20,rt21]]
private theorem success : checkAll pk2_25_24_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨44800081460386280,63379965183710600,61393392289511136,74064632858725808,57066046993515480,69210859187957392,70489684172191528,76725853212523808⟩,⟨44800075098968656,57804449242808280,56867937520150368,66864632355739216,53876889593484264,63548292525174232,64238891286424448,70902614909863632⟩,⟨34370665679346756,45556195101338512,51588246534116552,59676319965037416,44015040653875728,56873733789012048,56195344494453704,62930929575114288⟩,⟨26715755402175924,42954904842007056,50705811322396856,57795368308280584,44015036306635376,53883335689414416,56195340147213352,61364510092836592⟩,⟨24971095249392300,41794961404622704,48040245361801288,55567410990767264,42232304764351312,52365346429978912,54356131469252776,59801076611782256⟩,⟨21242676540106296,40615146253411576,45156600904673048,53845854099422072,36653900221752960,49511210785360416,51855517626089904,58227282011805656⟩,⟨16990032946637698,34198439994241916,38324044142016568,50065644913495944,31252847347707196,45754745077791232,45350274416091424,54402539805391768⟩,⟨16356799426083322,30066814030488468,35897308134725140,47246562181539360,30246333013485468,42272933705423744,45350270657240616,52229148319039944⟩,⟨11743577272,15401469340656402,31989205612351628,43810611770684032,23539782377137188,33810948003282832,40340967591018896,49001886760866256⟩,⟨10304628816,13511718503293328,31989204173403172,42360131048504608,23539780938188732,32550680843334912,40340966152070440,47939195853224896⟩,⟨9172665716,13511717371330228,31989203041440072,42360129916541504,23539779806225632,32550679711371812,40340965020107344,47939194721261792⟩,⟨7247724720,11574722313014252,16243782380265580,40873386726288776,19402650266211756,31258905422406364,35646425398752612,46849936090910544⟩,⟨7144019304,11574722209308836,16243782276560164,27818497341849696,18478714780673620,30321563265872752,34722489913214484,46565338398413616⟩]
private theorem credit : claim92 pk2_25_24_24_0 mn introIndices startCap (flat92 78748692242535168) qs92 = true := by decide +kernel
private theorem amount : price pk2_25_24_24_0 lg 78748692242535168 ≤ 125403357944418505 := by decide +kernel
theorem cert : Cert pk2_25_24_24_0 vx1 125403357944418505 := approve _ lg mn tickets _ success 78748692242535168 qs92 credit amount
theorem total : totalFee pk2_25_24_24_0 125403357944418505 ≤ 128847286905650884 := by decide +kernel
end pk2_25_24_24_0_v
namespace pk2_25_24_8_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,0,3209302],
vx50,
![0,0,0,1049319515],
![0,71627181768,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,721317340648,24523279755,0],
![11788154413324,0,140566296932,1336860435],
![31434952562043,0,0,0],
![0,641241951230,0,0],
vx49] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx15
  | some i => match i.val with
    | 1 => ![720380539612,55813550442,13372966810,223247489]
    | 3 => ![1351180223773,70565490094,22168918930,181948469]
    | 4 => ![2045991869292,78614191994,25912421481,136457789]
    | 5 => vx15
    | 7 => vx15
    | 9 => ![3906825898184,162442424822,34863584488,382398191]
    | 10 => vx15
    | 12 => ![4082882118443,174328305977,40665036548,370871491]
    | 13 => vx15
    | 15 => ![3486888656964,165385505767,36467366519,422345251]
    | 16 => ![4993737244352,212634467197,55848642273,311236331]
    | 17 => ![4008497779760,159335679402,33160218840,375742051]
    | 18 => vx15
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt0,rt0,rt0,rt18,rt1,rt247,rt0,rt1,rt4,rt0,(294920248,835662),rt2,rt1,rt1,rt2,rt2,rt0,rt474,rt341,rt18,(212304613,1207912),rt342,rt343] [rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt50,rt50,rt50,rt22,rt50,rt50,rt50,rt22,rt50,rt579,rt475,rt475,rt342,rt343],
quote90 11901 70564696597 6402543848 250671290 991188 175336706 1489458 [rt1,rt0,rt0,rt0,rt1,rt3,rt2,rt4,rt1,rt3,rt1,rt2,rt0,rt17,rt11,rt0,rt3,rt0,rt11,(133096961,2007061),(79723742,3438648),rt0,rt0,(141636092,1878433),(151291352,1748814)] [rt216,rt216,rt216,rt216,rt216,rt216,rt216,rt216,rt216,rt216,rt216,rt418,rt418,rt418,rt216,rt418,rt418,rt418,rt2,rt418,(161733768,1629530),(146349230,1807437),(146349230,1807437),(141636092,1878433),(151291352,1748814)],
quote90 11901 78613385305 6092876818 202924386 1260898 201746141 1270660 [rt0,rt0,rt2,rt1,rt4,rt1,rt4,rt4,rt1,rt1,rt1,rt0,rt2,rt0,rt0,rt0,rt2,rt0,rt4,rt476,rt477,rt4,(225298866,1134510),rt344,rt345] [rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt51,rt51,rt51,rt36,rt51,rt51,rt51,rt36,rt51,rt2,rt478,rt478,rt344,rt345],
quote90 11901 150900926971 3117429168 251014179 989982 0 0 [rt2,rt2,rt1,rt1,rt2,rt2,rt0,rt41,rt2,rt11,rt2,rt11,rt0,rt17,rt2,rt0,rt1,rt1,rt0,rt57,rt43,rt1,rt82,rt28,rt26] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt3,rt10,rt10,rt10,rt6,rt10,rt10,rt10,rt6,rt10,rt3,rt83,rt81,rt28,rt26],
quote90 11901 150900926971 2936134752 251014179 989982 0 0 [rt0,rt2,rt2,rt1,rt0,rt4,rt2,rt41,rt4,rt3,rt0,rt2,rt586,rt0,rt0,rt0,rt4,rt4,rt0,rt57,rt43,rt4,rt82,rt28,rt26] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt10,rt10,rt10,rt6,rt10,rt10,rt10,rt6,rt10,rt53,rt83,rt81,rt28,rt26],
quote90 11901 162441639521 2612842746 319849328 748042 0 0 [rt1,rt0,rt2,rt0,rt0,rt4,rt2,(242108167,1039559),rt4,rt2,rt4,rt0,rt1,rt1,rt1,rt2,rt4,rt1,rt18,(124477269,2156191),(71537864,3850130),rt18,rt0,(140305238,1898480),(150380869,1759214)] [rt194,rt194,rt194,rt194,rt194,rt194,rt194,rt194,rt194,rt194,rt194,rt419,rt419,rt419,rt194,rt419,rt419,rt419,rt194,rt419,(145127260,1825844),(142296145,1868490),(144194307,1839898),(140305238,1898480),(150380869,1759214)],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt1,rt3,rt1,rt0,rt2,rt1,rt2,rt41,rt4,rt1,rt61,rt0,rt4,rt4,rt1,rt2,rt3,rt0,rt0,rt57,rt43,rt4,rt1,rt28,rt26] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt10,rt10,rt10,rt6,rt10,rt10,rt10,rt6,rt10,rt53,rt83,rt81,rt28,rt26],
quote90 11901 174327511093 1447421269 250671290 991188 0 0 [rt1,rt0,rt0,rt2,rt1,rt0,rt0,rt1,rt2,rt3,rt0,rt3,rt2,rt2,rt8,rt4,rt2,rt2,rt8,(140371658,1897480),rt132,rt1,rt2,rt587,rt588] [rt125,rt125,rt125,rt125,rt125,rt125,rt125,rt125,rt2,rt2,rt125,rt420,rt420,rt420,rt3,rt420,rt420,rt420,rt125,rt420,(151667231,1744520),(143892330,1844447),(148167904,1784493),rt587,rt588],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt0,rt18,rt0,rt1,rt0,rt472,rt4,rt41,rt2,rt1,rt1,rt4,rt1,rt1,rt0,rt4,rt2,rt0,rt2,rt57,rt43,rt4,rt0,rt28,rt26] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt10,rt10,rt10,rt6,rt10,rt10,rt10,rt6,rt10,rt53,rt83,rt81,rt28,rt26],
quote90 11901 165384707887 1174962601 250671290 991188 0 0 [rt1,rt1,rt2,rt1,rt2,rt0,rt2,rt1,rt8,rt2,rt2,rt1,rt0,rt11,rt2,rt3,rt0,rt0,rt2,rt509,rt43,rt3,(219821241,1165452),rt28,rt26] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt60,rt60,rt60,rt6,rt60,rt60,rt60,rt6,rt60,rt3,rt83,(145292788,1823351),rt28,rt26],
quote90 0 212633680640 0 170456489 1529890 0 0 [rt4,rt0,rt0,rt0,rt4,rt4,rt0,rt18,rt0,rt4,rt18,rt2,rt18,rt2,rt0,rt0,rt0,rt2,rt0,(181970578,1434497),(91440291,2983638),rt1,rt1,(143540960,1849739),(152594538,1733927)] [rt195,rt195,rt195,rt195,rt195,rt195,rt195,rt195,rt195,rt195,rt195,rt2,rt2,rt2,rt195,rt2,rt2,rt2,rt195,rt2,rt2,(152150461,1739000),(158567634,1665696),(143540960,1849739),(152594538,1733927)],
quote90 11901 159334872230 2593862679 202924386 1260898 0 0 [rt3,rt3,rt8,rt0,rt2,rt0,rt2,(230279238,1106377),rt1,rt2,rt17,rt2,rt2,rt2,rt11,rt0,rt17,rt17,rt8,(119810513,2245820),(73399577,3748472),rt2,(216394146,1184811),(140607914,1893921),rt26] [rt196,rt196,rt196,rt196,rt196,rt196,rt196,rt196,rt196,rt196,rt196,rt421,rt421,rt421,rt196,rt421,rt421,rt421,rt196,rt421,(148904077,1776084),(143027618,1857472),(143027618,1857472),(140607914,1893921),rt26],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt3,rt2,rt0,rt4,rt3,rt472,rt0,rt41,rt0,rt0,rt0,rt4,rt4,rt0,rt1,rt1,rt1,rt0,rt1,rt57,rt43,rt1,rt1,rt28,rt26] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt10,rt10,rt10,rt6,rt10,rt10,rt10,rt6,rt10,rt53,rt83,rt81,rt28,rt26],
quote90 11901 150900926971 3311689297 250671290 991188 0 0 [rt3,rt3,rt0,rt2,rt4,rt4,rt4,rt0,rt0,rt1,rt61,rt1,rt586,rt0,rt2,rt1,rt2,rt1,rt0,rt57,rt43,rt4,rt82,rt28,rt26] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt10,rt10,rt10,rt6,rt10,rt10,rt10,rt6,rt10,rt53,rt83,rt81,rt28,rt26]]
private theorem success : checkAll pk2_25_24_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨44800066584126104,63379950307450432,61393377413250968,74064617982465632,57066032117255312,69210844311697224,70489669295931360,76725838336263648⟩,⟨44800062985246312,57804437129085944,56867925406428032,66864620242016880,53876877479761928,63548280411451888,64238879172702096,70902602796141296⟩,⟨34370653866298132,45556183288289888,51588234721067920,59676308151988368,44015028840827112,56873721975963424,56195332681405064,62930917762065664⟩,⟨26715745735391468,42954895175222592,50705801655612392,57795358641495800,44015026639850920,53883326022629952,56195330480428872,61364500426052128⟩,⟨24971087655256644,41794953810487048,48040237767665640,55567403396631344,42232297170215656,52365338835843256,54356123875117120,59801069017646576⟩,⟨22204511070207148,40572513685267248,44771855355200720,53845845715541848,36653891837872920,49524317535100304,51855509242209912,58227273627925624⟩,⟨16990027663039650,34247148064089424,38324038858418568,50053461291536544,31252842064109292,45754739794193184,45350269132493424,54402534521793728⟩,⟨16265658547636300,30103827654510312,35920088376137996,47237303797334992,30246329030926324,42272929722864616,45350266674681504,52229144336480800⟩,⟨8051637720,15401465648716850,31989201920412100,43810608078744496,19402651070124756,35178729359591868,40340963899079368,49001883068926712⟩,⟨6674032328,13511714872696840,31989200542806708,42360127417908136,19402649692519364,33243012854444500,40340962521473976,47939192222628400⟩,⟨6573889128,13511714772553640,31989200442663508,42360127317764936,19402649592376164,33243012754301300,40340962421330776,47939192122485200⟩,⟨4012586120,11574719077875652,16243779145126980,40873383491150176,19402647031073156,31258902187267764,35646422163614012,46849932855771944⟩,⟨3906389544,11574718971679076,16243779038930404,27818494104219936,18478711543043860,30321560028242992,34722486675584724,46565335160783856⟩]
private theorem credit : claim92 pk2_25_24_8_0 mn introIndices startCap (flat92 78748675531300912) qs92 = true := by decide +kernel
private theorem amount : price pk2_25_24_8_0 lg 78748675531300912 ≤ 126281320495109372 := by decide +kernel
theorem cert : Cert pk2_25_24_8_0 vx1 126281320495109372 := approve _ lg mn tickets _ success 78748675531300912 qs92 credit amount
theorem total : totalFee pk2_25_24_8_0 126281320495109372 ≤ 129725249456341751 := by decide +kernel
end pk2_25_24_8_0_v
namespace pk2_25_25_24_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx48,
vx50,
vx0,
![0,71627181768,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,564726199782,129555959323,0],
![5935750327145,0,0,1949942054],
![35845079699912,91501519021,29264901504,0],
![0,485481468736,0,0],
![26838815956500,220850104339,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx16
  | some i => match i.val with
    | 1 => ![720380539612,55813554704,13372967241,223247610]
    | 3 => ![1043402300022,77974992854,25646871401,189376404]
    | 4 => ![2045991869292,78614205784,25912421061,128337114]
    | 5 => vx16
    | 7 => vx16
    | 9 => ![3895224869363,162610398242,34955671879,374080418]
    | 10 => vx16
    | 12 => ![4037585206913,174900764072,40933725099,361320242]
    | 13 => vx16
    | 15 => ![3580373569443,164730466037,36118062998,411295154]
    | 16 => ![4945366968897,215884586135,56980847899,290465458]
    | 17 => ![3960796516823,157291654891,31995765782,368204192]
    | 18 => vx16
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt3,rt1,rt2,rt2,rt1,rt4,rt247,rt1,rt0,rt4,rt0,rt4,rt1,rt0,rt0,rt0,rt0,rt1,rt474,rt341,(212347173,1207671),rt1,rt483,rt484] [rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt50,rt50,rt50,rt22,rt50,rt50,rt50,rt22,rt50,rt579,(115602439,2326639),(136030984,1962865),rt483,rt484],
quote90 11901 77974196825 6117469097 202924386 1260898 179217148 1457309 [rt0,rt4,rt0,rt3,rt2,rt2,rt0,(288109137,859602),rt1,rt3,rt0,rt42,rt3,rt17,rt11,rt1,rt2,rt0,rt3,(142625597,1863528),(74088022,3710880),rt2,(218527607,1172759),(136426200,1956911),(147995398,1786463)] [rt240,rt240,rt240,rt240,rt240,rt240,rt240,rt240,rt2,rt240,rt240,rt8,rt8,rt8,rt240,rt8,rt8,rt8,rt2,rt8,rt2,(121525303,2212886),(144437767,1836230),(136426200,1956911),(147995398,1786463)],
quote90 11901 78613385305 6092876818 250671290 991188 201746141 1270660 [rt3,rt1,rt1,rt1,rt1,rt4,rt4,rt4,rt0,rt1,rt0,rt2,rt2,rt2,rt2,rt0,rt1,rt0,rt0,rt476,rt477,(241490458,1043048),rt1,rt580,rt581] [rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt51,rt51,rt51,rt36,rt51,rt51,rt51,rt36,rt51,rt2,(121926329,2205184),(144619651,1833491),rt580,rt581],
quote90 11901 150900926971 3117429168 250671290 991188 0 0 [rt0,rt2,rt1,rt3,rt3,rt1,rt0,rt41,rt2,rt8,rt0,rt3,rt2,rt3,rt0,rt3,rt0,rt0,rt1,rt57,rt43,rt1,rt48,rt20,rt21] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt10,rt10,rt10,rt6,rt10,rt10,rt10,rt6,rt10,rt53,rt192,rt40,rt20,rt21],
quote90 11901 150900926971 2936134752 202924386 1260898 0 0 [rt1,rt0,rt0,rt4,rt2,rt4,rt3,rt41,rt2,rt3,rt61,rt0,rt4,rt2,rt0,rt3,rt2,rt1,rt1,rt57,rt43,rt251,rt48,rt20,rt21] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt10,rt10,rt10,rt6,rt10,rt10,rt10,rt6,rt10,rt53,rt192,rt40,rt20,rt21],
quote90 11901 162609596894 2606124587 320694163 745073 0 0 [rt3,rt1,rt2,rt1,rt1,rt4,rt2,rt576,rt4,rt0,rt4,rt3,(308557095,787732),rt4,rt2,rt0,rt1,rt0,rt1,rt508,rt408,rt1,rt1,rt582,rt583] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt59,rt59,rt59,rt2,rt59,rt59,rt59,rt2,rt59,rt479,(118012901,2280344),(139963759,1903624),rt582,rt583],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt0,rt3,rt2,rt0,rt0,rt1,rt0,rt41,rt1,rt2,rt0,rt1,rt586,rt1,rt4,rt0,rt0,rt2,rt0,rt57,rt43,rt251,rt48,rt20,rt21] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt10,rt10,rt10,rt6,rt10,rt10,rt10,rt6,rt10,rt53,rt192,rt40,rt20,rt21],
quote90 11901 174899930179 1422318147 250671290 991188 0 0 [rt2,rt1,rt1,rt1,rt0,rt2,rt1,rt4,rt1,rt2,rt0,rt2,rt8,rt8,rt3,rt1,rt1,rt1,rt8,(141107791,1886391),(73932195,3719389),rt2,rt1,rt584,rt585] [rt113,rt113,rt113,rt113,rt113,rt113,rt113,rt113,rt113,rt113,rt2,rt172,rt172,rt172,rt113,rt172,rt172,rt172,rt113,rt172,(149984586,1763741),(121421697,2214876),(144058316,1841946),rt584,rt585],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt0,rt4,rt3,rt0,rt2,rt4,rt0,rt41,rt0,rt2,rt61,rt1,rt4,rt1,rt0,rt1,rt2,rt1,rt1,rt57,rt43,rt251,rt48,rt20,rt21] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt10,rt10,rt10,rt6,rt10,rt10,rt10,rt6,rt10,rt53,rt192,rt40,rt20,rt21],
quote90 11901 164729682020 1206248823 250671290 991188 0 0 [rt0,rt0,rt0,rt3,rt2,rt1,rt0,(250819824,990666),rt3,rt2,rt1,rt0,rt0,rt3,rt0,rt8,rt2,rt0,rt3,(127914196,2090182),(65560194,4209457),rt2,rt1,(135039752,1977796),(147046882,1797298)] [rt197,rt197,rt197,rt197,rt197,rt197,rt197,rt197,rt197,rt197,rt197,rt422,rt422,rt422,rt197,rt422,rt422,rt422,rt197,rt422,(133000496,2008514),(115855312,2321783),(140759917,1891631),(135039752,1977796),(147046882,1797298)],
quote90 0 215883739296 0 250671290 991188 0 0 [rt4,rt0,rt1,rt2,rt4,rt4,rt0,rt1,rt1,rt1,rt4,rt1,rt4,rt1,rt0,rt2,rt2,rt1,rt0,(185072509,1408798),(90554583,3014324),(239219039,1055879),rt1,(139103321,1916585),(149826909,1765542)] [rt198,rt198,rt198,rt198,rt198,rt198,rt198,rt198,rt198,rt198,rt198,rt423,rt423,rt423,rt198,rt423,rt423,rt423,rt198,rt423,(183706051,1420119),(132473608,2016451),(155049496,1705884),(139103321,1916585),(149826909,1765542)],
quote90 11901 157290808911 2677409165 250671290 991188 0 0 [rt11,rt3,rt3,rt2,rt2,rt0,rt0,(222192760,1152056),rt0,rt1,rt2,rt3,rt3,rt0,rt17,rt2,rt8,rt3,rt11,(116620231,2307092),(72526118,3796167),rt3,rt2,(136172267,1960737),(147821674,1788448)] [rt199,rt199,rt199,rt199,rt199,rt199,rt199,rt199,rt199,rt199,rt199,rt424,rt424,rt424,rt199,rt424,rt424,rt424,rt199,rt424,(147132109,1796325),(116537704,2308677),(137936426,1934162),(136172267,1960737),(147821674,1788448)],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt2,rt2,rt1,rt4,rt2,rt1,rt1,rt41,rt1,rt2,rt1,rt4,rt1,rt4,rt18,rt1,rt0,rt1,rt0,rt57,rt43,rt251,rt48,rt20,rt21] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt10,rt10,rt10,rt6,rt10,rt10,rt10,rt6,rt10,rt53,rt192,rt40,rt20,rt21],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt2,rt0,rt0,rt0,rt4,rt1,rt4,rt41,rt1,rt1,rt61,rt0,rt4,rt1,rt1,rt2,rt1,rt3,rt1,rt57,rt43,rt251,rt48,rt20,rt21] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt10,rt10,rt10,rt6,rt10,rt10,rt10,rt6,rt10,rt53,rt192,rt40,rt20,rt21]]
private theorem success : checkAll pk2_25_25_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨41516362261409024,60096245984733328,58109673090533872,70780913659748536,53782327794538216,65927139988980136,67205964973214264,73442134013546544⟩,⟨41516359445647608,54520733589487224,53584221866829320,63580916702418168,50593173940163208,60264576871853168,60955175633103392,67618899256542568⟩,⟨31086950026578320,42272479448570080,48304530881348128,56392604312268592,40731325001107304,53590018136243616,52911628841685280,59647213922345856⟩,⟨23432035495830420,39671184935661552,47422091416051352,54511648401934776,40731316400289880,50599615783068912,52911620240867856,58080790186491088⟩,⟨21687371233392532,38511237388622944,44756521345801528,52283686974767256,38948580748351552,49081622413979152,51072407453253024,56517352595782480⟩,⟨18947262601400636,37331420941864600,41477551043989584,50562128787874904,33370174910205964,46227485473813552,48571792314542960,54943556700258672⟩,⟨13706301780395324,30914708827999956,35040312975774232,46781913747253456,27969116181464944,42471013911548864,42066543249849088,51118808639149400⟩,⟨13073068259783114,26783082864188512,32613576968424908,43962831015239016,26962601847185220,38989202539123504,42066539490940384,48945417152739688⟩,⟨17085050800,15041017045094038,28705473631790772,40526879790123144,21914363703895832,31986335947949200,37057235610458040,45718154780305376⟩,⟨16486178528,13195494978731800,28705473032918500,39076399908019904,21914363105023560,30750510533855652,37057235011585768,44655464712740184⟩,⟨16336970776,13195494829524048,28705472883710748,39076399758812152,21914362955815808,30750510384647900,37057234862378016,44655464563532432⟩,⟨11810050336,11303830798426392,14663544255272974,37589653966579976,17898426342844516,29483785422125656,32561958788067152,43566203331201744⟩,⟨11706344920,11303830694720976,14663544151567558,25967363139943616,17046120785196518,28618073193482180,31709653230419152,43281605638704816⟩]
private theorem credit : claim92 pk2_25_25_24_0 mn introIndices startCap (flat92 75464973049039264) qs92 = true := by decide +kernel
private theorem amount : price pk2_25_25_24_0 lg 75464973049039264 ≤ 122119638750181983 := by decide +kernel
theorem cert : Cert pk2_25_25_24_0 vx1 122119638750181983 := approve _ lg mn tickets _ success 75464973049039264 qs92 credit amount
theorem total : totalFee pk2_25_25_24_0 122119638750181983 ≤ 125525628051352662 := by decide +kernel
end pk2_25_25_24_0_v
namespace pk2_25_25_8_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,1174699367,0,1052528817],
vx0,
vx50,
![0,70452482401,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,720221668177,165089576686,1336860435],
![11788154413324,0,0,0],
![31434952562043,0,0,0],
![0,642337623701,0,0],
vx49] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx17
  | some i => match i.val with
    | 1 => ![720380539612,55813550442,13372966810,223247489]
    | 3 => ![1080189267612,76994385299,25186580155,199690389]
    | 4 => ![2045991869292,78614191994,25912421482,136457789]
    | 5 => vx17
    | 7 => vx17
    | 9 => ![3895224869363,162610398242,34955671760,383157391]
    | 10 => vx17
    | 12 => ![3895224869363,176184272817,41530634840,383157391]
    | 13 => vx17
    | 15 => ![3486888656964,165385505767,36467366520,422345251]
    | 16 => ![4738683928556,229771875013,61818682420,327935811]
    | 17 => ![4035262483443,157243553136,31963455088,373990051]
    | 18 => vx17
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt0,rt1,rt0,rt2,rt1,rt4,rt247,rt0,rt1,rt1,rt3,(294920248,835662),rt2,rt3,rt1,rt0,rt1,rt1,rt474,rt341,rt4,(212304613,1207912),rt342,rt343] [rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt50,rt50,rt50,rt22,rt50,rt50,rt50,rt22,rt50,rt579,rt475,rt475,rt342,rt343],
quote90 11901 76993583770 6155197421 250671290 991188 170456489 1529890 [rt1,rt0,rt0,rt0,rt1,rt0,rt2,rt1,rt2,rt11,rt2,rt11,rt1,rt0,rt3,rt0,rt1,rt1,rt3,(141364526,1882524),rt132,rt0,rt2,rt587,rt588] [rt125,rt125,rt125,rt125,rt125,rt125,rt125,rt125,rt3,rt2,rt3,rt425,rt425,rt425,rt2,rt425,rt425,rt425,rt125,rt425,rt2,(143892330,1844447),(148416121,1781658),rt587,rt588],
quote90 11901 78613385305 6092876818 170456489 1529890 201746141 1270660 [rt4,rt2,rt3,rt1,rt18,rt1,rt0,rt4,rt0,rt2,rt3,rt0,rt0,rt2,rt0,rt0,rt0,rt1,rt4,rt476,rt477,rt1,(225298866,1134510),rt344,rt345] [rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt51,rt51,rt51,rt36,rt51,rt51,rt51,rt36,rt51,(187544007,1388322),rt478,rt478,rt344,rt345],
quote90 11901 150900926971 3117429168 250671290 991188 0 0 [rt2,rt2,rt3,rt0,rt4,rt0,rt3,rt41,rt11,rt3,rt1,rt2,rt0,rt8,rt3,rt2,rt3,rt2,rt1,rt57,rt43,rt1,rt1,rt28,rt26] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt10,rt10,rt10,rt6,rt10,rt10,rt10,rt6,rt10,rt53,rt83,rt81,rt28,rt26],
quote90 11901 150900926971 2936134752 202924386 1260898 0 0 [rt0,rt0,rt4,rt18,rt2,rt4,rt3,rt41,rt0,rt0,rt61,rt0,rt4,rt2,rt0,rt3,rt1,rt4,rt1,rt57,rt43,rt1,rt82,rt28,rt26] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt10,rt10,rt10,rt6,rt10,rt10,rt10,rt6,rt10,rt53,rt83,rt81,rt28,rt26],
quote90 11901 162609596894 2606124587 320694163 745073 0 0 [rt0,rt2,rt1,rt0,rt1,rt18,rt0,rt1,rt4,rt2,rt4,rt0,rt4,rt1,rt1,rt1,rt4,rt0,rt4,rt508,rt408,rt4,(218254719,1174301),rt346,rt347] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt59,rt59,rt59,rt2,rt59,rt59,rt59,rt2,rt59,rt479,(142190965,1870075),(144257380,1838948),rt346,rt347],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt1,rt0,rt0,rt2,rt1,rt4,rt0,rt41,rt0,rt1,rt61,rt0,rt4,rt4,rt4,rt1,rt1,rt0,rt0,rt57,rt43,rt1,rt1,rt28,rt26] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt10,rt10,rt10,rt6,rt10,rt10,rt10,rt6,rt10,rt53,rt83,rt81,rt28,rt26],
quote90 11901 176183469022 1366029264 250671290 991188 0 0 [rt0,rt1,rt0,rt2,rt0,rt1,rt1,(288407128,858554),rt0,rt2,rt2,rt17,rt8,rt11,rt8,rt0,rt1,rt2,rt0,(142743160,1861757),rt408,rt0,rt3,rt346,rt347] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt426,rt426,rt426,rt3,rt426,rt426,rt426,rt2,rt426,rt479,(142190965,1870075),(148760780,1777720),rt346,rt347],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt3,rt1,rt2,rt4,rt3,rt4,rt4,rt41,rt0,rt1,rt1,rt18,rt4,rt0,rt0,rt4,rt0,rt0,rt0,rt57,rt43,rt4,rt82,rt28,rt26] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt10,rt10,rt10,rt6,rt10,rt10,rt10,rt6,rt10,rt53,rt83,rt81,rt28,rt26],
quote90 11901 165384707887 1174962601 202924386 1260898 0 0 [rt1,rt1,rt3,rt0,rt2,rt0,rt2,rt4,rt17,rt3,rt2,rt3,rt1,rt3,rt2,rt11,rt2,rt0,rt0,rt509,rt43,rt0,(219821241,1165452),rt28,rt26] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt60,rt60,rt60,rt6,rt60,rt60,rt60,rt6,rt60,rt53,rt83,(145292788,1823351),rt28,rt26],
quote90 0 229771020006 0 327800896 720094 0 0 [rt1,rt1,rt4,rt2,rt1,rt18,rt3,rt4,rt2,rt2,rt1,rt0,rt4,rt0,rt1,rt2,rt1,rt0,rt2,(198326851,1298988),(86770011,3146659),rt4,(246092035,1017055),rt480,rt481] [rt54,rt54,rt54,rt54,rt54,rt54,rt54,rt54,rt54,rt0,rt54,rt116,rt116,rt116,rt54,rt116,rt116,rt116,rt54,rt116,(176028375,1483727),(149838059,1765415),(162656703,1618987),rt480,rt481],
quote90 11901 157242747592 2679373563 293242637 841559 0 0 [rt8,rt3,rt42,rt2,rt0,rt0,rt0,(221968380,1153323),rt2,rt0,rt11,rt3,rt3,rt0,rt8,rt0,rt3,rt2,rt3,(116531709,2308792),(73889665,3721711),rt0,(215153976,1191816),(140687592,1892721),(150642451,1756226)] [rt354,rt354,rt354,rt354,rt354,rt354,rt354,rt354,rt511,rt511,rt511,rt427,rt427,rt427,rt511,rt427,rt427,rt427,rt511,rt427,(149898306,1764726),(142207917,1869819),(142207917,1869819),(140687592,1892721),(150642451,1756226)],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt2,rt2,rt2,rt4,rt0,rt1,rt0,rt41,rt1,rt0,rt1,rt1,rt586,rt4,rt4,rt1,rt0,rt3,rt1,rt57,rt43,rt4,rt82,rt28,rt26] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt10,rt10,rt10,rt6,rt10,rt10,rt10,rt6,rt10,rt53,rt83,rt81,rt28,rt26],
quote90 11901 150900926971 3311689297 251014179 989982 0 0 [rt0,rt2,rt0,rt0,rt4,rt4,rt4,rt41,rt3,rt3,rt1,rt0,rt1,rt0,rt0,rt1,rt2,rt0,rt1,rt57,rt43,rt4,rt1,rt28,rt26] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt10,rt10,rt10,rt6,rt10,rt10,rt10,rt6,rt10,rt53,rt83,rt81,rt28,rt26]]
private theorem success : checkAll pk2_25_25_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨41516328547971632,60096212271295968,58109639377096496,70780879946311168,53782294081100840,65927106275542752,67205931259776896,73442100300109184⟩,⟨41516322778429976,54520696922269616,53584185199611688,63580880035200544,50593137272945584,60264540204635560,60955138965885768,67618862589324968⟩,⟨31086913659366208,42272443081357968,48304494514135992,56392567945056464,40731288633895184,53589981769031496,52911592474473152,59647177555133744⟩,⟨23432005528159956,39671154967991088,47422061448380896,54511618434264312,40731286432619416,50599585815398448,52911590273197384,58080760218820624⟩,⟨21687347447734076,38511213602964488,44756497560143080,52283663189108792,38948556962693096,49081598628320704,51072383667594576,56517328810124032⟩,⟨17958928743683144,37331398456988400,41872853108249912,50562106302998720,33370152425329780,46227462988937440,48571769829666768,54943534215382512⟩,⟨13376622376466508,31018857896554688,35040302760724660,46781903532203880,27969105966414588,42471003696499320,42066533034799512,51118798424099856⟩,⟨13376620361502676,26783074393084836,32537678354114140,43962822544134312,26962593376080532,38989194068018640,42066531019835680,48945408681635008⟩,⟨9718498104,15041009678541342,28705466265238052,40526872423570632,17898424251292284,33314044903723516,37057228243905320,45718147413752688⟩,⟨8340643576,13195486833196848,28705464887383524,39076391762485112,17898422873437756,31422556329251656,37057226866050792,44655456567205232⟩,⟨6371353024,13195484863906296,28705462918092972,39076389793194560,17898420904147204,31422554359961104,37057224896760240,44655454597914680⟩,⟨3458575400,11303822446951456,14663535903798038,37589645615105176,17898417991369580,29483777070650716,32561950436592216,43566194979726800⟩,⟨3352370072,11303822340746128,14663535797592710,25967354785968768,17046112431221670,28618064839507324,31709644876444304,43281597284729968⟩]
private theorem credit : claim92 pk2_25_25_8_0 mn introIndices startCap (flat92 75464937495146448) qs92 = true := by decide +kernel
private theorem amount : price pk2_25_25_8_0 lg 75464937495146448 ≤ 122997582458935516 := by decide +kernel
theorem cert : Cert pk2_25_25_8_0 vx1 122997582458935516 := approve _ lg mn tickets _ success 75464937495146448 qs92 credit amount
theorem total : totalFee pk2_25_25_8_0 122997582458935516 ≤ 126403571760106195 := by decide +kernel
end pk2_25_25_8_0_v
namespace pk2_28_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,13123709961,1651183765,111669208],
![0,154810373311,0,1562242865],
vx0,
![110282368806,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,69156709910,24953743,0],
![12811998293611,537220888141,141531708378,1269341994],
![5035123445619,659874792323,51422052335,0],
![30054405365728,0,0,0],
vx31] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx18
  | some i => match i.val with
    | 1 => ![720380400232,55813597498,13372966758,223247919]
    | 3 => ![1433907814571,71743744632,20727126827,147200581]
    | 4 => ![1073239900602,68528737533,17022420627,165899617]
    | 5 => vx18
    | 7 => vx18
    | 9 => ![2580960863430,136565374462,29628438670,447104716]
    | 10 => vx18
    | 12 => ![3593975759322,157425835480,36398235251,318218066]
    | 13 => vx18
    | 15 => ![3223350133146,148527602353,32591245092,360347634]
    | 16 => ![4482456885255,184455799738,45524527379,245945762]
    | 17 => ![3421823726255,141821578185,34629923392,402031250]
    | 18 => vx18
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt2,rt1,rt0,rt2,rt4,rt1,rt133,rt0,rt0,rt165,rt3,rt3,rt2,rt3,rt4,(186327591,1398400),rt3,rt2,(75551968,3636597),(49203581,5658017),rt4,(228554528,1116120),rt458,rt459] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt117,rt117,rt117,rt486,rt117,rt117,rt117,rt486,rt117,(61065039,4532027),(115809627,2322660),(151065115,1751398),rt458,rt459],
quote90 11901 71742963012 6357210965 250671290 991188 179202845 1457427 [rt0,rt0,rt2,rt2,rt1,rt1,rt2,(231107334,1101700),rt2,rt2,rt0,rt8,rt3,rt3,rt17,rt2,rt2,rt0,rt17,(95700350,2841707),(62268977,4441229),rt2,(236175419,1073071),rt589,rt590] [rt97,rt97,rt97,rt97,rt97,rt97,rt97,rt97,rt2,rt3,rt3,rt98,rt98,rt98,rt3,rt98,rt98,rt98,rt11,rt98,rt98,(120881627,2225248),(156102211,1693859),rt589,rt590],
quote90 11901 68527953159 6480905966 170456489 1529890 168538756 1551796 [rt1,rt3,rt3,rt1,rt4,rt4,rt4,(205380209,1247026),rt0,rt1,rt2,rt0,rt0,rt1,rt1,rt0,rt0,rt0,rt0,(85550471,3196412),(55664790,4983933),rt4,(232336345,1094757),rt591,rt592] [rt62,rt62,rt62,rt62,rt62,rt62,rt62,rt62,rt62,rt62,rt62,rt99,rt99,rt99,rt487,rt99,rt99,rt99,rt487,rt99,rt99,(118344157,2273982),(153564741,1722845),rt591,rt592],
quote90 11901 134544546632 3767153075 226922810 1125337 0 0 [rt2,rt1,rt0,rt0,rt0,rt2,rt0,rt37,rt3,rt3,rt0,rt3,rt0,rt8,rt1,rt0,rt0,rt2,rt1,rt130,rt131,rt0,rt3,rt39,rt38] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt19,rt19,rt19,rt78,rt19,rt19,rt19,rt78,rt19,rt19,rt217,rt128,rt39,rt38],
quote90 11901 134544546632 3604922226 202924386 1260898 0 0 [rt0,rt1,rt1,rt1,rt3,rt4,rt2,rt37,rt0,rt3,rt0,rt0,(203481957,1257749),rt3,rt0,rt0,rt0,rt428,rt0,rt130,rt131,rt4,rt260,rt39,rt38] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt19,rt19,rt19,rt78,rt19,rt19,rt19,rt78,rt19,rt19,rt217,rt128,rt39,rt38],
quote90 11901 136564509477 3647907074 271820467 916853 0 0 [rt0,rt2,rt1,rt2,rt4,rt4,rt2,rt457,rt18,rt1,rt0,rt0,rt2,rt4,rt2,rt2,rt0,rt0,rt4,(85697540,3190412),(49279337,5649021),rt4,(232391972,1094443),rt460,rt461] [rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt100,rt100,rt100,rt488,rt100,rt100,rt100,rt488,rt100,rt100,(115835718,2322159),(153601508,1722425),rt460,rt461],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt1,rt0,rt2,rt0,rt0,rt4,rt1,rt37,rt4,rt2,rt120,rt0,rt2,rt4,(231454153,1099741),rt2,rt512,rt428,rt0,rt130,rt131,rt4,rt1,rt39,rt38] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt19,rt19,rt19,rt78,rt19,rt19,rt19,rt78,rt19,rt19,rt217,rt128,rt39,rt38],
quote90 11901 157425035721 2188669945 202924386 1260898 0 0 [rt1,rt3,rt0,rt1,rt3,rt2,rt0,rt1,rt0,rt8,rt0,rt11,rt2,rt17,rt2,rt2,rt1,rt0,rt8,(104244926,2595526),(67828647,4068219),rt1,rt0,(153629796,1722102),(158790696,1663148)] [rt0,rt0,rt0,rt0,rt0,rt0,rt0,rt0,rt3,rt8,rt3,rt355,rt355,rt355,rt17,rt355,rt355,rt355,rt8,rt355,rt355,(123017771,2184222),(158238355,1669458),(153629796,1722102),(158790696,1663148)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt4,rt0,rt1,rt3,rt258,rt18,rt37,rt4,rt1,rt0,rt4,(203481957,1257749),rt4,rt1,rt1,rt512,rt0,rt0,rt130,rt131,rt1,rt260,rt39,rt38] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt19,rt19,rt19,rt78,rt19,rt19,rt19,rt78,rt19,rt19,rt217,rt128,rt39,rt38],
quote90 11901 148526704001 1980157147 250671290 991188 0 0 [rt0,rt0,rt1,rt1,rt0,rt3,rt1,(226328030,1128697),rt11,rt17,rt0,rt0,rt1,rt3,rt2,rt2,rt0,rt0,rt1,(93814817,2901371),(61042123,4533839),rt2,(235462238,1077100),rt593,rt38] [rt143,rt143,rt143,rt143,rt143,rt143,rt143,rt143,rt513,rt513,rt2,rt144,rt144,rt144,(161247580,1635083),rt144,rt144,rt144,(161247580,1635083),rt144,rt144,(120410243,2234302),(155630827,1699244),rt593,rt38],
quote90 0 184455011816 0 202924386 1260898 0 0 [rt18,rt1,rt1,rt2,rt4,rt0,rt1,rt4,rt1,rt2,rt0,rt2,rt0,rt0,rt3,rt1,rt4,rt1,rt4,(129248467,2065032),(84097616,3255683),rt1,(248864603,1001393),rt594,rt595] [rt101,rt101,rt101,rt101,rt101,rt101,rt101,rt101,rt1,rt0,rt1,rt102,rt102,rt102,rt3,rt102,rt102,rt102,rt2,rt102,rt102,(129268656,2064728),(164489240,1598054),rt594,rt595],
quote90 11901 141820673658 3309716116 250671290 991188 0 0 [rt2,rt2,rt11,rt3,rt2,rt2,rt3,(240485518,1048725),rt3,rt1,rt8,rt1,rt11,rt0,rt8,rt1,rt8,rt8,rt2,(99400237,2734422),(64676369,4271697),rt4,(237574858,1065166),(153117301,1727956),(158440081,1667153)] [rt145,rt145,rt145,rt145,rt145,rt145,rt145,rt145,rt596,rt596,rt596,rt146,rt146,rt146,rt3,rt146,rt146,rt146,rt0,rt146,rt146,(117845755,2283555),(157027182,1683293),(153117301,1727956),(158440081,1667153)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt0,rt0,rt4,rt1,rt4,rt0,rt37,rt4,rt2,rt2,rt1,rt0,rt1,rt1,rt1,rt0,rt428,rt0,rt130,rt131,rt1,rt260,rt39,rt38] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt19,rt19,rt19,rt78,rt19,rt19,rt19,rt78,rt19,rt19,rt217,rt128,rt39,rt38],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt1,rt0,rt0,rt4,rt0,rt4,rt37,rt0,rt3,rt120,rt2,rt3,rt2,rt1,rt4,rt0,rt0,rt1,rt130,rt131,(273521814,910873),rt260,rt39,rt38] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt19,rt19,rt19,rt78,rt19,rt19,rt19,rt78,rt19,rt19,rt217,rt128,rt39,rt38]]
private theorem success : checkAll pk2_28_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨39421786681945088,58001670405269400,56015097511069944,68686338080284616,51687752215074288,63832564409516216,65111389393750344,71347558434082624⟩,⟨39421785717378592,52426159861218224,51489648138560304,61486342974149152,48498600211894200,58170003143584168,58860601904834376,65524325528273560⟩,⟨35264932742382224,45300442278998536,46209958155445440,54298031586365912,44573491067444984,52518666891284224,50817056115782576,57552641196443184⟩,⟨28243107423370952,42966599055424720,46209954358991696,52417080480395776,41900701377675560,50670947786960888,50817052319328832,55986222264952096⟩,⟨26675078696416652,41914917405847840,44213634356952856,50856066958879224,40358612045590568,49463813615213008,49418967606870224,54701986197898944⟩,⟨20370525719852440,41444894458094992,42021313983661176,49738422349025648,35044855570458144,46112516752900248,47483203237995304,53494804560580480⟩,⟨18279656511808220,31041180081539940,35835373257883932,47368841729784992,30496866367777576,43839059006141160,42024914246518104,50440463775297608⟩,⟨16489655094869650,27977222837426408,33955596926830692,44599732213122640,29598853263511852,40635687043917880,42024912544787712,48419945520037400⟩,⟨15551022904,14913741397598166,30462407776047412,41275229553592328,17556488956550078,32808880861571860,37794066802584920,45788503908339712⟩,⟨12993236744,13083833827962282,30462405218261252,39948500397334400,17556486398763918,30937419174335176,37794064244798760,44807588822240080⟩,⟨12727602702,13083833562328240,30462404952627208,39948500131700360,17556486133129876,30937418908701136,37794063979164720,44807588556606040⟩,⟨7160119864,11208175357699434,15382865385095690,38588599800783960,17556480565647038,29019167733531508,32939338790622864,43802147647601896⟩,⟨7055787712,11208175253367282,15382865280763538,26591033478343108,16720457918194542,28171025135112112,32103316143170372,43553883360087936⟩]
private theorem credit : claim92 pk2_28_0_0_0 mn introIndices startCap (flat92 73370404951160224) qs92 = true := by decide +kernel
private theorem amount : price pk2_28_0_0_0 lg 73370404951160224 ≤ 120558324577345019 := by decide +kernel
theorem cert : Cert pk2_28_0_0_0 vx1 120558324577345019 := approve _ lg mn tickets _ success 73370404951160224 qs92 credit amount
theorem total : totalFee pk2_28_0_0_0 120558324577345019 ≤ 124181720919318698 := by decide +kernel
end pk2_28_0_0_0_v
namespace pk2_28_12_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,3007158594,0,30900631],
![0,149567257967,688090269,59948636],
vx0,
![18202020611,0,0,1789404050],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,736428061338,4206780103,205205912],
![18097868096800,0,190877014299,0],
![312115855114,20434076120,0,0],
![30036882738689,336918935679,0,0],
![26371851282980,187830983949,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx19
  | some i => match i.val with
    | 1 => ![720380425972,55813647808,13372966795,223248469]
    | 3 => ![1385128167495,70017698168,21672617188,190243709]
    | 4 => ![1046209498972,69780839626,17448981527,207070209]
    | 5 => vx19
    | 7 => vx19
    | 9 => ![2085257297479,124747008871,25525445161,487118514]
    | 10 => vx19
    | 12 => ![2903449286806,139062610001,35721824341,440595614]
    | 13 => vx19
    | 15 => ![2579014162806,138527223546,31678687221,456703794]
    | 16 => ![3827780666676,185293890310,47240926501,394703434]
    | 17 => ![3092958101806,130485314040,33876721081,460939254]
    | 18 => vx19
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt0,rt2,rt2,rt2,rt4,rt0,rt204,rt1,rt1,rt403,(264042535,944191),(156186146,1692900),(323104674,736600),rt0,rt2,(165918610,1581726),(141950605,1873695),rt0,(67276545,4102594),(36103674,7758649),rt4,(227605876,1121479),rt489,rt597] [rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt173,rt173,rt173,rt598,rt173,rt173,rt173,rt598,rt173,(54361563,5108424),rt489,(150438095,1758560),rt489,rt597],
quote90 11901 70016810613 6423623335 249768124 996289 173538977 1504352 [rt0,rt4,rt1,rt0,rt2,rt0,rt2,(223385494,1145318),rt2,rt2,rt0,rt3,rt2,rt17,rt3,rt0,rt0,rt0,rt8,(90015313,3033008),(48275867,5768182),rt2,(236206550,1072895),rt599,rt600] [rt147,rt147,rt147,rt147,rt147,rt147,rt147,rt147,rt8,rt3,(103239483,2623096),rt148,rt148,rt148,rt11,rt148,rt148,rt148,rt11,rt148,rt148,(153981003,1718090),(156122787,1693624),rt599,rt600],
quote90 11901 69780054000 6432732361 229591800 1110261 172762129 1510788 [rt1,rt2,rt1,rt8,rt4,rt4,rt4,(194054688,1334382),rt3,rt0,(160855393,1639563),rt0,(181996430,1434283),rt0,rt1,rt0,rt0,(165408419,1587554),rt4,(78443708,3499385),(42069928,6638077),rt18,(231829725,1097619),rt601,rt602] [rt114,rt114,rt114,rt114,rt114,rt114,rt114,rt114,rt114,rt114,rt114,rt149,rt149,rt149,rt603,rt149,rt149,rt149,rt603,rt149,rt149,(152532240,1734639),(153229886,1726670),rt601,rt602],
quote90 11901 123366550277 4211176221 211850218 1210478 0 0 [rt1,rt3,rt0,rt1,rt2,rt1,rt1,rt49,rt2,rt42,rt55,rt8,rt2,rt8,rt1,rt0,rt252,rt241,rt3,rt218,rt219,rt0,rt1,rt45,rt46] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt17,rt9,rt30,rt30,rt30,rt11,rt30,rt30,rt30,rt106,rt30,rt30,rt220,rt95,rt45,rt46],
quote90 11901 123366550277 4061973469 211850218 1210478 0 0 [rt0,rt3,rt2,rt1,rt0,rt1,rt0,rt49,rt1,rt2,rt55,rt3,rt242,rt0,rt2,rt2,rt252,rt241,rt2,rt218,rt219,rt1,rt1,rt45,rt46] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt30,rt30,rt30,rt106,rt30,rt30,rt30,rt106,rt30,rt30,rt220,rt95,rt45,rt46],
quote90 11901 124746126335 4120632867 234178324 1084352 0 0 [rt2,rt0,rt1,rt2,rt0,rt1,rt2,(177259976,1473524),rt0,rt0,rt2,rt0,(166623835,1573670),rt0,rt2,rt0,(177118447,1474696),(151436954,1747150),rt1,(71817849,3834842),(38516429,7264744),rt4,(229323571,1111776),rt604,rt605] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt490,rt490,rt490,rt150,rt150,rt150,rt606,rt150,rt150,rt150,rt606,rt150,rt150,(150133949,1762035),(151573421,1745592),rt604,rt605],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt2,rt2,rt2,rt4,rt2,rt4,rt2,rt49,rt18,rt0,rt55,rt2,rt242,rt4,rt1,rt1,rt2,rt3,rt0,rt218,rt219,rt4,rt1,rt45,rt46] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt30,rt30,rt30,rt106,rt30,rt30,rt30,rt106,rt30,rt30,rt220,rt95,rt45,rt46],
quote90 11901 139061779088 2993980372 202924386 1260898 0 0 [rt1,rt0,rt1,rt1,rt0,rt0,rt0,(248068166,1005892),rt0,rt11,rt2,rt8,rt11,rt11,rt8,rt1,rt2,rt1,rt8,(99753135,2724189),(53498334,5192944),rt1,rt1,(152923454,1730170),(158330690,1668403)] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt3,rt2,rt2,rt356,rt356,rt356,rt8,rt356,rt356,rt356,rt3,rt356,rt356,(154050035,1717301),(158557242,1665815),(152923454,1730170),(158330690,1668403)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt2,rt4,rt0,rt0,rt1,rt505,rt4,rt49,rt4,rt1,rt3,rt4,rt242,rt1,rt1,rt1,rt252,rt241,rt0,rt218,rt219,rt1,rt211,rt45,rt46] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt30,rt30,rt30,rt106,rt30,rt30,rt30,rt106,rt30,rt30,rt220,rt95,rt45,rt46],
quote90 11901 138526390282 2457805516 250671290 991188 0 0 [rt3,rt2,rt2,rt1,rt2,rt0,rt0,rt1,rt11,rt11,rt2,rt2,rt0,rt17,rt3,rt2,rt1,rt0,rt2,(88676047,3079407),(47557608,5857088),rt2,rt1,(151957615,1741203),(157669926,1675951)] [rt357,rt357,rt357,rt357,rt357,rt357,rt357,rt357,(151492841,1746512),(151492841,1746512),(151492841,1746512),rt358,rt358,rt358,(152562038,1734299),rt358,rt358,rt358,(152562038,1734299),rt358,rt358,(153903578,1718974),(155787970,1697449),(151957615,1741203),(157669926,1675951)],
quote90 0 185293094892 0 250671290 991188 0 0 [rt0,rt1,rt1,rt1,rt4,rt4,rt1,rt18,rt4,rt2,rt0,rt4,rt0,rt1,rt0,rt2,rt0,rt2,rt1,(131312319,2033944),(70423762,3910966),rt1,rt4,(155675178,1698737),(160213238,1646899)] [rt359,rt359,rt359,rt359,rt359,rt359,rt359,rt359,rt1,rt0,rt3,rt360,rt360,rt360,rt0,rt360,rt360,rt360,(225915328,1131028),rt360,rt360,(164112799,1602354),(166447038,1575690),(155675178,1698737),(160213238,1646899)],
quote90 11901 130484423601 3773059817 250671290 991188 0 0 [rt2,rt3,rt8,rt11,rt0,rt2,rt0,(235254945,1078271),rt1,rt0,rt11,rt2,rt3,rt2,rt8,rt2,rt2,rt8,rt11,rt17,(56968429,4868891),rt0,rt1,(153487620,1723726),(158716655,1663994)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,(135378307,1972696),(166176892,1578776),rt3,rt429,rt429,rt429,(166176892,1578776),rt429,rt429,rt429,rt2,rt429,(85777775,3187139),(151703676,1744104),(157293473,1680251),(153487620,1723726),(158716655,1663994)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt1,rt2,rt2,rt18,rt0,rt4,rt1,rt49,rt1,rt1,rt55,rt4,rt242,rt4,rt1,rt0,rt252,rt241,rt0,rt218,rt219,rt4,rt1,rt45,rt46] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt30,rt30,rt30,rt106,rt30,rt30,rt30,rt106,rt30,rt30,rt220,rt95,rt45,rt46],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt1,rt2,rt2,rt4,rt4,rt4,rt49,rt4,rt1,rt55,rt4,rt242,rt4,rt2,rt2,rt252,rt241,rt0,rt218,rt219,rt4,rt211,rt45,rt46] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt30,rt30,rt30,rt106,rt30,rt30,rt30,rt106,rt30,rt30,rt220,rt95,rt45,rt46]]
private theorem success : checkAll pk2_28_12_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨33350649522900824,51930533246225136,49943960352025680,62615200921240352,45616615056030024,57761427250471952,59040252234706080,65276421275038360⟩,⟨33350634862638040,46355009006477672,45418497283819752,55415192119408600,42427449357153648,52098852288843616,52789451050093824,59453174673533024⟩,⟨31768552935587244,41045899539459064,40138807138212400,48226880569132880,38502340050211952,46447515874051192,44745905098549552,51481490179210152⟩,⟨26172757352849716,38888364041937696,40138794106707736,46345920228111824,37649399310285800,44599787534676944,44745892067044888,49915062012668144⟩,⟨24696720527004368,37980093829161928,38586999653041320,45022269522756952,36093605301716800,43665945439976216,43526583281546136,48661183806382128⟩,⟨23582701121064576,37500869129169376,34454416515687948,44141988728335072,31080424127271608,41297152191522056,41860689858808968,47537439222791736⟩,⟨14816599328491068,27934416504575968,31348207255728952,42244521124221128,26976993455939656,39497858484269384,37031808646184824,44928618954144256⟩,⟨14816594534545420,24784912481873336,29420433723142384,39628385028516288,26284761318869328,36491678636901912,37031803852239176,43032643386958928⟩,⟨31591586904,14299412831904340,26499663388700064,36659688022464776,15122460281188534,29671978659924132,33270329491122628,40750455648347704⟩,⟨29376276944,12544885311033960,26499661173390104,35413057017735832,15122458065878574,27886759465628208,33270327275812668,39832646542580680⟩,⟨29172985436,12544885107742452,26499660970098596,35413056814444324,15122457862587066,27886759262336700,33270327072521160,39832646339289168⟩,⟨22663203928,10696863258298548,13339929372304006,34135255795508360,15122451352805558,26056905349094580,28462358061905640,38891887766789168⟩,⟨22561601968,10696863156696588,13339929270702046,24036769865796664,14402335599317806,25325474671740424,27742242308417884,38665381380840504⟩]
private theorem credit : claim92 pk2_28_12_0_0 mn introIndices startCap (flat92 67299280807355208) qs92 = true := by decide +kernel
private theorem amount : price pk2_28_12_0_0 lg 67299280807355208 ≤ 110524940878299768 := by decide +kernel
theorem cert : Cert pk2_28_12_0_0 vx1 110524940878299768 := approve _ lg mn tickets _ success 67299280807355208 qs92 credit amount
theorem total : totalFee pk2_28_12_0_0 110524940878299768 ≤ 114148337220273447 := by decide +kernel
end pk2_28_12_0_0_v
namespace pk2_28_12_12_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,124804053891,540076208,31302270],
vx0,
![0,0,0,73344380],
![10247365586,0,0,1967384502],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![331300261463,314147112088,181378510663,137047673],
![16963074245853,449861504313,0,40684322],
![28126663447762,0,0,0],
![0,367385486780,0,0],
![26707074473190,177988316575,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx38
  | some i => match i.val with
    | 1 => ![720380386672,55813538277,13372967326,223247340]
    | 3 => ![1305883058491,69211064631,23208622326,184914926]
    | 4 => ![1005908865111,69785424526,18084955266,204553386]
    | 5 => vx38
    | 7 => vx38
    | 9 => ![1328604353086,108586738643,24158996321,556381394]
    | 10 => ![1278710298670,108586673747,21102181964,556381641]
    | 12 => ![2149979486146,121350133624,35731215052,492475356]
    | 13 => vx38
    | 15 => ![1922014071322,121350133624,31903567781,507400936]
    | 16 => ![2981883732146,188093774314,49699296197,438010056]
    | 17 => ![2531591561271,114426756231,33079565972,485656194]
    | 18 => ![1278710298670,108586673747,21102181964,556381641]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt0,rt2,rt0,rt0,rt298,rt2,rt206,rt0,rt466,rt299,rt1,(103420006,2617861),rt0,(192249747,1349336),rt2,(148084259,1785448),(93993820,2895170),rt3,(60045082,4612688),(29972797,9373126),rt1,(210668293,1217155),rt491,rt607] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt174,rt174,rt174,rt608,rt174,rt174,rt174,rt608,rt174,(60805141,4552581),rt491,(139243049,1914480),rt491,rt607],
quote90 11901 69210275859 6454654131 202924386 1260898 170892567 1526277 [rt0,rt0,rt2,rt0,rt2,rt0,rt2,(216750321,1182799),rt0,rt8,(132733186,2012541),rt11,(149800112,1765848),rt17,rt8,rt1,rt2,(136146624,1961123),rt3,(86992083,3137750),(40693929,6867112),rt3,rt2,rt609,rt610] [rt151,rt151,rt151,rt151,rt151,rt151,rt151,rt151,rt11,rt3,rt2,rt175,rt175,rt175,rt8,rt175,rt175,rt175,rt11,rt175,(82554861,3318622),(143483390,1850607),(145979799,1813002),rt609,rt610],
quote90 11901 69784640740 6432555890 237959878 1062991 172777179 1510663 [rt2,rt1,rt3,rt2,rt4,rt1,rt1,(181169299,1441136),rt1,(181083066,1441850),(111563526,2420975),rt2,(126037906,2126218),rt2,rt2,rt1,rt0,(114550218,2349742),rt4,(72954639,3772768),(35201105,7959446),rt1,(215551182,1189573),rt611,rt612] [rt115,rt115,rt115,rt115,rt115,rt115,rt115,rt115,rt115,rt115,rt115,rt176,rt176,rt176,rt613,rt176,rt176,rt176,rt613,rt176,(71411693,3857020),(141239955,1884400),(142470438,1865865),rt611,rt612],
quote90 11901 108585844240 4798309674 171638965 1520093 0 0 [rt2,rt0,rt2,rt1,rt2,rt2,rt0,rt44,rt2,rt58,rt47,rt2,rt221,rt0,rt0,rt3,rt222,rt223,rt1,rt224,rt225,rt2,rt82,rt28,rt26] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt35,rt35,rt35,rt103,rt35,rt35,rt35,rt103,rt35,rt226,rt492,rt129,rt28,rt26],
quote90 11901 108585844240 4666334022 171638965 1520093 0 0 [rt1,rt1,rt0,rt4,rt0,rt52,rt0,rt44,rt1,rt58,rt47,rt3,rt221,rt0,rt2,rt1,rt222,rt223,rt2,rt224,rt225,rt1,rt82,rt28,rt26] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt35,rt35,rt35,rt103,rt35,rt35,rt35,rt103,rt35,rt226,rt492,rt129,rt28,rt26],
quote90 11901 108585844240 4767031115 178336142 1464608 0 0 [rt1,rt0,rt2,rt0,rt3,rt1,rt2,rt301,rt2,rt302,rt303,rt1,(106056054,2552330),rt2,rt0,rt0,(166885588,1570680),(96389606,2821721),rt1,(67043145,4117126),(30582140,9183980),rt1,(213551813,1200866),rt614,rt615] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt93,rt93,rt93,rt177,rt177,rt177,rt616,rt177,rt177,rt177,rt616,rt177,(62041303,4457262),(139353431,1912818),(141148937,1885771),rt614,rt615],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt1,rt1,rt2,rt0,rt0,rt52,rt0,rt44,rt0,rt58,rt47,rt0,rt221,rt0,rt0,rt1,rt222,rt223,rt3,rt224,rt225,rt4,rt1,rt28,rt26] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt35,rt35,rt35,rt103,rt35,rt35,rt35,rt103,rt35,rt226,rt492,rt129,rt28,rt26],
quote90 11901 121349343159 3770749418 250671290 991188 0 0 [rt2,rt0,rt2,rt1,rt2,rt1,rt2,rt1,rt3,rt11,(151727540,1743831),rt11,rt3,rt8,rt11,rt0,rt0,(155523874,1700465),rt2,(99373345,2735202),(45622333,6110849),rt2,rt1,rt617,rt618] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt2,rt17,rt178,rt178,rt178,rt17,rt178,rt178,rt178,rt3,rt178,(92553003,2945088),(145496298,1820285),(149075114,1774130),rt617,rt618],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt1,rt4,rt1,rt1,rt3,rt52,rt4,rt44,rt1,rt58,rt47,(232712413,1092633),rt221,rt0,rt261,rt0,rt222,rt223,rt2,rt224,rt225,rt1,rt82,rt28,rt26] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt35,rt35,rt35,rt103,rt35,rt35,rt35,rt103,rt35,rt226,rt492,rt129,rt28,rt26],
quote90 11901 121349343159 3278238632 250671290 991188 0 0 [rt2,rt1,rt0,rt0,rt3,rt3,rt2,rt1,rt3,rt8,(135639663,1968759),rt3,(153062531,1728581),rt3,rt1,rt8,rt1,(139111691,1916459),rt1,(88886638,3072111),(41448063,6741587),rt2,rt1,(140970197,1888464),rt26] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt2,rt8,rt11,rt430,rt430,rt430,rt3,rt430,rt430,rt430,rt8,rt430,(84084756,3256208),(143791401,1845967),(146453438,1805868),(140970197,1888464),rt26],
quote90 0 188092984468 0 250671290 991188 0 0 [rt4,rt0,rt4,rt0,rt4,rt1,rt0,rt1,rt2,rt0,rt0,rt4,rt2,rt0,rt4,rt0,rt0,rt0,rt0,(137642060,1938597),(60855327,4548612),rt4,(240018445,1051363),rt619,rt620] [rt118,rt118,rt118,rt118,rt118,rt118,rt118,rt118,rt118,rt118,rt118,rt179,rt179,rt179,(237395343,1066180),rt179,rt179,rt179,rt0,rt179,(123455838,2175809),(151717911,1743941),(158642293,1664844),rt619,rt620],
quote90 11901 114425954791 4429413578 202924386 1260898 0 0 [rt3,rt3,rt8,rt8,rt0,rt2,rt0,(208716213,1228182),rt2,rt0,rt3,rt2,rt3,rt0,rt3,rt0,rt8,rt3,rt8,(92108553,2960486),rt30,rt1,(222795926,1148649),(142784902,1861128),(152077293,1739836)] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt2,rt493,rt493,rt180,rt180,rt180,rt2,rt180,rt180,rt180,rt493,rt180,(106728795,2536285),(147258916,1794876),(147258916,1794876),(142784902,1861128),(152077293,1739836)],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt1,rt0,rt0,rt4,rt2,rt52,rt2,rt44,rt2,rt3,rt47,rt0,rt221,rt1,rt261,rt0,rt222,rt223,(214279725,1196755),rt224,rt225,rt0,rt1,rt28,rt26] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt35,rt35,rt35,rt103,rt35,rt35,rt35,rt103,rt35,rt226,rt492,rt129,rt28,rt26],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt0,rt0,rt1,rt0,rt4,rt52,rt4,rt44,rt1,rt58,rt47,rt0,rt221,rt2,rt261,rt2,rt222,rt223,rt2,rt224,rt225,rt4,rt82,rt28,rt26] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt35,rt35,rt35,rt103,rt35,rt35,rt35,rt103,rt35,rt226,rt492,rt129,rt28,rt26]]
private theorem success : checkAll pk2_28_12_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨26412418127257892,44992301850582216,43005728956382752,55676969525597424,38678383660387096,50823195854829008,52102020839063152,58338189879395432⟩,⟨26412410706410836,39416784850250464,38480273127592544,48476967963181400,35489225200926440,45160628132616408,45851226893866624,52514950517305808⟩,⟨26412409984749636,35710074158848752,33200582596664344,41288656027584824,31564115508663896,39509291332503152,37807680557001496,44543265637662104⟩,⟨23765242631051632,33547822602303984,33200578522468208,39407704643872296,31564111434467760,37661571950437416,37807676482805360,42976846428428616⟩,⟨22381082987506172,32849062961049648,32152203938844344,38284859940846768,31007045448058868,36913394258391280,36759533163602072,41743605300752768⟩,⟨19746860769203660,32638025942124548,28730552161573664,37605384670865752,26604354786291860,35786903588655804,35385387144058948,40686694477812032⟩,⟨13511142030523398,24714899866611336,26163780504489892,36186136631961632,22882684534156264,34322938891455460,31297050406219612,38557195087939128⟩,⟨12422311732729850,22024950421335160,23999739573842496,33779833750758808,22882681608966468,31576208230130892,31297047481029816,36814080502569584⟩,⟨12832339708,13393125801917450,21684253274091904,31428856353346012,16620495365650148,24708567167661992,28089188901820396,34932342054398440⟩,⟨10729897452,11749796954741730,21684251171649648,30233197431363376,16620493263207892,23716163617120120,28089186799378140,34092689258388328⟩,⟨8903973034,11749795128817312,21684249345725232,30233195605438960,16620491437283474,23716161791195704,28089184973453720,34092687432463912⟩,⟨7748975272,10065384060467748,10933539436747160,29007646210412256,12416431388652364,22698949151895840,23349963076424252,33232044316559096⟩,⟨7648395804,10065383959888280,10933539336167692,20998915647660168,11825173019516844,22097350713629320,22758704707288732,33030882401401204⟩]
private theorem credit : claim92 pk2_28_12_12_0 mn introIndices startCap (flat92 60361022212898560) qs92 = true := by decide +kernel
private theorem amount : price pk2_28_12_12_0 lg 60361022212898560 ≤ 97174425977327677 := by decide +kernel
theorem cert : Cert pk2_28_12_12_0 vx1 97174425977327677 := approve _ lg mn tickets _ success 60361022212898560 qs92 credit amount
theorem total : totalFee pk2_28_12_12_0 97174425977327677 ≤ 100797822319301356 := by decide +kernel
end pk2_28_12_12_0_v
namespace pk2_28_16_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,0,72272185],
![0,13123709961,1651183765,1601639888],
vx0,
![110282368806,154810373311,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,69156709910,128664863964,1576814643],
![9144780401149,459934102582,0,0],
![36392978937528,133083182261,54039964812,0],
![0,400624756601,0,0],
![26577749408261,203453639022,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx20
  | some i => match i.val with
    | 1 => ![720380400233,55813557906,13372966706,223247297]
    | 3 => ![1433907814572,71743744632,20727126773,147200581]
    | 4 => ![1073239900602,68528737533,17022420573,165899617]
    | 5 => vx20
    | 7 => vx20
    | 9 => ![2580960863430,136565381876,29628438670,447036002]
    | 10 => vx20
    | 12 => ![3603162792256,155100597340,36492602297,329226882]
    | 13 => vx20
    | 15 => ![3224135099970,148294465318,32599307897,361451490]
    | 16 => ![4482456885256,184455799738,45524527379,245945881]
    | 17 => ![3421823726256,141821535676,34629923075,402031250]
    | 18 => vx20
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt2,rt2,rt2,rt0,rt4,rt2,rt133,rt1,rt2,rt165,rt1,rt2,rt2,rt8,rt1,rt2,rt0,rt0,(75551968,3636597),(49203581,5658017),rt4,rt1,rt265,rt266] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt117,rt117,rt117,rt486,rt117,rt117,rt117,rt486,rt117,(61065039,4532027),(106963672,2530683),(144028223,1842400),rt265,rt266],
quote90 11901 71742963012 6357210965 250671290 991188 179202845 1457427 [rt0,rt0,rt2,rt0,rt1,rt0,rt1,(231107334,1101700),rt0,rt8,rt0,rt2,rt0,rt3,rt11,rt1,rt0,(244826019,1024206),rt3,(95700350,2841707),(62268977,4441229),rt2,rt0,(145689001,1817383),(153800696,1720149)] [rt97,rt97,rt97,rt97,rt97,rt97,rt97,rt97,rt2,rt11,rt2,rt98,rt98,rt98,rt8,rt98,rt98,rt98,rt3,rt98,rt98,(112051644,2409334),(149065319,1774242),(145689001,1817383),(153800696,1720149)],
quote90 11901 68527953159 6480905966 223979160 1141965 168538756 1551796 [rt2,rt0,rt2,rt0,rt18,rt4,rt18,(205380209,1247026),rt2,rt0,(206752517,1239274),rt0,rt1,rt0,rt1,rt2,rt2,rt0,rt4,(85550471,3196412),(55664790,4983933),rt4,rt1,(144615297,1833556),(153066138,1728540)] [rt62,rt62,rt62,rt62,rt62,rt62,rt62,rt62,rt62,rt62,rt62,rt99,rt99,rt99,rt487,rt99,rt99,rt99,rt487,rt99,rt99,(109514174,2469853),(146527849,1804747),(144615297,1833556),(153066138,1728540)],
quote90 11901 134544546632 3767153075 202924386 1260898 0 0 [rt0,rt1,rt0,rt3,rt3,rt1,rt1,rt37,rt17,rt3,rt0,rt3,rt0,rt17,rt0,rt0,rt2,rt2,rt2,rt130,rt131,rt1,rt0,rt27,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt8,rt5,rt11,rt19,rt19,rt19,rt8,rt19,rt19,rt19,rt8,rt19,rt19,rt123,rt56,rt27,rt23],
quote90 11901 134544546632 3604922226 226922810 1125337 0 0 [rt2,rt0,rt0,rt4,rt1,rt4,rt0,rt37,rt2,rt0,rt3,rt1,(203481957,1257749),rt0,rt3,rt0,rt512,rt428,rt2,rt130,rt131,(252525400,984671),rt0,rt27,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt19,rt19,rt19,rt78,rt19,rt19,rt19,rt78,rt19,rt19,rt123,rt56,rt27,rt23],
quote90 11901 136564509477 3647907074 271820467 916853 0 0 [rt1,rt3,rt1,rt1,rt1,rt4,rt0,rt457,rt18,rt0,(182142614,1433072),rt3,rt3,rt4,rt0,rt0,rt1,rt2,rt4,(85697540,3190412),(49279337,5649021),rt4,(221745458,1154583),rt267,rt268] [rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt100,rt100,rt100,rt488,rt100,rt100,rt100,rt488,rt100,rt100,(106990403,2530046),(146564616,1804193),rt267,rt268],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt1,rt2,rt2,rt1,rt4,rt0,rt37,rt4,rt3,rt0,rt0,rt1,rt1,(231454153,1099741),rt1,rt2,rt428,rt0,rt130,rt131,rt4,rt127,rt27,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt19,rt19,rt19,rt78,rt19,rt19,rt19,rt78,rt19,rt19,rt123,rt56,rt27,rt23],
quote90 11901 155099799486 2290641889 327800896 720094 0 0 [rt0,rt0,rt0,rt2,rt0,rt0,rt0,rt1,rt2,rt2,rt0,rt2,rt2,rt8,rt3,rt1,rt1,rt0,rt2,(104503466,2589360),(67996870,4057746),rt1,rt1,(146620238,1803355),(154437787,1712872)] [rt361,rt361,rt361,rt361,rt361,rt361,rt361,rt361,rt2,rt3,rt17,rt362,rt362,rt362,rt3,rt362,rt362,rt362,rt3,rt362,rt362,(114252423,2356844),(151266098,1749102),(146620238,1803355),(154437787,1712872)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt18,rt0,rt4,rt1,rt4,rt4,rt37,rt0,rt3,rt0,rt0,rt0,rt4,rt0,rt1,rt3,rt2,rt1,rt130,rt131,(252525400,984671),rt127,rt27,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt19,rt19,rt19,rt78,rt19,rt19,rt19,rt78,rt19,rt19,rt123,rt56,rt27,rt23],
quote90 11901 148293574659 1991292182 250671290 991188 0 0 [rt1,rt1,rt0,rt1,rt3,rt0,rt1,(226384023,1128380),rt8,rt8,rt1,rt3,rt0,rt3,rt1,rt3,rt1,rt0,rt2,(93836907,2900606),(61056497,4532703),rt0,(224824079,1137192),(145491877,1820352),rt23] [rt363,rt363,rt363,rt363,rt363,rt363,rt363,rt363,rt2,(155951197,1695584),(155951197,1695584),rt364,rt364,rt364,(161285548,1634650),rt364,rt364,rt364,(161285548,1634650),rt364,rt364,(111585783,2420445),(148599458,1779563),(145491877,1820352),rt23],
quote90 0 184455011816 0 250671290 991188 0 0 [rt1,rt0,rt4,rt1,rt1,rt4,rt1,rt1,rt0,rt0,rt1,rt1,rt0,rt0,rt0,rt1,rt1,rt0,rt2,(129248467,2065032),(84097616,3255683),rt4,(238218089,1061533),(149237885,1772271),(156228610,1692415)] [rt101,rt101,rt101,rt101,rt101,rt101,rt101,rt101,rt0,rt3,rt2,rt102,rt102,rt102,rt0,rt102,rt102,rt102,rt0,rt102,rt102,(120438673,2233756),(157452348,1678436),(149237885,1772271),(156228610,1692415)],
quote90 11901 141820673658 3309716116 202924386 1260898 0 0 [rt3,rt2,rt42,rt8,rt0,rt1,rt2,rt1,rt0,rt2,rt2,rt2,rt8,rt1,rt2,rt2,rt8,rt11,rt8,(99400237,2734422),(64676369,4271697),rt1,(226928344,1125306),(146080393,1811487),(154068461,1717091)] [rt145,rt145,rt145,rt145,rt145,rt145,rt145,rt145,rt3,rt2,rt596,rt146,rt146,rt146,(170847728,1526648),rt146,rt146,rt146,(170847728,1526648),rt146,rt146,(109049738,2480930),(149990290,1763676),(146080393,1811487),(154068461,1717091)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt1,rt2,rt0,rt1,rt0,rt1,rt2,rt37,rt4,rt2,rt2,rt4,rt1,rt4,rt1,rt1,rt512,rt3,rt0,rt130,rt131,rt1,rt1,rt27,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt19,rt19,rt19,rt78,rt19,rt19,rt19,rt78,rt19,rt19,rt123,rt56,rt27,rt23],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt3,rt0,rt2,rt4,rt4,rt4,rt37,rt2,rt0,rt120,rt2,rt0,rt1,rt2,rt4,rt2,rt0,rt2,rt130,rt131,(252525400,984671),rt1,rt27,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt19,rt19,rt19,rt78,rt19,rt19,rt19,rt78,rt19,rt19,rt123,rt56,rt27,rt23]]
private theorem success : checkAll pk2_28_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨39421833174981720,58001716898306040,56015144004106576,68686384573321248,51687798708110920,63832610902552832,65111435886786968,71347604927119256⟩,⟨39421832238479288,52426206382318912,51489694659661000,61486389495249848,48498646732994888,58170049664684864,58860648425935064,65524372049374256⟩,⟨35264979269724456,45300488806340760,46210004682787664,54298078113708136,44573537594787208,52518713418626616,50817102643124816,57552687723785416⟩,⟨28243142564677712,42966634196731472,46209989500298448,52417115621702536,41900736518982320,50670982928267776,50817087460635600,55986257406258848⟩,⟨26675102855373372,41914941564804568,44213658515909576,50856091117835960,40358636204547288,49463837774169848,49418991765826960,54702010356855680⟩,⟨20370549811904116,41444918550147800,42021338075713104,49738446441077584,35044879662510004,46112540844952072,47483227330047152,53494828652632488⟩,⟨18337391694611204,31022964861123648,35835393215863272,47368861687764672,30496886325756860,43839078964120656,42024934204497448,50440483733277096⟩,⟨16544614090157550,27977243108499420,33941882516850412,44599752484196240,29598873534585332,40635707314991320,42024932815861056,48419965791110864⟩,⟨33649467128,14913759496042390,30462425874491564,41275247652036608,21857083471101432,31387075736731696,37794084901029080,45788522006783984⟩,⟨31153482040,13083851988207578,30462423378506476,39948518557579736,21857080975116344,30217749036374800,37794082405043992,44807606982485408⟩,⟨30887847234,13083851722572772,30462423112871672,39948518291944928,21857080709481536,30217748770739992,37794082139409184,44807606716850600⟩,⟨27179340944,11208195376920514,15382885404316778,38588619820005056,17556500584868126,29019187752752596,32939358809843964,43802167666822992⟩,⟨27073190080,11208195270769650,15382885298165914,26591053495745484,16720477935596918,28171045152514484,32103336160572756,43553903377490320⟩]
private theorem credit : claim92 pk2_28_16_0_0 mn introIndices startCap (flat92 73370440469848608) qs92 = true := by decide +kernel
private theorem amount : price pk2_28_16_0_0 lg 73370440469848608 ≤ 119153632502982853 := by decide +kernel
theorem cert : Cert pk2_28_16_0_0 vx1 119153632502982853 := approve _ lg mn tickets _ success 73370440469848608 qs92 credit amount
theorem total : totalFee pk2_28_16_0_0 119153632502982853 ≤ 122777028844956532 := by decide +kernel
end pk2_28_16_0_0_v
namespace pk2_28_20_20_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,25736597828,740418133,111575694],
vx0,
![0,196807492775,0,1936667011],
![847749515809,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,100959362162,121038387746,1452690917],
![5911863356536,303431865236,0,0],
![37229395500008,152030519747,53871065132,0],
![0,476703894560,0,0],
![26838815956501,178516741340,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx21
  | some i => match i.val with
    | 1 => ![720380392948,55813606718,13372966852,223248571]
    | 3 => ![1438240618985,71799658511,20643143432,147047162]
    | 4 => ![1078171988491,68307964154,16944591132,157620852]
    | 5 => vx21
    | 7 => vx21
    | 9 => ![1328604353087,108586873174,24158995959,556381394]
    | 10 => vx21
    | 12 => ![2468869747146,131113394245,33327252727,374080500]
    | 13 => vx21
    | 15 => ![2175284624495,130446605044,30311608223,377891810]
    | 16 => ![3320838708146,165650555998,42208285497,262267730]
    | 17 => ![2690348628239,114594697434,33051880667,484303778]
    | 18 => vx21
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt1,rt1,rt1,rt2,rt298,rt0,rt206,rt2,rt466,rt299,(237815200,1063809),(169762065,1537822),rt0,(194007133,1334776),rt2,rt2,(154289151,1714570),rt2,(60593964,4569281),(39241856,7126511),(177086128,1474964),rt506,rt467,rt468] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt152,rt152,rt152,rt621,rt152,rt152,rt152,rt621,rt152,rt152,(98051453,2773533),rt507,rt467,rt468],
quote90 11901 71798871882 6355059915 256939104 969158 179386294 1455908 [rt2,rt0,rt2,rt0,rt3,rt1,rt0,(198934493,1293954),rt1,rt8,(142073891,1871838),rt42,rt1,rt11,rt3,rt0,rt0,rt1,rt2,(80512255,3401954),(52386591,5304068),rt0,(211706075,1211293),(136947977,1949052),(148352364,1782386)] [rt153,rt153,rt153,rt153,rt153,rt153,rt153,rt153,rt11,(141283561,1883743),rt8,rt154,rt154,rt154,(141283561,1883743),rt154,rt154,rt154,rt11,rt154,rt154,(103031026,2629140),(139929016,1904147),(136947977,1949052),(148352364,1782386)],
quote90 11901 68307182622 6489399940 202924386 1260898 167768165 1560598 [rt0,rt2,rt0,rt2,rt4,rt1,rt18,(173250103,1506745),rt0,(189360624,1373272),(116663249,2306266),rt2,rt2,rt0,rt3,rt2,(173570515,1504090),rt2,(254340944,978290),(70379235,3913397),(45793374,6086630),(184952097,1409796),rt1,(135876057,1965198),(147619027,1790763)] [rt155,rt155,rt155,rt155,rt155,rt155,rt155,rt155,rt253,rt253,rt253,rt156,rt156,rt156,rt253,rt156,rt156,rt156,rt253,rt156,rt156,(100497771,2702597),(137395761,1942307),(135876057,1965198),(147619027,1790763)],
quote90 11901 108585844240 4798309674 171638965 1520093 0 0 [rt0,rt0,rt1,rt0,rt2,rt52,rt0,rt44,rt11,rt11,rt47,rt11,rt254,rt8,rt2,rt0,rt365,rt494,rt1,rt227,rt228,rt3,rt48,rt20,rt21] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt32,rt32,rt32,rt107,rt32,rt32,rt32,rt11,rt32,rt32,rt212,rt40,rt20,rt21],
quote90 11901 108585844240 4666334022 171638965 1520093 0 0 [rt2,rt0,rt0,rt1,rt0,rt52,rt0,rt44,rt2,rt58,rt47,rt0,rt254,rt0,rt0,rt0,rt365,rt494,rt0,rt227,rt228,rt237,rt48,rt20,rt21] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt32,rt32,rt32,rt107,rt32,rt32,rt32,rt107,rt32,rt32,rt212,rt40,rt20,rt21],
quote90 11901 108585844240 4767031115 178336142 1464608 0 0 [rt2,rt2,rt0,rt0,rt0,rt1,rt2,rt301,rt0,rt302,rt303,rt3,rt0,rt1,rt0,rt2,(168239250,1555217),(156684937,1687203),(246528793,1014588),(68217517,4044008),(39851200,7017055),(177817726,1468903),rt1,rt470,rt471] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt93,rt93,rt93,rt157,rt157,rt157,rt622,rt157,rt157,rt157,rt622,rt157,rt157,(97876133,2778616),(136855331,1950447),rt470,rt471],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt1,rt2,rt1,rt2,rt0,rt52,rt0,rt44,rt0,rt58,rt47,rt1,rt254,rt2,rt0,rt0,rt365,rt494,rt1,rt227,rt228,rt237,rt48,rt20,rt21] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt32,rt32,rt32,rt107,rt32,rt32,rt32,rt107,rt32,rt32,rt212,rt40,rt20,rt21],
quote90 11901 131112591028 3342587602 305754539 797582 0 0 [rt0,rt1,rt2,rt0,rt0,rt1,rt2,(231439194,1099825),rt2,rt8,rt0,rt11,rt17,rt11,rt2,rt2,rt2,rt3,rt2,(93336028,2917959),(60730591,4558476),(202886216,1261214),rt0,(138304539,1928617),(149280435,1771784)] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt8,rt8,rt11,rt366,rt366,rt366,rt17,rt366,rt366,rt366,rt3,rt366,rt366,(105658069,2561822),(143134959,1855855),(138304539,1928617),(149280435,1771784)],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt1,rt4,rt1,rt1,rt2,rt52,rt564,rt44,rt8,rt58,rt47,rt1,rt2,rt4,rt367,rt0,rt365,rt3,rt0,rt227,rt228,rt237,rt1,rt20,rt21] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt32,rt32,rt32,rt107,rt32,rt32,rt32,rt107,rt32,rt32,rt212,rt40,rt20,rt21],
quote90 11901 130445815645 2843760738 250671290 991188 0 0 [rt1,rt0,rt1,rt0,rt1,rt0,rt0,(210497220,1218121),rt3,rt11,(153513380,1723431),rt0,rt1,rt2,rt1,rt11,rt0,rt0,rt3,(85073989,3215851),(55354758,5011292),rt0,rt1,rt20,rt21] [rt368,rt368,rt368,rt368,rt368,rt368,rt368,rt368,rt3,rt2,rt8,rt369,rt369,rt369,rt2,rt369,rt369,rt369,rt3,rt369,rt369,(104171459,2597278),(141069449,1886969),rt20,rt21],
quote90 0 165649771546 0 250671290 991188 0 0 [rt18,rt1,rt4,rt1,rt4,rt4,rt3,rt1,rt3,rt2,rt0,rt4,rt1,rt2,rt4,rt0,rt0,rt2,rt2,(117667624,2286976),(76330990,3599633),(221616572,1155311),(225759661,1131907),(140840840,1890412),(151015606,1751964)] [rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,(206484089,1240790),(206484089,1240790),rt1,rt370,rt370,rt370,(206484089,1240790),rt370,rt370,rt370,rt0,rt370,rt370,(112319868,2402936),(149217858,1772499),(140840840,1890412),(151015606,1751964)],
quote90 11901 114593856402 4422550977 202924386 1260898 0 0 [rt8,rt17,rt8,rt11,rt2,rt4,rt1,rt1,rt2,rt2,rt2,rt2,rt8,rt1,rt3,rt2,rt3,rt2,rt8,(92581584,2944097),(64786092,4263971),rt1,rt1,(138963879,1918686),(149731512,1766632)] [rt371,rt371,rt371,rt371,rt371,rt371,rt371,rt371,rt514,rt514,rt514,rt132,rt132,rt132,rt514,rt132,rt132,rt132,rt514,rt132,rt232,(100020894,2716425),(142946348,1858696),(138963879,1918686),(149731512,1766632)],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt0,rt0,rt2,rt1,rt0,rt52,rt0,rt44,rt0,rt58,rt47,rt2,rt2,rt0,rt367,rt0,rt365,rt2,rt0,rt227,rt228,rt237,rt48,rt20,rt21] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt32,rt32,rt32,rt107,rt32,rt32,rt32,rt107,rt32,rt32,rt212,rt40,rt20,rt21],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt1,rt0,rt2,rt0,rt1,rt52,rt0,rt44,rt2,rt58,rt47,(234866627,1080464),rt254,rt3,rt367,rt1,rt3,rt3,rt0,rt227,rt228,rt237,rt48,rt20,rt21] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt32,rt32,rt32,rt107,rt32,rt32,rt32,rt107,rt32,rt32,rt212,rt40,rt20,rt21]]
private theorem success : checkAll pk2_28_20_20_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨26412420132303108,44992303855627432,43005730961427968,55676971530642640,38678385665432312,50823197859874224,52102022844108368,58338191884440648⟩,⟨26412418797821628,39416792941661264,38480281219003336,48476976054592192,35489233292337232,45160636224027208,45851234985277416,52514958608716616⟩,⟨26412417870392180,35710082044491304,33200590482306888,41288663913227360,31564123394306440,39509299218145744,37807688442644048,44543273523304640⟩,⟨23765249108408064,33547829079660428,33200584999824648,39407711121228736,31564117911824200,37661578427793904,37807682960161808,42976852905785056⟩,⟨22381088119529544,32849068093073028,32152209070867720,38284865072870144,31007050580082244,36913399390414688,36759538295625448,41743610432776144⟩,⟨14246212768901512,32638030468939896,30930817699236072,37605389197681128,26604359313107204,35786908115471204,35385391670874320,40686699004627424⟩,⟨13399219287782486,24564308775941152,26163782187292588,36186138314764312,22780920645796600,34399368595049828,31297052089022284,38557196770741816⟩,⟨11407764484702588,21883643914506212,24360233057695504,33779836008459336,22780918295504648,31609855431767004,31297049738730332,36814082760270112⟩,⟨15059152728,13393128028730470,21769738580681352,31400596827253144,16616025133356686,24710048044220416,28089191128633420,34932344281211468⟩,⟨14556843364,11749800781687640,21769738078371988,30218895926591416,16616024631047322,23716915896406300,28089190626324056,34092693085334248⟩,⟨14347245716,11749800572089992,21769737868774340,30218895716993768,16616024421449674,23716915686808652,28089190416726408,34092692875736600⟩,⟨11442131012,10065387753623486,10933543129902900,29007649903567888,12416435081808104,22698952845051580,23349966769579992,33232048009714840⟩,⟨11339588636,10065387651081110,10933543027360524,20998919338852996,11825176710709676,22097354404822152,22758708398481564,33030886092594036⟩]
private theorem credit : claim92 pk2_28_20_20_0 mn introIndices startCap (flat92 60361043607266480) qs92 = true := by decide +kernel
private theorem amount : price pk2_28_20_20_0 lg 60361043607266480 ≤ 98596471798947699 := by decide +kernel
theorem cert : Cert pk2_28_20_20_0 vx1 98596471798947699 := approve _ lg mn tickets _ success 60361043607266480 qs92 credit amount
theorem total : totalFee pk2_28_20_20_0 98596471798947699 ≤ 102219868140921378 := by decide +kernel
end pk2_28_20_20_0_v
namespace pk2_28_20_4_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,15799909638,740418133,167318016],
vx0,
![0,0,0,1880924689],
![847749515809,206744180965,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,0,1118217992],
![0,100959362162,133208041506,0],
![9591176490217,399480145391,0,0],
![6196546407868,130122849139,54039964812,0],
![30192332866700,403603369992,0,0],
![26577749408261,177476656361,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx39
  | some i => match i.val with
    | 1 => ![720380392948,55813538277,13372967272,223247340]
    | 3 => ![1438240618985,71799658511,20643143164,147047162]
    | 4 => ![1078171988490,68307964154,16944590864,157620852]
    | 5 => ![1278710313107,108586676204,21102182587,556381394]
    | 7 => vx39
    | 9 => ![1328604353086,108586676204,24158996267,556381394]
    | 10 => vx39
    | 12 => ![2453566750145,131113373950,33170063907,374080514]
    | 13 => ![1278710313107,108586676204,21102182587,556381394]
    | 15 => ![2158871220503,130002299166,30143013587,380431282]
    | 16 => ![3335012405145,165701226550,42224090517,262267730]
    | 17 => ![2718725563426,121350223172,31937969763,429887234]
    | 18 => vx39
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt2,rt3,rt2,rt2,rt298,rt4,rt206,rt1,rt466,rt299,rt1,rt2,rt0,(194007133,1334776),rt1,(149437920,1769986),(154289151,1714570),rt1,(60593964,4569281),(39241856,7126511),rt4,(216875095,1182094),rt565,rt566] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt152,rt152,rt152,rt621,rt152,rt152,rt152,rt621,rt152,rt152,(106386813,2544441),(143400488,1851855),rt565,rt566],
quote90 11901 71798871882 6355059915 202924386 1260898 179386294 1455908 [rt2,rt0,rt2,rt2,rt0,rt1,rt2,(198934493,1293954),rt0,rt3,(142073891,1871838),rt2,rt2,rt3,rt2,rt1,rt0,rt0,rt3,(80512255,3401954),(52386591,5304068),rt0,rt0,(145399041,1821750),(153602324,1722415)] [rt153,rt153,rt153,rt153,rt153,rt153,rt153,rt153,rt3,rt8,rt8,rt154,rt154,rt154,rt11,rt154,rt154,rt154,(141283561,1883743),rt154,rt154,(111366386,2425677),(148380060,1782069),(145399041,1821750),(153602324,1722415)],
quote90 11901 68307182622 6489399940 222955085 1147750 167768165 1560598 [rt2,rt0,rt0,rt2,rt18,rt1,rt4,(173250103,1506745),rt0,(189360624,1373272),(116663249,2306266),rt3,rt2,rt2,rt3,rt2,rt2,(180048075,1450425),rt1,(70379235,3913397),(45793374,6086630),rt1,rt1,(144327121,1837897),(152868987,1730792)] [rt155,rt155,rt155,rt155,rt155,rt155,rt155,rt155,rt253,rt253,rt253,rt156,rt156,rt156,rt253,rt156,rt156,rt156,rt253,rt156,rt156,(108833131,2486096),(145846805,1815006),(144327121,1837897),(152868987,1730792)],
quote90 11901 108585844240 4798309674 171638965 1520093 0 0 [rt0,rt2,rt1,rt2,rt0,rt2,rt0,rt44,rt2,rt3,rt47,rt3,rt254,rt3,rt3,rt1,rt2,rt494,rt0,rt227,rt228,rt1,rt0,rt27,rt23] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt32,rt32,rt32,rt107,rt32,rt32,rt32,rt107,rt32,rt32,rt123,rt56,rt27,rt23],
quote90 11901 108585844240 4666334022 171638965 1520093 0 0 [rt3,rt0,rt2,rt1,rt0,rt52,rt1,rt44,rt0,rt58,rt47,rt0,rt254,rt0,rt367,rt1,rt365,rt494,rt0,rt227,rt228,rt4,rt127,rt27,rt23] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt32,rt32,rt32,rt107,rt32,rt32,rt32,rt107,rt32,rt32,rt123,rt56,rt27,rt23],
quote90 11901 108585844240 4767031115 178336142 1464608 0 0 [rt3,rt2,rt0,rt0,rt1,(207659310,1234152),rt0,rt301,rt2,rt302,rt303,rt0,rt2,rt0,rt1,rt2,(168239250,1555217),(156684937,1687203),(246528793,1014588),(68217517,4044008),(39851200,7017055),(257503924,967172),rt1,rt567,rt568] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt93,rt93,rt93,rt157,rt157,rt157,rt622,rt157,rt157,rt157,rt622,rt157,rt157,rt123,(145306376,1823146),rt567,rt568],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt2,rt1,rt2,rt0,rt0,rt52,rt3,rt44,rt0,rt58,rt47,rt2,rt254,rt1,rt367,rt1,rt2,rt2,rt0,rt227,rt228,rt0,rt127,rt27,rt23] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt32,rt32,rt32,rt107,rt32,rt32,rt32,rt107,rt32,rt32,rt123,rt56,rt27,rt23],
quote90 11901 131112591028 3342587602 250671290 991188 0 0 [rt1,rt1,rt0,rt2,rt2,rt2,rt0,rt0,rt2,rt3,rt0,rt3,rt3,rt8,rt8,rt1,rt0,rt0,rt3,(92905374,2932879),(60450379,4580636),rt1,rt2,(146710046,1802002),(154499228,1712170)] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt11,rt11,rt8,rt372,rt372,rt372,rt42,rt372,rt372,rt372,rt11,rt372,rt372,(114464665,2351782),(151478340,1746678),(146710046,1802002),(154499228,1712170)],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt2,rt1,rt3,rt4,rt3,rt52,rt564,rt44,rt1,rt58,rt47,(234866627,1080464),rt254,rt0,rt367,rt2,rt365,rt2,rt1,rt227,rt228,rt4,rt1,rt27,rt23] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt32,rt32,rt32,rt107,rt32,rt32,rt32,rt107,rt32,rt32,rt123,rt56,rt27,rt23],
quote90 11901 130001517932 2864981880 250671290 991188 0 0 [rt4,rt0,rt1,rt1,rt3,rt2,rt1,rt0,rt2,rt8,(152355060,1736663),rt0,rt2,rt8,rt2,rt11,rt2,rt0,rt3,(84612085,3234695),(55054213,5040605),rt0,(226042854,1130308),(145832741,1815217),(153899033,1719026)] [rt373,rt373,rt373,rt373,rt373,rt373,rt373,rt373,rt2,rt11,rt3,rt374,rt374,rt374,rt11,rt374,rt374,rt374,rt8,rt374,rt374,(112391343,2401232),(149405018,1770361),(145832741,1815217),(153899033,1719026)],
quote90 0 165700439188 0 250671290 991188 0 0 [rt18,rt0,rt4,rt2,rt4,rt1,rt0,(293222791,841628),rt0,rt0,rt3,rt4,rt1,rt1,rt4,rt0,rt0,rt2,rt0,(117710926,2286144),(76590523,3587318),rt1,(238562105,1059589),(149334099,1771171),(156294433,1691663)] [rt431,rt431,rt431,rt431,rt431,rt431,rt431,rt1,rt1,(206560075,1240361),(206560075,1240361),rt375,rt375,rt375,rt1,rt375,rt375,rt375,rt0,rt375,rt375,(120666053,2229389),(157679728,1675839),(149334099,1771171),(156294433,1691663)],
quote90 11901 121349343159 4146435665 202924386 1260898 0 0 [rt3,rt17,rt17,rt3,rt2,rt2,rt0,rt1,rt1,rt0,rt3,rt1,rt3,rt1,rt8,rt1,rt8,rt8,rt2,(89529774,3049829),(65305702,4227379),rt4,(227902912,1119801),(147499421,1792129),(155039266,1706001)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt623,rt623,rt623,rt432,rt432,rt432,rt623,rt432,rt432,rt432,rt2,rt432,(81048882,3380061),(111199659,2429654),(150634440,1756318),(147499421,1792129),(155039266,1706001)],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt0,rt2,rt3,rt4,rt3,rt52,rt1,rt44,rt0,rt58,rt47,rt2,rt254,rt1,rt367,rt1,rt365,rt2,rt0,rt227,rt228,rt1,rt127,rt27,rt23] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt32,rt32,rt32,rt107,rt32,rt32,rt32,rt107,rt32,rt32,rt123,rt56,rt27,rt23],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt0,rt1,rt1,rt2,rt4,rt52,rt4,rt44,rt0,rt58,rt47,rt1,rt254,rt1,rt367,rt1,rt2,rt494,rt1,rt227,rt228,rt1,rt127,rt27,rt23] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt32,rt32,rt32,rt107,rt32,rt32,rt32,rt107,rt32,rt32,rt123,rt56,rt27,rt23]]
private theorem success : checkAll pk2_28_20_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨26412408394565012,44992292117889336,43005719223689872,55676959792904544,38678373927694216,50823186122136128,52102011106370272,58338180146702552⟩,⟨26412407199407620,39416781343247256,38480269620589328,48476964456178184,35489221693923224,45160624625613200,45851223386863408,52514947010302608⟩,⟨26412406343615572,35710070517714696,33200578955530280,41288652386450752,31564111867529832,39509287691369136,37807676915867440,44543261996528032⟩,⟨23765239059476400,33547819030728764,33200574950892984,39407701072297072,31564107862892536,37661568378862240,37807672911230144,42976842856853392⟩,⟨22381079464481772,32849059438025252,32152200415819944,38284856417822368,31007041925034468,36913390735366912,36759529640577672,41743601777728368⟩,⟨14246205005014784,32638022705053184,30930809935349344,37605381433794400,26604351549220476,35786900351584476,35385383906987592,40686691240740696⟩,⟨11512059738701758,25014629461607232,26163777858958908,36186133986430632,22701058568028600,34459339066291316,31297047760688604,38557192442408136⟩,⟨11512058896759762,21772752905307980,24418006566607580,33779833188475612,22701057726086604,31636254561596264,31297046918746608,36814079940286384⟩,⟨12210297916,13393125179875658,21836816241351360,31378416340555432,16436073812717038,24769538363588348,28089188279778608,34932341432356656⟩,⟨11960974068,11749798185818346,21836815992027512,30207667612801636,16436073563393190,23747027126427528,28089188030454760,34092690489464952⟩,⟨11683829698,11749797908673976,21836815714883144,30207667335657264,16436073286248820,23747026849283160,28089187753310392,34092690212320584⟩,⟨7147766820,10065383459259296,10933538835538708,29007645609203696,12416430787443912,22698948550687388,23349962475215800,33232043715350648⟩,⟨7041538504,10065383353030980,10933538729310392,20998915040802868,11825172412659544,22097350106772020,22758704100431432,33030881794543904⟩]
private theorem credit : claim92 pk2_28_20_4_0 mn introIndices startCap (flat92 60361012522241568) qs92 = true := by decide +kernel
private theorem amount : price pk2_28_20_4_0 lg 60361012522241568 ≤ 100598199520979059 := by decide +kernel
theorem cert : Cert pk2_28_20_4_0 vx1 100598199520979059 := approve _ lg mn tickets _ success 60361012522241568 qs92 credit amount
theorem total : totalFee pk2_28_20_4_0 100598199520979059 ≤ 104221595862952738 := by decide +kernel
end pk2_28_20_4_0_v
namespace pk2_28_24_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,0,160483226],
![0,121904049751,0,0],
![0,0,5903164803,1208946548],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,127963902655,136877466624,1584012926],
![10196719381398,468947426192,0,0],
![35451322326085,109419525315,41575381115,0],
![0,605951569734,0,0],
vx6] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx22
  | some i => match i.val with
    | 1 => ![720380400233,55813541633,13372966663,223247297]
    | 3 => ![1376691435533,71005463537,21836147568,149227651]
    | 4 => ![1036696670572,70233826244,17599102227,171437825]
    | 5 => vx22
    | 7 => vx22
    | 9 => ![2580960868200,136565353185,29628438627,447212003]
    | 10 => vx22
    | 12 => ![3463500802487,155956857516,37259330056,325172968]
    | 13 => vx22
    | 15 => ![3128835684947,147833203335,33088701639,363634866]
    | 16 => ![4358865054960,180742109751,48417439916,252969714]
    | 17 => ![3200540377187,145627031349,33982293226,374080418]
    | 18 => vx22
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt1,rt2,rt1,rt0,rt4,rt1,rt133,rt2,rt0,rt165,rt0,rt2,rt0,rt2,rt4,rt0,rt0,rt2,(87201231,3130503),rt433,rt4,rt1,rt265,rt266] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt181,rt181,rt181,rt12,rt181,rt181,rt181,rt12,rt181,(71045592,3877011),(115446272,2329638),(144028223,1842400),rt265,rt266],
quote90 11901 71004672770 6385616107 253757350 980341 176780360 1477497 [rt0,rt1,rt1,rt0,rt0,rt1,rt1,(238808870,1058196),rt1,rt3,rt2,rt2,rt1,rt11,rt11,rt0,rt3,rt1,rt3,(110388028,2449011),(59201907,4679368),rt0,rt2,(145518669,1819948),(153684165,1721480)] [rt158,rt158,rt158,rt158,rt158,rt158,rt158,rt158,rt3,rt8,rt11,rt159,rt159,rt159,rt8,rt159,rt159,rt159,rt2,rt159,rt159,(120403433,2234432),(149824922,1765565),(145518669,1819948),(153684165,1721480)],
quote90 11901 70233040058 6415304075 231567070 1099103 174248471 1498474 [rt3,rt2,rt4,rt1,rt18,rt4,rt4,rt1,rt1,rt1,rt1,rt1,rt2,rt2,rt1,rt1,rt0,rt1,rt0,(98779683,2752416),(52976264,5244061),rt4,(222287429,1151521),(144506508,1835195),(152991712,1729390)] [rt87,rt87,rt87,rt87,rt87,rt87,rt87,rt87,rt87,rt87,rt87,rt160,rt160,rt160,rt87,rt160,rt160,rt160,rt87,rt160,rt160,(118446548,2272016),(146922836,1798797),(144506508,1835195),(152991712,1729390)],
quote90 11901 134544546632 3767153075 226922810 1125337 0 0 [rt0,rt1,rt0,rt0,rt1,rt2,rt2,rt37,rt2,rt3,rt3,rt17,rt182,rt11,rt2,rt0,rt0,rt243,rt2,rt229,rt79,rt2,rt0,rt27,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt33,rt33,rt33,rt5,rt33,rt33,rt33,rt5,rt33,rt33,rt495,rt56,rt27,rt23],
quote90 11901 134544546632 3604922226 226922810 1125337 0 0 [rt2,rt2,rt0,rt18,rt0,rt258,rt1,rt37,rt0,rt0,rt0,rt0,rt182,rt1,rt0,rt1,rt3,rt243,rt0,rt229,rt79,rt1,rt127,rt27,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt33,rt33,rt33,rt5,rt33,rt33,rt33,rt5,rt33,rt33,rt495,rt56,rt27,rt23],
quote90 11901 136564509477 3647907074 271820467 916853 0 0 [rt1,rt0,rt0,rt0,rt1,rt1,rt0,rt457,rt4,rt1,rt2,rt0,rt0,rt4,rt1,rt2,(240078367,1051024),rt2,rt4,(97346803,2793965),(47259957,5895760),rt4,(221745458,1154583),rt267,rt268] [rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt161,rt161,rt161,rt29,rt161,rt161,rt161,rt29,rt161,rt161,(115468534,2329211),(146564616,1804193),rt267,rt268],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt0,rt0,rt2,rt2,rt258,rt0,rt37,rt4,rt0,rt0,rt0,rt0,rt1,rt4,rt8,rt0,rt2,rt0,rt229,rt79,rt1,rt1,rt27,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt33,rt33,rt33,rt5,rt33,rt33,rt33,rt5,rt33,rt33,rt495,rt56,rt27,rt23],
quote90 11901 155956055317 2253091265 202924386 1260898 0 0 [rt1,rt2,rt0,rt0,rt2,rt3,rt0,rt4,rt1,rt8,rt1,rt11,rt3,rt17,rt8,rt0,rt0,rt3,rt8,(118253354,2275726),(63420141,4360162),rt2,rt1,(146204466,1809618),(154153343,1716121)] [rt376,rt376,rt376,rt376,rt376,rt376,rt376,rt376,rt8,rt3,rt2,rt377,rt377,rt377,rt2,rt377,rt377,rt377,rt11,rt377,rt377,(121796041,2207686),(151791254,1743103),(146204466,1809618),(154153343,1716121)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt1,rt1,rt1,rt0,rt4,rt4,rt37,rt1,rt2,rt120,rt1,rt2,rt4,rt2,rt1,rt0,rt0,rt2,rt229,rt79,rt1,rt1,rt27,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt33,rt33,rt33,rt5,rt33,rt33,rt33,rt5,rt33,rt33,rt495,rt56,rt27,rt23],
quote90 11901 147832400691 2013319391 250671290 991188 0 0 [rt1,rt3,rt1,rt1,rt3,rt1,rt3,rt1,rt11,rt8,rt1,rt1,rt1,rt11,rt3,rt8,rt0,rt0,rt0,(106826975,2533943),(57292088,4840330),rt2,(225331223,1134327),(145208172,1824626),(153471744,1723907)] [rt244,rt244,rt244,rt244,rt244,rt244,rt244,rt244,rt244,rt244,rt244,rt378,rt378,rt378,rt2,rt378,rt378,rt378,rt2,rt378,rt378,(119145274,2258596),(148934659,1775734),(145208172,1824626),(153471744,1723907)],
quote90 0 180741298782 0 250671290 991188 0 0 [rt4,rt1,rt4,rt2,rt1,rt18,rt0,rt4,rt0,rt0,rt0,rt0,rt0,rt2,rt3,rt4,rt2,rt0,rt2,(148823517,1777004),(79815150,3434311),rt4,rt1,(148869954,1776473),(155976895,1695291)] [rt162,rt162,rt162,rt162,rt162,rt162,rt162,rt162,rt2,rt0,rt0,rt163,rt163,rt163,rt1,rt163,rt163,rt163,rt0,rt163,rt163,(129786240,2056931),(159433795,1655802),(148869954,1776473),(155976895,1695291)],
quote90 11901 145626153843 3154175681 202924386 1260898 0 0 [rt11,rt3,rt11,rt8,rt3,rt3,rt1,rt1,rt2,rt1,rt3,rt1,rt2,rt0,rt8,rt1,rt11,rt8,rt11,(109275171,2475553),(58605074,4726568),rt0,(226257225,1129097),(145421636,1821410),rt23] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt3,(154809922,1708621),(154809922,1708621),rt379,rt379,rt379,(154809922,1708621),rt379,rt379,rt379,rt2,rt379,rt379,(118425370,2272423),(149546708,1768743),(145421636,1821410),rt23],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt4,rt0,rt1,rt1,rt2,rt1,rt1,rt37,rt4,rt0,rt0,rt18,rt0,rt4,rt4,rt18,rt2,rt0,rt0,rt229,rt79,rt4,rt127,rt27,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt33,rt33,rt33,rt5,rt33,rt33,rt33,rt5,rt33,rt33,rt495,rt56,rt27,rt23],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt2,rt0,rt2,rt0,rt1,rt4,rt4,rt37,rt0,rt0,rt120,rt4,rt182,rt0,rt2,rt4,rt2,rt0,rt2,rt229,rt79,rt4,rt1,rt27,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt33,rt33,rt33,rt5,rt33,rt33,rt33,rt5,rt33,rt33,rt495,rt56,rt27,rt23]]
private theorem success : checkAll pk2_28_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨39421797712700432,58001681436024752,56015108541825288,68686349111039960,51687763245829632,63832575440271544,65111400424505680,71347569464837968⟩,⟨39421795371733664,52426169515573288,51489657792915376,61486352628504224,48498609866249264,58170012797939240,58860611559189440,65524335182628632⟩,⟨35264942082257616,45300451618873920,46209967495320824,54298040926241296,44573500407320368,52518676231159776,50817065455657952,57552650536318576⟩,⟨28243113899640640,42966605531694400,46209960835261376,52417086956665464,41900707853945240,50670954263230704,50817058795598504,55986228741221768⟩,⟨26675082430439596,41914921139870800,44213638090975816,50856070692902192,40358615779613520,49463817349236080,49418971340893168,54701989931921904⟩,⟨20370529627955416,41444898366198680,42021317891764176,49738426257128648,35044859478561144,46112520661003112,47483207146098288,53494808468683520⟩,⟨18207689626450604,31063922281939876,35835376447017968,47368844918919240,30496869556911060,43839062195275248,42024917435652136,50440466964431688⟩,⟨16855796461592518,27977226083342928,33864065642545496,44599735459039224,29598856509428284,40635690289834208,42024915790704128,48419948765953856⟩,⟨18346258816,14913744192834078,30462410571283308,41275232348828368,21756872160603760,31420186460423132,37794069597820816,45788506703575656⟩,⟨17558117304,13083838392842842,30462409783141796,39948504962215072,21756871372462248,30234502936107464,37794068809679304,44807593387120664⟩,⟨17427066166,13083838261791704,30462409652090656,39948504831163936,21756871241411112,30234502805056328,37794068678628168,44807593256069528⟩,⟨13135453352,11208181333032922,15382871360429186,38588605776117576,17556486540980534,29019173708865004,32939344765956372,43802153622935400⟩,⟨13029243920,11208181226823490,15382871254219754,26591039451799324,16720463891650758,28171031108568324,32103322116626596,43553889333544160⟩]
private theorem credit : claim92 pk2_28_24_0_0 mn introIndices startCap (flat92 73370401829927264) qs92 = true := by decide +kernel
private theorem amount : price pk2_28_24_0_0 lg 73370401829927264 ≤ 117956937700100564 := by decide +kernel
theorem cert : Cert pk2_28_24_0_0 vx1 117956937700100564 := approve _ lg mn tickets _ success 73370401829927264 qs92 credit amount
theorem total : totalFee pk2_28_24_0_0 117956937700100564 ≤ 121580334042074243 := by decide +kernel
end pk2_28_24_0_0_v
namespace pk2_28_24_24_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,7598055217,0,129374720],
![0,8128609547,0,0],
![0,0,3180774316,1423572073],
![0,69375671917,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,567126275847,139278911084,0],
![6947688430395,0,0,1408149893],
![9179631314472,117471901005,29557773702,0],
![26681925054377,664485960115,0,0],
![26838815956501,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2458473872530,134545347450,24734594076,470704197]
  | some i => match i.val with
    | 1 => ![720380400232,55813571757,13372966712,223247960]
    | 3 => ![928436571571,67773429575,29421296910,187844865]
    | 4 => ![813267120571,62718006242,21124982316,205298977]
    | 5 => vx40
    | 7 => vx40
    | 9 => ![2458473872530,134545347450,31359373761,470704197]
    | 10 => ![2458473872530,134545347450,24734594076,470704197]
    | 12 => ![3192819362255,149386354368,40189724836,356281474]
    | 13 => vx40
    | 15 => ![2669710417255,139680640903,36605178416,429887234]
    | 16 => ![3789633806026,191756883896,60449060406,296077922]
    | 17 => ![3372815522080,138028901714,35230378036,435922617]
    | 18 => vx40
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt1,rt0,rt0,rt1,rt4,rt2,rt133,rt1,rt1,rt165,rt0,rt2,rt1,rt1,rt4,rt3,rt624,rt0,(79742627,3437752),rt433,rt1,(205121948,1248485),rt534,rt535] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt119,rt119,rt119,rt12,rt119,rt119,rt119,rt12,rt119,rt515,rt8,(135577178,1969701),rt534,rt535],
quote90 11901 67772594972 6509967784 202924386 1260898 159470348 1655385 [rt3,rt2,rt0,rt1,rt2,rt0,rt2,rt4,rt1,rt17,rt2,rt8,rt3,rt11,rt17,rt0,rt2,rt0,rt2,(123710655,2170915),(50993914,5454588),rt2,rt1,(135733155,1967351),(147521263,1791880)] [rt255,rt255,rt255,rt255,rt255,rt255,rt255,rt255,rt255,rt255,rt3,rt434,rt434,rt434,rt8,rt434,rt434,rt434,rt8,rt434,(103450210,2616985),(118490443,2271173),(146569185,1804124),(135733155,1967351),(147521263,1791880)],
quote90 11901 62717195042 6704470359 198648513 1296323 139688597 1907769 [rt2,rt2,rt1,rt4,rt1,rt4,rt4,rt1,rt2,rt1,rt0,rt2,(211478953,1212576),rt0,rt0,rt2,rt1,rt0,rt4,(100981025,2688584),rt625,rt0,(213155125,1203107),rt626,rt627] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt435,rt435,rt435,rt3,rt435,rt435,rt435,rt3,rt435,rt628,(117088298,2298102),(140886778,1889720),rt626,rt627],
quote90 11901 134544546632 3767153075 202924386 1260898 0 0 [rt2,rt0,rt2,rt0,rt2,rt2,rt0,rt37,rt8,rt11,rt2,rt2,rt0,rt3,rt3,rt4,rt245,rt0,rt0,rt104,rt79,rt2,rt1,rt20,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt8,rt5,rt11,rt16,rt16,rt16,rt11,rt16,rt16,rt16,rt5,rt16,rt122,rt436,rt40,rt20,rt21],
quote90 11901 134544546632 3604922226 202924386 1260898 0 0 [rt2,rt1,rt2,rt1,rt0,rt1,rt2,rt37,rt2,rt2,rt0,rt1,rt182,rt2,rt1,rt0,rt245,rt243,rt1,rt104,rt79,rt629,rt1,rt20,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt16,rt16,rt16,rt5,rt16,rt16,rt16,rt5,rt16,rt122,rt436,rt40,rt20,rt21],
quote90 11901 134544546632 3728703959 250671290 991188 0 0 [rt0,rt1,rt2,rt1,rt0,rt4,rt1,(217773368,1177020),rt1,rt0,rt120,rt1,rt0,rt4,rt0,rt0,rt1,rt0,rt4,(94630486,2873112),rt79,rt1,(210753108,1216676),rt20,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt183,rt183,rt183,rt5,rt183,rt183,rt183,rt5,rt183,rt122,rt436,(139299143,1913635),rt20,rt21],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt1,rt1,rt1,rt2,rt0,rt4,rt2,rt37,rt4,rt1,rt120,rt0,rt0,rt4,rt1,rt2,rt0,rt2,rt0,rt104,rt79,rt629,rt1,rt20,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt16,rt16,rt16,rt5,rt16,rt16,rt16,rt5,rt16,rt122,rt436,rt40,rt20,rt21],
quote90 11901 149385537792 2541237664 202924386 1260898 0 0 [rt3,rt1,rt1,rt0,rt2,rt1,rt0,rt1,rt2,rt0,rt0,rt8,rt8,rt8,rt2,rt0,rt0,rt0,rt11,(118823229,2264781),(58463692,4737748),rt3,rt0,(136947586,1949058),(148352097,1782389)] [rt380,rt380,rt380,rt380,rt380,rt380,rt380,rt380,rt8,rt3,rt42,rt437,rt437,rt437,rt3,rt437,rt437,rt437,rt8,rt437,(118603981,2268992),(118748219,2266222),(145347329,1822529),(136947586,1949058),(148352097,1782389)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt1,rt0,rt1,rt1,rt1,rt4,rt37,rt4,rt0,rt0,rt1,rt2,rt4,rt3,rt1,rt245,rt2,rt1,rt104,rt79,rt0,rt1,rt20,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt16,rt16,rt16,rt5,rt16,rt16,rt16,rt5,rt16,rt122,rt436,rt40,rt20,rt21],
quote90 11901 139679805524 2402714553 250671290 991188 0 0 [rt0,rt2,rt1,rt0,rt2,rt1,rt0,rt4,rt11,rt11,rt0,rt2,rt0,rt8,rt2,rt8,rt0,rt0,rt1,(109002554,2482055),rt625,rt2,(216189175,1185969),rt626,rt627] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt438,rt438,rt438,rt3,rt438,rt438,rt438,rt3,rt438,rt628,(116056278,2317923),(142892160,1859512),rt626,rt627],
quote90 0 191756032809 0 250671290 991188 0 0 [rt1,rt0,rt4,rt2,rt4,rt4,rt0,rt4,rt2,rt0,rt4,rt0,rt0,rt0,rt0,rt4,rt0,rt0,rt0,(174328258,1497813),(69391958,3970885),(236057733,1073736),(240897861,1046395),(138724296,1922294),(149567605,1768504)] [rt256,rt256,rt256,rt256,rt256,rt256,rt256,rt256,rt256,rt256,rt0,rt381,rt381,rt381,rt0,rt381,rt381,rt381,rt0,rt381,rt381,(130382111,2047956),(159223586,1658203),(138724296,1922294),(149567605,1768504)],
quote90 11901 138028098627 3464729083 202924386 1260898 0 0 [rt11,rt17,rt8,rt8,rt0,rt2,rt2,(244655344,1025170),rt0,rt0,rt8,rt3,rt8,rt1,rt8,rt2,rt11,rt3,rt3,(105235978,2571889),rt16,rt2,rt2,(137483433,1940986),rt2] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt2,(163142860,1613433),(163142860,1613433),rt439,rt439,rt439,(163142860,1613433),rt439,rt439,rt439,rt2,rt439,(125290323,2140576),(115598167,2326721),(141950516,1873697),(137483433,1940986),rt2],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt1,rt2,rt1,rt1,rt0,rt4,rt2,rt37,rt4,rt0,rt0,(300165209,817227),rt182,rt1,rt0,rt4,rt245,rt243,rt1,rt104,rt79,rt629,rt48,rt20,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt16,rt16,rt16,rt5,rt16,rt16,rt16,rt5,rt16,rt122,rt436,rt40,rt20,rt21],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt1,rt2,rt0,rt4,rt258,rt1,rt37,rt2,rt2,rt120,rt2,rt3,rt2,rt1,rt1,rt2,rt3,rt1,rt104,rt79,rt629,rt48,rt20,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt16,rt16,rt16,rt5,rt16,rt16,rt16,rt5,rt16,rt122,rt436,rt40,rt20,rt21]]
private theorem success : checkAll pk2_28_24_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨39421779048312536,58001662771636848,56015089877437392,68686330446652064,51687744581441736,63832556775883664,65111381760117792,71347550800450072⟩,⟨39421774384694024,52426148528533656,51489636805875736,61486331641464584,48498588879209632,58169991810899600,58860590572149808,65524314195588992⟩,⟨35264921270212824,45300430806829136,46209946683276040,54298020114196488,44573479595275584,52518655419114920,50817044643613176,57552629724273784⟩,⟨28243097789825640,42966589421879408,46209944725446384,52417070846850456,41900691744130248,50670938153415656,50817042685783520,55986212631406784⟩,⟨26675070850593072,41914909560024256,44213626511129272,50856059113055640,40358604199766984,49463805769389488,49418959761046640,54701978352075360⟩,⟨20370518485000272,41895778999703024,42021306748809008,49738415114173480,35044848335605928,45973773586829624,47483196003143136,53494797325728336⟩,⟨18031133132696520,31146988081998988,35835366638642420,47497661332389256,30087965312469040,43839052386899672,42024907627276576,50440457156056120⟩,⟨17483028985475644,27997956926082544,33395453992590656,44697620167899928,29895787690996164,40537506291849896,42024904582731120,48419937557980848⟩,⟨8007237776,14913733853813038,30212968625048028,41357687153416824,21959530864042340,31353171254303196,37794059258799800,45788496364554616⟩,⟨6529613952,13083827364339490,30212967147424204,39990235549612784,21959529386418516,30200575863763932,37794057781175976,44807582358617312⟩,⟨5548681182,13083826383406720,30212966166491432,39990234568680016,21959528405485744,30200574882831160,37794056800243208,44807581377684544⟩,⟨3898880112,11208172096459682,15382862123855946,38588596539544224,17556477304407294,29019164472291764,32939335529383132,43802144386362160⟩,⟨3796524544,11208171994104114,15382862021500378,26591030219079948,16720454658931382,28171021875848948,32103312883907220,43553880100824784⟩]
private theorem credit : claim92 pk2_28_24_24_0 mn introIndices startCap (flat92 73370392527209520) qs92 = true := by decide +kernel
private theorem amount : price pk2_28_24_24_0 lg 73370392527209520 ≤ 114756373989210237 := by decide +kernel
theorem cert : Cert pk2_28_24_24_0 vx1 114756373989210237 := approve _ lg mn tickets _ success 73370392527209520 qs92 credit amount
theorem total : totalFee pk2_28_24_24_0 114756373989210237 ≤ 118379770331183916 := by decide +kernel
end pk2_28_24_24_0_v
namespace pk2_28_24_8_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,7598055217,0,19507487],
![0,0,3180774316,1533439306],
![0,77504281463,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,164765615726,174477284087,0],
![12803193881134,583196605614,0,790750108],
![3198764014166,0,628116558,0],
![28249563852254,397156616392,0,0],
![26707074473191,203965299236,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx23
  | some i => match i.val with
    | 1 => ![720380400232,55813541633,13372966712,223247325]
    | 3 => ![941537924571,67401771187,29217548732,208768505]
    | 4 => ![720380400232,57183323577,22590801182,223247325]
    | 5 => vx23
    | 7 => vx23
    | 9 => ![2511395485568,135418074384,30611507677,460478002]
    | 10 => vx23
    | 12 => ![3080261139516,146654096958,40985188814,414876082]
    | 13 => vx23
    | 15 => ![2669710417255,139915071175,36762812507,441754682]
    | 16 => ![4001301532454,177794483926,55187689712,354573702]
    | 17 => ![3037946178168,138028894894,35275357008,429887234]
    | 18 => vx23
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt0,rt1,rt0,rt2,rt4,rt3,rt133,rt0,rt0,rt165,rt0,rt0,rt1,rt3,rt4,rt2,rt624,rt1,(79742627,3437752),rt433,rt4,(211618027,1211790),rt257,rt382] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt119,rt119,rt119,rt12,rt119,rt119,rt119,rt12,rt119,rt515,(139440583,1911505),(139870800,1905024),rt257,rt382],
quote90 11901 67400978613 6524265434 229979921 1108068 161720680 1629679 [rt2,rt2,rt0,rt0,rt2,rt0,rt0,rt1,rt2,rt3,rt0,rt3,rt0,rt2,rt8,rt3,rt0,rt2,rt8,(123152440,2181636),(51233814,5428660),rt0,rt0,rt630,rt631] [rt164,rt164,rt164,rt164,rt164,rt164,rt164,rt164,rt3,rt3,rt11,rt184,rt184,rt184,rt3,rt184,rt184,rt184,rt3,rt184,rt11,(141445673,1881301),(150723253,1755303),rt630,rt631],
quote90 11901 57182532157 6917412203 170456489 1529890 123734175 2170463 [rt2,rt3,rt0,rt3,rt18,rt4,rt1,(244049521,1028592),rt0,rt0,rt165,rt2,rt3,rt0,rt1,rt3,rt0,rt624,rt1,(104996968,2577590),rt433,rt4,(221170187,1157832),rt257,rt382] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt185,rt185,rt185,rt12,rt185,rt185,rt185,rt12,rt185,rt515,(139440583,1911505),(146184385,1809921),rt257,rt382],
quote90 11901 134544546632 3767153075 226922810 1125337 0 0 [rt0,rt0,rt2,rt3,rt2,rt0,rt1,rt37,rt8,rt8,rt0,rt3,rt3,rt8,rt0,rt3,rt2,rt2,rt0,rt104,rt79,rt1,rt82,rt28,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt8,rt5,rt16,rt16,rt16,rt5,rt16,rt16,rt16,rt17,rt16,rt122,rt496,rt81,rt28,rt26],
quote90 11901 134544546632 3604922226 202924386 1260898 0 0 [rt2,rt0,rt1,rt18,rt2,rt4,rt2,rt37,rt1,rt0,rt0,rt2,rt182,rt0,rt2,rt0,rt245,rt243,rt0,rt104,rt79,rt4,rt82,rt28,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt16,rt16,rt16,rt5,rt16,rt16,rt16,rt5,rt16,rt122,rt496,rt81,rt28,rt26],
quote90 11901 135417289882 3693794933 280839447 885153 0 0 [rt3,rt1,rt1,rt2,rt1,rt18,rt2,(212579854,1206357),rt4,rt1,rt3,rt0,rt0,rt4,rt2,rt2,rt1,(180806009,1444145),rt1,(92581538,2944099),(45986146,6061255),rt4,(216474195,1184359),(139212637,1914938),(149633383,1767753)] [rt200,rt200,rt200,rt200,rt200,rt200,rt200,rt200,rt200,rt200,rt200,rt132,rt132,rt132,rt200,rt132,rt132,rt132,rt200,rt132,(93291064,2919517),(138847388,1920440),(143080528,1856675),(139212637,1914938),(149633383,1767753)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt2,rt3,rt2,rt2,rt1,rt258,rt0,rt37,rt4,rt0,rt2,rt2,rt0,rt1,(244871614,1023949),rt0,rt245,rt243,rt0,rt104,rt79,rt4,rt82,rt28,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt16,rt16,rt16,rt5,rt16,rt16,rt16,rt5,rt16,rt122,rt496,rt81,rt28,rt26],
quote90 11901 146653305691 2661058186 202924386 1260898 0 0 [rt1,rt2,rt2,rt3,rt0,rt2,rt3,rt1,rt0,rt8,rt0,rt3,rt8,rt2,rt11,rt0,rt0,rt3,rt2,(121002583,2222925),(56402642,4918820),rt0,rt0,(140906143,1889429),(150791969,1754518)] [rt383,rt383,rt383,rt383,rt383,rt383,rt383,rt383,rt3,rt2,rt2,rt440,rt440,rt440,rt2,rt440,rt440,rt440,rt3,rt440,(114422774,2352781),(144004922,1842751),(150185789,1761443),(140906143,1889429),(150791969,1754518)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt2,rt4,rt0,rt1,rt1,rt1,rt4,rt37,rt4,rt2,rt0,rt1,rt2,rt1,rt3,rt1,rt2,rt243,rt2,rt104,rt79,rt1,rt1,rt28,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt16,rt16,rt16,rt5,rt16,rt16,rt16,rt5,rt16,rt122,rt496,rt81,rt28,rt26],
quote90 11901 139914281502 2391515198 202924386 1260898 0 0 [rt0,rt2,rt1,rt2,rt0,rt2,rt0,rt1,rt2,rt3,rt2,rt1,rt0,rt3,rt3,rt2,rt2,(192203765,1349717),rt0,(109434427,2471755),rt625,rt1,(222848605,1148351),rt632,rt633] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt441,rt441,rt441,rt3,rt441,rt441,rt441,rt3,rt441,rt628,(140282726,1898819),(147293750,1794478),rt632,rt633],
quote90 0 177793672922 0 250671290 991188 0 0 [rt1,rt0,rt1,rt2,rt4,rt4,rt1,rt4,rt0,rt0,rt1,rt0,rt3,rt0,rt1,rt4,rt0,rt2,rt0,(159913543,1650322),(73267806,3755668),rt4,(241941742,1040499),(143648069,1848126),(152667815,1733090)] [rt262,rt262,rt262,rt262,rt262,rt262,rt262,rt262,rt2,rt262,rt2,rt3,rt3,rt3,rt2,rt3,rt3,rt3,rt2,rt3,rt2,(152355394,1736659),(159913529,1650322),(143648069,1848126),(152667815,1733090)],
quote90 11901 138028098627 3464729083 202924386 1260898 0 0 [rt17,rt17,rt8,rt3,rt1,rt0,rt0,(244967698,1023406),rt2,rt0,rt11,rt0,rt11,rt0,rt3,rt2,rt11,rt2,rt8,(105359208,2568950),(55627813,4987196),rt1,rt1,(140780172,1891326),rt26] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt2,rt2,rt2,rt186,rt186,rt186,rt2,rt186,rt186,rt186,rt2,rt186,(112850897,2390271),(143621280,1848529),(146274945,1808556),(140780172,1891326),rt26],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt2,rt1,rt2,rt4,rt0,rt1,rt3,rt37,rt4,rt2,rt120,rt1,rt182,rt4,(244871614,1023949),rt4,rt2,rt2,rt0,rt104,rt79,rt0,rt82,rt28,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt16,rt16,rt16,rt5,rt16,rt16,rt16,rt5,rt16,rt122,rt496,rt81,rt28,rt26],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt1,rt1,rt0,rt2,rt1,rt1,rt4,rt0,rt2,rt0,rt120,rt1,rt0,rt0,rt0,rt4,rt0,rt0,rt0,rt104,rt79,rt4,rt1,rt28,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt16,rt16,rt16,rt5,rt16,rt16,rt16,rt5,rt16,rt122,rt496,rt81,rt28,rt26]]
private theorem success : checkAll pk2_28_24_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨39421864825265576,58001748548589888,56015175654390432,68686416223605104,51687830358394776,63832642552836704,65111467537070832,71347636577403112⟩,⟨39421860790058888,52426234933898520,51489723211240600,61486418046829448,48498675284574496,58170078216264464,58860676977514672,65524400600953856⟩,⟨35265007845668300,45300517382284608,46210033258731488,54298106689651952,44573566170731040,52518741994570280,50817131219068640,57552716299729264⟩,⟨28243163697257556,42966655329311328,46210010632878272,52417136754282352,41900757651562160,50671004060847472,50817108593215424,55986278538838688⟩,⟨26675116802080840,41914955511512048,44213672462617040,50856105064543408,40358650151254768,49463851720877192,49419005712534424,54702024303563144⟩,⟨20370564570439316,41701013207545872,42021352834247976,49738461199612448,35044894421044960,46033761788451984,47483242088582128,53494843411167296⟩,⟨17788396988108886,31575205788912784,35835405413101360,47442039570392136,29990918613558036,43839091161358584,42024946401735536,50440495930515024⟩,⟨17788393996766878,28265083202039772,33245131819785424,44655362177649312,29966330761096952,40514235553644880,42024943410393528,48419976385643216⟩,⟨43153219672,14913768999794934,30153780207381620,41377302334727312,17556516558746854,32808908463768644,37794094404781712,45788531510536504⟩,⟨41735670584,13083862570396122,30153778789832532,40000181637749344,17556515141197766,30937447916769032,37794092987232624,44807617564673944⟩,⟨41601741782,13083862436467320,30153778655903728,40000181503820544,17556515007268964,30937447782840232,37794092853303824,44807617430745144⟩,⟨40628049288,11208208825628858,15382898853025122,38588633268713400,17556514033576470,29019201201460944,32939372258552308,43802181115531336⟩,⟨40521669160,11208208719248730,15382898746644994,26591066944224564,16720491384075998,28171058600993572,32103349609051836,43553916825969400⟩]
private theorem credit : claim92 pk2_28_24_8_0 mn introIndices startCap (flat92 73370469133550128) qs92 = true := by decide +kernel
private theorem amount : price pk2_28_24_8_0 lg 73370469133550128 ≤ 115627222802687914 := by decide +kernel
theorem cert : Cert pk2_28_24_8_0 vx1 115627222802687914 := approve _ lg mn tickets _ success 73370469133550128 qs92 credit amount
theorem total : totalFee pk2_28_24_8_0 115627222802687914 ≤ 119250619144661593 := by decide +kernel
end pk2_28_24_8_0_v
namespace pk2_28_28_12_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,6923388368,540076208,0],
![0,9763247869,0,0],
![0,8724775680,0,2072031150],
![10247365586,99392641975,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![331300261463,314147112087,181378510663,137047673],
![13706080121451,407836344205,0,40684322],
![31383657572164,201668590,0,0],
![0,409208978299,0,0],
![26707074473191,177988316575,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx24
  | some i => match i.val with
    | 1 => ![720380386672,55813538277,13372967272,223247340]
    | 3 => ![1305883058490,69211064631,23208622272,184914928]
    | 4 => ![1005908865111,69785424526,18084955212,204553388]
    | 5 => vx24
    | 7 => vx24
    | 9 => ![1328604353086,108586738642,24158996317,556381394]
    | 10 => vx24
    | 12 => ![2149979486145,121350215939,35731215052,492475358]
    | 13 => vx24
    | 15 => ![2030822228351,121350133624,31409054777,500276138]
    | 16 => ![2981883732145,188093774314,49699296027,438010058]
    | 17 => ![2254123067866,114426772603,33079565972,485657158]
    | 18 => vx24
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt0,rt0,rt0,rt0,rt298,rt0,rt206,rt3,rt466,rt299,(235660985,1075977),(103420006,2617861),rt0,(192249747,1349336),rt0,rt3,(93993820,2895170),rt0,(60045082,4612688),(29972797,9373126),rt4,(210668293,1217155),rt491,rt607] [rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt24,rt174,rt174,rt174,rt608,rt174,rt174,rt174,rt608,rt174,(60805141,4552581),rt491,(139243065,1914480),rt491,rt607],
quote90 11901 69210275859 6454654131 246419756 1015204 170892567 1526277 [rt1,rt0,rt0,rt0,rt0,rt2,rt0,(216750321,1182799),rt2,rt11,(132733186,2012541),rt8,(149800112,1765848),rt3,rt11,rt0,rt0,(136146624,1961123),rt8,(86992083,3137750),(40693929,6867112),rt1,rt0,rt609,rt610] [rt151,rt151,rt151,rt151,rt151,rt151,rt151,rt151,rt8,rt3,rt17,rt175,rt175,rt175,rt11,rt175,rt175,rt175,rt2,rt175,(82554861,3318622),(144412926,1836605),(145979815,1813002),rt609,rt610],
quote90 11901 69784640740 6432555890 237959878 1062991 172777179 1510663 [rt1,rt2,rt0,rt0,rt4,(247085834,1011441),rt4,(181169299,1441136),rt0,(181083066,1441850),(111563526,2420975),rt0,(126037906,2126218),rt0,rt2,rt0,rt2,(114550218,2349742),rt1,(72954639,3772768),(35201105,7959446),rt1,(215551182,1189573),rt611,rt612] [rt115,rt115,rt115,rt115,rt115,rt115,rt115,rt115,rt115,rt115,rt115,rt176,rt176,rt176,rt613,rt176,rt176,rt176,rt613,rt176,(71411693,3857020),(141693257,1877572),(142470454,1865865),rt611,rt612],
quote90 11901 108585844240 4798309674 171638965 1520093 0 0 [rt2,rt1,rt0,rt0,rt2,rt52,rt1,rt44,rt3,rt8,rt47,rt11,rt221,rt8,rt261,rt1,rt222,rt223,rt0,rt224,rt225,rt0,rt82,rt28,rt26] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt35,rt35,rt35,rt103,rt35,rt35,rt35,rt103,rt35,rt226,rt497,rt81,rt28,rt26],
quote90 11901 108585844240 4666334022 171638965 1520093 0 0 [rt1,rt0,rt1,rt4,rt1,rt52,rt0,rt44,rt2,rt58,rt47,rt2,rt221,rt1,rt261,rt0,rt222,rt223,rt3,rt224,rt225,rt1,rt1,rt28,rt26] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt35,rt35,rt35,rt103,rt35,rt35,rt35,rt103,rt35,rt226,rt497,rt81,rt28,rt26],
quote90 11901 108585844240 4767031115 178336142 1464608 0 0 [rt0,rt2,rt1,rt0,rt2,(207659310,1234152),rt2,rt301,rt0,rt302,rt303,rt1,(106056054,2552330),rt0,rt1,rt1,(166885588,1570680),(96389606,2821721),(229964210,1108157),(67043145,4117126),(30582140,9183980),rt18,(213551813,1200866),rt614,rt615] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt93,rt93,rt93,rt177,rt177,rt177,rt616,rt177,rt177,rt177,rt616,rt177,(62041303,4457262),(139406262,1912022),(141148953,1885771),rt614,rt615],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt0,rt2,rt0,rt1,rt0,rt52,rt2,rt44,rt4,rt58,rt47,rt2,rt221,rt0,rt261,rt0,rt222,rt223,rt2,rt224,rt225,rt1,rt1,rt28,rt26] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt35,rt35,rt35,rt103,rt35,rt35,rt35,rt103,rt35,rt226,rt497,rt81,rt28,rt26],
quote90 11901 121349343159 3770749418 250671290 991188 0 0 [rt3,rt1,rt0,rt1,rt2,rt1,rt0,(223976337,1141981),rt1,rt3,rt2,rt2,rt3,rt17,rt2,rt0,rt1,rt2,rt17,(99373345,2735202),(45622333,6110849),rt1,rt1,rt617,rt618] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt11,rt178,rt178,rt178,rt3,rt178,rt178,rt178,rt8,rt178,(92553003,2945088),(146853133,1799847),(149075130,1774130),rt617,rt618],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt2,rt4,rt0,rt4,rt2,rt52,rt1,rt44,rt1,rt3,rt47,rt1,rt221,rt0,rt261,rt1,rt222,rt223,rt3,rt224,rt225,rt1,rt82,rt28,rt26] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt35,rt35,rt35,rt103,rt35,rt35,rt35,rt103,rt35,rt226,rt497,rt81,rt28,rt26],
quote90 11901 121349343159 3278238632 272593583 914136 0 0 [rt2,rt2,rt2,rt1,rt0,rt0,rt2,(218118378,1175071),rt8,rt3,(143318433,1853091),rt2,(161681682,1630125),rt11,rt0,rt3,rt0,rt2,rt0,(87531810,3119050),(43440449,6425780),rt2,rt1,(141294118,1883584),(151057396,1751486)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt8,rt8,rt11,rt442,rt442,rt442,rt3,rt442,rt442,rt442,rt3,rt442,(88126664,3098441),(145772814,1816120),(146114746,1810970),(141294118,1883584),(151057396,1751486)],
quote90 0 188092984468 0 250671290 991188 0 0 [rt4,rt0,rt18,rt2,rt4,rt18,rt2,rt4,rt0,rt0,rt0,rt4,rt2,rt2,rt4,rt0,rt0,rt0,rt0,(137642060,1938597),(60855327,4548612),rt4,rt1,rt619,rt620] [rt118,rt118,rt118,rt118,rt118,rt118,rt118,rt118,rt1,rt118,rt118,rt179,rt179,rt179,(237395343,1066180),rt179,rt179,rt179,rt2,rt179,(123455838,2175809),(154395467,1713355),(158642309,1664843),rt619,rt620],
quote90 11901 114425954791 4429413578 250671290 991188 0 0 [rt3,rt42,rt17,rt2,rt2,rt1,rt0,(208716213,1228182),rt0,rt0,rt11,rt0,rt8,rt0,rt2,rt0,rt8,rt3,rt8,(92108553,2960486),(47529309,5860765),rt3,rt1,(141958882,1873571),rt26] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt3,rt2,rt493,rt180,rt180,rt180,rt493,rt180,rt180,rt180,rt493,rt180,(96421644,2820792),(147258932,1794876),(147258932,1794876),(141958882,1873571),rt26],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt1,rt2,rt1,rt4,rt0,rt52,rt0,rt44,rt0,rt58,rt47,rt2,rt221,rt2,rt261,rt0,rt222,rt223,(214279725,1196755),rt224,rt225,rt4,rt82,rt28,rt26] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt35,rt35,rt35,rt103,rt35,rt35,rt35,rt103,rt35,rt226,rt497,rt81,rt28,rt26],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt1,rt2,rt1,rt2,rt1,rt52,rt4,rt44,rt2,rt58,rt47,(232712413,1092633),rt221,rt1,rt261,rt3,rt222,rt223,rt2,rt224,rt225,rt4,rt1,rt28,rt26] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt35,rt35,rt35,rt103,rt35,rt35,rt35,rt103,rt35,rt226,rt497,rt81,rt28,rt26]]
private theorem success : checkAll pk2_28_28_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨26412424159367772,44992307882692096,43005734988492632,55676975557707304,38678389692496976,50823201886938888,52102026871173032,58338195911505312⟩,⟨26412416760519812,39416790904359440,38480279181701520,48476974017290376,35489231255035416,45160634186725392,45851232947975600,52514956571414800⟩,⟨26412416053292164,35710080227391280,33200588665206872,41288662096127352,31564121577206424,39509297401045680,37807686625544032,44543271706204624⟩,⟨23765248586897844,33547828558150200,33200584478314424,39407710599718512,31564117390313976,37661577906283632,37807682438651584,42976852384274832⟩,⟨22381088833944320,32849068807487792,32152209785282488,38284865787284912,31007051294497016,36913400104829416,36759539010040216,41743611147190912⟩,⟨19746866615737544,32638031788658448,28730558008107568,37605390517399656,26604360632825772,35786909435189704,35385392990592852,40686700324345936⟩,⟨12422320228122362,25058921447176828,26163786074692756,36186142202164504,22882690104359172,34322944461658296,31297055976422484,38557200658141992⟩,⟨12422312538180718,22024951226786212,23999740379293512,33779834556209832,22882682414417528,31576209035581900,31297048286480840,36814081308020608⟩,⟨13614751932,13393126584329674,21684254056504092,31428857135758244,12416437254429024,26098481298581560,28089189684232620,34932342836810664⟩,⟨12967636532,11749799192480808,21684253409388692,30233199669102456,12416436607313624,24419702241140700,28089189037117220,34092691496127408⟩,⟨11166279772,11749797391124048,21684251608031932,30233197867745696,12416434805956864,24419700439783940,28089187235760460,34092689694770648⟩,⟨7966235576,10065384277728050,10933539654007464,29007646427672560,12416431605912668,22698949369156144,23349963293684556,33232044533819400⟩,⟨7860207976,10065384171700450,10933539547979864,20998915859472336,11825173231329016,22097350925441492,22758704919100904,33030882613213376⟩]
private theorem credit : claim92 pk2_28_28_12_0 mn introIndices startCap (flat92 60361028197623872) qs92 = true := by decide +kernel
private theorem amount : price pk2_28_28_12_0 lg 60361028197623872 ≤ 97282913153848000 := by decide +kernel
theorem cert : Cert pk2_28_28_12_0 vx1 97282913153848000 := approve _ lg mn tickets _ success 60361028197623872 qs92 credit amount
theorem total : totalFee pk2_28_28_12_0 97282913153848000 ≤ 100906309495821679 := by decide +kernel
end pk2_28_28_12_0_v
namespace pk2_28_28_24_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,96280333035,4823686766,124222656],
![0,0,0,1393156157],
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
![0,567839198770,139461559010,341679852],
![7526473961048,0,0,1062113834],
![35851280796645,107714519908,29375125775,0],
![0,662352421934,0,0],
vx35] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx25
  | some i => match i.val with
    | 1 => ![720380425973,55813571758,13372966873,223247959]
    | 3 => ![1192435681973,68610789623,25407562233,156401479]
    | 4 => ![965260783973,67742778465,18726410010,165374789]
    | 5 => vx25
    | 7 => vx25
    | 9 => ![2012582956132,124746940689,26312750230,486665404]
    | 10 => vx25
    | 12 => ![2592211751807,141955745453,38700843847,361433602]
    | 13 => vx25
    | 15 => ![2341167965197,134524574628,34485697162,410624224]
    | 16 => ![3488845568760,174940113780,53755768167,259903186]
    | 17 => ![2901851285760,139062595030,32277658527,375330184]
    | 18 => vx25
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt1,rt0,rt0,rt3,rt4,rt1,rt204,rt4,rt0,rt403,rt1,(154744287,1709371),rt1,rt2,rt2,(193861830,1335980),(140640164,1893435),rt2,(78606947,3491639),(35770377,7832702),(208415025,1229883),rt543,rt462,rt463] [rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt443,rt443,rt443,rt25,rt443,rt443,rt443,rt25,rt443,(72566563,3793959),rt8,rt464,rt462,rt463],
quote90 11901 68609985757 6477749825 243927623 1029281 168825088 1548525 [rt0,rt1,rt0,rt0,rt1,rt1,rt2,(249322609,998806),rt0,rt3,(171174807,1523938),rt2,rt2,rt3,rt3,rt3,rt1,rt0,rt8,(111578440,2420620),(44414176,6281918),rt0,rt0,(136355873,1957971),(147947286,1787013)] [rt384,rt384,rt384,rt384,rt384,rt384,rt384,rt384,rt3,rt8,rt8,rt385,rt385,rt385,rt8,rt385,rt385,rt385,rt8,rt385,rt385,(118722698,2266712),(143536132,1849812),(136355873,1957971),(147947286,1787013)],
quote90 11901 67741991528 6511145227 235774487 1075336 165795388 1583134 [rt2,rt0,rt0,rt1,rt1,rt4,rt4,rt1,rt1,rt0,rt2,rt0,rt2,rt3,rt2,rt0,rt1,(158270141,1669095),rt4,(93273915,2920111),(40254380,6944631),(213798667,1199472),rt1,(135679577,1968158),(147484608,1792298)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt444,rt444,rt444,rt3,rt444,rt444,rt444,rt3,rt444,(81663159,3355001),(118396432,2272978),(138960000,1918744),(135679577,1968158),(147484608,1792298)],
quote90 11901 123366550277 4211176221 202924386 1260898 0 0 [rt0,rt0,rt0,rt0,rt2,rt0,rt1,rt49,rt3,rt11,rt55,rt2,rt634,rt3,rt2,rt0,rt0,rt498,rt0,rt104,rt499,rt0,rt48,rt20,rt21] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt16,rt16,rt16,rt9,rt16,rt16,rt16,rt9,rt16,rt500,rt501,rt40,rt20,rt21],
quote90 11901 123366550277 4061973469 202924386 1260898 0 0 [rt0,rt1,rt2,rt4,rt2,rt4,rt1,rt49,rt2,rt0,rt55,rt2,rt634,rt1,rt1,rt0,rt245,rt498,rt1,rt104,rt499,(207018375,1237772),rt48,rt20,rt21] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt16,rt16,rt16,rt9,rt16,rt16,rt16,rt9,rt16,rt500,rt501,rt40,rt20,rt21],
quote90 11901 124746126335 4120632867 241401308 1043551 0 0 [rt0,rt0,rt0,rt1,rt2,rt0,rt2,(182727373,1428227),rt2,rt0,(142031259,1872481),rt0,(159425138,1655901),rt1,rt0,rt3,(210381296,1218776),(144894380,1829352),rt4,(85305251,3206416),(36852393,7598611),(209714129,1222545),rt1,(135126484,1976490),(147106218,1796621)] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt516,rt516,rt516,rt445,rt445,rt445,rt516,rt445,rt445,rt445,rt516,rt445,rt132,(115212351,2334131),(136967834,1948753),(135126484,1976490),(147106218,1796621)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt2,rt0,rt1,rt0,rt4,rt1,rt49,rt1,rt1,rt55,rt0,rt2,rt4,rt1,rt0,rt245,rt498,rt2,rt104,rt499,rt1,rt48,rt20,rt21] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt16,rt16,rt16,rt9,rt16,rt16,rt16,rt9,rt16,rt500,rt501,rt40,rt20,rt21],
quote90 11901 141954910497 2867103700 327800896 720094 0 0 [rt1,rt1,rt0,rt0,rt0,rt1,rt3,rt4,rt0,rt3,rt0,rt8,rt8,rt3,rt3,rt3,rt1,rt0,rt11,(119245233,2256677),(47465969,5868994),rt0,rt0,(136852032,1950497),(148286725,1783136)] [rt386,rt386,rt386,rt386,rt386,rt386,rt386,rt386,rt8,rt3,rt2,rt387,rt387,rt387,rt8,rt387,rt387,rt387,rt2,rt387,rt387,(119985307,2242463),(145452830,1820940),(136852032,1950497),(148286725,1783136)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt1,rt3,rt1,rt1,rt4,rt0,rt49,rt4,rt3,rt55,rt4,rt634,rt4,rt3,rt4,rt2,rt498,rt3,rt104,rt499,rt0,rt48,rt20,rt21] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt16,rt16,rt16,rt9,rt16,rt16,rt16,rt9,rt16,rt500,rt501,rt40,rt20,rt21],
quote90 11901 134523714562 2648986671 202924386 1260898 0 0 [rt2,rt2,rt3,rt3,rt0,rt3,rt3,rt1,rt17,rt3,rt3,rt3,rt2,rt2,rt1,rt8,rt0,(168550604,1551661),rt0,(107696886,2513196),(42869110,6513636),rt1,(215695321,1188758),(136104678,1961755),(147775434,1788976)] [rt230,rt230,rt230,rt230,rt230,rt230,rt230,rt230,rt230,rt230,rt230,rt42,rt42,rt42,rt3,rt42,rt42,rt42,rt230,rt42,rt42,(117924222,2282048),(142565743,1864429),(136104678,1961755),(147775434,1788976)],
quote90 0 174939260093 0 250671290 991188 0 0 [rt1,rt0,rt4,rt1,rt4,rt1,rt0,rt18,rt1,rt2,rt0,rt1,rt0,rt18,rt0,rt1,rt1,rt4,rt0,(160491601,1643719),(63884229,4327481),(242169447,1039212),(235664306,1075958),(139521300,1910289),(150112863,1762276)] [rt263,rt263,rt263,rt263,rt263,rt263,rt263,rt263,rt1,rt1,rt1,rt388,rt388,rt388,rt2,rt388,rt388,rt388,rt263,rt388,rt388,rt3,(155764422,1697718),(139521300,1910289),(150112863,1762276)],
quote90 11901 139061779088 3422479721 202924386 1260898 0 0 [rt3,rt3,rt8,rt8,rt1,rt2,rt3,rt1,rt0,rt0,rt3,rt1,rt42,rt2,rt3,rt2,rt8,rt3,rt3,(101647464,2669259),(53135780,5228442),rt0,rt0,(137773825,1936612),(148917355,1775932)] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt0,rt0,rt446,rt446,rt446,rt0,rt446,rt446,rt446,rt0,rt446,(107795366,2510847),(119182880,2257874),(141053388,1887211),(137773825,1936612),(148917355,1775932)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt0,rt0,rt4,rt1,rt1,rt1,rt49,rt4,rt0,rt55,rt4,rt634,rt4,(244871614,1023949),rt3,rt3,rt498,rt0,rt104,rt499,(207018375,1237772),rt1,rt20,rt21] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt16,rt16,rt16,rt9,rt16,rt16,rt16,rt9,rt16,rt500,rt501,rt40,rt20,rt21],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt2,rt0,rt3,rt0,rt4,rt1,rt1,rt49,rt4,rt0,rt3,rt1,rt2,rt4,rt2,rt1,rt3,rt498,rt1,rt104,rt499,(207018375,1237772),rt48,rt20,rt21] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt16,rt16,rt16,rt9,rt16,rt16,rt16,rt9,rt16,rt500,rt501,rt40,rt20,rt21]]
private theorem success : checkAll pk2_28_28_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨33350583857373608,51930467580697920,49943894686498464,62615135255713136,45616549390502808,57761361584944736,59040186569178864,65276355609511144⟩,⟨33350579147342544,46354953291182176,45418441568524256,55415136404113104,42427393641858152,52098796573548120,52789395334798328,59453118958237528⟩,⟨31768497382670852,41045843986542672,40138751585296008,48226825016216488,38502284497295560,46447460321134800,44745849545633160,51481434626293760⟩,⟨26172711921546792,38888318610634776,40138748675404816,46345874796808904,37649353878982880,44599742103374016,44745846635741968,49915016581365224⟩,⟨24696684899033608,37980058201191168,38586964025070560,45022233894786192,36093569673746040,43665909812005456,43526547653575376,48661148178411352⟩,⟨17591950536189914,37641933470561304,36850678879380160,44141961678151032,31080397077087548,41253712405468472,41860662808624928,47537412172607688⟩,⟨15152309351239908,28262667497282640,31348184707345992,42284810402002728,26610688136885572,39471754776123016,37031786097801856,44928596405761288⟩,⟨15152306781867436,25114956561843964,28994238455473408,39658997933913136,26610685567513100,36383897046280952,37031783528429384,43032623063149144⟩,⟨13557889776,14233360635444248,26225851914141940,36750189452889032,15122442247491406,29671960626227004,33270311457425492,40750437614650576⟩,⟨10077589112,12486934200842422,26225848433841276,35458856213232896,15122438767190742,27886740166940376,33270307977124828,39832627243892848⟩,⟨9958008734,12486934081262044,26225848314260896,35458856093652520,15122438647610364,27886740047360000,33270307857544448,39832627124312472⟩,⟨7358365032,10696847953459652,13339914067465110,34135240490669464,15122436047966662,26056890044255684,28462342757066744,38891872461950272⟩,⟨7253607224,10696847848701844,13339913962707302,24036754557801920,14402320291323062,25325459363745680,27742227000423140,38665366072845760⟩]
private theorem credit : claim92 pk2_28_28_24_0 mn introIndices startCap (flat92 67299197839209136) qs92 = true := by decide +kernel
private theorem amount : price pk2_28_28_24_0 lg 67299197839209136 ≤ 106184009306496503 := by decide +kernel
theorem cert : Cert pk2_28_28_24_0 vx1 106184009306496503 := approve _ lg mn tickets _ success 67299197839209136 qs92 credit amount
theorem total : totalFee pk2_28_28_24_0 106184009306496503 ≤ 109807405648470182 := by decide +kernel
end pk2_28_28_24_0_v
namespace pk2_28_8_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,2020818749,0,126417247],
![0,0,5903164803,0],
vx0,
![0,119883231002,0,1243012526],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,127963902655,188225807418,0],
![17514560659586,627840214795,0,753231787],
![396966861249,13765523331,0,0],
![29985031231928,343703802811,0,0],
![26371851282980,199008980304,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx26
  | some i => match i.val with
    | 1 => ![720380400233,55813552680,13372967048,223247426]
    | 3 => ![1376691435533,69905671819,21836147568,190663146]
    | 4 => ![1036696670573,70233826244,17599101647,207543666]
    | 5 => vx26
    | 7 => vx26
    | 9 => ![2580960868200,136565344559,29628438631,447631283]
    | 10 => vx26
    | 12 => ![3441475519697,155422257819,36984847623,404907303]
    | 13 => vx26
    | 15 => ![3121196755637,145626967738,32993504111,420808163]
    | 16 => ![4358865054960,180742174440,48417439971,359359683]
    | 17 => ![3429366468257,144526123422,33953222891,411205743]
    | 18 => vx26
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt1,rt2,rt0,rt2,rt4,rt0,rt133,rt1,rt3,rt165,rt1,rt1,rt0,rt0,rt4,rt1,rt0,rt1,(87201231,3130503),rt433,rt4,(228035434,1119052),(150258647,1760610),(156507603,1689228)] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt181,rt181,rt181,rt12,rt181,rt181,rt181,rt12,rt181,(71045592,3877011),(150258647,1760610),(150722015,1755317),(150258647,1760610),(156507603,1689228)],
quote90 11901 69904761109 6427934352 202924386 1260898 173171319 1507398 [rt2,rt1,rt3,rt0,rt0,rt0,rt0,rt1,rt3,rt2,(228167579,1118306),rt8,rt1,rt2,rt3,rt1,rt4,rt0,rt3,(110388028,2449011),(59201907,4679368),rt0,(236805569,1069512),(152212477,1738292),(157844285,1673959)] [rt158,rt158,rt158,rt158,rt158,rt158,rt158,rt158,rt2,rt8,rt8,rt159,rt159,rt159,rt2,rt159,rt159,rt159,rt3,rt159,rt159,(154113556,1716576),(156518714,1689101),(152212477,1738292),(157844285,1673959)],
quote90 11901 70233040058 6415304075 231567070 1099103 174248471 1498474 [rt2,rt0,rt2,rt0,rt1,rt4,rt1,(209384940,1224404),rt0,rt0,rt2,rt0,rt0,rt0,rt2,rt2,rt1,rt0,rt4,(98779683,2752416),(52976264,5244061),rt4,(232414848,1094314),(151200316,1749854),(157151832,1681869)] [rt87,rt87,rt87,rt87,rt87,rt87,rt87,rt87,rt87,rt87,rt87,rt160,rt160,rt160,rt87,rt160,rt160,rt160,rt87,rt160,rt160,(152624299,1733587),(153616628,1722252),(151200316,1749854),(157151832,1681869)],
quote90 11901 134544546632 3767153075 226922810 1125337 0 0 [rt2,rt0,rt0,rt2,rt0,rt1,rt1,rt37,rt2,rt3,rt0,rt2,rt182,rt8,rt1,rt3,rt3,rt0,rt3,rt229,rt79,rt0,rt2,rt45,rt46] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt5,rt5,rt33,rt33,rt33,rt8,rt33,rt33,rt33,rt8,rt33,rt33,rt502,rt95,rt45,rt46],
quote90 11901 134544546632 3604922226 202924386 1260898 0 0 [rt3,rt1,rt1,rt4,rt1,rt1,rt2,rt37,rt1,rt0,rt120,rt3,rt182,rt1,rt1,rt0,rt0,rt243,rt3,rt229,rt79,rt4,rt211,rt45,rt46] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt33,rt33,rt33,rt5,rt33,rt33,rt33,rt5,rt33,rt33,rt502,rt95,rt45,rt46],
quote90 11901 136564509477 3647907074 271820467 916853 0 0 [rt0,rt1,rt0,rt3,rt3,rt4,rt2,rt1,rt4,rt0,(182142614,1433072),rt2,rt0,rt4,rt2,rt0,(240078367,1051024),(185814315,1402652),rt18,(97346803,2793965),(47259957,5895760),rt4,rt1,(150270963,1760470),(156516029,1689132)] [rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt161,rt161,rt161,rt29,rt161,rt161,rt161,rt29,rt161,rt161,(150277311,1760397),(153258408,1726344),(150270963,1760470),(156516029,1689132)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt2,rt0,rt0,rt0,rt0,rt4,rt1,rt37,rt4,rt3,rt0,rt0,rt182,rt1,rt1,rt0,rt2,rt243,rt2,rt229,rt79,rt18,rt1,rt45,rt46] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt33,rt33,rt33,rt5,rt33,rt33,rt33,rt5,rt33,rt33,rt502,rt95,rt45,rt46],
quote90 11901 155421412317 2276537737 202924386 1260898 0 0 [rt1,rt1,rt1,rt2,rt0,rt0,rt1,rt4,rt2,rt3,rt2,rt8,rt17,rt11,rt2,rt0,rt2,rt2,rt3,(117501348,2290169),(63016835,4388564),rt2,rt1,(152832705,1731207),(158268605,1669112)] [rt389,rt389,rt389,rt389,rt389,rt389,rt389,rt389,rt3,rt8,rt8,rt390,rt390,rt390,rt11,rt390,rt390,rt390,rt8,rt390,rt390,(155435667,1701473),(158297044,1668787),(152832705,1731207),(158268605,1669112)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt1,rt4,rt0,rt4,rt0,rt4,rt1,rt37,rt0,rt0,rt2,rt4,rt0,rt1,rt2,rt1,rt0,rt2,rt2,rt229,rt79,rt1,rt211,rt45,rt46] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt33,rt33,rt33,rt5,rt33,rt33,rt33,rt5,rt33,rt33,rt502,rt95,rt45,rt46],
quote90 11901 145626153843 2118697106 202924386 1260898 0 0 [rt0,rt1,rt0,rt1,rt2,rt0,rt3,(229121498,1112917),rt8,rt3,rt3,rt0,rt2,rt3,rt2,rt3,rt0,rt1,rt0,(106566160,2540164),(57152211,4852673),rt0,(235359992,1077677),(151879239,1742098),(157616306,1676563)] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt3,(150972070,1752461),rt2,rt391,rt391,rt391,(150972070,1752461),rt391,rt391,rt391,rt2,rt391,rt391,(152756148,1732081),(155563247,1700016),(151879239,1742098),(157616306,1676563)],
quote90 0 180741298782 0 250671290 991188 0 0 [rt4,rt3,rt1,rt4,rt1,rt1,rt0,rt1,rt0,rt0,rt0,rt2,rt1,rt0,rt2,rt1,rt0,rt0,rt2,(148823517,1777004),(79815150,3434311),rt4,rt4,(155563762,1700010),(160137015,1647769)] [rt162,rt162,rt162,rt162,rt162,rt162,rt162,rt162,rt2,rt0,rt0,rt163,rt163,rt163,rt3,rt163,rt163,rt163,rt3,rt163,rt163,(162361991,1622353),(166127587,1579339),(155563762,1700010),(160137015,1647769)],
quote90 11901 144525250684 3199172619 250671290 991188 0 0 [rt11,rt11,rt8,rt2,rt1,rt1,rt2,rt0,rt0,rt0,rt8,rt0,rt3,rt2,rt17,rt0,rt2,rt3,rt2,(109195527,2477453),(62795104,4404178),rt1,rt1,(152796656,1731619),(158243943,1669394)] [rt392,rt392,rt392,rt392,rt392,rt392,rt392,rt392,rt2,rt2,(148778337,1777520),rt447,rt447,rt447,(165878217,1582187),rt447,rt447,rt447,(165878217,1582187),rt447,(94551041,2875864),(152454993,1735521),(156220589,1692507),(152796656,1731619),(158243943,1669394)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt0,rt0,rt4,rt0,rt4,rt2,rt37,rt4,rt2,rt0,rt1,rt2,rt1,rt1,rt1,rt0,rt2,rt2,rt229,rt79,rt4,rt211,rt45,rt46] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt33,rt33,rt33,rt5,rt33,rt33,rt33,rt5,rt33,rt33,rt502,rt95,rt45,rt46],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt2,rt2,rt1,rt0,rt4,rt258,rt4,rt37,rt1,rt2,rt120,rt2,rt0,rt2,rt0,rt18,rt1,rt243,rt0,rt229,rt79,rt18,rt1,rt45,rt46] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt33,rt33,rt33,rt5,rt33,rt33,rt33,rt5,rt33,rt33,rt502,rt95,rt45,rt46]]
private theorem success : checkAll pk2_28_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨39421846126655576,58001729849979904,56015156955780440,68686397524995112,51687811659784784,63832623854226696,65111448838460832,71347617878793120⟩,⟨39421826259851976,52426200403691608,51489688681033696,61486383516622544,48498640754367584,58170043686057560,58860642447307760,65524366070746952⟩,⟨35264973037412832,45300482574029136,46209998450476040,54298071881396512,44573531362475584,52518707186315008,50817096410813160,57552681491473792⟩,⟨28243138506524304,42966630138578072,46209985442145048,52417111563549136,41900732460828912,50670978870114376,50817083402482168,55986253348105440⟩,⟨26675100882833228,41914939592264432,44213656543369440,50856089145295824,40358634232007152,49463835801629712,49418989793286792,54702008384315536⟩,⟨20370548158014372,41444916896257368,42021336421823088,49738444787187568,35044878008620064,46112539191062080,47483225676157216,53494826998742424⟩,⟨18260945230893844,31047116650761736,35835392044905428,47368860516806632,30496885154799060,43839077793162688,42024933033539600,50440482562319136⟩,⟨16927142910808974,27977237461673748,33846243253155308,44599746837370320,29598867887759396,40635701668165472,42024927169035280,48419960144285000⟩,⟨28400521736,14913754247097002,30462420625546228,41275242403091192,21798459657288944,31406450503109712,37794079652083760,45788516757838576⟩,⟨26953973312,13083847788698852,30462419178997804,39948514358070992,21798458210740520,30227554474251992,37794078205535336,44807602782976672⟩,⟨26821145872,13083847655871412,30462419046170364,39948514225243552,21798458077913080,30227554341424552,37794078072707896,44807602650149232⟩,⟨22546643296,11208190744222868,15382880771619130,38588615187307408,17556495952170478,29019183120054948,32939354177146316,43802163034125344⟩,⟨22444675192,11208190642254764,15382880669651026,26591048867230596,16720473307082030,28171040523999596,32103331532057868,43553898748975432⟩]
private theorem credit : claim92 pk2_28_8_0_0 mn introIndices startCap (flat92 73370453395459616) qs92 = true := by decide +kernel
private theorem amount : price pk2_28_8_0_0 lg 73370453395459616 ≤ 119121692467074474 := by decide +kernel
theorem cert : Cert pk2_28_8_0_0 vx1 119121692467074474 := approve _ lg mn tickets _ success 73370453395459616 qs92 credit amount
theorem total : totalFee pk2_28_8_0_0 119121692467074474 ≤ 122745088809048153 := by decide +kernel
end pk2_28_8_0_0_v
namespace pk2_28_8_8_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,0,52300155],
![0,85102336680,3180774316,74117092],
vx0,
![0,0,0,1426529546],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,782715955085,18916889073,790750108],
![16063620860114,0,156188511572,0],
![1515538822758,0,0,0],
![26672362064681,362402882646,0,0],
![26707074473191,203965299236,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2458473872530,134545636162,24734594132,470704114]
  | some i => match i.val with
    | 1 => ![720380400233,55813541633,13372966712,223247325]
    | 3 => ![941537924572,67401788502,29217548732,208768505]
    | 4 => ![720380400233,57183323577,22590801182,223247325]
    | 5 => ![2458473872520,134545636162,24734594132,470704114]
    | 7 => vx51
    | 9 => ![2458473872520,134545636162,31359373751,470704114]
    | 10 => vx51
    | 12 => ![3310530852680,152243664680,38072202832,399798662]
    | 13 => ![2458473872520,134545636162,24734594132,470704114]
    | 15 => ![2669710417256,138421036385,35637434320,441754682]
    | 16 => ![3944749528256,185551282755,58110654648,358276262]
    | 17 => ![3416993391167,138028894894,35275357008,429887234]
    | 18 => vx51
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt0,rt2,rt2,rt2,rt4,rt0,rt133,rt3,rt1,rt165,rt1,rt1,rt1,rt0,rt1,rt0,rt2,rt0,(79742627,3437752),rt433,rt4,(211618027,1211790),rt257,rt382] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt119,rt119,rt119,rt12,rt119,rt119,rt119,rt12,rt119,rt515,rt257,(139870784,1905025),rt257,rt382],
quote90 11901 67400978613 6524265434 229979921 1108068 161720680 1629679 [rt0,rt4,rt1,rt0,rt2,rt0,rt2,rt4,rt2,rt2,rt0,rt3,rt2,rt17,rt3,rt0,rt0,rt0,rt8,(123152440,2181636),(51233814,5428660),rt2,rt0,rt630,rt631] [rt164,rt164,rt164,rt164,rt164,rt164,rt164,rt164,rt8,rt3,(100890353,2691213),rt184,rt184,rt184,rt11,rt184,rt184,rt184,rt11,rt184,rt11,(141061399,1887090),(150723237,1755303),rt630,rt631],
quote90 11901 57182532157 6917412203 175960032 1484294 123734175 2170463 [rt1,rt2,rt1,rt8,rt4,rt4,rt4,(244049521,1028592),rt3,rt0,rt165,rt0,rt1,rt0,rt1,rt0,rt0,rt624,rt4,(104996968,2577590),rt433,rt18,(221170187,1157832),rt257,rt382] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt185,rt185,rt185,rt12,rt185,rt185,rt185,rt12,rt185,rt515,rt257,(146184369,1809921),rt257,rt382],
quote90 11901 134544546632 3767153075 226922810 1125337 0 0 [rt1,rt3,rt0,rt1,rt2,rt1,rt1,rt37,rt2,rt42,rt0,rt8,rt2,rt8,rt1,rt0,rt245,rt2,rt3,rt104,rt79,rt0,rt82,rt28,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt8,rt16,rt16,rt16,rt11,rt16,rt16,rt16,rt8,rt16,rt122,rt448,rt129,rt28,rt26],
quote90 11901 134544546632 3604922226 226922810 1125337 0 0 [rt0,rt3,rt2,rt1,rt0,rt1,rt0,rt37,rt1,rt2,rt2,rt3,rt182,rt0,rt2,rt2,rt245,rt243,rt2,rt104,rt79,rt1,rt1,rt28,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt16,rt16,rt16,rt5,rt16,rt16,rt16,rt5,rt16,rt122,rt448,rt129,rt28,rt26],
quote90 11901 134544546632 3728703959 287700604 861038 0 0 [rt2,rt0,rt1,rt2,rt0,rt1,rt2,(217773368,1177020),rt4,rt0,rt2,rt0,rt182,rt4,rt2,rt0,rt1,rt0,rt1,(94630486,2873112),rt79,rt4,(217249186,1179981),rt28,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt183,rt183,rt183,rt5,rt183,rt183,rt183,rt5,rt183,rt122,rt448,(143592749,1848959),rt28,rt26],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt2,rt2,rt2,rt4,rt2,rt4,rt2,rt37,rt18,rt0,rt2,rt2,rt182,rt4,rt1,rt1,rt2,rt3,rt0,rt104,rt79,rt4,rt1,rt28,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt16,rt16,rt16,rt5,rt16,rt16,rt16,rt5,rt16,rt122,rt448,rt129,rt28,rt26],
quote90 11901 152242867067 2415931075 202924386 1260898 0 0 [rt1,rt0,rt1,rt1,rt0,rt0,rt0,rt4,rt0,rt11,rt2,rt8,rt11,rt11,rt8,rt1,rt2,rt1,rt8,(113021799,2386195),(60619109,4567292),rt1,rt2,(141591653,1879102),(151260950,1749161)] [rt393,rt393,rt393,rt393,rt393,rt393,rt393,rt393,rt3,rt2,rt2,rt449,rt449,rt449,rt8,rt449,rt449,rt449,rt3,rt449,(122976628,2185012),(144894636,1829348),(148190577,1784234),(141591653,1879102),(151260950,1749161)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt2,rt4,rt0,rt0,rt1,rt258,rt4,rt37,rt4,rt1,rt3,rt4,rt0,rt1,rt1,rt18,rt245,rt2,rt0,rt104,rt79,rt1,rt82,rt28,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt16,rt16,rt16,rt5,rt16,rt16,rt16,rt5,rt16,rt122,rt448,rt129,rt28,rt26],
quote90 11901 138420244279 2462875403 250671290 991188 0 0 [rt3,rt2,rt2,rt1,rt2,rt0,rt0,rt1,rt11,rt11,rt2,rt2,rt0,rt17,rt3,rt2,rt1,rt0,rt2,(106351200,2545291),rt625,rt2,rt1,rt632,rt633] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt450,rt450,rt450,rt3,rt450,rt450,rt450,rt3,rt450,rt628,(140102093,1901540),(146522927,1804821),rt632,rt633],
quote90 0 185550490289 0 250671290 991188 0 0 [rt0,rt1,rt1,rt1,rt4,rt4,rt1,rt18,rt0,rt2,rt0,rt0,rt0,rt2,rt0,rt1,rt0,rt2,rt1,(167921667,1558845),(72232280,3812212),rt1,(244970721,1023389),(143479714,1850662),(152552638,1734406)] [rt264,rt264,rt264,rt264,rt264,rt264,rt264,rt264,rt264,rt0,rt3,rt451,rt451,rt451,rt0,rt451,rt451,rt451,rt0,rt451,(146536007,1804624),(149637804,1767702),(160972156,1638229),(143479714,1850662),(152552638,1734406)],
quote90 11901 138028098627 3464729083 250671290 991188 0 0 [rt2,rt3,rt8,rt11,rt0,rt2,rt0,(244967698,1023406),rt1,rt0,rt11,rt2,rt3,rt2,rt8,rt2,rt2,rt8,rt11,(105359208,2568950),(62568543,4420133),rt0,rt1,(141908591,1874328),(151477778,1746684)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,(165279738,1589024),rt3,rt186,rt186,rt186,(165279738,1589024),rt186,rt186,rt186,rt2,rt186,(126931400,2109058),(145690843,1817355),(146274929,1808557),(141908591,1874328),(151477778,1746684)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt1,rt2,rt2,rt18,rt0,rt4,rt1,rt37,rt1,rt1,rt0,rt4,rt0,rt4,rt1,rt4,rt0,rt2,rt0,rt104,rt79,rt4,rt1,rt28,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt16,rt16,rt16,rt5,rt16,rt16,rt16,rt5,rt16,rt122,rt448,rt129,rt28,rt26],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt1,rt2,rt2,rt4,rt4,rt4,rt0,rt0,rt1,rt120,rt0,rt182,rt0,rt2,rt1,rt0,rt0,rt0,rt104,rt79,rt4,rt82,rt28,rt26] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt16,rt16,rt16,rt5,rt16,rt16,rt16,rt5,rt16,rt122,rt448,rt129,rt28,rt26]]
private theorem success : checkAll pk2_28_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨39421876788985992,58001760512310312,56015187618110840,68686428187325512,51687842322115184,63832654516557096,65111479500791240,71347648541123520⟩,⟨39421871733107072,52426245876946696,51489734154288776,61486428989877624,48498686227622672,58170089159312640,58860687920562848,65524411544002032⟩,⟨35265018788714636,45300528325330936,46210044201777840,54298117632698304,44573577113777392,52518752937616832,50817142162115016,57552727242775592⟩,⟨28243176398360424,42966668030414192,46210023333981160,52417149455385232,41900770352665024,50671016761950512,50817121294318336,55986291239941568⟩,⟨26675131264950896,41914969974382080,44213686925487104,50856119527413472,40358664614124816,49463866183747392,49419020175404496,54702038766433216⟩,⟨25751472514678360,41895819652449840,39868982050783384,49738455766920392,35044888988352804,45973814239576704,47483236655890016,53494837978475328⟩,⟨17351256142255264,30819239413410792,35835400058379648,47497694752126504,30496893168273472,43839085806637032,42024941047013824,50440490575793472⟩,⟨17351254969587648,27585666499649896,33740231120099328,44697655459515008,29598880593070464,40635714373476528,42024939874346208,48419972849596016⟩,⟨39564541920,14913765411117182,30462431789566356,41275253567111352,17556512970069102,32808904875090892,37794090816103872,45788527921858776⟩,⟨38167280512,13083859002006050,30462430392304948,39948525571378200,17556511572807694,30937444348378960,37794089418842464,44807613996283880⟩,⟨36980603694,13083857815329232,30462429205628128,39948524384701384,17556510386130876,30937443161702144,37794088232165648,44807612809607064⟩,⟨36006911200,11208204204490770,15382894231887034,38588628647575312,17556509412438382,29019196580322856,32939367637414216,43802176494393248⟩,⟨35906427056,11208204104006626,15382894131402890,26591062328982460,16720486768833894,28171053985751468,32103344993809724,43553912210727296⟩]
private theorem credit : claim92 pk2_28_8_8_0 mn introIndices startCap (flat92 73370481097284800) qs92 = true := by decide +kernel
private theorem amount : price pk2_28_8_8_0 lg 73370481097284800 ≤ 115518600757619578 := by decide +kernel
theorem cert : Cert pk2_28_8_8_0 vx1 115518600757619578 := approve _ lg mn tickets _ success 73370481097284800 qs92 credit amount
theorem total : totalFee pk2_28_8_8_0 115518600757619578 ≤ 119141997099593257 := by decide +kernel
end pk2_28_8_8_0_v
namespace pk2_29_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,7147366905,1651183765,1673912072],
vx0,
![0,160786716367,0,0],
![110282368806,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,606377598051,141556662121,0],
![12811998293611,0,0,1269341994],
![35089528811347,120040401676,51422052335,0],
![0,539834390648,0,0],
vx31] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx27
  | some i => match i.val with
    | 1 => ![720380400232,55813597498,13372966758,223247920]
    | 3 => ![1433907814571,71743744632,20727126827,147200581]
    | 4 => ![1073239900602,68528737533,17022420627,165899617]
    | 5 => vx27
    | 7 => vx27
    | 9 => ![2580960863430,136565374462,29628438670,447104717]
    | 10 => vx27
    | 12 => ![3601636273255,155487063699,36476920186,327397522]
    | 13 => vx27
    | 15 => ![3223350233255,148527602353,32591245092,360347634]
    | 16 => ![4482456885255,184455799738,45524527379,245945762]
    | 17 => ![3427815890255,138479593709,32187010560,426577117]
    | 18 => vx27
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt2,rt0,rt1,rt1,rt4,rt4,rt133,rt1,rt2,rt165,rt0,rt1,rt1,rt2,rt4,(186327591,1398400),rt0,rt2,(75551968,3636597),(49203581,5658017),rt4,(228554528,1116120),rt458,rt459] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt117,rt117,rt117,rt486,rt117,rt117,rt117,rt486,rt117,(61065039,4532027),(115809627,2322660),(151065115,1751398),rt458,rt459],
quote90 11901 71742963012 6357210965 202924386 1260898 179202845 1457427 [rt0,rt1,rt1,rt0,rt0,rt1,rt2,rt1,rt2,rt3,rt0,rt2,rt2,rt8,rt3,rt0,rt2,rt1,rt8,(95700350,2841707),(62268977,4441229),rt1,(236175419,1073071),rt589,rt590] [rt97,rt97,rt97,rt97,rt97,rt97,rt97,rt97,rt42,rt8,rt3,rt98,rt98,rt98,rt3,rt98,rt98,rt98,rt8,rt98,rt98,(120881627,2225248),(156102211,1693859),rt589,rt590],
quote90 11901 68527953159 6480905966 223979160 1141965 168538756 1551796 [rt1,rt1,rt2,rt1,rt4,rt4,rt1,rt1,rt0,rt0,rt2,rt1,rt1,rt2,rt0,rt2,rt0,rt1,rt4,(85550471,3196412),(55664790,4983933),rt4,(232336345,1094757),rt591,rt592] [rt62,rt62,rt62,rt62,rt62,rt62,rt62,rt62,rt62,rt62,rt62,rt99,rt99,rt99,rt487,rt99,rt99,rt99,rt487,rt99,rt99,(118344157,2273982),(153564741,1722845),rt591,rt592],
quote90 11901 134544546632 3767153075 226922810 1125337 0 0 [rt3,rt2,rt0,rt2,rt1,rt0,rt2,rt37,rt11,rt11,rt3,rt8,rt0,rt17,rt0,rt1,rt0,rt2,rt0,rt130,rt131,rt1,rt0,rt39,rt38] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt8,rt17,rt8,rt19,rt19,rt19,rt8,rt19,rt19,rt19,rt8,rt19,rt19,rt217,rt128,rt39,rt38],
quote90 11901 134544546632 3604922226 202924386 1260898 0 0 [rt0,rt2,rt1,rt4,rt2,rt4,rt1,rt37,rt1,rt2,rt0,rt2,rt1,rt0,rt0,rt0,rt0,rt428,rt0,rt130,rt131,rt0,rt1,rt39,rt38] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt19,rt19,rt19,rt78,rt19,rt19,rt19,rt78,rt19,rt19,rt217,rt128,rt39,rt38],
quote90 11901 136564509477 3647907074 271820467 916853 0 0 [rt2,rt0,rt0,rt3,rt0,rt4,rt1,rt457,rt0,rt0,rt2,rt1,rt2,rt1,rt1,rt1,(211348765,1213311),rt2,rt4,(85697540,3190412),(49279337,5649021),rt4,(232391972,1094443),rt460,rt461] [rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt29,rt100,rt100,rt100,rt488,rt100,rt100,rt100,rt488,rt100,rt100,(115835718,2322159),(153601508,1722425),rt460,rt461],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt0,rt4,rt1,rt1,rt1,rt0,rt37,rt4,rt2,rt2,rt1,rt0,rt4,rt1,rt2,rt2,rt428,rt3,rt130,rt131,rt4,rt260,rt39,rt38] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt19,rt19,rt19,rt78,rt19,rt19,rt19,rt78,rt19,rt19,rt217,rt128,rt39,rt38],
quote90 11901 155486210646 2273696042 250671290 991188 0 0 [rt0,rt0,rt2,rt1,rt1,rt2,rt2,rt4,rt0,rt3,rt0,rt11,rt3,rt42,rt0,rt0,rt0,rt1,rt17,(104460502,2590385),(67968915,4059486),rt0,(239488844,1054355),(153652601,1721841),(158806298,1662970)] [rt394,rt394,rt394,rt394,rt394,rt394,rt394,rt394,rt2,rt3,rt11,rt395,rt395,rt395,rt3,rt395,rt395,rt395,rt8,rt395,rt395,(123071665,2183187),(158292248,1668842),(153652601,1721841),(158806298,1662970)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt4,rt2,rt4,rt2,rt1,rt4,rt37,rt1,rt2,rt3,rt0,rt0,rt1,rt0,rt0,rt512,rt2,rt3,rt130,rt131,rt4,rt260,rt39,rt38] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt19,rt19,rt19,rt78,rt19,rt19,rt19,rt78,rt19,rt19,rt217,rt128,rt39,rt38],
quote90 11901 148526704001 1980157147 250671290 991188 0 0 [rt1,rt2,rt2,rt0,rt0,rt0,rt2,(226328030,1128697),rt3,rt42,rt0,rt2,rt2,rt3,rt3,rt3,rt1,rt2,rt2,(93814817,2901371),(61042123,4533839),rt0,(235462238,1077100),rt593,(158035858,1671771)] [rt143,rt143,rt143,rt143,rt143,rt143,rt143,rt143,rt513,rt513,rt513,rt144,rt144,rt144,rt2,rt144,rt144,rt144,rt2,rt144,rt144,(120410243,2234302),(155630827,1699244),rt593,(158035858,1671771)],
quote90 0 184455011816 0 202924386 1260898 0 0 [rt4,rt0,rt1,rt0,rt4,rt1,rt0,rt1,rt1,rt1,rt1,rt0,rt1,rt4,rt1,rt1,rt2,rt2,rt2,(129248467,2065032),(84097616,3255683),rt1,rt1,rt594,rt595] [rt101,rt101,rt101,rt101,rt101,rt101,rt101,rt101,rt0,rt3,rt0,rt102,rt102,rt102,rt0,rt102,rt102,rt102,rt1,rt102,rt102,(129268656,2064728),(164489240,1598054),rt594,rt595],
quote90 11901 138478786939 3446308213 202924386 1260898 0 0 [rt42,rt3,rt3,rt8,rt0,rt0,rt0,(223520848,1144554),rt2,rt2,rt17,rt0,rt8,rt3,rt3,rt2,rt11,rt11,rt8,(92707326,2939741),(64786092,4263971),rt4,rt1,(153135140,1727752),(158452285,1667014)] [rt396,rt396,rt396,rt396,rt396,rt396,rt396,rt396,rt2,rt2,(162683526,1618680),rt452,rt452,rt452,rt2,rt452,rt452,rt452,rt2,rt452,rt232,(116567767,2308099),(155353954,1702406),(153135140,1727752),(158452285,1667014)],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt0,rt1,rt0,rt1,rt0,rt1,rt2,rt37,rt1,rt0,rt0,rt1,rt2,rt4,rt1,rt4,rt3,rt3,rt1,rt130,rt131,rt4,rt0,rt39,rt38] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt19,rt19,rt19,rt78,rt19,rt19,rt19,rt78,rt19,rt19,rt217,rt128,rt39,rt38],
quote90 11901 134544546632 3940986258 226922810 1125337 0 0 [rt3,rt0,rt0,rt0,rt4,rt4,rt4,rt37,rt0,rt1,rt120,rt1,rt1,rt0,rt2,rt4,rt0,rt2,rt1,rt130,rt131,rt1,rt260,rt39,rt38] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt19,rt19,rt19,rt78,rt19,rt19,rt19,rt78,rt19,rt19,rt217,rt128,rt39,rt38]]
private theorem success : checkAll pk2_29_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨34587888232374052,53167771955698384,51181199061498912,63852439630713584,46853853765503264,58998665959945176,60277490944179312,66513659984511600⟩,⟨34587887267807572,47592261411647208,46655749688989288,56652444524578136,43664701762323184,53336104694013152,54026703455263360,60690427078702560⟩,⟨30431034292811212,40466543829427520,41376059705874416,49464133136794912,39739592617873968,47684768441713216,45983157666211584,52718742746872176⟩,⟨23409208972128792,38132700604182552,41376055907749520,47583182029153616,37066802926433400,45837049335718728,45983153868086688,51152323813709936⟩,⟨21841180243588916,37081018953020104,39379735904125112,46022168506051496,35524713592762836,44629915162385264,44585069154042504,49868087745071216⟩,⟨20842482410561112,36610989623621928,35065064539115532,44904517514552640,30210950735985168,41278611918427280,42649298403522320,48660899726107472⟩,⟨11701560888758670,26758353931801376,31001468423410944,42534936895311968,25662961533304680,39005154171668152,37191009412045120,45606558940824600⟩,⟨11701555345274238,23143314161199464,29110236018945764,39765823536895592,24764944587284848,35801778367690856,37191003868560688,43586036843810376⟩,⟨10547412352,14267714097428944,25628499099820388,36441320877365296,15369698514197434,29976068122660544,32960158126357896,40954595232112688⟩,⟨7867693424,12517072945315344,25628496420101460,35114591599174600,15369695834478506,28183872852946144,32960155446638968,39973680024080288⟩,⟨7602059392,12517072679681312,25628496154467428,35114591333540568,15369695568844474,28183872587312112,32960155181004936,39973679758446256⟩,⟨6017915832,10722666661333210,13117120923239358,33754694985963452,15369693984700914,26346873598423192,28486808890024444,38968242832781384⟩,⟨5913583680,10722666557001058,13117120818907206,23839781462324584,14637803977188518,25602863639943896,27754918882512048,38719978545267424⟩]
private theorem credit : claim92 pk2_29_0_0_0 mn introIndices startCap (flat92 68536506506877584) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_0_0_0 lg 68536506506877584 ≤ 115724426132712072 := by decide +kernel
theorem cert : Cert pk2_29_0_0_0 vx1 115724426132712072 := approve _ lg mn tickets _ success 68536506506877584 qs92 credit amount
theorem total : totalFee pk2_29_0_0_0 115724426132712072 ≤ 119168355093944451 := by decide +kernel
end pk2_29_0_0_0_v
namespace pk2_29_12_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,152574416561,688090269,100260098],
vx0,
vx0,
![18202020611,0,0,1779993219],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,736428061338,194666048953,205205912],
![18097868096800,0,0,0],
![313210678078,360437799304,417745449,0],
![30035787915725,0,0,0],
![26371851282980,184746196444,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx28
  | some i => match i.val with
    | 1 => ![720380425972,55813647808,13372966795,223248469]
    | 3 => ![1385128167495,70017698168,21672617011,190243709]
    | 4 => ![1046209498972,69780839626,17448981527,207070209]
    | 5 => vx28
    | 7 => vx28
    | 9 => ![2085257297479,124747008871,25525445161,487118514]
    | 10 => vx28
    | 12 => ![2892507351806,139062610001,35585467157,441138734]
    | 13 => vx28
    | 15 => ![2597131385196,131610759878,31904464598,455804434]
    | 16 => ![3835527522991,185585957362,47337469941,394319454]
    | 17 => ![3004191193806,124747008871,31425233037,487118514]
    | 18 => vx28
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt1,rt0,rt0,rt4,rt1,rt204,rt4,rt2,rt403,rt1,rt2,(323104674,736600),rt1,rt3,(165918610,1581726),(141950605,1873695),rt0,(67276545,4102594),(36103674,7758649),rt1,(227605876,1121479),rt489,rt597] [rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt25,rt173,rt173,rt173,rt598,rt173,rt173,rt173,rt598,rt173,(54361563,5108424),rt489,(150438095,1758560),rt489,rt597],
quote90 11901 70016810613 6423623335 249768124 996289 173538977 1504352 [rt3,rt0,rt2,rt0,rt0,rt0,rt0,(223385494,1145318),rt2,rt11,rt0,rt3,rt0,rt3,rt8,rt1,rt0,(189808617,1369560),rt3,(90015313,3033008),(48275867,5768182),rt0,rt1,rt599,rt600] [rt147,rt147,rt147,rt147,rt147,rt147,rt147,rt147,rt3,rt2,rt8,rt148,rt148,rt148,rt11,rt148,rt148,rt148,rt8,rt148,rt148,(153981003,1718090),(156122787,1693624),rt599,rt600],
quote90 11901 69780054000 6432732361 229591800 1110261 172762129 1510788 [rt1,rt2,rt1,rt2,rt1,rt4,rt1,(194054688,1334382),rt0,rt0,(160855393,1639563),rt0,rt0,rt0,rt3,rt2,rt0,rt2,rt4,(78443708,3499385),(42069928,6638077),rt1,(231829725,1097619),rt601,rt602] [rt114,rt114,rt114,rt114,rt114,rt114,rt114,rt114,rt114,rt114,rt114,rt149,rt149,rt149,rt603,rt149,rt149,rt149,rt603,rt149,rt149,(152532240,1734639),(153229886,1726670),rt601,rt602],
quote90 11901 123366550277 4211176221 211850218 1210478 0 0 [rt1,rt2,rt2,rt0,rt0,rt2,rt2,rt49,rt3,rt2,rt55,rt2,rt242,rt8,rt1,rt2,rt252,rt241,rt3,rt218,rt219,rt2,rt0,rt45,rt46] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt30,rt30,rt30,rt106,rt30,rt30,rt30,rt106,rt30,rt30,rt220,rt95,rt45,rt46],
quote90 11901 123366550277 4061973469 211850218 1210478 0 0 [rt0,rt0,rt1,rt4,rt1,rt1,rt2,rt49,rt1,rt2,rt55,rt2,rt242,rt0,rt1,rt0,rt2,rt241,rt2,rt218,rt219,rt4,rt211,rt45,rt46] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt30,rt30,rt30,rt106,rt30,rt30,rt30,rt106,rt30,rt30,rt220,rt95,rt45,rt46],
quote90 11901 124746126335 4120632867 234178324 1084352 0 0 [rt4,rt3,rt2,rt3,rt0,rt4,rt1,(177259976,1473524),rt2,rt2,(147160005,1796006),rt2,(166623835,1573670),rt0,rt0,rt2,(177118447,1474696),(151436954,1747150),rt4,(71817849,3834842),(38516429,7264744),rt4,(229323571,1111776),rt604,rt605] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt490,rt490,rt490,rt150,rt150,rt150,rt606,rt150,rt150,rt150,rt606,rt150,rt150,(150133949,1762035),(151573421,1745592),rt604,rt605],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt0,rt1,rt3,rt1,rt2,rt4,rt1,rt49,rt1,rt0,rt55,rt0,rt242,rt4,rt1,rt0,rt252,rt241,rt1,rt218,rt219,rt18,rt211,rt45,rt46] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt30,rt30,rt30,rt106,rt30,rt30,rt30,rt106,rt30,rt30,rt220,rt95,rt45,rt46],
quote90 11901 139061779088 2993980372 202924386 1260898 0 0 [rt2,rt2,rt2,rt0,rt2,rt2,rt2,(247121240,1011241),rt1,rt8,rt0,rt3,rt2,rt2,rt11,rt0,rt0,rt0,rt2,(99379553,2735022),(53297979,5212561),rt0,(239748464,1052888),(152890880,1730542),(158308405,1668658)] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt11,rt8,rt8,rt397,rt397,rt397,rt3,rt397,rt397,rt397,rt8,rt397,rt397,(154050035,1717301),(158463847,1666882),(152890880,1730542),(158308405,1668658)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt2,rt18,rt0,rt4,rt2,rt4,rt4,rt49,rt1,rt0,rt55,rt4,rt242,rt1,rt3,rt0,rt252,rt241,rt0,rt218,rt219,rt4,rt211,rt45,rt46] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt30,rt30,rt30,rt106,rt30,rt30,rt30,rt106,rt30,rt30,rt220,rt95,rt45,rt46],
quote90 11901 131609887709 2788160770 250671290 991188 0 0 [rt1,rt0,rt2,rt0,rt0,rt2,rt0,(221558724,1155637),rt3,rt8,rt0,rt0,rt0,rt2,rt3,rt8,rt2,(188288933,1382151),rt2,(89294615,3057977),(47889351,5814081),rt0,rt1,(152011550,1740587),(157706824,1675529)] [rt398,rt398,rt398,rt398,rt398,rt398,rt398,rt398,rt2,(152557052,1734356),(152557052,1734356),rt399,rt399,rt399,(153626250,1722142),rt399,rt399,rt399,(153626250,1722142),rt399,rt399,(152011550,1740587),(155942612,1695682),(152011550,1740587),(157706824,1675529)],
quote90 0 185585169990 0 327800896 720094 0 0 [rt1,rt0,rt1,rt0,rt0,rt1,rt2,rt4,rt4,rt2,rt0,rt1,rt1,rt4,rt0,rt2,rt2,rt3,rt1,(131576821,2029959),(70565617,3903220),rt4,rt4,(155698240,1698474),(160229016,1646718)] [rt400,rt400,rt400,rt400,rt400,rt400,rt400,rt400,rt1,rt1,rt1,rt401,rt401,rt401,rt0,rt401,rt401,rt401,(226370390,1128457),rt401,rt401,(164170736,1601692),(166513164,1574934),(155698240,1698474),(160229016,1646718)],
quote90 11901 124746126335 4007599799 250671290 991188 0 0 [rt11,rt8,rt8,rt2,rt0,rt0,rt1,rt1,rt1,rt1,rt2,rt0,rt11,rt0,rt8,rt2,rt3,rt2,rt8,(87981651,3103465),(55343022,5012327),rt0,(235437341,1077240),(153223362,1726744),(158535867,1666059)] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt2,(154390893,1713408),(154390893,1713408),rt453,rt453,rt453,(154390893,1713408),rt453,rt453,rt453,rt2,rt453,(83330386,3286984),(150133949,1762035),(155614371,1699432),(153223362,1726744),(158535867,1666059)],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt4,rt0,rt0,rt1,rt1,rt0,rt0,rt49,rt4,rt0,rt55,rt1,rt242,(312891677,772497),(208594452,1228869),rt1,rt252,rt241,rt2,rt218,rt219,rt4,rt1,rt45,rt46] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt30,rt30,rt30,rt106,rt30,rt30,rt30,rt106,rt30,rt30,rt220,rt95,rt45,rt46],
quote90 11901 123366550277 4371049572 211850218 1210478 0 0 [rt2,rt1,rt0,rt2,rt1,rt4,rt4,rt49,rt1,rt2,rt3,rt1,rt242,(312891677,772497),rt1,rt0,rt252,rt241,rt0,rt218,rt219,rt4,rt211,rt45,rt46] [rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt9,rt30,rt30,rt30,rt106,rt30,rt30,rt30,rt106,rt30,rt30,rt220,rt95,rt45,rt46]]
private theorem success : checkAll pk2_29_12_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨28806581380026556,47386465103350872,45399892209151416,58071132778366080,41072546913155760,53217359107597672,54496184091831808,60732353132164096⟩,⟨28806566811780060,41810940955619688,40874429232961768,50871124068550624,37883381306295664,47554784237985632,48245382999235840,54909106622675032⟩,⟨27224484884729256,36501831488601088,35594739087354416,43682812518274888,33958271999353964,41903447823193216,40201837047691568,46937422128352176⟩,⟨21628700504370624,34344307193458604,35594737258228640,41801863379632728,33105342461806708,40055730686197848,40201835218565792,45371005164189056⟩,⟨20152674501940192,33436047804097748,34042953627977140,40478223497692760,31549559276652624,39121899414912032,38982537256481952,44117137781317936⟩,⟨19038655096000384,32956823104105184,29910370490623756,39597942703270864,26536378102207408,36753106166457856,37316643833744776,42993393197727536⟩,⟨11121189448291784,23005584017108040,26804165491715240,37700479360207400,22520868224087828,34953816720255668,32487766882171112,40384577190130536⟩,⟨10352794350976504,20152217242700616,24923370555334256,35084344082614388,21676874688513176,31968745856064532,32487762906337288,38488602441057040⟩,⟨12322117512,13538521473158316,22009254915400740,32097918315569664,13080905462681544,26935585914903472,28726290642881700,36206416800106776⟩,⟨9101465488,11877351485507420,22009251694748716,30860042285080964,13080902242029520,25235621902567776,28726287422229676,35288606688997688⟩,⟨8993846596,11877351377888528,22009251587129824,30860042177462072,13080902134410628,25235621794948884,28726287314610784,35288606581378796⟩,⟨2982530268,10174649430398358,11262403830597338,29591216536063160,13080896123094300,23493155972156792,24343296971161368,34347848507343976⟩,⟨2880928304,10174649328796394,11262403728995374,21437050176863464,12457996348132142,22858941273328236,23720397196199212,34121342121395308⟩]
private theorem credit : claim92 pk2_29_12_0_0 mn introIndices startCap (flat92 62755212664480944) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_12_0_0 lg 62755212664480944 ≤ 105980872735425504 := by decide +kernel
theorem cert : Cert pk2_29_12_0_0 vx1 105980872735425504 := approve _ lg mn tickets _ success 62755212664480944 qs92 credit amount
theorem total : totalFee pk2_29_12_0_0 105980872735425504 ≤ 109424801696657883 := by decide +kernel
end pk2_29_12_0_0_v

end
end Band78A1.Early80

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
def pk2_21_16_0_0 : Profile := ⟨HS321, ML613, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk2_21_16_0_0_seedTab (i : ℕ) : Mass := ML315.getD i (fun _ => 0)
private theorem pk2_21_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_16_0_0.cutWeight 0) i k = pk2_21_16_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_16_0_0.cutWeight 0) pk2_21_16_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_16_0_0_seedLimit_eq : pk2_21_16_0_0.seedLimit = 6996617904 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_16_0_0.cutWeight 0) pk2_21_16_0_0.history pk2_21_16_0_0_seedTab pk2_21_16_0_0_seedRun]; decide +kernel
private def pk2_21_16_0_0_pointTab (i : ℕ) : Mass := ML316.getD i (fun _ => 0)
private theorem pk2_21_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_16_0_0.cutWeight 2) i k = pk2_21_16_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_16_0_0.cutWeight 2) pk2_21_16_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_16_0_0_pointLimit_eq : pk2_21_16_0_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_16_0_0.cutWeight 2) (fun _ => pk2_21_16_0_0.initialMass) pk2_21_16_0_0_pointTab pk2_21_16_0_0_pointRun]; decide +kernel
theorem pk2_21_16_0_0_valid : pk2_21_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_16_0_0 W37 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_16_0_0
section Prof_pk2_21_17_0_0
def pk2_21_17_0_0 : Profile := ⟨HS138, ML314, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk2_21_17_0_0_seedTab (i : ℕ) : Mass := ML315.getD i (fun _ => 0)
private theorem pk2_21_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_17_0_0.cutWeight 0) i k = pk2_21_17_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_17_0_0.cutWeight 0) pk2_21_17_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_17_0_0_seedLimit_eq : pk2_21_17_0_0.seedLimit = 6915589824 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_17_0_0.cutWeight 0) pk2_21_17_0_0.history pk2_21_17_0_0_seedTab pk2_21_17_0_0_seedRun]; decide +kernel
private def pk2_21_17_0_0_pointTab (i : ℕ) : Mass := ML316.getD i (fun _ => 0)
private theorem pk2_21_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_17_0_0.cutWeight 2) i k = pk2_21_17_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_17_0_0.cutWeight 2) pk2_21_17_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_17_0_0_pointLimit_eq : pk2_21_17_0_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_17_0_0.cutWeight 2) (fun _ => pk2_21_17_0_0.initialMass) pk2_21_17_0_0_pointTab pk2_21_17_0_0_pointRun]; decide +kernel
theorem pk2_21_17_0_0_valid : pk2_21_17_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_17_0_0 W37 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_17_0_0
section Prof_pk2_21_17_16_0
def pk2_21_17_16_0 : Profile := ⟨HS322, ML614, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk2_21_17_16_0_seedTab (i : ℕ) : Mass := ML303.getD i (fun _ => 0)
private theorem pk2_21_17_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_17_16_0.cutWeight 0) i k = pk2_21_17_16_0_seedTab i k := running_eq_table_fast 25 (pk2_21_17_16_0.cutWeight 0) pk2_21_17_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_17_16_0_seedLimit_eq : pk2_21_17_16_0.seedLimit = 6911564705 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_17_16_0.cutWeight 0) pk2_21_17_16_0.history pk2_21_17_16_0_seedTab pk2_21_17_16_0_seedRun]; decide +kernel
private def pk2_21_17_16_0_pointTab (i : ℕ) : Mass := ML304.getD i (fun _ => 0)
private theorem pk2_21_17_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_17_16_0.cutWeight 2) i k = pk2_21_17_16_0_pointTab i k := running_eq_table_fast 25 (pk2_21_17_16_0.cutWeight 2) pk2_21_17_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_17_16_0_pointLimit_eq : pk2_21_17_16_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_17_16_0.cutWeight 2) (fun _ => pk2_21_17_16_0.initialMass) pk2_21_17_16_0_pointTab pk2_21_17_16_0_pointRun]; decide +kernel
theorem pk2_21_17_16_0_valid : pk2_21_17_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_17_16_0 W37 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_17_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_17_16_0
section Prof_pk2_21_1_0_0
def pk2_21_1_0_0 : Profile := ⟨HS139, ML317, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def pk2_21_1_0_0_seedTab (i : ℕ) : Mass := ML312.getD i (fun _ => 0)
private theorem pk2_21_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_1_0_0.cutWeight 0) i k = pk2_21_1_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_1_0_0.cutWeight 0) pk2_21_1_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_1_0_0_seedLimit_eq : pk2_21_1_0_0.seedLimit = 6929916643 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_1_0_0.cutWeight 0) pk2_21_1_0_0.history pk2_21_1_0_0_seedTab pk2_21_1_0_0_seedRun]; decide +kernel
private def pk2_21_1_0_0_pointTab (i : ℕ) : Mass := ML313.getD i (fun _ => 0)
private theorem pk2_21_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_1_0_0.cutWeight 2) i k = pk2_21_1_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_1_0_0.cutWeight 2) pk2_21_1_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_1_0_0_pointLimit_eq : pk2_21_1_0_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_1_0_0.cutWeight 2) (fun _ => pk2_21_1_0_0.initialMass) pk2_21_1_0_0_pointTab pk2_21_1_0_0_pointRun]; decide +kernel
theorem pk2_21_1_0_0_valid : pk2_21_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_1_0_0 W37 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_1_0_0
section Prof_pk2_21_20_0_0
def pk2_21_20_0_0 : Profile := ⟨HS323, ML615, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk2_21_20_0_0_seedTab (i : ℕ) : Mass := ML609.getD i (fun _ => 0)
private theorem pk2_21_20_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_20_0_0.cutWeight 0) i k = pk2_21_20_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_20_0_0.cutWeight 0) pk2_21_20_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_20_0_0_seedLimit_eq : pk2_21_20_0_0.seedLimit = 6330734950 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_0_0.cutWeight 0) pk2_21_20_0_0.history pk2_21_20_0_0_seedTab pk2_21_20_0_0_seedRun]; decide +kernel
private def pk2_21_20_0_0_pointTab (i : ℕ) : Mass := ML610.getD i (fun _ => 0)
private theorem pk2_21_20_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_20_0_0.cutWeight 2) i k = pk2_21_20_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_20_0_0.cutWeight 2) pk2_21_20_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_20_0_0_pointLimit_eq : pk2_21_20_0_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_0_0.cutWeight 2) (fun _ => pk2_21_20_0_0.initialMass) pk2_21_20_0_0_pointTab pk2_21_20_0_0_pointRun]; decide +kernel
theorem pk2_21_20_0_0_valid : pk2_21_20_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_20_0_0 W39 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_20_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_20_0_0
section Prof_pk2_21_20_16_0
def pk2_21_20_16_0 : Profile := ⟨HS140, ML318, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk2_21_20_16_0_seedTab (i : ℕ) : Mass := ML306.getD i (fun _ => 0)
private theorem pk2_21_20_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_20_16_0.cutWeight 0) i k = pk2_21_20_16_0_seedTab i k := running_eq_table_fast 25 (pk2_21_20_16_0.cutWeight 0) pk2_21_20_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_20_16_0_seedLimit_eq : pk2_21_20_16_0.seedLimit = 6326709831 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_16_0.cutWeight 0) pk2_21_20_16_0.history pk2_21_20_16_0_seedTab pk2_21_20_16_0_seedRun]; decide +kernel
private def pk2_21_20_16_0_pointTab (i : ℕ) : Mass := ML307.getD i (fun _ => 0)
private theorem pk2_21_20_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_20_16_0.cutWeight 2) i k = pk2_21_20_16_0_pointTab i k := running_eq_table_fast 25 (pk2_21_20_16_0.cutWeight 2) pk2_21_20_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_20_16_0_pointLimit_eq : pk2_21_20_16_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_16_0.cutWeight 2) (fun _ => pk2_21_20_16_0.initialMass) pk2_21_20_16_0_pointTab pk2_21_20_16_0_pointRun]; decide +kernel
theorem pk2_21_20_16_0_valid : pk2_21_20_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_20_16_0 W39 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_20_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_20_16_0
section Prof_pk2_21_20_20_0
def pk2_21_20_20_0 : Profile := ⟨HS324, ML616, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk2_21_20_20_0_seedTab (i : ℕ) : Mass := ML617.getD i (fun _ => 0)
private theorem pk2_21_20_20_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_20_20_0.cutWeight 0) i k = pk2_21_20_20_0_seedTab i k := running_eq_table_fast 25 (pk2_21_20_20_0.cutWeight 0) pk2_21_20_20_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_20_20_0_seedLimit_eq : pk2_21_20_20_0.seedLimit = 5325901631 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_20_0.cutWeight 0) pk2_21_20_20_0.history pk2_21_20_20_0_seedTab pk2_21_20_20_0_seedRun]; decide +kernel
private def pk2_21_20_20_0_pointTab (i : ℕ) : Mass := ML618.getD i (fun _ => 0)
private theorem pk2_21_20_20_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_20_20_0.cutWeight 2) i k = pk2_21_20_20_0_pointTab i k := running_eq_table_fast 25 (pk2_21_20_20_0.cutWeight 2) pk2_21_20_20_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_20_20_0_pointLimit_eq : pk2_21_20_20_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_20_0.cutWeight 2) (fun _ => pk2_21_20_20_0.initialMass) pk2_21_20_20_0_pointTab pk2_21_20_20_0_pointRun]; decide +kernel
theorem pk2_21_20_20_0_valid : pk2_21_20_20_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_20_20_0 W66 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_20_20_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_20_20_0
section Prof_pk2_21_21_17_0
def pk2_21_21_17_0 : Profile := ⟨HS141, ML319, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk2_21_21_17_0_seedTab (i : ℕ) : Mass := ML306.getD i (fun _ => 0)
private theorem pk2_21_21_17_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_21_17_0.cutWeight 0) i k = pk2_21_21_17_0_seedTab i k := running_eq_table_fast 25 (pk2_21_21_17_0.cutWeight 0) pk2_21_21_17_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_21_17_0_seedLimit_eq : pk2_21_21_17_0.seedLimit = 6146801991 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_21_17_0.cutWeight 0) pk2_21_21_17_0.history pk2_21_21_17_0_seedTab pk2_21_21_17_0_seedRun]; decide +kernel
private def pk2_21_21_17_0_pointTab (i : ℕ) : Mass := ML307.getD i (fun _ => 0)
private theorem pk2_21_21_17_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_21_17_0.cutWeight 2) i k = pk2_21_21_17_0_pointTab i k := running_eq_table_fast 25 (pk2_21_21_17_0.cutWeight 2) pk2_21_21_17_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_21_17_0_pointLimit_eq : pk2_21_21_17_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_21_17_0.cutWeight 2) (fun _ => pk2_21_21_17_0.initialMass) pk2_21_21_17_0_pointTab pk2_21_21_17_0_pointRun]; decide +kernel
theorem pk2_21_21_17_0_valid : pk2_21_21_17_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_21_17_0 W39 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_21_17_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_21_17_0
section Prof_pk2_21_21_21_0
def pk2_21_21_21_0 : Profile := ⟨HS325, ML619, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk2_21_21_21_0_seedTab (i : ℕ) : Mass := ML617.getD i (fun _ => 0)
private theorem pk2_21_21_21_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_21_21_0.cutWeight 0) i k = pk2_21_21_21_0_seedTab i k := running_eq_table_fast 25 (pk2_21_21_21_0.cutWeight 0) pk2_21_21_21_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_21_21_0_seedLimit_eq : pk2_21_21_21_0.seedLimit = 5265932351 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_21_21_0.cutWeight 0) pk2_21_21_21_0.history pk2_21_21_21_0_seedTab pk2_21_21_21_0_seedRun]; decide +kernel
private def pk2_21_21_21_0_pointTab (i : ℕ) : Mass := ML618.getD i (fun _ => 0)
private theorem pk2_21_21_21_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_21_21_0.cutWeight 2) i k = pk2_21_21_21_0_pointTab i k := running_eq_table_fast 25 (pk2_21_21_21_0.cutWeight 2) pk2_21_21_21_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_21_21_0_pointLimit_eq : pk2_21_21_21_0.pointLimit = 966815744672 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_21_21_0.cutWeight 2) (fun _ => pk2_21_21_21_0.initialMass) pk2_21_21_21_0_pointTab pk2_21_21_21_0_pointRun]; decide +kernel
theorem pk2_21_21_21_0_valid : pk2_21_21_21_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_21_21_0 W67 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_21_21_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_21_21_0
section Prof_pk2_21_21_4_0
def pk2_21_21_4_0 : Profile := ⟨HS142, ML320, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk2_21_21_4_0_seedTab (i : ℕ) : Mass := ML321.getD i (fun _ => 0)
private theorem pk2_21_21_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_21_4_0.cutWeight 0) i k = pk2_21_21_4_0_seedTab i k := running_eq_table_fast 25 (pk2_21_21_4_0.cutWeight 0) pk2_21_21_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_21_4_0_seedLimit_eq : pk2_21_21_4_0.seedLimit = 5302917390 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_21_4_0.cutWeight 0) pk2_21_21_4_0.history pk2_21_21_4_0_seedTab pk2_21_21_4_0_seedRun]; decide +kernel
private def pk2_21_21_4_0_pointTab (i : ℕ) : Mass := ML322.getD i (fun _ => 0)
private theorem pk2_21_21_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_21_4_0.cutWeight 2) i k = pk2_21_21_4_0_pointTab i k := running_eq_table_fast 25 (pk2_21_21_4_0.cutWeight 2) pk2_21_21_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_21_4_0_pointLimit_eq : pk2_21_21_4_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_21_4_0.cutWeight 2) (fun _ => pk2_21_21_4_0.initialMass) pk2_21_21_4_0_pointTab pk2_21_21_4_0_pointRun]; decide +kernel
theorem pk2_21_21_4_0_valid : pk2_21_21_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_21_4_0 W40 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_21_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_21_4_0
section Prof_pk2_21_5_0_0
def pk2_21_5_0_0 : Profile := ⟨HS326, ML620, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def pk2_21_5_0_0_seedTab (i : ℕ) : Mass := ML309.getD i (fun _ => 0)
private theorem pk2_21_5_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_5_0_0.cutWeight 0) i k = pk2_21_5_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_5_0_0.cutWeight 0) pk2_21_5_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_5_0_0_seedLimit_eq : pk2_21_5_0_0.seedLimit = 6264033689 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_5_0_0.cutWeight 0) pk2_21_5_0_0.history pk2_21_5_0_0_seedTab pk2_21_5_0_0_seedRun]; decide +kernel
private def pk2_21_5_0_0_pointTab (i : ℕ) : Mass := ML310.getD i (fun _ => 0)
private theorem pk2_21_5_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_5_0_0.cutWeight 2) i k = pk2_21_5_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_5_0_0.cutWeight 2) pk2_21_5_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_5_0_0_pointLimit_eq : pk2_21_5_0_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_5_0_0.cutWeight 2) (fun _ => pk2_21_5_0_0.initialMass) pk2_21_5_0_0_pointTab pk2_21_5_0_0_pointRun]; decide +kernel
theorem pk2_21_5_0_0_valid : pk2_21_5_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_5_0_0 W39 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_5_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_5_0_0
section Prof_pk2_21_5_4_0
def pk2_21_5_4_0 : Profile := ⟨HS143, ML323, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def pk2_21_5_4_0_seedTab (i : ℕ) : Mass := ML324.getD i (fun _ => 0)
private theorem pk2_21_5_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_5_4_0.cutWeight 0) i k = pk2_21_5_4_0_seedTab i k := running_eq_table_fast 25 (pk2_21_5_4_0.cutWeight 0) pk2_21_5_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_5_4_0_seedLimit_eq : pk2_21_5_4_0.seedLimit = 5317244209 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_5_4_0.cutWeight 0) pk2_21_5_4_0.history pk2_21_5_4_0_seedTab pk2_21_5_4_0_seedRun]; decide +kernel
private def pk2_21_5_4_0_pointTab (i : ℕ) : Mass := ML325.getD i (fun _ => 0)
private theorem pk2_21_5_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_5_4_0.cutWeight 2) i k = pk2_21_5_4_0_pointTab i k := running_eq_table_fast 25 (pk2_21_5_4_0.cutWeight 2) pk2_21_5_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_5_4_0_pointLimit_eq : pk2_21_5_4_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_5_4_0.cutWeight 2) (fun _ => pk2_21_5_4_0.initialMass) pk2_21_5_4_0_pointTab pk2_21_5_4_0_pointRun]; decide +kernel
theorem pk2_21_5_4_0_valid : pk2_21_5_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_5_4_0 W40 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_5_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_5_4_0
section Prof_pk2_24_16_0_0
def pk2_24_16_0_0 : Profile := ⟨HS327, ML621, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk2_24_16_0_0_seedTab (i : ℕ) : Mass := ML327.getD i (fun _ => 0)
private theorem pk2_24_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_16_0_0.cutWeight 0) i k = pk2_24_16_0_0_seedTab i k := running_eq_table_fast 25 (pk2_24_16_0_0.cutWeight 0) pk2_24_16_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_24_16_0_0_seedLimit_eq : pk2_24_16_0_0.seedLimit = 8370988060 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_24_16_0_0.cutWeight 0) pk2_24_16_0_0.history pk2_24_16_0_0_seedTab pk2_24_16_0_0_seedRun]; decide +kernel
private def pk2_24_16_0_0_pointTab (i : ℕ) : Mass := ML328.getD i (fun _ => 0)
private theorem pk2_24_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_16_0_0.cutWeight 2) i k = pk2_24_16_0_0_pointTab i k := running_eq_table_fast 25 (pk2_24_16_0_0.cutWeight 2) pk2_24_16_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_24_16_0_0_pointLimit_eq : pk2_24_16_0_0.pointLimit = 1177492498344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_24_16_0_0.cutWeight 2) (fun _ => pk2_24_16_0_0.initialMass) pk2_24_16_0_0_pointTab pk2_24_16_0_0_pointRun]; decide +kernel
theorem pk2_24_16_0_0_valid : pk2_24_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_24_16_0_0 W68 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_24_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_24_16_0_0
section Prof_pk2_24_24_8_0
def pk2_24_24_8_0 : Profile := ⟨HS144, ML326, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk2_24_24_8_0_seedTab (i : ℕ) : Mass := ML327.getD i (fun _ => 0)
private theorem pk2_24_24_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_24_8_0.cutWeight 0) i k = pk2_24_24_8_0_seedTab i k := running_eq_table_fast 25 (pk2_24_24_8_0.cutWeight 0) pk2_24_24_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_24_24_8_0_seedLimit_eq : pk2_24_24_8_0.seedLimit = (3683483083738 / 441 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_24_24_8_0.cutWeight 0) pk2_24_24_8_0.history pk2_24_24_8_0_seedTab pk2_24_24_8_0_seedRun]; decide +kernel
private def pk2_24_24_8_0_pointTab (i : ℕ) : Mass := ML328.getD i (fun _ => 0)
private theorem pk2_24_24_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_24_8_0.cutWeight 2) i k = pk2_24_24_8_0_pointTab i k := running_eq_table_fast 25 (pk2_24_24_8_0.cutWeight 2) pk2_24_24_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_24_24_8_0_pointLimit_eq : pk2_24_24_8_0.pointLimit = 1177492498344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_24_24_8_0.cutWeight 2) (fun _ => pk2_24_24_8_0.initialMass) pk2_24_24_8_0_pointTab pk2_24_24_8_0_pointRun]; decide +kernel
theorem pk2_24_24_8_0_valid : pk2_24_24_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_24_24_8_0 W41 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_24_24_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_24_24_8_0
section Prof_pk2_24_8_0_0
def pk2_24_8_0_0 : Profile := ⟨HS328, ML622, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def pk2_24_8_0_0_seedTab (i : ℕ) : Mass := ML330.getD i (fun _ => 0)
private theorem pk2_24_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_8_0_0.cutWeight 0) i k = pk2_24_8_0_0_seedTab i k := running_eq_table_fast 25 (pk2_24_8_0_0.cutWeight 0) pk2_24_8_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_24_8_0_0_seedLimit_eq : pk2_24_8_0_0.seedLimit = (3693907802719 / 441 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_24_8_0_0.cutWeight 0) pk2_24_8_0_0.history pk2_24_8_0_0_seedTab pk2_24_8_0_0_seedRun]; decide +kernel
private def pk2_24_8_0_0_pointTab (i : ℕ) : Mass := ML331.getD i (fun _ => 0)
private theorem pk2_24_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_8_0_0.cutWeight 2) i k = pk2_24_8_0_0_pointTab i k := running_eq_table_fast 25 (pk2_24_8_0_0.cutWeight 2) pk2_24_8_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_24_8_0_0_pointLimit_eq : pk2_24_8_0_0.pointLimit = 1177492498344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_24_8_0_0.cutWeight 2) (fun _ => pk2_24_8_0_0.initialMass) pk2_24_8_0_0_pointTab pk2_24_8_0_0_pointRun]; decide +kernel
theorem pk2_24_8_0_0_valid : pk2_24_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_24_8_0_0 W69 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_24_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_24_8_0_0
section Prof_pk2_24_8_8_0
def pk2_24_8_8_0 : Profile := ⟨HS145, ML329, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def pk2_24_8_8_0_seedTab (i : ℕ) : Mass := ML330.getD i (fun _ => 0)
private theorem pk2_24_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_8_8_0.cutWeight 0) i k = pk2_24_8_8_0_seedTab i k := running_eq_table_fast 25 (pk2_24_8_8_0.cutWeight 0) pk2_24_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_24_8_8_0_seedLimit_eq : pk2_24_8_8_0.seedLimit = (3685029828616 / 441 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_24_8_8_0.cutWeight 0) pk2_24_8_8_0.history pk2_24_8_8_0_seedTab pk2_24_8_8_0_seedRun]; decide +kernel
private def pk2_24_8_8_0_pointTab (i : ℕ) : Mass := ML331.getD i (fun _ => 0)
private theorem pk2_24_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_24_8_8_0.cutWeight 2) i k = pk2_24_8_8_0_pointTab i k := running_eq_table_fast 25 (pk2_24_8_8_0.cutWeight 2) pk2_24_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_24_8_8_0_pointLimit_eq : pk2_24_8_8_0.pointLimit = 1177492498344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_24_8_8_0.cutWeight 2) (fun _ => pk2_24_8_8_0.initialMass) pk2_24_8_8_0_pointTab pk2_24_8_8_0_pointRun]; decide +kernel
theorem pk2_24_8_8_0_valid : pk2_24_8_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_24_8_8_0 W41 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_24_8_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_24_8_8_0
section Prof_pk2_25_16_16_0
def pk2_25_16_16_0 : Profile := ⟨HS329, ML623, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk2_25_16_16_0_seedTab (i : ℕ) : Mass := ML624.getD i (fun _ => 0)
private theorem pk2_25_16_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_16_16_0.cutWeight 0) i k = pk2_25_16_16_0_seedTab i k := running_eq_table_fast 25 (pk2_25_16_16_0.cutWeight 0) pk2_25_16_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_25_16_16_0_seedLimit_eq : pk2_25_16_16_0.seedLimit = 8211045537 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_25_16_16_0.cutWeight 0) pk2_25_16_16_0.history pk2_25_16_16_0_seedTab pk2_25_16_16_0_seedRun]; decide +kernel
private def pk2_25_16_16_0_pointTab (i : ℕ) : Mass := ML625.getD i (fun _ => 0)
private theorem pk2_25_16_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_16_16_0.cutWeight 2) i k = pk2_25_16_16_0_pointTab i k := running_eq_table_fast 25 (pk2_25_16_16_0.cutWeight 2) pk2_25_16_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_25_16_16_0_pointLimit_eq : pk2_25_16_16_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_25_16_16_0.cutWeight 2) (fun _ => pk2_25_16_16_0.initialMass) pk2_25_16_16_0_pointTab pk2_25_16_16_0_pointRun]; decide +kernel
theorem pk2_25_16_16_0_valid : pk2_25_16_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_25_16_16_0 W70 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_25_16_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_25_16_16_0
section Prof_pk2_25_24_0_0
def pk2_25_24_0_0 : Profile := ⟨HS146, ML332, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk2_25_24_0_0_seedTab (i : ℕ) : Mass := ML327.getD i (fun _ => 0)
private theorem pk2_25_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_24_0_0.cutWeight 0) i k = pk2_25_24_0_0_seedTab i k := running_eq_table_fast 25 (pk2_25_24_0_0.cutWeight 0) pk2_25_24_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_25_24_0_0_seedLimit_eq : pk2_25_24_0_0.seedLimit = (3620220314068 / 441 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_25_24_0_0.cutWeight 0) pk2_25_24_0_0.history pk2_25_24_0_0_seedTab pk2_25_24_0_0_seedRun]; decide +kernel
private def pk2_25_24_0_0_pointTab (i : ℕ) : Mass := ML328.getD i (fun _ => 0)
private theorem pk2_25_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_24_0_0.cutWeight 2) i k = pk2_25_24_0_0_pointTab i k := running_eq_table_fast 25 (pk2_25_24_0_0.cutWeight 2) pk2_25_24_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_25_24_0_0_pointLimit_eq : pk2_25_24_0_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_25_24_0_0.cutWeight 2) (fun _ => pk2_25_24_0_0.initialMass) pk2_25_24_0_0_pointTab pk2_25_24_0_0_pointRun]; decide +kernel
theorem pk2_25_24_0_0_valid : pk2_25_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_25_24_0_0 W42 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_25_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_25_24_0_0
section Prof_pk2_25_24_24_0
def pk2_25_24_24_0 : Profile := ⟨HS330, ML626, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk2_25_24_24_0_seedTab (i : ℕ) : Mass := ML624.getD i (fun _ => 0)
private theorem pk2_25_24_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_24_24_0.cutWeight 0) i k = pk2_25_24_24_0_seedTab i k := running_eq_table_fast 25 (pk2_25_24_24_0.cutWeight 0) pk2_25_24_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_25_24_24_0_seedLimit_eq : pk2_25_24_24_0.seedLimit = (3613399187779 / 441 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_25_24_24_0.cutWeight 0) pk2_25_24_24_0.history pk2_25_24_24_0_seedTab pk2_25_24_24_0_seedRun]; decide +kernel
private def pk2_25_24_24_0_pointTab (i : ℕ) : Mass := ML625.getD i (fun _ => 0)
private theorem pk2_25_24_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_24_24_0.cutWeight 2) i k = pk2_25_24_24_0_pointTab i k := running_eq_table_fast 25 (pk2_25_24_24_0.cutWeight 2) pk2_25_24_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_25_24_24_0_pointLimit_eq : pk2_25_24_24_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_25_24_24_0.cutWeight 2) (fun _ => pk2_25_24_24_0.initialMass) pk2_25_24_24_0_pointTab pk2_25_24_24_0_pointRun]; decide +kernel
theorem pk2_25_24_24_0_valid : pk2_25_24_24_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_25_24_24_0 W71 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_25_24_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_25_24_24_0
section Prof_pk2_25_24_8_0
def pk2_25_24_8_0 : Profile := ⟨HS147, ML333, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk2_25_24_8_0_seedTab (i : ℕ) : Mass := ML327.getD i (fun _ => 0)
private theorem pk2_25_24_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_24_8_0.cutWeight 0) i k = pk2_25_24_8_0_seedTab i k := running_eq_table_fast 25 (pk2_25_24_8_0.cutWeight 0) pk2_25_24_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_25_24_8_0_seedLimit_eq : pk2_25_24_8_0.seedLimit = (3614649034258 / 441 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_25_24_8_0.cutWeight 0) pk2_25_24_8_0.history pk2_25_24_8_0_seedTab pk2_25_24_8_0_seedRun]; decide +kernel
private def pk2_25_24_8_0_pointTab (i : ℕ) : Mass := ML328.getD i (fun _ => 0)
private theorem pk2_25_24_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_24_8_0.cutWeight 2) i k = pk2_25_24_8_0_pointTab i k := running_eq_table_fast 25 (pk2_25_24_8_0.cutWeight 2) pk2_25_24_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_25_24_8_0_pointLimit_eq : pk2_25_24_8_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_25_24_8_0.cutWeight 2) (fun _ => pk2_25_24_8_0.initialMass) pk2_25_24_8_0_pointTab pk2_25_24_8_0_pointRun]; decide +kernel
theorem pk2_25_24_8_0_valid : pk2_25_24_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_25_24_8_0 W43 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_25_24_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_25_24_8_0
section Prof_pk2_25_25_24_0
def pk2_25_25_24_0 : Profile := ⟨HS331, ML627, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk2_25_25_24_0_seedTab (i : ℕ) : Mass := ML624.getD i (fun _ => 0)
private theorem pk2_25_25_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_25_24_0.cutWeight 0) i k = pk2_25_25_24_0_seedTab i k := running_eq_table_fast 25 (pk2_25_25_24_0.cutWeight 0) pk2_25_25_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_25_25_24_0_seedLimit_eq : pk2_25_25_24_0.seedLimit = (3577665804499 / 441 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_25_25_24_0.cutWeight 0) pk2_25_25_24_0.history pk2_25_25_24_0_seedTab pk2_25_25_24_0_seedRun]; decide +kernel
private def pk2_25_25_24_0_pointTab (i : ℕ) : Mass := ML625.getD i (fun _ => 0)
private theorem pk2_25_25_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_25_24_0.cutWeight 2) i k = pk2_25_25_24_0_pointTab i k := running_eq_table_fast 25 (pk2_25_25_24_0.cutWeight 2) pk2_25_25_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_25_25_24_0_pointLimit_eq : pk2_25_25_24_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_25_25_24_0.cutWeight 2) (fun _ => pk2_25_25_24_0.initialMass) pk2_25_25_24_0_pointTab pk2_25_25_24_0_pointRun]; decide +kernel
theorem pk2_25_25_24_0_valid : pk2_25_25_24_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_25_25_24_0 W71 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_25_25_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_25_25_24_0
section Prof_pk2_25_25_8_0
def pk2_25_25_8_0 : Profile := ⟨HS148, ML334, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk2_25_25_8_0_seedTab (i : ℕ) : Mass := ML327.getD i (fun _ => 0)
private theorem pk2_25_25_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_25_8_0.cutWeight 0) i k = pk2_25_25_8_0_seedTab i k := running_eq_table_fast 25 (pk2_25_25_8_0.cutWeight 0) pk2_25_25_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_25_25_8_0_seedLimit_eq : pk2_25_25_8_0.seedLimit = (3578915650978 / 441 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_25_25_8_0.cutWeight 0) pk2_25_25_8_0.history pk2_25_25_8_0_seedTab pk2_25_25_8_0_seedRun]; decide +kernel
private def pk2_25_25_8_0_pointTab (i : ℕ) : Mass := ML328.getD i (fun _ => 0)
private theorem pk2_25_25_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_25_25_8_0.cutWeight 2) i k = pk2_25_25_8_0_pointTab i k := running_eq_table_fast 25 (pk2_25_25_8_0.cutWeight 2) pk2_25_25_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_25_25_8_0_pointLimit_eq : pk2_25_25_8_0.pointLimit = 1028815838128 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_25_25_8_0.cutWeight 2) (fun _ => pk2_25_25_8_0.initialMass) pk2_25_25_8_0_pointTab pk2_25_25_8_0_pointRun]; decide +kernel
theorem pk2_25_25_8_0_valid : pk2_25_25_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_25_25_8_0 W43 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_25_25_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_25_25_8_0
section Prof_pk2_28_0_0_0
def pk2_28_0_0_0 : Profile := ⟨HS332, ML628, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def pk2_28_0_0_0_seedTab (i : ℕ) : Mass := ML354.getD i (fun _ => 0)
private theorem pk2_28_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_0_0_0.cutWeight 0) i k = pk2_28_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_28_0_0_0.cutWeight 0) pk2_28_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_0_0_0_seedLimit_eq : pk2_28_0_0_0.seedLimit = 7111601541 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_0_0_0.cutWeight 0) pk2_28_0_0_0.history pk2_28_0_0_0_seedTab pk2_28_0_0_0_seedRun]; decide +kernel
private def pk2_28_0_0_0_pointTab (i : ℕ) : Mass := ML355.getD i (fun _ => 0)
private theorem pk2_28_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_0_0_0.cutWeight 2) i k = pk2_28_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_28_0_0_0.cutWeight 2) pk2_28_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_0_0_0_pointLimit_eq : pk2_28_0_0_0.pointLimit = 1177492498344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_0_0_0.cutWeight 2) (fun _ => pk2_28_0_0_0.initialMass) pk2_28_0_0_0_pointTab pk2_28_0_0_0_pointRun]; decide +kernel
theorem pk2_28_0_0_0_valid : pk2_28_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_0_0_0 W47 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_0_0_0
section Prof_pk2_28_12_0_0
def pk2_28_12_0_0 : Profile := ⟨HS149, ML335, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def pk2_28_12_0_0_seedTab (i : ℕ) : Mass := ML336.getD i (fun _ => 0)
private theorem pk2_28_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_12_0_0.cutWeight 0) i k = pk2_28_12_0_0_seedTab i k := running_eq_table_fast 25 (pk2_28_12_0_0.cutWeight 0) pk2_28_12_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_12_0_0_seedLimit_eq : pk2_28_12_0_0.seedLimit = 6361877595 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_12_0_0.cutWeight 0) pk2_28_12_0_0.history pk2_28_12_0_0_seedTab pk2_28_12_0_0_seedRun]; decide +kernel
private def pk2_28_12_0_0_pointTab (i : ℕ) : Mass := ML337.getD i (fun _ => 0)
private theorem pk2_28_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_12_0_0.cutWeight 2) i k = pk2_28_12_0_0_pointTab i k := running_eq_table_fast 25 (pk2_28_12_0_0.cutWeight 2) pk2_28_12_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_12_0_0_pointLimit_eq : pk2_28_12_0_0.pointLimit = 1177492498344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_12_0_0.cutWeight 2) (fun _ => pk2_28_12_0_0.initialMass) pk2_28_12_0_0_pointTab pk2_28_12_0_0_pointRun]; decide +kernel
theorem pk2_28_12_0_0_valid : pk2_28_12_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_12_0_0 W44 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_12_0_0
section Prof_pk2_28_12_12_0
def pk2_28_12_12_0 : Profile := ⟨HS333, ML629, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def pk2_28_12_12_0_seedTab (i : ℕ) : Mass := ML360.getD i (fun _ => 0)
private theorem pk2_28_12_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_12_12_0.cutWeight 0) i k = pk2_28_12_12_0_seedTab i k := running_eq_table_fast 25 (pk2_28_12_12_0.cutWeight 0) pk2_28_12_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_12_12_0_seedLimit_eq : pk2_28_12_12_0.seedLimit = 5321046932 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_12_12_0.cutWeight 0) pk2_28_12_12_0.history pk2_28_12_12_0_seedTab pk2_28_12_12_0_seedRun]; decide +kernel
private def pk2_28_12_12_0_pointTab (i : ℕ) : Mass := ML361.getD i (fun _ => 0)
private theorem pk2_28_12_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_12_12_0.cutWeight 2) i k = pk2_28_12_12_0_pointTab i k := running_eq_table_fast 25 (pk2_28_12_12_0.cutWeight 2) pk2_28_12_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_12_12_0_pointLimit_eq : pk2_28_12_12_0.pointLimit = 1177492498344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_12_12_0.cutWeight 2) (fun _ => pk2_28_12_12_0.initialMass) pk2_28_12_12_0_pointTab pk2_28_12_12_0_pointRun]; decide +kernel
theorem pk2_28_12_12_0_valid : pk2_28_12_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_12_12_0 W48 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_12_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_12_12_0
section Prof_pk2_28_16_0_0
def pk2_28_16_0_0 : Profile := ⟨HS150, ML338, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk2_28_16_0_0_seedTab (i : ℕ) : Mass := ML339.getD i (fun _ => 0)
private theorem pk2_28_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_16_0_0.cutWeight 0) i k = pk2_28_16_0_0_seedTab i k := running_eq_table_fast 25 (pk2_28_16_0_0.cutWeight 0) pk2_28_16_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_16_0_0_seedLimit_eq : pk2_28_16_0_0.seedLimit = 7101134614 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_16_0_0.cutWeight 0) pk2_28_16_0_0.history pk2_28_16_0_0_seedTab pk2_28_16_0_0_seedRun]; decide +kernel
private def pk2_28_16_0_0_pointTab (i : ℕ) : Mass := ML340.getD i (fun _ => 0)
private theorem pk2_28_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_16_0_0.cutWeight 2) i k = pk2_28_16_0_0_pointTab i k := running_eq_table_fast 25 (pk2_28_16_0_0.cutWeight 2) pk2_28_16_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_16_0_0_pointLimit_eq : pk2_28_16_0_0.pointLimit = 1177492498344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_16_0_0.cutWeight 2) (fun _ => pk2_28_16_0_0.initialMass) pk2_28_16_0_0_pointTab pk2_28_16_0_0_pointRun]; decide +kernel
theorem pk2_28_16_0_0_valid : pk2_28_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_16_0_0 W45 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_16_0_0
section Prof_pk2_28_20_20_0
def pk2_28_20_20_0 : Profile := ⟨HS334, ML630, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk2_28_20_20_0_seedTab (i : ℕ) : Mass := ML631.getD i (fun _ => 0)
private theorem pk2_28_20_20_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_20_20_0.cutWeight 0) i k = pk2_28_20_20_0_seedTab i k := running_eq_table_fast 25 (pk2_28_20_20_0.cutWeight 0) pk2_28_20_20_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_20_20_0_seedLimit_eq : pk2_28_20_20_0.seedLimit = 5349280977 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_20_20_0.cutWeight 0) pk2_28_20_20_0.history pk2_28_20_20_0_seedTab pk2_28_20_20_0_seedRun]; decide +kernel
private def pk2_28_20_20_0_pointTab (i : ℕ) : Mass := ML632.getD i (fun _ => 0)
private theorem pk2_28_20_20_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_20_20_0.cutWeight 2) i k = pk2_28_20_20_0_pointTab i k := running_eq_table_fast 25 (pk2_28_20_20_0.cutWeight 2) pk2_28_20_20_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_20_20_0_pointLimit_eq : pk2_28_20_20_0.pointLimit = 1177492498344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_20_20_0.cutWeight 2) (fun _ => pk2_28_20_20_0.initialMass) pk2_28_20_20_0_pointTab pk2_28_20_20_0_pointRun]; decide +kernel
theorem pk2_28_20_20_0_valid : pk2_28_20_20_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_20_20_0 W72 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_20_20_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_20_20_0
section Prof_pk2_28_20_4_0
def pk2_28_20_4_0 : Profile := ⟨HS151, ML341, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk2_28_20_4_0_seedTab (i : ℕ) : Mass := ML342.getD i (fun _ => 0)
private theorem pk2_28_20_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_20_4_0.cutWeight 0) i k = pk2_28_20_4_0_seedTab i k := running_eq_table_fast 25 (pk2_28_20_4_0.cutWeight 0) pk2_28_20_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_20_4_0_seedLimit_eq : pk2_28_20_4_0.seedLimit = 5353705444 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_20_4_0.cutWeight 0) pk2_28_20_4_0.history pk2_28_20_4_0_seedTab pk2_28_20_4_0_seedRun]; decide +kernel
private def pk2_28_20_4_0_pointTab (i : ℕ) : Mass := ML343.getD i (fun _ => 0)
private theorem pk2_28_20_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_20_4_0.cutWeight 2) i k = pk2_28_20_4_0_pointTab i k := running_eq_table_fast 25 (pk2_28_20_4_0.cutWeight 2) pk2_28_20_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_20_4_0_pointLimit_eq : pk2_28_20_4_0.pointLimit = 1177492498344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_20_4_0.cutWeight 2) (fun _ => pk2_28_20_4_0.initialMass) pk2_28_20_4_0_pointTab pk2_28_20_4_0_pointRun]; decide +kernel
theorem pk2_28_20_4_0_valid : pk2_28_20_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_20_4_0 W46 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_20_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_20_4_0
section Prof_pk2_28_24_0_0
def pk2_28_24_0_0 : Profile := ⟨HS335, ML633, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk2_28_24_0_0_seedTab (i : ℕ) : Mass := ML370.getD i (fun _ => 0)
private theorem pk2_28_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_24_0_0.cutWeight 0) i k = pk2_28_24_0_0_seedTab i k := running_eq_table_fast 25 (pk2_28_24_0_0.cutWeight 0) pk2_28_24_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_24_0_0_seedLimit_eq : pk2_28_24_0_0.seedLimit = 7093326266 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_24_0_0.cutWeight 0) pk2_28_24_0_0.history pk2_28_24_0_0_seedTab pk2_28_24_0_0_seedRun]; decide +kernel
private def pk2_28_24_0_0_pointTab (i : ℕ) : Mass := ML371.getD i (fun _ => 0)
private theorem pk2_28_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_24_0_0.cutWeight 2) i k = pk2_28_24_0_0_pointTab i k := running_eq_table_fast 25 (pk2_28_24_0_0.cutWeight 2) pk2_28_24_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_24_0_0_pointLimit_eq : pk2_28_24_0_0.pointLimit = 1177492498344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_24_0_0.cutWeight 2) (fun _ => pk2_28_24_0_0.initialMass) pk2_28_24_0_0_pointTab pk2_28_24_0_0_pointRun]; decide +kernel
theorem pk2_28_24_0_0_valid : pk2_28_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_24_0_0 W47 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_24_0_0
section Prof_pk2_28_24_24_0
def pk2_28_24_24_0 : Profile := ⟨HS152, ML344, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk2_28_24_24_0_seedTab (i : ℕ) : Mass := ML345.getD i (fun _ => 0)
private theorem pk2_28_24_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_24_24_0.cutWeight 0) i k = pk2_28_24_24_0_seedTab i k := running_eq_table_fast 25 (pk2_28_24_24_0.cutWeight 0) pk2_28_24_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_24_24_0_seedLimit_eq : pk2_28_24_24_0.seedLimit = 7078092697 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_24_24_0.cutWeight 0) pk2_28_24_24_0.history pk2_28_24_24_0_seedTab pk2_28_24_24_0_seedRun]; decide +kernel
private def pk2_28_24_24_0_pointTab (i : ℕ) : Mass := ML346.getD i (fun _ => 0)
private theorem pk2_28_24_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_24_24_0.cutWeight 2) i k = pk2_28_24_24_0_pointTab i k := running_eq_table_fast 25 (pk2_28_24_24_0.cutWeight 2) pk2_28_24_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_24_24_0_pointLimit_eq : pk2_28_24_24_0.pointLimit = 1177492498344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_24_24_0.cutWeight 2) (fun _ => pk2_28_24_24_0.initialMass) pk2_28_24_24_0_pointTab pk2_28_24_24_0_pointRun]; decide +kernel
theorem pk2_28_24_24_0_valid : pk2_28_24_24_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_24_24_0 W47 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_24_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_24_24_0
section Prof_pk2_28_24_8_0
def pk2_28_24_8_0 : Profile := ⟨HS336, ML634, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk2_28_24_8_0_seedTab (i : ℕ) : Mass := ML370.getD i (fun _ => 0)
private theorem pk2_28_24_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_24_8_0.cutWeight 0) i k = pk2_28_24_8_0_seedTab i k := running_eq_table_fast 25 (pk2_28_24_8_0.cutWeight 0) pk2_28_24_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_24_8_0_seedLimit_eq : pk2_28_24_8_0.seedLimit = 7082516576 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_24_8_0.cutWeight 0) pk2_28_24_8_0.history pk2_28_24_8_0_seedTab pk2_28_24_8_0_seedRun]; decide +kernel
private def pk2_28_24_8_0_pointTab (i : ℕ) : Mass := ML371.getD i (fun _ => 0)
private theorem pk2_28_24_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_24_8_0.cutWeight 2) i k = pk2_28_24_8_0_pointTab i k := running_eq_table_fast 25 (pk2_28_24_8_0.cutWeight 2) pk2_28_24_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_24_8_0_pointLimit_eq : pk2_28_24_8_0.pointLimit = 1177492498344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_24_8_0.cutWeight 2) (fun _ => pk2_28_24_8_0.initialMass) pk2_28_24_8_0_pointTab pk2_28_24_8_0_pointRun]; decide +kernel
theorem pk2_28_24_8_0_valid : pk2_28_24_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_24_8_0 W52 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_24_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_24_8_0
section Prof_pk2_28_28_12_0
def pk2_28_28_12_0 : Profile := ⟨HS153, ML347, [], [], ![0, 0, 0, 0], 0, 0, 259, 3784⟩
private def pk2_28_28_12_0_seedTab (i : ℕ) : Mass := ML348.getD i (fun _ => 0)
private theorem pk2_28_28_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_28_12_0.cutWeight 0) i k = pk2_28_28_12_0_seedTab i k := running_eq_table_fast 25 (pk2_28_28_12_0.cutWeight 0) pk2_28_28_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_28_12_0_seedLimit_eq : pk2_28_28_12_0.seedLimit = 5317539574 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_28_12_0.cutWeight 0) pk2_28_28_12_0.history pk2_28_28_12_0_seedTab pk2_28_28_12_0_seedRun]; decide +kernel
private def pk2_28_28_12_0_pointTab (i : ℕ) : Mass := ML349.getD i (fun _ => 0)
private theorem pk2_28_28_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_28_12_0.cutWeight 2) i k = pk2_28_28_12_0_pointTab i k := running_eq_table_fast 25 (pk2_28_28_12_0.cutWeight 2) pk2_28_28_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_28_12_0_pointLimit_eq : pk2_28_28_12_0.pointLimit = 1177492498344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_28_12_0.cutWeight 2) (fun _ => pk2_28_28_12_0.initialMass) pk2_28_28_12_0_pointTab pk2_28_28_12_0_pointRun]; decide +kernel
theorem pk2_28_28_12_0_valid : pk2_28_28_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_28_12_0 W48 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_28_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_28_12_0
section Prof_pk2_28_28_24_0
def pk2_28_28_24_0 : Profile := ⟨HS337, ML635, [], [], ![0, 0, 0, 0], 0, 0, 270, 3416⟩
private def pk2_28_28_24_0_seedTab (i : ℕ) : Mass := ML389.getD i (fun _ => 0)
private theorem pk2_28_28_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_28_24_0.cutWeight 0) i k = pk2_28_28_24_0_seedTab i k := running_eq_table_fast 25 (pk2_28_28_24_0.cutWeight 0) pk2_28_28_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_28_24_0_seedLimit_eq : pk2_28_28_24_0.seedLimit = 6333126215 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_28_24_0.cutWeight 0) pk2_28_28_24_0.history pk2_28_28_24_0_seedTab pk2_28_28_24_0_seedRun]; decide +kernel
private def pk2_28_28_24_0_pointTab (i : ℕ) : Mass := ML390.getD i (fun _ => 0)
private theorem pk2_28_28_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_28_24_0.cutWeight 2) i k = pk2_28_28_24_0_pointTab i k := running_eq_table_fast 25 (pk2_28_28_24_0.cutWeight 2) pk2_28_28_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_28_24_0_pointLimit_eq : pk2_28_28_24_0.pointLimit = 1177492498344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_28_24_0.cutWeight 2) (fun _ => pk2_28_28_24_0.initialMass) pk2_28_28_24_0_pointTab pk2_28_28_24_0_pointRun]; decide +kernel
theorem pk2_28_28_24_0_valid : pk2_28_28_24_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_28_24_0 W44 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_28_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_28_24_0
section Prof_pk2_28_8_0_0
def pk2_28_8_0_0 : Profile := ⟨HS154, ML350, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def pk2_28_8_0_0_seedTab (i : ℕ) : Mass := ML351.getD i (fun _ => 0)
private theorem pk2_28_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_8_0_0.cutWeight 0) i k = pk2_28_8_0_0_seedTab i k := running_eq_table_fast 25 (pk2_28_8_0_0.cutWeight 0) pk2_28_8_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_8_0_0_seedLimit_eq : pk2_28_8_0_0.seedLimit = 7104331797 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_8_0_0.cutWeight 0) pk2_28_8_0_0.history pk2_28_8_0_0_seedTab pk2_28_8_0_0_seedRun]; decide +kernel
private def pk2_28_8_0_0_pointTab (i : ℕ) : Mass := ML352.getD i (fun _ => 0)
private theorem pk2_28_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_8_0_0.cutWeight 2) i k = pk2_28_8_0_0_pointTab i k := running_eq_table_fast 25 (pk2_28_8_0_0.cutWeight 2) pk2_28_8_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_8_0_0_pointLimit_eq : pk2_28_8_0_0.pointLimit = 1177492498344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_8_0_0.cutWeight 2) (fun _ => pk2_28_8_0_0.initialMass) pk2_28_8_0_0_pointTab pk2_28_8_0_0_pointRun]; decide +kernel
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
def pk2_28_8_8_0 : Profile := ⟨HS338, ML636, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def pk2_28_8_8_0_seedTab (i : ℕ) : Mass := ML351.getD i (fun _ => 0)
private theorem pk2_28_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_8_8_0.cutWeight 0) i k = pk2_28_8_8_0_seedTab i k := running_eq_table_fast 25 (pk2_28_8_8_0.cutWeight 0) pk2_28_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_8_8_0_seedLimit_eq : pk2_28_8_8_0.seedLimit = 7086023934 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_8_8_0.cutWeight 0) pk2_28_8_8_0.history pk2_28_8_8_0_seedTab pk2_28_8_8_0_seedRun]; decide +kernel
private def pk2_28_8_8_0_pointTab (i : ℕ) : Mass := ML352.getD i (fun _ => 0)
private theorem pk2_28_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_8_8_0.cutWeight 2) i k = pk2_28_8_8_0_pointTab i k := running_eq_table_fast 25 (pk2_28_8_8_0.cutWeight 2) pk2_28_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_8_8_0_pointLimit_eq : pk2_28_8_8_0.pointLimit = 1177492498344 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_8_8_0.cutWeight 2) (fun _ => pk2_28_8_8_0.initialMass) pk2_28_8_8_0_pointTab pk2_28_8_8_0_pointRun]; decide +kernel
theorem pk2_28_8_8_0_valid : pk2_28_8_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_8_8_0 W52 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_8_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_8_8_0
section Prof_pk2_29_0_0_0
def pk2_29_0_0_0 : Profile := ⟨HS155, ML353, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def pk2_29_0_0_0_seedTab (i : ℕ) : Mass := ML354.getD i (fun _ => 0)
private theorem pk2_29_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_0_0_0.cutWeight 0) i k = pk2_29_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_0_0_0.cutWeight 0) pk2_29_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_0_0_0_seedLimit_eq : pk2_29_0_0_0.seedLimit = 6955515261 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_0_0_0.cutWeight 0) pk2_29_0_0_0.history pk2_29_0_0_0_seedTab pk2_29_0_0_0_seedRun]; decide +kernel
private def pk2_29_0_0_0_pointTab (i : ℕ) : Mass := ML355.getD i (fun _ => 0)
private theorem pk2_29_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_0_0_0.cutWeight 2) i k = pk2_29_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_0_0_0.cutWeight 2) pk2_29_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_0_0_0_pointLimit_eq : pk2_29_0_0_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_0_0_0.cutWeight 2) (fun _ => pk2_29_0_0_0.initialMass) pk2_29_0_0_0_pointTab pk2_29_0_0_0_pointRun]; decide +kernel
theorem pk2_29_0_0_0_valid : pk2_29_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_0_0_0 W47 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_0_0_0
section Prof_pk2_29_12_0_0
def pk2_29_12_0_0 : Profile := ⟨HS339, ML637, [], [], ![0, 0, 0, 0], 0, 0, 257, 4182⟩
private def pk2_29_12_0_0_seedTab (i : ℕ) : Mass := ML336.getD i (fun _ => 0)
private theorem pk2_29_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_12_0_0.cutWeight 0) i k = pk2_29_12_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_12_0_0.cutWeight 0) pk2_29_12_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_12_0_0_seedLimit_eq : pk2_29_12_0_0.seedLimit = 6289496715 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_12_0_0.cutWeight 0) pk2_29_12_0_0.history pk2_29_12_0_0_seedTab pk2_29_12_0_0_seedRun]; decide +kernel
private def pk2_29_12_0_0_pointTab (i : ℕ) : Mass := ML337.getD i (fun _ => 0)
private theorem pk2_29_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_12_0_0.cutWeight 2) i k = pk2_29_12_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_12_0_0.cutWeight 2) pk2_29_12_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_12_0_0_pointLimit_eq : pk2_29_12_0_0.pointLimit = 1079622479776 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_12_0_0.cutWeight 2) (fun _ => pk2_29_12_0_0.initialMass) pk2_29_12_0_0_pointTab pk2_29_12_0_0_pointRun]; decide +kernel
theorem pk2_29_12_0_0_valid : pk2_29_12_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_12_0_0 W53 (by decide +kernel)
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

private def quote90 (z x y q t a b c d f n : Nat) (v w : List (Nat × Nat)) : Ticket :=
  ⟨z,x,y,q,t,a,b,c,d,f,n,v.map Prod.fst,v.map Prod.snd,w.map Prod.fst,w.map Prod.snd⟩
private def vx0:Vec:=![0,0,0,0]
private def vx1:Vec:=![5000000000000,1490000000000,0,0]
private def vx2:Vec:=![2044025258484,144073313690,19536084092,714398328]
private def vx3:Vec:=![904854541683,116042192301,3219924375,646892395]
private def vx4:Vec:=![2044025258484,144073288906,19536084092,714398587]
private def vx5:Vec:=![405211970651,72710841571,2561760545,719101610]
private def vx6:Vec:=![650488125176,98710238837,2660397319,707385268]
private def vx7:Vec:=![22909134300221,0,0,0]
private def vx8:Vec:=![22856032845581,0,0,0]
private def vx9:Vec:=![23136688578751,0,0,0]
private def vx10:Vec:=![1382448424409,149318783889,3837587259,586396785]
private def vx11:Vec:=![2044025258485,144073299311,19536084092,714398328]
private def vx12:Vec:=![1294739629452,116673572069,19536075348,714398328]
private def vx13:Vec:=![1294739629452,116673323944,19536075348,714398328]
private def vx14:Vec:=![1294739629450,116673338323,19536075348,714398328]
private def vx15:Vec:=![1706379934428,131726359664,19536080110,714398328]
private def vx16:Vec:=![1294739629451,116673372390,19536075348,714398328]
private def vx17:Vec:=![2981228574282,165167177105,21658692951,641556946]
private def vx18:Vec:=![2981228570182,165167114814,21658692600,641558002]
private def vx19:Vec:=![3207196058211,182168415430,29681582600,593938294]
private def vx20:Vec:=![2981228574282,165167161148,21658692721,641557203]
private def vx21:Vec:=![0,0,0,765005155]
private def vx22:Vec:=![2981228570181,165167114814,21658692600,641558056]
private def vx23:Vec:=![2981228574282,165167177104,21658692951,641556946]
private def vx24:Vec:=![2981228570182,165167291249,21658692600,641558002]
private def vx25:Vec:=![2981228570182,165167114814,21658692600,641557291]
private def vx26:Vec:=![2981228570182,165167114814,21658692518,641558002]
private def vx27:Vec:=![2044025258485,144073301639,19536084159,714398643]
private def vx28:Vec:=![1294739629453,116673288390,19536075447,714398328]
private def vx29:Vec:=![2044025258484,144073301639,19536084160,714398643]
private def vx30:Vec:=![2044025245433,144073483329,19536084108,714399068]
private def vx31:Vec:=![2044025245432,144073273968,19536084092,714399711]
private def vx32:Vec:=![1294739629453,116673288390,19536075448,714398328]
private def vx33:Vec:=![2044025245432,144073273967,19536084092,714398490]
private def vx34:Vec:=![2044025258485,144073301640,19536084159,714398643]
private def vx35:Vec:=![22461283544191,0,0,0]
private def vx36:Vec:=![1706379934428,131726375622,19536080110,714398328]
private def vx37:Vec:=![0,0,0,1050521350]
private def vx38:Vec:=![1706379934429,131726240730,19536080110,714398328]
private def vx39:Vec:=![1297430615240,155453906910,3219931837,646892395]
private def vx40:Vec:=![0,0,24070410105,0]
private def vx41:Vec:=![3230147957482,175760661472,26897674321,589101442]
private def vx42:Vec:=![2981228574282,165167167135,21658692518,641556946]
private def vx43:Vec:=![2981228570182,165167134601,21658692600,641557291]
private def vx44:Vec:=![1706379934428,131726359665,19536080110,714398446]
private def vx45:Vec:=![1706379934429,131726208490,19536080265,714399217]
private def vx46:Vec:=![1706379934428,131726359664,19536080110,714398446]
private def vx47:Vec:=![339162340583,51041092743,8669966979,546762889]
private def vx48:Vec:=![0,0,0,784691784]
private def vx49:Vec:=![2044025258485,144073347755,19536084092,714398328]
private def vx50:Vec:=![738601145643,59411246451,13243075859,259539130]
private def vx51:Vec:=![1706379934429,131726246467,19536080110,714398328]
private def vx52:Vec:=![2079830228299,160510074582,23811651213,580764076]
private def vx53:Vec:=![1413776687452,129977104972,21332201082,651420038]
private def vx54:Vec:=![1501516914452,127559826352,22656095748,612625330]
private def vx55:Vec:=![22461283544191,152094843530,0,0]
private def vx56:Vec:=![837718457296,10057103055,6086034826,0]
private def vx57:Vec:=![0,54658245620,20190340885,2294313709]
private def vx58:Vec:=![10390715964160,630156546875,114970565913,0]
private def vx59:Vec:=![339162358799,51041087759,8669967047,546762869]
private def vx60:Vec:=![807376626431,56765299641,12071549547,298137281]
private def vx61:Vec:=![3348116986211,170497070252,24324140586,568537250]
private def vx62:Vec:=![0,0,0,848515396]
private def vx63:Vec:=![2079830228298,135226536994,23811651342,580764348]
private def vx64:Vec:=![1578100225174,122989368746,23811646467,580764693]
private def vx65:Vec:=![1294739629452,116673323944,19536075456,714398485]
private def vx66:Vec:=![1578100225172,122989399246,23811646511,580764467]
private def vx67:Vec:=![1294739629451,116673288390,19536075455,714398485]
private def vx68:Vec:=![899820796631,116415686661,3171813642,652093889]
private def vx69:Vec:=![1578100225174,122989368746,23811646468,580765451]
private def vx70:Vec:=![2079830228299,135226589618,23811651826,580765432]
private def vx71:Vec:=![2079830228298,135226536993,23811651342,580764348]
private def rt0:Nat×Nat:=(170456489,1530393)
private def rt1:Nat×Nat:=(202924386,1261313)
private def rt2:Nat×Nat:=(250671290,991514)
private def rt3:Nat×Nat:=(146945252,1799051)
private def rt4:Nat×Nat:=(86442744,3161050)
private def rt5:Nat×Nat:=(129133709,2067441)
private def rt6:Nat×Nat:=(95834784,2838743)
private def rt7:Nat×Nat:=(115173309,2335649)
private def rt8:Nat×Nat:=(105361200,2569748)
private def rt9:Nat×Nat:=(327800896,720331)
private def rt10:Nat×Nat:=(105315254,2570844)
private def rt11:Nat×Nat:=(114479148,2352211)
private def rt12:Nat×Nat:=(103936890,2603729)
private def rt13:Nat×Nat:=(91309471,2989154)
private def rt14:Nat×Nat:=(84626878,3235155)
private def rt15:Nat×Nat:=(78706189,3488078)
private def rt16:Nat×Nat:=(129574098,2060805)
private def rt17:Nat×Nat:=(122764142,2189813)
private def rt18:Nat×Nat:=(94698056,2871715)
private def rt19:Nat×Nat:=(86060491,3176650)
private def rt20:Nat×Nat:=(75620807,3634526)
private def rt21:Nat×Nat:=(52610033,5281656)
private def rt22:Nat×Nat:=(133356951,2003804)
private def rt23:Nat×Nat:=(114237810,2357968)
private def rt24:Nat×Nat:=(90348501,3022458)
private def rt25:Nat×Nat:=(83047550,3299608)
private def rt26:Nat×Nat:=(112971090,2388190)
private def rt27:Nat×Nat:=(120100814,2240982)
private def rt28:Nat×Nat:=(129282974,2065192)
private def rt29:Nat×Nat:=(113434046,2377145)
private def rt30:Nat×Nat:=(72174219,3816638)
private def rt31:Nat×Nat:=(70703865,3896952)
private def rt32:Nat×Nat:=(76993370,3569377)
private def rt33:Nat×Nat:=(66983923,4122169)
private def rt34:Nat×Nat:=(81309175,3370551)
private def rt35:Nat×Nat:=(115188429,2335359)
private def rt36:Nat×Nat:=(101466493,2675387)
private def rt37:Nat×Nat:=(49697842,5601166)
private def rt38:Nat×Nat:=(73344316,3752724)
private def rt39:Nat×Nat:=(66755472,4136398)
private def rt40:Nat×Nat:=(92383772,2951922)
private def rt41:Nat×Nat:=(99072233,2744836)
private def rt42:Nat×Nat:=(120593060,2231524)
private def rt43:Nat×Nat:=(156503456,1689831)
private def rt44:Nat×Nat:=(50134267,5549324)
private def rt45:Nat×Nat:=(70369262,3915229)
private def rt46:Nat×Nat:=(148385094,1782598)
private def rt47:Nat×Nat:=(133695581,1998701)
private def rt48:Nat×Nat:=(91821845,2971396)
private def rt49:Nat×Nat:=(92746993,2939333)
private def rt50:Nat×Nat:=(94390203,2882385)
private def rt51:Nat×Nat:=(130629444,2044903)
private def rt52:Nat×Nat:=(55343022,5013976)
private def rt53:Nat×Nat:=(80009040,3426238)
private def rt54:Nat×Nat:=(70394272,3913863)
private def rt55:Nat×Nat:=(77798909,3531142)
private def rt56:Nat×Nat:=(93629165,2908760)
private def rt57:Nat×Nat:=(108190930,2502236)
private def rt58:Nat×Nat:=(129454218,2062611)
private def rt59:Nat×Nat:=(120813394,2227291)
private def rt60:Nat×Nat:=(120679666,2229861)
private def rt61:Nat×Nat:=(108221089,2501516)
private def rt62:Nat×Nat:=(98939002,2748700)
private def rt63:Nat×Nat:=(85683555,3192032)
private def rt64:Nat×Nat:=(75674108,3631996)
private def rt65:Nat×Nat:=(197334121,1307643)
private def rt66:Nat×Nat:=(143752787,1847156)
private def rt67:Nat×Nat:=(135137076,1976980)
private def rt68:Nat×Nat:=(120593006,2231525)
private def rt69:Nat×Nat:=(100248144,2710727)
private def rt70:Nat×Nat:=(135475224,1971885)
private def rt71:Nat×Nat:=(139341378,1913629)
private def rt72:Nat×Nat:=(103836563,2606639)
private def rt73:Nat×Nat:=(103098748,2628041)
private def rt74:Nat×Nat:=(153464873,1724553)
private def rt75:Nat×Nat:=(139001890,1918744)
private def rt76:Nat×Nat:=(142831105,1861044)
private def rt77:Nat×Nat:=(143461670,1851543)
private def rt78:Nat×Nat:=(120593035,2231525)
private def rt79:Nat×Nat:=(115963591,2320466)
private def rt80:Nat×Nat:=(121621941,2211757)
private def rt81:Nat×Nat:=(71187020,3870561)
private def rt82:Nat×Nat:=(79052565,3471637)
private def rt83:Nat×Nat:=(85607594,3195132)
private def rt84:Nat×Nat:=(98954016,2748265)
private def rt85:Nat×Nat:=(95842052,2838532)
private def rt86:Nat×Nat:=(92712781,2940519)
private def rt87:Nat×Nat:=(93580979,2910430)
private def rt88:Nat×Nat:=(108305539,2499501)
private def rt89:Nat×Nat:=(94073536,2893359)
private def rt90:Nat×Nat:=(94073953,2893345)
private def rt91:Nat×Nat:=(101379061,2677923)
private def rt92:Nat×Nat:=(73645886,3736252)
private def rt93:Nat×Nat:=(79765678,3437789)
private def rt94:Nat×Nat:=(86253712,3168764)
private def rt95:Nat×Nat:=(92414726,2950849)
private def rt96:Nat×Nat:=(86433020,3161447)
private def rt97:Nat×Nat:=(131771359,2027696)
private def rt98:Nat×Nat:=(91652552,2977264)
private def rt99:Nat×Nat:=(86202511,3170854)
private def rt100:Nat×Nat:=(70274059,3920430)
private def rt101:Nat×Nat:=(75700394,3630748)
private def rt102:Nat×Nat:=(74188402,3706618)
private def rt103:Nat×Nat:=(80152873,3419411)
private def rt104:Nat×Nat:=(80529953,3402351)
private def rt105:Nat×Nat:=(81874219,3347491)
private def rt106:Nat×Nat:=(88846045,3074529)
private def rt107:Nat×Nat:=(80069522,3423367)
private def rt108:Nat×Nat:=(67661283,4079982)
private def rt109:Nat×Nat:=(194497841,1331149)
private def rt110:Nat×Nat:=(107628802,2515647)
private def rt111:Nat×Nat:=(170084695,1534641)
private def rt112:Nat×Nat:=(128902404,2071885)
private def rt113:Nat×Nat:=(142583185,1864780)
private def rt114:Nat×Nat:=(82272379,3331242)
private def rt115:Nat×Nat:=(97323629,2795557)
private def rt116:Nat×Nat:=(121917924,2206071)
private def rt117:Nat×Nat:=(72802861,3782300)
private def rt118:Nat×Nat:=(119386861,2254698)
private def rt119:Nat×Nat:=(113952612,2364773)
private def rt120:Nat×Nat:=(175314452,1490132)
private def rt121:Nat×Nat:=(156212332,1693158)
private def rt122:Nat×Nat:=(164901219,1593872)
private def rt123:Nat×Nat:=(162671243,1619353)
private def rt124:Nat×Nat:=(189003151,1376686)
private def rt125:Nat×Nat:=(143224833,1855111)
private def rt126:Nat×Nat:=(150889197,1753984)
private def rt127:Nat×Nat:=(134187230,1991293)
private def rt128:Nat×Nat:=(129397669,2063463)
private def rt129:Nat×Nat:=(135646964,1969297)
private def rt130:Nat×Nat:=(135308137,1974403)
private def rt131:Nat×Nat:=(143292059,1854098)
private def rt132:Nat×Nat:=(110732831,2441591)
private def rt133:Nat×Nat:=(94187686,2889403)
private def rt134:Nat×Nat:=(197334033,1307644)
private def rt135:Nat×Nat:=(129391965,2063549)
private def rt136:Nat×Nat:=(130765920,2042846)
private def rt137:Nat×Nat:=(130028105,2053964)
private def rt138:Nat×Nat:=(184074986,1417529)
private def rt139:Nat×Nat:=(159705574,1653241)
private def rt140:Nat×Nat:=(93613808,2909292)
private def rt141:Nat×Nat:=(93907403,2899117)
private def rt142:Nat×Nat:=(141832325,1876094)
private def rt143:Nat×Nat:=(99557120,2730771)
private def rt144:Nat×Nat:=(146985420,1798592)
private def rt145:Nat×Nat:=(113307201,2380171)
private def rt146:Nat×Nat:=(91758146,2973604)
private def rt147:Nat×Nat:=(112745657,2393568)
private def rt148:Nat×Nat:=(92225368,2957411)
private def rt149:Nat×Nat:=(70519449,3907026)
private def rt150:Nat×Nat:=(99016711,2746446)
private def rt151:Nat×Nat:=(92301423,2954776)
private def rt152:Nat×Nat:=(92624171,2943590)
private def rt153:Nat×Nat:=(89300947,3058763)
private def rt154:Nat×Nat:=(92327484,2953872)
private def rt155:Nat×Nat:=(93952079,2897569)
private def rt156:Nat×Nat:=(89924229,3037162)
private def rt157:Nat×Nat:=(52397154,5304672)
private def rt158:Nat×Nat:=(59981979,4619198)
private def rt159:Nat×Nat:=(70490985,3908580)
private def rt160:Nat×Nat:=(90364877,3021891)
private def rt161:Nat×Nat:=(88048278,3102177)
private def rt162:Nat×Nat:=(137372545,1943296)
private def rt163:Nat×Nat:=(127263974,2103362)
private def rt164:Nat×Nat:=(116494680,2310263)
private def rt165:Nat×Nat:=(197334081,1307643)
private def rt166:Nat×Nat:=(146985449,1798592)
private def rt167:Nat×Nat:=(117707380,2286964)
private def rt168:Nat×Nat:=(78830843,3482161)
private def rt169:Nat×Nat:=(107610513,2516083)
private def rt170:Nat×Nat:=(212111390,1209401)
private def rt171:Nat×Nat:=(98828143,2751916)
private def rt172:Nat×Nat:=(68293373,4040614)
private def rt173:Nat×Nat:=(87262262,3129418)
private def rt174:Nat×Nat:=(97170829,2799989)
private def rt175:Nat×Nat:=(88499318,3086546)
private def rt176:Nat×Nat:=(88388459,3090388)
private def rt177:Nat×Nat:=(85534646,3198109)
private def rt178:Nat×Nat:=(124638034,2153812)
private def rt179:Nat×Nat:=(79877205,3432495)
private def rt180:Nat×Nat:=(86967603,3139630)
private def rt181:Nat×Nat:=(113614634,2372836)
private def rt182:Nat×Nat:=(168354789,1554409)
private def rt183:Nat×Nat:=(119386656,2254702)
private def rt184:Nat×Nat:=(140449490,1896931)
private def rt185:Nat×Nat:=(105299610,2571217)
private def rt186:Nat×Nat:=(97932610,2777892)
private def rt187:Nat×Nat:=(134393891,1988179)
private def rt188:Nat×Nat:=(136758425,1952549)
private def rt189:Nat×Nat:=(140111110,1902030)
private def rt190:Nat×Nat:=(218774610,1171750)
private def rt191:Nat×Nat:=(180764007,1444969)
private def rt192:Nat×Nat:=(134558159,1985704)
private def rt193:Nat×Nat:=(131013841,2039110)
private def rt194:Nat×Nat:=(120457810,2234123)
private def rt195:Nat×Nat:=(137896872,1935395)
private def rt196:Nat×Nat:=(178925601,1460205)
private def rt197:Nat×Nat:=(134121957,1992276)
private def rt198:Nat×Nat:=(138415562,1927579)
private def rt199:Nat×Nat:=(187204187,1391595)
private def rt200:Nat×Nat:=(132755461,2012867)
private def rt201:Nat×Nat:=(130509426,2046711)
private def rt202:Nat×Nat:=(136407555,1957836)
private def rt203:Nat×Nat:=(129745966,2058215)
private def rt204:Nat×Nat:=(135885246,1965707)
private def rt205:Nat×Nat:=(138493452,1926405)
private def rt206:Nat×Nat:=(143694942,1848028)
private def rt207:Nat×Nat:=(144052650,1842638)
private def rt208:Nat×Nat:=(131725357,2028389)
private def rt209:Nat×Nat:=(136775965,1952285)
private def rt210:Nat×Nat:=(136752643,1952636)
private def rt211:Nat×Nat:=(183819675,1419645)
private def rt212:Nat×Nat:=(133363787,2003701)
private def rt213:Nat×Nat:=(218208617,1174948)
private def rt214:Nat×Nat:=(240521668,1048865)
private def rt215:Nat×Nat:=(137110667,1947242)
private def rt216:Nat×Nat:=(140352091,1898399)
private def rt217:Nat×Nat:=(144804696,1831306)
private def rt218:Nat×Nat:=(144811871,1831197)
private def rt219:Nat×Nat:=(79531299,3448914)
private def rt220:Nat×Nat:=(82536608,3320459)
private def rt221:Nat×Nat:=(96491324,2819699)
private def rt222:Nat×Nat:=(87665930,3115428)
private def rt223:Nat×Nat:=(79295297,3460116)
private def rt224:Nat×Nat:=(93409886,2916360)
private def rt225:Nat×Nat:=(102703909,2639494)
private def rt226:Nat×Nat:=(89025158,3068321)
private def rt227:Nat×Nat:=(115895926,2321766)
private def rt228:Nat×Nat:=(104582245,2588332)
private def rt229:Nat×Nat:=(125502299,2137208)
private def rt230:Nat×Nat:=(107673119,2514590)
private def rt231:Nat×Nat:=(138599759,1924803)
private def rt232:Nat×Nat:=(141478980,1881419)
private def rt233:Nat×Nat:=(81484335,3363402)
private def rt234:Nat×Nat:=(92609514,2944098)
private def rt235:Nat×Nat:=(104445375,2591598)
private def rt236:Nat×Nat:=(119798592,2246788)
private def rt237:Nat×Nat:=(104895112,2580868)
private def rt238:Nat×Nat:=(120131016,2240401)
private def rt239:Nat×Nat:=(112660892,2395591)
private def rt240:Nat×Nat:=(125871117,2130122)
private def rt241:Nat×Nat:=(107730129,2513230)
private def rt242:Nat×Nat:=(107558212,2517331)
private def rt243:Nat×Nat:=(60315086,4592846)
private def rt244:Nat×Nat:=(79868210,3432922)
private def rt245:Nat×Nat:=(92308687,2954524)
private def rt246:Nat×Nat:=(80096559,3422084)
private def rt247:Nat×Nat:=(96490363,2819727)
private def rt248:Nat×Nat:=(82057930,3339994)
private def rt249:Nat×Nat:=(91515402,2982017)
private def rt250:Nat×Nat:=(79724477,3439745)
private def rt251:Nat×Nat:=(50105167,5552780)
private def rt252:Nat×Nat:=(92647763,2942772)
private def rt253:Nat×Nat:=(70215956,3923603)
private def rt254:Nat×Nat:=(94259699,2886907)
private def rt255:Nat×Nat:=(70970726,3882376)
private def rt256:Nat×Nat:=(100247837,2710736)
private def rt257:Nat×Nat:=(73774600,3729221)
private def rt258:Nat×Nat:=(130527287,2046442)
private def rt259:Nat×Nat:=(93041652,2929121)
private def rt260:Nat×Nat:=(89496901,3051972)
private def rt261:Nat×Nat:=(61249507,4518925)
private def rt262:Nat×Nat:=(68279895,4041453)
private def rt263:Nat×Nat:=(66320951,4163461)
private def rt264:Nat×Nat:=(74048550,3714257)
private def rt265:Nat×Nat:=(74537096,3687571)
private def rt266:Nat×Nat:=(85311469,3207217)
private def rt267:Nat×Nat:=(73940560,3720156)
private def rt268:Nat×Nat:=(65768133,4197891)
private def rt269:Nat×Nat:=(91824627,2971300)
private def rt270:Nat×Nat:=(87800835,3110753)
private def rt271:Nat×Nat:=(91872899,2969627)
private def rt272:Nat×Nat:=(92958109,2932017)
private def rt273:Nat×Nat:=(98948825,2748415)
private def rt274:Nat×Nat:=(92787235,2937939)
private def rt275:Nat×Nat:=(93193291,2923866)
private def rt276:Nat×Nat:=(243508968,1031985)
private def rt277:Nat×Nat:=(127580799,2097275)
private def rt278:Nat×Nat:=(118764895,2266647)
private def rt279:Nat×Nat:=(240521619,1048866)
private def rt280:Nat×Nat:=(117384674,2293164)
private def rt281:Nat×Nat:=(118687504,2268134)
private def rt282:Nat×Nat:=(119154725,2259158)
private def rt283:Nat×Nat:=(150242275,1761377)
private def rt284:Nat×Nat:=(168336106,1554622)
private def rt285:Nat×Nat:=(99627748,2728722)
private def rt286:Nat×Nat:=(82976916,3302490)
private def rt287:Nat×Nat:=(86399561,3162812)
private def rt288:Nat×Nat:=(190256413,1366300)
private def rt289:Nat×Nat:=(81142838,3377339)
private def rt290:Nat×Nat:=(99236670,2740066)
private def rt291:Nat×Nat:=(87542235,3119715)
private def rt292:Nat×Nat:=(51924385,5355785)
private def rt293:Nat×Nat:=(85148980,3213848)
private def rt294:Nat×Nat:=(119110562,2260006)
private def rt295:Nat×Nat:=(127817917,2092720)
private def rt296:Nat×Nat:=(162102636,1625851)
private def rt297:Nat×Nat:=(142983495,1858748)
private def rt298:Nat×Nat:=(236302449,1072707)
private def rt299:Nat×Nat:=(125857922,2130375)
private def rt300:Nat×Nat:=(228237155,1118280)
private def rt301:Nat×Nat:=(135598954,1970021)
private def rt302:Nat×Nat:=(135465226,1972036)
private def rt303:Nat×Nat:=(123770064,2170488)
private def rt304:Nat×Nat:=(160691894,1641971)
private def rt305:Nat×Nat:=(118969752,2262712)
private def rt306:Nat×Nat:=(128932186,2071312)
private def rt307:Nat×Nat:=(128798458,2073882)
private def rt308:Nat×Nat:=(116842810,2303575)
private def rt309:Nat×Nat:=(117409626,2292685)
private def rt310:Nat×Nat:=(110700406,2442364)
private def rt311:Nat×Nat:=(196648952,1313321)
private def rt312:Nat×Nat:=(191584321,1355295)
private def rt313:Nat×Nat:=(69610023,3958610)
private def rt314:Nat×Nat:=(97815051,2781302)
private def rt315:Nat×Nat:=(60967165,4541261)
private def rt316:Nat×Nat:=(57940582,4784677)
private def rt317:Nat×Nat:=(87409312,3124322)
private def rt318:Nat×Nat:=(69712932,3952200)
private def rt319:Nat×Nat:=(74079527,3712565)
private def rt320:Nat×Nat:=(102859197,2634989)
private def rt321:Nat×Nat:=(88107081,3100139)
private def rt322:Nat×Nat:=(94076827,2893245)
private def rt323:Nat×Nat:=(82472616,3323071)
private def rt324:Nat×Nat:=(85658493,3193055)
private def rt325:Nat×Nat:=(81724463,3353603)
private def rt326:Nat×Nat:=(143556490,1850114)
private def rt327:Nat×Nat:=(139675015,1908601)
private def rt328:Nat×Nat:=(230989193,1102730)
private def rt329:Nat×Nat:=(244201005,1028075)
private def rt330:Nat×Nat:=(186041274,1401233)
private def rt331:Nat×Nat:=(159368892,1657089)
private def rt332:Nat×Nat:=(112418916,2401364)
private def rt333:Nat×Nat:=(103334483,2621203)
private def rt334:Nat×Nat:=(135237453,1975468)
private def rt335:Nat×Nat:=(139070561,1917709)
private def rt336:Nat×Nat:=(139859300,1905824)
private def rt337:Nat×Nat:=(92811299,2937105)
private def rt338:Nat×Nat:=(152197996,1739029)
private def rt339:Nat×Nat:=(122369448,2197396)
private def rt340:Nat×Nat:=(211870052,1210765)
private def rt341:Nat×Nat:=(122961164,2186028)
private def rt342:Nat×Nat:=(134207349,1990990)
private def rt343:Nat×Nat:=(138473981,1926699)
private def rt344:Nat×Nat:=(119657049,2249507)
private def rt345:Nat×Nat:=(226597402,1127546)
private def rt346:Nat×Nat:=(129645589,2059728)
private def rt347:Nat×Nat:=(135816575,1966741)
private def rt348:Nat×Nat:=(134889156,1980716)
private def rt349:Nat×Nat:=(138832279,1921300)
private def rt350:Nat×Nat:=(129462151,2062492)
private def rt351:Nat×Nat:=(120516245,2233000)
private def rt352:Nat×Nat:=(142087920,1872243)
private def rt353:Nat×Nat:=(142953232,1859204)
private def rt354:Nat×Nat:=(151273090,1749598)
private def rt355:Nat×Nat:=(166324340,1577610)
private def rt356:Nat×Nat:=(187688214,1387584)
private def rt357:Nat×Nat:=(139034427,1918254)
private def rt358:Nat×Nat:=(119213131,2258036)
private def rt359:Nat×Nat:=(123754226,2170792)
private def rt360:Nat×Nat:=(203245302,1259500)
private def rt361:Nat×Nat:=(206336175,1242034)
private def rt362:Nat×Nat:=(180357871,1448335)
private def rt363:Nat×Nat:=(227946031,1119925)
private def rt364:Nat×Nat:=(103851265,2606213)
private def rt365:Nat×Nat:=(110240122,2453346)
private def rt366:Nat×Nat:=(125291372,2141260)
private def rt367:Nat×Nat:=(131316644,2034548)
private def rt368:Nat×Nat:=(91009327,2999556)
private def rt369:Nat×Nat:=(144452454,1836613)
private def rt370:Nat×Nat:=(144570890,1834829)
private def rt371:Nat×Nat:=(124666861,2153258)
private def rt372:Nat×Nat:=(162075464,1626161)
private def rt373:Nat×Nat:=(162525202,1621022)
private def rt374:Nat×Nat:=(165360218,1588627)
private def rt375:Nat×Nat:=(186913063,1394008)
private def rt376:Nat×Nat:=(120276007,2237616)
private def rt377:Nat×Nat:=(131266938,2035297)
private def rt378:Nat×Nat:=(136925795,1950027)
private def rt379:Nat×Nat:=(115401680,2331262)
private def rt380:Nat×Nat:=(105099431,2575993)
private def rt381:Nat×Nat:=(107427360,2520453)
private def rt382:Nat×Nat:=(140236559,1900140)
private def rt383:Nat×Nat:=(134487570,1986767)
private def rt384:Nat×Nat:=(120447466,2234322)
private def rt385:Nat×Nat:=(120924425,2225158)
private def rt386:Nat×Nat:=(128592742,2077834)
private def rt387:Nat×Nat:=(89131202,3064646)
private def rt388:Nat×Nat:=(62054866,4457773)
private def rt389:Nat×Nat:=(77345199,3552677)
private def rt390:Nat×Nat:=(170280320,1532406)
private def rt391:Nat×Nat:=(170767162,1527818)
private def rt392:Nat×Nat:=(169973878,1535908)
private def rt393:Nat×Nat:=(107007885,2530461)
private def rt394:Nat×Nat:=(130654359,2044527)
private def rt395:Nat×Nat:=(124065515,2164811)
private def rt396:Nat×Nat:=(77543771,3543252)
private def rt397:Nat×Nat:=(41046386,6810686)
private def rt398:Nat×Nat:=(67310530,4101827)
private def rt399:Nat×Nat:=(115521666,2328956)
private def rt400:Nat×Nat:=(187837330,1386348)
private def rt401:Nat×Nat:=(149693815,1767644)
private def rt402:Nat×Nat:=(117856836,2284093)
private def rt403:Nat×Nat:=(190673894,1362840)
private def rt404:Nat×Nat:=(133339793,2004062)
private def rt405:Nat×Nat:=(156986267,1684314)
private def rt406:Nat×Nat:=(150397423,1759604)
private def rt407:Nat×Nat:=(90445027,3019113)
private def rt408:Nat×Nat:=(69315098,3976978)
private def rt409:Nat×Nat:=(176025723,1484238)
private def rt410:Nat×Nat:=(117056486,2299469)
private def rt411:Nat×Nat:=(135150317,1976781)
private def rt412:Nat×Nat:=(94127381,2891493)
private def rt413:Nat×Nat:=(68017499,4057796)
private def rt414:Nat×Nat:=(84777026,3229028)
private def rt415:Nat×Nat:=(156271080,1692487)
private def rt416:Nat×Nat:=(197803404,1303754)
private def rt417:Nat×Nat:=(157404562,1679535)
private def rt418:Nat×Nat:=(178684263,1462205)
private def rt419:Nat×Nat:=(127694509,2095091)
private def rt420:Nat×Nat:=(129660574,2059502)
private def rt421:Nat×Nat:=(135826827,1966587)
private def rt422:Nat×Nat:=(102641949,2641291)
private def rt423:Nat×Nat:=(121532919,2213468)
private def rt424:Nat×Nat:=(121938976,2205667)
private def rt425:Nat×Nat:=(110307199,2451746)
private def rt426:Nat×Nat:=(108264849,2500472)
private def rt427:Nat×Nat:=(101712264,2668258)
private def rt428:Nat×Nat:=(121016055,2223398)
private def rt429:Nat×Nat:=(117228844,2296158)
private def rt430:Nat×Nat:=(120099851,2241000)
private def rt431:Nat×Nat:=(73394339,3749992)
private def rt432:Nat×Nat:=(159307787,1657787)
private def rt433:Nat×Nat:=(161404962,1633823)
private def rt434:Nat×Nat:=(98636351,2757479)
private def rt435:Nat×Nat:=(130785221,2042555)
private def rt436:Nat×Nat:=(121747890,2209338)
private def rt437:Nat×Nat:=(115343122,2332387)
private def rt438:Nat×Nat:=(148827737,1777540)
private def rt439:Nat×Nat:=(176388944,1481227)
private def rt440:Nat×Nat:=(242107482,1039905)
private def rt441:Nat×Nat:=(134029156,1993675)
private def rt442:Nat×Nat:=(138243923,1930165)
private def rt443:Nat×Nat:=(93004252,2930418)
private def rt444:Nat×Nat:=(93686573,2906770)
private def rt445:Nat×Nat:=(99072788,2744820)
private def rt446:Nat×Nat:=(95885081,2837284)
private def rt447:Nat×Nat:=(138439548,1927218)
private def rt448:Nat×Nat:=(141261224,1884700)
private def rt449:Nat×Nat:=(175851836,1485679)
private def rt450:Nat×Nat:=(124703091,2152562)
private def rt451:Nat×Nat:=(137093678,1947498)
private def rt452:Nat×Nat:=(140340468,1898574)
private def rt453:Nat×Nat:=(162875181,1617023)
private def rt454:Nat×Nat:=(99073252,2744806)
private def rt455:Nat×Nat:=(95885249,2837279)
private def rt456:Nat×Nat:=(99072920,2744816)
private def rt457:Nat×Nat:=(95885129,2837282)
private def rt458:Nat×Nat:=(141723185,1877739)
private def rt459:Nat×Nat:=(142703703,1862964)
private def rt460:Nat×Nat:=(99073154,2744809)
private def rt461:Nat×Nat:=(95885213,2837280)
private def rt462:Nat×Nat:=(146133577,1811282)
private def rt463:Nat×Nat:=(145721004,1817498)
private def rt464:Nat×Nat:=(144787707,1831562)
private def rt465:Nat×Nat:=(144800248,1831373)
private def rt466:Nat×Nat:=(96491094,2819706)
private def rt467:Nat×Nat:=(87665861,3115431)
private def rt468:Nat×Nat:=(98335884,2766195)
private def rt469:Nat×Nat:=(153859238,1720046)
private def rt470:Nat×Nat:=(113451731,2376723)
private def rt471:Nat×Nat:=(69331600,3975951)
private def rt472:Nat×Nat:=(167432572,1564947)
private def rt473:Nat×Nat:=(102319891,2650633)
private def rt474:Nat×Nat:=(152391372,1736819)
private def rt475:Nat×Nat:=(188584353,1380157)
private def rt476:Nat×Nat:=(93128046,2926127)
private def rt477:Nat×Nat:=(128881107,2072294)
private def rt478:Nat×Nat:=(82465232,3323372)
private def rt479:Nat×Nat:=(165531666,1586668)
private def rt480:Nat×Nat:=(79547741,3448133)
private def rt481:Nat×Nat:=(82541580,3320256)
private def rt482:Nat×Nat:=(96491069,2819706)
private def rt483:Nat×Nat:=(87665853,3115431)
private def rt484:Nat×Nat:=(174513780,1496768)
private def rt485:Nat×Nat:=(104947217,2579625)
private def rt486:Nat×Nat:=(125727666,2132878)
private def rt487:Nat×Nat:=(130889888,2040978)
private def rt488:Nat×Nat:=(139882960,1905468)
private def rt489:Nat×Nat:=(142248712,1869820)
private def rt490:Nat×Nat:=(133119225,2007386)
private def rt491:Nat×Nat:=(137729558,1937916)
private def rt492:Nat×Nat:=(140341810,1898554)
private def rt493:Nat×Nat:=(142670777,1863460)
private def rt494:Nat×Nat:=(136567446,1955427)
private def rt495:Nat×Nat:=(140088605,1902369)
private def rt496:Nat×Nat:=(138572798,1925210)
private def rt497:Nat×Nat:=(141460535,1881696)
private def rt498:Nat×Nat:=(115653350,2326427)
private def rt499:Nat×Nat:=(89492379,3052129)
private def rt500:Nat×Nat:=(108746037,2488992)
private def rt501:Nat×Nat:=(103839315,2606560)
private def rt502:Nat×Nat:=(103102165,2627942)
private def rt503:Nat×Nat:=(105079843,2576461)
private def rt504:Nat×Nat:=(125809562,2131305)
private def rt505:Nat×Nat:=(113307471,2380165)
private def rt506:Nat×Nat:=(130890054,2040976)
private def rt507:Nat×Nat:=(145671257,1818248)
private def rt508:Nat×Nat:=(89315163,3058271)
private def rt509:Nat×Nat:=(108615048,2492117)
private def rt510:Nat×Nat:=(94167109,2890116)
private def rt511:Nat×Nat:=(134138376,1992029)
private def rt512:Nat×Nat:=(138890245,1920426)
private def rt513:Nat×Nat:=(93635813,2908530)
private def rt514:Nat×Nat:=(89775783,3042307)
private def rt515:Nat×Nat:=(73992764,3717304)
private def rt516:Nat×Nat:=(149957806,1764627)
private def rt517:Nat×Nat:=(76278735,3603297)
private def rt518:Nat×Nat:=(100247839,2710736)
private def rt519:Nat×Nat:=(76278644,3603302)
private def rt520:Nat×Nat:=(99062441,2745120)
private def rt521:Nat×Nat:=(93295698,2920317)
private def rt522:Nat×Nat:=(88627355,3082108)
private def rt523:Nat×Nat:=(92798500,2937548)
private def rt524:Nat×Nat:=(93217966,2923011)
private def rt525:Nat×Nat:=(136095548,1962538)
private def rt526:Nat×Nat:=(139765763,1907234)
private def rt527:Nat×Nat:=(54508736,5095690)
private def rt528:Nat×Nat:=(79282660,3460715)
private def rt529:Nat×Nat:=(72496396,3799040)
private def rt530:Nat×Nat:=(91752854,2973787)
private def rt531:Nat×Nat:=(80191833,3417561)
private def rt532:Nat×Nat:=(90752092,3008471)
private def rt533:Nat×Nat:=(79574257,3446875)
private def rt534:Nat×Nat:=(96490384,2819726)
private def rt535:Nat×Nat:=(89949199,3036297)
private def rt536:Nat×Nat:=(99161704,2742241)
private def rt537:Nat×Nat:=(93079659,2927804)
private def rt538:Nat×Nat:=(88505974,3086315)
private def rt539:Nat×Nat:=(99030515,2746046)
private def rt540:Nat×Nat:=(79081761,3470251)
private def rt541:Nat×Nat:=(73892607,3722775)
private def rt542:Nat×Nat:=(126252822,2122789)
private def rt543:Nat×Nat:=(121905544,2206309)
private def rt544:Nat×Nat:=(196480095,1314721)
private def rt545:Nat×Nat:=(121356921,2216849)
private def rt546:Nat×Nat:=(114448063,2352952)
private def rt547:Nat×Nat:=(69940469,3938651)
private def rt548:Nat×Nat:=(160641081,1642552)
private def rt549:Nat×Nat:=(98169535,2771020)
private def rt550:Nat×Nat:=(140396548,1897729)
private def rt551:Nat×Nat:=(228587097,1116303)
private def rt552:Nat×Nat:=(210896380,1216266)
private def rt553:Nat×Nat:=(145675183,1818189)
private def rt554:Nat×Nat:=(207006508,1238247)
private def rt555:Nat×Nat:=(137573010,1940275)
private def rt556:Nat×Nat:=(115944223,2320838)
private def rt557:Nat×Nat:=(121603663,2212109)
private def rt558:Nat×Nat:=(118877492,2264484)
private def rt559:Nat×Nat:=(139008415,1918646)
private def rt560:Nat×Nat:=(155948589,1696172)
private def rt561:Nat×Nat:=(87773618,3111696)
private def rt562:Nat×Nat:=(85598242,3195514)
private def rt563:Nat×Nat:=(81651625,3356575)
private def rt564:Nat×Nat:=(63803673,4334579)
private def rt565:Nat×Nat:=(81810614,3350087)
private def rt566:Nat×Nat:=(92008701,2964921)
private def rt567:Nat×Nat:=(77777790,3532144)
private def rt568:Nat×Nat:=(88258770,3094882)
private def rt569:Nat×Nat:=(82871882,3306777)
private def rt570:Nat×Nat:=(148623596,1779873)
private def rt571:Nat×Nat:=(119722509,2248250)
private def rt572:Nat×Nat:=(141629508,1879150)
private def rt573:Nat×Nat:=(247560763,1009090)
private def rt574:Nat×Nat:=(151287119,1749437)
private def rt575:Nat×Nat:=(136000913,1963964)
private def rt576:Nat×Nat:=(139592870,1909839)
private def rt577:Nat×Nat:=(120946353,2224737)
private def rt578:Nat×Nat:=(128453098,2080517)
private def rt579:Nat×Nat:=(135000751,1979034)
private def rt580:Nat×Nat:=(133685365,1998855)
private def rt581:Nat×Nat:=(124447632,2157470)
private def rt582:Nat×Nat:=(298735901,822522)
private def rt583:Nat×Nat:=(170177637,1533579)
private def rt584:Nat×Nat:=(128318354,2083105)
private def rt585:Nat×Nat:=(134908568,1980423)
private def rt586:Nat×Nat:=(243334655,1032970)
private def rt587:Nat×Nat:=(128024562,2088750)
private def rt588:Nat×Nat:=(134707575,1983452)
private def rt589:Nat×Nat:=(129387823,2063612)
private def rt590:Nat×Nat:=(129183507,2066690)
private def rt591:Nat×Nat:=(135500448,1971505)
private def rt592:Nat×Nat:=(131680201,2029069)
private def rt593:Nat×Nat:=(129256776,2065586)
private def rt594:Nat×Nat:=(135550575,1970750)
private def rt595:Nat×Nat:=(129517978,2061650)
private def rt596:Nat×Nat:=(135729272,1968057)
private def rt597:Nat×Nat:=(182236180,1432768)
private def rt598:Nat×Nat:=(130872659,2041238)
private def rt599:Nat×Nat:=(136656056,1954092)
private def rt600:Nat×Nat:=(129167311,2066934)
private def rt601:Nat×Nat:=(135489368,1971672)
private def rt602:Nat×Nat:=(211744765,1211473)
private def rt603:Nat×Nat:=(168736088,1550052)
private def rt604:Nat×Nat:=(141638614,1879013)
private def rt605:Nat×Nat:=(142645846,1863836)
private def rt606:Nat×Nat:=(142899291,1860017)
private def rt607:Nat×Nat:=(143508318,1850840)
private def rt608:Nat×Nat:=(142931482,1859532)
private def rt609:Nat×Nat:=(143530341,1850508)
private def rt610:Nat×Nat:=(126338870,2121135)
private def rt611:Nat×Nat:=(77207073,3559234)
private def rt612:Nat×Nat:=(100385834,2706733)
private def rt613:Nat×Nat:=(48790017,5709005)
private def rt614:Nat×Nat:=(160698289,1641898)
private def rt615:Nat×Nat:=(98204496,2770006)
private def rt616:Nat×Nat:=(108389557,2497497)
private def rt617:Nat×Nat:=(57715865,4804513)
private def rt618:Nat×Nat:=(94646225,2873512)
private def rt619:Nat×Nat:=(107606051,2516190)
private def rt620:Nat×Nat:=(142429115,1867102)
private def rt621:Nat×Nat:=(125246942,2142114)
private def rt622:Nat×Nat:=(136216254,1960719)
private def rt623:Nat×Nat:=(139848342,1905989)
private def rt624:Nat×Nat:=(115948789,2320751)
private def rt625:Nat×Nat:=(136147926,1961748)
private def rt626:Nat×Nat:=(139801597,1906694)
private def rt627:Nat×Nat:=(115764729,2324287)
private def rt628:Nat×Nat:=(149862324,1765718)
private def rt629:Nat×Nat:=(103966790,2603016)
private def rt630:Nat×Nat:=(170491496,1530103)
private def rt631:Nat×Nat:=(127062165,2107239)
private def rt632:Nat×Nat:=(116894827,2302575)
private def rt633:Nat×Nat:=(139704491,1908157)
private def rt634:Nat×Nat:=(92638653,2943088)
private def rt635:Nat×Nat:=(151914881,1742264)
private def rt636:Nat×Nat:=(122296822,2198792)
private def rt637:Nat×Nat:=(111832397,2415357)
private def rt638:Nat×Nat:=(128657842,2076583)
private def rt639:Nat×Nat:=(135140823,1976924)
private def rt640:Nat×Nat:=(143720143,1847648)
private def rt641:Nat×Nat:=(144069892,1842378)
private def rt642:Nat×Nat:=(114536518,2350842)
private def rt643:Nat×Nat:=(95615104,2845115)
private def rt644:Nat×Nat:=(99559051,2730715)
private def rt645:Nat×Nat:=(99191370,2741380)
private def rt646:Nat×Nat:=(69174172,3985755)
private def rt647:Nat×Nat:=(86218704,3170193)
private def rt648:Nat×Nat:=(157557880,1677783)
private def rt649:Nat×Nat:=(87603938,3117577)
private def rt650:Nat×Nat:=(46448258,6003191)
private def rt651:Nat×Nat:=(76168871,3608512)
private def rt652:Nat×Nat:=(117421121,2292464)
private def rt653:Nat×Nat:=(100505194,2703271)
private def rt654:Nat×Nat:=(74716971,3677746)
private def rt655:Nat×Nat:=(102451005,2646830)
private def rt656:Nat×Nat:=(64562574,4281119)
private def rt657:Nat×Nat:=(105873902,2557516)
private def rt658:Nat×Nat:=(110537224,2446258)
private def rt659:Nat×Nat:=(115584001,2327759)
private def rt660:Nat×Nat:=(124631667,2153934)
private def rt661:Nat×Nat:=(130403923,2048301)
private def rt662:Nat×Nat:=(121392939,2216157)
private def rt663:Nat×Nat:=(121857385,2207234)
private def rt664:Nat×Nat:=(322722066,738188)
private def rt665:Nat×Nat:=(240961661,1046379)
private def rt666:Nat×Nat:=(118718811,2267533)
private def rt667:Nat×Nat:=(244200956,1028075)
private def rt668:Nat×Nat:=(211725552,1211581)
private def rt669:Nat×Nat:=(215476716,1190385)
private def rt670:Nat×Nat:=(139852391,1905928)
private def rt671:Nat×Nat:=(206667791,1240161)
private def rt672:Nat×Nat:=(121299140,2217959)
private def rt673:Nat×Nat:=(123802494,2169865)
private def rt674:Nat×Nat:=(120183949,2239384)
private def rt675:Nat×Nat:=(122083404,2202892)
private def rt676:Nat×Nat:=(203610274,1257437)
private def rt677:Nat×Nat:=(124085389,2164430)
private def rt678:Nat×Nat:=(146447337,1806554)
private def rt679:Nat×Nat:=(241047473,1045894)
private def rt680:Nat×Nat:=(166034974,1580917)
private def rt681:Nat×Nat:=(134244940,1990423)
private def rt682:Nat×Nat:=(77548159,3543044)
private def rt683:Nat×Nat:=(127168508,2105196)
private def rt684:Nat×Nat:=(183219594,1424618)
private def rt685:Nat×Nat:=(140795312,1891720)
private def rt686:Nat×Nat:=(77110612,3563812)
private def rt687:Nat×Nat:=(126450991,2118981)
private def rt688:Nat×Nat:=(172561015,1512952)
private def rt689:Nat×Nat:=(147122468,1797026)
private def rt690:Nat×Nat:=(170290981,1532284)
private def rt691:Nat×Nat:=(206015183,1243848)
private def rt692:Nat×Nat:=(202908296,1261446)
private def rt693:Nat×Nat:=(130768673,2042805)
private def rt694:Nat×Nat:=(130031522,2053912)
private def rt695:Nat×Nat:=(130866247,2041334)
private def rt696:Nat×Nat:=(136562914,1955495)
private def rt697:Nat×Nat:=(114304274,2356383)
private def rt698:Nat×Nat:=(127126340,2106007)
private def rt699:Nat×Nat:=(203742900,1256688)
private def rt700:Nat×Nat:=(186838401,1394627)
private def rt701:Nat×Nat:=(196704474,1312861)
private def rt702:Nat×Nat:=(174948838,1493162)
private def rt703:Nat×Nat:=(207438215,1235807)
private def rt704:Nat×Nat:=(151569741,1746208)
private def rt705:Nat×Nat:=(323403846,735791)
private def rt706:Nat×Nat:=(214271395,1197196)
private def rt707:Nat×Nat:=(163508894,1609782)
private def rt708:Nat×Nat:=(157742151,1675677)
private def rt709:Nat×Nat:=(163518685,1609670)
private def rt710:Nat×Nat:=(110261049,2452847)
private def rt711:Nat×Nat:=(224441699,1139727)
private def rt712:Nat×Nat:=(121544184,2213251)
private def rt713:Nat×Nat:=(121963650,2205193)
private def rt714:Nat×Nat:=(88329557,3092429)
private def rt715:Nat×Nat:=(108564552,2493322)
private def rt716:Nat×Nat:=(117477950,2291372)
private def rt717:Nat×Nat:=(82409475,3325647)
private def rt718:Nat×Nat:=(46903210,5944064)
private def rt719:Nat×Nat:=(109262353,2476674)
private def rt720:Nat×Nat:=(76914930,3573100)
private def rt721:Nat×Nat:=(129948144,2055169)
private def rt722:Nat×Nat:=(128947382,2071021)
private def rt723:Nat×Nat:=(134685674,1983782)
private def rt724:Nat×Nat:=(128144489,2086446)
private def rt725:Nat×Nat:=(163608157,1608647)
private def rt726:Nat×Nat:=(157526112,1678146)
private def rt727:Nat×Nat:=(127776199,2093521)
private def rt728:Nat×Nat:=(191772389,1353736)
private def rt729:Nat×Nat:=(180149816,1450059)
private def rt730:Nat×Nat:=(98363599,2765391)
private def rt731:Nat×Nat:=(106519896,2542104)
private def rt732:Nat×Nat:=(164146150,1602500)
private def rt733:Nat×Nat:=(116402153,2312041)
private def rt734:Nat×Nat:=(138616381,1924553)
private def rt735:Nat×Nat:=(246481944,1015186)
private def rt736:Nat×Nat:=(119254437,2257242)
private def rt737:Nat×Nat:=(136017793,1963709)
private def rt738:Nat×Nat:=(139604418,1909665)
private def rt739:Nat×Nat:=(264552600,942708)
private def rt740:Nat×Nat:=(129340148,2064330)
private def rt741:Nat×Nat:=(116441027,2311294)
private def rt742:Nat×Nat:=(135578448,1970330)
private def rt743:Nat×Nat:=(139303848,1914194)
private def rt744:Nat×Nat:=(134762516,1982624)
private def rt745:Nat×Nat:=(180899835,1443843)
private def rt746:Nat×Nat:=(128282816,2083788)
private def rt747:Nat×Nat:=(131238485,2035725)
private def rt748:Nat×Nat:=(117054425,2299509)
private def rt749:Nat×Nat:=(135674237,1968886)
private def rt750:Nat×Nat:=(139369380,1913207)
private def rt751:Nat×Nat:=(126144032,2124879)
private def rt752:Nat×Nat:=(175787301,1486213)
private def rt753:Nat×Nat:=(124657327,2153441)
private def rt754:Nat×Nat:=(229067517,1113588)
private def rt755:Nat×Nat:=(280077732,888123)
private def rt756:Nat×Nat:=(128537669,2078892)
private def rt757:Nat×Nat:=(135058608,1978163)
private def rt758:Nat×Nat:=(131619180,2029989)
private def rt759:Nat×Nat:=(137166776,1946396)
private def rt760:Nat×Nat:=(91636171,2977831)
private def rt761:Nat×Nat:=(99250911,2739653)
private def rt762:Nat×Nat:=(167413018,1565170)
private def rt763:Nat×Nat:=(107323848,2522923)
private def rt764:Nat×Nat:=(128924319,2071464)
private def rt765:Nat×Nat:=(107546958,2517600)
private def rt766:Nat×Nat:=(183829251,1419565)
private def rt767:Nat×Nat:=(127861039,2091891)
private def rt768:Nat×Nat:=(107260141,2524443)
private def rt769:Nat×Nat:=(285027253,870720)
private def rt770:Nat×Nat:=(129713775,2058700)
private def rt771:Nat×Nat:=(135863223,1966038)
private def rt772:Nat×Nat:=(129748616,2058175)
private def rt773:Nat×Nat:=(135887059,1965679)
private def rt774:Nat×Nat:=(129988181,2054565)
private def rt775:Nat×Nat:=(136050954,1963210)
private def rt776:Nat×Nat:=(132298734,2019749)
private def rt777:Nat×Nat:=(137631683,1939391)
private def rt778:Nat×Nat:=(129703827,2058850)
private def rt779:Nat×Nat:=(135856417,1966141)
private def rt780:Nat×Nat:=(87440671,3123235)
private def rt781:Nat×Nat:=(94192556,2889234)
private def rt782:Nat×Nat:=(92311214,2954436)
private def rt783:Nat×Nat:=(99732691,2725678)
private def rt784:Nat×Nat:=(100201884,2712069)
private def rt785:Nat×Nat:=(101874529,2663551)
private def rt786:Nat×Nat:=(110549439,2445966)
private def rt787:Nat×Nat:=(99628979,2728687)
private def rt788:Nat×Nat:=(297645534,826355)
private def rt789:Nat×Nat:=(155210426,1704607)
private def rt790:Nat×Nat:=(133809841,1996979)
private def rt791:Nat×Nat:=(138093883,1932426)
private def rt792:Nat×Nat:=(115811367,2323391)
private def rt793:Nat×Nat:=(133516049,2001406)
private def rt794:Nat×Nat:=(137892890,1935455)
private def rt795:Nat×Nat:=(115019954,2339308)
private def rt796:Nat×Nat:=(134674994,1983943)
private def rt797:Nat×Nat:=(138685763,1923508)
private def rt798:Nat×Nat:=(134748263,1982839)
private def rt799:Nat×Nat:=(138735890,1922752)
private def rt800:Nat×Nat:=(136364146,1958490)
private def rt801:Nat×Nat:=(139841371,1906094)
private def rt802:Nat×Nat:=(122692124,2191197)
private def rt803:Nat×Nat:=(134658798,1984187)
private def rt804:Nat×Nat:=(138674683,1923674)
private def rt805:Nat×Nat:=(202752992,1262734)
private def rt806:Nat×Nat:=(162875283,1617022)
private def rt807:Nat×Nat:=(120099926,2240999)
private def rt808:Nat×Nat:=(73394385,3749989)
private def rt809:Nat×Nat:=(231689058,1098775)
private def rt810:Nat×Nat:=(154459346,1713189)
private def rt811:Nat×Nat:=(94391808,2882329)
private def rt812:Nat×Nat:=(134149329,1991864)
private def rt813:Nat×Nat:=(138326138,1928926)
private def rt814:Nat×Nat:=(138616427,1924552)
private def rt815:Nat×Nat:=(141491670,1881227)
private def rt816:Nat×Nat:=(143349286,1853236)
private def rt817:Nat×Nat:=(156975804,1684434)
private def rt818:Nat×Nat:=(135351559,1973748)
private def rt819:Nat×Nat:=(186382901,1398402)
private def rt820:Nat×Nat:=(140934562,1889622)
private def rt821:Nat×Nat:=(132171062,2021673)
private def rt822:Nat×Nat:=(139855999,1905874)
private def rt823:Nat×Nat:=(142230268,1870098)
private def rt824:Nat×Nat:=(156344382,1691649)
private def rt825:Nat×Nat:=(237102148,1068188)
private def rt826:Nat×Nat:=(135097694,1977574)
private def rt827:Nat×Nat:=(139083097,1917520)
private def rt828:Nat×Nat:=(112935626,2389036)
private def rt829:Nat×Nat:=(137041308,1948287)
private def rt830:Nat×Nat:=(140412790,1897484)
private def rt831:Nat×Nat:=(118171312,2278051)
private def rt832:Nat×Nat:=(245698327,1019614)
private def rt833:Nat×Nat:=(150148964,1762443)
private def rt834:Nat×Nat:=(128189566,2085580)
private def rt835:Nat×Nat:=(79797072,3436299)
private def rt836:Nat×Nat:=(130856422,2041482)
private def rt837:Nat×Nat:=(195109771,1326077)
private def rt838:Nat×Nat:=(149258020,1772624)
private def rt839:Nat×Nat:=(111017764,2434793)
private def rt840:Nat×Nat:=(147576989,1791832)
private def rt841:Nat×Nat:=(146708492,1802619)
private def rt842:Nat×Nat:=(138372567,1928227)
private def rt843:Nat×Nat:=(135140962,1976922)
private def rt844:Nat×Nat:=(139112698,1917074)
private def rt845:Nat×Nat:=(127311552,2102448)
private def rt846:Nat×Nat:=(130636311,2044799)
private def rt847:Nat×Nat:=(136494362,1956528)
private def rt848:Nat×Nat:=(134391473,1988215)
private def rt849:Nat×Nat:=(139063397,1917817)
private def rt850:Nat×Nat:=(163776082,1606729)
private def rt851:Nat×Nat:=(101157122,2684361)
private def rt852:Nat×Nat:=(99096095,2744144)
private def rt853:Nat×Nat:=(131754871,2027944)
private def rt854:Nat×Nat:=(137259607,1944997)
private def rt855:Nat×Nat:=(131686543,2028974)
private def rt856:Nat×Nat:=(137212862,1945702)
private def rt857:Nat×Nat:=(109806164,2463699)
private def rt858:Nat×Nat:=(135880427,1965779)
private def rt859:Nat×Nat:=(140082042,1902468)
private def rt860:Nat×Nat:=(132099526,2022751)
private def rt861:Nat×Nat:=(137495397,1941444)
private def rt862:Nat×Nat:=(127270801,2103231)
private def rt863:Nat×Nat:=(118476317,2272191)
private def rt864:Nat×Nat:=(134111415,1992435)
private def rt865:Nat×Nat:=(138871800,1920704)
private def rt866:Nat×Nat:=(115561720,2328187)
private def rt867:Nat×Nat:=(143716235,1847707)
private def rt868:Nat×Nat:=(144067218,1842418)
private def rt869:Nat×Nat:=(191268054,1357916)
private def rt870:Nat×Nat:=(204002191,1255223)
private def rt871:Nat×Nat:=(143266239,1854488)
private def rt872:Nat×Nat:=(143759360,1847057)
private def rt873:Nat×Nat:=(122926281,2186698)
private def rt874:Nat×Nat:=(143359716,1853079)
private def rt875:Nat×Nat:=(143823311,1846093)
private def rt876:Nat×Nat:=(211499237,1212860)
private def rt877:Nat×Nat:=(124496174,2156537)
private def rt878:Nat×Nat:=(125368377,2139781)
private def rt879:Nat×Nat:=(118330913,2274985)
private def rt880:Nat×Nat:=(157753773,1675544)
private def rt881:Nat×Nat:=(203215002,1259671)
private def rt882:Nat×Nat:=(121169591,2220448)
private def rt883:Nat×Nat:=(142927901,1859586)
private def rt884:Nat×Nat:=(143527891,1850545)
private def rt885:Nat×Nat:=(121234011,2219210)
private def rt886:Nat×Nat:=(143173640,1855883)
private def rt887:Nat×Nat:=(143696010,1848012)
private def rt888:Nat×Nat:=(121787345,2208580)
private def rt889:Nat×Nat:=(145246954,1824642)
private def rt890:Nat×Nat:=(145114435,1826638)
private def rt891:Nat×Nat:=(126455845,2118888)
private def rt892:Nat×Nat:=(142881283,1860288)
private def rt893:Nat×Nat:=(143495998,1851025)
private def rt894:Nat×Nat:=(121129041,2221227)
private def rt895:Nat×Nat:=(132779737,2012501)
private def rt896:Nat×Nat:=(137497303,1941416)
private def rt897:Nat×Nat:=(132485945,2016928)
private def rt898:Nat×Nat:=(137296310,1944444)
private def rt899:Nat×Nat:=(169876883,1537016)
private def rt900:Nat×Nat:=(194887617,1327918)
private def rt901:Nat×Nat:=(133640465,1999532)
private def rt902:Nat×Nat:=(138086156,1932543)
private def rt903:Nat×Nat:=(133712340,1998449)
private def rt904:Nat×Nat:=(138135329,1931802)
private def rt905:Nat×Nat:=(133979347,1994425)
private def rt906:Nat×Nat:=(135329487,1974081)
private def rt907:Nat×Nat:=(139241675,1915131)
private def rt908:Nat×Nat:=(133628694,1999709)
private def rt909:Nat×Nat:=(138078103,1932664)
private def rt910:Nat×Nat:=(136026114,1963584)
private def rt911:Nat×Nat:=(139610112,1909579)
private def rt912:Nat×Nat:=(109036151,2482070)
private def rt913:Nat×Nat:=(80655687,3397219)
private def rt914:Nat×Nat:=(100529267,2702572)
private def rt915:Nat×Nat:=(131634165,2029763)
private def rt916:Nat×Nat:=(137177028,1946242)
private def rt917:Nat×Nat:=(132999052,2009197)
private def rt918:Nat×Nat:=(137647343,1939155)
private def rt919:Nat×Nat:=(155551263,1700712)
private def rt920:Nat×Nat:=(134398051,1988116)
private def rt921:Nat×Nat:=(138604447,1924733)
private def rt922:Nat×Nat:=(135010996,1978880)
private def rt923:Nat×Nat:=(139023784,1918414)
private def rt924:Nat×Nat:=(137424429,1942514)
private def rt925:Nat×Nat:=(140674897,1893535)
private def rt926:Nat×Nat:=(115623634,2326997)
private def rt927:Nat×Nat:=(136078559,1962794)
private def rt928:Nat×Nat:=(139754140,1907409)
private def rt929:Nat×Nat:=(152671215,1733622)
private def rt930:Nat×Nat:=(176898667,1477003)
private def rt931:Nat×Nat:=(204156773,1254349)
private def rt932:Nat×Nat:=(125460007,2138020)
private def rt933:Nat×Nat:=(197767665,1304050)
private def rt934:Nat×Nat:=(121672797,2210780)

namespace pk2_21_16_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3915744119334,81395312922,37425280004,0],
vx0,
vx0,
![0,129151117116,0,784691784],
vx0,
![0,0,0,2372631788],
![0,0,52354039190,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![8927508122699,570850154488,75130671595,0],
![0,32441295646,30962751828,0],
![30506618134902,625121034910,0,0],
vx8] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2706974110945,147432709382,25872311360,531601389]
  | some i => match i.val with
    | 1 => vx47
    | 3 => ![767009209252,58285714048,12759172987,270022592]
    | 4 => ![1435012263922,55074262434,19235937719,308694356]
    | 5 => vx2
    | 7 => vx2
    | 9 => ![2199178803484,149676075242,23903555654,662275496]
    | 10 => vx2
    | 12 => ![2192286636484,168576581801,20953113064,664558322]
    | 13 => vx2
    | 15 => ![2342675201479,168198318248,24468594518,620330348]
    | 16 => ![3153358527655,179648224814,30138694798,452860732]
    | 17 => vx2
    | 18 => ![2224462909645,150172364126,21260643008,653900162]
    | 23 => ![2706974110945,171032943176,25872311834,531600859]
    | 24 => ![2701267335955,168299941400,25817768932,532901796]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt3,rt728,rt0,rt729,rt3,rt430,rt570,rt431,rt0,rt1,rt2,rt1,rt0,rt2,rt2,rt0,rt1,rt1,rt3,rt1,rt730,rt2,rt432,rt200,rt162] [rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt213,rt213,rt213,rt82,rt82,rt82,rt213,rt82,rt82,rt82,rt1,rt82,rt82,rt26,rt26,rt200,rt162],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt1,rt2,rt0,rt440,rt5,rt433,rt3,rt434,rt3,rt3,rt1,rt3,rt1,rt1,rt3,rt1,rt5,rt3,rt3,(248843286,1001843),rt731,rt2,rt732,rt441,rt442] [rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt298,rt1,rt298,rt83,rt83,rt83,rt1,rt83,rt83,rt83,rt298,rt83,rt83,rt659,rt733,rt441,rt442],
quote90 11937 55073474271 8038767761 221278160 1157603 221278160 1157603 176075538 1483825 99521492 2731804 [rt2,rt2,rt9,rt0,rt2,rt1,rt1,rt734,rt3,rt0,rt2,rt3,rt3,rt0,rt5,rt3,rt1,rt0,rt0,rt735,rt736,rt2,(171700353,1520084),rt737,rt738] [rt84,rt84,rt84,rt84,rt84,rt84,rt84,rt84,rt1,rt2,rt2,rt85,rt85,rt85,rt1,rt85,rt85,rt85,rt739,rt85,rt85,rt571,(121759120,2209122),rt737,rt738],
quote90 11937 144072471852 4046731102 165559964 1586345 0 0 0 0 0 0 [rt5,rt0,rt0,rt1,rt3,rt65,rt0,rt42,rt12,rt1,rt1,rt3,rt5,rt0,rt180,rt7,rt7,rt5,rt3,rt0,rt181,rt0,rt182,rt67,rt75] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt1,rt5,rt0,rt13,rt13,rt13,rt1,rt13,rt13,rt13,rt3,rt13,rt13,rt26,rt183,rt67,rt75],
quote90 11937 144072471852 4358778813 165559964 1586345 0 0 0 0 0 0 [rt1,rt2,rt1,rt2,rt1,rt65,rt329,rt42,rt3,rt5,rt7,rt2,rt0,rt2,rt0,rt0,rt3,rt1,rt0,rt345,rt181,rt2,rt182,rt67,rt75] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,(252041328,986697),rt2,rt1,rt13,rt13,rt13,rt0,rt13,rt13,rt13,rt0,rt13,rt13,rt26,rt183,rt67,rt75],
quote90 11937 149675242145 3700197565 202572435 1264230 0 0 0 0 0 0 [rt0,rt2,rt1,rt2,rt1,rt1,rt2,(147552761,1792109),rt0,rt2,rt0,rt2,rt0,rt1,rt2,rt0,rt1,rt1,rt1,(230717053,1104267),(116572416,2308769),rt2,(170109363,1534359),(135598966,1970020),(139317885,1913983)] [rt443,rt443,rt443,rt443,rt443,rt443,rt443,rt443,rt2,rt1,rt2,rt444,rt444,rt444,(258602836,963627),rt444,rt444,rt444,(258602836,963627),rt444,rt444,(115141918,2336398),(120630890,2230798),(135598966,1970020),(139317885,1913983)],
quote90 11937 144072471852 4489129784 165559964 1586345 0 0 0 0 0 0 [rt7,rt2,rt3,rt1,rt1,rt65,rt1,rt42,rt5,rt7,rt1,rt12,rt0,rt5,rt0,rt5,rt1,rt3,rt0,rt0,rt181,rt2,rt182,rt67,rt75] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt3,rt1,rt0,rt13,rt13,rt13,rt5,rt13,rt13,rt13,rt0,rt13,rt13,rt26,rt183,rt67,rt75],
quote90 11937 168575788629 2744696090 177568679 1471450 0 0 0 0 0 0 [rt3,rt2,rt1,rt1,rt3,rt1,rt1,rt740,rt0,rt1,rt1,rt0,rt0,rt0,rt1,rt0,rt0,rt2,rt3,(244614402,1025739),rt741,rt2,(170031422,1535250),rt742,rt743] [rt86,rt86,rt86,rt86,rt86,rt86,rt86,rt86,rt2,rt2,rt1,rt87,rt87,rt87,(258311365,964652),rt87,rt87,rt87,(258311365,964652),rt87,rt87,(118762286,2266697),(120575619,2231860),rt742,rt743],
quote90 11937 144072471852 4612065928 165559964 1586345 0 0 0 0 0 0 [rt0,rt2,rt0,rt3,rt1,rt65,rt5,rt42,rt18,rt5,rt12,rt5,rt3,rt7,rt5,rt18,rt5,rt5,rt0,rt345,rt181,rt0,rt182,rt67,rt75] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt7,rt5,rt12,rt13,rt13,rt13,rt5,rt13,rt13,rt13,rt12,rt13,rt13,rt26,rt183,rt67,rt75],
quote90 11937 168197481248 2667008771 207360900 1236244 0 0 0 0 0 0 [rt12,rt3,rt7,rt3,rt1,rt0,rt0,(151040655,1752254),rt0,rt3,rt3,rt1,rt5,rt0,rt3,rt3,rt7,rt3,rt18,rt1,(119307977,2256214),rt2,(171732113,1519821),(136026153,1963583),(139610138,1909579)] [rt445,rt445,rt445,rt445,rt445,rt445,rt445,rt445,rt3,rt0,rt0,rt446,rt446,rt446,rt1,rt446,rt446,rt446,rt0,rt446,rt446,(121008600,2223541),(121781643,2208689),(136026153,1963583),(139610138,1909579)],
quote90 0 179647429990 0 250671290 991514 0 0 0 0 0 0 [rt1,rt2,rt5,rt2,rt1,rt1,rt1,rt330,rt1,rt1,rt2,rt1,rt1,rt0,rt5,rt1,rt0,rt1,rt0,rt2,rt744,rt2,rt745,rt447,rt448] [rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt1,rt2,rt1,rt88,rt88,rt88,rt1,rt88,rt88,rt88,rt1,rt88,rt88,rt660,rt746,rt447,rt448],
quote90 11937 144072471852 4425910406 165559964 1586345 0 0 0 0 0 0 [rt1,rt3,rt3,rt3,rt3,rt65,rt3,rt42,rt5,rt3,rt5,rt0,rt3,rt1,rt0,rt0,rt0,rt0,rt0,rt1,rt181,rt0,rt182,rt67,rt75] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt3,rt0,rt3,rt13,rt13,rt13,rt0,rt13,rt13,rt13,rt3,rt13,rt13,rt26,rt183,rt67,rt75],
quote90 11937 150171569602 4187955988 180174870 1449851 0 0 0 0 0 0 [rt0,rt1,rt0,rt2,rt2,rt1,(265757992,938470),rt747,rt1,rt0,rt1,rt9,rt3,rt0,rt2,rt2,rt0,rt3,rt0,(231081997,1102205),rt748,rt2,(170395293,1531092),rt749,rt750] [rt89,rt89,rt89,rt89,rt89,rt89,rt89,rt89,rt1,(259672120,959867),rt2,rt90,rt90,rt90,rt1,rt90,rt90,rt90,rt2,rt90,rt90,(115304724,2333124),(120833654,2226902),rt749,rt750],
quote90 0 171032084690 0 219256805 1169025 0 0 0 0 0 0 [rt1,rt2,rt1,rt2,rt2,rt2,rt2,rt139,rt0,rt0,rt1,rt0,rt0,rt3,rt0,rt1,rt0,rt0,rt1,(246420488,1015533),rt542,rt2,rt449,rt215,rt216] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt2,rt2,rt1,rt36,rt36,rt36,rt2,rt36,rt36,rt36,rt1,rt36,rt36,rt543,rt450,rt215,rt216],
quote90 0 168299119955 0 218794581 1171637 0 0 0 0 0 0 [rt2,rt2,rt1,rt2,rt2,(260785483,955953),rt1,rt331,rt1,rt3,rt3,rt5,rt1,rt0,rt3,rt2,rt3,rt0,rt0,(244410971,1026888),rt751,rt2,rt752,rt451,rt452] [rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt2,rt2,rt1,rt91,rt91,rt91,rt2,rt91,rt91,rt91,(279836394,888971),rt91,rt91,(121040761,2222923),rt753,rt451,rt452],
quote90 11937 147431854901 2908087761 202924386 1261313 0 0 0 0 0 0 [rt2,rt2,rt2,rt2,rt2,rt1,rt2,rt139,rt0,rt3,rt2,rt0,rt0,rt0,rt1,rt1,rt3,rt3,rt0,rt754,rt7,rt2,rt449,rt215,rt216] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt0,rt2,rt2,rt36,rt36,rt36,rt0,rt36,rt36,rt36,rt1,rt36,rt36,(114272704,2357136),rt450,rt215,rt216]]
private theorem success : checkAll pk2_21_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨35638596684171352,54109592395108688,49465588354912192,61694259380048112,44298260396574592,58018946535148848,56225943065213032,63704304517985888⟩,⟨35638595733942432,50711411530766192,45040950070046200,56649913679811688,41437477684212456,53914505375883664,49974968099716032,58988143604328952⟩,⟨19831983286043516,39544421446515752,41722470889854752,49051082929131344,36964716594517944,46101153771065024,45145456781126464,51505460112628704⟩,⟨19831977635852180,37504005530591320,41507451922785208,48292501646804360,33354211132908560,45155446728915304,45145451130935128,50847138328123984⟩,⟨16780140583560466,35256089897472028,39536948242008144,46322759700855168,30556112511436696,42797344335648128,43610599309645352,49206240197000248⟩,⟨16780134949980674,35028342578934944,34985581076738824,44109420106598752,28990655522416420,41940377970457416,40316274130095984,47490928654269200⟩,⟨14057290800682734,31632369754801080,34985575143195104,42411480003821000,28051378775608412,38922901775431968,39906214884755560,45867709999474032⟩,⟨14057289243807518,31632368197925864,32369538043505844,41064089665818296,26885203220822724,38315355883504184,37919790416675984,44671647602195616⟩,⟨8178846419486614,29734801319046168,29753495825096804,39497119589062776,21837528049773640,36627249981365504,35103325785964656,42854078199750432⟩,⟨8178845277515598,27305960188392384,29753494683125788,38399245346926584,21837526907802624,34960801297806664,35103324643993640,41980752842141584⟩,⟨8178845148679358,27305960059556144,29753494554289548,38399245218090344,21837526778966384,34960801168970424,35103324515157400,41980752713305344⟩,⟨7171164523347646,24937834974821756,29753488458520860,37328812849660600,21804084121545740,33336008720153616,35103318419388712,41129255507289768⟩,⟨7171162979931626,24937833431405736,25989766259242640,31728837214161928,20720162607892824,32713920232638936,32375888080621860,39492103116221696⟩,⟨4725776174686616,17515588295230422,10272983364024804,24693005837118240,15300562295485096,23747578270616552,24013088252702192,29718314766107820⟩,⟨6486331408,6644778302085301,8086494839066671,14731266654820562,9639757851885476,16357386096316486,17726246204620738,24443874449051752⟩]
private theorem credit : claim92 pk2_21_16_0_0 mn introIndices startCap (flat92 64900348681669528) qs92 = true := by decide +kernel
private theorem amount : price pk2_21_16_0_0 lg 64900348681669528 ≤ 116916869535216251 := by decide +kernel
theorem cert : Cert pk2_21_16_0_0 vx1 116916869535216251 := approve _ lg mn tickets _ success 64900348681669528 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_21_16_0_0 116916869535216251 ≤ 120854024878974262 := by decide +kernel
end pk2_21_16_0_0_v
namespace pk2_21_17_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3915744119334,98190238883,37425280004,0],
vx0,
![0,112356191155,0,0],
vx48,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,52354039190,2372631788],
![0,570850154488,0,0],
![8927508122699,0,75130671595,0],
![0,32441295646,30962751827,0],
![30506618134902,625121034910,0,0],
vx8] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2706974110945,147432709382,25872311360,531601389]
  | some i => match i.val with
    | 1 => vx47
    | 3 => ![767009209252,58285714048,12759172987,270022592]
    | 4 => ![1435012263922,55074262434,19235937777,308694356]
    | 5 => vx2
    | 7 => vx2
    | 9 => ![2213592196309,144073313690,22299536792,657501020]
    | 10 => vx2
    | 12 => ![2192286636484,161099264552,20953113064,664558322]
    | 13 => vx2
    | 15 => ![2342686319484,166858611710,23805139329,620327184]
    | 16 => ![3153358527655,179648224814,30138694798,452860732]
    | 17 => vx2
    | 18 => ![2224462909645,150172364126,21260643008,653900162]
    | 23 => ![2706974110945,171032943176,25872311834,531600859]
    | 24 => ![2701267335955,168299941400,25817768932,532901796]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt5,rt3,rt0,rt5,rt453,rt430,rt570,rt431,rt0,rt1,rt5,rt9,rt0,rt2,rt2,rt0,rt0,rt1,rt0,rt1,rt730,rt2,rt432,rt200,rt162] [rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt0,rt213,rt213,rt82,rt82,rt82,rt1,rt82,rt82,rt82,rt213,rt82,rt82,rt26,rt26,rt200,rt162],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt5,(257727323,966705),rt1,rt440,rt3,rt433,rt3,rt434,rt1,rt1,rt0,rt1,rt0,rt1,rt0,rt1,rt1,rt0,rt1,(248843286,1001843),rt731,rt1,rt732,rt441,rt442] [rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt298,rt298,rt298,rt83,rt83,rt83,rt1,rt83,rt83,rt83,rt298,rt83,rt83,rt659,rt733,rt441,rt442],
quote90 11937 55073474271 8038767761 221278160 1157603 221278160 1157603 176075538 1483825 99521492 2731804 [rt1,rt2,rt9,rt2,rt1,(226826829,1126250),rt0,rt734,rt3,rt1,rt2,rt3,rt5,rt3,rt0,rt1,rt0,rt0,rt0,rt735,rt736,rt1,(171700353,1520084),rt737,rt738] [rt84,rt84,rt84,rt84,rt84,rt84,rt84,rt84,rt739,rt2,rt2,rt85,rt85,rt85,rt2,rt85,rt85,rt85,rt0,rt85,rt85,rt571,(121759120,2209122),rt737,rt738],
quote90 11937 144072471852 4046731102 165559964 1586345 0 0 0 0 0 0 [rt7,rt1,rt0,rt0,rt1,rt3,rt3,rt42,rt12,rt3,rt1,rt0,rt12,rt0,rt7,rt5,rt7,rt12,rt7,rt0,rt181,rt3,rt182,rt67,rt75] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt3,rt5,rt13,rt13,rt13,rt0,rt13,rt13,rt13,rt1,rt13,rt13,rt26,rt183,rt67,rt75],
quote90 11937 144072471852 4358778813 165559964 1586345 0 0 0 0 0 0 [rt5,(315098077,764993),rt3,(296001220,832137),rt2,rt65,rt329,rt42,rt1,rt0,rt3,rt2,rt1,rt1,rt0,rt2,rt5,rt3,rt0,rt345,rt181,rt2,rt182,rt67,rt75] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt2,rt1,rt2,rt13,rt13,rt13,rt0,rt13,rt13,rt13,rt2,rt13,rt13,rt26,rt183,rt67,rt75],
quote90 11937 144072471852 3904513193 188979054 1376886 0 0 0 0 0 0 [rt0,rt2,rt1,rt2,rt2,rt1,rt2,(137651410,1939093),rt0,rt2,rt5,rt2,rt5,rt2,rt2,rt0,rt2,rt0,rt2,rt345,(116847190,2303490),rt1,(170272360,1532497),(135641875,1969374),(139347240,1913540)] [rt140,rt140,rt140,rt140,rt140,rt140,rt140,rt140,rt1,(259212393,961484),rt1,rt141,rt141,rt141,rt2,rt141,rt141,rt141,rt2,rt141,rt141,rt26,(120746478,2228577),(135641875,1969374),(139347240,1913540)],
quote90 11937 144072471852 4489129784 165559964 1586345 0 0 0 0 0 0 [rt12,rt0,rt5,rt3,rt0,rt65,rt1,rt42,rt2,rt12,rt3,rt7,rt3,rt1,rt3,rt5,rt1,rt3,rt1,rt3,rt181,rt0,rt182,rt67,rt75] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt1,rt0,rt1,rt13,rt13,rt13,rt3,rt13,rt13,rt13,rt3,rt13,rt13,rt26,rt183,rt67,rt75],
quote90 11937 161098472902 3028862655 177568679 1471450 0 0 0 0 0 0 [rt0,rt2,rt1,rt2,rt0,(211647539,1212022),rt2,rt740,rt5,rt0,(300919511,814844),rt1,rt0,rt2,rt3,rt0,rt0,rt1,rt1,rt1,rt741,(275285412,904972),(170031422,1535250),rt742,rt743] [rt86,rt86,rt86,rt86,rt86,rt86,rt86,rt86,rt2,rt2,rt2,rt87,rt87,rt87,rt2,rt87,rt87,rt87,rt1,rt87,rt87,(118762286,2266697),(120575619,2231860),rt742,rt743],
quote90 11937 144072471852 4612065928 165559964 1586345 0 0 0 0 0 0 [rt0,rt1,rt0,rt0,rt2,rt3,rt0,rt42,rt5,rt3,rt7,rt12,rt0,rt12,rt1,rt3,rt5,rt0,rt1,rt1,rt181,rt1,rt182,rt67,rt75] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt7,rt3,rt5,rt13,rt13,rt13,rt7,rt13,rt13,rt13,rt7,rt13,rt13,rt26,rt183,rt67,rt75],
quote90 11937 166857729239 2718638004 201738398 1271142 0 0 0 0 0 0 [rt7,rt3,rt12,rt0,rt0,rt1,rt1,rt3,rt0,rt0,rt3,rt1,rt12,rt0,rt5,rt0,rt5,rt5,rt7,rt3,(119308186,2256210),(278039077,895290),(171732237,1519820),(136026186,1963583),(139610161,1909578)] [rt454,rt454,rt454,rt454,rt454,rt454,rt454,rt454,rt0,rt0,rt0,rt455,rt455,rt455,rt1,rt455,rt455,rt455,rt3,rt455,rt455,(120584667,2231686),(121781731,2208688),(136026186,1963583),(139610161,1909578)],
quote90 0 179647429990 0 250671290 991514 0 0 0 0 0 0 [rt9,rt2,rt3,rt1,rt2,rt1,rt2,rt330,rt0,rt0,rt2,rt0,rt3,rt3,rt1,rt2,rt2,rt0,rt3,rt2,rt744,rt2,rt745,rt447,rt448] [rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt2,rt2,rt1,rt88,rt88,rt88,rt1,rt88,rt88,rt88,rt2,rt88,rt88,rt660,rt746,rt447,rt448],
quote90 11937 144072471852 4425910406 165559964 1586345 0 0 0 0 0 0 [rt3,rt3,rt2,rt3,rt3,rt65,rt0,rt42,rt18,rt3,rt5,rt0,rt1,rt1,rt1,rt7,rt5,rt0,rt3,rt345,rt181,rt3,rt182,rt67,rt75] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt5,rt3,rt0,rt13,rt13,rt13,rt0,rt13,rt13,rt13,rt0,rt13,rt13,rt26,rt183,rt67,rt75],
quote90 11937 150171569602 4187955988 180174870 1449851 0 0 0 0 0 0 [rt0,rt9,rt1,rt0,rt2,(214753908,1194469),rt2,rt747,rt9,rt1,rt1,rt9,rt0,rt2,rt1,rt2,rt0,rt0,rt1,(231081997,1102205),rt748,rt2,(170395293,1531092),rt749,rt750] [rt89,rt89,rt89,rt89,rt89,rt89,rt89,rt89,rt2,rt2,(259672120,959867),rt90,rt90,rt90,rt1,rt90,rt90,rt90,rt1,rt90,rt90,(115304724,2333124),(120833654,2226902),rt749,rt750],
quote90 0 171032084690 0 219256805 1169025 0 0 0 0 0 0 [rt9,rt2,rt1,rt2,rt9,rt2,rt1,rt139,rt3,rt0,rt2,rt0,rt0,rt0,rt1,rt9,rt1,rt0,rt0,(246420488,1015533),rt542,rt2,rt449,rt215,rt216] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt755,rt1,rt2,rt36,rt36,rt36,rt1,rt36,rt36,rt36,rt1,rt36,rt36,rt543,rt450,rt215,rt216],
quote90 0 168299119955 0 218794581 1171637 0 0 0 0 0 0 [rt2,rt2,rt2,rt1,rt2,rt2,rt1,rt331,rt2,rt1,rt3,rt1,rt7,rt1,rt5,rt2,rt1,rt3,rt0,(244410971,1026888),rt751,rt1,rt752,rt451,rt452] [rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt1,rt2,rt2,rt91,rt91,rt91,rt2,rt91,rt91,rt91,rt1,rt91,rt91,(121040761,2222923),rt753,rt451,rt452],
quote90 11937 147431854901 2124575134 219256805 1169025 0 0 0 0 0 0 [rt0,rt9,rt1,rt2,rt2,rt2,rt2,rt139,rt0,rt3,rt2,rt0,rt1,rt1,rt3,rt5,rt5,rt3,rt0,rt754,rt542,rt1,rt449,rt215,rt216] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt2,rt755,rt755,rt36,rt36,rt36,rt1,rt36,rt36,rt36,rt2,rt36,rt36,(114272704,2357136),rt450,rt215,rt216]]
private theorem success : checkAll pk2_21_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨33828164091240832,52299159802178160,47655155761981672,59883826787117592,42487827803644072,56208513942218328,54415510472282512,61893871925055368⟩,⟨33828163141011912,48900978937835672,43230517477115680,54839481086881168,39627045091281936,52104072782953144,48164535506785512,57177711011398448⟩,⟨18021550687955624,37733988848427856,39912038291766864,47240650331043456,35154283996430064,44290721172977128,43335024183038576,49695027514540816⟩,⟨18021545037764296,35693572932503440,39697019324697328,46482069048716480,31543778534820680,43345014130827424,43335018532847248,49036705730036096⟩,⟨14969707985472580,33445657299384144,37726515643920264,44512327102767288,28745679913348804,40986911737560248,41800166711557472,47395807598912360⟩,⟨14969707338190916,33217914967145188,33175153464949068,42298992494808992,27180227910626660,40129950358667664,38505846518306224,45680501042479448⟩,⟨12246863188892984,29821942143011336,33175147531405356,40601052392031256,26240951163818664,37112474163642224,38095787272965808,44057282387684280⟩,⟨12246862498741456,29821941452859808,30559111298439780,39253662920752240,25074776475756660,36504929138438120,36109363671609960,42861220857129560⟩,⟨6368419674420557,27924374573980112,27943069080030736,37686692843996720,20027101304707584,34816823236299440,33292899040898624,41043651454684376⟩,⟨6368419000556845,25495533911433632,27943068406167024,36588819069967832,20027100630843872,33150375020847908,33292898367034912,40170326565182832⟩,⟨6368418871720637,25495533782597424,27943068277330816,36588818941131624,20027100502007664,33150374892011700,33292898238198704,40170326436346624⟩,⟨5360738246388922,23127408697863028,27943062181562120,35518386572701876,19993657844587016,31525582443194888,33292892142430008,39318829230331040⟩,⟨5360736702972898,23127407154447004,24179339982283900,29918410937203252,18909736330934096,30903493955680208,30565461803663136,37681676839262968⟩,⟨5360736241749634,10557955763586634,16651898209336234,22882579560159512,13490136018526354,21937151993657808,22202661975743448,27907888489149084⟩,⟨5758594692,6454524134720122,7262050808694322,13716569184819752,8844028317190840,15371403121993390,16106073367290470,22633448172093016⟩]
private theorem credit : claim92 pk2_21_17_0_0 mn introIndices startCap (flat92 63089916088739008) qs92 = true := by decide +kernel
private theorem amount : price pk2_21_17_0_0 lg 63089916088739008 ≤ 115106436942264006 := by decide +kernel
theorem cert : Cert pk2_21_17_0_0 vx1 115106436942264006 := approve _ lg mn tickets _ success 63089916088739008 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_21_17_0_0 115106436942264006 ≤ 118894605098872073 := by decide +kernel
end pk2_21_17_0_0_v
namespace pk2_21_17_16_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3915744119334,86550319592,37425280004,0],
vx0,
![0,123996110446,0,0],
vx48,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,127484681078,0],
vx0,
![5571588893452,499906596727,0,2383102156],
![0,53129334033,13207736454,0],
![32017891965978,504787794447,9160867925,0],
![23136688578751,170588759837,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2706974110946,147432679010,25872311360,531600871]
  | some i => match i.val with
    | 1 => ![339162344147,51041092743,8669966979,546762889]
    | 3 => ![767009209253,58285714048,12759172987,270022592]
    | 4 => ![1435012263923,55074262434,19235937777,308694356]
    | 5 => vx11
    | 7 => vx11
    | 9 => ![2213592190226,144073371149,22299536792,657501020]
    | 10 => vx11
    | 12 => ![2192286636485,164708325341,20953113065,664558322]
    | 13 => vx11
    | 15 => ![2342678463485,172640268407,24280231075,620329444]
    | 16 => ![3153358533278,186607019171,30138695561,452860732]
    | 17 => vx11
    | 18 => ![2224462909646,150172436627,21260643008,653900162]
    | 23 => ![2706974110946,176435885783,25872311835,531600859]
    | 24 => ![2701267335956,168299922575,25817768932,532901796]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1,rt728,rt5,rt729,rt453,rt430,rt3,rt431,rt3,rt2,rt1,rt9,rt0,rt9,rt2,rt1,rt0,rt3,rt1,(243516401,1031943),rt730,rt544,rt545,rt163,rt127] [rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt213,rt213,rt213,rt82,rt82,rt82,rt213,rt82,rt82,rt82,rt213,rt82,rt82,rt26,rt26,rt163,rt127],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt1,rt2,rt3,rt440,rt1,rt433,rt3,rt434,rt5,rt0,rt3,rt1,rt0,rt3,rt5,rt1,rt0,rt1,rt0,(248843286,1001843),rt731,(204313533,1253464),(126195284,2123894),rt756,rt757] [rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt1,rt298,rt298,rt83,rt83,rt83,rt298,rt83,rt83,rt83,rt298,rt83,rt83,rt659,(117475119,2291427),rt756,rt757],
quote90 11937 55073474271 8038767761 221278160 1157603 221278160 1157603 176075538 1483825 99521492 2731804 [rt2,rt2,rt1,rt2,rt1,(226826829,1126250),rt1,rt734,rt0,rt0,rt1,rt3,rt0,rt3,rt1,rt0,rt0,rt5,rt3,rt735,rt736,(216543990,1184354),(133749487,1997889),(130526306,2046457),(136419103,1957662)] [rt84,rt84,rt84,rt84,rt84,rt84,rt84,rt84,rt1,rt1,rt739,rt85,rt85,rt85,rt2,rt85,rt85,rt85,rt2,rt85,rt85,rt571,(124507323,2156323),(130526306,2046457),(136419103,1957662)],
quote90 11937 144072471852 4046731102 165559964 1586345 0 0 0 0 0 0 [rt5,rt5,rt3,rt0,rt1,rt3,rt1,rt42,rt3,rt0,rt3,rt0,rt5,rt1,rt7,rt18,rt7,rt7,rt3,rt0,rt181,rt0,rt661,rt346,rt347] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt1,rt0,rt3,rt13,rt13,rt13,rt0,rt13,rt13,rt13,rt0,rt13,rt13,rt26,rt662,rt346,rt347],
quote90 11937 144072471852 4358778813 165559964 1586345 0 0 0 0 0 0 [rt1,rt2,rt3,rt2,(267617546,931932),rt65,rt329,rt42,rt5,rt3,rt1,rt1,rt0,rt2,rt5,rt0,rt1,rt3,rt0,rt345,rt181,rt1,rt661,rt346,rt347] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt2,rt2,rt1,rt13,rt13,rt13,rt2,rt13,rt13,rt13,rt2,rt13,rt13,rt26,rt662,rt346,rt347],
quote90 11937 144072471852 3904513193 188979054 1376886 0 0 0 0 0 0 [rt3,rt1,rt1,rt0,rt2,(225247784,1135172),rt2,(137651410,1939093),rt0,rt2,rt0,rt2,rt1,rt1,rt1,rt3,rt2,rt0,rt2,rt345,(116847190,2303490),(214232032,1197418),(132321494,2019406),(130150388,2052121),(136161925,1961537)] [rt140,rt140,rt140,rt140,rt140,rt140,rt140,rt140,(259212393,961484),rt1,rt1,rt141,rt141,rt141,rt1,rt141,rt141,rt141,rt2,rt141,rt141,rt26,(123178005,2181862),(130150388,2052121),(136161925,1961537)],
quote90 11937 144072471852 4489129784 165559964 1586345 0 0 0 0 0 0 [rt5,rt1,rt18,rt3,rt1,rt65,rt0,rt42,rt3,rt7,rt0,rt5,rt5,rt0,rt0,rt0,rt5,rt3,rt5,rt3,rt181,rt3,rt661,rt346,rt347] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt5,rt0,rt1,rt13,rt13,rt13,rt3,rt13,rt13,rt13,rt1,rt13,rt13,rt26,rt662,rt346,rt347],
quote90 11937 164707531451 2891704642 177568679 1471450 0 0 0 0 0 0 [rt1,rt2,rt9,rt2,rt0,(211647539,1212022),(261913860,951986),rt740,rt0,rt0,rt2,rt1,rt2,rt0,rt0,rt0,rt3,rt9,rt1,(241770118,1041811),rt741,(213841946,1199622),(132080556,2023037),(130086961,2053077),(136118533,1962191)] [rt86,rt86,rt86,rt86,rt86,rt86,rt86,rt86,rt2,rt1,rt2,rt87,rt87,rt87,(258311365,964652),rt87,rt87,rt87,rt2,rt87,rt87,(118762286,2266697),(122953716,2186171),(130086961,2053077),(136118533,1962191)],
quote90 11937 144072471852 4612065928 165559964 1586345 0 0 0 0 0 0 [rt5,rt0,rt1,rt1,rt0,rt0,rt5,rt42,rt12,rt0,rt7,rt7,rt1,rt7,rt0,rt5,rt18,rt1,rt1,rt1,rt181,rt0,rt661,rt346,rt347] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt7,rt5,rt12,rt13,rt13,rt13,rt5,rt13,rt13,rt13,rt7,rt13,rt13,rt26,rt662,rt346,rt347],
quote90 11937 172639478427 2495830144 202924386 1261313 0 0 0 0 0 0 [rt5,rt3,rt7,rt3,rt0,rt5,rt0,rt3,rt1,rt1,rt0,rt0,rt3,rt1,rt5,rt3,rt7,rt18,rt18,rt0,(119308036,2256212),(216595468,1184063),(133781282,1997410),(130534676,2046331),(136424830,1957576)] [rt456,rt456,rt456,rt456,rt456,rt456,rt456,rt456,rt0,rt0,rt0,rt457,rt457,rt457,rt1,rt457,rt457,rt457,rt3,rt457,rt457,(120888240,2225853),(124536921,2155755),(130534676,2046331),(136424830,1957576)],
quote90 0 186606227920 0 250671290 991514 0 0 0 0 0 0 [rt2,rt2,rt3,rt2,rt1,rt2,rt2,rt330,rt3,rt5,rt1,rt0,rt0,rt0,rt1,rt2,rt0,rt3,rt1,rt2,rt744,(231438197,1100193),(142948969,1859268),(132948061,2009965),(138075909,1932697)] [rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt0,rt1,rt2,rt88,rt88,rt88,rt2,rt88,rt88,rt88,rt1,rt88,rt88,rt660,(133071116,2008111),(132948061,2009965),(138075909,1932697)],
quote90 11937 144072471852 4425910406 165559964 1586345 0 0 0 0 0 0 [rt3,rt0,rt1,rt1,rt3,rt65,rt0,rt42,rt7,rt0,rt7,rt1,rt3,rt5,rt3,rt7,rt3,rt0,rt1,rt1,rt181,rt0,rt661,rt346,rt347] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt1,rt3,rt1,rt13,rt13,rt13,rt3,rt13,rt13,rt13,rt1,rt13,rt13,rt26,rt662,rt346,rt347],
quote90 11937 150171569602 4187955988 180174870 1449851 0 0 0 0 0 0 [rt3,rt2,rt0,rt1,rt1,rt1,rt2,rt747,rt1,rt9,rt3,rt2,rt3,rt1,rt1,rt1,rt5,rt1,rt3,rt1,rt748,(214431063,1196293),(132444427,2017554),(130182750,2051634),(136184065,1961204)] [rt89,rt89,rt89,rt89,rt89,rt89,rt89,rt89,rt1,rt2,rt2,rt90,rt90,rt90,(259672120,959867),rt90,rt90,rt90,rt2,rt90,rt90,(114825107,2343957),(123292443,2179664),(130182750,2051634),(136184065,1961204)],
quote90 0 176435045206 0 219256805 1169025 0 0 0 0 0 0 [rt9,rt1,rt2,rt9,rt9,(261336417,954016),rt1,rt139,rt1,rt3,rt2,rt0,rt3,rt0,rt5,rt9,rt0,rt0,rt0,rt1,rt542,(223265351,1146374),(137900969,1935333),rt758,rt759] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt2,rt2,rt1,rt36,rt36,rt36,rt1,rt36,rt36,rt36,rt2,rt36,rt36,rt543,(128371935,2082076),rt758,rt759],
quote90 0 168299119955 0 218794581 1171637 0 0 0 0 0 0 [rt2,rt1,rt2,rt2,rt0,rt1,rt1,rt331,rt2,rt1,rt1,rt1,rt1,rt3,rt2,rt1,rt0,rt1,rt0,(244410971,1026888),rt751,(223160867,1146965),(137836434,1936305),(131602191,2030245),(137155153,1946571)] [rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt2,rt1,rt2,rt91,rt91,rt91,rt1,rt91,rt91,rt91,rt2,rt91,rt91,(119724918,2248203),(128311860,2083230),(131602191,2030245),(137155153,1946571)],
quote90 11937 147431854901 2124575134 202924386 1261313 0 0 0 0 0 0 [rt1,rt2,rt0,rt1,rt2,rt2,rt1,rt139,rt0,rt0,rt2,rt1,rt5,rt1,rt0,rt0,rt0,rt1,rt3,rt754,rt542,(223265351,1146374),(137900969,1935333),rt758,rt759] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt2,rt1,rt2,rt36,rt36,rt36,rt2,rt36,rt36,rt36,rt2,rt36,rt36,(113992282,2363826),(128371935,2082076),rt758,rt759]]
private theorem success : checkAll pk2_21_17_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨33828162878641472,52299158589578800,47655154549382312,59883825574518232,42487826591044712,56208512729618968,54415509259683152,61893870712456008⟩,⟨33828161928406840,48900977725230600,43230516264510608,54839479874276096,39627043878676864,52104071570348072,48164534294180440,57177709798793376⟩,⟨25920168055378512,36822013062813352,39912036183396592,47240648222673184,35154281888059760,44290719064606856,43335022074668296,49695025406170544⟩,⟨18021544012960344,35693571907699484,39697018299893376,46482068023912536,31543777510016736,43345013106023472,43335017508043296,49036704705232152⟩,⟨14969708112822174,33445657426733740,37726515771269864,44512327230116880,28745680040698404,40986911864909832,41800166838907048,47395807726261952⟩,⟨14969707116197406,33217914745151600,33175153242955556,42298992272815480,27180227688633152,40129950136674144,38505846296312712,45680500820485936⟩,⟨12246864103782888,29821943057901228,33175148446295252,40601053306921160,26240952078708560,37112475078532112,38095788187855704,44057283302574176⟩,⟨12246863413593048,29821942367711388,30559112213291372,39253663835603824,25074777390608252,36504930053289696,36109364586461536,42861221771981144⟩,⟨6368421879967610,27924376779527164,27943071285577800,37686695049543768,20027103510254636,34816825441846492,33292901246445676,41043653660231424⟩,⟨6368421151553406,25495536062430196,27943070557163596,36588821220964384,20027102781840432,33150377171844476,33292900518031472,40170328716179392⟩,⟨6368420939373586,25495535850250376,27943070344983776,36588821008784568,20027102569660612,33150376959664656,33292900305851652,40170328503999576⟩,⟨5360741480286567,23127411931760680,27943065415459776,35518389806599516,19993661078484692,31525585677092536,33292895376327652,39318832464228688⟩,⟨5360734137364763,23127404588838876,24179337416675772,29918408371595112,18909733765325988,30903491390072080,30565459238055008,37681674273654832⟩,⟨5360733676019863,10557953197856896,16651895643606468,22882576994429740,13490133452796598,21937149427928048,22202659410013704,27907885923419316⟩,⟨3325636864,6454521701762294,7262048375736494,13716566751861924,8844025884233012,15371400689035562,16106070934332642,22633445739135188⟩]
private theorem credit : claim92 pk2_21_17_16_0 mn introIndices startCap (flat92 63089914940558944) qs92 = true := by decide +kernel
private theorem amount : price pk2_21_17_16_0 lg 63089914940558944 ≤ 113811380247942333 := by decide +kernel
theorem cert : Cert pk2_21_17_16_0 vx1 113811380247942333 := approve _ lg mn tickets _ success 63089914940558944 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_21_17_16_0 113811380247942333 ≤ 117599548404550400 := by decide +kernel
end pk2_21_17_16_0_v
namespace pk2_21_1_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3915744119334,210546430038,37425280004,0],
vx0,
vx0,
vx48,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,44873703933,0],
![0,637269704183,0,0],
![12218915528760,0,88125449683,2261725821],
![0,23019948069,1781493088,0],
![29799712010230,568122832792,35707971293,0],
vx35] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2706974110946,147432778898,25872311360,531600859]
  | some i => match i.val with
    | 1 => vx47
    | 3 => ![767009209253,58285707578,12759173001,270022592]
    | 4 => ![1435012263923,55074262434,19235937849,308694356]
    | 5 => ![2044025195386,144073347755,19536084092,714398328]
    | 7 => vx49
    | 9 => ![2213592190226,144073347755,22299536792,657501020]
    | 10 => vx49
    | 12 => ![2192286636485,159651316751,20953113065,664558322]
    | 13 => ![2044025195386,144073347755,19536084092,714398328]
    | 15 => ![2342683864485,163883883287,23945085866,620327862]
    | 16 => ![3153358555646,175439613247,30138695517,452860732]
    | 17 => vx49
    | 18 => ![2224462909646,150172436607,21260643018,653900162]
    | 23 => ![2706974110946,168106427179,25872311835,531600859]
    | 24 => ![2701267335956,168012740067,25817768932,532901796]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(237797777,1064257),rt728,rt0,rt3,rt453,rt430,rt570,rt431,rt0,rt3,rt2,rt0,rt0,rt0,rt3,rt3,rt1,rt3,rt1,rt1,rt730,rt2,(196529113,1314314),rt184,rt142] [rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt213,rt213,rt213,rt82,rt82,rt82,rt213,rt82,rt82,rt82,rt213,rt82,rt82,rt164,rt164,rt184,rt142],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt0,(257727323,966705),rt3,rt440,rt1,rt433,rt5,rt434,rt1,rt5,rt5,rt3,rt0,rt5,rt1,rt2,rt0,rt0,rt0,rt1,rt731,(294476265,837498),(201367476,1274216),rt458,rt459] [rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt298,rt1,rt298,rt83,rt83,rt83,rt298,rt83,rt83,rt83,rt0,rt83,rt83,(119107591,2260063),(119362670,2255163),rt458,rt459],
quote90 11937 55073474271 8038767761 221278160 1157603 221278160 1157603 176075538 1483825 99521492 2731804 [rt2,rt9,rt1,rt1,rt2,(226826829,1126250),rt1,rt734,rt1,rt1,rt1,rt1,rt1,rt0,rt3,rt3,rt3,rt0,rt1,rt735,rt736,(304708121,801524),(208921679,1227425),(143711822,1847773),(144064198,1842464)] [rt84,rt84,rt84,rt84,rt84,rt84,rt84,rt84,rt0,rt739,rt2,rt85,rt85,rt85,rt2,rt85,rt85,rt85,rt2,rt85,rt85,(123246099,2180554),(123840503,2169134),(143711822,1847773),(144064198,1842464)],
quote90 11937 144072471852 4046731102 165559964 1586345 0 0 0 0 0 0 [rt18,rt0,rt0,rt3,rt0,rt0,rt0,rt42,rt3,rt0,rt5,rt3,rt7,rt1,rt18,rt7,rt3,rt5,rt12,rt1,rt181,rt0,(205576115,1246329),rt76,rt142] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt1,rt0,rt13,rt13,rt13,rt1,rt13,rt13,rt13,rt0,rt13,rt13,rt164,rt663,rt76,rt142],
quote90 11937 144072471852 4358778813 165559964 1586345 0 0 0 0 0 0 [rt3,rt2,rt1,rt2,rt2,rt65,rt329,rt42,rt5,rt0,rt1,rt2,rt0,rt1,rt0,rt3,rt0,rt3,rt0,rt345,rt181,rt1,rt1,rt76,rt77] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt2,rt2,rt2,rt13,rt13,rt13,rt2,rt13,rt13,rt13,(252041328,986697),rt13,rt13,rt164,rt663,rt76,rt77],
quote90 11937 144072471852 3904513193 188979054 1376886 0 0 0 0 0 0 [rt0,rt2,rt0,rt2,rt1,(225247784,1135172),rt2,(137651410,1939093),rt3,rt2,rt3,rt2,rt5,rt1,rt2,rt1,rt1,rt1,rt1,rt345,(116847190,2303490),rt1,(207493686,1235494),(143335904,1853438),(143807020,1846339)] [rt140,rt140,rt140,rt140,rt140,rt140,rt140,rt140,rt2,rt2,rt1,rt141,rt141,rt141,(259212393,961484),rt141,rt141,rt141,rt1,rt141,rt141,rt164,(122994045,2185397),(143335904,1853438),(143807020,1846339)],
quote90 11937 144072471852 4489129784 165559964 1586345 0 0 0 0 0 0 [rt12,rt0,rt0,rt5,rt3,rt65,rt3,rt42,rt0,rt7,rt0,rt5,rt0,rt3,rt0,rt1,rt0,rt0,rt0,rt5,rt181,rt1,rt1,rt76,rt77] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt1,rt3,rt13,rt13,rt13,rt0,rt13,rt13,rt13,rt0,rt13,rt13,rt164,rt663,rt76,rt77],
quote90 11937 159650447667 3083893146 177568679 1471450 0 0 0 0 0 0 [rt1,rt2,rt2,rt1,rt0,(211647539,1212022),rt1,rt740,rt0,rt3,rt1,rt3,rt1,rt1,rt5,rt0,rt1,rt2,rt0,(238051704,1062822),rt741,rt2,(207252748,1236855),(143272477,1854394),(143763628,1846993)] [rt86,rt86,rt86,rt86,rt86,rt86,rt86,rt86,rt1,rt1,rt1,rt87,rt87,rt87,rt1,rt87,rt87,rt87,rt2,rt87,rt87,(122285876,2199002),(122851226,2188140),(143272477,1854394),(143763628,1846993)],
quote90 11937 144072471852 4612065928 165559964 1586345 0 0 0 0 0 0 [rt1,rt3,rt5,rt1,rt3,rt65,rt3,rt42,rt5,rt1,rt5,rt5,rt1,rt18,rt3,rt3,rt5,rt0,rt5,rt1,rt181,rt0,rt1,rt184,rt142] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt7,rt5,rt3,rt13,rt13,rt13,rt5,rt13,rt13,rt13,rt18,rt13,rt13,rt164,rt663,rt184,rt142],
quote90 11937 163883100502 2833269518 202924386 1261313 0 0 0 0 0 0 [rt0,rt3,rt5,rt0,rt3,rt1,rt5,(147809120,1789180),rt2,rt5,rt0,rt1,rt5,rt1,rt5,rt0,rt7,rt3,rt5,rt0,(119308142,2256210),rt2,(208953537,1227245),(143720208,1847647),(144069936,1842377)] [rt460,rt460,rt460,rt460,rt460,rt460,rt460,rt460,rt3,rt5,rt1,rt461,rt461,rt461,rt0,rt461,rt461,rt461,rt1,rt461,rt461,(123859387,2168771),(123859387,2168771),(143720208,1847647),(144069936,1842377)],
quote90 0 175438739585 0 250671290 991514 0 0 0 0 0 0 [rt1,rt9,rt1,rt2,rt2,rt2,rt1,rt330,rt1,rt0,rt1,rt5,rt0,rt1,rt1,rt2,rt0,rt5,rt0,rt1,rt744,rt2,(218121161,1175442),rt462,rt463] [rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt0,(298955535,821749),rt2,rt88,rt88,rt88,rt2,rt88,rt88,rt88,rt1,rt88,rt88,(128155257,2086239),(129293592,2065032),rt462,rt463],
quote90 11937 144072471852 4425910406 165559964 1586345 0 0 0 0 0 0 [rt0,rt1,rt0,rt1,rt1,rt65,rt3,rt42,rt3,rt1,rt7,rt1,rt3,rt0,rt3,rt7,rt5,rt0,rt3,rt345,rt181,rt0,(205576115,1246329),rt76,rt77] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt3,rt0,rt3,rt13,rt13,rt13,rt0,rt13,rt13,rt13,rt1,rt13,rt13,rt164,rt663,rt76,rt77],
quote90 11937 150171569602 4187955988 180174870 1449851 0 0 0 0 0 0 [rt3,rt2,rt0,(322130902,740266),rt2,rt1,rt2,rt747,rt2,rt9,rt1,rt2,rt0,rt1,rt2,rt1,rt1,rt1,rt5,rt1,rt748,rt1,rt1,(143368266,1852950),(143829160,1846005)] [rt89,rt89,rt89,rt89,rt89,rt89,rt89,rt89,rt2,rt2,rt2,rt90,rt90,rt90,rt1,rt90,rt90,rt90,rt2,rt90,rt90,(118762052,2266702),(123066915,2183997),(143368266,1852950),(143829160,1846005)],
quote90 1463 168105627221 3862650 219256805 1169025 0 0 0 0 0 0 [rt9,rt2,rt1,rt0,rt2,rt1,rt2,rt139,rt3,rt0,rt2,rt3,rt0,rt1,rt1,rt1,rt3,rt0,rt0,(244268698,1027692),rt542,rt2,(213073161,1203966),rt217,rt218] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt2,rt2,rt1,rt36,rt36,rt36,rt0,rt36,rt36,rt36,rt1,rt36,rt36,(125429134,2138613),(126301337,2121857),rt217,rt218],
quote90 0 168011879094 0 170456489 1530393 0 0 0 0 0 0 [rt2,rt1,rt2,rt2,rt2,rt2,rt664,rt331,rt2,rt0,rt5,rt3,rt0,rt0,rt3,rt1,rt3,rt0,rt1,rt1,rt751,rt1,(213008627,1204331),rt464,rt465] [rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt1,rt1,rt2,rt91,rt91,rt91,rt2,rt91,rt91,rt91,rt2,rt91,rt91,(125394282,2139283),(126263083,2122591),rt464,rt465],
quote90 11937 147431854901 2124575134 202924386 1261313 0 0 0 0 0 0 [rt0,rt9,rt1,rt2,rt2,rt2,rt2,rt139,rt0,rt3,rt2,rt1,rt3,rt1,rt1,rt1,rt2,rt0,rt1,rt754,rt542,rt2,(213073161,1203966),rt217,rt218] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt2,rt1,rt755,rt36,rt36,rt36,rt1,rt36,rt36,rt36,rt2,rt36,rt36,(117743549,2286269),(126301337,2121857),rt217,rt218]]
private theorem success : checkAll pk2_21_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨33828185785459068,52299181496396384,47655177456199904,59883848481335832,42487849497862304,56208535636436552,54415532166500752,61893893619273600⟩,⟨33828184830529836,48901000627353592,43230539166633600,54839502776399088,39627066780799856,52104094472471056,48164557196303440,57177732700916368⟩,⟨25920190917692276,36822035925127200,39912059045710432,47240671084987024,35154304750373592,44290741926920680,43335044936982128,49695048268484368⟩,⟨18021563625940860,35693591520680000,39697037912873888,46482087636893056,31543797122997240,43345032719003984,43335037121023808,49036724318212656⟩,⟨14969723844081844,33445673157993408,37726531502529528,44512342961376552,28745695771958068,40986927596169512,41800182570166736,47395823457521624⟩,⟨14969722996710788,33217930625665060,33175169123468940,42299008153328864,27180243569146532,40129966017187536,38505862176826096,45680516700999320⟩,⟨12246876154022970,29821955108141328,33175160496535348,40601065357161248,26240964128948656,37112487128772216,38095800238095800,44057295352814272⟩,⟨12246875463833138,29821954417951496,30559124263531468,39253675885843928,25074789440848348,36504942103529808,36109376636701648,42861233822221248⟩,⟨6368430005564921,27924384905124476,27943079411175100,37686703175141088,20027111635851948,34816833567443804,33292909372042988,41043661785828736⟩,⟨6368429795069941,25495544705946728,27943079200680120,36588829864480928,20027111425356968,33150385815361004,33292909161548008,40170337359695928⟩,⟨6368429571766349,25495544482643136,27943078977376528,36588829641177336,20027111202053376,33150385592057412,33292908938244416,40170337136392336⟩,⟨5360746183483370,23127416634957476,27943070118656568,35518394509796324,19993665781681464,31525590380289336,33292900079524456,39318837167425488⟩,⟨5360738838565898,23127409290040004,24179342117876900,29918413072796252,18909738466527096,30903496091273208,30565463939256136,37681678974855968⟩,⟨5360738377220998,10557957899058020,16651900344807598,22882581695630864,13490138153997718,21937154129129172,22202664111214812,27907890624620448⟩,⟨8197056064,6454526573181494,7262053247155694,13716571623281124,8844030755652212,15371405560454762,16106075805751842,22633450610554388⟩]
private theorem credit : claim92 pk2_21_1_0_0 mn introIndices startCap (flat92 63089937782957248) qs92 = true := by decide +kernel
private theorem amount : price pk2_21_1_0_0 lg 63089937782957248 ≤ 117357896984372507 := by decide +kernel
theorem cert : Cert pk2_21_1_0_0 vx1 117357896984372507 := approve _ lg mn tickets _ success 63089937782957248 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_21_1_0_0 117357896984372507 ≤ 121146065140980574 := by decide +kernel
end pk2_21_1_0_0_v
namespace pk2_21_20_0_0_v
private def lg : Ledger := ⟨vx1,vx6,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3817216597511,227275514166,43702682424,0],
vx0,
vx0,
![0,0,0,906287514],
vx0,
![0,566468128941,0,0],
vx0,
![0,0,0,2199833982],
vx0,
vx0,
vx0,
![0,0,55837779995,0],
![0,0,65929055426,0],
![9280402061029,0,0,0],
![0,22852869302,1775063696,0],
![30506618134902,466463579821,29187688132,0],
![22856032845581,155898822852,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2079830228298,135226608199,23811651166,580764270]
  | some i => match i.val with
    | 1 => ![339162325373,51041099859,8669967031,546762984]
    | 3 => vx50
    | 4 => ![919459802656,68098779639,16604819573,203293267]
    | 5 => vx36
    | 7 => ![1706379934428,131726375622,19536080128,714398328]
    | 9 => ![1812563249999,132296495457,24508521650,671536524]
    | 10 => vx36
    | 12 => ![1824266755476,149746156233,20885748050,666892902]
    | 13 => vx36
    | 15 => ![1904734250178,153641823345,23914570122,637254584]
    | 16 => ![2601166646629,167707505115,29780347102,467242694]
    | 17 => vx36
    | 18 => ![1809221468208,139617829083,20713496720,672862692]
    | 23 => ![2079830228298,155654554143,23811651166,580764076]
    | 24 => ![2079830228298,155654554143,23811651168,580764076]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1,rt0,rt1,rt0,rt3,rt546,rt572,rt547,rt5,rt1,rt0,rt1,rt1,rt2,rt1,rt1,rt3,rt0,rt2,(249215420,999740),rt760,rt1,rt432,rt200,rt162] [rt44,rt44,rt44,rt44,rt44,rt44,rt44,rt44,rt276,rt0,rt1,rt92,rt92,rt92,rt276,rt92,rt92,rt92,rt1,rt92,rt92,rt26,rt26,rt200,rt162],
quote90 11937 59410463919 8080643165 246693760 1013989 200652611 1280141 152603536 1734395 117195308 2296802 [rt0,rt2,rt3,rt665,rt5,rt548,(198793368,1295549),rt549,rt2,rt0,rt5,rt0,rt5,rt1,rt0,rt1,rt0,rt3,rt0,rt2,rt761,rt1,(163824895,1606171),(133944585,1994949),(138186066,1931037)] [rt45,rt45,rt45,rt45,rt45,rt45,rt45,rt45,rt0,rt0,rt0,rt93,rt93,rt93,rt3,rt93,rt93,rt93,rt2,rt93,rt93,(115893204,2321818),(116174339,2316417),(133944585,1994949),(138186066,1931037)],
quote90 11937 68097995710 7757574009 251588122 988290 251588122 988290 189971020 1368665 146945252 1799051 [rt2,rt0,rt2,rt1,rt2,(194598089,1330318),(240815165,1047207),(118921040,2263647),rt1,rt0,rt0,rt0,rt0,rt3,rt0,rt1,rt0,rt0,rt3,rt2,(102698727,2639644),rt2,(165870159,1582800),(134482999,1986836),(138554413,1925487)] [rt219,rt219,rt219,rt219,rt219,rt219,rt219,rt219,rt3,rt1,rt5,rt220,rt220,rt220,rt5,rt220,rt220,rt220,(272906000,913338),rt220,rt220,(117624713,2288553),(117624713,2288553),(134482999,1986836),(138554413,1925487)],
quote90 11937 131725413271 4485184059 165559930 1586345 0 0 0 0 0 0 [rt18,rt1,rt5,rt3,rt0,rt165,rt0,rt78,rt7,rt3,rt1,rt0,rt12,rt0,rt12,rt12,rt7,rt5,rt5,rt5,rt185,rt5,rt762,rt348,rt349] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt1,rt5,rt14,rt14,rt14,rt3,rt14,rt14,rt14,rt1,rt14,rt14,rt26,rt666,rt348,rt349],
quote90 11937 131725413271 4771327800 165559930 1586345 0 0 0 0 0 0 [rt0,(315098014,764993),rt0,(296001161,832137),rt1,rt165,rt667,rt78,rt1,rt1,rt0,rt1,rt0,rt2,rt3,rt1,rt3,rt0,rt3,rt1,rt185,rt2,rt762,rt348,rt349] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt2,rt1,rt1,rt14,rt14,rt14,rt2,rt14,rt14,rt14,rt1,rt14,rt14,rt26,rt666,rt348,rt349],
quote90 11937 132295694275 4333975687 207699265 1234332 0 0 0 0 0 0 [rt3,rt2,rt3,rt9,rt2,rt573,rt2,rt574,rt1,rt2,rt1,rt2,rt2,rt2,rt2,rt0,rt2,rt3,rt9,(291879916,846627),rt763,rt1,(168613808,1551449),(135205262,1975953),(139048538,1918041)] [rt48,rt48,rt48,rt48,rt48,rt48,rt48,rt48,rt0,rt2,rt2,rt94,rt94,rt94,rt1,rt94,rt94,rt94,rt2,rt94,rt94,(113192049,2382918),(119570336,2251173),(135205262,1975953),(139048538,1918041)],
quote90 11937 131725413271 4890857965 165559930 1586345 0 0 0 0 0 0 [rt5,rt3,rt18,rt1,rt0,rt165,rt1,rt78,rt1,rt7,rt3,rt5,rt0,rt3,rt3,rt1,rt3,rt1,rt3,rt2,rt185,rt5,rt3,rt348,rt349] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt3,rt7,rt18,rt14,rt14,rt14,rt7,rt14,rt14,rt14,rt7,rt14,rt14,rt26,rt666,rt348,rt349],
quote90 11937 149745265671 3460327904 176997794 1476181 0 0 0 0 0 0 [rt1,rt1,rt9,rt1,rt0,rt1,rt1,rt764,rt0,rt3,rt1,rt3,rt9,rt3,rt1,rt0,rt0,rt2,rt3,rt2,rt765,rt0,(168746158,1549937),(135240103,1975428),(139072374,1917682)] [rt95,rt95,rt95,rt95,rt95,rt95,rt95,rt95,rt2,rt1,rt2,rt96,rt96,rt96,rt1,rt96,rt96,rt96,rt1,rt96,rt96,(119076766,2260656),(119664191,2249370),(135240103,1975428),(139072374,1917682)],
quote90 11937 131725413271 5003588829 165559930 1586345 0 0 0 0 0 0 [rt3,rt1,rt3,rt1,rt1,rt3,rt1,rt78,rt5,rt3,rt3,rt3,rt0,rt7,rt5,rt7,rt7,rt3,rt0,rt0,rt185,rt1,rt762,rt348,rt349] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt3,rt5,rt0,rt14,rt14,rt14,rt3,rt14,rt14,rt14,rt0,rt14,rt14,rt26,rt666,rt348,rt349],
quote90 11937 153641030477 3227962134 202665778 1263456 0 0 0 0 0 0 [rt7,rt3,rt7,rt1,rt3,rt0,rt0,rt5,rt0,rt1,rt1,rt1,rt7,rt5,rt5,rt5,rt3,rt5,rt7,rt1,(109080959,2481001),rt2,(169656136,1539538),(135479654,1971818),(139236259,1915213)] [rt466,rt466,rt466,rt466,rt466,rt466,rt466,rt466,rt3,rt3,rt1,rt467,rt467,rt467,rt0,rt467,rt467,rt467,rt3,rt467,rt467,(120309490,2236972),(120309490,2236972),(135479654,1971818),(139236259,1915213)],
quote90 0 167706623997 0 250671290 991514 0 0 0 0 0 0 [rt2,rt2,rt1,rt2,rt2,(300811525,815224),rt2,rt766,rt2,rt5,rt3,rt3,rt0,rt0,rt5,rt2,rt0,rt0,rt0,rt2,(122357465,2197627),rt2,(177531836,1471756),(137552925,1940577),(140654655,1893840)] [rt97,rt97,rt97,rt97,rt97,rt97,rt97,rt97,rt5,rt0,rt0,rt468,rt468,rt468,rt1,rt468,rt468,rt468,(325146060,729665),rt468,rt468,(124760216,2151465),(125894442,2129674),(137552925,1940577),(140654655,1893840)],
quote90 11937 131725413271 4832886607 165559930 1586345 0 0 0 0 0 0 [rt1,rt0,rt1,rt5,rt3,rt165,rt0,rt78,rt7,rt0,rt7,rt1,rt0,rt0,rt1,rt0,rt0,rt1,rt3,rt2,rt185,rt3,rt762,rt348,rt349] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt0,rt2,rt14,rt14,rt14,rt0,rt14,rt14,rt14,rt0,rt14,rt14,rt26,rt666,rt348,rt349],
quote90 11937 139617024667 4538365119 175538037 1488279 0 0 0 0 0 0 [rt3,rt1,rt3,rt2,rt2,(209227178,1225698),rt0,rt767,rt9,rt1,rt0,rt2,rt1,rt9,rt1,rt0,rt0,rt0,rt0,rt2,rt768,rt2,(168576016,1551881),(135195314,1976103),(139041732,1918144)] [rt98,rt98,rt98,rt98,rt98,rt98,rt98,rt98,rt2,rt769,rt1,rt99,rt99,rt99,rt2,rt99,rt99,rt99,rt1,rt99,rt99,(115871923,2322227),(119543537,2251688),(135195314,1976103),(139041732,1918144)],
quote90 11937 155653704604 492249242 201793583 1270685 0 0 0 0 0 0 [rt2,rt1,rt2,rt2,rt2,rt0,rt2,rt166,rt9,rt0,rt1,rt0,rt0,rt0,rt3,rt2,rt3,rt0,rt1,rt1,rt332,rt1,(171636231,1520616),rt575,rt576] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt0,rt0,rt1,rt24,rt24,rt24,rt1,rt24,rt24,rt24,rt2,rt24,rt24,rt577,(121713649,2209996),rt575,rt576],
quote90 0 155653704604 0 201793583 1270685 0 0 0 0 0 0 [rt2,rt1,rt2,rt2,rt1,rt1,(297645594,826355),rt166,rt2,rt0,rt3,rt3,rt3,rt2,rt0,rt1,rt3,rt0,rt0,rt1,rt332,rt1,(171636231,1520616),rt575,rt576] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt1,rt1,rt2,rt24,rt24,rt24,rt1,rt24,rt24,rt24,rt2,rt24,rt24,rt577,(121713649,2209996),rt575,rt576],
quote90 11937 135225714690 3423342253 201793583 1270685 0 0 0 0 0 0 [rt1,rt2,rt0,rt1,rt2,rt1,rt1,rt166,rt2,rt1,rt2,rt0,rt0,rt3,rt0,rt2,rt0,rt1,rt0,rt2,rt332,rt2,(171636231,1520616),rt575,rt576] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt3,rt0,rt3,rt24,rt24,rt24,rt1,rt24,rt24,rt24,rt1,rt24,rt24,(114327303,2355833),(121713649,2209996),rt575,rt576]]
private theorem success : checkAll pk2_21_20_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨29661561976902744,48132557687840072,43488553647643584,55717224672779504,38321225689305984,52041911827880240,50248908357944424,57727269810717280⟩,⟨29661561703746416,44734377500570176,39063916039850184,50672879649615672,35460443654016440,47937471345687648,43997934069520016,53011109574132952⟩,⟨16932825683112408,35667005011823672,35745437831230196,43074049870506784,32406149976227584,41008808630799592,39168423722501904,45528427054004144⟩,⟨16932810735709392,33727838168992648,35646222513301468,42315459290968120,29247285531234808,40118343050730352,39168408775098888,44870095972287736⟩,⟨14144810070109748,31591468467665888,33944987342564992,40569320782102016,26732269008060788,38006527603990168,37825504682442520,43338394100975456⟩,⟨14144808415555548,31591466813111688,29984950233519748,38773748664660592,25301874292375792,37277541956671848,34968002977160584,41874488410391968⟩,⟨11644521225811548,28344651471899280,29984934549251636,37138149415852816,24443622771429196,34533161464769400,34584675543381636,40323720796513752⟩,⟨11644520975185580,28344651221273312,27692382633195656,36038961922232656,23377030725335088,34017452048070924,32848321941006116,39303155737154160⟩,⟨6186618044575783,27168343590736172,25399813251312672,34729510269419692,18778676536526896,32583766696871816,30324715589505320,37726587316990384⟩,⟨6186617453532655,24804204909984832,25399812660269544,33678276211547604,18778675945483768,31028262989170100,30324714998462192,36892573010174296⟩,⟨6186617347051831,24804204803504008,25399812553788720,33678276105066780,18778675839002944,31028262882689276,30324714891981368,36892572903693472⟩,⟨5529649045453953,22499154048643580,25399796436393800,32653307357513620,18776870829668012,29511631226552240,30324698774586448,36079393413419904⟩,⟨5529646229762505,22499151232952132,22088102388879044,29246849267116996,17795592326257004,28992185656941636,27932505702949616,34686702980689524⟩,⟨5529645894674413,11787176700769582,15464719590144336,22010144122389388,12889213552571112,20865440197313576,20512531846368420,26153698135187316⟩,⟨7304384456,6305627493757395,6955938483982534,13261558673355472,8138612927718708,14511286726775102,15094544107316786,21467217906373180⟩]
private theorem credit : claim92 pk2_21_20_0_0 mn introIndices startCap (flat92 58923315863191912) qs92 = true := by decide +kernel
private theorem amount : price pk2_21_20_0_0 lg 58923315863191912 ≤ 106965325727656011 := by decide +kernel
theorem cert : Cert pk2_21_20_0_0 vx1 106965325727656011 := approve _ lg mn tickets _ success 58923315863191912 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_21_20_0_0 106965325727656011 ≤ 110902481071414022 := by decide +kernel
end pk2_21_20_0_0_v
namespace pk2_21_20_16_0_v
private def lg : Ledger := ⟨vx1,vx6,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3817216597511,106162060519,43702682424,0],
vx0,
![0,121113453647,0,0],
![0,0,0,906287514],
vx0,
vx0,
![0,495524571180,0,0],
vx0,
![0,0,121766805714,0],
vx0,
vx0,
vx0,
vx0,
![5924482831782,0,0,2210743558],
![0,38346817246,9950833732,0],
![32017891965978,519198161791,12417770647,0],
![23136688578751,158613850699,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2079830228299,135226536596,23811651213,580764309]
  | some i => match i.val with
    | 1 => ![339162344147,51041099859,8669967031,546762984]
    | 3 => vx50
    | 4 => ![919459775363,68098779639,16604819573,203293267]
    | 5 => vx51
    | 7 => ![1706379934429,131726246467,19536080112,714398328]
    | 9 => ![1812563256163,132296514198,24508521650,671536524]
    | 10 => ![1706379934429,131726246467,19536080128,714398328]
    | 12 => ![1824266740111,152897409702,20885748050,666892902]
    | 13 => vx51
    | 15 => ![1904738930978,160102353654,23640615144,637253002]
    | 16 => ![2680876869978,173457616398,29242604634,466363102]
    | 17 => vx51
    | 18 => ![1809221468209,139617819666,20713496720,672862692]
    | 23 => vx52
    | 24 => ![2079830228299,160510074582,23811651168,580764076]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt3,(182747759,1428528),rt0,rt0,rt3,rt546,rt5,rt547,rt1,rt2,rt0,rt2,rt5,rt2,rt1,rt1,rt0,rt3,rt2,rt1,rt760,rt544,rt545,rt163,rt127] [rt44,rt44,rt44,rt44,rt44,rt44,rt44,rt44,rt276,rt0,rt276,rt92,rt92,rt92,rt276,rt92,rt92,rt92,rt276,rt92,rt92,rt26,rt26,rt163,rt127],
quote90 11937 59410463919 8080643165 246693760 1013989 200652611 1280141 152603536 1734395 117195308 2296802 [rt1,rt2,rt1,rt0,rt0,rt548,rt0,rt549,rt2,rt0,rt3,rt0,rt5,rt0,rt0,rt1,rt0,rt3,rt0,rt2,rt761,(203793413,1256403),(125874028,2130066),rt578,rt579] [rt45,rt45,rt45,rt45,rt45,rt45,rt45,rt45,rt0,rt1,rt3,rt93,rt93,rt93,rt3,rt93,rt93,rt93,rt2,rt93,rt93,(115893204,2321818),(117176063,2297172),rt578,rt579],
quote90 11937 68097995710 7757574009 251588122 988290 251588122 988290 189971020 1368665 146945252 1799051 [rt2,rt2,rt2,(291897172,846566),rt2,(194598089,1330318),(240815165,1047207),(118921040,2263647),rt9,rt0,(324576763,731667),rt7,rt0,rt0,rt1,rt1,rt0,rt0,rt3,rt2,(102698727,2639644),(207104750,1237691),(127919293,2090772),(128991512,2070173),(135369098,1973484)] [rt219,rt219,rt219,rt219,rt219,rt219,rt219,rt219,rt3,rt3,rt1,rt220,rt220,rt220,rt3,rt220,rt220,rt220,rt2,rt220,rt220,(118041283,2280549),(119079998,2260594),(128991512,2070173),(135369098,1973484)],
quote90 11937 131725413271 4485184059 165559930 1586345 0 0 0 0 0 0 [rt12,rt5,rt0,rt0,rt0,rt0,rt0,rt78,rt7,rt0,rt5,rt3,rt18,rt0,rt7,rt5,rt5,rt7,rt5,rt3,rt185,rt3,rt350,rt128,rt129] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt1,rt1,rt0,rt14,rt14,rt14,rt3,rt14,rt14,rt14,rt3,rt14,rt14,rt26,rt351,rt128,rt129],
quote90 11937 131725413271 4771327800 165559930 1586345 0 0 0 0 0 0 [rt0,rt2,rt0,(296001161,832137),rt1,rt165,rt1,rt78,rt1,rt7,rt1,rt2,rt0,rt9,rt3,rt3,rt5,rt3,rt3,rt2,rt185,rt1,rt350,rt128,rt129] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt2,rt2,(279817445,889038),rt14,rt14,rt14,rt2,rt14,rt14,rt14,(279817445,889038),rt14,rt14,rt26,rt351,rt128,rt129],
quote90 11937 132295694275 4333975687 207699265 1234332 0 0 0 0 0 0 [rt1,rt1,rt1,rt2,rt1,rt573,(306356474,795728),rt574,rt5,rt9,rt0,rt1,rt0,rt2,rt2,rt0,rt1,rt0,rt2,rt2,rt763,(211546791,1212591),(130662941,2044398),rt770,rt771] [rt48,rt48,rt48,rt48,rt48,rt48,rt48,rt48,rt2,rt2,rt1,rt94,rt94,rt94,rt1,rt94,rt94,rt94,rt1,rt94,rt94,(113144445,2384054),(121634059,2211525),rt770,rt771],
quote90 11937 131725413271 4890857965 165559930 1586345 0 0 0 0 0 0 [rt5,rt3,rt5,rt0,rt0,rt165,rt667,rt78,rt3,rt5,rt3,rt5,rt1,rt0,rt0,rt5,rt0,rt3,rt0,rt1,rt185,rt1,rt350,rt128,rt129] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt5,rt12,rt12,rt14,rt14,rt14,rt3,rt14,rt14,rt14,rt12,rt14,rt14,rt26,rt351,rt128,rt129],
quote90 11937 152896569602 3340566315 176997794 1476181 0 0 0 0 0 0 [rt0,rt2,rt2,rt1,rt0,(210967090,1215867),rt2,rt764,rt1,rt3,rt1,rt0,rt1,rt3,rt1,rt3,rt0,rt9,rt3,rt2,rt765,(211761069,1211380),(130795292,2042404),rt772,rt773] [rt95,rt95,rt95,rt95,rt95,rt95,rt95,rt95,rt2,rt1,rt2,rt96,rt96,rt96,rt1,rt96,rt96,rt96,rt2,rt96,rt96,(118905973,2263937),(121757264,2209158),rt772,rt773],
quote90 11937 131725413271 5003588829 165559930 1586345 0 0 0 0 0 0 [rt1,rt0,rt0,rt0,rt1,rt3,rt0,rt78,rt7,rt3,rt12,rt3,rt3,rt7,rt0,rt5,rt5,rt2,rt1,rt3,rt185,rt3,rt350,rt128,rt127] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt1,rt1,rt14,rt14,rt14,rt0,rt14,rt14,rt14,rt0,rt14,rt14,rt26,rt351,rt128,rt127],
quote90 11937 160101485081 2978999403 200344120 1282697 0 0 0 0 0 0 [rt5,rt1,rt18,rt3,rt0,rt0,rt0,(145929667,1814354),rt1,rt5,rt0,rt0,rt18,rt3,rt7,rt1,rt7,rt3,rt5,rt1,(109081045,2480999),(213234430,1203055),(131705321,2028691),rt774,rt775] [rt221,rt221,rt221,rt221,rt221,rt221,rt221,rt221,rt0,rt5,rt3,rt222,rt222,rt222,rt5,rt222,rt222,rt222,rt0,rt222,rt222,(120837065,2226837),(122604410,2192882),rt774,rt775],
quote90 0 173456791771 0 247818608 1007633 0 0 0 0 0 0 [rt2,rt1,rt3,rt2,rt1,rt2,rt1,(180509850,1447075),rt1,rt0,rt0,rt2,rt0,rt0,rt2,rt2,rt0,rt3,rt3,rt2,(123877025,2168433),(227444727,1122758),(140482382,1896436),rt776,rt777] [rt135,rt135,rt135,rt135,rt135,rt135,rt135,rt135,rt3,rt0,rt0,rt143,rt143,rt143,rt1,rt143,rt143,rt143,rt1,rt143,rt143,(124416611,2158066),(130774971,2042710),rt776,rt777],
quote90 11937 131725413271 4832886607 165559930 1586345 0 0 0 0 0 0 [rt1,rt0,rt0,rt3,rt0,rt165,rt0,rt78,rt3,rt0,rt3,rt5,rt0,rt0,rt3,rt3,rt0,rt0,rt3,rt1,rt185,rt0,rt350,rt128,rt129] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt1,rt3,rt0,rt14,rt14,rt14,rt3,rt14,rt14,rt14,rt0,rt14,rt14,rt26,rt351,rt128,rt129],
quote90 11937 139617024667 4538365119 175538037 1488279 0 0 0 0 0 0 [rt5,rt2,rt1,rt1,rt2,rt1,rt1,rt767,rt9,rt2,rt0,rt2,rt0,rt1,rt2,rt1,rt3,rt0,rt1,rt2,rt768,(211485605,1212937),(130625150,2044967),rt778,rt779] [rt98,rt98,rt98,rt98,rt98,rt98,rt98,rt98,rt769,rt2,rt2,rt99,rt99,rt99,rt1,rt99,rt99,rt99,rt2,rt99,rt99,(115346732,2332317),(121598879,2212201),rt778,rt779],
quote90 11184 160509241511 225667823 201793583 1270685 0 0 0 0 0 0 [rt2,rt2,rt9,rt2,rt2,rt214,rt1,rt166,rt2,rt3,rt3,rt0,rt3,rt1,rt3,rt1,rt3,rt3,rt3,rt2,rt332,(216440175,1184941),rt580,rt201,rt202] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt1,rt0,rt3,rt24,rt24,rt24,rt0,rt24,rt24,rt24,rt2,rt24,rt24,rt577,rt581,rt201,rt202],
quote90 0 160509241511 0 201793583 1270685 0 0 0 0 0 0 [rt2,rt9,rt9,rt2,rt2,rt1,rt2,rt166,rt0,rt3,rt0,rt3,rt0,rt9,rt5,rt9,rt3,rt0,rt0,rt1,rt332,rt1,rt580,rt201,rt202] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt2,rt582,rt2,rt24,rt24,rt24,rt2,rt24,rt24,rt24,rt2,rt24,rt24,rt577,rt581,rt201,rt202],
quote90 11937 135225714690 3423342253 201793583 1270685 0 0 0 0 0 0 [rt1,rt2,rt2,rt2,rt2,rt214,rt2,rt166,rt1,rt1,rt1,rt3,rt0,rt1,rt5,rt9,rt0,rt3,rt3,(305736556,797908),rt332,(216440175,1184941),rt580,rt201,rt202] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt1,rt0,rt0,rt24,rt24,rt24,rt5,rt24,rt24,rt24,rt582,rt24,rt24,(114035119,2362804),rt581,rt201,rt202]]
private theorem success : checkAll pk2_21_20_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨29661512292317856,48132508003255184,43488503963058696,55717174988194616,38321176004721096,52041862143295352,50248858673359536,57727220126132392⟩,⟨29661512019161528,44734327815985288,39063866355265296,50672829965030784,35460393969431552,47937421661102760,43997884384935128,53011059889548064⟩,⟨16932776045362308,35666955374073576,35745388193480100,43074000232756688,32406100338477484,41008758993049496,39168374084751800,45528377416254048⟩,⟨16932770830815428,33727798264098688,35646182608407496,42315419386074160,29247245626340844,40118303145836392,39168368870204920,44870056067393776⟩,⟨14144780519856806,31591438917412952,33944957792312056,40569291231849080,26732239457807848,38006498053737232,37825475132189568,43338364550722512⟩,⟨14144777449060590,31591435846616736,29984919267024788,38773717698165640,25301843325880828,37277510990176888,34967972010665620,41874457443897008⟩,⟨11644500464475346,28344630710563068,29984913787915428,37138128654516608,24443602010092988,34533140703433196,34584654782045424,40323700035177552⟩,⟨11644495926627858,28344626172715580,27692357584637932,36038936873674928,23377005676777364,34017426999513200,32848296892448412,39303130688596432⟩,⟨6186604589351612,27168330135511996,25399799796088504,34729496814195524,18778663081302724,32583753241647648,30324702134281172,37726573861766224⟩,⟨6186602754434208,24804190210886384,25399797961171100,33678261512449160,18778661246385320,31028248290071656,30324700299363768,36892558311075856⟩,⟨6186602314220292,24804189770672468,25399797520957184,33678261072235244,18778660806171404,31028247849857740,30324699859149852,36892557870861936⟩,⟨5529644488118908,22499149491308528,25399791879058752,32653302800178576,18776866272332964,29511626669217192,30324694217251420,36079388856084864⟩,⟨5529642425706324,22499147428895944,22088098584822864,29246845463060852,17795588522200822,28992181852885444,27932501898893448,34686699176633348⟩,⟨5529642084990372,11787172891085572,15464715780460294,22010140312705360,12889209742887070,20865436387629528,20512528036684384,26153694325503280⟩,⟨3494699996,6305623684072935,6955934674298074,13261554863671012,8138609118034248,14511282917090642,15094540297632326,21467214096688720⟩]
private theorem credit : claim92 pk2_21_20_16_0 mn introIndices startCap (flat92 58923266517947080) qs92 = true := by decide +kernel
private theorem amount : price pk2_21_20_16_0 lg 58923266517947080 ≤ 105785697338425275 := by decide +kernel
theorem cert : Cert pk2_21_20_16_0 vx1 105785697338425275 := approve _ lg mn tickets _ success 58923266517947080 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_21_20_16_0 105785697338425275 ≤ 109722852682183286 := by decide +kernel
end pk2_21_20_16_0_v
namespace pk2_21_20_20_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3842413603746,127993178979,50271371206,0],
vx0,
![0,126910079358,7706027276,0],
vx37,
![0,0,107590726431,0],
![0,0,0,2034550388],
vx0,
![0,52006482489,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
![6144561980073,430943261306,0,0],
![0,557622078329,1680433211,0],
![32017891965978,0,20688171168,0],
![23136688578751,143483834621,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1578100225173,122989412056,23811646412,580764778]
  | some i => match i.val with
    | 1 => ![339162344146,51041149012,8669967041,546762934]
    | 3 => ![693339279801,59411799342,14014070169,259534836]
    | 4 => ![594651716801,55292408863,12524991364,305435323]
    | 5 => vx12
    | 7 => vx12
    | 9 => ![1389164622483,125918897152,20960835729,664290286]
    | 10 => vx12
    | 12 => vx53
    | 13 => vx12
    | 15 => vx54
    | 16 => ![1956567869397,159306586420,29522270238,462149157]
    | 17 => vx12
    | 18 => ![1383724224123,118305684196,20878747706,667135400]
    | 23 => ![1578100225173,145692283828,23811646649,580764076]
    | 24 => ![1578100225173,143805019588,23811646412,580764076]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(224634500,1138638),rt3,rt3,rt583,rt469,rt470,rt550,rt471,rt3,rt3,rt3,rt1,rt0,rt2,rt1,rt5,rt0,rt1,rt3,(237805261,1064215),rt780,rt544,rt545,rt163,rt127] [rt37,rt37,rt37,rt37,rt37,rt37,rt37,rt37,(272137538,916040),rt2,rt2,rt100,rt100,rt100,rt2,rt100,rt100,rt100,(306235003,796155),rt100,rt100,rt26,rt26,rt163,rt127],
quote90 11937 59411015665 8080632420 231576223 1099413 202730764 1262918 143251903 1854704 117197297 2296764 [rt0,rt2,rt0,rt2,rt0,rt472,rt0,rt473,rt0,rt1,rt5,rt2,rt5,rt1,rt1,rt1,rt0,rt0,rt1,rt2,rt781,(202964713,1261085),(125362178,2139900),rt584,rt585] [rt38,rt38,rt38,rt38,rt38,rt38,rt38,rt38,rt1,rt2,rt2,rt101,rt101,rt101,rt2,rt101,rt101,rt101,rt2,rt101,rt101,(116385852,2312354),(116699582,2306326),rt584,rt585],
quote90 11937 55291623984 8034058003 173874708 1502064 173874708 1502064 122861880 2187936 100515804 2702963 [rt2,rt586,(295818605,832779),rt551,rt1,rt474,rt475,rt476,rt0,rt1,rt3,rt1,rt1,rt2,rt1,rt0,rt3,rt3,rt3,rt2,rt782,(201157842,1275953),(124246155,2161341),rt587,rt588] [rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt2,rt2,(323292633,736182),rt102,rt102,rt102,rt1,rt102,rt102,rt102,rt2,rt102,rt102,(115434364,2330634),(115660676,2326286),rt587,rt588],
quote90 11937 116672496486 5019723992 157895052 1673930 0 0 0 0 0 0 [rt7,rt1,rt1,rt1,rt3,rt0,rt3,rt68,rt180,rt3,rt0,rt3,rt18,rt1,rt5,rt3,rt5,rt7,rt7,rt3,rt186,rt0,rt277,rt112,rt130] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt0,rt3,rt15,rt15,rt15,rt3,rt15,rt15,rt15,rt2,rt15,rt15,rt26,rt278,rt112,rt130],
quote90 11937 116672496486 5274286907 157895052 1673930 0 0 0 0 0 0 [rt3,(315097937,764994),rt3,rt2,rt2,rt134,rt1,rt68,rt1,rt1,rt1,rt2,rt5,rt3,rt0,rt0,rt0,rt0,rt0,rt2,rt186,(206556721,1240788),rt277,rt112,rt130] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt2,rt2,rt2,rt15,rt15,rt15,rt9,rt15,rt15,rt15,rt9,rt15,rt15,rt26,rt278,rt112,rt130],
quote90 11937 125918026711 4566549411 169410302 1542348 0 0 0 0 0 0 [rt1,rt2,rt1,rt2,rt1,rt668,rt2,rt589,rt3,rt0,rt0,rt1,rt1,rt0,rt2,rt1,rt2,rt3,rt2,rt2,rt783,(208285547,1231019),(128648618,2076760),rt590,rt591] [rt49,rt49,rt49,rt49,rt49,rt49,rt49,rt49,rt1,rt2,rt1,rt103,rt103,rt103,rt2,rt103,rt103,rt103,rt5,rt103,rt103,(115709616,2325346),(119758927,2247550),rt590,rt591],
quote90 11937 116672496486 5380624886 157895052 1673930 0 0 0 0 0 0 [rt7,rt0,rt5,rt3,rt1,rt134,rt1,rt68,rt1,rt5,rt0,rt3,rt5,rt3,rt1,rt3,rt0,rt0,rt1,rt2,rt186,rt0,rt277,rt112,rt130] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt3,rt5,rt5,rt15,rt15,rt15,rt3,rt15,rt15,rt15,rt5,rt15,rt15,rt26,rt278,rt112,rt130],
quote90 11937 129976239250 4211626434 172411763 1514188 0 0 0 0 0 0 [rt1,rt1,rt1,rt1,rt0,rt669,rt2,rt592,rt0,rt3,rt2,rt1,rt9,rt0,rt5,rt0,rt3,rt1,rt0,rt0,rt784,(208736168,1228473),(128926946,2071413),rt593,rt594] [rt50,rt50,rt50,rt50,rt50,rt50,rt50,rt50,rt1,rt3,rt3,rt104,rt104,rt104,rt0,rt104,rt104,rt104,rt0,rt104,rt104,(116797315,2304449),(120018022,2242572),rt593,rt594],
quote90 11937 116672496486 5480913983 157895052 1673930 0 0 0 0 0 0 [rt0,rt1,rt1,rt1,rt1,rt0,rt3,rt68,rt7,rt5,rt5,rt18,rt0,rt5,rt0,rt5,rt5,rt3,rt5,rt0,rt186,rt0,rt277,rt112,rt130] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt5,rt0,rt15,rt15,rt15,rt5,rt15,rt15,rt15,rt0,rt15,rt15,rt26,rt278,rt112,rt130],
quote90 11937 127559043057 4233068309 183111794 1425511 0 0 0 0 0 0 [rt12,rt0,rt3,rt3,rt0,rt1,rt3,rt670,rt0,rt0,rt3,rt0,rt7,rt1,rt7,rt3,rt12,rt7,rt7,rt1,rt785,(210342602,1219396),(129919168,2055605),rt595,rt596] [rt69,rt69,rt69,rt69,rt69,rt69,rt69,rt69,rt3,rt3,rt0,rt105,rt105,rt105,rt3,rt105,rt105,rt105,rt1,rt105,rt105,(116149448,2316895),(120941681,2224827),rt595,rt596],
quote90 0 159305758610 0 202924386 1261313 0 0 0 0 0 0 [rt9,rt1,rt1,rt1,rt9,rt1,rt2,rt597,rt1,rt0,rt1,rt1,rt0,rt2,rt3,rt0,rt1,rt3,rt0,rt1,rt786,(218674125,1172317),(135065175,1978064),rt598,rt599] [rt51,rt51,rt51,rt51,rt51,rt51,rt51,rt51,rt2,rt1,rt2,rt106,rt106,rt106,rt1,rt106,rt106,rt106,rt2,rt106,rt106,(124658337,2153422),(125732097,2132793),rt598,rt599],
quote90 11937 116672496486 5329051653 157895052 1673930 0 0 0 0 0 0 [rt0,rt0,rt1,rt5,rt3,rt134,rt0,rt68,rt7,rt3,rt7,rt0,rt1,rt3,rt0,rt7,rt3,rt0,rt2,rt1,rt186,rt1,rt277,rt112,rt130] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt1,rt1,rt15,rt15,rt15,rt3,rt15,rt15,rt15,rt1,rt15,rt15,rt26,rt278,rt112,rt130],
quote90 11937 118304879587 5245924779 168746847 1549929 0 0 0 0 0 0 [rt5,rt9,rt1,rt2,rt2,rt552,rt2,rt477,rt0,rt9,rt0,rt5,rt1,rt1,rt1,rt0,rt3,rt3,rt1,rt2,rt787,(208185940,1231582),(128587095,2077942),rt600,rt601] [rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt2,rt2,rt1,rt107,rt107,rt107,rt1,rt107,rt107,rt107,rt2,rt107,rt107,(113467305,2376351),(119701655,2248650),rt600,rt601],
quote90 11937 145691466320 1041337037 192451227 1348110 0 0 0 0 0 0 [rt2,rt2,rt2,rt2,rt1,rt279,rt788,rt144,rt0,rt0,rt0,rt1,rt3,rt1,rt0,rt0,rt3,rt3,rt0,rt2,rt333,rt1,rt435,rt203,rt204] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt9,rt2,rt2,rt25,rt25,rt25,rt9,rt25,rt25,rt25,rt2,rt25,rt25,(121009377,2223526),rt436,rt203,rt204],
quote90 0 143804144519 0 192451227 1348110 0 0 0 0 0 0 [rt9,rt1,rt1,rt1,rt2,rt0,rt2,rt144,rt3,rt2,rt3,rt2,rt0,rt0,rt0,rt3,rt1,rt0,rt0,rt1,rt333,rt1,rt435,rt203,rt204] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt1,rt2,rt9,rt25,rt25,rt25,rt9,rt25,rt25,rt25,rt1,rt25,rt25,(120503529,2233245),rt436,rt203,rt204],
quote90 11937 122988577743 3939905201 192451227 1348110 0 0 0 0 0 0 [rt2,rt2,rt2,rt2,rt1,rt279,rt788,rt144,rt0,rt1,rt1,rt1,rt3,rt2,rt0,rt0,rt0,rt3,rt5,(281030364,884773),rt333,rt602,rt435,rt203,rt204] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt1,rt1,rt2,rt25,rt25,rt25,rt2,rt25,rt25,rt25,rt9,rt25,rt25,(114891066,2342383),rt436,rt203,rt204]]
private theorem success : checkAll pk2_21_20_20_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨24582387489031144,43053383199968464,38409379159771976,50638050184907896,33242051201434372,46962737340008632,45169733870072816,52648095322845672⟩,⟨24582387013580628,39655202810404384,33984741349684392,45593704959449872,30381268963850644,42858296655521856,38918759379354224,47931934883967152⟩,⟨22892122636731328,31377905667896228,30666262880516504,37994874919793096,28247124285733248,36011103160880304,34089248771788184,40449252103290448⟩,⟨15606018895545846,30499528910017220,30666239103056320,37236275510197272,26448054639179196,35207439464764544,34089224994328000,39790912191516872⟩,⟨13139677044899480,28605025809198884,29297102864772972,35691848967299724,24278160340755356,33533188233942396,32964982330217820,38315449088513104⟩,⟨13139669582290080,28605018346589484,26065610238188872,34274476873070156,23012416139980516,32973162313975776,30641019534315148,37008476661589640⟩,⟨10684267281749470,25726912801693592,26065585292927172,32746792890375392,22131968917621556,30704644897829212,30289040027812968,35586808540208556⟩,⟨10684263266107558,25726908786051680,24142916525888048,31869303863648256,21177989765656968,30289829874176000,28842194990271368,34717598218800816⟩,⟨5717235229270697,25082909224279776,22220223580193196,30798477885194932,17008920094812278,29178793312591124,26671254174476080,33373196938875044⟩,⟨5717234482669385,22900860703592936,22220222833591884,29831913273241316,17008919348210966,27807539245676696,26671253427874768,32618047711778072⟩,⟨5717234278733777,22900860499657328,22220222629656276,29831913069305708,17008919144275358,27807539041741088,26671253223939160,32618047507842464⟩,⟨5457127253378918,20773338280184640,22002044954553448,28889487660847912,17008893504536062,26470541414696512,26671227584199864,31881752099619904⟩,⟨5457124505505494,20773335532311216,19244555923150936,26190426529320940,16153204367688034,26048523619822212,24630000274908532,30724837381686752⟩,⟨5012670196209881,14502567539548210,7934718588875395,19809014458475432,11874771988128268,18999334241050208,18235402054962552,23365543983446968⟩,⟨5289874132,6051875760708373,5967803641810798,12019674112645038,7244527097013495,13363451164121400,13212325448950162,19331249516058064⟩]
private theorem credit : claim92 pk2_21_20_20_0 mn introIndices startCap (flat92 53844152408203640) qs92 = true := by decide +kernel
private theorem amount : price pk2_21_20_20_0 lg 53844152408203640 ≤ 96576403062880942 := by decide +kernel
theorem cert : Cert pk2_21_20_20_0 vx1 96576403062880942 := approve _ lg mn tickets _ success 53844152408203640 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_21_20_20_0 96576403062880942 ≤ 100513558406638953 := by decide +kernel
end pk2_21_20_20_0_v
namespace pk2_21_21_17_0_v
private def lg : Ledger := ⟨vx1,vx6,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3817216597511,88884652291,43702682424,0],
vx0,
vx0,
![0,633915433055,0,906287514],
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,121766805714,0],
vx0,
vx0,
vx0,
![5924482831782,0,0,2210743558],
![0,38346817246,22368604378,0],
![32017891965978,677812012490,0,0],
vx9] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2079830228299,135226536596,23811651213,580764309]
  | some i => match i.val with
    | 1 => ![339162344147,51041099859,8669967031,546762984]
    | 3 => vx50
    | 4 => ![914801211503,70584567528,17473386660,193368364]
    | 5 => vx38
    | 7 => ![1706379934429,131726240730,19536080128,714398328]
    | 9 => ![1812563256163,132296514198,24508521650,671536524]
    | 10 => vx38
    | 12 => ![1824266740111,152897409702,20885748050,666892902]
    | 13 => vx38
    | 15 => ![1904738930978,160102353654,23640615144,637253002]
    | 16 => ![2680876869978,173457616398,29242604634,466363102]
    | 17 => vx38
    | 18 => ![1809221468209,139617819666,20713496718,672862692]
    | 23 => vx52
    | 24 => vx52
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt3,(182747759,1428528),rt0,(171672133,1520318),rt789,rt546,rt572,rt547,rt5,rt2,rt3,rt9,rt0,rt0,rt1,rt5,rt0,rt0,rt9,(249215420,999740),rt760,rt544,rt545,rt163,rt127] [rt44,rt44,rt44,rt44,rt44,rt44,rt44,rt44,rt276,rt276,rt276,rt92,rt92,rt92,rt276,rt92,rt92,rt92,rt276,rt92,rt92,rt26,rt26,rt163,rt127],
quote90 11937 59410463919 8080643165 246693760 1013989 200652611 1280141 152603536 1734395 117195308 2296802 [rt3,rt1,rt5,rt665,rt0,rt548,rt0,rt549,rt2,rt0,rt0,rt0,rt0,rt1,rt0,rt2,rt3,rt1,rt0,rt2,rt761,rt1,(125874028,2130066),rt578,rt579] [rt45,rt45,rt45,rt45,rt45,rt45,rt45,rt45,rt0,rt0,rt0,rt93,rt93,rt93,rt5,rt93,rt93,rt93,rt2,rt93,rt93,(115893204,2321818),(117176063,2297172),rt578,rt579],
quote90 11937 70583781400 7703906978 264748229 942020 264748229 942020 189008483 1376642 154631687 1711220 [rt1,rt2,rt1,(305057279,800296),(275805216,903144),(203371493,1258787),rt2,(124282565,2160641),rt1,rt1,rt1,rt0,rt0,rt0,rt0,rt1,rt1,rt3,rt0,rt1,(102609916,2642220),(207019454,1238173),(127866609,2091784),(128977644,2070439),(135359610,1973627)] [rt223,rt223,rt223,rt223,rt223,rt223,rt223,rt223,rt0,rt0,rt3,rt478,rt478,rt478,rt1,rt478,rt478,rt478,rt2,rt478,rt478,(118596278,2269887),(119030955,2261536),(128977644,2070439),(135359610,1973627)],
quote90 11937 131725413271 4485184059 165559930 1586345 0 0 0 0 0 0 [rt7,rt0,rt0,rt0,rt0,rt0,rt0,rt78,rt5,rt3,rt1,rt3,rt7,rt0,rt18,rt180,rt5,rt18,rt12,rt3,rt185,rt3,rt350,rt128,rt129] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt5,rt1,rt14,rt14,rt14,rt3,rt14,rt14,rt14,rt1,rt14,rt14,rt26,rt351,rt128,rt129],
quote90 11937 131725413271 4771327800 165559930 1586345 0 0 0 0 0 0 [rt0,rt2,rt0,rt1,rt1,rt165,rt667,rt78,rt0,rt3,rt3,rt1,rt1,rt1,rt0,rt1,rt0,rt0,rt0,rt2,rt185,(209602680,1223577),rt350,rt128,rt129] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt2,rt2,rt0,rt14,rt14,rt14,rt2,rt14,rt14,rt14,(279817445,889038),rt14,rt14,rt26,rt351,rt128,rt129],
quote90 11937 132295694275 4333975687 207699265 1234332 0 0 0 0 0 0 [rt3,rt2,rt1,rt9,rt1,rt573,rt2,rt574,rt0,rt2,rt5,rt2,rt1,rt2,rt2,rt0,rt1,rt5,rt2,rt2,rt763,(211546791,1212591),(130662941,2044398),rt770,rt771] [rt48,rt48,rt48,rt48,rt48,rt48,rt48,rt48,rt2,rt2,rt1,rt94,rt94,rt94,(285196546,870125),rt94,rt94,rt94,rt1,rt94,rt94,(113144445,2384054),(121634059,2211525),rt770,rt771],
quote90 11937 131725413271 4890857965 165559930 1586345 0 0 0 0 0 0 [rt18,rt0,rt7,rt0,rt3,rt165,rt0,rt78,rt0,rt12,rt1,rt7,rt0,rt0,rt0,rt3,rt0,rt3,rt5,rt2,rt185,rt0,rt350,rt128,rt129] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt7,rt5,rt12,rt14,rt14,rt14,rt5,rt14,rt14,rt14,rt5,rt14,rt14,rt26,rt351,rt128,rt129],
quote90 11937 152896569602 3340566315 176997794 1476181 0 0 0 0 0 0 [rt3,rt1,rt1,(316450674,760238),rt0,(210967090,1215867),(261071804,954946),rt764,rt3,rt1,rt2,rt3,rt9,rt1,rt0,rt3,rt0,rt2,rt1,rt1,rt765,rt0,(130795292,2042404),rt772,rt773] [rt95,rt95,rt95,rt95,rt95,rt95,rt95,rt95,rt2,rt1,rt1,rt96,rt96,rt96,rt2,rt96,rt96,rt96,rt2,rt96,rt96,(118905973,2263937),(121757264,2209158),rt772,rt773],
quote90 11937 131725413271 5003588829 165559930 1586345 0 0 0 0 0 0 [rt3,rt3,rt3,rt1,rt1,rt3,rt1,rt78,rt3,rt0,rt5,rt3,rt3,rt5,rt0,rt7,rt3,rt0,rt3,rt0,rt185,rt0,rt350,rt128,rt129] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt3,rt3,rt5,rt14,rt14,rt14,rt1,rt14,rt14,rt14,rt1,rt14,rt14,rt26,rt351,rt128,rt129],
quote90 11937 160101485081 2978999403 200344120 1282697 0 0 0 0 0 0 [rt7,rt0,rt18,rt5,rt0,rt0,rt1,(145929667,1814354),rt1,rt3,rt3,rt1,rt5,rt0,rt18,rt3,rt7,rt5,rt180,rt3,(109081045,2480999),rt1,(131705321,2028691),rt774,rt775] [rt221,rt221,rt221,rt221,rt221,rt221,rt221,rt221,rt1,rt0,rt0,rt222,rt222,rt222,rt1,rt222,rt222,rt222,rt5,rt222,rt222,(120837065,2226837),(122604410,2192882),rt774,rt775],
quote90 0 173456791771 0 247818608 1007633 0 0 0 0 0 0 [rt2,rt9,rt0,rt2,rt2,(295379778,834321),rt2,(180509850,1447075),rt2,rt3,rt0,rt1,rt0,rt0,rt3,rt2,rt0,rt0,rt0,rt2,(123877025,2168433),(227444727,1122758),(140482382,1896436),rt776,rt777] [rt135,rt135,rt135,rt135,rt135,rt135,rt135,rt135,rt0,rt135,rt0,rt143,rt143,rt143,rt0,rt143,rt143,rt143,rt9,rt143,rt143,(124416611,2158066),(130774971,2042710),rt776,rt777],
quote90 11937 131725413271 4832886607 165559930 1586345 0 0 0 0 0 0 [rt3,rt0,rt2,rt0,rt1,rt165,rt3,rt78,rt12,rt0,rt0,rt3,rt3,rt5,rt0,rt12,rt3,rt0,rt3,rt2,rt185,rt1,rt350,rt128,rt129] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt3,rt1,rt3,rt14,rt14,rt14,rt5,rt14,rt14,rt14,rt3,rt14,rt14,rt26,rt351,rt128,rt129],
quote90 11937 139617024667 4538365119 175538037 1488279 0 0 0 0 0 0 [rt5,rt2,rt0,rt2,rt2,(209227178,1225698),rt2,rt767,rt1,rt1,rt0,rt2,rt0,rt1,rt2,rt0,rt1,rt3,rt1,rt2,rt768,(211485605,1212937),(130625150,2044967),rt778,rt779] [rt98,rt98,rt98,rt98,rt98,rt98,rt98,rt98,rt2,rt2,rt2,rt99,rt99,rt99,rt2,rt99,rt99,rt99,rt2,rt99,rt99,(115346732,2332317),(121598879,2212201),rt778,rt779],
quote90 11184 160509241511 225667823 201793583 1270685 0 0 0 0 0 0 [rt1,rt2,rt1,rt9,rt2,rt214,rt1,rt166,rt2,rt0,rt0,rt0,rt0,rt3,rt3,rt9,rt3,rt3,rt1,rt1,rt332,rt1,rt580,rt201,rt202] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt0,rt1,rt0,rt24,rt24,rt24,rt3,rt24,rt24,rt24,rt582,rt24,rt24,rt577,rt581,rt201,rt202],
quote90 0 160509241511 0 201793583 1270685 0 0 0 0 0 0 [rt1,rt2,rt2,rt2,rt1,rt214,rt2,rt166,rt2,rt1,rt3,rt1,rt1,rt1,rt0,rt2,rt5,rt1,rt0,rt2,rt332,(216440175,1184941),rt580,rt201,rt202] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt1,rt2,rt2,rt24,rt24,rt24,rt1,rt24,rt24,rt24,rt582,rt24,rt24,rt577,rt581,rt201,rt202],
quote90 11937 135225714690 1543336383 201793583 1270685 0 0 0 0 0 0 [rt3,rt1,rt3,rt2,rt2,rt214,rt1,rt166,rt2,rt0,rt1,rt3,rt0,rt1,rt1,rt2,rt0,rt0,rt0,(305736556,797908),rt332,rt0,rt580,rt201,rt202] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt0,rt3,rt0,rt24,rt24,rt24,rt3,rt24,rt24,rt24,rt2,rt24,rt24,(114035119,2362804),rt581,rt201,rt202]]
private theorem success : checkAll pk2_21_21_17_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨25894998189456504,44365993900393832,39721989860197344,51950660885333264,34554661901859744,48275348040434000,46482344570498184,53960706023271040⟩,⟨25894997916300176,40967813713123936,35297352252403944,46906315862169432,31693879866570200,44170907558241416,40231370282073784,49244545786686712⟩,⟨13166261744429192,31900441073140452,31978873892546988,39307485931823576,28570347345823852,37250238983332648,35401859783818688,41761863115320928⟩,⟨13166256962211152,29961284395494408,31879668739803228,38548905517469896,25480731757736568,36351789277232120,35401855001600648,41103542198789496⟩,⟨10378267105230714,27824925502786856,30178444377685956,36802777817222984,22965726043181756,34239984639111132,34058961717563480,39571851136096416⟩,⟨10378264034434490,27824922431990632,26218405852398688,35007204283539536,21535329911254732,33510997575550784,31201458596039524,38107944029270912⟩,⟨7877987510054771,24578117756142496,26218400833494856,33371615700096044,20677089055672416,30766627749012624,30818141827624860,36557187080756976⟩,⟨7877982972207275,24578113218295000,23925844630217352,32272423919254356,19610492722356784,30250914045092620,29081783938027828,35536617734175852⟩,⟨2420092149901356,23401817696061756,21633287356638248,30962984374745276,15012150641852470,28817240802197392,26558189694830916,33960061422315968⟩,⟨2420090314983948,21037677771436132,21633285521720840,29911749072998908,15012148806935062,27261735850621400,26558187859913508,33126045871625600⟩,⟨2420089874770024,21037677331222208,21633285081506916,29911748632784984,15012148366721138,27261735410407476,26558187419699584,33126045431411676⟩,⟨1763132513985249,18732637517174872,21633279904925088,28886790826044916,15010354298199308,25745114695083532,26558182243117756,32312876881951208⟩,⟨1763130452291773,18732635455481396,18321586611408304,25480333489646320,14029076548786272,25225669879470896,24165989925478892,30920187203218796⟩,⟨1763130111575817,8020660917670845,11698203807045736,18243628339290812,9122697769472516,17098924414214978,16746016063269826,22387182352088724⟩,⟨2690200206,5844133920646908,5276961693364024,11121092923810724,6512558278710650,12423743118840810,11789517281874468,17700702122004624⟩]
private theorem credit : claim92 pk2_21_21_17_0 mn introIndices startCap (flat92 55156752415085728) qs92 = true := by decide +kernel
private theorem amount : price pk2_21_21_17_0 lg 55156752415085728 ≤ 102019183235543765 := by decide +kernel
theorem cert : Cert pk2_21_21_17_0 vx1 102019183235543765 := approve _ lg mn tickets _ success 55156752415085728 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_21_21_17_0 102019183235543765 ≤ 105625540132296464 := by decide +kernel
end pk2_21_21_17_0_v
namespace pk2_21_21_21_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2981157969182,99215982967,44982087131,0],
![830092674665,42346805096,120586037781,0],
![31162959900,129124368164,0,0],
vx37,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,0,2034550388],
vx0,
vx0,
![0,467165845905,0,0],
![6144561980072,0,0,0],
![0,701105912950,1680433211,0],
![32017891965978,0,20688171168,0],
vx9] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1578100225173,122989412056,23811646412,580764778]
  | some i => match i.val with
    | 1 => ![339162344146,51041092863,8669967027,546762934]
    | 3 => ![693339279801,59411807478,14014070169,259534836]
    | 4 => ![594651716801,55292414810,12524991384,305435323]
    | 5 => vx13
    | 7 => vx13
    | 9 => ![1389164622483,125918897152,20960835698,664290286]
    | 10 => vx13
    | 12 => vx53
    | 13 => vx13
    | 15 => vx54
    | 16 => ![1956567869397,159306586420,29522270239,462149157]
    | 17 => vx13
    | 18 => ![1383724224123,118305684196,20878747728,667135400]
    | 23 => ![1578100225173,145692283828,23811646650,580764076]
    | 24 => ![1578100225173,143805019588,23811646412,580764076]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(224634500,1138638),rt0,rt0,rt583,rt469,rt470,rt550,rt471,rt0,rt3,rt0,rt1,rt0,rt2,rt1,rt0,rt1,rt3,rt1,rt1,rt780,rt544,rt545,rt163,rt127] [rt37,rt37,rt37,rt37,rt37,rt37,rt37,rt37,rt1,rt2,(306235003,796155),rt100,rt100,rt100,rt1,rt100,rt100,rt100,(306235003,796155),rt100,rt100,rt26,rt26,rt163,rt127],
quote90 11937 59411015665 8080632420 231576223 1099413 202730764 1262918 143251903 1854704 117197297 2296764 [rt2,rt1,rt0,(251148897,989835),rt3,rt472,rt0,rt473,rt0,rt0,rt1,rt2,rt0,rt2,rt0,rt3,rt3,rt0,rt0,rt2,rt781,(202964713,1261085),(125362178,2139900),rt584,rt585] [rt38,rt38,rt38,rt38,rt38,rt38,rt38,rt38,rt2,rt9,rt1,rt101,rt101,rt101,rt1,rt101,rt101,rt101,rt2,rt101,rt101,(116385852,2312354),(116699582,2306326),rt584,rt585],
quote90 11937 55291623984 8034058003 173874708 1502064 173874708 1502064 122861880 2187936 100515804 2702963 [rt2,rt586,(295818605,832779),rt551,rt671,rt474,rt475,rt476,rt0,rt0,rt0,rt2,rt0,rt2,rt0,rt1,rt0,rt3,rt1,rt2,rt782,(201157842,1275953),(124246155,2161341),rt587,rt588] [rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,(265791256,938353),rt2,rt2,rt102,rt102,rt102,rt2,rt102,rt102,rt102,rt1,rt102,rt102,(115434364,2330634),(115660676,2326286),rt587,rt588],
quote90 11937 116672496486 5019723992 157895052 1673930 0 0 0 0 0 0 [rt18,rt1,rt3,rt0,rt0,rt3,rt0,rt68,rt5,rt0,rt1,rt0,rt18,rt0,rt18,rt7,rt7,rt7,rt12,rt3,rt186,rt1,rt277,rt112,rt130] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt3,rt1,rt15,rt15,rt15,rt1,rt15,rt15,rt15,rt3,rt15,rt15,rt26,rt278,rt112,rt130],
quote90 11937 116672496486 5274286907 157895052 1673930 0 0 0 0 0 0 [rt0,rt2,rt1,rt2,rt0,rt134,rt1,rt68,rt3,rt1,rt3,rt2,rt0,rt0,rt0,rt3,rt0,rt0,rt0,rt0,rt186,rt1,rt277,rt112,rt130] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt2,rt2,rt9,rt15,rt15,rt15,rt2,rt15,rt15,rt15,rt2,rt15,rt15,rt26,rt278,rt112,rt130],
quote90 11937 125918026711 4566549411 169410302 1542348 0 0 0 0 0 0 [rt1,rt2,rt5,rt2,rt2,rt1,rt1,rt589,rt3,rt3,rt0,rt5,rt1,rt0,rt2,rt5,rt2,rt0,rt2,rt2,rt783,(208285547,1231019),(128648618,2076760),rt590,rt591] [rt49,rt49,rt49,rt49,rt49,rt49,rt49,rt49,rt2,rt2,rt2,rt103,rt103,rt103,rt1,rt103,rt103,rt103,rt3,rt103,rt103,(115709616,2325346),(119758927,2247550),rt590,rt591],
quote90 11937 116672496486 5380624886 157895052 1673930 0 0 0 0 0 0 [rt3,rt3,rt7,rt3,rt3,rt134,rt0,rt68,rt0,rt12,rt1,rt5,rt1,rt1,rt0,rt0,rt5,rt3,rt1,rt2,rt186,rt0,rt277,rt112,rt130] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt7,rt18,rt12,rt15,rt15,rt15,rt12,rt15,rt15,rt15,rt7,rt15,rt15,rt26,rt278,rt112,rt130],
quote90 11937 129976239250 4211626434 172411763 1514188 0 0 0 0 0 0 [rt5,rt2,rt2,rt2,rt0,rt669,rt2,rt592,rt3,rt0,rt2,rt0,rt2,rt0,rt1,rt1,rt0,rt2,rt0,rt1,rt784,(208736168,1228473),(128926946,2071413),rt593,rt594] [rt50,rt50,rt50,rt50,rt50,rt50,rt50,rt50,rt1,rt0,rt0,rt104,rt104,rt104,rt3,rt104,rt104,rt104,rt0,rt104,rt104,(116797315,2304449),(120018022,2242572),rt593,rt594],
quote90 11937 116672496486 5480913983 157895052 1673930 0 0 0 0 0 0 [rt1,rt1,rt0,rt3,rt1,rt0,rt3,rt68,rt5,rt7,rt7,rt7,rt0,rt5,rt1,rt3,rt7,rt5,rt0,rt0,rt186,rt0,rt277,rt112,rt130] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt3,rt0,rt15,rt15,rt15,rt0,rt15,rt15,rt15,rt0,rt15,rt15,rt26,rt278,rt112,rt130],
quote90 11937 127559043057 4233068309 183111794 1425511 0 0 0 0 0 0 [rt5,rt3,rt18,rt0,rt0,rt1,rt0,rt670,rt0,rt1,rt3,rt1,rt5,rt1,rt7,rt0,rt12,rt5,rt7,rt0,rt785,(210342602,1219396),(129919168,2055605),rt595,rt596] [rt69,rt69,rt69,rt69,rt69,rt69,rt69,rt69,rt5,rt3,rt0,rt105,rt105,rt105,rt1,rt105,rt105,rt105,rt0,rt105,rt105,(116149448,2316895),(120941681,2224827),rt595,rt596],
quote90 0 159305758610 0 202924386 1261313 0 0 0 0 0 0 [rt1,rt1,rt0,rt1,rt9,rt2,rt2,rt597,rt3,rt1,rt0,rt1,rt3,rt2,rt0,rt0,rt3,rt3,rt0,rt2,rt786,(218674125,1172317),(135065175,1978064),rt598,rt599] [rt51,rt51,rt51,rt51,rt51,rt51,rt51,rt51,rt2,rt9,rt2,rt106,rt106,rt106,rt1,rt106,rt106,rt106,rt1,rt106,rt106,(124658337,2153422),(125732097,2132793),rt598,rt599],
quote90 11937 116672496486 5329051653 157895052 1673930 0 0 0 0 0 0 [rt3,rt0,rt3,rt0,rt1,rt134,rt3,rt68,rt12,rt3,rt12,rt1,rt0,rt0,rt0,rt5,rt3,rt3,rt1,rt1,rt186,rt1,rt277,rt112,rt130] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt0,rt0,rt15,rt15,rt15,rt0,rt15,rt15,rt15,rt1,rt15,rt15,rt26,rt278,rt112,rt130],
quote90 11937 118304879587 5245924779 168746847 1549929 0 0 0 0 0 0 [rt1,rt2,rt0,rt2,rt2,rt0,(260984301,955254),rt477,rt0,rt2,rt3,rt1,rt0,rt5,rt2,rt0,rt0,rt0,rt1,rt2,rt787,(208185940,1231582),(128587095,2077942),rt600,rt601] [rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt2,rt1,rt1,rt107,rt107,rt107,rt1,rt107,rt107,rt107,rt2,rt107,rt107,(113467305,2376351),(119701655,2248650),rt600,rt601],
quote90 11937 145691466320 1041337037 192451227 1348110 0 0 0 0 0 0 [rt2,rt2,rt1,rt2,rt1,rt1,rt2,rt144,rt0,rt0,rt0,rt1,rt0,rt1,rt0,rt3,rt2,rt0,rt1,rt2,rt333,rt1,rt435,rt203,rt204] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt1,rt9,rt0,rt25,rt25,rt25,rt2,rt25,rt25,rt25,rt1,rt25,rt25,(121009377,2223526),rt436,rt203,rt204],
quote90 0 143804144519 0 192451227 1348110 0 0 0 0 0 0 [rt2,rt9,rt2,rt9,rt1,rt279,rt1,rt144,rt0,rt1,rt0,rt1,rt0,rt3,rt0,rt0,rt3,rt0,rt0,rt1,rt333,rt602,rt435,rt203,rt204] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt2,rt9,rt0,rt25,rt25,rt25,rt1,rt25,rt25,rt25,rt2,rt25,rt25,(120503529,2233245),rt436,rt203,rt204],
quote90 11937 122988577743 2224356382 192451227 1348110 0 0 0 0 0 0 [rt1,rt2,rt1,rt1,rt1,rt279,rt788,rt144,rt3,rt0,rt1,rt2,rt3,rt2,rt3,rt0,rt1,rt0,rt0,rt1,rt333,rt602,rt435,rt203,rt204] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt1,(315612436,763185),rt2,rt25,rt25,rt25,rt2,rt25,rt25,rt25,rt2,rt25,rt25,(114891066,2342383),rt436,rt203,rt204]]
private theorem success : checkAll pk2_21_21_21_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨20967711011930992,39438706722868320,34794702682671832,47023373707807760,29627374724334228,43348060862908480,41555057392972672,49033418845745520⟩,⟨20967710536480484,36040526333304240,30370064872584260,41979028482349744,26766592486750508,39243620178421720,35304082902254088,44317258406867008⟩,⟨19277446157852792,27763229189017692,27051586401637960,34380198440914564,24632447806854712,32396426682001768,30474572292909676,36834575624411896⟩,⟨11991361114871050,26884871129342440,27051581322381528,33621617729522484,22833396858504396,31592781684089764,30474567213653244,36176254410842080⟩,⟨9525039145984692,24990387910284104,25682464965858184,32077211068384940,20663522441840568,29918550335027620,29350344431303064,34700811189598332⟩,⟨9525031693522788,24990380457822200,22450972349421580,30659838984302864,19397778251213224,29358524425208496,27026381645547888,33393838772822340⟩,⟨7069649011233423,22112294531177564,22450967022411136,29132174619859368,18517350647105512,27090026627313188,26674421757296960,31972190269692516⟩,⟨7069644995591547,22112290515535688,20528298255372048,28254685593132264,17563371495140958,26675211603660012,25227576719755388,31102979948284816⟩,⟨2102639231199070,21468313226208152,18605627582121560,27183881887123300,13394324096740646,25564197314519504,23056658176404468,29758600940803412⟩,⟨2102638484597762,19286264705521316,18605626835520252,26217317275169680,13394323350139338,24192943247605080,23056657429803160,29003451713706452⟩,⟨2102638280617638,19286264501541192,18605626631540128,26217317071189556,13394323146159214,24192943043624956,23056657225823036,29003451509726328⟩,⟨1842551380185284,17158762406991006,18387469081359812,25274911787654268,13394317631342422,22855965541502880,23056651711006244,28267176226426268⟩,⟨1842548624401760,17158759651207482,15629980042047202,22575850648217220,12538628486584294,22433947738718480,21015424393804804,27110261500583024⟩,⟨4845330308,9990044179236272,6661148547099051,16194438577252004,8260196106904835,15384758359826780,14620826173739126,19750968102223544⟩,⟨3961304130,5590385473212135,4440766429149958,10031147941057962,5618476058807142,11275911166988810,10059238526652970,15716673634834638⟩]
private theorem credit : claim92 pk2_21_21_21_0 mn introIndices startCap (flat92 50229463397462480) qs92 = true := by decide +kernel
private theorem amount : price pk2_21_21_21_0 lg 50229463397462480 ≤ 92961714052107952 := by decide +kernel
theorem cert : Cert pk2_21_21_21_0 vx1 92961714052107952 := approve _ lg mn tickets _ success 50229463397462480 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_21_21_21_0 92961714052107952 ≤ 96568070948860651 := by decide +kernel
end pk2_21_21_21_0_v
namespace pk2_21_21_4_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2370830441477,98429491929,35772979021,0],
![1149806904990,156473766408,22204419461,0],
![321776257281,0,0,0],
vx37,
vx0,
vx0,
vx0,
vx0,
![0,0,0,2017996380],
vx0,
![0,0,107590756137,0],
![0,15783897890,0,0],
vx0,
![9500481209319,538109403666,0,0],
![0,13537634548,0,0],
![30506618134902,616624720642,30962751827,0],
vx8] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1578100225171,122989399245,23811646412,580764216]
  | some i => match i.val with
    | 1 => ![339162324930,51041149012,8669967027,546762934]
    | 3 => ![693339279799,59411799342,14014070169,259534836]
    | 4 => ![594651716799,55292408863,12524991364,305435323]
    | 5 => vx14
    | 7 => vx14
    | 9 => ![1389164622481,125918921497,20960835729,664290286]
    | 10 => vx14
    | 12 => ![1413776687450,129977101195,21332201082,651420038]
    | 13 => vx14
    | 15 => ![1501516914450,127559824536,22656095748,612625330]
    | 16 => ![1956567858450,146118770113,29522269595,462149157]
    | 17 => vx14
    | 18 => ![1383724224121,118305687715,20878747723,667135400]
    | 23 => ![1578100225171,136527033793,23811646412,580764076]
    | 24 => ![1578100225171,136527033793,23811646412,580764076]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1,rt0,rt0,rt583,rt469,rt470,rt550,rt471,rt1,rt1,rt0,rt1,rt3,rt1,rt0,rt5,rt3,rt5,rt3,(237805261,1064215),rt780,rt2,rt432,rt200,rt162] [rt37,rt37,rt37,rt37,rt37,rt37,rt37,rt37,(207985360,1232715),rt2,rt2,rt100,rt100,rt100,rt2,rt100,rt100,rt100,rt1,rt100,rt100,rt26,rt26,rt200,rt162],
quote90 11937 59411015665 8080632420 231576223 1099413 202730764 1262918 143251903 1854704 117197297 2296764 [rt3,rt2,rt0,(251148897,989835),rt0,rt472,rt0,rt473,rt5,rt1,rt0,rt2,rt3,rt1,rt2,rt3,rt3,rt3,rt1,(256167813,972188),rt781,rt2,(163313045,1612020),rt790,rt791] [rt38,rt38,rt38,rt38,rt38,rt38,rt38,rt38,rt1,rt1,rt2,rt101,rt101,rt101,rt2,rt101,rt101,rt101,rt2,rt101,rt101,rt792,rt792,rt790,rt791],
quote90 11937 55291623984 8034058003 173874708 1502064 173874708 1502064 122861880 2187936 100515804 2702963 [rt1,rt586,rt1,rt551,rt671,rt474,rt475,rt476,rt0,rt3,rt3,rt2,rt3,rt2,rt3,rt1,rt3,rt0,rt0,rt1,rt782,(262601308,949569),(162197021,1624772),rt793,rt794] [rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt1,rt2,rt2,rt102,rt102,rt102,(323292633,736182),rt102,rt102,rt102,rt1,rt102,rt102,rt795,rt795,rt793,rt794],
quote90 11937 116672496486 5019723992 157895052 1673930 0 0 0 0 0 0 [rt5,rt0,rt3,rt3,rt0,rt0,rt0,rt68,rt5,rt0,rt1,rt3,rt5,rt0,rt3,rt3,rt7,rt7,rt7,rt5,rt186,rt0,rt479,rt187,rt205] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt1,rt0,rt1,rt15,rt15,rt15,rt0,rt15,rt15,rt15,rt3,rt15,rt15,rt26,rt280,rt187,rt205],
quote90 11937 116672496486 5274286907 157895052 1673930 0 0 0 0 0 0 [rt3,(315097937,764994),rt1,rt2,rt2,rt134,(244200896,1028075),rt68,rt3,rt1,rt3,rt1,rt1,rt5,rt1,rt3,rt0,rt0,rt3,rt2,rt186,rt2,rt479,rt187,rt205] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt1,rt2,rt2,rt15,rt15,rt15,rt9,rt15,rt15,rt15,rt1,rt15,rt15,rt26,rt280,rt187,rt205],
quote90 11937 125918026711 4566549411 169410302 1542348 0 0 0 0 0 0 [rt0,rt2,rt0,rt2,rt1,rt668,(262010401,951646),rt589,rt0,rt1,rt5,rt1,rt0,rt0,rt2,rt1,rt2,rt5,rt2,rt1,rt783,rt1,(166599484,1574466),rt796,rt797] [rt49,rt49,rt49,rt49,rt49,rt49,rt49,rt49,rt1,rt9,rt2,rt103,rt103,rt103,rt2,rt103,rt103,rt103,rt3,rt103,rt103,(116300338,2313997),(118141904,2278616),rt796,rt797],
quote90 11937 116672496486 5380624886 157895052 1673930 0 0 0 0 0 0 [rt7,rt0,rt7,rt0,rt3,rt134,rt0,rt68,rt0,rt5,rt0,rt5,rt0,rt1,rt0,rt5,rt1,rt0,rt3,rt1,rt186,rt3,rt3,rt187,rt205] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt12,rt7,rt5,rt15,rt15,rt15,rt3,rt15,rt15,rt15,rt3,rt15,rt15,rt26,rt280,rt187,rt205],
quote90 11937 129976239250 4211626434 172411763 1514188 0 0 0 0 0 0 [rt3,rt1,rt0,rt1,rt3,rt669,rt2,rt592,rt1,rt1,rt1,rt3,rt2,rt1,rt3,rt0,rt3,rt1,rt1,rt0,rt784,rt2,(166877812,1571286),rt798,rt799] [rt50,rt50,rt50,rt50,rt50,rt50,rt50,rt50,rt0,rt1,rt3,rt104,rt104,rt104,rt1,rt104,rt104,rt104,rt1,rt104,rt104,(117584464,2289326),(118339277,2274824),rt798,rt799],
quote90 11937 116672496486 5480913983 157895052 1673930 0 0 0 0 0 0 [rt0,rt5,rt1,rt3,rt5,rt0,rt1,rt68,rt12,rt1,rt3,rt7,rt3,rt180,rt0,rt5,rt5,rt0,rt0,rt0,rt186,rt3,rt479,rt187,rt205] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt3,rt0,rt0,rt15,rt15,rt15,rt1,rt15,rt15,rt15,rt0,rt15,rt15,rt26,rt280,rt187,rt205],
quote90 11937 127559043057 4233068309 183111794 1425511 0 0 0 0 0 0 [rt5,rt0,rt0,rt3,rt1,rt5,rt3,rt670,rt0,rt0,rt1,rt0,rt5,rt1,rt3,rt0,rt18,rt3,rt7,rt3,rt785,rt2,(167870035,1559948),(135009465,1978903),(138914587,1920060)] [rt69,rt69,rt69,rt69,rt69,rt69,rt69,rt69,rt3,rt1,rt0,rt105,rt105,rt105,rt3,rt105,rt105,rt105,rt1,rt105,rt105,(116819599,2304020),(119042899,2261306),(135009465,1978903),(138914587,1920060)],
quote90 11937 146117933426 335025668 202924386 1261313 0 0 0 0 0 0 [rt2,rt2,rt0,rt2,rt2,rt1,rt1,rt597,rt0,rt3,rt3,rt1,rt0,rt2,rt3,rt5,rt0,rt0,rt0,rt2,rt786,rt2,(173016042,1509180),rt800,rt801] [rt51,rt51,rt51,rt51,rt51,rt51,rt51,rt51,(288916962,857044),rt2,rt2,rt106,rt106,rt106,rt9,rt106,rt106,rt106,rt2,rt106,rt106,rt802,rt802,rt800,rt801],
quote90 11937 116672496486 5329051653 157895052 1673930 0 0 0 0 0 0 [rt1,rt3,rt0,rt1,rt0,rt134,rt0,rt68,rt7,rt1,rt5,rt1,rt0,rt5,rt3,rt7,rt3,rt1,rt0,rt0,rt186,rt3,rt479,rt187,rt205] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt5,rt1,rt1,rt15,rt15,rt15,rt0,rt15,rt15,rt15,rt0,rt15,rt15,rt26,rt280,rt187,rt205],
quote90 11937 118304879587 5245924779 168746847 1549929 0 0 0 0 0 0 [rt3,rt2,rt1,rt1,rt2,rt552,rt2,rt477,rt0,rt2,rt0,rt3,rt0,rt3,rt2,rt3,rt0,rt1,rt2,rt1,rt787,rt1,(166537962,1575169),rt803,rt804] [rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt2,rt2,rt1,rt107,rt107,rt107,rt2,rt107,rt107,rt107,rt1,rt107,rt107,(113603567,2373100),(118098276,2279454),rt803,rt804],
quote90 11937 136526212290 1546497523 192451227 1348110 0 0 0 0 0 0 [rt2,rt0,rt2,rt2,rt2,rt1,rt2,rt144,rt0,rt1,rt1,rt2,rt1,rt2,rt0,rt0,rt0,rt0,rt5,(264840527,941696),rt333,rt2,rt603,rt334,rt335] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt2,rt9,rt2,rt25,rt25,rt25,rt1,rt25,rt25,rt25,rt9,rt25,rt25,rt344,rt344,rt334,rt335],
quote90 8517 136526212290 154698487 192451227 1348110 0 0 0 0 0 0 [rt2,rt1,rt2,rt1,rt2,rt1,rt2,rt144,rt0,rt2,rt1,rt2,rt0,rt0,rt0,rt3,rt0,rt3,rt0,rt2,rt333,rt2,rt603,rt334,rt335] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt2,rt2,rt9,rt25,rt25,rt25,rt2,rt25,rt25,rt25,rt9,rt25,rt25,rt344,rt344,rt334,rt335],
quote90 11937 122988577743 3282310445 192451227 1348110 0 0 0 0 0 0 [rt3,rt2,rt3,rt2,rt2,rt279,rt1,rt144,rt0,rt3,rt0,rt2,rt0,rt2,rt1,rt1,rt2,rt3,rt0,rt1,rt333,rt2,rt603,rt334,rt335] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt2,rt1,rt1,rt25,rt25,rt25,rt1,rt25,rt25,rt25,rt2,rt25,rt25,(115373383,2331805),rt344,rt334,rt335]]
private theorem success : checkAll pk2_21_21_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22954335947084736,41425331658022064,36781327617825584,49009998642961504,31613999659487976,45334685798062232,43541682328126424,51020043780899272⟩,⟨22954335471645656,38027151268469416,32356689807749428,43965653417514920,28753217421915684,41230245113586896,37290707837419264,46303883342032192⟩,⟨21264071094799796,29749854125964696,29038211338584960,36366823377861576,26619072743801720,34383051618948772,32461197229856668,38821200561358912⟩,⟨13977984968258104,28871494982729480,29038205175768568,35608241582909532,24820020711891448,33579405537476808,32461191067040276,38162878264229128⟩,⟨11511661847225158,26977010611524560,27669087667098640,34063833769625396,22650145143081028,31905173036268076,31336967132543516,36687433890838784⟩,⟨11511652589767498,26977001354066900,24437593245666284,32646459880547568,21384399147457928,31345145321453196,29013002541792568,35380459669067060⟩,⟨9056268770601324,24098914290545440,24437586781779020,31118794379227244,20503970406473412,29076646386681068,28661041516664824,33958810029060408⟩,⟨9056264905258916,24098910425203032,22514918165039400,30241305502799612,19549991404808328,28661831513327360,27214196629422728,33089599857952176⟩,⟨4089257850177687,23454931845186768,20592246201100180,29170500506101916,15380942715719268,27550815933498116,25043276795383068,31745219559782036⟩,⟨4089257103582911,21272883324506464,20592245454505404,28203935894154836,15380941969124492,26179561866590224,25043276048788292,30990070332691600⟩,⟨4089256948374287,21272883169297840,20592245299296780,28203935738946212,15380941813915868,26179561711381600,25043275893579668,30990070177482976⟩,⟨3829168881704484,19145379908510208,20374086582879016,27261529289173472,15380935132861628,24842583043022080,25043269212525428,30253793727945468⟩,⟨3829165846238460,19145376873044184,17616597263883904,24562467870053916,14525245708421002,24420564960555176,23002041615641496,29096878722419720⟩,⟨3829165439924517,12468644878981328,6826867246363968,18181055827581200,10246813357234040,17371375610155980,16607443424068328,21737585352552744⟩,⟨3038537142,5844025067174580,5280044893708669,11124066922346106,6512173848875082,12423249473786184,11792215704046608,17703291328957710⟩]
private theorem credit : claim92 pk2_21_21_4_0 mn introIndices startCap (flat92 52216100504829552) qs92 = true := by decide +kernel
private theorem amount : price pk2_21_21_4_0 lg 52216100504829552 ≤ 95997703638359171 := by decide +kernel
theorem cert : Cert pk2_21_21_4_0 vx1 95997703638359171 := approve _ lg mn tickets _ success 52216100504829552 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_21_21_4_0 95997703638359171 ≤ 99785871794967238 := by decide +kernel
end pk2_21_21_4_0_v
namespace pk2_21_5_0_0_v
private def lg : Ledger := ⟨vx1,vx6,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3817216597511,106162060519,43702682424,0],
vx0,
vx0,
![0,121113453647,0,906287514],
vx0,
vx0,
vx0,
vx0,
![0,632887678636,55111822238,0],
vx0,
vx0,
vx0,
vx0,
![12571809467091,0,72169456015,2089391538],
![0,16157288247,37489464380,0],
![29799712010230,410543590503,0,0],
vx55] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2079830228298,135226641871,23811651375,580764664]
  | some i => match i.val with
    | 1 => ![339162325373,51041099859,8669967031,546762984]
    | 3 => ![738601170142,59411246451,13243075859,259539130]
    | 4 => ![919784436352,67937137689,16544308683,204205064]
    | 5 => vx15
    | 7 => vx15
    | 9 => ![1812563279358,132296578814,24508521650,671536524]
    | 10 => vx15
    | 12 => ![1824266748718,146775642002,20885748050,666892902]
    | 13 => vx15
    | 15 => ![1904733781698,148226568282,23945085866,637254584]
    | 16 => ![2680876869977,162221638150,29242604072,466363102]
    | 17 => vx15
    | 18 => ![1809221468208,139617817098,20713496720,672862692]
    | 23 => ![2079830228298,151383930118,23811651213,580764076]
    | 24 => ![2079830228298,151383930118,23811651213,580764076]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt5,rt0,rt0,(171672133,1520318),rt789,rt546,rt572,rt547,rt1,rt1,rt0,rt1,rt0,rt1,rt2,rt1,rt3,rt1,rt0,rt1,rt760,rt1,(196529113,1314314),rt184,rt142] [rt44,rt44,rt44,rt44,rt44,rt44,rt44,rt44,rt276,rt1,rt276,rt92,rt92,rt92,rt276,rt92,rt92,rt92,rt276,rt92,rt92,rt164,rt164,rt184,rt142],
quote90 11937 59410463919 8080643165 246693760 1013989 200652611 1280141 152603536 1734395 117195308 2296802 [rt0,rt2,rt0,rt1,rt1,rt548,rt3,rt549,rt1,rt1,rt3,rt0,rt3,rt1,rt0,rt1,rt0,rt0,rt3,(269924607,923820),rt761,rt1,(201046221,1276879),rt604,rt605] [rt45,rt45,rt45,rt45,rt45,rt45,rt45,rt45,rt3,rt1,rt0,rt93,rt93,rt93,rt0,rt93,rt93,rt93,rt1,rt93,rt93,(119172243,2258821),(119172243,2258821),rt604,rt605],
quote90 11937 67936353420 7761063796 250671290 991514 250671290 991514 190038077 1368109 146409758 1807120 [rt2,rt1,rt1,(290980340,849790),(263078121,947892),(193986867,1335383),rt0,(118547516,2270824),rt2,rt3,rt1,rt1,rt3,rt0,rt5,rt1,rt0,rt1,rt1,rt1,(102704914,2639465),rt2,(203095155,1260348),(142177995,1870886),(143014854,1858275)] [rt480,rt480,rt480,rt480,rt480,rt480,rt480,rt480,rt5,rt3,rt1,rt481,rt481,rt481,rt0,rt481,rt481,rt481,rt2,rt481,rt481,(120386770,2235488),(120386770,2235488),(142177995,1870886),(143014854,1858275)],
quote90 11937 131725413271 4485184059 165559930 1586345 0 0 0 0 0 0 [rt3,rt1,rt5,rt0,rt0,rt5,rt0,rt78,rt3,rt0,rt5,rt3,rt18,rt0,rt5,rt0,rt7,rt5,rt5,rt1,rt185,rt0,(204634344,1251651),rt113,rt131] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt0,rt0,rt14,rt14,rt14,rt0,rt14,rt14,rt14,rt5,rt14,rt14,rt164,rt672,rt113,rt131],
quote90 11937 131725413271 4771327800 165559930 1586345 0 0 0 0 0 0 [rt0,rt2,rt0,rt1,rt2,rt165,rt1,rt78,rt0,rt0,rt3,rt1,rt0,rt1,rt0,rt0,rt0,rt0,rt3,rt2,rt185,rt2,(204634344,1251651),rt113,rt131] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt2,rt2,rt2,rt14,rt14,rt14,rt1,rt14,rt14,rt14,rt2,rt14,rt14,rt164,rt672,rt113,rt131],
quote90 11937 132295694275 4333975687 207699265 1234332 0 0 0 0 0 0 [rt3,rt2,rt3,rt9,rt9,rt573,rt2,rt574,rt3,rt2,rt3,rt2,rt0,rt2,rt2,rt3,rt2,rt3,rt2,rt1,rt763,rt2,rt1,rt606,rt607] [rt48,rt48,rt48,rt48,rt48,rt48,rt48,rt48,rt2,rt2,rt1,rt94,rt94,rt94,(285196546,870125),rt94,rt94,rt94,rt2,rt94,rt94,(116706685,2306190),(122010921,2204284),rt606,rt607],
quote90 11937 131725413271 4890857965 165559930 1586345 0 0 0 0 0 0 [rt7,rt0,rt7,rt0,rt0,rt165,rt0,rt78,rt1,rt18,rt1,rt18,rt3,rt0,rt3,rt5,rt0,rt5,rt3,rt1,rt185,rt3,(204634344,1251651),rt113,rt131] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt5,rt18,rt5,rt14,rt14,rt14,rt18,rt14,rt14,rt14,rt3,rt14,rt14,rt164,rt672,rt113,rt131],
quote90 11937 146774807913 3573216647 176997794 1476181 0 0 0 0 0 0 [rt0,rt2,rt2,rt1,rt3,(210967090,1215867),rt2,rt764,rt0,rt3,rt1,rt3,rt9,rt3,rt0,rt1,rt0,rt2,rt0,rt2,rt765,rt2,(205967484,1244118),(142934132,1859492),(143532154,1850481)] [rt95,rt95,rt95,rt95,rt95,rt95,rt95,rt95,rt2,rt2,rt0,rt96,rt96,rt96,rt2,rt96,rt96,rt96,(285789427,868041),rt96,rt96,(122089373,2202777),(122089373,2202777),(142934132,1859492),(143532154,1850481)],
quote90 11937 131725413271 5003588829 165559930 1586345 0 0 0 0 0 0 [rt3,rt0,rt1,rt1,rt3,rt0,rt1,rt78,rt5,rt0,rt18,rt3,rt1,rt5,rt0,rt5,rt7,rt5,rt0,rt0,rt185,rt0,rt3,rt113,rt131] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt1,rt1,rt3,rt14,rt14,rt14,rt1,rt14,rt14,rt14,rt3,rt14,rt14,rt164,rt672,rt113,rt131],
quote90 11937 148225749891 3436647610 202924386 1261313 0 0 0 0 0 0 [rt18,rt0,rt7,rt0,rt3,rt1,rt0,(147809120,1789180),rt0,rt3,rt1,rt0,rt7,rt0,rt5,rt3,rt7,rt18,rt18,rt1,(109080949,2481002),rt2,(206877456,1238976),(143173682,1855882),(143696038,1848011)] [rt482,rt482,rt482,rt482,rt482,rt482,rt482,rt482,rt0,rt0,rt3,rt483,rt483,rt483,rt0,rt483,rt483,rt483,rt0,rt483,rt483,(122628768,2192414),(122628768,2192414),(143173682,1855882),(143696038,1848011)],
quote90 0 162220782860 0 247818608 1007633 0 0 0 0 0 0 [rt1,rt1,rt3,rt9,rt2,rt2,rt9,(180509850,1447075),rt1,rt1,rt1,rt3,rt1,rt1,rt0,rt1,rt0,rt0,rt1,rt1,(123877025,2168433),rt0,rt1,(145484250,1821066),(145276778,1824192)] [rt135,rt135,rt135,rt135,rt135,rt135,rt135,rt135,rt0,rt3,rt0,rt143,rt143,rt143,rt0,rt143,rt143,rt143,rt2,rt143,rt143,(127831496,2092459),(127831496,2092459),(145484250,1821066),(145276778,1824192)],
quote90 11937 131725413271 4832886607 165559930 1586345 0 0 0 0 0 0 [rt3,rt3,rt3,rt1,rt1,rt165,rt1,rt78,rt3,rt0,rt5,rt1,rt3,rt1,rt0,rt7,rt1,rt0,rt3,rt2,rt185,rt0,rt1,rt113,rt131] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt3,rt3,rt5,rt14,rt14,rt14,rt1,rt14,rt14,rt14,rt1,rt14,rt14,rt164,rt672,rt113,rt131],
quote90 11937 139617024667 4538365119 175538037 1488279 0 0 0 0 0 0 [rt0,rt2,rt5,rt1,rt2,(209227178,1225698),(258918663,962516),rt767,rt9,rt1,rt3,rt2,rt1,rt2,rt1,rt3,rt3,rt0,rt5,rt1,rt768,rt1,(205797342,1245079),(142889343,1860167),(143501512,1850942)] [rt98,rt98,rt98,rt98,rt98,rt98,rt98,rt98,rt769,rt2,rt2,rt99,rt99,rt99,rt769,rt99,rt99,rt99,rt0,rt99,rt99,(119428429,2253899),(121988519,2204715),(142889343,1860167),(143501512,1850942)],
quote90 11937 151383002937 727637123 201793583 1270685 0 0 0 0 0 0 [rt2,rt9,rt2,rt2,rt2,rt214,rt2,rt166,rt2,rt3,rt0,rt1,rt0,rt0,rt3,rt2,rt0,rt0,rt0,rt2,rt332,rt2,(208857557,1227787),rt206,rt207] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt0,rt5,rt0,rt24,rt24,rt24,rt0,rt24,rt24,rt24,rt582,rt24,rt24,rt673,rt673,rt206,rt207],
quote90 0 151383002937 0 201793583 1270685 0 0 0 0 0 0 [rt1,rt2,rt9,rt2,(326186959,726005),rt214,rt1,rt166,rt1,rt0,rt2,rt3,rt3,rt0,rt0,rt1,rt3,rt0,rt3,rt2,rt332,rt2,rt1,rt206,rt207] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt1,rt582,rt1,rt24,rt24,rt24,rt1,rt24,rt24,rt24,rt1,rt24,rt24,rt673,rt673,rt206,rt207],
quote90 11937 135225714690 2702708722 201793583 1270685 0 0 0 0 0 0 [rt5,rt2,rt0,rt2,rt2,rt214,rt2,rt166,rt1,rt3,rt2,rt0,rt0,rt3,rt1,rt2,rt1,rt3,rt1,rt2,rt332,(307733897,790885),(208857557,1227787),rt206,rt207] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt1,rt0,rt0,rt24,rt24,rt24,rt1,rt24,rt24,rt24,rt2,rt24,rt24,(117795936,2285263),rt673,rt206,rt207]]
private theorem success : checkAll pk2_21_5_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨27965176669706748,46436172380644072,41792168340447592,54020839365583520,36624840382109984,50345526520684240,48552523050748432,56030884503521280⟩,⟨27965176256612132,43037992053435888,37367530592715904,48976494202481392,33764058206882156,46241085898553360,42301548622385736,51314724126998656⟩,⟨15236440104654048,33970619433365320,34049052252771840,41377664292048432,30714588086009764,39311866109863368,37472038144043544,43832041475545784⟩,⟨15236426359813992,32031453793097252,33949838137406064,40619074915072728,27550901155339412,38421958674834952,37472024399203488,43173711596392336⟩,⟨12448426979327628,29895085376883776,32248604251782872,38872937691319896,25035885917278668,36310144513208048,36129121591660392,41642011010193328⟩,⟨12448419014667412,29895077412223560,28288560832631608,37077359263772456,23605484891487652,35581152555783712,33271613576272448,40178099009503832⟩,⟨9948133086658640,26648263332746364,28288546410098724,35441761276699912,22747234632276288,32836773325616488,32888287404228728,38627332657360848⟩,⟨9948132856225580,26648263102313304,25995994514235656,34342573803272660,21680642606375088,32321063929110916,31151933822046120,37606767618194160⟩,⟨4490231358053739,25471956904214124,23703426564790624,33033123582897652,17082289850004852,30887380010349764,28628328902983280,36030200630468336⟩,⟨4490231037794883,23107818494247056,23703426244531768,31981889795809836,17082289529745996,29331876573432324,28628328582724424,35196186594436524⟩,⟨4490230622604723,23107818079056896,23703425829341608,31981889380619676,17082289114555836,29331876158242164,28628328167534264,35196186179246364⟩,⟨3833263615328309,20802768618517932,23703411006268152,30956921927387980,17080485399542366,27815245796426592,28628313344460808,34383007983294268⟩,⟨3833261758340989,20802766761530612,20391717917457524,27550464795695512,16099207854835486,27295801185520112,26236121231528104,32990318509268012⟩,⟨3833261417626989,10090792223722098,13768335113096908,20313759645341976,11192829075523688,19169055720266148,18816147369320996,24457313658139896⟩,⟨8978102820,6097780725278955,6199753591123870,12297525338300004,7406263458175576,13571088815035168,13606008071196626,19770833428056216⟩]
private theorem credit : claim92 pk2_21_5_0_0 mn introIndices startCap (flat92 57226930555995920) qs92 = true := by decide +kernel
private theorem amount : price pk2_21_5_0_0 lg 57226930555995920 ≤ 107390675644289058 := by decide +kernel
theorem cert : Cert pk2_21_5_0_0 vx1 107390675644289058 := approve _ lg mn tickets _ success 57226930555995920 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_21_5_0_0 107390675644289058 ≤ 111178843800897125 := by decide +kernel
end pk2_21_5_0_0_v
namespace pk2_21_5_4_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3520637346466,298192484192,53122181887,0],
![321776257281,0,0,0],
![0,0,117960415563,0],
vx37,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,0,1913684225],
vx0,
![12791888615381,577023625394,0,0],
![0,9923916691,37489464381,0],
![29799712010230,553818888804,0,0],
vx35] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1578100225172,122989406982,23811646412,580764426]
  | some i => match i.val with
    | 1 => ![339162323400,51041092863,8669967027,546762934]
    | 3 => ![693339279800,59411799342,14014070169,259534836]
    | 4 => ![594651716800,55292408863,12524991364,305435323]
    | 5 => vx16
    | 7 => vx16
    | 9 => ![1389164622482,125918808970,20960835813,664290286]
    | 10 => vx16
    | 12 => ![1413776687451,128743658086,21332201082,651420038]
    | 13 => vx16
    | 15 => ![1501516914451,127559896062,22656095748,612625330]
    | 16 => ![1956567859432,138531034546,29522269556,462149157]
    | 17 => vx16
    | 18 => ![1383724224122,118305724702,20878747706,667135400]
    | 23 => ![1578100225172,131706717154,23811646412,580764076]
    | 24 => ![1578100225172,131706717154,23811646412,580764076]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt0,rt1,rt5,rt469,rt470,rt550,rt471,rt5,rt2,rt3,rt1,rt2,rt0,rt1,rt1,rt0,rt3,rt1,rt1,rt780,rt2,(196529113,1314314),rt184,rt142] [rt37,rt37,rt37,rt37,rt37,rt37,rt37,rt37,rt1,rt1,rt1,rt100,rt100,rt100,rt2,rt100,rt100,rt100,rt2,rt100,rt100,rt164,rt164,rt184,rt142],
quote90 11937 59411015665 8080632420 231576223 1099413 202730764 1262918 143251903 1854704 117197297 2296764 [rt3,(267352056,932865),rt3,rt2,rt0,rt472,rt5,rt473,rt0,rt5,rt5,rt2,rt0,rt9,rt0,rt1,rt3,rt3,rt1,rt2,rt781,rt1,(200534371,1281120),(141503870,1881043),(142553663,1865225)] [rt38,rt38,rt38,rt38,rt38,rt38,rt38,rt38,rt1,rt2,rt9,rt101,rt101,rt101,rt2,rt101,rt101,rt101,rt2,rt101,rt101,(118868838,2264650),(118868838,2264650),(141503870,1881043),(142553663,1865225)],
quote90 11937 55291623984 8034058003 173874708 1502064 173874708 1502064 122861880 2187936 100515804 2702963 [rt1,rt0,rt1,rt551,rt671,rt474,rt475,rt476,rt0,rt1,rt3,rt2,rt0,rt9,rt0,rt5,rt0,rt3,rt5,rt2,rt782,rt2,(199418347,1290370),(141210078,1885470),(142352670,1868253)] [rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt2,rt2,(323292633,736182),rt102,rt102,rt102,rt1,rt102,rt102,rt102,rt1,rt102,rt102,(118207304,2277360),(118207304,2277360),(141210078,1885470),(142352670,1868253)],
quote90 11937 116672496486 5019723992 157895052 1673930 0 0 0 0 0 0 [rt7,rt0,rt0,rt1,rt0,rt0,rt3,rt68,rt18,rt0,rt1,rt1,rt5,rt1,rt12,rt3,rt12,rt12,rt18,rt1,rt186,rt0,rt805,rt352,rt353] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt1,rt0,rt15,rt15,rt15,rt0,rt15,rt15,rt15,rt5,rt15,rt15,rt164,rt674,rt352,rt353],
quote90 11937 116672496486 5274286907 157895052 1673930 0 0 0 0 0 0 [rt0,rt1,rt1,rt1,rt2,rt134,rt1,rt68,rt1,rt3,rt0,rt2,rt5,rt5,rt1,rt0,rt0,rt0,rt3,(266339331,936426),rt186,rt2,rt805,rt352,rt353] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt2,rt2,rt2,rt15,rt15,rt15,rt1,rt15,rt15,rt15,rt1,rt15,rt15,rt164,rt674,rt352,rt353],
quote90 11937 125918026711 4566549411 169410302 1542348 0 0 0 0 0 0 [rt0,rt9,rt1,rt2,rt2,rt668,rt1,rt589,rt0,rt0,rt0,rt0,rt0,rt0,rt2,rt1,rt2,rt3,rt9,rt2,rt783,rt2,(203820810,1256248),(142369023,1868007),(143145543,1856306)] [rt49,rt49,rt49,rt49,rt49,rt49,rt49,rt49,rt9,rt2,rt2,rt103,rt103,rt103,rt2,rt103,rt103,rt103,rt3,rt103,rt103,(119931755,2244229),(120816909,2227224),(142369023,1868007),(143145543,1856306)],
quote90 11937 116672496486 5380624886 157895052 1673930 0 0 0 0 0 0 [rt18,rt1,rt18,rt0,rt0,rt134,rt0,rt68,rt0,rt7,rt1,rt7,rt5,rt0,rt5,rt0,rt0,rt3,rt3,rt1,rt186,rt1,rt805,rt352,rt353] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt7,rt12,rt5,rt15,rt15,rt15,rt3,rt15,rt15,rt15,rt18,rt15,rt15,rt164,rt674,rt352,rt353],
quote90 11937 128742831096 4258500656 172411763 1514188 0 0 0 0 0 0 [rt0,rt2,rt2,rt2,rt5,rt669,rt1,rt592,rt3,rt1,rt1,rt0,rt2,rt0,rt0,rt3,rt0,rt2,rt0,rt5,rt784,rt1,(204099138,1254675),(142442292,1866903),(143195670,1855551)] [rt50,rt50,rt50,rt50,rt50,rt50,rt50,rt50,rt1,rt1,rt1,rt104,rt104,rt104,rt0,rt104,rt104,rt104,rt1,rt104,rt104,(120981891,2224054),(120981891,2224054),(142442292,1866903),(143195670,1855551)],
quote90 11937 116672496486 5480913983 157895052 1673930 0 0 0 0 0 0 [rt1,rt0,rt5,rt1,rt0,rt3,rt3,rt68,rt12,rt3,rt7,rt18,rt1,rt7,rt1,rt180,rt7,rt0,rt0,rt0,rt186,rt1,rt3,rt352,rt353] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt0,rt0,rt15,rt15,rt15,rt0,rt15,rt15,rt15,rt3,rt15,rt15,rt164,rt674,rt352,rt353],
quote90 11937 127559043057 4233068309 183111794 1425511 0 0 0 0 0 0 [rt3,rt3,rt7,rt3,rt3,rt1,rt0,rt670,rt0,rt3,rt1,rt0,rt3,rt1,rt5,rt0,rt18,rt7,rt3,rt2,rt785,rt2,(205091361,1249068),(142703494,1862967),(143374367,1852858)] [rt69,rt69,rt69,rt69,rt69,rt69,rt69,rt69,rt0,rt5,rt3,rt105,rt105,rt105,rt3,rt105,rt105,rt105,rt3,rt105,rt105,(120541812,2232509),(121570041,2212755),(142703494,1862967),(143374367,1852858)],
quote90 11937 138530181043 787599707 238605832 1059691 0 0 0 0 0 0 [rt0,rt2,rt0,rt2,rt2,rt2,rt2,rt597,rt3,rt0,rt1,rt2,rt0,rt2,rt1,rt1,rt0,rt1,rt0,rt2,rt786,(316911235,758618),(210237368,1219990),(144058175,1842554),(144301151,1838893)] [rt51,rt51,rt51,rt51,rt51,rt51,rt51,rt51,rt2,rt2,rt2,rt106,rt106,rt106,rt1,rt106,rt106,rt106,rt2,rt106,rt106,(124620391,2154151),(124620391,2154151),(144058175,1842554),(144301151,1838893)],
quote90 11937 116672496486 5329051653 157895052 1673930 0 0 0 0 0 0 [rt1,rt1,rt0,rt3,rt1,rt134,rt3,rt68,rt5,rt7,rt7,rt3,rt0,rt0,rt1,rt3,rt0,rt5,rt0,rt0,rt186,rt0,rt805,rt352,rt353] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt3,rt0,rt15,rt15,rt15,rt0,rt15,rt15,rt15,rt0,rt15,rt15,rt164,rt674,rt352,rt353],
quote90 11937 118304879587 5245924779 168746847 1549929 0 0 0 0 0 0 [rt1,rt1,rt5,rt2,rt2,rt552,rt2,rt477,rt0,rt2,rt3,rt1,rt0,rt1,rt2,rt0,rt3,rt0,rt2,rt2,rt787,rt2,(203759288,1256595),(142352827,1868251),(143134463,1856473)] [rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt1,rt1,rt2,rt107,rt107,rt107,rt2,rt107,rt107,rt107,rt2,rt107,rt107,(117101527,2298604),(120780441,2227924),(142352827,1868251),(143134463,1856473)],
quote90 11937 131705834376 1812181861 192451227 1348110 0 0 0 0 0 0 [rt1,rt1,rt2,rt1,(326186894,726006),rt279,rt2,rt144,rt3,rt1,rt0,rt1,rt3,rt2,rt0,rt0,rt3,rt3,rt0,rt2,rt333,rt2,rt1,rt608,rt609] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt2,rt9,rt2,rt25,rt25,rt25,rt1,rt25,rt25,rt25,rt1,rt25,rt25,rt675,rt675,rt608,rt609],
quote90 11937 131705834376 443807187 192451227 1348110 0 0 0 0 0 0 [rt1,rt2,rt1,rt2,(326186894,726006),rt279,rt1,rt144,rt3,rt1,rt3,rt9,rt0,rt0,rt0,rt1,rt3,rt3,rt1,(281030364,884773),rt333,(307889713,790337),(205957414,1244175),rt608,rt609] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt2,rt2,rt2,rt25,rt25,rt25,rt2,rt25,rt25,rt25,rt2,rt25,rt25,rt675,rt675,rt608,rt609],
quote90 11937 122988577743 3282310445 192451227 1348110 0 0 0 0 0 0 [rt1,rt2,rt0,rt2,rt2,rt0,rt788,rt144,rt0,rt0,rt3,rt2,rt0,rt0,rt1,rt0,rt0,rt0,rt3,rt2,rt333,rt2,(205957414,1244175),rt608,rt609] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt2,rt1,rt1,rt25,rt25,rt25,rt1,rt25,rt25,rt25,rt2,rt25,rt25,(118842717,2265152),rt675,rt608,rt609]]
private theorem success : checkAll pk2_21_5_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22954342563809576,41425338274746904,36781334234550416,49010005259686344,31614006276212816,45334692414787072,43541688944851264,51020050397624112⟩,⟨22954342088364784,38027157885188544,32356696424468556,43965660034234040,28753224038634872,41230251730306016,37290714454138384,46303889958751312⟩,⟨21264077711517228,29749860742682128,29038217955302380,36366829994578976,26619079360519192,34383058235666200,32461203846574092,38821207178076336⟩,⟨13977989017748184,28871499032219568,29038209225258644,35608245632399596,24820024761381528,33579409586966896,32461195116530356,38162882313719208⟩,⟨11511663166987696,26977011931287108,27669088986861180,34063835089387928,22650146462843572,31905174356030632,31336968452306060,36687435210601328⟩,⟨11511662178193652,26977010942493064,24437602834092440,32646469468973720,21384408735884088,31345154909879368,29013012130218732,35380469257493216⟩,⟨9056275665479462,24098921185423592,24437593676657160,31118801274105384,20503977301351552,29076653281559216,28661048411542968,33958816923938544⟩,⟨9056274906099586,24098920426043716,22514928165880072,30241315503640280,19550001405648996,28661841514168040,27214206630263404,33089609858792852⟩,⟨4089264793055523,23454938788064608,20592253143978012,29170507448979752,15380949658597104,27550822876375956,25043283738260904,31745226502659872⟩,⟨4089263307255931,21272889528179488,20592251658178420,28203942097827856,15380948172797512,26179568070263248,25043282252461312,30990076536364620⟩,⟨4089263151980751,21272889372904308,20592251502903240,28203941942552676,15380948017522332,26179567914988068,25043282097186132,30990076381089440⟩,⟨3829172322197472,19145383349003200,20374090023372004,27261532729666460,15380938573354616,24842586483515072,25043272653018416,30253797168438456⟩,⟨3829166334173896,19145377360979624,17616597751819340,24562468357989352,14525246196356436,24420565448490616,23002042103576936,29096879210355156⟩,⟨3829165927857996,9584012608396464,12101624778445262,18181056315514684,10246813845167518,17371376098089460,16607443912001806,21737585840486224⟩,⟨3800707744,5844025829345182,5280045655879271,11124067684516708,6512174611045684,12423250235956786,11792216466217210,17703292091128312⟩]
private theorem credit : claim92 pk2_21_5_4_0 mn introIndices startCap (flat92 52216094574357120) qs92 = true := by decide +kernel
private theorem amount : price pk2_21_5_4_0 lg 52216094574357120 ≤ 97980095808200415 := by decide +kernel
theorem cert : Cert pk2_21_5_4_0 vx1 97980095808200415 := approve _ lg mn tickets _ success 52216094574357120 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_21_5_4_0 97980095808200415 ≤ 101768263964808482 := by decide +kernel
end pk2_21_5_4_0_v
namespace pk2_24_16_0_0_v
private def lg : Ledger := ⟨vx1,vx39,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3069210366291,55679750135,22297850804,0],
vx0,
![0,0,15133108037,0],
![0,101865421481,0,602139071],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,15836930792,127479024486,0],
![9381465802185,617910366999,0,2319456646],
![0,459250902934,30962751827,0],
![30506618134902,0,0,0],
![22856032845581,188415542742,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![4030791126132,168026049573,29283777572,465744354]
  | some i => match i.val with
    | 1 => ![339162333973,51041095206,8669967033,546762889]
    | 3 => ![807376626430,56765299641,12071549533,286428045]
    | 4 => ![1471964133801,52578385776,19235937740,354778694]
    | 5 => vx17
    | 7 => vx17
    | 9 => ![3253344562542,169375611108,24316223360,584964060]
    | 10 => vx17
    | 12 => ![3264698068409,169551190517,24816463876,582996278]
    | 13 => vx17
    | 15 => ![3524760514362,173939854151,27609123431,537919674]
    | 16 => ![4571172948701,188546100274,34241282066,406586554]
    | 17 => vx17
    | 18 => ![3349495537041,169652651615,24491189653,568298368]
    | 23 => ![4030791126132,178591920707,29283777572,465744354]
    | 24 => ![4021734930041,178459809561,29217984121,467007309]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,(191772509,1353735),rt0,(180149929,1450058),rt806,rt807,(148623689,1779872),rt808,rt1,rt0,rt0,rt0,rt9,rt0,rt1,rt0,rt1,rt1,rt2,(116049030,2318825),(89709533,3044603),rt1,rt432,rt200,rt162] [rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt354,rt354,rt354,rt224,rt224,rt224,rt354,rt224,rt224,rt224,rt354,rt224,rt224,rt26,rt26,rt200,rt162],
quote90 11937 56764515659 8132172223 236696988 1070477 182902212 1427248 154763391 1709715 106827818 2534757 [rt0,rt0,rt3,rt809,rt0,rt810,rt0,rt811,rt1,rt5,rt2,rt3,rt1,rt1,rt0,rt2,rt0,rt1,rt0,(124052754,2165057),(98635381,2757507),rt1,(164602652,1597284),rt812,rt813] [rt108,rt108,rt108,rt108,rt108,rt108,rt108,rt108,rt355,rt355,rt355,rt225,rt225,rt225,rt355,rt225,rt225,rt225,rt355,rt225,rt225,(115144625,2336334),(116725876,2305821),rt812,rt813],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt2,rt1,rt1,rt2,rt2,(226826904,1126249),rt2,rt814,rt0,rt5,rt2,rt3,rt2,rt0,rt3,rt0,rt0,rt1,rt0,(140910138,1889990),(111304807,2427944),rt2,(172118229,1516621),(136127798,1962052),(139679677,1908531)] [rt226,rt226,rt226,rt226,rt226,rt226,rt226,rt226,rt356,rt356,rt356,rt227,rt227,rt227,rt356,rt227,rt227,rt227,rt356,rt227,rt227,rt571,(122055451,2203429),(136127798,1962052),(139679677,1908531)],
quote90 11937 165166312335 3297673611 183548171 1421895 0 0 0 0 0 0 [rt5,rt1,rt0,rt3,rt3,rt1,rt1,rt47,rt7,rt3,rt1,rt1,rt3,rt5,rt0,rt7,rt7,rt5,rt18,rt357,rt7,rt3,rt484,rt188,rt189] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt109,rt5,rt0,rt27,rt27,rt27,rt109,rt27,rt27,rt27,rt0,rt27,rt27,rt358,rt359,rt188,rt189],
quote90 11937 165166312335 3653975928 183548171 1421895 0 0 0 0 0 0 [rt1,rt1,rt5,rt2,rt1,rt190,rt2,rt47,rt1,rt1,rt2,rt0,rt0,rt1,rt0,rt0,rt2,rt5,rt0,rt357,rt437,(282542470,879457),rt484,rt188,rt189] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt109,rt109,rt109,rt27,rt27,rt27,rt109,rt27,rt27,rt27,rt109,rt27,rt27,rt358,rt359,rt188,rt189],
quote90 11937 169374791107 2981816210 206069619 1243541 0 0 0 0 0 0 [rt1,rt9,rt3,rt2,rt2,rt1,rt1,(150100092,1763001),rt0,rt1,(318284407,753790),rt2,rt0,rt1,rt2,rt0,rt2,rt0,rt2,(145287441,1824031),(120530632,2232724),rt2,(177591041,1471265),(137568511,1940343),(140665318,1893679)] [rt228,rt228,rt228,rt228,rt228,rt228,rt228,rt228,rt360,rt360,rt360,rt229,rt229,rt229,rt360,rt229,rt229,rt229,rt360,rt229,rt229,(120911233,2225412),(125936427,2128867),(137568511,1940343),(140665318,1893679)],
quote90 11937 165166312335 3802813274 183548171 1421895 0 0 0 0 0 0 [rt18,rt0,rt12,rt3,rt0,rt190,rt0,rt47,rt3,rt3,rt0,rt5,rt5,rt2,rt1,rt0,rt1,rt0,rt3,rt357,rt437,rt3,rt3,rt188,rt189] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt109,rt109,rt109,rt27,rt27,rt27,rt109,rt27,rt27,rt27,rt109,rt27,rt27,rt358,rt359,rt188,rt189],
quote90 11937 169550382167 2707657813 210308945 1219586 0 0 0 0 0 0 [rt3,rt1,rt2,rt1,rt3,rt2,rt1,(153187996,1727717),rt0,rt1,rt0,rt3,rt9,rt0,rt1,rt0,rt1,rt2,rt1,(146464477,1806296),(120747071,2228566),rt1,(177719434,1470201),(137602310,1939833),(140688441,1893331)] [rt485,rt485,rt485,rt485,rt485,rt485,rt485,rt485,rt676,rt676,rt676,rt486,rt486,rt486,rt676,rt486,rt486,rt486,rt676,rt486,rt486,(121230876,2219271),(126027475,2127118),(137602310,1939833),(140688441,1893331)],
quote90 11937 165166312335 3943184222 183548171 1421895 0 0 0 0 0 0 [rt3,rt1,rt0,rt0,rt1,rt1,rt3,rt47,rt3,rt1,rt0,rt5,rt0,rt5,rt3,rt7,rt0,rt0,rt1,rt357,rt437,rt0,rt484,rt188,rt189] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt3,rt0,rt0,rt27,rt27,rt27,rt0,rt27,rt27,rt27,rt5,rt27,rt27,rt358,rt359,rt188,rt189],
quote90 11937 173939054380 2445749151 202924386 1261313 0 0 0 0 0 0 [rt3,rt3,rt5,rt0,rt3,rt3,rt0,(170426636,1530734),rt1,rt0,rt0,rt1,rt12,rt3,rt5,rt3,rt5,rt5,rt3,(153035441,1729460),rt7,(292493987,844468),(180660385,1445827),(138376513,1928167),(141218100,1885350)] [rt145,rt145,rt145,rt145,rt145,rt145,rt145,rt145,rt5,rt3,rt3,rt487,rt487,rt487,rt0,rt487,rt487,rt487,rt3,rt487,rt487,(123015323,2184988),(128113013,2087050),(138376513,1928167),(141218100,1885350)],
quote90 0 188545285935 0 202924386 1261313 0 0 0 0 0 0 [rt9,rt2,rt3,rt2,rt2,rt1,rt1,(211365887,1213613),rt0,rt0,rt0,rt0,rt2,rt0,rt0,rt0,rt3,rt9,rt0,(168640520,1551144),(145653181,1818520),rt1,(192493882,1347757),rt815,rt816] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt0,(245608309,1020123),rt1,rt553,rt553,rt553,(245608309,1020123),rt553,rt553,rt553,(245608309,1020123),rt553,(151661107,1745164),(127253124,2103571),(136504587,1956374),rt815,rt816],
quote90 11937 165166312335 3730628123 183548171 1421895 0 0 0 0 0 0 [rt0,rt3,rt1,rt3,rt1,rt1,rt0,rt47,rt7,rt3,rt3,rt0,rt5,rt3,rt1,rt12,rt1,rt3,rt0,rt357,rt437,rt0,rt484,rt188,rt189] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt109,rt109,rt109,rt27,rt27,rt27,rt109,rt27,rt27,rt27,rt109,rt27,rt27,rt358,rt359,rt188,rt189],
quote90 11937 169651868516 3541213315 207552383 1235162 0 0 0 0 0 0 [rt1,rt2,rt3,rt2,rt1,(247385692,1010079),rt1,(151180131,1750660),rt2,rt1,rt2,rt0,rt3,rt2,rt2,rt2,rt9,rt3,rt3,(145699126,1817828),(122363614,2197508),rt1,(178678377,1462254),(137854751,1936029),(140861145,1890728)] [rt230,rt230,rt230,rt230,rt230,rt230,rt230,rt230,rt361,rt361,rt361,rt299,rt299,rt299,rt361,rt299,rt299,rt299,rt361,rt299,(127410888,2100540),(121023033,2223264),(126707497,2114053),(137854751,1936029),(140861145,1890728)],
quote90 0 178591089603 0 248167535 1005662 0 0 0 0 0 0 [rt2,rt1,rt2,rt2,rt2,rt2,rt1,rt191,rt2,rt0,rt0,rt0,rt0,rt0,rt0,rt0,rt0,rt2,rt3,rt817,rt818,rt2,rt819,rt488,rt489] [rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt300,rt300,rt1,rt301,rt301,rt301,rt300,rt301,rt301,rt301,rt300,rt301,rt820,rt677,rt821,rt488,rt489],
quote90 0 178458981477 0 202924386 1261313 0 0 0 0 0 0 [rt2,rt2,rt2,rt1,rt1,rt2,rt2,rt362,rt0,rt5,rt2,rt1,rt0,rt3,rt3,rt1,rt0,rt0,rt2,(156820994,1686203),(135178914,1976350),rt0,(186280487,1399251),rt822,rt823] [rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt363,rt363,rt363,rt302,rt302,rt302,rt363,rt302,rt302,rt302,rt363,rt302,(140754796,1892331),(124043349,2165237),(132098436,2022767),rt822,rt823],
quote90 11937 168025147989 3301506898 248167535 1005662 0 0 0 0 0 0 [rt2,rt1,rt2,rt2,rt1,rt1,rt2,rt191,rt0,rt1,rt9,rt3,rt0,rt0,rt1,rt1,rt1,rt2,rt2,rt817,rt818,rt2,rt819,rt488,rt489] [rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt300,rt1,rt300,rt303,rt303,rt303,rt300,rt303,rt303,rt303,rt300,rt303,rt820,rt677,rt821,rt488,rt489]]
private theorem success : checkAll pk2_24_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨52655706035262752,71126701746200088,66482697706003592,78711368731139520,61315369747665984,75036055886240256,73243052416304448,80721413869077280⟩,⟨52655705795696000,67728521592519760,62058060131799768,73667023741565248,58454587745966032,70931615437637232,66992078161469608,76005253666082528⟩,⟨28712754314808624,50704507281415888,58739581820785400,66068193860061976,46262166885688096,60994792467962488,62162567712057104,68522571043559344⟩,⟨28712747001095720,48428160625545392,57884004462047688,65309610914213432,46262159571975192,59469829172926448,62162560398344200,67864247595533056⟩,⟨24952032047779004,45732562063995520,55232064184004024,62688260457472040,42741990135228160,56578615367720784,60157368015338288,65921622324402424⟩,⟨24952031932799692,44800841070204992,49176057641779712,59297120663797424,40720403873947808,55346109195499976,55822220201319072,63512577618735720⟩,⟨21591429489459232,41106996706608056,49176049956220088,57413596765620168,39507444500607560,51738332754757152,55310969241948728,61722342609878944⟩,⟨21591429370957424,41106996588106248,45727972279373176,55375271639741840,38014443131176720,50852387965576264,52701565509828760,60049418791174816⟩,⟨14668865136105244,37705600928681992,42279886037197456,53093256363711848,32070631423241112,48475197493104128,49090030950010128,57563041903058560⟩,⟨14668864836761316,35109912089329416,42279885737853528,51874848140253632,32070631123897184,46626795383071416,49090030650666200,56608336144216208⟩,⟨14668864729311276,35109911981879376,42279885630403488,51874848032803592,32070631016447144,46626795275621376,49090030543216160,56608336036766168⟩,⟨12659005044697368,32579107779364768,42279877754397312,50686892430785976,31816648029720756,44824595634193632,49090022667209984,55677490337749040⟩,⟨12659003655979960,32579106390647360,37343064247396584,42785085913879496,30397561975446056,43917521071044456,45554232079045776,53409432703505184⟩,⟨12659003439048968,17284256498267396,27469439793898944,34103571740574096,23302138430728628,32798669944677312,34682714209964512,40922758193210984⟩,⟨12562864880,7569243312910456,12107882417981934,19677113168027508,14368769841373040,22020463708807924,26476639696490092,34128333563924976⟩]
private theorem credit : claim92 pk2_24_16_0_0 mn introIndices startCap (flat92 81917458516840128) qs92 = true := by decide +kernel
private theorem amount : price pk2_24_16_0_0 lg 81917458516840128 ≤ 134732411235070636 := by decide +kernel
theorem cert : Cert pk2_24_16_0_0 vx1 134732411235070636 := approve _ lg mn tickets _ success 81917458516840128 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_24_16_0_0 134732411235070636 ≤ 138956564071671851 := by decide +kernel
end pk2_24_16_0_0_v
namespace pk2_24_24_8_0_v
private def lg : Ledger := ⟨vx1,vx10,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx56,
vx40,
vx0,
![0,90997697105,0,765005155],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx57,
vx58,
vx0,
![31297819838112,653089322426,28325615244,0],
vx7] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![4030791129946,168025952397,29283777564,465742958]
  | some i => match i.val with
    | 1 => vx59
    | 3 => vx60
    | 4 => ![1471964133802,52578385776,19235937873,354778694]
    | 5 => vx18
    | 7 => vx18
    | 9 => vx41
    | 10 => vx18
    | 12 => vx19
    | 13 => vx18
    | 15 => ![3507291967018,177735398879,27755618509,540947396]
    | 16 => ![4615963568248,191080534243,33535062805,402868176]
    | 17 => vx18
    | 18 => vx61
    | 23 => ![4030791129946,181252785413,29283777564,465742958]
    | 24 => ![4021734812998,181101371757,29217983540,466734420]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(250151034,994454),rt3,rt1,rt3,rt0,rt610,rt824,rt611,rt1,rt2,rt1,rt2,rt3,rt2,rt0,rt3,rt1,rt0,rt3,rt612,rt613,rt825,rt678,rt208,rt209] [rt52,rt52,rt52,rt52,rt52,rt52,rt52,rt52,rt114,rt114,rt114,rt53,rt53,rt53,rt114,rt53,rt53,rt53,rt114,rt53,rt53,rt364,rt364,rt208,rt209],
quote90 11937 56764515659 8132172223 236696988 1070477 182902212 1427248 154763391 1709715 106827818 2534757 [rt3,rt2,rt1,rt679,rt0,rt614,(198864163,1294962),rt615,rt1,rt0,(237451415,1066214),rt1,rt0,rt0,rt3,rt1,rt1,rt0,rt0,rt616,rt617,(245674675,1019748),(151742201,1744237),rt490,rt491] [rt54,rt54,rt54,rt54,rt54,rt54,rt54,rt54,rt115,rt115,rt115,rt56,rt56,rt56,rt115,rt56,rt56,rt56,rt115,rt56,rt618,rt619,rt619,rt490,rt491],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt1,rt2,rt1,rt1,rt2,rt1,rt1,rt620,rt3,rt0,rt2,rt0,rt1,rt3,rt1,rt0,rt1,rt1,rt0,rt621,(70385291,3914354),rt1,(159257778,1658358),rt826,rt827] [rt146,rt146,rt146,rt146,rt146,rt146,rt146,rt146,rt281,rt281,rt281,rt57,rt57,rt57,rt281,rt57,rt57,rt57,rt281,rt57,(115422373,2330864),rt828,rt828,rt826,rt827],
quote90 11937 165166312335 3297673611 183548171 1421895 0 0 0 0 0 0 [rt18,rt0,rt0,rt0,rt1,rt0,rt3,rt47,rt7,rt1,rt3,rt0,rt3,rt1,rt5,rt5,rt5,rt5,rt7,rt116,rt117,rt1,rt304,rt70,rt71] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt17,rt17,rt17,rt10,rt10,rt10,rt17,rt10,rt10,rt10,rt17,rt10,rt118,rt119,rt119,rt70,rt71],
quote90 11937 165166312335 3653975928 183548171 1421895 0 0 0 0 0 0 [rt0,rt1,rt0,rt2,rt1,rt190,rt2,rt47,rt0,rt0,rt2,rt2,rt2,rt1,rt0,rt3,rt2,rt0,rt1,rt116,rt117,(260164467,958136),rt304,rt70,rt71] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt17,rt17,rt17,rt10,rt10,rt10,rt17,rt10,rt10,rt10,rt17,rt10,rt118,rt119,rt119,rt70,rt71],
quote90 11937 175759869970 2748972219 227946321 1119924 0 0 0 0 0 0 [rt7,rt2,rt3,rt2,rt2,rt0,rt1,rt680,rt3,rt1,rt2,rt2,rt0,rt1,rt2,rt5,rt2,rt0,rt0,rt681,rt682,rt0,(163506832,1609805),rt622,rt623] [rt72,rt72,rt72,rt72,rt72,rt72,rt72,rt72,rt136,rt136,rt136,rt79,rt79,rt79,rt136,rt79,rt79,rt79,rt136,rt79,rt683,rt624,rt624,rt622,rt623],
quote90 11937 165166312335 3802813274 183548171 1421895 0 0 0 0 0 0 [rt5,rt0,rt3,rt5,rt1,rt190,rt5,rt47,rt0,rt3,rt1,rt7,rt5,rt3,rt1,rt5,rt0,rt0,rt0,rt116,rt117,rt0,rt304,rt70,rt71] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt17,rt17,rt17,rt10,rt10,rt10,rt17,rt10,rt10,rt10,rt17,rt10,rt118,rt119,rt119,rt70,rt71],
quote90 11937 182167633840 2228154046 250671290 991514 0 0 0 0 0 0 [rt3,rt1,rt2,rt2,rt0,rt1,rt0,rt684,rt1,rt1,rt0,rt3,rt2,rt1,rt3,rt3,rt0,rt2,rt0,rt685,rt686,rt2,(163247277,1612771),rt625,rt626] [rt73,rt73,rt73,rt73,rt73,rt73,rt73,rt73,rt137,rt137,rt137,rt80,rt80,rt80,rt137,rt80,rt80,rt80,rt137,rt80,rt687,rt627,rt627,rt625,rt626],
quote90 11937 165166312335 3943184222 183548171 1421895 0 0 0 0 0 0 [rt0,rt0,rt3,rt3,rt0,rt0,rt1,rt47,rt5,rt3,rt3,rt18,rt1,rt7,rt1,rt7,rt5,rt0,rt0,rt116,rt117,rt0,rt304,rt70,rt71] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt17,rt17,rt17,rt10,rt10,rt10,rt17,rt10,rt10,rt10,rt17,rt10,rt118,rt119,rt119,rt70,rt71],
quote90 11937 177734612932 2299481948 202924386 1261313 0 0 0 0 0 0 [rt3,rt1,rt18,rt0,rt0,rt1,rt0,rt0,rt3,rt1,rt0,rt0,rt5,rt0,rt3,rt0,rt18,rt5,rt5,(136263632,1960005),(82831522,3308424),rt1,(166640954,1573992),rt829,rt830] [rt147,rt147,rt147,rt147,rt147,rt147,rt147,rt147,rt327,rt327,rt327,rt167,rt167,rt167,rt327,rt167,rt167,rt167,rt327,rt167,(135832511,1966501),rt831,rt831,rt829,rt830],
quote90 0 191079731218 0 202924386 1261313 0 0 0 0 0 0 [rt2,rt2,rt1,rt2,rt2,rt9,rt2,rt554,rt1,rt0,rt0,rt0,rt1,rt3,rt3,rt3,rt0,rt0,rt0,rt628,rt629,rt1,(179178517,1458109),rt492,rt493] [rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt120,rt120,rt120,rt58,rt58,rt58,rt120,rt58,rt58,rt58,rt120,rt58,rt630,rt631,rt631,rt492,rt493],
quote90 11937 165166312335 3730628123 183548171 1421895 0 0 0 0 0 0 [rt1,rt0,rt0,rt0,rt3,rt1,rt1,rt47,rt5,rt3,rt1,rt0,rt3,rt0,rt3,rt12,rt0,rt0,rt3,rt116,rt117,rt1,rt304,rt70,rt71] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt17,rt17,rt17,rt10,rt10,rt10,rt17,rt10,rt10,rt10,rt17,rt10,rt118,rt119,rt119,rt70,rt71],
quote90 11937 170496264022 3513179525 206136713 1243161 0 0 0 0 0 0 [rt0,rt2,rt3,rt1,rt2,rt832,rt2,rt833,rt1,rt1,rt2,rt0,rt3,rt2,rt2,rt1,rt0,rt0,rt1,rt834,rt835,rt2,(164840900,1594561),rt494,rt495] [rt110,rt110,rt110,rt110,rt110,rt110,rt110,rt110,rt192,rt192,rt192,rt132,rt132,rt132,rt192,rt132,rt132,rt132,rt192,rt132,rt836,rt632,rt632,rt494,rt495],
quote90 0 181251999933 0 248167535 1005662 0 0 0 0 0 0 [rt1,rt2,rt1,rt1,rt9,(295795671,832859),rt9,rt191,rt0,rt1,rt0,rt1,rt1,rt3,rt0,rt1,rt3,rt3,rt5,rt336,rt337,rt1,rt688,rt231,rt232] [rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt43,rt43,rt43,rt59,rt59,rt59,rt43,rt59,rt59,rt59,rt43,rt59,rt338,rt339,rt339,rt231,rt232],
quote90 0 181100560833 0 247609959 1008812 0 0 0 0 0 0 [rt1,rt9,rt2,rt2,rt2,rt1,rt2,rt362,rt3,rt1,rt1,rt5,rt3,rt3,rt1,rt1,rt3,rt5,rt1,rt633,rt634,rt1,(172458600,1513800),rt496,rt497] [rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt121,rt121,rt121,rt60,rt60,rt60,rt121,rt60,rt60,rt60,rt121,rt60,rt635,rt636,rt636,rt496,rt497],
quote90 11937 168025147989 3301506898 248167535 1005662 0 0 0 0 0 0 [rt2,rt2,rt2,rt0,rt2,rt2,rt2,rt191,rt0,rt1,rt2,rt0,rt1,rt0,rt1,rt3,rt1,rt9,rt0,rt336,rt337,rt2,rt688,rt231,rt232] [rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt43,rt43,rt43,rt61,rt61,rt61,rt43,rt61,rt61,rt61,rt43,rt61,rt338,rt339,rt339,rt231,rt232]]
private theorem success : checkAll pk2_24_24_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨52655684721934104,71126680432871440,66482676392674944,78711347417810848,61315348434337336,75036034572911616,73243031102975776,80721392555748640⟩,⟨52655684477667048,67728500274490800,62058038813770816,73667002423536320,58454566427937072,70931594119608288,66992056843440656,76005232348053568⟩,⟨28712732984951924,50704485951559184,58739560490928704,66068172530205304,46262145555831392,60994771138105784,62162546382200400,68522549713702640⟩,⟨28712728662738988,48428142287188664,57883986123690952,65309592575856720,46262141233618456,59469810834569712,62162542059987464,67864229257176320⟩,⟨24952016929288236,45732546945504752,55232049065513256,62688245338981296,42741975016737392,56578600249230016,60157352896847520,65921607205911664⟩,⟨24952015250997180,44800824388402488,49176040959977200,59297103981994936,40720387192145296,55346092513697472,55822203519516568,63512560936933216⟩,⟨21591415833240948,41106983050389776,49176036300001800,57413583109401896,39507430844389272,51738319098538880,55310955585730440,61722328953660656⟩,⟨21591414461210092,41106981678358920,45727957369625832,55375256729994520,38014428221429384,50852373055828928,52701550600081432,60049403881427488⟩,⟨14668853400707254,37705589193283984,42279874301799456,53093244628313888,32070619687843124,48475185757706128,49090019214612128,57563030167660560⟩,⟨14668853125053422,35109900377621504,42279874026145624,51874836428545752,32070619412189292,46626783671363512,49090018938958296,56608324432508312⟩,⟨14668853002838870,35109900255406952,42279873903931072,51874836306331200,32070619289974740,46626783549148960,49090018816743744,56608324310293760⟩,⟨12658996685170266,32579099419837660,42279869394870208,50686884071258896,31816639670193652,44824587274666528,49090014307682880,55677481978221936⟩,⟨12658993245644066,32579095980311460,37343053837060680,42785075503543600,30397551565110168,43917510660708560,45554221668709872,53409422293169288⟩,⟨12658993022233362,17284246081452192,27469429377083332,34103561323758492,23302128013913024,32798659527861708,34682703793148904,40922747776395368⟩,⟨2211598500,7569232961644076,12107872066715554,19677102816761128,14368759490106660,22020453357541544,26476629345223712,34128323212658596⟩]
private theorem credit : claim92 pk2_24_24_8_0 mn introIndices startCap (flat92 81917435895420960) qs92 = true := by decide +kernel
private theorem amount : price pk2_24_24_8_0 lg 81917435895420960 ≤ 130064377658193649 := by decide +kernel
theorem cert : Cert pk2_24_24_8_0 vx1 130064377658193649 := approve _ lg mn tickets _ success 81917435895420960 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_24_24_8_0 130064377658193649 ≤ 134288530494794864 := by decide +kernel
end pk2_24_24_8_0_v
namespace pk2_24_8_0_0_v
private def lg : Ledger := ⟨vx1,vx39,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1792756810263,25401559956,34150900692,0],
![0,107645119045,0,0],
vx0,
![0,0,0,667617870],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,21815602582,7234252081,2060680818],
![13823817154875,708822471405,134180241486,0],
![0,2674483812,32348496280,0],
![29925221619630,387988114862,0,0],
![22461283544191,184611563421,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![4030791126132,168026023792,29283777521,465743538]
  | some i => match i.val with
    | 1 => ![339162339481,51041095206,8669967159,546762889]
    | 3 => ![807376622787,56765299641,12071549498,286428045]
    | 4 => ![1486498391982,51596681600,19235937740,385046874]
    | 5 => vx20
    | 7 => vx20
    | 9 => ![3249086903292,170799782738,24790049150,587570963]
    | 10 => vx20
    | 12 => ![3263077218882,171111724184,24953602121,584750833]
    | 13 => vx20
    | 15 => ![3504655082513,176498478637,27777731546,541404594]
    | 16 => ![4615963752041,188951784866,33535062806,402868176]
    | 17 => vx20
    | 18 => ![3351269045742,170021976722,24382260171,567991008]
    | 23 => ![4030791126132,179371088520,29283777521,465743538]
    | 24 => ![4021734930041,179245626724,29217983474,466735748]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,(191772509,1353735),rt5,rt0,rt806,rt807,(148623689,1779872),rt808,rt2,rt2,rt0,rt2,rt0,rt1,rt2,rt1,rt0,rt1,rt3,(108331247,2498888),(65375738,4223836),rt1,rt837,rt184,rt142] [rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt365,rt365,rt365,rt233,rt233,rt233,rt365,rt233,rt233,rt233,rt365,rt233,rt233,rt498,rt498,rt184,rt142],
quote90 11937 56764515659 8132172223 236696988 1070477 182902212 1427248 154763391 1709715 106827818 2534757 [rt1,(246636743,1014311),rt5,rt809,rt5,rt810,rt0,rt811,rt5,rt0,rt1,rt0,rt1,rt1,rt3,rt2,rt3,rt1,rt1,(116334970,2313331),(74301586,3700436),rt1,(200404635,1282196),(141843358,1875928),(142785918,1861725)] [rt108,rt108,rt108,rt108,rt108,rt108,rt108,rt108,rt366,rt366,rt366,rt234,rt234,rt234,rt366,rt234,rt234,rt234,rt366,rt234,rt234,(118791936,2266128),(118791936,2266128),(141843358,1875928),(142785918,1861725)],
quote90 11937 51595897299 8113847135 204849302 1250436 204849302 1250436 160421219 1645064 80404011 3407490 [rt2,rt1,rt2,rt1,rt1,(226826904,1126249),rt2,rt814,rt3,rt0,rt2,rt0,rt1,rt0,rt3,rt0,rt3,rt1,rt2,(133192354,2006284),(87248088,3129910),rt1,rt1,(143865095,1845464),(144169058,1840884)] [rt499,rt499,rt499,rt499,rt499,rt499,rt499,rt499,rt689,rt689,rt689,rt500,rt500,rt500,rt689,rt500,rt500,rt500,rt689,rt500,rt500,(123344301,2178667),(123344301,2178667),(143865095,1845464),(144169058,1840884)],
quote90 11937 165166312335 3297673611 183548171 1421895 0 0 0 0 0 0 [rt7,rt2,rt3,rt0,rt3,rt0,rt1,rt47,rt7,rt3,rt1,rt0,rt12,rt1,rt12,rt18,rt5,rt12,rt12,rt367,rt368,rt3,rt1,rt369,rt370] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt3,rt5,rt3,rt29,rt29,rt29,rt74,rt29,rt29,rt29,rt3,rt29,rt29,rt371,rt371,rt369,rt370],
quote90 11937 165166312335 3653975928 183548171 1421895 0 0 0 0 0 0 [rt1,rt2,rt0,rt2,rt2,rt190,rt2,rt47,rt3,rt0,rt1,rt1,rt0,rt9,rt3,rt1,rt2,rt0,rt1,rt367,rt368,rt2,(210315764,1219547),rt369,rt370] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt74,rt74,rt74,rt29,rt29,rt29,rt74,rt29,rt29,rt29,rt74,rt29,rt29,rt371,rt371,rt369,rt370],
quote90 11937 170798972828 2929880727 210085091 1220851 0 0 0 0 0 0 [rt0,rt0,rt1,rt9,rt2,(250404474,993021),rt2,(153024942,1729580),rt5,rt2,rt2,rt1,rt1,rt9,rt2,rt3,rt2,rt0,rt1,(138684541,1923526),(96115669,2830595),rt2,(213344875,1202431),(145249865,1824598),(145116426,1826608)] [rt235,rt235,rt235,rt235,rt235,rt235,rt235,rt235,rt372,rt372,rt372,rt236,rt236,rt236,rt372,rt236,rt236,rt236,rt372,rt236,rt236,(126462398,2118762),(126462398,2118762),(145249865,1824598),(145116426,1826608)],
quote90 11937 165166312335 3802813274 183548171 1421895 0 0 0 0 0 0 [rt12,rt2,rt18,rt0,rt0,rt1,rt3,rt47,rt3,rt12,rt0,rt18,rt5,rt1,rt1,rt0,rt3,rt1,rt0,rt367,rt368,rt1,(210315764,1219547),rt369,rt370] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt74,rt74,rt74,rt29,rt29,rt29,rt74,rt29,rt29,rt29,rt74,rt29,rt29,rt371,rt371,rt369,rt370],
quote90 11937 171110933537 2648350898 211471133 1213019 0 0 0 0 0 0 [rt3,rt2,rt2,rt2,rt1,(252056524,986643),rt2,(154034528,1718043),rt0,rt0,rt0,rt3,rt2,rt3,rt0,rt3,rt1,rt1,rt1,(139069372,1917727),(96382377,2822859),rt2,(213503088,1201537),(145291514,1823970),(145144920,1826179)] [rt237,rt237,rt237,rt237,rt237,rt237,rt237,rt237,rt373,rt373,rt373,rt238,rt238,rt238,rt373,rt238,rt238,rt238,rt373,rt238,rt238,(126556180,2116960),(126556180,2116960),(145291514,1823970),(145144920,1826179)],
quote90 11937 165166312335 3943184222 183548171 1421895 0 0 0 0 0 0 [rt0,rt3,rt0,rt3,rt0,rt0,rt1,rt47,rt12,rt3,rt0,rt7,rt0,rt7,rt1,rt7,rt3,rt1,rt0,rt367,rt368,rt3,rt0,rt369,rt370] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt5,rt3,rt74,rt29,rt29,rt29,rt74,rt29,rt29,rt29,rt3,rt29,rt29,rt371,rt371,rt369,rt370],
quote90 11937 176497674972 2347149098 235404434 1077781 0 0 0 0 0 0 [rt12,rt1,rt7,rt0,rt1,rt1,rt3,(171467427,1522015),rt0,rt1,rt0,rt0,rt12,rt0,rt5,rt3,rt7,rt5,rt5,(145714382,1817598),(100987720,2689274),rt2,(216235004,1186100),(146010688,1813133),(145636932,1818765)] [rt239,rt239,rt239,rt239,rt239,rt239,rt239,rt239,rt3,rt690,rt3,rt240,rt240,rt240,rt5,rt240,rt240,rt240,rt690,rt240,rt240,(128175552,2085849),(128175552,2085849),(146010688,1813133),(145636932,1818765)],
quote90 0 188950975257 0 250671290 991514 0 0 0 0 0 0 [rt1,rt1,rt0,rt2,rt2,rt0,rt2,rt554,rt0,rt0,rt1,rt0,rt1,rt3,rt0,rt0,rt0,rt1,rt3,(159261044,1658321),(122173256,2201166),rt2,(228802386,1115086),(149319040,1771926),(147900290,1788138)] [rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt691,rt691,rt691,rt555,rt555,rt555,rt691,rt555,rt555,rt555,rt691,rt555,(152276774,1738129),(133610419,1999984),(135624999,1969628),(149319040,1771926),(147900290,1788138)],
quote90 11937 165166312335 3730628123 183548171 1421895 0 0 0 0 0 0 [rt0,rt0,rt0,rt2,rt3,rt190,rt3,rt47,rt7,rt0,rt3,rt3,rt1,rt3,rt1,rt12,rt0,rt0,rt0,rt367,rt368,rt0,(210315764,1219547),rt369,rt370] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt74,rt74,rt74,rt29,rt29,rt29,rt74,rt29,rt29,rt29,rt74,rt29,rt29,rt371,rt371,rt369,rt370],
quote90 11937 170021156534 3528953015 206629251 1240378 0 0 0 0 0 0 [rt0,rt1,rt1,rt1,rt2,(246285393,1016297),rt1,(150507726,1758343),rt2,rt2,(301717286,812039),rt0,rt0,rt2,rt1,rt2,rt2,rt1,rt3,(137725038,1937984),(98063627,2774092),rt1,(214500416,1195901),(145554060,1820014),(145324537,1823472)] [rt241,rt241,rt241,rt241,rt241,rt241,rt241,rt241,rt374,rt374,rt374,rt305,rt305,rt305,rt374,rt305,rt305,rt305,rt374,rt305,(122226528,2200142),(127147357,2105603),(127147357,2105603),(145554060,1820014),(145324537,1823472)],
quote90 0 179370305145 0 248167535 1005662 0 0 0 0 0 0 [rt1,rt2,rt1,rt2,rt1,rt2,rt2,rt191,rt0,rt0,rt5,rt0,rt1,rt0,rt1,rt3,rt3,rt1,rt1,rt838,rt839,rt2,(222184884,1152479),rt840,rt841] [rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt199,rt199,rt199,rt306,rt306,rt306,rt199,rt306,rt306,rt306,rt199,rt306,rt842,(130893943,2040917),(131702406,2028735),rt840,rt841],
quote90 0 179244809703 0 202924386 1261313 0 0 0 0 0 0 [rt2,rt1,rt2,rt1,rt1,rt1,rt9,rt362,rt3,rt1,rt2,rt0,rt1,rt0,rt1,rt0,rt1,rt0,rt0,(149103210,1774393),(110845119,2438912),rt1,(222082470,1153058),(147550028,1792140),(146690048,1802897)] [rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt375,rt375,rt375,rt307,rt307,rt307,rt375,rt307,rt307,rt307,rt375,rt307,(138157381,1931469),(130851902,2041551),(131641699,2029650),(147550028,1792140),(146690048,1802897)],
quote90 11937 168025147989 3301506898 248167535 1005662 0 0 0 0 0 0 [rt1,rt2,rt9,rt2,rt2,rt2,rt2,rt191,rt0,rt0,rt2,rt5,rt9,rt1,rt0,rt1,rt0,rt2,rt1,rt838,rt839,rt1,(222184884,1152479),rt840,rt841] [rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt199,rt199,rt0,rt308,rt308,rt308,rt199,rt308,rt308,rt308,rt199,rt308,rt842,(130893943,2040917),(131702406,2028735),rt840,rt841]]
private theorem success : checkAll pk2_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨52655700748263080,71126696459200416,66482692419003920,78711363444139840,61315364460666312,75036050599240576,73243047129304768,80721408582077616⟩,⟨52655700541241624,67728516338065384,62058054877345392,73667018487110880,58454582491511656,70931610183182856,66992072907015232,76005248411628160⟩,⟨38658244049267880,49556196441306144,58739576654183672,66068188693460248,46262161719086368,60994787301360760,62162562545455376,68522565876957616⟩,⟨28712742664865240,48428156289314912,57884000125817208,65309606577982952,46262155235744712,59469824836695968,62162556062113720,67864243259302576⟩,⟨24952028603745860,45732558619962376,55232060739970880,62688257013438896,42741986691195016,56578611923687640,60157364571305144,65921618880369280⟩,⟨24952028453530196,44800837590935440,49176054162510216,59297117184527928,40720400394678312,55346105716230480,55822216722049576,63512574139466224⟩,⟨21591426856018352,41106994073167168,49176047322779208,57413594132179288,39507441867166680,51738330121316272,55310966608507848,61722339976438064⟩,⟨21591426661642808,41106993878791624,45727969570058560,55375268930427224,38014440421862104,50852385256261632,52701562800514144,60049416081860200⟩,⟨14668863323975110,37705599116551848,42279884225067328,53093254551581720,32070629611110988,48475195680973992,49090029137880000,57563040090928432⟩,⟨14668863216671590,35109910469239684,42279884117763808,51874846520163912,32070629503807468,46626793762981680,49090029030576480,56608334524126488⟩,⟨14668862965389846,35109910217957940,42279883866482064,51874846268882168,32070629252525724,46626793511699936,49090028779294736,56608334272844744⟩,⟨12659004209982232,32579106944649620,42279876919682176,50686891596070840,31816647195005620,44824594799478480,49090021832494848,55677489503033904⟩,⟨12658999585943448,32579102320610836,37343060177360072,42785081843843008,30397557905409548,43917517001007936,45554228009009256,53409428633468672⟩,⟨8678008800,24003020124268340,21513184445501476,34103567676642272,23302134366796796,32798665880745476,34682710146032680,40922754129279152⟩,⟨8517186212,7569239267231788,12107878372303266,19677109122348840,14368765795694372,22020459663129256,26476635650811424,34128329518246308⟩]
private theorem credit : claim92 pk2_24_8_0_0 mn introIndices startCap (flat92 81917453456283840) qs92 = true := by decide +kernel
private theorem amount : price pk2_24_8_0_0 lg 81917453456283840 ≤ 134353440927090628 := by decide +kernel
theorem cert : Cert pk2_24_8_0_0 vx1 134353440927090628 := approve _ lg mn tickets _ success 81917453456283840 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_24_8_0_0 134353440927090628 ≤ 138577593763691843 := by decide +kernel
end pk2_24_8_0_0_v
namespace pk2_24_8_8_0_v
private def lg : Ledger := ⟨vx1,vx10,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx56,
vx0,
![0,90997697105,24070410105,0],
vx21,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,54658245620,20190340885,2095312950],
![14123827930133,697247162050,143296181157,0],
vx0,
![27564707872140,585998707251,0,0],
vx7] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![4030791122031,168025973278,29283777564,465742958]
  | some i => match i.val with
    | 1 => ![339162335075,51041087759,8669967047,546762869]
    | 3 => ![807376622674,56765299641,12071549547,298137281]
    | 4 => ![1486498391982,51596681600,19235937873,385046874]
    | 5 => vx22
    | 7 => vx22
    | 9 => ![3230233476451,175738725112,26888145513,591371636]
    | 10 => vx22
    | 12 => ![3207302198067,182147743540,29672589807,595993081]
    | 13 => vx22
    | 15 => ![3233268897291,179060494303,28331313613,590759721]
    | 16 => ![4615963548740,191080534243,33535062805,402868176]
    | 17 => vx22
    | 18 => ![3348116986210,170497070252,24324140586,568537250]
    | 23 => ![4030791122031,181252785413,29283777564,465742958]
    | 24 => ![4021734818851,181101371757,29217983540,466734420]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1,rt0,rt3,rt0,rt3,rt610,rt824,rt611,rt1,rt0,(219917484,1165292),rt2,rt2,rt1,rt2,rt3,rt0,rt0,rt0,rt612,rt613,rt2,(188663738,1379499),rt208,rt209] [rt52,rt52,rt52,rt52,rt52,rt52,rt52,rt52,rt114,rt114,rt114,rt53,rt53,rt53,rt114,rt53,rt53,rt53,rt114,rt53,rt53,rt637,rt637,rt208,rt209],
quote90 11937 56764515659 8132172223 236696988 1070477 182902212 1427248 154763391 1709715 106827818 2534757 [rt5,rt1,rt1,rt679,rt3,rt614,rt0,rt615,rt0,rt5,rt1,rt5,rt3,rt0,rt1,rt2,rt0,rt0,rt1,rt616,rt617,rt2,(193958603,1335618),rt490,rt491] [rt54,rt54,rt54,rt54,rt54,rt54,rt54,rt54,rt115,rt115,rt115,rt56,rt56,rt56,rt115,rt56,rt56,rt56,rt115,rt56,rt618,(114970983,2340476),(114970983,2340476),rt490,rt491],
quote90 11937 51595897299 8113847135 204849302 1250436 204849302 1250436 160421219 1645064 80404011 3407490 [rt1,rt1,rt2,rt2,rt2,(233065848,1090995),rt0,rt620,rt0,rt1,(274381251,908151),rt1,rt1,rt0,rt3,rt3,rt1,rt1,rt3,rt621,(70662368,3899219),rt2,(201638543,1271970),rt843,rt844] [rt148,rt148,rt148,rt148,rt148,rt148,rt148,rt148,rt282,rt282,rt282,rt57,rt57,rt57,rt282,rt57,rt57,rt57,rt282,rt57,(115876741,2322135),(119523348,2252076),(119523348,2252076),rt843,rt844],
quote90 11937 165166312335 3297673611 183548171 1421895 0 0 0 0 0 0 [rt5,rt0,rt1,rt5,rt0,rt0,rt5,rt47,rt7,rt5,rt1,rt3,rt18,rt0,rt5,rt7,rt3,rt5,rt7,rt116,rt117,rt9,rt692,rt70,rt71] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt17,rt17,rt17,rt10,rt10,rt10,rt17,rt10,rt10,rt10,rt17,rt10,rt118,rt376,rt376,rt70,rt71],
quote90 11937 165166312335 3653975928 183548171 1421895 0 0 0 0 0 0 [rt1,rt9,rt5,rt9,rt2,rt190,rt2,rt47,rt1,rt3,rt2,rt2,rt0,rt1,rt0,rt0,rt1,rt1,rt0,rt116,rt117,rt2,rt692,rt70,rt71] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt17,rt17,rt17,rt10,rt10,rt10,rt17,rt10,rt10,rt10,rt17,rt10,rt118,rt376,rt376,rt70,rt71],
quote90 11937 175737937491 2749772028 227865569 1120380 0 0 0 0 0 0 [rt0,rt1,rt0,rt2,rt9,(271597368,917939),rt9,(165976155,1581589),rt1,rt1,rt2,rt2,rt7,rt2,rt1,rt1,rt2,rt5,rt1,(134222519,1990761),(77549791,3542966),rt1,(205724202,1245492),(136216508,1960715),(139848516,1905987)] [rt501,rt501,rt501,rt501,rt501,rt501,rt501,rt501,rt693,rt693,rt693,rt556,rt556,rt556,rt693,rt556,rt556,rt556,rt693,rt556,(127171185,2105145),(121945165,2205548),(121945165,2205548),(136216508,1960715),(139848516,1905987)],
quote90 11937 165166312335 3802813274 183548171 1421895 0 0 0 0 0 0 [rt7,rt0,rt12,rt0,rt1,rt1,rt1,rt47,rt1,rt3,rt1,rt3,rt0,rt0,rt1,rt5,rt1,rt1,rt5,rt116,rt117,rt1,rt692,rt70,rt71] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt17,rt17,rt17,rt10,rt10,rt10,rt17,rt10,rt10,rt10,rt17,rt10,rt118,rt376,rt376,rt70,rt71],
quote90 11937 182146934950 2228940682 250671290 991514 0 0 0 0 0 0 [rt0,rt2,rt2,rt9,rt1,(299723067,819051),rt2,(183164082,1425078),rt1,rt0,rt3,rt3,rt1,rt3,rt1,rt1,rt0,rt1,rt5,(140774153,1892039),(77112639,3563716),rt2,(205464881,1246958),(136148242,1961744),(139801813,1906691)] [rt502,rt502,rt502,rt502,rt502,rt502,rt502,rt502,rt694,rt694,rt694,rt557,rt557,rt557,rt694,rt557,rt557,rt557,rt694,rt557,(126454314,2118918),(121791449,2208501),(121791449,2208501),(136148242,1961744),(139801813,1906691)],
quote90 11937 165166312335 3943184222 183548171 1421895 0 0 0 0 0 0 [rt0,rt3,rt3,rt0,rt3,rt5,rt1,rt47,rt3,rt3,rt3,rt12,rt0,rt7,rt3,rt7,rt0,rt0,rt1,rt116,rt117,rt3,rt692,rt70,rt71] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt17,rt17,rt17,rt10,rt10,rt10,rt17,rt10,rt10,rt10,rt17,rt10,rt118,rt376,rt376,rt70,rt71],
quote90 11937 179059699265 2248417878 240095807 1051272 0 0 0 0 0 0 [rt7,rt0,rt7,rt1,rt3,rt3,rt3,rt3,rt0,rt1,rt3,rt1,rt3,rt1,rt18,rt0,rt7,rt5,rt5,(137618209,1939594),(77607656,3540220),rt9,(205758528,1245298),(136225545,1960579),(139854698,1905894)] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt695,rt695,rt695,rt558,rt558,rt558,rt695,rt558,rt558,rt558,rt695,rt558,(127266075,2103322),(121965512,2205157),(121965512,2205157),(136225545,1960579),(139854698,1905894)],
quote90 0 191079731218 0 250671290 991514 0 0 0 0 0 0 [rt2,rt2,rt0,rt1,rt2,rt2,rt2,rt554,rt2,rt5,rt0,rt3,rt2,rt0,rt1,rt0,rt0,rt1,rt0,rt628,rt629,rt2,(221394918,1156943),rt492,rt493] [rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt120,rt120,rt120,rt58,rt58,rt58,rt120,rt58,rt58,rt58,rt120,rt58,rt630,(131234145,2035791),(131234145,2035791),rt492,rt493],
quote90 11937 165166312335 3730628123 183548171 1421895 0 0 0 0 0 0 [rt2,rt3,rt3,rt1,rt1,rt190,rt0,rt47,rt12,rt0,rt1,rt0,rt1,rt0,rt0,rt7,rt3,rt3,rt1,rt116,rt117,rt3,rt692,rt70,rt71] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt17,rt17,rt17,rt10,rt10,rt10,rt17,rt10,rt10,rt10,rt17,rt10,rt118,rt376,rt376,rt70,rt71],
quote90 11937 170496264022 3513179525 206136713 1243161 0 0 0 0 0 0 [rt0,rt2,rt0,rt1,rt2,rt832,(304051711,803831),rt833,rt1,rt2,rt2,rt1,rt0,rt2,rt1,rt1,rt1,rt1,rt0,rt834,rt835,rt1,(207057302,1237960),rt494,rt495] [rt110,rt110,rt110,rt110,rt110,rt110,rt110,rt110,rt192,rt192,rt192,rt132,rt132,rt132,rt192,rt132,rt132,rt132,rt192,rt132,rt836,(122735374,2190366),(122735374,2190366),rt494,rt495],
quote90 0 181251999933 0 248167535 1005662 0 0 0 0 0 0 [rt2,rt9,rt2,rt1,rt2,rt2,rt2,rt191,rt0,rt1,rt1,rt3,rt3,rt0,rt3,rt3,rt1,rt1,rt1,rt336,rt337,rt2,(214777416,1194336),rt231,rt232] [rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt43,rt43,rt43,rt59,rt59,rt59,rt43,rt59,rt59,rt59,rt43,rt59,rt338,rt845,rt845,rt231,rt232],
quote90 0 181100560833 0 247609959 1008812 0 0 0 0 0 0 [rt2,rt1,rt2,rt9,rt2,rt1,rt2,rt362,rt3,rt1,rt1,rt0,rt3,rt1,rt0,rt0,rt1,rt3,rt0,rt633,rt634,rt9,rt1,rt496,rt497] [rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt121,rt121,rt121,rt60,rt60,rt60,rt121,rt60,rt60,rt60,rt121,rt60,rt635,(127250845,2103615),(127250845,2103615),rt496,rt497],
quote90 11937 168025147989 3301506898 248167535 1005662 0 0 0 0 0 0 [rt2,rt2,rt1,rt2,rt2,rt0,rt2,rt191,rt3,rt0,rt1,rt0,rt2,rt0,rt1,rt5,rt0,rt2,rt0,rt336,rt337,rt2,(214777416,1194336),rt231,rt232] [rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt43,rt43,rt43,rt61,rt61,rt61,rt43,rt61,rt61,rt61,rt43,rt61,rt338,rt845,rt845,rt231,rt232]]
private theorem success : checkAll pk2_24_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨52655692306372360,71126688017309696,66482683977113200,78711355002249120,61315356018775592,75036042157349856,73243038687414048,80721400140186912⟩,⟨52655692083565288,67728507880389040,62058046419669056,73667010029434560,58454574033835312,70931601725506528,66992064449338896,76005239953951808⟩,⟨28712740678704212,50704493645311472,58739568184680992,66068180223957592,46262153249583680,60994778831858072,62162554075952688,68522557407454928⟩,⟨28712736262064588,48428149886514264,57883993723016552,65309600175182320,46262148832944056,59469818433895312,62162549659313064,67864236856501920⟩,⟨24952024430165404,45732554446381920,55232056566390424,62688252839858464,42741982517614560,56578607750107184,60157360397724688,65921614706788832⟩,⟨24952021322162588,44800830459567872,49176047031142608,59297110053160344,40720393263310704,55346098584862872,55822209590681976,63512567008098624⟩,⟨21591421799310380,41106989016459184,49176042266071224,57413589075471320,39507436810458696,51738325064608296,55310961551799864,61722334919730080⟩,⟨21591417876219420,41106985093368224,45727960784635152,55375260145003840,38014431636438704,50852376470838240,52701554015090752,60049407296436808⟩,⟨14668856683292182,37705592475868904,42279877584384384,53093247910898784,32070622970428052,48475189040291056,49090022497197056,57563033450245488⟩,⟨14668854534026950,35109901786595024,42279875435119152,51874837837519256,32070620821162820,46626785080337032,49090020347931824,56608325841481840⟩,⟨14668854425507038,35109901678075112,42279875326599240,51874837728999344,32070620712642908,46626784971817120,49090020239411912,56608325732961928⟩,⟨12658998013644298,32579100748311684,42279870723344240,50686885399732904,31816640998667684,44824588603140552,49090015636156912,55677483306695968⟩,⟨12658994574123890,32579097308791276,37343055165540504,42785076832023424,30397552893589992,43917511989188376,45554222997189696,53409423621649112⟩,⟨12658994366147442,24003015115298996,15183684087977748,34103562667672564,23302129357827104,32798660871775780,34682705137062984,40922749120309448⟩,⟨3553054320,7569234303099896,12107873408171374,19677104158216948,14368760831562480,22020454698997364,26476630686679532,34128324554114416⟩]
private theorem credit : claim92 pk2_24_8_8_0 mn introIndices startCap (flat92 81917443051047904) qs92 = true := by decide +kernel
private theorem amount : price pk2_24_8_8_0 lg 81917443051047904 ≤ 130118956415291489 := by decide +kernel
theorem cert : Cert pk2_24_8_8_0 vx1 130118956415291489 := approve _ lg mn tickets _ success 81917443051047904 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_24_8_8_0 130118956415291489 ≤ 134343109251892704 := by decide +kernel
end pk2_24_8_8_0_v
namespace pk2_25_16_16_0_v
private def lg : Ledger := ⟨vx1,vx39,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3069210366291,34466153310,37430958840,0],
![0,123079018306,0,0],
vx0,
![0,0,0,602139071],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,536199747085,2625119279,0],
![6025546572939,0,124853875502,2587415384],
![0,89379557652,22368604379,0],
![32017891965978,655834438729,0,0],
vx9] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![4030791126132,168025976403,29283777573,465743351]
  | some i => match i.val with
    | 1 => ![339162344146,51041095206,8669966963,546762889]
    | 3 => ![807376618297,56765299641,12071549498,286428045]
    | 4 => ![1471964133801,52578385776,19235937815,354778694]
    | 5 => vx42
    | 7 => ![2981228574282,165167167135,21658692528,641556946]
    | 9 => ![3253344562542,185564173135,24316223360,584964060]
    | 10 => vx42
    | 12 => ![3268823811853,189794621887,24467396886,582281214]
    | 13 => vx42
    | 15 => ![3524768912112,192194718331,27101440962,537918318]
    | 16 => ![4531541703041,214585581835,34866156852,410925076]
    | 17 => vx42
    | 18 => ![3349495537041,169652730031,24491189654,568298368]
    | 23 => ![4030791126132,201277042699,29283777573,465742958]
    | 24 => ![4021734930041,201120127003,29217984121,466734420]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(237797926,1064256),rt3,rt0,(180149929,1450058),rt806,rt807,(148623689,1779872),rt808,rt2,rt1,rt0,rt3,rt2,rt3,rt0,rt3,rt1,rt2,rt2,(116049030,2318825),(89709533,3044603),rt544,rt545,rt163,rt127] [rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt354,rt354,rt354,rt224,rt224,rt224,rt354,rt224,rt224,rt224,rt354,rt224,rt224,rt26,rt26,rt163,rt127],
quote90 11937 56764515659 8132172223 236696988 1070477 182902212 1427248 154763391 1709715 106827818 2534757 [rt0,(246636743,1014311),rt3,rt809,rt1,rt810,(191143470,1358948),rt811,rt1,rt7,rt2,rt0,rt0,rt0,rt5,rt2,rt1,rt0,rt1,(124052754,2165057),(98635381,2757507),(205052622,1249287),(126651785,2115124),rt638,rt639] [rt108,rt108,rt108,rt108,rt108,rt108,rt108,rt108,rt355,rt355,rt355,rt225,rt225,rt225,rt355,rt225,rt225,rt225,rt355,rt225,rt225,(115144625,2336334),(117900076,2283262),rt638,rt639],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt1,rt9,rt9,rt2,rt2,rt1,rt2,rt814,rt1,rt5,(308694955,787506),rt0,rt2,rt0,rt5,rt0,rt0,rt1,rt1,(140910138,1889990),(111304807,2427944),(217220541,1180531),(134167362,1991592),rt846,rt847] [rt226,rt226,rt226,rt226,rt226,rt226,rt226,rt226,rt356,rt356,rt356,rt227,rt227,rt227,rt356,rt227,rt227,rt227,rt356,rt227,rt227,rt571,(124896323,2148850),rt846,rt847],
quote90 11937 165166312335 3297673611 183548171 1421895 0 0 0 0 0 0 [rt7,rt0,rt1,rt1,rt1,rt1,rt1,rt47,rt7,rt5,rt0,rt0,rt7,rt5,rt7,rt12,rt5,rt3,rt3,rt357,rt437,rt3,rt696,rt377,rt378] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt0,rt3,rt0,rt27,rt27,rt27,rt0,rt27,rt27,rt27,rt3,rt27,rt27,rt697,rt698,rt377,rt378],
quote90 11937 165166312335 3653975928 183548171 1421895 0 0 0 0 0 0 [rt0,rt1,rt3,rt2,rt2,rt1,(270733611,920976),rt47,rt0,rt3,rt2,rt1,rt1,rt2,rt0,rt5,rt2,rt1,rt3,rt357,rt437,rt1,rt696,rt377,rt378] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt109,rt109,rt109,rt27,rt27,rt27,rt109,rt27,rt27,rt27,rt109,rt27,rt27,rt697,rt698,rt377,rt378],
quote90 11937 185563384900 2391468484 206069619 1243541 0 0 0 0 0 0 [rt0,rt2,rt0,rt1,rt1,(245618356,1020066),rt2,(150100092,1763001),rt5,rt9,(318284407,753790),rt2,rt1,rt2,rt1,rt3,rt1,rt3,rt1,(145287441,1824031),(120530632,2232724),(226081171,1130463),(139640175,1909126),(132077024,2023090),(137480003,1941676)] [rt228,rt228,rt228,rt228,rt228,rt228,rt228,rt228,rt360,rt360,rt360,rt229,rt229,rt229,rt360,rt229,rt229,rt229,rt360,rt229,rt229,(119873982,2245339),(129990961,2054523),(132077024,2023090),(137480003,1941676)],
quote90 11937 165166312335 3802813274 183548171 1421895 0 0 0 0 0 0 [rt12,rt0,rt12,rt3,rt0,rt190,rt0,rt47,rt1,rt5,rt1,rt7,rt1,rt0,rt1,rt1,rt3,rt3,rt5,rt357,rt437,rt5,rt696,rt377,rt378] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt109,rt109,rt109,rt27,rt27,rt27,rt109,rt27,rt27,rt27,rt109,rt27,rt27,rt697,rt698,rt377,rt378],
quote90 11937 189793777367 1938331456 207350747 1236301 0 0 0 0 0 0 [rt1,rt9,rt1,rt2,rt1,(247145357,1011437),rt2,(151033260,1752338),rt0,rt0,rt3,rt0,rt2,rt0,rt1,rt3,rt0,rt2,rt3,(145643142,1818672),(120825723,2227055),(226364581,1128862),(139815224,1906488),(132123105,2022396),(137511529,1941201)] [rt503,rt503,rt503,rt503,rt503,rt503,rt503,rt503,rt699,rt699,rt699,rt504,rt504,rt504,rt699,rt504,rt504,rt504,rt699,rt504,rt504,(121007830,2223556),(130153914,2052068),(132123105,2022396),(137511529,1941201)],
quote90 11937 165166312335 3943184222 183548171 1421895 0 0 0 0 0 0 [rt3,rt3,rt0,rt1,rt1,rt0,rt0,rt47,rt12,rt3,rt0,rt12,rt0,rt5,rt1,rt7,rt3,rt1,rt3,rt357,rt437,rt0,rt696,rt377,rt378] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt3,rt0,rt0,rt27,rt27,rt27,rt3,rt27,rt27,rt27,rt5,rt27,rt27,rt697,rt698,rt377,rt378],
quote90 11937 192193884273 1742273532 229673158 1110166 0 0 0 0 0 0 [rt7,rt3,rt12,rt1,rt0,rt0,rt0,(167292793,1566544),rt1,rt0,rt0,rt0,rt12,rt1,rt7,rt5,rt5,rt12,rt7,(151840894,1743110),rt7,(231050674,1102382),(142709613,1862875),(132885051,2010914),(138032802,1933347)] [rt505,rt505,rt505,rt505,rt505,rt505,rt505,rt505,rt0,rt0,rt1,rt506,rt506,rt506,rt0,rt506,rt506,rt506,rt0,rt506,rt506,(121651117,2211197),(132848300,2011468),(132885051,2010914),(138032802,1933347)],
quote90 0 214584724136 0 250671290 991514 0 0 0 0 0 0 [rt2,rt1,rt0,rt2,rt2,rt1,rt1,(215223135,1191818),rt5,rt3,rt1,rt3,rt9,rt3,rt0,rt5,rt3,rt2,rt0,(170110813,1534343),(144897663,1829905),(249483657,998225),(154094838,1717354),(135882201,1965752),(140083256,1902450)] [rt507,rt507,rt507,rt507,rt507,rt507,rt507,rt507,(244334314,1027322),rt1,(244334314,1027322),rt3,rt3,rt3,rt1,rt3,rt3,rt3,(244334314,1027322),rt3,(150874426,1754153),(127652405,2095900),(141945443,1874390),(135882201,1965752),(140083256,1902450)],
quote90 11937 165166312335 3730628123 183548171 1421895 0 0 0 0 0 0 [rt0,rt0,rt3,rt3,rt0,rt1,rt0,rt47,rt12,rt0,rt0,rt0,rt1,rt3,rt3,rt18,rt1,rt3,rt0,rt357,rt437,rt5,rt696,rt377,rt378] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt109,rt109,rt109,rt27,rt27,rt27,rt109,rt27,rt27,rt27,rt109,rt27,rt27,rt697,rt698,rt377,rt378],
quote90 11937 169651868516 3541213315 207552383 1235162 0 0 0 0 0 0 [rt0,rt2,rt3,rt2,rt9,(247385692,1010079),rt2,(151180131,1750660),rt2,rt2,rt2,rt0,rt0,rt2,rt1,rt9,rt2,rt0,rt3,(145699126,1817828),(122363614,2197508),(227841596,1120516),(140727510,1892742),(132363264,2018777),(137675830,1938726)] [rt230,rt230,rt230,rt230,rt230,rt230,rt230,rt230,rt361,rt361,rt361,rt299,rt299,rt299,rt361,rt299,rt299,rt299,rt361,rt299,(127410888,2100540),(115609310,2327273),(131003161,2039271),(132363264,2018777),(137675830,1938726)],
quote90 0 201276170369 0 248167535 1005662 0 0 0 0 0 0 [rt1,rt2,rt2,rt2,rt2,rt0,rt2,rt191,rt0,rt3,rt3,rt1,rt0,rt0,rt2,rt3,rt3,rt0,rt0,rt817,rt818,(240315426,1050031),(148432034,1782062),rt848,rt849] [rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt300,rt300,rt1,rt301,rt301,rt301,rt1,rt301,rt301,rt301,rt300,rt301,rt820,rt677,(138175298,1931199),rt848,rt849],
quote90 0 201119315495 0 247609959 1008812 0 0 0 0 0 0 [rt1,rt1,rt2,rt2,rt2,(295131085,835196),rt9,rt362,rt5,rt0,rt2,rt1,rt1,rt0,rt0,rt2,rt0,rt1,rt1,(156820994,1686203),(135178914,1976350),(240149615,1050968),(148329620,1783232),(134364512,1988621),(139044953,1918095)] [rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt363,rt363,rt363,rt302,rt302,rt302,rt363,rt302,rt302,rt302,rt363,rt302,(140754796,1892331),(124043349,2165237),(138079961,1932636),(134364512,1988621),(139044953,1918095)],
quote90 11937 168025147989 2038788656 202924386 1261313 0 0 0 0 0 0 [rt1,rt2,rt1,rt1,rt2,rt1,rt1,rt191,rt1,rt3,rt1,rt5,rt2,rt1,rt3,rt2,rt0,rt2,rt1,rt817,rt818,(240315426,1050031),(148432034,1782062),rt848,rt849] [rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt1,rt300,rt1,rt303,rt303,rt303,rt300,rt303,rt303,rt303,rt300,rt303,rt820,rt7,(138175298,1931199),rt848,rt849]]
private theorem success : checkAll pk2_25_16_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨48789695496761088,67260691207698416,62616687167501928,74845358192637840,57449359209164320,71170045347738584,69377041877802768,76855403330575616⟩,⟨48789695315386512,63862511112210272,58192049651490280,69801013261255768,54588577265656528,67065604957327744,63126067681160120,72139243185773040⟩,⟨24846743827830148,46838496794437416,54873571333806912,62202183373083520,42396156398709616,57128781980984008,58296557225078616,64656560556580864⟩,⟨24846737410990316,44562151035439992,54017994871942272,61443601324108040,42396149981869784,55603819582821040,58296550808238784,63998238005427648⟩,⟨21086023407670316,41866553423886832,51366055543895328,58822251817363376,38875981495119472,52712606727612088,56291359375229584,62055613684293728⟩,⟨21086022464025116,40934831601430400,45310048173005144,55431111195022872,36854394405173232,51480099726725400,51956210732544504,59646568149961152⟩,⟨17725420967832588,37240988184981400,45310041434593448,53547588243993520,35641435978980912,47872324233130512,51444960720322080,57856334088252296⟩,⟨17725420777738956,37240987994887768,41861963686154704,51509263046523368,34148434537958248,46986379372357784,48835556916610296,56183410197956352⟩,⟨10802857616879360,33839593409456068,38413878517971568,49227248844485960,28204623904015228,44609189973878224,45224023430784232,53697034383832664⟩,⟨10802853138066032,31243900390634100,38413874039158240,48008836441558328,28204619425201900,42760783684376112,45224018951970904,52742324445520920⟩,⟨10802852864972248,31243900117540316,38413873766064456,48008836168464544,28204619152108116,42760783411282328,45224018678877120,52742324172427136⟩,⟨8792994145816473,28713096880483856,38413866855516424,46820881531905072,27950637130839860,40958584735312728,45224011768329088,51811479438868144⟩,⟨8792986484086849,28713089218754232,33477047075503472,38919068741986384,26531544803552952,40051503899151336,41688214907152656,49543415531612072⟩,⟨8631683303898287,19149288765951552,13204440842295328,30237554568561280,19436121258715808,28932652772664488,30816697037951696,37056741021198160⟩,⟨4019529888,7248147947911453,10297898562427998,17546042490809562,12633814617339474,19964421663110352,22931709160237584,30262316206008460⟩]
private theorem credit : claim92 pk2_25_16_16_0 mn introIndices startCap (flat92 78051448091723056) qs92 = true := by decide +kernel
private theorem amount : price pk2_25_16_16_0 lg 78051448091723056 ≤ 130278007606915939 := by decide +kernel
theorem cert : Cert pk2_25_16_16_0 vx1 130278007606915939 := approve _ lg mn tickets _ success 78051448091723056 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_25_16_16_0 130278007606915939 ≤ 134215162950673950 := by decide +kernel
end pk2_25_16_16_0_v
namespace pk2_25_24_0_0_v
private def lg : Ledger := ⟨vx1,vx39,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1792756810263,25401559956,13024400126,0],
vx0,
![0,0,21126500567,0],
![0,107645119045,0,667617870],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,21815602582,6004414966,2253977848],
![10657919358213,636430187824,124754667668,0],
![0,27122548255,30962751827,0],
![30506618134902,432128354680,0,0],
![22856032845580,188415542742,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![4030791126132,168026049573,29283777520,465744353]
  | some i => match i.val with
    | 1 => ![339162339481,51041095206,8669967158,546762889]
    | 3 => ![807376626430,56765299641,12071549498,286428045]
    | 4 => ![1480985578342,51969040760,19235937709,373566300]
    | 5 => vx23
    | 7 => vx23
    | 9 => ![3249086903292,170799782738,24790049149,585702176]
    | 10 => vx23
    | 12 => ![3263077232892,171111724184,24953602120,583277196]
    | 13 => vx23
    | 15 => ![3504655100940,176498478637,27777731836,541404594]
    | 16 => ![4571172954209,190549159307,34241282066,406586554]
    | 17 => vx23
    | 18 => ![3351269045742,170021976722,24382260170,567991008]
    | 23 => ![4030791126132,179371088520,29283777520,465744353]
    | 24 => ![4021734930042,179245626724,29217984121,467007308]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt3,(191772509,1353735),(233135211,1090603),rt3,rt806,rt807,rt3,rt808,rt2,rt2,rt1,rt9,rt0,rt2,rt1,rt1,rt0,rt1,rt0,(108331247,2498888),(65375738,4223836),rt2,rt432,rt200,rt162] [rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt365,rt365,rt365,rt233,rt233,rt233,rt365,rt233,rt233,rt233,rt365,rt233,rt233,rt26,rt26,rt200,rt162],
quote90 11937 56764515659 8132172223 236696988 1070477 182902212 1427248 154763391 1709715 106827818 2534757 [rt3,(246636743,1014311),rt0,rt809,rt5,rt810,rt0,rt811,rt3,rt3,rt1,rt2,rt3,rt0,rt3,rt2,rt1,rt0,rt3,(116334970,2313331),(74301586,3700436),rt2,(164602652,1597284),rt812,rt813] [rt108,rt108,rt108,rt108,rt108,rt108,rt108,rt108,rt366,rt366,rt366,rt234,rt234,rt234,rt366,rt234,rt234,rt234,rt366,rt234,rt234,(115144625,2336334),(116725876,2305821),rt812,rt813],
quote90 11937 51968255074 8105808092 206608404 1240496 206608404 1240496 162139574 1625429 82893563 3305892 [rt2,rt1,rt1,rt2,rt1,rt1,rt1,rt814,rt0,rt3,(291787438,846952),rt0,rt2,rt0,rt1,rt0,rt1,rt2,rt1,(133192354,2006284),(87142994,3133552),rt2,(172220249,1515776),(136154655,1961647),(139698050,1908254)] [rt508,rt508,rt508,rt508,rt508,rt508,rt508,rt508,rt3,rt3,rt3,rt509,rt509,rt509,rt3,rt509,rt509,rt509,rt3,rt509,rt509,rt571,(122127798,2202039),(136154655,1961647),(139698050,1908254)],
quote90 11937 165166312335 3297673611 183548171 1421895 0 0 0 0 0 0 [rt7,rt0,rt1,rt1,rt3,rt0,rt1,rt47,rt7,rt0,rt0,rt0,rt7,rt0,rt7,rt5,rt3,rt12,rt7,rt367,rt368,rt1,rt484,rt188,rt189] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt74,rt5,rt74,rt29,rt29,rt29,rt74,rt29,rt29,rt29,rt74,rt29,rt29,rt358,rt359,rt188,rt189],
quote90 11937 165166312335 3653975928 183548171 1421895 0 0 0 0 0 0 [rt0,rt2,rt3,rt1,rt2,rt190,rt2,rt47,rt0,rt1,rt1,rt1,rt0,rt1,rt0,rt1,rt2,rt0,rt3,rt367,rt368,rt1,rt484,rt188,rt189] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt74,rt74,rt74,rt29,rt29,rt29,rt74,rt29,rt29,rt29,rt74,rt29,rt29,rt358,rt359,rt188,rt189],
quote90 11937 170798972828 2929880727 210085091 1220851 0 0 0 0 0 0 [rt3,rt2,rt0,rt1,rt1,(250404474,993021),rt2,(153024942,1729580),rt0,rt2,rt2,rt2,rt0,rt2,rt1,rt1,rt2,rt5,rt2,(138684541,1923526),(96115669,2830595),rt2,(177542892,1471664),(137555836,1940534),(140656646,1893810)] [rt235,rt235,rt235,rt235,rt235,rt235,rt235,rt235,rt372,rt372,rt372,rt236,rt236,rt236,rt372,rt236,rt236,rt236,rt372,rt236,rt236,(121213997,2219595),(125902282,2129523),(137555836,1940534),(140656646,1893810)],
quote90 11937 165166312335 3802813274 183548171 1421895 0 0 0 0 0 0 [rt3,rt3,rt3,rt3,rt0,rt190,rt0,rt47,rt3,rt5,rt5,rt7,rt1,rt3,rt1,rt3,rt0,rt5,rt3,rt367,rt368,rt1,rt0,rt188,rt189] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt74,rt74,rt74,rt29,rt29,rt29,rt74,rt29,rt29,rt29,rt74,rt29,rt29,rt358,rt359,rt188,rt189],
quote90 11937 171110933537 2648350898 211471133 1213019 0 0 0 0 0 0 [rt3,rt2,rt1,rt2,rt3,rt1,rt2,(154034528,1718043),rt0,rt0,rt3,rt0,rt2,rt0,rt1,rt3,rt5,rt1,rt1,(139069372,1917727),(96382377,2822859),rt2,(177701105,1470353),(137597485,1939906),(140685140,1893380)] [rt237,rt237,rt237,rt237,rt237,rt237,rt237,rt237,rt373,rt373,rt373,rt238,rt238,rt238,rt373,rt238,rt238,rt238,rt373,rt238,rt238,(121318504,2217587),(126014477,2127368),(137597485,1939906),(140685140,1893380)],
quote90 11937 165166312335 3943184222 183548171 1421895 0 0 0 0 0 0 [rt0,rt1,rt0,rt0,rt3,rt0,rt2,rt47,rt7,rt0,rt0,rt5,rt0,rt7,rt0,rt5,rt3,rt1,rt1,rt367,rt368,rt3,rt484,rt188,rt189] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt5,rt3,rt74,rt29,rt29,rt29,rt74,rt29,rt29,rt29,rt74,rt29,rt29,rt358,rt359,rt188,rt189],
quote90 11937 176497674972 2347149098 170456489 1530393 0 0 0 0 0 0 [rt7,rt3,rt12,rt0,rt0,rt0,rt0,rt5,rt0,rt1,rt0,rt3,rt12,rt1,rt5,rt0,rt0,rt12,rt18,(145714382,1817598),(100987720,2689274),rt0,(180433021,1447712),(138316659,1929069),(141177152,1885967)] [rt239,rt239,rt239,rt239,rt239,rt239,rt239,rt239,rt690,rt690,rt690,rt240,rt240,rt240,rt3,rt240,rt240,rt240,rt3,rt240,rt240,(123123060,2182918),(127951780,2090148),(138316659,1929069),(141177152,1885967)],
quote90 0 190548345019 0 250671290 991514 0 0 0 0 0 0 [rt2,rt2,rt3,rt1,rt2,rt2,rt2,(211365887,1213613),rt1,rt3,rt5,rt0,rt2,rt1,rt1,rt0,rt0,rt9,rt0,(160922736,1639333),(121319386,2217570),rt1,(192493882,1347757),rt815,rt816] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,(204575341,1251984),rt1,(204575341,1251984),rt559,rt559,rt559,rt1,rt559,rt559,rt559,(204575341,1251984),rt559,(151212510,1750290),(127253124,2103571),(136504587,1956374),rt815,rt816],
quote90 11937 165166312335 3730628123 183548171 1421895 0 0 0 0 0 0 [rt0,rt1,rt3,rt0,rt3,rt1,rt0,rt47,rt18,rt3,rt1,rt3,rt3,rt5,rt1,rt5,rt3,rt2,rt0,rt367,rt368,rt0,rt484,rt188,rt189] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt74,rt74,rt74,rt29,rt29,rt29,rt74,rt29,rt29,rt29,rt74,rt29,rt29,rt358,rt359,rt188,rt189],
quote90 11937 170021156534 3528953015 206629251 1240378 0 0 0 0 0 0 [rt3,rt1,rt1,rt2,rt0,(246285393,1016297),rt2,(150507726,1758343),rt1,rt9,rt1,rt0,rt0,rt1,rt2,rt2,rt1,rt1,rt5,(137725038,1937984),(98063627,2774092),rt1,(178698432,1462087),(137860031,1935950),(140864757,1890674)] [rt241,rt241,rt241,rt241,rt241,rt241,rt241,rt241,rt374,rt374,rt374,rt305,rt305,rt305,rt374,rt305,rt305,rt305,rt374,rt305,(122226528,2200142),(120953429,2224601),(126721719,2113780),(137860031,1935950),(140864757,1890674)],
quote90 0 179370305145 0 248167535 1005662 0 0 0 0 0 0 [rt9,rt2,rt2,rt2,rt2,rt1,rt2,rt191,rt1,rt1,rt1,rt3,rt0,rt0,rt5,rt1,rt0,rt2,rt3,rt838,rt839,rt0,rt819,rt488,rt489] [rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt199,rt199,rt199,rt306,rt306,rt306,rt199,rt306,rt306,rt306,rt199,rt306,rt842,rt677,rt821,rt488,rt489],
quote90 0 179244809703 0 202924386 1261313 0 0 0 0 0 0 [rt2,rt2,rt1,rt1,rt0,rt1,rt2,rt362,rt1,rt3,rt2,rt0,rt0,rt3,rt3,rt3,rt0,rt0,rt1,(149103210,1774393),(110845119,2438912),rt2,(186280487,1399251),rt822,rt823] [rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt375,rt375,rt375,rt307,rt307,rt307,rt375,rt307,rt307,rt307,rt375,rt307,(138157381,1931469),(124043349,2165237),(132098436,2022767),rt822,rt823],
quote90 11937 168025147989 2038788656 248167535 1005662 0 0 0 0 0 0 [rt1,rt9,rt9,rt1,rt1,rt1,rt9,rt191,rt0,rt1,rt2,rt3,rt2,rt1,rt0,rt3,rt0,rt1,rt9,rt838,rt839,rt1,rt819,rt488,rt489] [rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt199,rt199,rt199,rt308,rt308,rt308,rt199,rt308,rt308,rt308,rt199,rt308,rt842,rt677,rt821,rt488,rt489]]
private theorem success : checkAll pk2_25_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨48789698039235896,67260693750173224,62616689709976736,74845360735112640,57449361751639128,71170047890213392,69377044420277576,76855405873050432⟩,⟨48789697811405624,63862513608229384,58192052147509392,69801015757274880,54588579761675640,67065607453346856,63126070177179232,72139245681792160⟩,⟨24846746368334668,46838499334941944,54873573874311440,62202185913588048,42396158939214144,57128784521488536,58296559765583144,64656563097085392⟩,⟨24846739054697124,44562152679146808,54017996515649088,61443602967814856,42396151625576600,55603821226527856,58296552451945600,63998239649134464⟩,⟨21086024101460548,41866554117677064,51366056237685560,58822252511153608,38875982188909704,52712607421402328,56291360069019816,62055614378083960⟩,⟨21086023951248076,40934833088653376,45310049660228096,55431112682245832,36854395892396192,51480101213948360,51956212219767464,59646569637184112⟩,⟨17725421507986690,37240988725135504,45310041974747536,53547588784147616,35641436519135008,47872324773284608,51444961260476176,57856334628406392⟩,⟨17725421271784578,37240988488933392,41861964180200320,51509263540568984,34148435032003864,46986379866403408,48835557410655912,56183410692001968⟩,⟨10802857037022164,33839592829598892,38413877938114376,49227248264628768,28204623324158036,44609189394021040,45224022850927040,53697033803975480⟩,⟨10802856876764108,31243904129332192,38413877777856320,48008840180256416,28204623163899980,42760787423074200,45224022690668984,52742328184219008⟩,⟨10802856765447468,31243904018015552,38413877666539680,48008840068939776,28204623052583340,42760787311757560,45224022579352344,52742328072902368⟩,⟨8792997080914676,28713099815582060,38413869790614616,46820884467003272,27950640065938064,40958587670410928,45224014703427280,51811482373966352⟩,⟨8792992457235436,28713095191902820,33477053048652048,38919074715134984,26531550776701532,40051509872299920,41688220880301232,49543421504760656⟩,⟨10364002016,15822576289250808,23603428601378792,30237560548053960,19436127238208488,28932658752157168,30816703017444368,37056747000690832⟩,⟨10184925840,7248154113307405,10297904727823950,17546048656205514,12633820782735426,19964427828506304,22931715325633536,30262322371404412⟩]
private theorem credit : claim92 pk2_25_24_0_0 mn introIndices startCap (flat92 78051450746249616) qs92 = true := by decide +kernel
private theorem amount : price pk2_25_24_0_0 lg 78051450746249616 ≤ 129005528106247499 := by decide +kernel
theorem cert : Cert pk2_25_24_0_0 vx1 129005528106247499 := approve _ lg mn tickets _ success 78051450746249616 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_25_24_0_0 129005528106247499 ≤ 132942683450005510 := by decide +kernel
end pk2_25_24_0_0_v
namespace pk2_25_24_24_0_v
private def lg : Ledger := ⟨vx1,vx10,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![837718457296,101054800160,6086034826,0],
vx40,
vx0,
vx21,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,54658245620,20190340885,2624873720],
![6385792909612,520382272647,92475228048,0],
![0,29973142936,43838888714,0],
![33804119729130,541634750288,0,0],
![23136688578751,191255703431,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![4030791122032,168025977089,29283777564,465743626]
  | some i => match i.val with
    | 1 => ![339162335075,51041087759,8669967047,546763001]
    | 3 => ![807376620075,56765299641,12071549547,318316821]
    | 4 => ![1471964133802,52578385776,19235938504,354778694]
    | 5 => ![2981228570182,165167134601,21658692518,641557291]
    | 7 => vx43
    | 9 => vx41
    | 10 => vx43
    | 12 => vx19
    | 13 => vx43
    | 15 => ![3524760619211,177398225989,27609123541,537919674]
    | 16 => ![4615963579204,191080534243,33535062805,402868176]
    | 17 => vx43
    | 18 => ![3345921018532,170465150501,24308187328,578345376]
    | 23 => ![4030791122032,181252785413,29283777564,465742958]
    | 24 => ![4021734799744,181101371757,29217983540,466734420]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(250151034,994454),rt3,rt3,rt0,(171336316,1523101),rt610,rt824,rt611,rt3,rt0,rt1,rt1,rt2,rt1,rt0,rt3,rt0,rt1,rt0,rt612,rt613,rt850,rt851,rt163,rt127] [rt52,rt52,rt52,rt52,rt52,rt52,rt52,rt52,rt114,rt114,rt114,rt53,rt53,rt53,rt114,rt53,rt53,rt53,rt114,rt53,rt53,rt510,rt510,rt163,rt127],
quote90 11937 56764515659 8132172223 236696988 1070477 182902212 1427248 154763391 1709715 106827818 2534757 [rt1,rt1,rt0,rt679,rt5,rt614,rt0,rt615,rt1,rt3,rt0,rt0,rt0,rt0,rt1,rt2,rt3,rt0,rt0,rt616,rt617,(172348609,1514712),(106451987,2543724),rt638,rt639] [rt54,rt54,rt54,rt54,rt54,rt54,rt54,rt54,rt115,rt115,rt115,rt56,rt56,rt56,rt115,rt56,rt56,rt56,rt115,rt56,rt618,rt852,rt852,rt638,rt639],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt2,rt2,rt1,rt2,rt0,rt1,rt1,rt620,rt0,rt0,rt2,rt3,rt2,rt0,rt0,rt0,rt1,rt2,rt3,rt621,(70385291,3914354),(184516529,1413869),(113967564,2364416),rt846,rt847] [rt146,rt146,rt146,rt146,rt146,rt146,rt146,rt146,rt281,rt281,rt281,rt57,rt57,rt57,rt281,rt57,rt57,rt57,rt281,rt57,(115422373,2330864),(106003478,2554424),(106092342,2552304),rt846,rt847],
quote90 11937 165166312335 3297673611 183548171 1421895 0 0 0 0 0 0 [rt5,rt0,rt1,rt5,rt0,rt190,rt0,rt47,rt3,rt0,rt1,rt0,rt7,rt0,rt7,rt5,rt7,rt12,rt5,rt116,rt117,rt700,rt379,rt193,rt127] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt7,rt17,rt17,rt10,rt10,rt10,rt17,rt10,rt10,rt10,rt17,rt10,rt118,rt380,rt381,rt193,rt127],
quote90 11937 165166312335 3653975928 183548171 1421895 0 0 0 0 0 0 [rt0,rt2,rt5,rt2,rt1,rt0,rt1,rt47,rt2,rt0,rt2,rt2,rt5,rt2,rt0,rt1,rt2,rt1,rt0,rt116,rt117,rt700,rt379,rt193,rt210] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt17,rt17,rt17,rt10,rt10,rt10,rt17,rt10,rt10,rt10,rt17,rt10,rt118,rt380,rt381,rt193,rt210],
quote90 11937 175759869970 2748972219 227946321 1119924 0 0 0 0 0 0 [rt0,rt2,rt0,rt2,rt1,rt2,rt2,rt680,rt3,rt9,rt2,rt2,rt0,rt2,rt1,rt0,rt2,rt0,rt2,rt681,rt682,(191395861,1356857),(118216618,2277181),rt853,rt854] [rt72,rt72,rt72,rt72,rt72,rt72,rt72,rt72,rt136,rt136,rt136,rt79,rt79,rt79,rt136,rt79,rt79,rt79,rt136,rt79,rt683,(108447023,2496126),(110047784,2457935),rt853,rt854],
quote90 11937 165166312335 3802813274 183548171 1421895 0 0 0 0 0 0 [rt7,rt1,rt5,rt3,rt0,rt190,rt1,rt47,rt3,rt7,rt0,rt3,rt0,rt3,rt3,rt1,rt3,rt3,rt0,rt116,rt117,rt0,rt379,rt193,rt210] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt17,rt17,rt17,rt10,rt10,rt10,rt17,rt10,rt10,rt10,rt17,rt10,rt118,rt380,rt381,rt193,rt210],
quote90 11937 182167633840 2228154046 251538765 988464 0 0 0 0 0 0 [rt5,rt1,rt2,rt2,rt5,rt2,rt9,rt684,rt3,rt5,rt1,rt1,rt9,rt0,rt0,rt0,rt0,rt2,rt1,rt685,rt686,(190975634,1360339),(117957063,2282167),rt855,rt856] [rt73,rt73,rt73,rt73,rt73,rt73,rt73,rt73,rt137,rt137,rt137,rt80,rt80,rt80,rt137,rt80,rt80,rt80,rt137,rt80,rt687,rt857,rt857,rt855,rt856],
quote90 11937 165166312335 3943184222 183548171 1421895 0 0 0 0 0 0 [rt5,rt0,rt0,rt1,rt0,rt3,rt0,rt47,rt7,rt1,rt3,rt5,rt1,rt7,rt0,rt5,rt0,rt0,rt0,rt116,rt117,rt700,rt379,rt193,rt210] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt17,rt17,rt17,rt10,rt10,rt10,rt17,rt10,rt10,rt10,rt17,rt10,rt118,rt380,rt381,rt193,rt210],
quote90 11937 177397423380 2312476023 233975552 1085855 0 0 0 0 0 0 [rt5,rt0,rt5,rt3,rt0,rt3,rt0,rt3,rt3,rt1,rt5,rt3,rt18,rt3,rt7,rt0,rt18,rt5,rt5,(135918938,1965199),(83164535,3294833),(196789918,1312153),(121548285,2213173),(132631929,2014729),(137859633,1935956)] [rt145,rt145,rt145,rt145,rt145,rt145,rt145,rt145,rt382,rt382,rt382,rt309,rt309,rt309,rt382,rt309,rt309,rt309,rt382,rt309,(136378607,1958272),(108901623,2485280),(113149231,2383940),(132631929,2014729),(137859633,1935956)],
quote90 0 191079731218 0 202924386 1261313 0 0 0 0 0 0 [rt2,rt2,rt3,rt2,rt2,rt9,rt1,rt554,rt1,rt1,rt3,rt1,rt2,rt0,rt0,rt0,rt0,rt3,rt0,rt628,rt629,(216768737,1183084),(133888303,1995797),rt858,rt859] [rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt120,rt120,rt120,rt58,rt58,rt58,rt120,rt58,rt58,rt58,rt120,rt58,rt630,(112688166,2394940),(124636546,2153841),rt858,rt859],
quote90 11937 165166312335 3730628123 183548171 1421895 0 0 0 0 0 0 [rt0,rt0,rt1,rt3,rt1,rt190,rt1,rt47,rt3,rt0,rt3,rt1,rt3,rt1,rt3,rt5,rt2,rt1,rt1,rt116,rt117,rt0,rt379,rt193,rt210] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt17,rt17,rt17,rt10,rt10,rt10,rt17,rt10,rt10,rt10,rt17,rt10,rt118,rt380,rt381,rt193,rt210],
quote90 11937 170464363254 3514238625 206001517 1243925 0 0 0 0 0 0 [rt3,rt1,rt5,rt9,rt2,rt1,rt2,(150050487,1763568),rt2,rt1,rt0,rt3,rt3,rt9,rt2,rt2,rt0,rt0,rt1,(128152029,2086301),(79755210,3438286),(193515548,1339289),(119525854,2252028),rt860,rt861] [rt242,rt242,rt242,rt242,rt242,rt242,rt242,rt242,rt383,rt383,rt383,rt310,rt310,rt310,rt383,rt310,rt310,rt310,rt383,rt310,(130787774,2042517),(106792399,2535602),(111266551,2428857),rt860,rt861],
quote90 0 181251999933 0 248167535 1005662 0 0 0 0 0 0 [rt1,rt0,rt2,rt1,rt1,rt1,rt2,rt191,rt3,rt3,rt3,rt0,rt3,rt0,rt0,rt5,rt1,rt3,rt0,rt336,rt337,(206054824,1243624),rt862,rt511,rt512] [rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt43,rt43,rt43,rt59,rt59,rt59,rt43,rt59,rt59,rt59,rt43,rt59,rt338,(109971690,2459750),rt863,rt511,rt512],
quote90 0 181100560833 0 247609959 1008812 0 0 0 0 0 0 [rt2,rt9,rt2,rt2,rt1,rt2,rt1,rt362,rt3,rt0,rt2,rt1,rt3,rt1,rt1,rt1,rt1,rt5,rt3,rt633,rt634,(205889013,1244561),(127168386,2105199),rt864,rt865] [rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt121,rt121,rt121,rt60,rt60,rt60,rt121,rt60,rt60,rt60,rt121,rt60,rt635,(109929649,2460753),(118380980,2274023),rt864,rt865],
quote90 11937 168025147989 2038788656 248167535 1005662 0 0 0 0 0 0 [rt9,rt2,rt2,rt2,rt2,rt2,rt2,rt191,rt0,rt5,rt2,rt0,rt1,rt1,rt1,rt1,rt1,rt1,rt0,rt336,rt337,rt1,rt862,rt511,rt512] [rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt43,rt43,rt43,rt61,rt61,rt61,rt43,rt61,rt61,rt61,rt43,rt61,rt338,(109808146,2463652),rt863,rt511,rt512]]
private theorem success : checkAll pk2_25_24_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨48789678957066744,67260674668004072,62616670627807584,74845341652943504,57449342669469976,71170028808044240,69377025338108424,76855386790881280⟩,⟨48789678749105160,63862494545928912,58192033085208928,69800996694974416,54588560699375184,67065588391046392,63126051114878752,72139226619491696⟩,⟨24846727200281496,46838480166888768,54873554706258280,62202166745534872,42396139771160968,57128765353435368,58296540597529984,64656543929032224⟩,⟨24846722657892648,44562136282342328,54017980118844624,61443586571010376,42396135228772120,55603804829723376,58296536055141136,63998223252329984⟩,⟨21086010635278496,41866540651495008,51366042771503520,58822239044971544,38875968722727648,52712593955220280,56291346602837776,62055600911901920⟩,⟨21086008956987432,40934818094392656,45310034665967448,55431097687985176,36854380898135544,51480086219687712,51956197225506816,59646554642923464⟩,⟨17725409358602838,37240976575751648,45310029825363688,53547576634763760,35641424369751164,47872312623900760,51444949111092328,57856322479022552⟩,⟨17725407986571990,37240975203720800,41861950894987736,51509250255356392,34148421746791288,46986366581190816,48835544125443336,56183397406789376⟩,⟨10802846893604966,33839582686181696,38413867794697176,49227238121211568,28204613180740836,44609179250603848,45224012707509856,53697023660558272⟩,⟨10802846251713422,31243893504281508,38413867152805632,48008829555205728,28204612538849292,42760776798023520,45224012065618312,52742317559168312⟩,⟨10802846121807782,31243893374375868,38413867022899992,48008829425300088,28204612408943652,42760776668117880,45224011935712672,52742317429262672⟩,⟨8792989439573353,28713092174240752,38413862149273304,46820876825661960,27950632424596740,40958580029069616,45224007062085984,51811474732625024⟩,⟨8792986841055153,28713089575722552,33477047432471784,38919069098954672,26531545160521256,40051504256119648,41688215264120976,49543415888580384⟩,⟨8792986633076773,13418239692295416,23603422987926748,30237554934601896,19436121624756432,28932653138705120,30816697403992324,37056741387238784⟩,⟨4642590128,7248148570971693,10297899185488238,17546043113869802,12633815240399714,19964422286170592,22931709783297824,30262316829068700⟩]
private theorem credit : claim92 pk2_25_24_24_0 mn introIndices startCap (flat92 78051430430787264) qs92 = true := by decide +kernel
private theorem amount : price pk2_25_24_24_0 lg 78051430430787264 ≤ 125863938402334505 := by decide +kernel
theorem cert : Cert pk2_25_24_24_0 vx1 125863938402334505 := approve _ lg mn tickets _ success 78051430430787264 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_25_24_24_0 125863938402334505 ≤ 129801093746092516 := by decide +kernel
end pk2_25_24_24_0_v
namespace pk2_25_24_8_0_v
private def lg : Ledger := ⟨vx1,vx10,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx56,
vx40,
![0,90997697105,0,0],
vx21,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx57,
vx58,
vx0,
![31297819838112,464039356546,28325615244,0],
![22909134300221,189049965881,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![4030791129946,168025952397,29283777564,465742958]
  | some i => match i.val with
    | 1 => vx59
    | 3 => vx60
    | 4 => ![1471964133802,52578385776,19235937873,354778694]
    | 5 => vx24
    | 7 => vx24
    | 9 => vx41
    | 10 => vx24
    | 12 => vx19
    | 13 => vx24
    | 15 => ![3524760619211,177398225989,27609123541,537919674]
    | 16 => ![4615963568248,191080534243,33535062805,402868176]
    | 17 => vx24
    | 18 => vx61
    | 23 => ![4030791129946,181252785413,29283777564,465742958]
    | 24 => ![4021734812998,181101371757,29217983540,466734420]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,(201734693,1271173),rt1,(189508344,1372499),rt3,rt610,rt3,rt611,rt1,rt1,(219917484,1165292),rt1,rt1,rt2,rt2,rt3,rt0,rt1,rt0,rt612,rt613,rt825,rt678,rt208,rt209] [rt52,rt52,rt52,rt52,rt52,rt52,rt52,rt52,rt114,rt114,rt114,rt53,rt53,rt53,rt114,rt53,rt53,rt53,rt114,rt53,rt53,rt364,rt364,rt208,rt209],
quote90 11937 56764515659 8132172223 236696988 1070477 182902212 1427248 154763391 1709715 106827818 2534757 [rt0,rt2,rt0,rt679,rt3,rt614,rt5,rt615,rt0,rt0,(237451415,1066214),rt3,rt3,rt0,rt0,rt1,rt1,rt0,rt3,rt616,rt617,(245674675,1019748),(151742201,1744237),rt490,rt491] [rt54,rt54,rt54,rt54,rt54,rt54,rt54,rt54,rt115,rt115,rt115,rt56,rt56,rt56,rt115,rt56,rt56,rt56,rt115,rt56,rt618,rt619,rt619,rt490,rt491],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt2,rt1,rt2,rt2,rt2,rt0,rt1,rt620,rt0,rt0,(274381251,908151),rt5,rt2,rt0,rt5,rt1,rt0,rt1,rt1,rt621,(70385291,3914354),rt2,(159257778,1658358),rt826,rt827] [rt146,rt146,rt146,rt146,rt146,rt146,rt146,rt146,rt281,rt281,rt281,rt57,rt57,rt57,rt281,rt57,rt57,rt57,rt281,rt57,(115422373,2330864),rt828,rt828,rt826,rt827],
quote90 11937 165166312335 3297673611 183548171 1421895 0 0 0 0 0 0 [rt7,rt3,rt1,rt5,rt1,rt1,rt1,rt47,rt3,rt1,rt5,rt1,rt7,rt1,rt7,rt12,rt3,rt18,rt7,rt116,rt117,rt1,rt304,rt70,rt71] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt17,rt17,rt17,rt10,rt10,rt10,rt17,rt10,rt10,rt10,rt17,rt10,rt118,rt119,rt119,rt70,rt71],
quote90 11937 165166312335 3653975928 183548171 1421895 0 0 0 0 0 0 [rt0,rt2,rt0,rt9,rt2,rt1,rt1,rt47,rt0,rt3,rt2,rt2,rt1,rt9,rt1,rt5,rt9,rt3,rt0,rt116,rt117,rt2,rt304,rt70,rt71] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt17,rt17,rt17,rt10,rt10,rt10,rt17,rt10,rt10,rt10,rt17,rt10,rt118,rt119,rt119,rt70,rt71],
quote90 11937 175759869970 2748972219 227946321 1119924 0 0 0 0 0 0 [rt0,rt2,rt0,rt2,rt1,rt2,rt0,rt680,rt3,rt2,rt1,rt2,rt1,rt1,rt9,rt0,rt2,rt1,rt2,rt681,rt682,rt2,(163506832,1609805),rt622,rt623] [rt72,rt72,rt72,rt72,rt72,rt72,rt72,rt72,rt136,rt136,rt136,rt79,rt79,rt79,rt136,rt79,rt79,rt79,rt136,rt79,rt683,rt624,rt624,rt622,rt623],
quote90 11937 165166312335 3802813274 183548171 1421895 0 0 0 0 0 0 [rt7,rt0,rt3,rt0,rt1,rt190,rt3,rt47,rt0,rt5,rt0,rt3,rt1,rt2,rt1,rt1,rt1,rt0,rt3,rt116,rt117,rt3,rt304,rt70,rt71] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt17,rt17,rt17,rt10,rt10,rt10,rt17,rt10,rt10,rt10,rt17,rt10,rt118,rt119,rt119,rt70,rt71],
quote90 11937 182167633840 2228154046 251538765 988464 0 0 0 0 0 0 [rt0,rt1,rt2,rt2,rt0,rt2,rt1,rt684,rt0,rt3,rt3,rt0,rt1,rt5,rt1,rt1,rt1,rt1,rt3,rt685,rt686,rt2,(163247277,1612771),rt625,rt626] [rt73,rt73,rt73,rt73,rt73,rt73,rt73,rt73,rt137,rt137,rt137,rt80,rt80,rt80,rt137,rt80,rt80,rt80,rt137,rt80,rt687,rt627,rt627,rt625,rt626],
quote90 11937 165166312335 3943184222 183548171 1421895 0 0 0 0 0 0 [rt3,rt3,rt1,rt3,rt3,rt0,rt0,rt47,rt7,rt0,rt0,rt3,rt3,rt12,rt3,rt7,rt0,rt1,rt3,rt116,rt117,rt1,rt304,rt70,rt71] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt17,rt17,rt17,rt10,rt10,rt10,rt17,rt10,rt10,rt10,rt17,rt10,rt118,rt119,rt119,rt70,rt71],
quote90 11937 177397423380 2312476023 233975552 1085855 0 0 0 0 0 0 [rt7,rt0,rt7,rt0,rt0,rt1,rt0,rt3,rt0,rt0,rt0,rt3,rt3,rt0,rt5,rt1,rt0,rt18,rt7,(135918938,1965199),(83164535,3294833),rt2,(166838499,1571735),(137093312,1947503),(140448368,1896948)] [rt145,rt145,rt145,rt145,rt145,rt145,rt145,rt145,rt382,rt382,rt382,rt309,rt309,rt309,rt382,rt309,rt309,rt309,rt382,rt309,(136378607,1958272),(118311398,2275360),(118311398,2275360),(137093312,1947503),(140448368,1896948)],
quote90 0 191079731218 0 250671290 991514 0 0 0 0 0 0 [rt1,rt2,rt0,rt2,rt2,rt2,rt2,rt554,rt2,rt3,rt3,rt1,rt2,rt0,rt0,rt0,rt3,rt0,rt1,rt628,rt629,rt2,(179178517,1458109),rt492,rt493] [rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt120,rt120,rt120,rt58,rt58,rt58,rt120,rt58,rt58,rt58,rt120,rt58,rt630,rt631,rt631,rt492,rt493],
quote90 11937 165166312335 3730628123 183548171 1421895 0 0 0 0 0 0 [rt3,rt0,rt0,rt5,rt0,rt190,rt1,rt47,rt7,rt0,rt0,rt3,rt0,rt0,rt1,rt3,rt3,rt0,rt0,rt116,rt117,rt0,rt304,rt70,rt71] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt17,rt17,rt17,rt10,rt10,rt10,rt17,rt10,rt10,rt10,rt17,rt10,rt118,rt119,rt119,rt70,rt71],
quote90 11937 170496264022 3513179525 206136713 1243161 0 0 0 0 0 0 [rt0,rt2,rt0,rt2,rt1,rt832,(304051711,803831),rt833,rt2,rt9,rt2,rt5,rt1,rt2,rt2,rt1,rt0,rt1,rt1,rt834,rt835,rt2,(164840900,1594561),rt494,rt495] [rt110,rt110,rt110,rt110,rt110,rt110,rt110,rt110,rt192,rt192,rt192,rt132,rt132,rt132,rt192,rt132,rt132,rt132,rt192,rt132,rt836,rt632,rt632,rt494,rt495],
quote90 0 181251999933 0 248167535 1005662 0 0 0 0 0 0 [rt9,rt1,rt2,rt9,rt9,(295795671,832859),rt2,rt191,rt0,rt3,rt1,rt1,rt0,rt3,rt0,rt3,rt3,rt1,rt3,rt336,rt337,(279380890,890573),rt688,rt231,rt232] [rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt43,rt43,rt43,rt59,rt59,rt59,rt43,rt59,rt59,rt59,rt43,rt59,rt338,rt339,rt339,rt231,rt232],
quote90 0 181100560833 0 247609959 1008812 0 0 0 0 0 0 [rt9,rt2,rt2,rt2,rt2,rt2,rt2,rt362,rt0,rt0,rt1,rt0,rt1,rt5,rt0,rt3,rt3,rt0,rt3,rt633,rt634,rt2,(172458600,1513800),rt496,rt497] [rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt121,rt121,rt121,rt60,rt60,rt60,rt121,rt60,rt60,rt60,rt121,rt60,rt635,rt636,rt636,rt496,rt497],
quote90 11937 168025147989 2038788656 248167535 1005662 0 0 0 0 0 0 [rt2,rt2,rt0,rt9,rt1,rt2,rt2,rt191,rt0,rt5,rt1,rt0,rt2,rt3,rt3,rt0,rt0,rt2,rt0,rt336,rt337,rt2,rt688,rt231,rt232] [rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt43,rt43,rt43,rt61,rt61,rt61,rt43,rt61,rt61,rt61,rt43,rt61,rt338,rt339,rt339,rt231,rt232]]
private theorem success : checkAll pk2_25_24_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨48789747453012680,67260743163950008,62616739123753520,74845410148889440,57449411165415912,71170097303990176,69377093834054360,76855455286827200⟩,⟨48789747208745624,63862563005569384,58192101544849392,69801065154614880,54588629159015640,67065656850686856,63126119574519232,72139295079132160⟩,⟨34792290617091484,45690243009129752,54873623222007280,62202235261283888,42396208286909976,57128833869184368,58296609113278984,64656612444781224⟩,⟨24846778098028840,44562191722478512,54018035558980808,61443642011146576,42396190668908312,55603860269859568,58296591495277320,63998278692466176⟩,⟨21086052227194412,41866582243410928,51366084363419432,58822280636887472,38876010314643560,52712635547136192,56291388194753688,62055642503817824⟩,⟨21086050548903340,40934859686308648,45310076257883360,55431139279901088,36854422490051448,51480127811603632,51956238817422720,59646596234839360⟩,⟨17725437181137382,37241004398286224,45310057647898248,53547604457298336,35641452192285716,47872340446435328,51444976933626888,57856350301557088⟩,⟨17725435809106526,37241003026255368,41861978717522280,51509278077890960,34148449569325828,46986394403725376,48835571947977872,56183425229323928⟩,⟨10802858911268794,33839594703845540,38413879812361000,49227250138875416,28204625198404660,44609191268267680,45224024725173680,53697035678222120⟩,⟨10802858269377250,31243905521945344,38413879170469456,48008841572869576,28204624556513116,42760788815687352,45224024083282136,52742329576832160⟩,⟨10802858147162722,31243905399730816,38413879048254928,48008841450655048,28204624434298588,42760788693472824,45224023961067608,52742329454617632⟩,⟨8792987519204161,28713090253871544,38413860228904088,46820874905292760,27950630504227548,40958578108700408,45224005141716768,51811472812255832⟩,⟨8792984079677961,28713086814345344,33477044671094572,38919066337577504,26531542399144064,40051501494742440,41688212502743768,49543413127203184⟩,⟨1973740460,15822567898989400,23603420211117228,30237552157792392,19436118847946920,28932650361895600,30816694627182800,37056738610429264⟩,⟨1860213932,7248145788595497,10297896403112042,17546040331493606,12633812458023518,19964419503794396,22931707000921628,30262314046692504⟩]
private theorem credit : claim92 pk2_25_24_8_0 mn introIndices startCap (flat92 78051498626499520) qs92 = true := by decide +kernel
private theorem amount : price pk2_25_24_8_0 lg 78051498626499520 ≤ 126198440389277566 := by decide +kernel
theorem cert : Cert pk2_25_24_8_0 vx1 126198440389277566 := approve _ lg mn tickets _ success 78051498626499520 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_25_24_8_0 126198440389277566 ≤ 130135595733035577 := by decide +kernel
end pk2_25_24_8_0_v
namespace pk2_25_25_24_0_v
private def lg : Ledger := ⟨vx1,vx10,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![837718457296,101054800160,6086034826,0],
vx40,
vx0,
vx21,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,575040518267,20190340885,0],
![6385792909612,0,92475228048,2624873720],
![0,29973142936,43838888714,0],
![33804119729130,732890453718,0,0],
vx9] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![4030791122032,168025977089,29283777564,465743626]
  | some i => match i.val with
    | 1 => ![339162335075,51041087759,8669967047,546763001]
    | 3 => ![807376620075,56765299641,12071549547,318316821]
    | 4 => ![1486498354443,51596681600,19235938504,385046874]
    | 5 => vx25
    | 7 => vx25
    | 9 => vx41
    | 10 => vx25
    | 12 => vx19
    | 13 => vx25
    | 15 => ![3507291958240,177735398879,27755618509,540947396]
    | 16 => ![4615963579204,191080521101,33535062805,402868176]
    | 17 => vx25
    | 18 => ![3345921018532,170465150501,24308187328,578345376]
    | 23 => ![4030791122032,181252785413,29283777564,465742958]
    | 24 => ![4021734797668,181101371757,29217983540,466734420]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(250151034,994454),(201734693,1271173),rt3,rt3,rt0,rt610,rt824,rt611,rt1,rt0,(219917484,1165292),rt1,rt1,rt0,rt1,rt0,rt1,rt1,rt0,rt612,rt613,rt850,rt851,rt163,rt127] [rt52,rt52,rt52,rt52,rt52,rt52,rt52,rt52,rt114,rt114,rt114,rt53,rt53,rt53,rt114,rt53,rt53,rt53,rt114,rt53,rt53,rt510,rt510,rt163,rt127],
quote90 11937 56764515659 8132172223 236696988 1070477 182902212 1427248 154763391 1709715 106827818 2534757 [rt1,rt2,rt1,rt1,rt0,rt614,rt3,rt615,rt0,rt1,rt1,rt0,rt3,rt3,rt0,rt1,rt5,rt3,rt1,rt616,rt617,(172348609,1514712),(106451987,2543724),rt638,rt639] [rt54,rt54,rt54,rt54,rt54,rt54,rt54,rt54,rt115,rt115,rt115,rt56,rt56,rt56,rt115,rt56,rt56,rt56,rt115,rt56,rt618,rt852,rt852,rt638,rt639],
quote90 11937 51595897299 8113847135 204849302 1250436 204849302 1250436 160421219 1645064 80404011 3407490 [rt2,rt2,rt1,rt2,rt1,(233065848,1090995),(288419017,858795),rt620,rt0,rt5,rt2,rt1,rt2,rt0,rt0,rt0,rt3,rt2,rt3,rt621,(70662368,3899219),(184782637,1411664),(114131927,2360495),(130679579,2044147),(136523963,1956082)] [rt148,rt148,rt148,rt148,rt148,rt148,rt148,rt148,rt282,rt282,rt282,rt57,rt57,rt57,rt282,rt57,rt57,rt57,rt282,rt57,(115876741,2322135),(106003478,2554424),(106245347,2548654),(130679579,2044147),(136523963,1956082)],
quote90 11937 165166312335 3297673611 183548171 1421895 0 0 0 0 0 0 [rt18,rt5,rt0,rt3,rt3,rt0,rt5,rt47,rt7,rt0,rt1,rt1,rt3,rt0,rt5,rt7,rt7,rt3,rt5,rt116,rt117,rt700,rt379,rt193,rt210] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt17,rt17,rt17,rt10,rt10,rt10,rt17,rt10,rt10,rt10,rt17,rt10,rt118,rt380,rt381,rt193,rt210],
quote90 11937 165166312335 3653975928 183548171 1421895 0 0 0 0 0 0 [rt3,rt0,rt0,rt0,rt1,rt190,rt1,rt47,rt0,rt1,rt1,rt2,rt1,rt1,rt1,rt0,rt1,rt0,rt3,rt116,rt117,rt700,rt379,rt193,rt210] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt17,rt17,rt17,rt10,rt10,rt10,rt17,rt10,rt10,rt10,rt17,rt10,rt118,rt380,rt381,rt193,rt210],
quote90 11937 175759869970 2748972219 227946321 1119924 0 0 0 0 0 0 [rt1,rt9,rt3,rt2,rt1,rt2,rt2,rt680,rt0,rt2,rt1,rt2,rt1,rt2,rt2,rt3,rt2,rt1,rt2,rt681,rt682,(191395861,1356857),(118216618,2277181),rt853,rt854] [rt72,rt72,rt72,rt72,rt72,rt72,rt72,rt72,rt136,rt136,rt136,rt79,rt79,rt79,rt136,rt79,rt79,rt79,rt136,rt79,rt683,(108447023,2496126),(110047784,2457935),rt853,rt854],
quote90 11937 165166312335 3802813274 183548171 1421895 0 0 0 0 0 0 [rt3,rt3,rt3,rt3,rt0,rt190,rt0,rt47,rt3,rt5,rt3,rt5,rt1,rt0,rt3,rt0,rt3,rt3,rt2,rt116,rt117,rt0,rt379,rt193,rt210] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt17,rt17,rt17,rt10,rt10,rt10,rt17,rt10,rt10,rt10,rt17,rt10,rt118,rt380,rt381,rt193,rt210],
quote90 11937 182167633840 2228154046 251538765 988464 0 0 0 0 0 0 [rt0,rt2,rt2,rt0,rt1,rt2,rt2,rt684,rt0,rt1,rt3,rt5,rt1,rt0,rt3,rt0,rt0,rt2,rt1,rt685,rt686,(190975634,1360339),(117957063,2282167),rt855,rt856] [rt73,rt73,rt73,rt73,rt73,rt73,rt73,rt73,rt137,rt137,rt137,rt80,rt80,rt80,rt137,rt80,rt80,rt80,rt137,rt80,rt687,rt857,rt857,rt855,rt856],
quote90 11937 165166312335 3943184222 183548171 1421895 0 0 0 0 0 0 [rt0,rt1,rt5,rt0,rt3,rt3,rt0,rt47,rt5,rt1,rt0,rt7,rt1,rt7,rt3,rt5,rt1,rt0,rt3,rt116,rt117,rt0,rt379,rt193,rt210] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt17,rt17,rt17,rt10,rt10,rt10,rt17,rt10,rt10,rt10,rt17,rt10,rt118,rt380,rt381,rt193,rt210],
quote90 11937 177734612932 2299481948 202924386 1261313 0 0 0 0 0 0 [rt7,rt0,rt12,rt1,rt0,rt0,rt1,(171330926,1523146),rt0,rt0,rt0,rt1,rt18,rt1,rt7,rt1,rt7,rt7,rt7,(136263632,1960005),(82831522,3308424),rt0,(121350740,2216968),(132579925,2015512),(137824055,1936492)] [rt147,rt147,rt147,rt147,rt147,rt147,rt147,rt147,rt327,rt327,rt327,rt167,rt167,rt167,rt327,rt167,rt167,rt167,rt327,rt167,(135832511,1966501),(108995230,2483047),(112965336,2388327),(132579925,2015512),(137824055,1936492)],
quote90 0 191079731218 0 202924386 1261313 0 0 0 0 0 0 [rt2,rt1,rt3,rt2,rt2,rt2,rt2,rt554,rt5,rt5,rt1,rt0,rt0,rt3,rt0,rt5,rt1,rt1,rt0,rt628,rt629,(216768737,1183084),(133888303,1995797),rt858,rt859] [rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt120,rt120,rt120,rt58,rt58,rt58,rt120,rt58,rt58,rt58,rt120,rt58,rt630,(112688166,2394940),(124636546,2153841),rt858,rt859],
quote90 11937 165166312335 3730628123 183548171 1421895 0 0 0 0 0 0 [rt0,rt0,rt1,rt1,rt3,rt190,rt3,rt47,rt180,rt5,rt0,rt5,rt5,rt3,rt5,rt5,rt5,rt5,rt3,rt116,rt117,rt0,rt379,rt193,rt210] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt17,rt17,rt17,rt10,rt10,rt10,rt17,rt10,rt10,rt10,rt17,rt10,rt118,rt380,rt381,rt193,rt210],
quote90 11937 170464363254 3514238625 206001517 1243925 0 0 0 0 0 0 [rt3,rt2,rt1,rt2,rt2,(245537184,1020525),rt1,(150050487,1763568),rt2,rt2,rt2,rt3,rt0,rt9,rt1,rt1,rt0,rt3,rt0,(128152029,2086301),(79755210,3438286),(193515548,1339289),(119525854,2252028),rt860,rt861] [rt242,rt242,rt242,rt242,rt242,rt242,rt242,rt242,rt383,rt383,rt383,rt310,rt310,rt310,rt383,rt310,rt310,rt310,rt383,rt310,(130787774,2042517),(106792399,2535602),(111266551,2428857),rt860,rt861],
quote90 0 181251999933 0 248167535 1005662 0 0 0 0 0 0 [rt2,rt2,rt2,rt2,rt1,(295795671,832859),rt2,rt191,rt0,rt3,rt1,rt3,rt5,rt3,rt0,rt0,rt0,rt1,rt5,rt336,rt337,rt1,rt862,rt511,rt512] [rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt43,rt43,rt43,rt59,rt59,rt59,rt43,rt59,rt59,rt59,rt43,rt59,rt338,(109971690,2459750),rt863,rt511,rt512],
quote90 0 181100560833 0 247609959 1008812 0 0 0 0 0 0 [rt2,rt2,rt2,rt1,rt1,(295131085,835196),rt2,rt362,rt0,rt0,(306053717,796793),rt0,rt1,rt5,rt1,rt0,rt0,rt0,rt0,rt633,rt634,rt1,(127168386,2105199),rt864,rt865] [rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt121,rt121,rt121,rt60,rt60,rt60,rt121,rt60,rt60,rt60,rt121,rt60,rt635,(109929649,2460753),(118380980,2274023),rt864,rt865],
quote90 11937 168025147989 1149191088 248167535 1005662 0 0 0 0 0 0 [rt0,rt1,rt0,rt2,rt2,rt2,rt1,rt191,rt5,rt0,rt2,rt3,rt1,rt0,rt0,rt0,rt5,rt1,rt3,rt336,rt337,(206054824,1243624),rt862,rt511,rt512] [rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt43,rt43,rt43,rt61,rt61,rt61,rt43,rt61,rt61,rt61,rt43,rt61,rt338,(109808146,2463652),rt863,rt511,rt512]]
private theorem success : checkAll pk2_25_25_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨46782733265302432,65253728976239768,60609724936043272,72838395961179200,55442396977705664,69163083116279936,67370079646344120,74848441099116960⟩,⟨46782733057340848,61855548854164608,56185087393444616,67794051003210104,52581615007610880,65058642699282088,61119105423114448,70132280927727376⟩,⟨32785276549461268,43683228941499536,52866609154377056,60195221193653632,40389194219279752,55121819801554152,56289595045648768,62649598377151008⟩,⟨22839778569555708,42555192194005384,52011036030507672,59436642482673424,40389191140435176,53596860741386432,56289591966804192,61991279163993040⟩,⟨19079068132434288,39859598148650800,49359100268659312,56815296542127328,36869026219883440,50705651452376056,54284404099993568,60048658409057704⟩,⟨19079066454143216,38927875591548496,43303092163123232,53424155185140944,34847438395291328,49473143716843488,49949254722662600,57639612140079248⟩,⟨15718468420237568,35234035637386372,43303088886998408,51540635696398488,33634483431385884,45865371685535472,49438008172727056,55849381540657272⟩,⟨15718467048206712,35234034265355516,39855009956622448,49502309316991120,32141480808426000,44979425642825528,46828603187078048,54176456468424088⟩,⟨8795907731380158,31832643523956880,36406928632472376,47220298958986776,26197674018516028,42602240088379032,43217073545285048,51690084498333488⟩,⟨8795907464495558,29236954717063632,36406928365587776,46001890767987872,26197673751631428,40753838010805640,43217073278400448,50735378771950464⟩,⟨8795907334589926,29236954587158000,36406928235682144,46001890638082240,26197673621725796,40753837880900008,43217073148494816,50735378642044832⟩,⟨6786052257239503,26706154991906868,36406924966939440,44813939643328088,25943695242262892,38951642846735736,43217069879752112,49804537550291176⟩,⟨6786049658721303,26706152393388668,31470110250137920,36912131916620824,24524607978187404,38044567073785760,39681278081787104,47536478706246520⟩,⟨6786049450742911,11411302509961594,21596485805592884,28230617752268024,17429184442422570,26925715956371236,28809760221658452,35049804204904908⟩,⟨4083031244,7081464247325810,9358297628349672,16439757792644238,11733162820604438,18897086102288316,21091456365922868,28255379647606740⟩]
private theorem credit : claim92 pk2_25_25_24_0 mn introIndices startCap (flat92 76044484739022944) qs92 = true := by decide +kernel
private theorem amount : price pk2_25_25_24_0 lg 76044484739022944 ≤ 123856992710565291 := by decide +kernel
theorem cert : Cert pk2_25_25_24_0 vx1 123856992710565291 := approve _ lg mn tickets _ success 76044484739022944 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_25_25_24_0 123856992710565291 ≤ 127645160867173358 := by decide +kernel
end pk2_25_25_24_0_v
namespace pk2_25_25_8_0_v
private def lg : Ledger := ⟨vx1,vx10,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![837718457296,101054800160,30156444930,0],
vx0,
vx0,
vx21,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx57,
vx58,
vx0,
![31297819838112,653089322426,28325615244,0],
vx7] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![4030791129946,168025952397,29283777506,465742958]
  | some i => match i.val with
    | 1 => vx59
    | 3 => vx60
    | 4 => ![1486498394567,51596681600,19235937874,385046874]
    | 5 => vx26
    | 7 => vx26
    | 9 => ![3230147957482,175760661472,26897674322,589101442]
    | 10 => vx26
    | 12 => vx19
    | 13 => vx26
    | 15 => ![3507291967018,177735398879,27755618510,540947396]
    | 16 => ![4615963568248,191080534243,33535062806,402868176]
    | 17 => vx26
    | 18 => vx61
    | 23 => ![4030791129946,181252785413,29283777506,465742958]
    | 24 => ![4021734812998,181101371757,29217983480,466734420]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt3,(201734693,1271173),rt1,rt0,(171336316,1523101),rt610,rt3,rt611,rt2,rt2,rt0,rt2,rt1,rt2,rt1,rt1,rt0,rt3,rt3,rt612,rt613,rt825,rt678,rt208,rt209] [rt52,rt52,rt52,rt52,rt52,rt52,rt52,rt52,rt114,rt114,rt114,rt53,rt53,rt53,rt114,rt53,rt53,rt53,rt114,rt53,rt53,rt364,rt364,rt208,rt209],
quote90 11937 56764515659 8132172223 236696988 1070477 182902212 1427248 154763391 1709715 106827818 2534757 [rt0,rt2,rt5,rt679,rt1,rt614,rt3,rt615,rt1,rt0,(237451415,1066214),rt2,rt3,rt3,rt5,rt2,rt5,rt0,rt1,rt616,rt617,(245674675,1019748),(151742201,1744237),rt490,rt491] [rt54,rt54,rt54,rt54,rt54,rt54,rt54,rt54,rt115,rt115,rt115,rt56,rt56,rt56,rt115,rt56,rt56,rt56,rt115,rt56,rt618,rt619,rt619,rt490,rt491],
quote90 11937 51595897299 8113847135 204849302 1250436 204849302 1250436 160421219 1645064 80404011 3407490 [rt2,rt1,rt2,rt1,(316075642,761556),rt1,rt2,rt620,rt3,rt3,rt2,rt0,rt9,rt0,rt0,rt1,rt3,rt2,rt0,rt621,(70662368,3899219),rt2,(159422141,1656480),rt843,rt844] [rt148,rt148,rt148,rt148,rt148,rt148,rt148,rt148,rt282,rt282,rt282,rt57,rt57,rt57,rt282,rt57,rt57,rt57,rt282,rt57,(115876741,2322135),(113052183,2386255),(113052183,2386255),rt843,rt844],
quote90 11937 165166312335 3297673611 183548171 1421895 0 0 0 0 0 0 [rt12,rt3,rt3,rt0,rt5,rt0,rt3,rt47,rt5,rt0,rt0,rt0,rt18,rt0,rt3,rt7,rt3,rt12,rt12,rt116,rt117,rt2,rt304,rt70,rt71] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt17,rt17,rt17,rt10,rt10,rt10,rt17,rt10,rt10,rt10,rt17,rt10,rt118,rt119,rt119,rt70,rt71],
quote90 11937 165166312335 3653975928 183548171 1421895 0 0 0 0 0 0 [rt0,rt2,rt0,rt1,rt2,rt1,rt1,rt47,rt1,rt3,rt1,rt9,rt1,rt2,rt1,rt0,rt9,rt0,rt1,rt116,rt117,rt2,rt304,rt70,rt71] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt17,rt17,rt17,rt10,rt10,rt10,rt17,rt10,rt10,rt10,rt17,rt10,rt118,rt119,rt119,rt70,rt71],
quote90 11937 175759869970 2748972219 227946321 1119924 0 0 0 0 0 0 [rt0,rt2,rt3,rt2,rt9,rt2,rt2,rt680,rt1,rt1,rt2,rt2,rt0,rt0,rt9,rt1,rt2,rt1,rt2,rt681,rt682,rt1,(163506832,1609805),rt622,rt623] [rt72,rt72,rt72,rt72,rt72,rt72,rt72,rt72,rt136,rt136,rt136,rt79,rt79,rt79,rt136,rt79,rt79,rt79,rt136,rt79,rt683,rt624,rt624,rt622,rt623],
quote90 11937 165166312335 3802813274 183548171 1421895 0 0 0 0 0 0 [rt12,rt1,rt7,rt3,rt0,rt1,rt5,rt47,rt0,rt5,rt0,rt7,rt3,rt1,rt0,rt3,rt0,rt3,rt3,rt116,rt117,rt3,rt3,rt70,rt71] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt17,rt17,rt17,rt10,rt10,rt10,rt17,rt10,rt10,rt10,rt17,rt10,rt118,rt119,rt119,rt70,rt71],
quote90 11937 182167633840 2228154046 251538765 988464 0 0 0 0 0 0 [rt0,rt2,rt1,rt2,rt1,rt2,rt2,rt684,rt0,rt0,rt0,rt0,rt2,rt1,rt0,rt0,rt3,rt1,rt0,rt685,rt686,(264301700,943590),(163247277,1612771),rt625,rt626] [rt73,rt73,rt73,rt73,rt73,rt73,rt73,rt73,rt137,rt137,rt137,rt80,rt80,rt80,rt137,rt80,rt80,rt80,rt137,rt80,rt687,rt627,rt627,rt625,rt626],
quote90 11937 165166312335 3943184222 183548171 1421895 0 0 0 0 0 0 [rt0,rt3,rt0,rt3,rt3,rt190,rt1,rt47,rt7,rt1,rt5,rt5,rt0,rt7,rt1,rt7,rt3,rt0,rt3,rt116,rt117,rt1,rt304,rt70,rt71] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt17,rt17,rt17,rt10,rt10,rt10,rt17,rt10,rt10,rt10,rt17,rt10,rt118,rt119,rt119,rt70,rt71],
quote90 11937 177734612932 2299481948 235217034 1078840 0 0 0 0 0 0 [rt5,rt3,rt5,rt0,rt0,rt1,rt1,rt0,rt5,rt0,rt2,rt0,rt5,rt0,rt7,rt3,rt5,rt5,rt12,(136263632,1960005),(82831522,3308424),rt1,(166640954,1573992),rt829,rt830] [rt147,rt147,rt147,rt147,rt147,rt147,rt147,rt147,rt5,rt5,rt327,rt167,rt167,rt167,rt327,rt167,rt167,rt167,rt327,rt167,(135832511,1966501),rt831,rt831,rt829,rt830],
quote90 0 191079731218 0 202924386 1261313 0 0 0 0 0 0 [rt2,rt1,rt1,rt9,rt1,rt1,rt2,rt554,rt0,rt1,rt0,rt3,rt9,rt3,rt3,rt1,rt1,rt1,rt0,rt628,rt629,rt2,(179178517,1458109),rt492,rt493] [rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt46,rt120,rt120,rt120,rt58,rt58,rt58,rt120,rt58,rt58,rt58,rt120,rt58,rt630,rt631,rt631,rt492,rt493],
quote90 11937 165166312335 3730628123 183548171 1421895 0 0 0 0 0 0 [rt1,rt0,rt1,rt0,rt3,rt1,rt0,rt47,rt180,rt1,rt0,rt3,rt0,rt3,rt0,rt5,rt0,rt3,rt5,rt116,rt117,rt0,rt304,rt70,rt71] [rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt6,rt17,rt17,rt17,rt10,rt10,rt10,rt17,rt10,rt10,rt10,rt17,rt10,rt118,rt119,rt119,rt70,rt71],
quote90 11937 170496264022 3513179525 206136713 1243161 0 0 0 0 0 0 [rt3,rt2,rt5,rt2,rt2,rt832,rt2,rt833,rt9,rt1,rt1,rt5,rt3,rt2,rt0,rt2,rt0,rt3,rt5,rt834,rt835,rt1,(164840900,1594561),rt494,rt495] [rt110,rt110,rt110,rt110,rt110,rt110,rt110,rt110,rt192,rt192,rt192,rt132,rt132,rt132,rt192,rt132,rt132,rt132,rt192,rt132,rt836,rt632,rt632,rt494,rt495],
quote90 0 181251999933 0 248167535 1005662 0 0 0 0 0 0 [rt1,rt1,rt2,rt1,rt0,rt1,rt2,rt191,rt0,rt0,rt1,rt0,rt5,rt0,rt1,rt1,rt1,rt0,rt1,rt336,rt337,rt2,rt0,rt231,rt232] [rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt43,rt43,rt43,rt59,rt59,rt59,rt43,rt59,rt59,rt59,rt43,rt59,rt338,rt339,rt339,rt231,rt232],
quote90 0 181100560833 0 247609959 1008812 0 0 0 0 0 0 [rt9,rt1,rt1,rt2,rt1,rt2,rt9,rt362,rt1,rt1,(306053717,796793),rt0,rt1,rt3,rt1,rt0,rt1,rt3,rt3,rt633,rt634,rt1,(172458600,1513800),rt496,rt497] [rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt28,rt121,rt121,rt121,rt60,rt60,rt60,rt121,rt60,rt60,rt60,rt121,rt60,rt635,rt636,rt636,rt496,rt497],
quote90 11937 168025147989 1149191088 248167535 1005662 0 0 0 0 0 0 [rt3,rt2,rt0,rt2,rt9,rt0,rt1,rt191,rt3,rt0,rt2,rt1,rt1,rt0,rt0,rt0,rt3,rt1,rt5,rt336,rt337,rt1,rt688,rt231,rt232] [rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt16,rt43,rt43,rt43,rt61,rt61,rt61,rt43,rt61,rt61,rt61,rt43,rt61,rt338,rt339,rt339,rt231,rt232]]
private theorem success : checkAll pk2_25_25_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨46782738494350024,65253734205287360,60609730165090864,72838401190226784,55442402206753256,69163088345327528,67370084875391712,74848446328164560⟩,⟨46782738250082968,61855554046906728,56185092586186736,67794056195952224,52581620200353000,65058647892024208,61119110615856568,70132286120469496⟩,⟨32785281742611140,43683234134649408,52866614347526928,60195226386803504,40389199412429624,55121824994704024,56289600238798624,62649603570300880⟩,⟨22839782546901700,42555196171351376,52011040007853656,59436646460019416,40389195117781168,53596864718732424,56289595944150168,61991283141339032⟩,⟨19079070842746192,39859600858962704,49359102978971216,56815299252439240,36869028930195344,50705654162687976,54284406810305464,60048661119369608⟩,⟨19079069164127784,38927878301533040,43303094873107800,53424157895125528,34847441105275896,49473146426828064,49949257432647168,57639614850063816⟩,⟨15718469776455874,35234036993604684,43303090243216720,51540637052616792,33634484787604196,45865373041753792,49438009528945368,55849382896875584⟩,⟨15718468404425026,35234035621573836,39855011312840768,49502310673209432,32141482164644320,44979426999043848,46828604543296368,54176457824642408⟩,⟨8795907377831064,31832643170407784,36406928278923280,47220298605437680,26197673664966932,42602239734829944,43217073191735952,51690084144784392⟩,⟨8795907101867480,29236954354435560,36406928002959696,46001890405359792,26197673389003348,40753837648177568,43217072915772368,50735378409322384⟩,⟨8795906979608440,29236954232176520,36406927880700656,46001890283100752,26197673266744308,40753837525918528,43217072793513328,50735378287063344⟩,⟨6786050691636223,26706153426303596,36406923401336160,44813938077724808,25943693676659612,38951641281132456,43217068314148832,49804535984687896⟩,⟨6786047252110023,26706149986777396,31470107843526640,36912129510009536,24524605571576124,38044564667174488,39681275675175824,47536476299635240⟩,⟨6786047035641931,11411300094860614,21596483390491904,28230615337167044,17429182027321590,26925713541270260,28809757806557472,35049801789803928⟩,⟨1663184388,7081461827478954,9358295208502816,16439755372797382,11733160400757582,18897083682441460,21091453946076012,28255377227759884⟩]
private theorem credit : claim92 pk2_25_25_8_0 mn introIndices startCap (flat92 76044489667836864) qs92 = true := by decide +kernel
private theorem amount : price pk2_25_25_8_0 lg 76044489667836864 ≤ 124191431430522984 := by decide +kernel
theorem cert : Cert pk2_25_25_8_0 vx1 124191431430522984 := approve _ lg mn tickets _ success 76044489667836864 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_25_25_8_0 124191431430522984 ≤ 127979599587131051 := by decide +kernel
end pk2_25_25_8_0_v
namespace pk2_28_0_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2308611988614,56562719091,22064886638,0],
![0,109744932494,0,0],
![0,0,740841816,0],
vx62,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,146158622767,0],
![13686868686680,699672647378,0,1994871623],
![0,3062052218,38949546781,0],
![29938890983030,569916563901,0,0],
vx35] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2706974110946,147432658804,25872311834,531600714]
  | some i => match i.val with
    | 1 => ![339162335895,51041092743,8669967009,546762889]
    | 3 => ![767009209253,58285707578,12759172987,270022592]
    | 4 => ![1436494784802,54320831969,19386698829,319950399]
    | 5 => vx27
    | 7 => vx27
    | 9 => ![2214112568485,143871023208,22241633854,657328808]
    | 10 => vx27
    | 12 => ![2190191190738,143888715084,21130388439,665252368]
    | 13 => vx27
    | 15 => ![2342662260485,144360323724,25263679959,620333964]
    | 16 => ![3153358555646,154765825065,30138694852,452860732]
    | 17 => vx27
    | 18 => ![2221590989485,143865484734,21437043929,654851622]
    | 23 => ![2706974110946,147432658804,25872311834,531600714]
    | 24 => ![2701267335956,147375235750,25817769034,532901796]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt5,rt0,rt1,rt729,rt453,rt430,rt3,rt431,rt5,rt0,rt3,rt2,rt3,rt1,rt2,rt3,rt1,rt0,rt0,(81636706,3357184),(67725881,4075958),rt1,(194955189,1327358),rt184,rt142] [rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt283,rt283,rt283,rt149,rt149,rt149,rt283,rt149,rt149,rt149,rt283,rt149,rt149,rt866,rt866,rt184,rt142],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt1,rt1,rt0,rt440,rt5,rt433,rt0,rt434,rt0,rt3,rt0,rt1,rt1,rt0,rt0,rt1,rt1,rt3,rt0,(91258367,2990925),(75882178,3622120),rt1,(199793552,1287260),rt458,rt459] [rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt284,rt284,rt284,rt168,rt168,rt168,rt284,rt168,rt168,rt168,rt284,rt168,(79012179,3473554),(118174631,2277988),(118429710,2273087),rt458,rt459],
quote90 11937 54320046280 8055033943 217718796 1177716 217718796 1177716 172826437 1510752 96087418 2831415 [rt2,rt1,rt1,rt1,rt1,rt1,(282582738,879315),(139547002,1910530),rt1,rt1,rt1,rt3,rt3,rt3,rt3,rt3,rt1,rt1,rt3,(106852544,2534167),(88644981,3081497),rt1,(207364520,1236224),rt867,rt868] [rt150,rt150,rt150,rt150,rt150,rt150,rt150,rt150,rt311,rt311,rt311,rt151,rt151,rt151,rt311,rt151,rt151,rt151,rt311,rt151,rt151,(122409472,2196627),(122917480,2186867),rt867,rt868],
quote90 11937 144072471852 4046731102 165559964 1586345 0 0 0 0 0 0 [rt5,rt1,rt3,rt3,rt0,rt5,rt1,rt42,rt5,rt0,rt3,rt0,rt7,rt0,rt18,rt3,rt18,rt12,rt180,rt285,rt286,rt3,rt0,rt76,rt77] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt5,rt138,rt138,rt19,rt19,rt19,rt0,rt19,rt19,rt19,rt138,rt19,rt287,rt384,rt385,rt76,rt77],
quote90 11937 144072471852 4358778813 165559964 1586345 0 0 0 0 0 0 [rt0,rt2,rt3,rt2,rt2,rt65,rt329,rt42,rt0,rt3,rt0,rt1,rt0,rt2,rt1,rt0,rt3,rt0,rt0,rt285,rt286,rt2,rt1,rt76,rt77] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt138,rt138,rt138,rt19,rt19,rt19,rt138,rt19,rt19,rt19,rt138,rt19,rt287,rt384,rt385,rt76,rt77],
quote90 11937 143870219373 3911888712 188488352 1380953 0 0 0 0 0 0 [rt0,rt2,rt0,rt1,rt2,(224662906,1138477),rt1,(137293984,1944479),rt0,rt2,rt0,rt1,rt0,rt2,rt9,rt3,rt2,rt5,rt1,(105993747,2554656),(86219391,3170165),(302063080,810823),(205925646,1244354),(143337453,1853414),(143808080,1846323)] [rt513,rt513,rt513,rt513,rt513,rt513,rt513,rt513,rt869,rt869,rt869,rt514,rt514,rt514,rt0,rt514,rt514,rt514,rt869,rt514,rt514,(122064573,2203254),(122064573,2203254),(143337453,1853414),(143808080,1846323)],
quote90 11937 144072471852 4489129784 165559964 1586345 0 0 0 0 0 0 [rt7,rt3,rt7,rt1,rt3,rt65,rt3,rt42,rt0,rt7,rt0,rt7,rt0,rt0,rt3,rt1,rt0,rt0,rt3,rt285,rt286,rt0,rt870,rt76,rt77] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt3,rt138,rt3,rt19,rt19,rt19,rt5,rt19,rt19,rt19,rt0,rt19,rt287,rt384,rt385,rt76,rt77],
quote90 11937 143887924706 3682929238 179071017 1458999 0 0 0 0 0 0 [rt0,rt0,rt1,rt1,rt0,rt1,(264129809,944194),(130434444,2047841),rt0,rt0,rt1,rt5,rt2,rt5,rt0,rt3,rt1,rt1,rt0,(103379052,2619910),(85763366,3188775),rt1,(205655129,1245883),rt871,rt872] [rt152,rt152,rt152,rt152,rt152,rt152,rt152,rt152,rt288,rt288,rt288,rt153,rt153,rt153,rt288,rt153,rt153,rt153,rt288,rt153,rt153,(121466191,2214750),(121904221,2206334),rt871,rt872],
quote90 11937 144072471852 4612065928 165559964 1586345 0 0 0 0 0 0 [rt0,rt3,rt3,rt1,rt3,rt3,rt3,rt42,rt5,rt0,rt3,rt12,rt3,rt5,rt0,rt12,rt7,rt3,rt1,rt285,rt286,rt3,rt3,rt76,rt77] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt7,rt18,rt5,rt19,rt19,rt19,rt7,rt19,rt19,rt19,rt7,rt19,rt287,rt384,rt385,rt76,rt77],
quote90 11937 144359526300 3585637990 202924386 1261313 0 0 0 0 0 0 [rt3,rt1,rt3,rt0,rt3,rt0,rt3,rt560,rt3,rt0,rt0,rt3,rt5,rt0,rt12,rt1,rt5,rt7,rt7,(113104444,2385008),(88670009,3080630),rt1,rt0,rt640,rt641] [rt41,rt41,rt41,rt41,rt41,rt41,rt41,rt41,rt701,rt701,rt3,rt154,rt154,rt154,rt3,rt154,rt154,rt154,rt0,rt154,rt154,rt873,rt873,rt640,rt641],
quote90 2091 154764967266 8542533 202924386 1261313 0 0 0 0 0 0 [rt1,rt9,rt1,rt2,rt1,rt1,rt1,rt330,rt7,rt0,rt2,rt1,rt0,rt1,rt3,rt2,rt0,rt3,rt3,(124575067,2155022),(104124798,2599246),rt2,(216547237,1184336),rt462,rt463] [rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt328,rt328,rt328,rt169,rt169,rt169,rt328,rt169,rt169,rt169,rt328,rt169,(108419755,2496776),(127222297,2104163),(128360632,2082293),rt462,rt463],
quote90 11937 144072471852 4425910406 165559964 1586345 0 0 0 0 0 0 [rt3,rt0,rt3,rt0,rt2,rt65,rt5,rt42,rt12,rt0,rt7,rt0,rt0,rt0,rt1,rt5,rt1,rt0,rt2,rt285,rt286,rt0,rt870,rt76,rt77] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt3,rt138,rt19,rt19,rt19,rt3,rt19,rt19,rt19,rt138,rt19,rt287,rt384,rt385,rt76,rt77],
quote90 11937 143864684210 4397343531 181669787 1437462 0 0 0 0 0 0 [rt1,rt0,rt1,rt2,rt1,(216535729,1184401),rt2,(132327376,2019318),rt2,rt9,rt0,rt2,rt3,rt2,rt2,rt2,rt1,rt0,rt0,(104100593,2599824),(86361957,3164347),rt2,(206010217,1243876),rt874,rt875] [rt155,rt155,rt155,rt155,rt155,rt155,rt155,rt155,rt312,rt312,rt312,rt156,rt156,rt156,rt312,rt156,rt156,rt156,rt312,rt156,rt156,(121662137,2210985),(122114703,2202291),rt874,rt875],
quote90 11937 147431854901 945412196 219256805 1169025 0 0 0 0 0 0 [rt1,rt2,rt2,rt1,rt9,rt1,rt2,rt139,rt0,rt0,rt1,rt0,rt5,rt3,rt1,rt2,rt0,rt3,rt1,rt642,rt643,(307798748,790657),rt876,rt217,rt218] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt1,rt170,rt170,rt62,rt62,rt62,rt0,rt62,rt62,rt62,rt170,rt62,rt644,rt877,rt878,rt217,rt218],
quote90 0 147374452577 0 218794581 1171637 0 0 0 0 0 0 [rt2,rt2,rt2,rt2,rt0,rt1,rt2,rt331,rt1,rt0,rt3,rt3,rt3,rt3,rt0,rt1,rt0,rt1,rt1,(114408183,2353904),(95506314,2848271),rt1,(211434702,1213225),rt464,rt465] [rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt340,rt340,rt340,rt171,rt171,rt171,rt340,rt171,rt171,rt171,rt340,rt171,(99445774,2734001),(124461322,2157207),(125330123,2140516),rt464,rt465],
quote90 11937 147431854901 4020226241 219256805 1169025 0 0 0 0 0 0 [rt1,rt2,rt0,rt2,rt2,rt1,rt2,rt139,rt0,rt0,rt1,rt0,rt0,rt0,rt0,rt0,rt0,rt0,rt1,rt642,rt643,rt1,rt876,rt217,rt218] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt170,rt0,rt170,rt62,rt62,rt62,rt170,rt62,rt62,rt62,rt0,rt62,rt644,rt877,rt878,rt217,rt218]]
private theorem success : checkAll pk2_28_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨39126048301963064,57597044012900400,52953039972703904,65181710997839824,47785712014366304,61506398152940560,59713394683004744,67191756135777600⟩,⟨39126047351728432,54198863148552192,48528401687832200,60137365297597688,44924929301998456,57401956993669664,53462419717502032,62475595222114952⟩,⟨23319434758286464,43031872918758704,45209922362097704,52538534401374304,40474201116312008,49586061309993848,48632908253369416,54992911584871656⟩,⟨23319429442846448,40991457337585592,44994903729779480,51779953453798632,36841662939902832,48642898535909568,48632902937929400,54334590135118256⟩,⟨20267592757910828,38743542071822384,43024400416358504,49810211875205528,34043564685787056,46284796509998488,47098051483995712,52693692371350608⟩,⟨20267592179157596,38515799808111864,38473038305915744,47596877335775672,32478112751593340,45427835199634336,43803731359272904,50978385883446112⟩,⟨17544748344997962,35119827299116312,38473032687510336,45898937548136240,31538836319923644,42410359319747200,43393672429070792,49355167543789256⟩,⟨17544748189591978,35119827143710328,35856996989290304,44551548611602768,30372662166607188,41802814829288648,41407249362460576,48159106547980080⟩,⟨11666305646777424,33222260546336988,33240955052387620,42984578816353600,25324987277064452,40114709208656320,38590785013255576,46341537427041232⟩,⟨11666304812469424,30793419723346220,33240954218079620,41886704881880424,25324986442756452,38448260832760496,38590784178947576,45468212377095416⟩,⟨11666304658364472,30793419569241268,33240954063974668,41886704727775472,25324986288651500,38448260678655544,38590784024842624,45468212222990464⟩,⟨10658624436685860,28425294888159968,33240948371859068,40816272762998816,25291544034883952,36823468633491824,38590778332727024,44616715420627992⟩,⟨10658623952786708,28425294404260816,29477227232097716,35216298187017096,24207623580747904,36201381205494016,35863349053477008,42979564089076792⟩,⟨10658623491561492,15855843013398518,21949785459148096,28180466809971384,18788023268338208,27235039243469668,27500549225555328,33205775738960956⟩,⟨2806467968,7011264259503299,9674635518286034,16685896971321364,11172585128486756,18256703010199208,20847217840304824,27931335722017268⟩]
private theorem credit : claim92 pk2_28_0_0_0 mn introIndices startCap (flat92 68387800244936656) qs92 = true := by decide +kernel
private theorem amount : price pk2_28_0_0_0 lg 68387800244936656 ≤ 115260900141273576 := by decide +kernel
theorem cert : Cert pk2_28_0_0_0 vx1 115260900141273576 := approve _ lg mn tickets _ success 68387800244936656 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_28_0_0_0 115260900141273576 ≤ 119485052977874791 := by decide +kernel
end pk2_28_0_0_0_v
namespace pk2_28_12_0_0_v
private def lg : Ledger := ⟨vx1,vx6,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1548770304503,41936331718,17731615442,0],
![0,0,613085179,0],
![0,111065669927,0,0],
![0,0,0,1041737277],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,52142120735,389202887,0],
![14714746150699,668913230406,150933375719,1798639316],
vx0,
![29925221619630,412806718765,38806145830,0],
vx55] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx63
  | some i => match i.val with
    | 1 => ![339162338038,51041113983,8669967073,546762984]
    | 3 => ![738601170142,59411246451,13243075954,259539130]
    | 4 => ![914801211502,70584567528,17473386680,193368364]
    | 5 => vx44
    | 7 => ![1706379934428,131726359665,19536080128,714398446]
    | 9 => ![1812563279358,132296477532,24508521717,671536524]
    | 10 => vx44
    | 12 => ![1822173519657,132353871536,21062848985,667723452]
    | 13 => vx44
    | 15 => ![1904719821078,133046682908,24787907592,637259330]
    | 16 => ![2601166668186,145707349760,29780347158,475690248]
    | 17 => vx44
    | 18 => ![1806514076605,132260368786,20879784641,673936870]
    | 23 => vx63
    | 24 => vx63
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt5,rt0,rt0,rt3,rt789,rt546,rt572,rt547,rt5,rt2,(152964215,1730274),rt0,rt1,rt1,(245248433,1022156),rt3,rt0,rt0,rt2,(69823636,3945305),(48391427,5756353),rt2,rt837,rt184,rt142] [rt44,rt44,rt44,rt44,rt44,rt44,rt44,rt44,rt386,rt386,rt386,rt243,rt243,rt243,rt386,rt243,rt243,rt243,rt386,rt243,rt243,rt498,rt498,rt184,rt142],
quote90 11937 59410463919 8080643165 246693760 1013989 200652611 1280141 152603536 1734395 117195308 2296802 [rt0,rt2,rt3,rt665,rt3,rt548,(198793368,1295549),rt549,rt2,rt3,rt3,rt3,rt0,rt0,rt1,rt2,rt1,rt1,rt3,(80583892,3400149),(56006167,4955437),rt1,(199626878,1288641),rt604,rt605] [rt45,rt45,rt45,rt45,rt45,rt45,rt45,rt45,rt438,rt438,rt3,rt313,rt313,rt313,rt438,rt313,rt313,rt313,rt438,rt313,(69806100,3946398),rt879,rt879,rt604,rt605],
quote90 11937 70583781400 7703906978 264748229 942020 264748229 942020 189008483 1376642 154631687 1711220 [rt1,rt1,rt1,rt1,rt1,(203371493,1258787),(251672253,987994),(124282565,2160641),rt2,rt3,(198342667,1299284),rt3,rt0,rt5,rt3,rt2,rt3,rt5,rt1,(90537564,3015906),(59365172,4667992),rt2,(201619459,1272128),(142163160,1871109),(143004705,1858428)] [rt223,rt223,rt223,rt223,rt223,rt223,rt223,rt223,rt880,rt3,rt880,rt515,rt515,rt515,rt880,rt515,rt515,rt515,rt880,rt515,rt515,(119512036,2252293),(119512036,2252293),(142163160,1871109),(143004705,1858428)],
quote90 11937 131725413271 4485184059 165559930 1586345 0 0 0 0 0 0 [rt18,rt1,rt3,rt0,rt0,rt3,rt1,rt78,rt5,rt0,(195261719,1324818),rt5,rt7,rt1,rt5,rt3,rt7,rt180,rt12,rt387,rt388,rt0,rt881,rt113,rt131] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt3,rt122,rt3,rt32,rt32,rt32,rt122,rt32,rt32,rt32,rt3,rt32,rt389,rt194,rt194,rt113,rt131],
quote90 11937 131725413271 4771327800 165559930 1586345 0 0 0 0 0 0 [rt5,(315098014,764993),rt0,rt1,rt1,rt165,rt667,rt78,rt1,rt3,rt0,rt2,rt3,rt1,rt0,rt0,rt1,rt1,rt0,rt387,rt388,rt2,rt1,rt113,rt131] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt122,rt122,rt122,rt32,rt32,rt32,rt122,rt32,rt32,rt32,rt122,rt32,rt389,rt194,rt194,rt113,rt131],
quote90 11937 132295694275 4333975687 207699265 1234332 0 0 0 0 0 0 [rt0,rt1,rt3,rt9,rt1,rt573,rt2,rt574,rt3,rt2,rt1,rt9,rt1,rt2,rt2,rt0,rt2,rt5,rt1,(100831065,2693818),(64079104,4315177),rt2,(204415791,1252886),rt606,rt607] [rt48,rt48,rt48,rt48,rt48,rt48,rt48,rt48,rt390,rt390,rt390,rt244,rt244,rt244,rt390,rt244,rt244,rt244,rt390,rt244,rt244,rt882,rt882,rt606,rt607],
quote90 11937 131725413271 4890857965 165559930 1586345 0 0 0 0 0 0 [rt5,rt3,rt7,rt1,rt1,rt165,rt3,rt78,rt3,rt7,(195261719,1324818),rt7,rt0,rt0,rt3,rt1,rt1,rt1,rt0,rt387,rt388,rt3,rt1,rt113,rt131] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt5,rt5,rt5,rt32,rt32,rt32,rt7,rt32,rt32,rt32,rt7,rt32,rt389,rt194,rt194,rt113,rt131],
quote90 11937 132353077858 4121297486 178498648 1463743 0 0 0 0 0 0 [rt0,rt2,rt1,(319134020,750803),rt5,(212755987,1205759),rt2,(130017533,2054123),rt1,rt1,(203131661,1260142),rt3,rt1,rt3,rt5,rt1,rt5,rt2,rt1,(92723599,2940144),(64262310,4302271),rt2,rt1,rt883,rt884] [rt245,rt245,rt245,rt245,rt245,rt245,rt245,rt245,rt391,rt391,rt391,rt246,rt246,rt246,rt391,rt246,rt246,rt246,rt391,rt246,rt246,rt885,rt885,rt883,rt884],
quote90 11937 131725413271 5003588829 165559930 1586345 0 0 0 0 0 0 [rt0,rt0,rt0,rt3,rt0,rt3,rt0,rt78,rt12,rt0,rt3,rt18,rt0,rt5,rt0,rt12,rt7,rt0,rt1,rt387,rt388,rt3,rt0,rt113,rt131] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt3,rt122,rt122,rt32,rt32,rt32,rt3,rt32,rt32,rt32,rt122,rt32,rt389,rt194,rt194,rt113,rt131],
quote90 11937 133045887317 4021625026 210066943 1220953 0 0 0 0 0 0 [rt18,rt0,rt7,rt0,rt3,rt1,rt3,(153011723,1729731),rt3,rt1,rt3,rt0,rt18,rt1,rt7,rt1,rt12,rt5,rt7,(101488443,2674750),(65835939,4193668),rt2,rt1,rt886,rt887] [rt247,rt247,rt247,rt247,rt247,rt247,rt247,rt247,rt0,rt702,rt702,rt248,rt248,rt248,rt3,rt248,rt248,rt248,rt702,rt248,rt248,rt888,rt888,rt886,rt887],
quote90 11937 145706555742 359562428 202924386 1261313 0 0 0 0 0 0 [rt9,rt2,rt1,rt2,rt2,rt2,rt2,rt766,rt0,rt3,rt5,rt0,rt0,rt0,rt3,rt1,rt0,rt1,rt3,(113235360,2381885),(79112721,3468782),rt1,(213333820,1202493),rt889,rt890] [rt97,rt97,rt97,rt97,rt97,rt97,rt97,rt97,rt1,rt0,rt3,rt314,rt314,rt314,rt1,rt314,rt314,rt314,(210229834,1220033),rt314,(98606114,2758356),rt891,rt891,rt889,rt890],
quote90 11937 131725413271 4832886607 165559930 1586345 0 0 0 0 0 0 [rt0,rt3,rt3,rt1,rt0,rt0,rt1,rt78,rt7,rt1,rt7,rt0,rt3,rt0,rt1,rt5,rt5,rt1,rt1,rt387,rt388,rt3,rt1,rt113,rt131] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt122,rt3,rt122,rt32,rt32,rt32,rt122,rt32,rt32,rt32,rt5,rt32,rt389,rt194,rt194,rt113,rt131],
quote90 11937 132259574173 4782631248 176947256 1476600 0 0 0 0 0 0 [rt3,rt1,rt1,rt2,rt2,(210906852,1216207),rt2,(128887507,2072171),rt2,rt1,(202188030,1267416),rt9,rt1,rt2,rt2,rt0,rt5,rt3,rt3,(92292860,2955072),(63963785,4323300),rt1,rt1,rt892,rt893] [rt249,rt249,rt249,rt249,rt249,rt249,rt249,rt249,rt392,rt392,rt392,rt250,rt250,rt250,rt392,rt250,rt250,rt250,rt392,rt250,rt250,rt894,rt894,rt892,rt893],
quote90 11937 135225714690 1618176933 201793583 1270685 0 0 0 0 0 0 [rt0,rt2,rt2,rt2,rt1,rt214,rt1,rt166,rt1,rt1,rt5,rt0,rt1,rt3,rt0,rt1,rt0,rt0,rt0,rt645,rt646,(305653831,798199),rt703,rt206,rt207] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt3,rt211,rt0,rt63,rt63,rt63,rt211,rt63,rt63,rt63,rt211,rt63,rt647,rt341,rt341,rt206,rt207],
quote90 10181 135225714690 221058815 201793583 1270685 0 0 0 0 0 0 [rt2,rt0,rt2,rt0,rt0,rt214,rt2,rt166,rt2,rt3,rt0,rt1,rt3,rt2,rt1,rt9,rt3,rt3,rt0,rt645,rt646,rt2,rt1,rt206,rt207] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt211,rt211,rt211,rt63,rt63,rt63,rt211,rt63,rt63,rt63,rt211,rt63,rt647,rt341,rt341,rt206,rt207],
quote90 11937 135225714690 4446228486 201793583 1270685 0 0 0 0 0 0 [rt2,rt2,rt2,rt2,rt1,rt214,rt0,rt166,rt2,rt1,(217300745,1180078),rt0,rt3,rt0,rt0,rt2,rt3,rt3,rt0,rt645,rt646,rt2,rt703,rt206,rt207] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt211,rt0,rt5,rt63,rt63,rt63,rt211,rt63,rt63,rt63,rt211,rt63,rt647,rt341,rt341,rt206,rt207]]
private theorem success : checkAll pk2_28_12_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨32929338402039592,51400334112976912,46756330072780432,58985001097916360,41589002114442824,55309688253017080,53516684783081272,60995046235854128⟩,⟨32929337957088808,48002153753912560,42331692293192576,53940655902958064,38728219907358824,51205247599030032,47265710322862408,56278885827475336⟩,⟨20200601783441120,38934781112152384,39013213931558904,46341825970835504,35604687384835792,44284579022344568,42436199822830616,48796203154332856⟩,⟨20200587832172024,36995615265455288,38913999609764096,45583236387430760,32515062627697448,43386120147192992,42436185871561520,48137873068750376⟩,⟨17412588230031620,34859246627587768,37212765502486872,43837098942023888,30000047167982660,41274305763912040,41093282842364384,46606172260897328⟩,⟨17412587710556492,34859246108112640,33252729528520692,42041527959661536,28569653587376732,40545321251672792,38235782272161528,45142267705392912⟩,⟨14912301552800062,31612431798887784,33252714876240148,40405929742841328,27711403098417708,37800941791757912,37852455870370152,43591501123502272⟩,⟨14912301394180814,31612431640268536,30960163052190888,39306742341227888,26644811144330324,37285232467066152,36116102360001352,42570936156149392⟩,⟨9454399606532698,30436125152693096,28667594813269592,37997291831376608,22046458098483812,35851548258828732,33592497151462240,40994368878947288⟩,⟨9454399024960762,28071986481412940,28667594231697656,36946057782975712,22046457516911876,34296044560598208,33592496569890304,40160354581602392⟩,⟨9454398897519674,28071986353971852,28667594104256568,36946057655534624,22046457389470788,34296044433157120,33592496442449216,40160354454161304⟩,⟨8797431684314681,25766936687504320,28667579075254544,35921089996374364,22044653468528740,32779413865412980,33592481413447192,39347176052280640⟩,⟨8797431528900017,25766936532089656,25355887688016568,32514634566254512,21063377625394516,32259970956079152,31200291002087136,37954488279827040⟩,⟨8797431172744713,15054961978839802,18732504868214644,25277929400459704,16156998830641412,24133225475383884,23780317124438728,29421483413257620⟩,⟨4374805428,6706007865205544,8412595371135937,15118598861536052,9549355083120516,16322412183204088,17961946079451026,24735003179534596⟩]
private theorem credit : claim92 pk2_28_12_0_0 mn introIndices startCap (flat92 62191095708772344) qs92 = true := by decide +kernel
private theorem amount : price pk2_28_12_0_0 lg 62191095708772344 ≤ 105945714012742293 := by decide +kernel
theorem cert : Cert pk2_28_12_0_0 vx1 105945714012742293 := approve _ lg mn tickets _ success 62191095708772344 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_28_12_0_0 105945714012742293 ≤ 110169866849343508 := by decide +kernel
end pk2_28_12_0_0_v
namespace pk2_28_12_12_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![858389821530,36075768668,12952069680,0],
![0,0,467977469,0],
![0,105328359122,0,0],
![0,0,0,1466105562],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,250624346941,267293517,1540843026],
![15080393019656,480570284241,150098783890,0],
vx0,
![27564707872140,566360156109,31132669131,0],
vx7] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx64
  | some i => match i.val with
    | 1 => ![339162332107,51041099754,8669967027,546762934]
    | 3 => ![693339279802,59411799342,14014070269,259534836]
    | 4 => ![594651716802,55292408863,12524991394,305435323]
    | 5 => vx28
    | 7 => vx28
    | 9 => ![1387678283514,118380345744,21126235757,665067500]
    | 10 => vx28
    | 12 => ![1411822016453,118836372446,21497582598,652442010]
    | 13 => vx28
    | 15 => ![1501512171034,121000169884,22934256239,612627364]
    | 16 => ![1955037902453,135334493252,29585367078,504793333]
    | 17 => vx28
    | 18 => ![1383724224124,118305673662,20878747875,667135400]
    | 23 => vx64
    | 24 => vx64
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt0,rt1,rt583,rt469,rt470,rt5,rt471,rt3,(249007780,1000914),(127070966,2107070),rt0,(210698870,1217382),rt0,rt1,rt0,(162182690,1624936),rt1,rt1,(58004129,4779067),(30554447,9195399),rt1,(188663738,1379499),rt208,rt209] [rt37,rt37,rt37,rt37,rt37,rt37,rt37,rt37,rt393,rt393,rt393,rt251,rt251,rt251,rt393,rt251,rt251,rt251,rt393,rt251,rt251,rt637,rt637,rt208,rt209],
quote90 11937 59411015665 8080632420 231576223 1099413 202730764 1262918 143251903 1854704 117197297 2296764 [rt5,rt1,rt1,rt2,rt0,rt472,rt3,rt473,rt3,rt5,(154617890,1711377),rt9,rt3,rt0,rt1,rt1,rt3,rt1,rt1,(70578490,3903801),(37306332,7506889),rt1,(192668996,1346305),rt895,rt896] [rt38,rt38,rt38,rt38,rt38,rt38,rt38,rt38,rt394,rt394,rt394,rt315,rt315,rt315,rt394,rt315,rt315,rt315,rt394,rt315,(61177347,4524634),(114206555,2358714),(114206555,2358714),rt895,rt896],
quote90 11937 55291623984 8034058003 173874708 1502064 173874708 1502064 122861880 2187936 100515804 2702963 [rt2,rt1,rt1,rt551,rt1,rt474,rt475,rt476,rt1,rt1,(146942226,1799097),rt9,rt0,rt2,rt3,rt0,(187544693,1388773),rt0,rt0,(67074775,4116511),(35424989,7912044),rt1,(191552972,1355554),rt897,rt898] [rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt395,rt395,rt395,rt316,rt316,rt316,rt395,rt316,rt316,rt316,rt395,rt316,(58092199,4771293),(113545021,2374497),(113545021,2374497),rt897,rt898],
quote90 11937 116672496486 5019723992 157895052 1673930 0 0 0 0 0 0 [rt7,rt1,rt0,rt1,rt0,rt134,rt0,rt68,rt5,rt0,rt899,rt1,rt3,rt0,rt3,rt18,rt7,rt7,rt5,rt396,rt397,rt1,rt900,rt212,rt195] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt66,rt66,rt66,rt33,rt33,rt33,rt66,rt33,rt33,rt33,rt66,rt33,rt398,rt399,rt399,rt212,rt195],
quote90 11937 116672496486 5274286907 157895052 1673930 0 0 0 0 0 0 [rt3,rt1,rt0,rt2,rt2,rt134,(244200896,1028075),rt68,rt5,rt0,rt899,rt2,rt0,rt0,rt0,rt0,rt0,rt1,rt3,rt396,rt397,rt1,rt900,rt212,rt195] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt66,rt66,rt66,rt33,rt33,rt33,rt66,rt33,rt33,rt33,rt66,rt33,rt398,rt399,rt399,rt212,rt195],
quote90 11937 118379564233 4841453720 169229049 1544419 0 0 0 0 0 0 [rt5,rt9,rt0,rt1,rt2,(213396259,1202141),(264077901,944377),(130408811,2048227),rt0,rt1,(178073586,1467266),rt0,rt0,rt3,rt2,rt0,rt1,rt3,(305719264,797968),(81285325,3371524),(42818133,6523620),rt1,(195938628,1319208),rt901,rt902] [rt252,rt252,rt252,rt252,rt252,rt252,rt252,rt252,rt516,rt516,rt516,rt253,rt253,rt253,rt516,rt253,rt253,rt253,rt5,rt253,rt253,(116144664,2316987),(116144664,2316987),rt901,rt902],
quote90 11937 116672496486 5380624886 157895052 1673930 0 0 0 0 0 0 [rt7,rt1,rt5,rt0,rt0,rt134,rt3,rt68,rt1,rt7,rt899,rt7,rt1,rt0,rt3,rt0,rt1,rt5,rt1,rt396,rt397,rt0,rt5,rt212,rt195] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt7,rt66,rt5,rt33,rt33,rt33,rt66,rt33,rt33,rt33,rt7,rt33,rt398,rt399,rt399,rt212,rt195],
quote90 11937 118835590547 4635013647 172173387 1516164 0 0 0 0 0 0 [rt3,rt0,rt2,rt1,rt0,(217147235,1180945),rt1,(132701074,2013687),rt3,rt1,rt0,rt1,rt1,rt3,rt0,rt3,rt0,(288575385,858245),rt0,(82159082,3335866),(43278396,6452821),(292707191,843718),(196211658,1316945),rt903,rt904] [rt254,rt254,rt254,rt254,rt254,rt254,rt254,rt254,rt704,rt3,rt704,rt255,rt255,rt255,rt3,rt255,rt255,rt255,rt704,rt255,rt255,(116306505,2313878),(116306505,2313878),rt903,rt904],
quote90 11937 116672496486 5480913983 157895052 1673930 0 0 0 0 0 0 [rt0,rt3,rt0,rt1,rt1,rt3,rt3,rt68,rt12,rt0,rt7,rt7,rt7,rt3,rt1,rt18,rt7,rt1,rt1,rt396,rt397,rt3,rt900,rt208,rt195] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt66,rt66,rt66,rt33,rt33,rt33,rt66,rt33,rt33,rt33,rt66,rt33,rt398,rt399,rt399,rt208,rt195],
quote90 11937 120999376373 4485854318 183111233 1425516 0 0 0 0 0 0 [rt3,rt0,rt5,rt1,rt5,rt0,rt0,(141569430,1880056),rt5,rt0,rt0,rt1,rt3,rt0,rt7,rt1,rt7,rt180,rt12,(85539491,3197912),(44988217,6202677),rt2,(197225934,1308539),rt905,rt209] [rt256,rt256,rt256,rt256,rt256,rt256,rt256,rt256,rt648,rt3,rt3,rt257,rt257,rt257,rt648,rt257,rt257,rt257,rt648,rt257,rt257,(116907728,2302327),(116907728,2302327),rt905,rt209],
quote90 11937 135333703000 978254713 202924386 1261313 0 0 0 0 0 0 [rt1,rt2,rt3,rt2,rt1,rt2,rt2,(182625670,1429540),rt2,rt1,rt0,rt2,rt1,rt2,rt0,rt0,rt1,rt3,rt1,(101189163,2683431),(53634045,5181360),rt1,(202354689,1266034),rt906,rt907] [rt258,rt258,rt258,rt258,rt258,rt258,rt258,rt258,rt400,rt400,rt400,rt317,rt317,rt317,rt400,rt317,rt317,rt317,rt400,rt317,(87952592,3105493),(119947851,2243920),(119947851,2243920),rt906,rt907],
quote90 11937 116672496486 5329051653 157895052 1673930 0 0 0 0 0 0 [rt1,rt1,rt1,rt0,rt0,rt134,rt0,rt68,rt5,rt3,rt5,rt1,rt0,rt3,rt0,rt18,rt1,rt0,rt3,rt396,rt397,rt1,rt900,rt212,rt195] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt66,rt66,rt66,rt33,rt33,rt33,rt66,rt33,rt33,rt33,rt66,rt33,rt398,rt399,rt399,rt212,rt195],
quote90 11937 118304879587 5245924779 168746847 1549929 0 0 0 0 0 0 [rt5,rt1,rt0,rt1,rt1,rt552,rt2,rt477,rt5,rt2,rt3,rt0,rt5,rt3,rt0,rt0,rt3,rt0,rt0,(80703000,3395289),(42742754,6535215),rt1,(195893913,1319579),rt908,rt909] [rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt401,rt401,rt401,rt318,rt318,rt318,rt401,rt318,rt318,rt318,rt401,rt318,(70092345,3930355),(116118158,2317497),(116118158,2317497),rt908,rt909],
quote90 11937 122988577743 2292650114 192451227 1348110 0 0 0 0 0 0 [rt9,rt2,rt1,rt1,rt1,rt1,rt2,rt144,rt0,rt1,(191915909,1352547),rt2,rt3,rt9,rt0,rt1,rt0,rt3,rt3,rt649,rt650,rt1,(198092039,1301361),rt342,rt343] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt123,rt123,rt123,rt64,rt64,rt64,rt123,rt64,rt64,rt64,rt123,rt64,rt651,rt652,rt652,rt342,rt343],
quote90 11937 122988577743 1011746781 192451227 1348110 0 0 0 0 0 0 [rt2,rt2,rt2,rt2,rt2,rt279,rt2,rt144,rt3,rt2,rt0,rt9,rt0,rt1,rt1,rt5,rt0,rt1,rt3,rt649,rt650,rt2,(198092039,1301361),rt342,rt343] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt123,rt123,rt123,rt64,rt64,rt64,rt123,rt64,rt64,rt64,rt123,rt64,rt651,rt652,rt652,rt342,rt343],
quote90 11937 122988577743 4873312536 192451227 1348110 0 0 0 0 0 0 [rt1,rt9,rt2,rt2,rt2,rt279,rt2,rt144,rt2,rt1,rt3,rt1,rt1,rt2,rt0,rt0,rt0,rt3,rt5,rt649,rt650,rt1,(198092039,1301361),rt342,rt343] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt123,rt123,rt123,rt64,rt64,rt64,rt123,rt64,rt64,rt64,rt123,rt64,rt651,rt652,rt652,rt342,rt343]]
private theorem success : checkAll pk2_28_12_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨27718228556003708,46189224266941032,41545220226744544,53773891251880464,36377892268406944,50098578406981208,48305574937045392,55783936389818240⟩,⟨27718228047014692,42791043843838448,37120582383118464,48729545992883944,33517109997284744,45994137688955928,42054600412788296,51067775917401224⟩,⟨18741883703770788,35354996635764304,33802103911281252,41130715950557856,31382965316498032,39146944191645072,37225089802552968,43585093134055208⟩,⟨18741881270507284,33635391284978668,33802101478017748,40372137885158704,29583917014140632,38343301839725992,37225087369289464,42926774566478312⟩,⟨16275562115116226,31740910879415632,32432987934989708,38827734037516456,27414045410972096,36669073304159152,36100867400434584,41451334158729848⟩,⟨16275561791991506,31740910556290912,29201502447890292,37410369082771576,26148308349681936,36109054523677208,33776911744016576,40144368871291080⟩,⟨13820181884486810,28862827404430920,29201499895664496,35882707493112720,25267883520358900,33840559500566544,33424954630550296,38722723142945888⟩,⟨13820181068429902,28862826588374012,27278834328210376,35005221665970584,24313907567979312,33425747676498332,31978112792593708,37853516021123152⟩,⟨8853178454525617,28218852449534688,25356166805448100,33934421110449832,20144863320067192,32314736537846032,29807197399730988,36509140164129952⟩,⟨8853177809443125,26036804030366664,25356166160365608,32967856600015028,20144862674984700,30943482572450432,29807196754648496,35753991038551808⟩,⟨8853177364209389,26036803585132928,25356165715131872,32967856154781292,20144862229750964,30943482127216696,29807196309414760,35753990593318072⟩,⟨8593093311630669,23909304338436384,25138011012805196,32025453719099640,20144859562787812,29606507472948264,29807193642451608,35017718157871656⟩,⟨8593091345623225,23909302372428940,22380522763268664,29326393369438668,19289171207805764,29184490459939936,27765967115026256,33860804221804484⟩,⟨3554391800,17638534401449390,15145002202636242,22944981320376608,15010738850029454,22135301102951388,21371368916863736,26501510845348148⟩,⟨3386844112,6452257158705529,7292643116311909,13744896888173326,8655269996834859,15174577364969942,15947909726302654,22467217094437736⟩]
private theorem credit : claim92 pk2_28_12_12_0 mn introIndices startCap (flat92 56979982260416544) qs92 = true := by decide +kernel
private theorem amount : price pk2_28_12_12_0 lg 56979982260416544 ≤ 94978047574168369 := by decide +kernel
theorem cert : Cert pk2_28_12_12_0 vx1 94978047574168369 := approve _ lg mn tickets _ success 56979982260416544 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_28_12_12_0 94978047574168369 ≤ 99202200410769584 := by decide +kernel
end pk2_28_12_12_0_v
namespace pk2_28_16_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2308611988614,51278180211,22805728453,0],
![0,115029471374,0,0],
vx0,
vx62,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,638689162730,142104262336,0],
![10534640253419,0,0,2072763868],
![0,11538694544,5714047903,0],
![30506618134902,622423406224,25248703925,0],
vx8] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2706974110945,147432713387,25872311834,531601442]
  | some i => match i.val with
    | 1 => ![339162335895,51041092743,8669967010,546762889]
    | 3 => ![767009209252,58285707578,12759172987,270022592]
    | 4 => ![1436494784801,54320831969,19386698829,319950399]
    | 5 => vx29
    | 7 => vx29
    | 9 => ![2200063094484,143881400872,23805139460,661982374]
    | 10 => vx29
    | 12 => ![2190191190738,143888715084,21130388439,665252368]
    | 13 => vx29
    | 15 => ![2342662260484,146203717331,25263680204,620333964]
    | 16 => ![3153358527655,156048018417,30138694813,452860732]
    | 17 => vx29
    | 18 => ![2221590989484,143865484734,21437043929,654851622]
    | 23 => ![2706974110945,147432713387,25872311834,531601442]
    | 24 => ![2701267335955,147375235750,25817769035,532901796]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(237797777,1064257),rt728,rt1,rt0,rt453,rt430,rt570,rt431,rt1,rt3,(178843364,1460886),rt5,rt1,rt3,rt0,rt3,rt0,rt3,rt3,(81636706,3357184),(67725881,4075958),rt1,rt432,rt200,rt162] [rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt283,rt283,rt283,rt149,rt149,rt149,rt283,rt149,rt149,rt149,rt283,rt149,rt149,rt26,rt26,rt200,rt162],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt3,rt1,rt3,rt1,rt3,rt433,(199738670,1287715),rt434,rt3,rt1,rt0,rt3,rt1,rt0,rt2,rt2,rt0,rt0,rt3,(91258367,2990925),(75882178,3622120),rt2,rt732,rt441,rt442] [rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt284,rt284,rt284,rt168,rt168,rt168,rt284,rt168,rt168,rt168,rt284,rt168,(79012179,3473554),rt659,rt733,rt441,rt442],
quote90 11937 54320046280 8055033943 217718796 1177716 217718796 1177716 172826437 1510752 96087418 2831415 [rt2,rt1,rt2,rt2,rt2,(228349662,1117645),rt1,(139547002,1910530),rt0,rt3,(234084247,1085241),rt1,rt3,rt0,rt0,rt3,rt1,rt1,rt1,(106852544,2534167),(88644981,3081497),rt2,(171717118,1519945),(136022206,1963643),(139607438,1909619)] [rt150,rt150,rt150,rt150,rt150,rt150,rt150,rt150,rt311,rt311,rt0,rt151,rt151,rt151,rt311,rt151,rt151,rt151,rt311,rt151,rt151,(119818842,2246399),(121771009,2208894),(136022206,1963643),(139607438,1909619)],
quote90 11937 144072471852 4046731102 165559964 1586345 0 0 0 0 0 0 [rt7,rt1,rt0,rt1,rt3,rt3,rt0,rt42,rt7,rt0,rt0,rt5,rt5,rt0,rt5,rt7,rt12,rt5,rt7,rt285,rt286,rt0,rt182,rt67,rt75] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt0,rt3,rt19,rt19,rt19,rt0,rt19,rt19,rt19,rt0,rt19,rt287,rt402,rt183,rt67,rt75],
quote90 11937 144072471852 4358778813 165559964 1586345 0 0 0 0 0 0 [rt1,rt1,rt0,rt0,rt1,rt65,rt329,rt42,rt5,rt5,rt1,rt2,rt0,rt2,rt0,rt0,rt1,rt3,rt1,rt285,rt286,rt2,rt182,rt67,rt75] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt138,rt138,rt19,rt19,rt19,rt138,rt19,rt19,rt19,rt138,rt19,rt287,rt402,rt183,rt67,rt75],
quote90 11937 143880618131 3911509502 201738398 1271142 0 0 0 0 0 0 [rt0,rt2,rt0,rt1,rt2,(240455891,1049237),rt0,rt3,rt1,rt2,rt0,rt9,rt5,rt2,rt0,rt3,rt1,rt0,rt1,(109672584,2466886),(85951557,3181095),rt2,(170119364,1534245),(135601599,1969981),(139319686,1913955)] [rt259,rt259,rt259,rt259,rt259,rt259,rt259,rt259,rt403,rt403,rt403,rt260,rt260,rt260,rt403,rt260,rt260,rt260,rt403,rt260,rt260,(120584667,2231686),(120637982,2230661),(135601599,1969981),(139319686,1913955)],
quote90 11937 144072471852 4489129784 165559964 1586345 0 0 0 0 0 0 [rt7,rt1,rt7,rt1,rt1,rt65,rt3,rt42,rt1,rt5,rt1,rt7,rt3,rt0,rt3,rt3,rt1,rt3,rt3,rt285,rt286,rt1,rt182,rt67,rt75] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt5,rt0,rt0,rt19,rt19,rt19,rt3,rt19,rt19,rt19,rt0,rt19,rt287,rt402,rt183,rt67,rt75],
quote90 11937 143887924706 3682929238 179071017 1458999 0 0 0 0 0 0 [rt3,rt1,rt9,rt2,rt1,(213438205,1201904),rt0,(130434444,2047841),rt0,rt1,(226474792,1128239),rt0,rt2,rt1,rt1,rt1,rt0,rt1,rt0,(103379052,2619910),(85763366,3188775),rt1,(170007727,1535521),(135572210,1970423),(139299580,1914258)] [rt152,rt152,rt152,rt152,rt152,rt152,rt152,rt152,rt288,rt288,rt288,rt153,rt153,rt153,rt288,rt153,rt153,rt153,rt288,rt153,rt153,(118875561,2264521),(120558816,2232182),(135572210,1970423),(139299580,1914258)],
quote90 11937 144072471852 4612065928 165559964 1586345 0 0 0 0 0 0 [rt5,rt0,rt0,rt3,rt1,rt65,rt1,rt42,rt5,rt0,rt5,rt18,rt0,rt12,rt1,rt3,rt7,rt3,rt3,rt285,rt286,rt7,rt182,rt67,rt75] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt12,rt12,rt18,rt19,rt19,rt19,rt3,rt19,rt19,rt19,rt12,rt19,rt287,rt402,rt183,rt67,rt75],
quote90 11937 146202811352 3514604400 214098910 1198170 0 0 0 0 0 0 [rt7,rt3,rt180,rt0,rt3,rt1,rt0,rt560,rt3,rt3,rt3,rt0,rt7,rt3,rt7,rt3,rt7,rt0,rt7,(113104444,2385008),(88670009,3080630),rt1,(171731965,1519822),rt910,rt911] [rt41,rt41,rt41,rt41,rt41,rt41,rt41,rt41,rt0,rt701,rt0,rt154,rt154,rt154,rt701,rt154,rt154,rt154,rt0,rt154,rt154,(121516642,2213781),(121781537,2208691),rt910,rt911],
quote90 450 156047200201 411578 250671290 991514 0 0 0 0 0 0 [rt2,rt2,rt0,rt1,rt1,rt0,rt1,rt330,rt1,rt3,rt2,rt0,rt0,rt1,rt5,rt2,rt1,rt3,rt1,(124575067,2155022),(104124798,2599246),rt2,rt745,rt447,rt448] [rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt1,rt328,rt328,rt169,rt169,rt169,rt328,rt169,rt169,rt169,rt328,rt169,(108419755,2496776),rt660,rt746,rt447,rt448],
quote90 11937 144072471852 4425910406 165559964 1586345 0 0 0 0 0 0 [rt3,rt0,rt1,rt0,rt1,rt65,rt3,rt42,rt7,rt0,rt18,rt3,rt0,rt3,rt1,rt5,rt3,rt1,rt3,rt285,rt286,rt0,rt182,rt67,rt75] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt0,rt0,rt19,rt19,rt19,rt0,rt19,rt19,rt19,rt3,rt19,rt287,rt402,rt183,rt67,rt75],
quote90 11937 143864684210 4397343531 181669787 1437462 0 0 0 0 0 0 [rt1,rt2,rt0,rt0,rt1,(216535729,1184401),rt2,(132327376,2019318),rt1,rt9,rt1,rt0,rt0,rt2,rt2,rt2,rt1,rt5,rt3,(104100593,2599824),(86361957,3164347),rt1,(170362815,1531463),(135665687,1969015),(139363531,1913295)] [rt155,rt155,rt155,rt155,rt155,rt155,rt155,rt155,rt312,rt312,rt312,rt156,rt156,rt156,rt312,rt156,rt156,rt156,rt312,rt156,rt156,(119071507,2260757),(120810622,2227345),(135665687,1969015),(139363531,1913295)],
quote90 11937 147431854901 945412196 219256805 1169025 0 0 0 0 0 0 [rt1,rt1,rt2,rt2,rt2,rt2,rt0,rt139,rt3,rt0,rt2,rt0,rt0,rt3,rt0,rt0,rt0,rt0,rt3,rt642,rt643,rt2,rt449,rt215,rt216] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt1,rt1,rt170,rt62,rt62,rt62,rt170,rt62,rt62,rt62,rt170,rt62,rt644,rt543,rt450,rt215,rt216],
quote90 0 147374452577 0 218794581 1171637 0 0 0 0 0 0 [rt9,rt2,rt2,rt2,rt2,rt1,rt664,rt331,rt1,rt0,rt1,rt0,rt3,rt3,rt3,rt2,rt0,rt3,rt0,(114408183,2353904),(95506314,2848271),rt2,rt752,rt451,rt452] [rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt340,rt1,rt340,rt171,rt171,rt171,rt340,rt171,rt171,rt171,rt340,rt171,(99445774,2734001),(121870692,2206978),rt753,rt451,rt452],
quote90 11937 147431854901 4020226241 219256805 1169025 0 0 0 0 0 0 [rt9,rt1,rt2,rt0,rt2,rt2,rt705,rt139,rt1,rt3,(250917694,990647),rt0,rt1,rt1,rt1,rt0,rt3,rt0,rt1,rt642,rt643,rt1,rt449,rt215,rt216] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt170,rt170,rt170,rt62,rt62,rt62,rt1,rt62,rt62,rt62,rt170,rt62,rt644,rt543,rt450,rt215,rt216]]
private theorem success : checkAll pk2_28_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨39126053520915080,57597049231852408,52953045191655920,65181716216791840,47785717233318312,61506403371892576,59713399901956760,67191761354729616⟩,⟨39126052570686152,54198868367509912,48528406906789920,60137370516555408,44924934520956176,57401962212627384,53462424936459760,62475600441072672⟩,⟨23319439977249852,43031878137722080,45209927581061080,52538539620337672,40474206335275376,49586066528957240,48632913472332800,54992916803835040⟩,⟨23319434661480036,40991462556219176,44994908948413064,51779958672432208,36841668158536416,48642903754543160,48632908156562984,54334595353751840⟩,⟨20267597976194112,38743547290105672,43024405634641800,49810217093488816,34043569904070344,46284801728281760,47098056702278992,52693697589633888⟩,⟨20267597814385808,38515805443339944,38473043941143960,47596882971003880,32478118386821556,45427840834862536,43803736994501112,50978391518674328⟩,⟨17544753979865896,35119832933984236,38473038322378272,45898943183004176,31538841954791580,42410364954615120,43393678063938720,49355173178657192⟩,⟨17544753824459912,35119832778578252,35857002624158240,44551554246470696,30372667801475120,41802820464156560,41407254997328432,48159112182848008⟩,⟨11666311281238538,33222266180798096,33240960686848736,42984584450814712,25324992911525572,40114714843117416,38590790647716616,46341543061502352⟩,⟨11666310446920562,30793425357797352,33240959852530760,41886710516331552,25324992077207596,38448266467211624,38590789813398640,45468218011546552⟩,⟨11666310316523474,30793425227400264,33240959722133672,41886710385934464,25324991946810508,38448266336814536,38590789683001552,45468217881149464⟩,⟨10658630094489950,28425300545964060,33240954029663168,40816278420802912,25291549692688048,36823474291295912,38590783990531048,44616721078432072⟩,⟨10658629610594062,28425300062068172,29477232889905076,35216303844824372,24207629238555260,36201386863301376,35863354711284320,42979569746884136⟩,⟨10658629149370810,21151264234842836,12266745514881994,28180472467780680,18788028926147528,27235044901278984,27500554883364636,33205781396770260⟩,⟨8464249484,7011269917284815,9674641176067550,16685902629102880,11172590786268272,18256708667980724,20847223498086340,27931341379798784⟩]
private theorem credit : claim92 pk2_28_16_0_0 mn introIndices startCap (flat92 68387805464895704) qs92 = true := by decide +kernel
private theorem amount : price pk2_28_16_0_0 lg 68387805464895704 ≤ 113770105286903218 := by decide +kernel
theorem cert : Cert pk2_28_16_0_0 vx1 113770105286903218 := approve _ lg mn tickets _ success 68387805464895704 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_28_16_0_0 113770105286903218 ≤ 117994258123504433 := by decide +kernel
end pk2_28_16_0_0_v
namespace pk2_28_20_20_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1252789134921,49211167554,18903080818,0],
![0,161694191604,0,0],
![1088464286650,0,0,0],
![0,0,0,1163389650],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,0,1921682088],
![0,526947642974,146665044094,0],
![7645722162248,0,0,0],
![0,25458284986,22368604378,0],
![32017891965978,675647627964,0,0],
vx9] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1578100225173,122989430574,23811646512,580764778]
  | some i => match i.val with
    | 1 => ![339162344146,51041093397,8669967059,546762934]
    | 3 => ![693339279801,59411799342,14014070183,259534836]
    | 4 => ![594651716801,55292408863,12524991525,305435323]
    | 5 => vx65
    | 7 => vx65
    | 9 => ![1389164622483,125918897152,20960835730,664290286]
    | 10 => ![1294739629452,116673323944,19536075370,714398485]
    | 12 => vx53
    | 13 => ![1294739441767,116673323944,19536075456,714398485]
    | 15 => vx54
    | 16 => ![1956567869397,159306586420,29522269770,462149106]
    | 17 => vx65
    | 18 => ![1383724224123,118305684196,20878747784,667135400]
    | 23 => ![1578100225173,145692283828,23811646650,580764076]
    | 24 => ![1578100225173,143805019588,23811646512,580764076]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt3,rt3,rt0,rt3,rt469,rt470,rt550,rt471,rt0,rt1,(155334026,1703194),rt0,rt2,rt1,rt0,rt1,rt5,rt0,rt2,(70905385,3885945),(58823160,4710870),rt544,rt545,rt163,rt127] [rt37,rt37,rt37,rt37,rt37,rt37,rt37,rt37,rt404,rt404,rt404,rt261,rt261,rt261,rt404,rt261,rt261,rt261,rt404,rt261,rt261,rt26,rt26,rt163,rt127],
quote90 11937 59411015665 8080632420 231576223 1099413 202730764 1262918 143251903 1854704 117197297 2296764 [rt1,rt1,rt0,(251148897,989835),rt3,rt472,rt0,rt473,rt3,rt0,rt0,rt2,rt0,rt1,rt3,rt0,rt0,rt1,rt3,(83479745,3281970),(65575045,4209917),rt0,(125362178,2139900),rt584,rt585] [rt38,rt38,rt38,rt38,rt38,rt38,rt38,rt38,rt405,rt405,rt405,rt262,rt262,rt262,rt405,rt262,rt262,rt262,rt405,rt262,rt262,(116385852,2312354),(116699582,2306326),rt584,rt585],
quote90 11937 55291623984 8034058003 173874708 1502064 173874708 1502064 122861880 2187936 100515804 2702963 [rt2,rt586,rt2,rt1,rt0,rt474,rt475,rt476,rt0,rt0,(175205286,1491037),rt1,rt1,rt1,rt3,rt0,rt1,rt0,rt1,(79976031,3427805),(63693702,4342326),(201157842,1275953),(124246155,2161341),rt587,rt588] [rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt406,rt406,rt406,rt263,rt263,rt263,rt406,rt263,rt263,rt263,rt406,rt263,rt263,(115434364,2330634),(115660676,2326286),rt587,rt588],
quote90 11937 116672496486 5019723992 157895052 1673930 0 0 0 0 0 0 [rt3,rt0,rt3,rt0,rt1,rt0,rt1,rt68,rt5,rt0,(198139943,1300964),rt3,rt5,rt0,rt12,rt3,rt5,rt12,rt12,rt407,rt408,rt5,rt277,rt112,rt130] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt111,rt3,rt111,rt30,rt30,rt30,rt111,rt30,rt30,rt30,rt111,rt30,rt30,rt26,rt278,rt112,rt130],
quote90 11937 116672496486 5274286907 157895052 1673930 0 0 0 0 0 0 [rt1,rt1,rt1,rt1,rt2,rt134,(244200896,1028075),rt68,rt0,rt1,rt5,rt1,rt0,rt5,rt0,rt0,rt3,rt3,rt1,rt407,rt408,(206556721,1240788),rt277,rt112,rt130] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt111,rt111,rt111,rt30,rt30,rt30,rt111,rt30,rt30,rt30,rt111,rt30,rt30,rt26,rt278,rt112,rt130],
quote90 11937 125918026711 4566549411 169410302 1542348 0 0 0 0 0 0 [rt0,rt1,rt0,rt1,rt1,rt668,rt2,rt589,rt1,rt1,rt0,rt1,rt0,rt1,rt1,rt0,rt0,rt0,rt2,(93797404,2902929),(71115179,3874485),(208285547,1231019),(128648618,2076760),rt590,rt591] [rt49,rt49,rt49,rt49,rt49,rt49,rt49,rt49,rt439,rt439,rt439,rt264,rt264,rt264,rt439,rt264,rt264,rt264,rt0,rt264,rt264,(115709616,2325346),(119758927,2247550),rt590,rt591],
quote90 11937 116672496486 5380624886 157895052 1673930 0 0 0 0 0 0 [rt12,rt1,rt7,rt1,rt0,rt134,rt1,rt68,rt3,rt7,rt3,rt3,rt3,rt0,rt1,rt0,rt0,rt5,rt0,rt407,rt408,rt1,rt277,rt112,rt130] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt7,rt7,rt7,rt30,rt30,rt30,rt7,rt30,rt30,rt30,rt7,rt30,rt30,rt26,rt278,rt112,rt130],
quote90 11937 129976239250 4211626434 172411763 1514188 0 0 0 0 0 0 [rt0,rt2,rt1,(323215113,736454),rt3,rt1,rt1,rt592,rt1,rt0,(207398323,1236033),rt0,rt1,rt3,rt0,rt1,rt0,rt2,rt0,(94671205,2872646),(71584372,3848857),(208736168,1228473),(128926946,2071413),rt593,rt594] [rt50,rt50,rt50,rt50,rt50,rt50,rt50,rt50,rt3,rt0,rt0,rt265,rt265,rt265,rt5,rt265,rt265,rt265,rt3,rt265,rt265,(116797315,2304449),(120018022,2242572),rt593,rt594],
quote90 11937 116672496486 5480913983 157895052 1673930 0 0 0 0 0 0 [rt1,rt0,rt5,rt3,rt1,rt0,rt1,rt68,rt7,rt1,rt5,rt3,rt0,rt12,rt3,rt7,rt7,rt2,rt0,rt407,rt408,rt0,rt277,rt112,rt127] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt3,rt111,rt111,rt30,rt30,rt30,rt111,rt30,rt30,rt30,rt3,rt30,rt30,rt26,rt278,rt112,rt127],
quote90 11937 127559043057 4233068309 183111794 1425511 0 0 0 0 0 0 [rt7,rt0,rt7,rt0,rt0,rt0,rt3,rt670,rt0,rt3,rt0,rt3,rt18,rt0,rt12,rt0,rt18,rt7,rt3,(97786251,2782138),(73257017,3757493),(210342602,1219396),(129919168,2055605),rt595,rt596] [rt69,rt69,rt69,rt69,rt69,rt69,rt69,rt69,rt0,rt0,rt0,rt517,rt517,rt517,rt0,rt517,rt517,rt517,rt0,rt517,rt517,(116149448,2316895),(120941681,2224827),rt595,rt596],
quote90 0 159305758610 0 202924386 1261313 0 0 0 0 0 0 [rt2,rt2,rt1,rt2,rt1,rt1,rt9,rt597,rt0,rt5,rt0,rt1,rt3,rt2,rt0,rt0,rt0,rt0,rt0,(113941955,2365027),(81931928,3345136),(218674125,1172317),(135065175,1978064),rt598,rt599] [rt51,rt51,rt51,rt51,rt51,rt51,rt51,rt51,rt1,rt706,rt706,rt266,rt266,rt266,rt1,rt266,rt266,rt266,rt1,rt266,rt266,(124658337,2153422),(125732097,2132793),rt598,rt599],
quote90 11937 116672496486 5329051653 157895052 1673930 0 0 0 0 0 0 [rt5,rt5,rt3,rt0,rt1,rt134,rt0,rt68,rt3,rt3,rt12,rt0,rt3,rt0,rt0,rt7,rt3,rt0,rt1,rt407,rt408,rt0,rt277,rt112,rt130] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt111,rt3,rt3,rt30,rt30,rt30,rt3,rt30,rt30,rt30,rt111,rt30,rt30,rt26,rt278,rt112,rt130],
quote90 11937 118304879587 5245924779 168746847 1549929 0 0 0 0 0 0 [rt0,rt2,rt1,rt1,rt2,rt552,rt2,rt477,rt3,rt2,rt3,rt1,rt3,rt0,rt2,rt0,rt1,rt3,rt0,(93604256,2909623),(71011467,3880150),rt1,(128587095,2077942),rt600,rt601] [rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt409,rt409,rt409,rt267,rt267,rt267,rt409,rt267,rt267,rt267,rt409,rt267,rt267,(113467305,2376351),(119701655,2248650),rt600,rt601],
quote90 11937 145691466320 1041337037 192451227 1348110 0 0 0 0 0 0 [rt1,rt2,rt2,rt2,rt2,rt279,rt2,rt144,rt5,rt0,rt0,rt1,rt0,rt2,rt0,rt0,rt3,rt0,rt0,rt653,rt654,rt602,rt435,rt203,rt204] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt124,rt124,rt124,rt55,rt55,rt55,rt124,rt55,rt55,rt55,rt124,rt55,rt55,(121009377,2223526),rt436,rt203,rt204],
quote90 0 143804144519 0 192451227 1348110 0 0 0 0 0 0 [rt2,rt2,rt9,rt1,(326186894,726006),rt279,rt1,rt144,rt1,rt9,rt3,rt1,rt0,rt0,rt3,rt3,rt3,rt1,rt0,rt653,rt654,rt602,rt435,rt203,rt204] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt124,rt124,rt124,rt55,rt55,rt55,rt124,rt55,rt55,rt55,rt124,rt55,rt55,(120503529,2233245),rt436,rt203,rt204],
quote90 11937 122988577743 4873312536 192451227 1348110 0 0 0 0 0 0 [rt2,rt2,rt2,rt1,rt2,rt279,rt1,rt144,rt0,rt1,rt3,rt1,rt3,rt2,rt0,rt0,rt0,rt3,rt3,rt653,rt654,rt602,rt435,rt203,rt204] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt124,rt124,rt124,rt55,rt55,rt55,rt124,rt55,rt55,rt55,rt124,rt55,rt55,(114891066,2342383),rt436,rt203,rt204]]
private theorem success : checkAll pk2_28_20_20_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨27718259232738084,46189254943675416,41545250903478928,53773921928614856,36377922945141320,50098609083715576,48305605613779768,55783967066552624⟩,⟨27718258752592984,42791074549416736,37120613088696752,48729576698462240,33517140702863016,45994168394534224,42054631118366592,51067806622979520⟩,⟨26027994361427572,34513777392592472,33802134605212744,41130746644489344,31382996010429500,39146974885576552,37225120496484504,43585123827986688⟩,⟨18741909007586104,33635419022057484,33802129215096576,40372165622237528,29583944751219448,38343329576804808,37225115106368336,42926802303557136⟩,⟨16275586713865838,31740935478165240,32433012533739328,38827758636266080,27414070009721716,36669097902908760,36100891999184248,41451358757479480⟩,⟨16275579250929118,31740928015228520,29201519906827908,37410386541709192,26148325808619556,36109071982614816,33776929202954212,40144386330228656⟩,⟨13820196254992330,28862841774936476,29201514266170056,35882721863618280,25267897890864416,33840573871072100,33424969001055872,38722737513451424⟩,⟨13820192239350462,28862837759294608,27278845499130972,35005232836891184,24313918738899872,33425758847418932,31978123963514312,37853527192043736⟩,⟨8853187305946454,28218861300955540,25356175656868948,33934429961870684,20144872171488032,32314745389266888,29807206251151852,36509149015550800⟩,⟨8853186559345146,26036812780268700,25356174910267640,32967865349917064,20144871424886724,30943491322352464,29807205504550544,35753999788453840⟩,⟨8853186376246306,26036812597169860,25356174727168800,32967865166818224,20144871241787884,30943491139253624,29807205321451704,35753999605355000⟩,⟨8593099162819857,23909310189625576,25138016863994384,32025459570288836,20144865413976992,29606513324137452,29807199493640812,35017724009060844⟩,⟨8593096386901537,23909307413707256,22380527804546976,29326398410716972,19289176249084064,29184495501218252,27765972156304572,33860809263082796⟩,⟨8593095952095093,17517009064486212,11070690470151666,22944986339751772,15010743869404608,22135306122326556,21371373936238900,26501515864723312⟩,⟨7686919584,6452261458781003,7292647416387381,13744901188248798,8655274296910331,15174581665045416,15947914026378126,22467221394513208⟩]
private theorem credit : claim92 pk2_28_20_20_0 mn introIndices startCap (flat92 56980011769560640) qs92 = true := by decide +kernel
private theorem amount : price pk2_28_20_20_0 lg 56980011769560640 ≤ 97264983415585306 := by decide +kernel
theorem cert : Cert pk2_28_20_20_0 vx1 97264983415585306 := approve _ lg mn tickets _ success 56980011769560640 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_28_20_20_0 97264983415585306 ≤ 101489136252186521 := by decide +kernel
end pk2_28_20_20_0_v
namespace pk2_28_20_4_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1252789134921,49211167554,18903080819,0],
![1088464286650,5172720283,0,0],
![0,156521471321,0,0],
![0,0,0,1163389650],
vx0,
vx0,
![0,0,0,1776331459],
vx0,
vx0,
vx0,
vx0,
vx0,
![0,611428835282,0,0],
![11001641391495,0,146665073800,0],
vx0,
![30506618134902,616624720642,30962751827,0],
vx8] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx66
  | some i => match i.val with
    | 1 => ![339162341194,51041093397,8669967058,546762934]
    | 3 => ![693339279800,59411799342,14014070182,259534836]
    | 4 => ![594651716800,55292408863,12524991524,305435323]
    | 5 => ![1294739436410,116673288390,19536075455,714398485]
    | 7 => vx67
    | 9 => ![1389164622482,118408418862,20960835729,664290286]
    | 10 => ![1294739629451,116673288390,19536075369,714398485]
    | 12 => ![1413776687451,118873306138,21332201082,651420038]
    | 13 => vx67
    | 15 => ![1501512156239,121048412674,22932212564,612627364]
    | 16 => ![1956567858451,135393373443,29522269769,489509317]
    | 17 => vx67
    | 18 => ![1383724224122,118305673662,20878747783,667135400]
    | 23 => vx66
    | 24 => vx66
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt3,rt3,rt3,rt583,rt469,rt470,rt550,rt471,rt3,rt2,(155334026,1703194),rt1,rt2,rt5,rt1,rt3,rt3,rt0,rt2,(70905385,3885945),(58823160,4710870),rt1,rt432,rt200,rt162] [rt37,rt37,rt37,rt37,rt37,rt37,rt37,rt37,rt404,rt404,rt404,rt261,rt261,rt261,rt404,rt261,rt261,rt261,rt404,rt261,rt261,rt26,rt26,rt200,rt162],
quote90 11937 59411015665 8080632420 231576223 1099413 202730764 1262918 143251903 1854704 117197297 2296764 [rt0,rt1,rt0,rt1,rt0,rt472,rt0,rt473,rt0,rt0,rt0,rt2,rt5,rt2,rt5,rt0,rt0,rt0,rt0,(83479745,3281970),(65575045,4209917),rt2,(163313045,1612020),rt790,rt791] [rt38,rt38,rt38,rt38,rt38,rt38,rt38,rt38,rt405,rt405,rt405,rt262,rt262,rt262,rt405,rt262,rt262,rt262,rt405,rt262,rt262,rt792,rt792,rt790,rt791],
quote90 11937 55291623984 8034058003 173874708 1502064 173874708 1502064 122861880 2187936 100515804 2702963 [rt2,rt586,rt1,rt551,rt671,rt474,rt475,rt476,rt0,rt1,rt0,rt1,rt3,rt2,rt0,rt1,rt3,rt1,rt0,(79976031,3427805),(63693702,4342326),rt2,(162197021,1624772),rt793,rt794] [rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt406,rt406,rt406,rt263,rt263,rt263,rt406,rt263,rt263,rt263,rt406,rt263,rt263,rt795,rt795,rt793,rt794],
quote90 11937 116672496486 5019723992 157895052 1673930 0 0 0 0 0 0 [rt3,rt3,rt0,rt5,rt1,rt0,rt1,rt68,rt5,rt0,rt3,rt0,rt5,rt3,rt7,rt18,rt5,rt7,rt7,rt407,rt408,rt0,rt479,rt187,rt162] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt3,rt111,rt111,rt30,rt30,rt30,rt111,rt30,rt30,rt30,rt111,rt30,rt30,rt280,rt280,rt187,rt162],
quote90 11937 116672496486 5274286907 157895052 1673930 0 0 0 0 0 0 [rt3,rt1,rt0,rt2,rt2,rt134,rt1,rt68,rt1,rt3,rt0,rt2,rt3,rt0,rt2,rt1,rt0,rt1,rt0,rt407,rt408,rt1,rt479,rt187,rt205] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt111,rt111,rt111,rt30,rt30,rt30,rt111,rt30,rt30,rt30,rt111,rt30,rt30,rt280,rt280,rt187,rt205],
quote90 11937 118407637067 4840429991 169410302 1542348 0 0 0 0 0 0 [rt1,rt2,rt0,rt1,rt2,rt668,rt2,rt589,rt1,rt1,rt3,rt0,rt3,rt3,rt1,rt1,rt2,rt0,rt2,(93797404,2902929),(71115179,3874485),rt2,(166599484,1574466),rt796,rt797] [rt49,rt49,rt49,rt49,rt49,rt49,rt49,rt49,rt439,rt439,rt439,rt264,rt264,rt264,rt439,rt264,rt264,rt264,rt439,rt264,rt264,(118141904,2278616),(118141904,2278616),rt796,rt797],
quote90 11937 116672496486 5380624886 157895052 1673930 0 0 0 0 0 0 [rt7,rt2,rt3,rt1,rt0,rt134,rt0,rt68,rt3,rt12,rt0,rt7,rt3,rt3,rt0,rt1,rt0,rt3,rt0,rt407,rt408,rt3,rt3,rt187,rt205] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt3,rt5,rt3,rt30,rt30,rt30,rt5,rt30,rt30,rt30,rt5,rt30,rt30,rt280,rt280,rt187,rt205],
quote90 11937 118872510904 4633610532 172411763 1514188 0 0 0 0 0 0 [rt1,rt0,rt2,(323215113,736454),rt3,rt669,rt1,rt592,rt0,rt0,(207398323,1236033),rt3,rt9,rt0,rt3,rt3,rt0,rt1,rt0,(94671205,2872646),(71584372,3848857),rt1,(166877812,1571286),rt798,rt799] [rt50,rt50,rt50,rt50,rt50,rt50,rt50,rt50,rt0,rt3,(178032153,1467609),rt265,rt265,rt265,rt0,rt265,rt265,rt265,rt5,rt265,rt265,(118339277,2274824),(118339277,2274824),rt798,rt799],
quote90 11937 116672496486 5480913983 157895052 1673930 0 0 0 0 0 0 [rt3,rt0,rt1,rt3,rt0,rt134,rt1,rt68,rt12,rt0,rt7,rt7,rt0,rt7,rt5,rt0,rt12,rt1,rt3,rt407,rt408,rt5,rt479,rt187,rt205] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt111,rt111,rt111,rt30,rt30,rt30,rt111,rt30,rt30,rt30,rt111,rt30,rt30,rt280,rt280,rt187,rt205],
quote90 11937 121047567149 4483997218 183111237 1425516 0 0 0 0 0 0 [rt3,rt0,rt5,rt3,rt0,rt0,rt0,(141556816,1880246),rt3,rt0,rt0,rt0,rt7,rt1,rt5,rt0,rt0,rt12,rt12,(98435938,2763293),(73256930,3757497),rt1,(167869983,1559948),(135009451,1978903),(138914577,1920060)] [rt518,rt518,rt518,rt518,rt518,rt518,rt518,rt518,(183889790,1419064),rt0,(185111850,1408936),rt519,rt519,rt519,rt3,rt519,rt519,rt519,rt0,rt519,rt519,(119042862,2261307),(119042862,2261307),(135009451,1978903),(138914577,1920060)],
quote90 11937 135392576966 974743156 238605832 1059691 0 0 0 0 0 0 [rt9,rt1,rt3,rt1,rt2,rt2,rt9,rt597,rt0,rt0,rt3,rt2,rt0,rt2,rt0,rt0,rt3,rt3,rt0,(113941955,2365027),(81931928,3345136),rt1,(173016042,1509180),rt800,rt801] [rt51,rt51,rt51,rt51,rt51,rt51,rt51,rt51,rt1,rt706,rt1,rt266,rt266,rt266,rt706,rt266,rt266,rt266,rt706,rt266,rt266,rt802,rt802,rt800,rt801],
quote90 11937 116672496486 5329051653 157895052 1673930 0 0 0 0 0 0 [rt1,rt0,rt1,rt1,rt0,rt134,rt0,rt68,rt12,rt0,rt5,rt1,rt0,rt0,rt3,rt7,rt0,rt1,rt3,rt407,rt408,rt0,rt479,rt187,rt205] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt5,rt111,rt3,rt30,rt30,rt30,rt111,rt30,rt30,rt30,rt111,rt30,rt30,rt280,rt280,rt187,rt205],
quote90 11937 118304879587 5245924779 168746847 1549929 0 0 0 0 0 0 [rt3,rt2,rt3,rt1,rt2,rt552,rt2,rt477,rt0,rt1,rt3,rt2,rt0,rt1,rt1,rt1,rt3,rt0,rt2,(93604256,2909623),(71011467,3880150),rt2,(166537962,1575169),rt803,rt804] [rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt409,rt409,rt409,rt267,rt267,rt267,rt409,rt267,rt267,rt267,rt409,rt267,rt267,(118098276,2279454),(118098276,2279454),rt803,rt804],
quote90 11937 122988577743 2292650114 192451227 1348110 0 0 0 0 0 0 [rt2,rt2,rt2,rt1,rt0,rt1,rt2,rt144,rt0,rt0,rt0,rt2,rt0,rt1,rt0,rt0,rt0,rt0,rt0,rt653,rt654,rt2,rt603,rt334,rt335] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt124,rt124,rt124,rt55,rt55,rt55,rt124,rt55,rt55,rt55,rt124,rt55,rt55,rt344,rt344,rt334,rt335],
quote90 11937 122988577743 1011746781 192451227 1348110 0 0 0 0 0 0 [rt1,rt9,rt2,rt9,rt2,rt279,rt2,rt144,rt3,rt1,rt3,rt9,rt3,rt0,rt0,rt0,rt0,rt1,rt3,rt653,rt654,(273188231,912346),rt603,rt334,rt335] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt124,rt124,rt124,rt55,rt55,rt55,rt124,rt55,rt55,rt55,rt124,rt55,rt55,rt344,rt344,rt334,rt335],
quote90 11937 122988577743 4873312536 192451227 1348110 0 0 0 0 0 0 [rt1,rt2,rt1,rt2,rt2,rt279,rt2,rt144,rt0,rt1,rt3,rt1,rt0,rt2,rt0,rt3,rt3,rt0,rt1,rt653,rt654,rt2,rt603,rt334,rt335] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt124,rt124,rt124,rt55,rt55,rt55,rt124,rt55,rt55,rt55,rt124,rt55,rt55,rt344,rt344,rt334,rt335]]
private theorem success : checkAll pk2_28_20_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨27718230633599340,46189226344536664,41545222304340176,53773893329476096,36377894346002576,50098580484576840,48305577014641024,55783938467413872⟩,⟨27718230153795276,42791045950619032,37120584489899040,48729548099664528,33517112104065300,45994139795736512,42054602519568880,51067778024181808⟩,⟨18741885798995196,35354998730988708,33802106006505668,41130718045782272,31382967411722420,39146946286869472,37225091897777360,43585095229279616⟩,⟨18741884316240636,33635394330712016,33802104523751108,40372140930892064,29583920059873980,38343304885459344,37225090415022800,42926777612211664⟩,⟨16275564871755502,31740913636054908,32432990691628996,38827736794155744,27414048167611380,36669076060798432,36100870157073856,41451336915369136⟩,⟨16275564335280774,31740913099580180,29201504991179572,37410371626060848,26148310892971212,36109057066966480,33776914287305884,40144371414580336⟩,⟨13820184150830048,28862829670774180,29201502162007760,35882709759455972,25267885786702136,33840561766909796,33424956896893584,38722725409289136⟩,⟨13820183391450164,28862828911394296,27278836651230664,35005223988990864,24313909890999572,33425749999518612,31978115115614012,37853518344143424⟩,⟨8853180389219942,28218854384229028,25356168740142452,33934423045144176,20144865254761524,32314738472540376,29807199334425356,36509142098824288⟩,⟨8853179136595314,26036805357518872,25356167487517824,32967857927167244,20144864002136896,30943483899602632,29807198081800728,35753992365704008⟩,⟨8853178973637850,26036805194561408,25356167324560360,32967857764209780,20144863839179432,30943483736645168,29807197918843264,35753992202746544⟩,⟨8593094644294625,23909305671100344,25138012345469156,32025455051763612,20144860895451764,29606508805612220,29807194975115596,35017719490535608⟩,⟨8593092711377377,23909303738183096,22380524129022824,29326394735192880,19289172573559912,29184491825694092,27765968480780436,33860805587558636⟩,⟨8593092293211177,14347938973749726,16865551143798444,22944982680867868,15010740210520698,22135302463442636,21371370277354996,26501512205839408⟩,⟨4746094884,6452258517956303,7292644475562681,13744898247424098,8655271356085631,15174578724220716,15947911085553426,22467218453688508⟩]
private theorem credit : claim92 pk2_28_20_4_0 mn introIndices startCap (flat92 56979983116057464) qs92 = true := by decide +kernel
private theorem amount : price pk2_28_20_4_0 lg 56979983116057464 ≤ 97844946926184202 := by decide +kernel
theorem cert : Cert pk2_28_20_4_0 vx1 97844946926184202 := approve _ lg mn tickets _ success 56979983116057464 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_28_20_4_0 97844946926184202 ≤ 102069099762785417 := by decide +kernel
end pk2_28_20_4_0_v
namespace pk2_28_24_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1523900824038,33418894058,14564898344,0],
![0,0,5903174345,0],
vx0,
![0,106407956894,0,943914744],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,665169963362,144441918100,1977364520],
![11319351417995,0,0,0],
![0,11538694544,5714047903,0],
![30506618134902,622423406224,25248703925,0],
vx8] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2706974110945,147432713388,25872311834,531601442]
  | some i => match i.val with
    | 1 => ![339162325881,51041092743,8669967149,546762889]
    | 3 => ![767009209252,58285707578,12759173074,270022592]
    | 4 => ![1437576002320,53771267400,19496665570,329658229]
    | 5 => ![2044025158135,144073288906,19536084092,714398587]
    | 7 => vx4
    | 9 => ![2206070157595,144718737268,23136629234,659992670]
    | 10 => vx4
    | 12 => ![2171285159858,144480360298,22729981199,671514828]
    | 13 => vx4
    | 15 => ![2342662260484,146203717332,25263680204,620333964]
    | 16 => ![3153358527655,156048018418,30138694949,452860732]
    | 17 => vx4
    | 18 => ![2198087592355,144568671256,22880653749,662636870]
    | 23 => ![2706974110945,147432713388,25872311834,531601442]
    | 24 => ![2701267335955,147375235750,25817768966,532901796]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt3,rt3,rt0,rt0,rt453,rt430,rt570,rt431,rt3,rt2,(166793592,1572248),rt2,rt3,rt2,rt2,rt0,rt0,rt1,rt1,(76136340,3610056),(52766464,5266335),rt2,rt432,rt200,rt162] [rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt410,rt410,rt410,rt268,rt268,rt268,rt410,rt268,rt268,rt268,rt410,rt268,rt268,rt26,rt26,rt200,rt162],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt1,rt2,rt0,rt440,rt0,rt433,rt0,rt434,rt1,rt1,rt3,rt0,rt1,rt0,rt1,rt2,rt3,rt0,rt3,(85758001,3188994),(60922762,4544774),rt1,rt732,rt441,rt442] [rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt411,rt411,rt411,rt319,rt319,rt319,rt411,rt319,rt319,rt319,rt411,rt319,(75934144,3619653),rt659,rt733,rt441,rt442],
quote90 11937 53770483330 8066898768 215122537 1192386 215122537 1192386 170456489 1530393 93382026 2917325 [rt2,rt9,rt1,rt1,rt2,(229460443,1111368),rt1,(140225812,1900302),rt3,rt1,(222601316,1150126),rt1,rt3,rt3,rt3,rt3,rt0,rt3,rt1,(101610924,2671197),(73706178,3732958),rt2,rt0,(136025425,1963594),(139609640,1909586)] [rt520,rt520,rt520,rt520,rt520,rt520,rt520,rt520,rt707,rt707,rt707,rt561,rt561,rt561,rt707,rt561,rt561,rt561,rt707,rt561,(91867397,2969818),(119889108,2245049),(121779681,2208727),(136025425,1963594),(139609640,1909586)],
quote90 11937 144072471852 4046731102 165559964 1586345 0 0 0 0 0 0 [rt5,rt0,rt3,rt0,rt0,rt3,rt1,rt42,rt7,rt0,rt3,rt3,rt12,rt5,rt12,rt18,rt7,rt3,rt5,rt412,rt413,rt3,rt182,rt67,rt162] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt126,rt126,rt126,rt34,rt34,rt34,rt126,rt34,rt34,rt34,rt126,rt34,rt414,rt402,rt183,rt67,rt162],
quote90 11937 144072471852 4358778813 165559964 1586345 0 0 0 0 0 0 [rt0,rt2,rt1,rt2,(267617546,931932),rt65,rt329,rt42,rt3,rt3,rt0,rt2,rt1,rt2,rt1,rt3,rt5,rt1,rt1,rt412,rt413,rt2,rt182,rt67,rt75] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt126,rt126,rt126,rt34,rt34,rt34,rt126,rt34,rt34,rt34,rt126,rt34,rt414,rt402,rt183,rt67,rt75],
quote90 11937 144717940854 3880974943 196073055 1318094 0 0 0 0 0 0 [rt0,rt2,rt0,rt2,rt2,(233703260,1087394),rt2,(142818645,1861232),rt0,rt9,rt5,rt1,rt0,rt9,rt2,rt0,rt2,rt1,rt2,(102599251,2642529),(71106658,3874951),rt2,(170187296,1533469),(135619482,1969711),(139331920,1913771)] [rt521,rt521,rt521,rt521,rt521,rt521,rt521,rt521,rt708,rt708,rt708,rt522,rt522,rt522,rt708,rt522,rt522,rt522,rt708,rt522,rt522,(120157504,2239892),(120686155,2229736),(135619482,1969711),(139331920,1913771)],
quote90 11937 144072471852 4489129784 165559964 1586345 0 0 0 0 0 0 [rt3,rt0,rt5,rt3,rt0,rt65,rt0,rt42,rt0,rt5,rt3,rt7,rt0,rt0,rt5,rt3,rt1,rt0,rt1,rt412,rt413,rt3,rt182,rt67,rt75] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt3,rt126,rt126,rt34,rt34,rt34,rt126,rt34,rt34,rt34,rt3,rt34,rt414,rt402,rt183,rt67,rt75],
quote90 11937 144479554386 3660445050 192626884 1346654 0 0 0 0 0 0 [rt0,rt1,rt2,rt1,rt3,(229595702,1110604),rt2,(140308470,1899056),rt3,rt1,rt1,rt1,rt9,rt0,rt0,rt0,rt5,rt2,rt5,(101642432,2670283),(70443532,3911172),rt1,(169793926,1537964),(135515927,1971272),(139261075,1914839)] [rt269,rt269,rt269,rt269,rt269,rt269,rt269,rt269,rt415,rt415,rt415,rt270,rt270,rt270,rt415,rt270,rt270,rt270,rt415,rt270,rt270,(119897665,2244884),(120407202,2235095),(135515927,1971272),(139261075,1914839)],
quote90 11937 144072471852 4612065928 165559964 1586345 0 0 0 0 0 0 [rt0,rt3,rt3,rt3,rt3,rt0,rt3,rt42,rt5,rt1,rt7,rt7,rt3,rt3,rt0,rt3,rt7,rt1,rt5,rt412,rt413,rt0,rt182,rt67,rt75] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt180,rt7,rt12,rt34,rt34,rt34,rt5,rt34,rt34,rt34,rt5,rt34,rt414,rt402,rt183,rt67,rt75],
quote90 11937 146202811352 3514604400 214098910 1198170 0 0 0 0 0 0 [rt7,rt3,rt7,rt0,rt0,rt0,rt0,rt560,rt0,rt1,rt1,rt0,rt12,rt0,rt7,rt1,rt5,rt3,rt180,(107604077,2516237),(73710592,3732717),rt2,(171731965,1519822),rt910,rt911] [rt41,rt41,rt41,rt41,rt41,rt41,rt41,rt41,rt709,rt5,rt3,rt271,rt271,rt271,rt3,rt271,rt271,rt271,rt709,rt271,rt271,(121516642,2213781),(121781537,2208691),rt910,rt911],
quote90 450 156047200201 411578 250671290 991514 0 0 0 0 0 0 [rt2,rt2,rt5,rt2,rt1,rt2,rt2,rt330,rt5,rt0,rt2,rt0,rt0,rt0,rt1,rt2,rt0,rt5,rt3,(119074701,2260695),(89165382,3063462),rt2,rt745,rt447,rt448] [rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt416,rt416,rt416,rt320,rt320,rt320,rt416,rt320,rt320,rt320,rt416,rt320,(111135752,2431978),rt660,rt746,rt447,rt448],
quote90 11937 144072471852 4425910406 165559964 1586345 0 0 0 0 0 0 [rt0,rt3,rt3,rt1,rt0,rt65,rt3,rt42,rt7,rt0,rt3,rt3,rt1,rt3,rt0,rt3,rt7,rt1,rt0,rt412,rt413,rt3,rt182,rt67,rt75] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt126,rt3,rt126,rt34,rt34,rt34,rt126,rt34,rt34,rt34,rt126,rt34,rt414,rt402,rt183,rt67,rt75],
quote90 11937 144567882405 4373997468 193903774 1336072 0 0 0 0 0 0 [rt3,rt9,rt1,rt2,rt2,rt1,rt2,(141238551,1885041),rt1,rt2,rt0,rt1,rt1,rt9,rt2,rt0,rt1,rt0,rt5,(101996957,2660000),(70954481,3883263),rt2,(170097024,1534500),(135595718,1970069),(139315662,1914016)] [rt272,rt272,rt272,rt272,rt272,rt272,rt272,rt272,rt417,rt417,rt417,rt321,rt321,rt321,rt417,rt321,rt321,rt321,rt417,rt321,(88437681,3088682),(119993941,2243035),(120622140,2230966),(135595718,1970069),(139315662,1914016)],
quote90 11937 147431854901 945412196 219256805 1169025 0 0 0 0 0 0 [rt9,rt1,rt2,rt2,rt1,rt1,rt1,rt139,rt3,rt0,(238867922,1058210),rt0,rt0,rt2,rt0,rt1,rt1,rt3,rt0,rt912,rt913,rt2,rt449,rt215,rt216] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt196,rt196,rt196,rt133,rt133,rt133,rt196,rt133,rt133,rt133,rt196,rt133,rt914,rt543,rt450,rt215,rt216],
quote90 0 147374452577 0 202924386 1261313 0 0 0 0 0 0 [rt2,rt1,rt2,rt2,rt0,rt2,rt1,rt331,rt2,rt0,rt3,rt0,rt0,rt0,rt3,rt9,rt3,rt5,rt0,(108907816,2485132),(80546897,3401659),(284604333,872207),rt752,rt451,rt452] [rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt418,rt418,rt418,rt322,rt322,rt322,rt418,rt322,rt322,rt322,rt418,rt322,(100393672,2706506),(121870692,2206978),rt753,rt451,rt452],
quote90 11937 147431854901 4020226241 219256805 1169025 0 0 0 0 0 0 [rt1,rt2,rt2,rt2,rt2,rt2,rt1,rt139,rt0,rt0,(238867922,1058210),rt1,rt3,rt0,rt1,rt0,rt3,rt3,rt1,rt912,rt913,rt2,rt449,rt215,rt216] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt196,rt196,rt196,rt133,rt133,rt133,rt196,rt133,rt133,rt133,rt196,rt133,rt914,rt543,rt450,rt215,rt216]]
private theorem success : checkAll pk2_28_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨39126047932139600,57597043643076928,52953039602880440,65181710628016360,47785711644542832,61506397783117096,59713394313181280,67191755765954136⟩,⟨39126046952737136,54198862749560896,48528401288840904,60137364898606392,44924928903007160,57401956594678368,53462419318510744,62475594823123656⟩,⟨31141165568249756,42128776770435400,45209922337526872,52538534376803464,40490272365766904,49584205698011056,48632908228798592,54992911560300832⟩,⟨23319431136487784,40991459031226928,44994905423420816,51779955147439960,36841664633544168,48642900229550912,48632904631570736,54334591828759592⟩,⟨20267595597867192,38743544911778744,43024403256314864,49810214715161888,34043567525743416,46284799349954840,47098054323952064,52693695211306960⟩,⟨20267595476275424,38515803105229664,38473041603033568,47596880632893488,32478116048711164,45427838496752152,43803734656390720,50978389180563936⟩,⟨17544752782446120,35119831736564456,38473037124958488,45898941985584392,31538840757371800,42410363757195344,43393676866518936,49355171981237416⟩,⟨17544752629397424,35119831583515760,35857001429095748,44551553051408208,30372666606412632,41802819269094072,41407253802265912,48159110987785520⟩,⟨11666311394583864,33222266294143424,33240960800194060,42984584564160032,25324993024870892,40114714956462744,38590790761061920,46341543174847680⟩,⟨11666310560265896,30793425471142688,33240959965876092,41886710629676888,25324992190552924,38448266580556968,38590789926743952,45468218124891880⟩,⟨11666310415716904,30793425326593696,33240959821327100,41886710485127896,25324992046003932,38448266436007976,38590789782194960,45468217980342888⟩,⟨10658631348748126,28425301800222248,33240955283921348,40816279675061088,25291550946946224,36823475545554104,38590785244789208,44616722332690248⟩,⟨10658629608712782,28425300060186904,29477232888023804,35216303842943124,24207629236673984,36201386861420104,35863354709403028,42979569745002864⟩,⟨10658629147489530,15855848669326550,21949791115076140,28180472465899412,18788028924266248,27235044899397712,27500554881483348,33205781394888984⟩,⟨8464314828,7011269917350159,9674641176132894,16685902629168224,11172590786333616,18256708668046068,20847223498151684,27931341379864136⟩]
private theorem credit : claim92 pk2_28_24_0_0 mn introIndices startCap (flat92 68387799835094904) qs92 = true := by decide +kernel
private theorem amount : price pk2_28_24_0_0 lg 68387799835094904 ≤ 112675752562331270 := by decide +kernel
theorem cert : Cert pk2_28_24_0_0 vx1 112675752562331270 := approve _ lg mn tickets _ success 68387799835094904 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_28_24_0_0 112675752562331270 ≤ 116899905398932485 := by decide +kernel
end pk2_28_24_0_0_v
namespace pk2_28_24_24_0_v
private def lg : Ledger := ⟨vx1,vx68,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![679720457806,12050493234,6496524718,0],
![0,0,11172860838,0],
![0,3056540799,0,0],
![0,89190461264,0,1073790541],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,169979526249,11147648797,124368312],
![7026418536880,414023344555,113169943012,2221069615],
![0,14263116803,6785421218,0],
![33804119729130,565564505287,38554277612,0],
![23136688578751,170830926892,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2706974002738,147432658804,25872311742,531600808]
  | some i => match i.val with
    | 1 => ![339162330499,51041128461,8669967115,546763225]
    | 3 => ![767009209253,58285707578,12759173040,270022592]
    | 4 => ![1439923268123,52578385776,19735360615,354778694]
    | 5 => vx30
    | 7 => vx30
    | 9 => ![2194047133174,147487337061,24474625742,663975242]
    | 10 => vx30
    | 12 => ![2136767919226,148755285992,25650400082,682948394]
    | 13 => vx30
    | 15 => ![2342662247433,148253501148,25263679832,620333964]
    | 16 => ![3153358730433,156400769668,30138695164,452860732]
    | 17 => vx30
    | 18 => ![2203648631602,145750196075,22539082826,660794744]
    | 23 => ![2706974002738,149043248444,25872311742,531600808]
    | 24 => ![2701267305850,148972475667,25817769024,532902888]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(236835562,1069694),rt5,rt0,rt3,(162216129,1624554),(119613884,2250336),(148022212,1786745),(73097359,3766214),rt5,rt2,(152119376,1739927),rt0,rt0,rt0,rt0,rt5,(194152371,1334012),rt5,rt3,(69437992,3969324),(36577389,7658193),rt850,rt851,rt163,rt127] [rt157,rt157,rt157,rt157,rt157,rt157,rt157,rt157,rt289,rt289,rt289,rt158,rt158,rt158,rt289,rt158,rt158,rt158,rt289,rt158,rt158,rt510,rt510,rt163,rt127],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt0,rt1,rt0,rt1,rt3,(160918995,1639376),rt0,(98339371,2766094),rt5,rt1,rt5,rt1,rt0,rt3,rt5,rt2,rt0,rt0,rt0,(79059653,3471301),(44733687,6238729),(171609521,1520837),(105995485,2554615),rt756,rt757] [rt159,rt159,rt159,rt159,rt159,rt159,rt159,rt159,rt290,rt290,rt290,rt172,rt172,rt172,rt290,rt172,rt172,rt172,rt290,rt172,(73357205,3752020),(98671138,2756470),(98671138,2756470),rt756,rt757],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt2,rt2,rt2,rt2,rt2,(231385536,1100490),rt1,(141402258,1882575),rt3,rt1,(209157487,1226092),rt0,rt3,rt1,rt3,rt1,rt0,rt0,rt0,(95474212,2849202),(57561849,4818109),(183929892,1418731),(113605225,2373061),(130540926,2046236),(136429105,1957512)] [rt273,rt273,rt273,rt273,rt273,rt273,rt273,rt273,rt419,rt419,rt419,rt323,rt323,rt323,rt419,rt323,rt323,rt323,rt419,rt323,(94393659,2882265),(105363613,2569690),(105755041,2560352),(130540926,2046236),(136429105,1957512)],
quote90 11937 144072471852 4046731102 165559964 1586345 0 0 0 0 0 0 [rt3,rt3,rt3,rt5,rt3,rt3,rt0,rt42,rt18,rt1,rt0,rt0,rt5,rt3,rt18,rt3,rt7,rt5,rt3,rt291,rt292,(178515583,1463603),rt710,rt420,rt421] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt35,rt35,rt35,rt20,rt20,rt20,rt35,rt20,rt20,rt20,rt35,rt20,rt293,rt422,rt422,rt420,rt421],
quote90 11937 144072471852 4358778813 165559964 1586345 0 0 0 0 0 0 [rt0,rt2,rt0,rt1,rt2,rt65,rt329,rt42,rt0,rt3,rt0,rt2,rt1,rt1,rt1,rt5,rt0,rt3,rt3,rt291,rt292,(178515583,1463603),rt710,rt420,rt421] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt35,rt35,rt35,rt20,rt20,rt20,rt35,rt20,rt20,rt20,rt35,rt20,rt293,rt422,rt422,rt420,rt421],
quote90 11937 147486542085 3780012657 207412012 1235955 0 0 0 0 0 0 [rt0,rt2,rt5,rt2,rt1,(247218380,1011025),rt1,(151077885,1751828),rt1,rt1,rt0,rt1,rt3,rt2,rt1,rt1,rt2,rt3,rt9,(99162333,2742222),(54784341,5068696),(181262330,1440839),(111957591,2412370),(130107188,2052772),(136132370,1961983)] [rt274,rt274,rt274,rt274,rt274,rt274,rt274,rt274,rt423,rt423,rt423,rt324,rt324,rt324,rt423,rt324,rt324,rt324,rt423,rt324,(89838921,3040119),(104221259,2596945),(104221259,2596945),(130107188,2052772),(136132370,1961983)],
quote90 11937 144072471852 4489129784 165559964 1586345 0 0 0 0 0 0 [rt7,rt1,rt12,rt0,rt2,rt65,rt0,rt42,rt1,rt0,rt5,rt5,rt0,rt3,rt0,rt1,rt3,rt0,rt0,rt291,rt292,(178515583,1463603),rt710,rt420,rt421] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt35,rt35,rt35,rt20,rt20,rt20,rt35,rt20,rt20,rt20,rt35,rt20,rt293,rt422,rt422,rt420,rt421],
quote90 11937 148754497309 3497980887 217376200 1179651 0 0 0 0 0 0 [rt0,rt2,rt2,rt2,rt2,rt2,rt1,(158335750,1668894),rt3,rt1,rt1,rt3,rt2,rt0,rt1,rt0,rt0,rt9,rt0,(101928861,2661975),(53692396,5175645),(180213608,1449530),(111309843,2427824),(129936668,2055342),(136015712,1963741)] [rt160,rt160,rt160,rt160,rt160,rt160,rt160,rt160,rt294,rt294,rt294,rt161,rt161,rt161,rt294,rt161,rt161,rt161,rt294,rt161,rt161,(103618271,2612971),(103618271,2612971),(129936668,2055342),(136015712,1963741)],
quote90 11937 144072471852 4612065928 165559964 1586345 0 0 0 0 0 0 [rt3,rt0,rt1,rt3,rt1,rt0,rt1,rt42,rt5,rt1,rt5,rt7,rt1,rt5,rt1,rt18,rt12,rt0,rt0,rt291,rt292,rt0,rt710,rt420,rt421] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt35,rt35,rt7,rt20,rt20,rt20,rt35,rt20,rt20,rt20,rt7,rt20,rt293,rt422,rt422,rt420,rt421],
quote90 11937 148252713015 3435608548 214098910 1198170 0 0 0 0 0 0 [rt5,rt2,rt5,rt0,rt3,rt3,rt0,rt560,rt0,rt1,rt0,rt3,rt18,rt3,rt12,rt0,rt7,rt3,rt18,(101018931,2688369),(57617478,4813199),(183983320,1418288),(113638225,2372273),(130549613,2046106),(136435049,1957422)] [rt41,rt41,rt41,rt41,rt41,rt41,rt41,rt41,rt295,rt295,rt295,rt173,rt173,rt173,rt295,rt173,rt173,rt173,rt295,rt173,(94484884,2879103),(105785760,2559619),(105785760,2559619),(130549613,2046106),(136435049,1957422)],
quote90 0 156399894452 0 250671290 991514 0 0 0 0 0 0 [rt2,rt1,rt1,rt2,rt2,rt1,rt1,rt330,rt0,rt5,(246433367,1015461),rt3,rt1,rt3,rt0,rt2,rt1,rt7,rt1,(112489554,2399679),(73072268,3767584),(198826347,1295276),(122806095,2189007),(132963046,2009739),(138086162,1932543)] [rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt296,rt296,rt296,rt174,rt174,rt174,rt296,rt174,rt174,rt174,rt296,rt174,(119828652,2246210),(109984393,2459447),(114320126,2356005),(132963046,2009739),(138086162,1932543)],
quote90 11937 144072471852 4425910406 165559964 1586345 0 0 0 0 0 0 [rt5,rt1,rt1,rt3,rt0,rt65,rt0,rt42,rt3,rt0,rt7,rt0,rt0,rt3,rt0,rt5,rt3,rt3,rt1,rt291,rt292,rt0,rt710,rt420,rt421] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt35,rt35,rt35,rt20,rt20,rt20,rt35,rt20,rt20,rt20,rt35,rt20,rt293,rt422,rt422,rt420,rt421],
quote90 11937 145749390969 4334771581 191009106 1360062 0 0 0 0 0 0 [rt1,rt1,rt5,rt1,rt1,rt1,rt2,(139130089,1916812),rt2,rt2,rt3,rt2,rt3,rt2,rt0,rt1,rt0,rt3,rt5,(94608114,2874832),(54967382,5050768),(181438125,1439382),(112066172,2409780),(130135771,2052341),(136151925,1961688)] [rt275,rt275,rt275,rt275,rt275,rt275,rt275,rt275,rt424,rt424,rt424,rt325,rt325,rt325,rt424,rt325,rt325,rt325,rt424,rt325,(90139084,3029716),(104322338,2594533),(104322338,2594533),(130135771,2052341),(136151925,1961688)],
quote90 11937 149042435919 856641946 219256805 1169025 0 0 0 0 0 0 [rt9,rt0,rt9,rt1,rt2,rt2,rt1,rt139,rt3,rt1,rt711,rt1,rt5,rt0,rt1,rt2,rt1,rt0,rt5,rt655,rt656,(190653501,1363009),(117758095,2285990),rt915,rt916] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt125,rt125,rt125,rt175,rt175,rt175,rt125,rt175,rt175,rt175,rt125,rt175,rt657,(107258270,2524487),(109620946,2468118),rt915,rt916],
quote90 0 148971665069 0 218794581 1171637 0 0 0 0 0 0 [rt9,rt1,rt9,rt2,rt1,rt1,rt664,rt331,rt2,rt1,rt3,rt0,rt0,rt3,rt3,rt2,rt0,rt1,rt1,(102322670,2650552),(64453784,4288783),(190549017,1363875),(117693561,2287230),(131617176,2030019),(137165405,1946417)] [rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt297,rt297,rt297,rt176,rt176,rt176,rt297,rt176,rt176,rt176,rt297,rt176,(105695502,2561772),(107223418,2525319),(109560870,2469552),(131617176,2030019),(137165405,1946417)],
quote90 11937 147431854901 4020226241 219256805 1169025 0 0 0 0 0 0 [rt1,rt2,rt1,rt1,rt9,rt1,rt2,rt139,rt0,rt3,rt711,rt1,rt1,rt1,rt1,rt0,rt0,rt1,rt5,rt655,rt656,(190653501,1363009),(117758095,2285990),rt915,rt916] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt125,rt125,rt125,rt177,rt177,rt177,rt125,rt177,rt177,rt177,rt125,rt177,rt657,(107258270,2524487),(109620946,2468118),rt915,rt916]]
private theorem success : checkAll pk2_28_24_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨39126128780572224,57597124491509552,52953120451313064,65181791476448984,47785792492975456,61506478631549720,59713475161613904,67191836614386760⟩,⟨39126127812565200,54198943609388960,48528482148668968,60137445758434456,44925009762835224,57402037454506432,53462500178338808,62475675682951720⟩,⟨23319515512858812,43031953673331040,45210003116670040,52538615155946632,40525237461418280,49580258738066192,48632989007941760,54992992339444000⟩,⟨23319495862555236,40991523757294376,44994970149488264,51780019873507408,36841729359611616,48642964955618360,48632969357638184,54334656554827040⟩,⟨20267643953436376,38743593267347936,43024451611884056,49810263070731080,34043615881312608,46284847705524032,47098102679521256,52693743566876152⟩,⟨20267641658212984,38515849287167256,38473087784971136,47596926814831048,32478162230648732,45427884678689728,43803780838328288,50978435362501512⟩,⟨17544782736170650,35119861690289008,38473067078683032,45898971939308928,31538870711096340,42410393710919896,43393706820243480,49355201934961960⟩,⟨17544782584858338,35119861538976696,35857031384556676,44551583006869128,30372696561873552,41802849224555016,41407283757726840,48159140943246448⟩,⟨11666322799482364,33222277699041920,33240972205092556,42984595969058528,25325004429769388,40114726361361256,38590802165960432,46341554579746184⟩,⟨11666322007822108,30793436918698900,33240971413432300,41886722077233088,25325003638109132,38448278028113176,38590801374300176,45468229572448096⟩,⟨11666321698550508,30793436609427300,33240971104160700,41886721767961488,25325003328837532,38448277718841576,38590801065028576,45468229263176496⟩,⟨10658626111951906,28425296563426020,33240950047125116,40816274438264856,25291545710150004,36823470308757872,38590780007992992,44616717095894024⟩,⟨10658623639708826,28425294091182940,29477226919019836,35216297873939152,24207623267670028,36201380892416144,35863348740399072,42979563775998896⟩,⟨10658623400501634,15855842922338508,21949785368088240,28180466718911504,18788023177278352,27235039152409808,27500549134495452,33205775647901084⟩,⟨2728334736,7011264181370067,9674635440152802,16685896893188132,11172585050353524,18256702932065976,20847217762171592,27931335643884036⟩]
private theorem credit : claim92 pk2_28_24_24_0 mn introIndices startCap (flat92 68387890552552032) qs92 = true := by decide +kernel
private theorem amount : price pk2_28_24_24_0 lg 68387890552552032 ≤ 110154177796152296 := by decide +kernel
theorem cert : Cert pk2_28_24_24_0 vx1 110154177796152296 := approve _ lg mn tickets _ success 68387890552552032 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_28_24_24_0 110154177796152296 ≤ 114378330632753511 := by decide +kernel
end pk2_28_24_24_0_v
namespace pk2_28_24_8_0_v
private def lg : Ledger := ⟨vx1,vx68,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![679720457806,13425196678,12974681587,0],
![0,90872298618,0,0],
![0,0,4694703969,0],
![0,0,0,1073790541],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,169979526249,11147648797,2048799359],
![11031341591429,514586764195,127597653333,0],
vx0,
![31297819838112,650095129340,37894052904,0],
vx7] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2706973995873,147432658804,25872311360,531600714]
  | some i => match i.val with
    | 1 => ![339162358798,51041128462,8669967115,546763225]
    | 3 => ![767009209252,58285707578,12759173040,270022592]
    | 4 => ![1439923268122,52578385776,19735360615,354778694]
    | 5 => vx31
    | 7 => vx31
    | 9 => ![2194313509803,147460737057,24444981988,669398136]
    | 10 => vx31
    | 12 => ![2136767942187,148755285993,25650400082,686628786]
    | 13 => vx31
    | 15 => ![2342662247432,148253501149,25263679832,624978741]
    | 16 => ![3153358730432,155025992846,30138695412,452860732]
    | 17 => vx31
    | 18 => ![2204232162432,145718016426,22503246608,666429331]
    | 23 => ![2706973995873,149043248445,25872311380,531600714]
    | 24 => ![2701267308723,148972475668,25817768932,532901796]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt5,rt5,rt0,(179420865,1456100),(162216129,1624554),(119613884,2250336),(148022212,1786745),(73097359,3766214),rt5,rt2,(152119376,1739927),rt2,rt0,rt2,rt0,rt3,(194152371,1334012),rt0,rt5,(69437992,3969324),(36577389,7658193),rt1,rt678,rt208,rt209] [rt157,rt157,rt157,rt157,rt157,rt157,rt157,rt157,rt289,rt289,rt289,rt158,rt158,rt158,rt289,rt158,rt158,rt158,rt289,rt158,rt158,rt364,rt364,rt208,rt209],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt0,rt2,rt1,(241378531,1044024),rt3,(160918995,1639376),(199137286,1292699),(98339371,2766094),rt1,rt3,(173197757,1507675),rt5,rt0,rt3,rt0,rt1,rt1,rt0,rt5,(79059653,3471301),(44733687,6238729),(244935586,1023924),(151285699,1749454),rt917,rt918] [rt159,rt159,rt159,rt159,rt159,rt159,rt159,rt159,rt290,rt290,rt290,rt172,rt172,rt172,rt290,rt172,rt172,rt172,rt290,rt172,(73357205,3752020),(107282328,2523913),(107282328,2523913),rt917,rt918],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt9,rt0,rt1,rt2,rt2,(231385536,1100490),rt1,(141402258,1882575),rt3,rt1,(209157487,1226092),rt3,rt0,rt3,rt3,rt0,rt0,rt0,rt5,(95474212,2849202),(57561849,4818109),rt2,(158895439,1662499),(135002309,1979011),(139017840,1918504)] [rt273,rt273,rt273,rt273,rt273,rt273,rt273,rt273,rt419,rt419,rt419,rt323,rt323,rt323,rt419,rt323,rt323,rt323,rt419,rt323,(94393659,2882265),(112678679,2395166),(112678679,2395166),(135002309,1979011),(139017840,1918504)],
quote90 11937 144072471852 4046731102 165559964 1586345 0 0 0 0 0 0 [rt3,rt0,rt1,rt3,rt1,rt0,rt1,rt42,rt5,rt0,rt3,rt0,rt5,rt3,rt3,rt12,rt5,rt12,rt12,rt291,rt292,rt2,rt919,rt197,rt198] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt35,rt35,rt35,rt20,rt20,rt20,rt35,rt20,rt20,rt20,rt35,rt20,rt293,rt425,rt425,rt197,rt198],
quote90 11937 144072471852 4358778813 165559964 1586345 0 0 0 0 0 0 [rt1,rt1,rt1,rt2,rt2,rt65,rt329,rt42,rt0,rt1,rt0,rt9,rt1,rt2,rt0,rt0,rt3,rt1,rt1,rt291,rt292,rt1,rt919,rt197,rt198] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt35,rt35,rt35,rt20,rt20,rt20,rt35,rt20,rt20,rt20,rt35,rt20,rt293,rt425,rt425,rt197,rt198],
quote90 11937 147459936734 3780982872 207160793 1237375 0 0 0 0 0 0 [rt3,rt1,rt1,rt2,rt2,(246918947,1012717),rt1,(150894898,1753919),rt0,rt1,rt1,rt2,rt3,rt1,rt2,rt3,(277068169,898704),rt3,rt2,(99092583,2744246),(54789419,5068198),rt1,(157250818,1681291),(134569364,1985535),(138721648,1922967)] [rt523,rt523,rt523,rt523,rt523,rt523,rt523,rt523,rt712,rt712,rt712,rt562,rt562,rt562,rt712,rt562,rt562,rt562,rt712,rt562,(89847248,3039830),(111512416,2422991),(111512416,2422991),(134569364,1985535),(138721648,1922967)],
quote90 11937 144072471852 4489129784 165559964 1586345 0 0 0 0 0 0 [rt18,rt1,rt18,rt0,rt3,rt65,rt3,rt42,rt3,rt12,rt3,rt0,rt3,rt1,rt0,rt0,rt1,rt3,rt0,rt291,rt292,rt0,rt3,rt197,rt198] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt35,rt35,rt35,rt20,rt20,rt20,rt35,rt20,rt20,rt20,rt35,rt20,rt293,rt425,rt425,rt197,rt198],
quote90 11937 148754497309 3497980887 217376200 1179651 0 0 0 0 0 0 [rt1,rt1,rt9,rt2,rt3,(259094887,961897),rt1,(158335750,1668894),rt3,rt1,(223297826,1146191),rt0,rt2,rt5,rt0,rt0,rt3,rt2,rt0,(101928861,2661975),(53692396,5175645),rt2,(156600057,1688728),rt920,rt921] [rt160,rt160,rt160,rt160,rt160,rt160,rt160,rt160,rt294,rt294,rt294,rt161,rt161,rt161,rt294,rt161,rt161,rt161,rt294,rt161,rt161,(111050938,2434001),(111050938,2434001),rt920,rt921],
quote90 11937 144072471852 4612065928 165559964 1586345 0 0 0 0 0 0 [rt3,rt0,rt1,rt3,rt0,rt0,rt5,rt42,rt3,rt1,rt5,rt7,rt5,rt5,rt5,rt3,rt5,rt0,rt1,rt291,rt292,rt3,rt919,rt197,rt198] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt12,rt35,rt12,rt20,rt20,rt20,rt35,rt20,rt20,rt20,rt35,rt20,rt293,rt425,rt425,rt197,rt198],
quote90 11937 148252713015 3435608548 214098910 1198170 0 0 0 0 0 0 [rt7,rt1,rt7,rt0,rt1,rt0,rt1,rt560,rt3,rt3,rt3,rt0,rt5,rt5,rt3,rt0,rt7,rt7,rt3,(101018931,2688369),(57617478,4813199),rt2,(158928439,1662122),rt922,rt923] [rt41,rt41,rt41,rt41,rt41,rt41,rt41,rt41,rt295,rt295,rt295,rt173,rt173,rt173,rt295,rt173,rt173,rt173,rt295,rt173,(94484884,2879103),(112702080,2394608),(112702080,2394608),rt922,rt923],
quote90 1758 155025191008 6040582 202924386 1261313 0 0 0 0 0 0 [rt2,rt2,rt5,rt1,rt2,rt2,rt2,rt330,rt0,rt0,(246433367,1015461),rt0,rt0,rt1,rt2,rt2,rt1,rt3,rt1,(112489554,2399679),(73072268,3767584),rt1,(168096309,1557362),rt924,rt925] [rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt296,rt296,rt296,rt174,rt174,rt174,rt296,rt174,rt174,rt174,rt296,rt174,(119828652,2246210),(119203359,2258223),(119203359,2258223),rt924,rt925],
quote90 11937 144072471852 4425910406 165559964 1586345 0 0 0 0 0 0 [rt3,rt3,rt0,rt0,rt1,rt0,rt0,rt42,rt12,rt0,rt5,rt1,rt1,rt3,rt0,rt5,rt0,rt0,rt0,rt291,rt292,rt0,rt919,rt197,rt198] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt35,rt35,rt35,rt20,rt20,rt20,rt35,rt20,rt20,rt20,rt35,rt20,rt293,rt425,rt425,rt197,rt198],
quote90 11937 145717227924 4335839389 190705409 1362579 0 0 0 0 0 0 [rt3,rt2,rt0,rt2,rt0,(227305459,1123545),rt2,(138908878,1920146),rt2,rt2,rt0,rt2,rt0,rt1,rt2,rt1,rt0,rt1,rt3,(94523794,2877755),(54978505,5049679),rt1,(157362985,1680010),(134598891,1985090),(138741849,1922662)] [rt524,rt524,rt524,rt524,rt524,rt524,rt524,rt524,rt713,rt713,rt713,rt563,rt563,rt563,rt713,rt563,rt563,rt563,rt713,rt563,(90157323,3029084),(111591958,2421094),(111591958,2421094),(134598891,1985090),(138741849,1922662)],
quote90 11937 149042435919 856641946 219256805 1169025 0 0 0 0 0 0 [rt1,rt2,rt2,rt1,rt1,(261336417,954016),rt2,rt139,rt0,rt3,rt1,rt3,rt1,rt0,rt3,rt1,rt0,rt0,rt3,rt655,rt656,(263979566,944723),(163048310,1615045),rt525,rt526] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt125,rt125,rt125,rt175,rt175,rt175,rt125,rt175,rt175,rt175,rt125,rt175,rt657,rt926,rt926,rt525,rt526],
quote90 0 148971665069 0 218794581 1171637 0 0 0 0 0 0 [rt2,rt0,rt1,rt2,rt1,rt1,rt664,rt331,rt9,rt0,rt0,rt0,rt3,rt0,rt0,rt2,rt1,rt0,rt0,(102322670,2650552),(64453784,4288783),rt1,(162983775,1615782),rt927,rt928] [rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt297,rt297,rt297,rt176,rt176,rt176,rt297,rt176,rt176,rt176,rt297,rt176,(105695502,2561772),(115577870,2327877),(115577870,2327877),rt927,rt928],
quote90 11937 147431854901 4020226241 219256805 1169025 0 0 0 0 0 0 [rt2,rt2,rt2,rt2,rt2,rt0,rt1,rt139,rt0,rt0,rt711,rt0,rt0,rt5,rt0,rt0,rt1,rt1,rt1,rt655,rt656,(263979566,944723),(163048310,1615045),rt525,rt526] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt125,rt125,rt125,rt177,rt177,rt177,rt125,rt177,rt177,rt177,rt125,rt177,rt657,rt926,rt926,rt525,rt526]]
private theorem success : checkAll pk2_28_24_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨39126052678743784,57597048389681112,52953044349484624,65181715374620544,47785716391147016,61506402529721280,59713399059785464,67191760512558320⟩,⟨39126051710742472,54198867507566232,48528406046846240,60137369656611728,44924933661012496,57401961352683704,53462424076516080,62475599581128992⟩,⟨23319439411041740,43031877571513968,45209927014852968,52538539054129560,40525161359601192,49580182636249120,48632912906124688,54992916237626928⟩,⟨23319434418696516,40991462313435656,44994908705629544,51779958429648688,36841667915752904,48642903511759640,48632907913779464,54334595110968320⟩,⟨20267598118630520,38743547432542080,43024405777078200,49810217235925224,34043570046506752,46284801870718168,47098056844715400,52693697732070296⟩,⟨20267595011114824,38515802640069080,38473041137872968,47596880167732896,32478115583550572,45427838031591552,43803734191230120,50978388715403344⟩,⟨17544751396786824,35119830350905164,38473035739299192,45898940599925104,31538839371712508,42410362371536056,43393675480859640,49355170595578120⟩,⟨17544751176867048,35119830130985388,35856999976565376,44551551598877832,30372665153882256,41802817816563704,41407252349735544,48159109535255152⟩,⟨11666308614074396,33222263513633944,33240958019684584,42984581783650560,25324990244361420,40114712175953272,38590787980552448,46341540394338208⟩,⟨11666307822417396,30793422733294184,33240957228027584,41886707891828376,25324989452704420,38448263842708464,38590787188895448,45468215387043376⟩,⟨11666307487340100,30793422398216888,33240956892950288,41886707556751080,25324989117627124,38448263507631168,38590786853818152,45468215051966080⟩,⟨10658627765700926,28425298217175048,33240951700874144,40816276092013888,25291547363899024,36823471962506904,38590781661742008,44616718749643048⟩,⟨10658623160910190,28425293612384312,29477226440221204,35216297395140496,24207622788871388,36201380413617512,35863348261600436,42979563297200264⟩,⟨10658622978421146,21151258063893184,12266739343932260,28180466296831012,18788022755197864,27235038730329328,27500548712414964,33205775225820596⟩,⟨2307643100,7011263760678431,9674635019461166,16685896472496496,11172584629661888,18256702511374340,20847217341479956,27931335223192400⟩]
private theorem credit : claim92 pk2_28_24_8_0 mn introIndices startCap (flat92 68387814962450984) qs92 = true := by decide +kernel
private theorem amount : price pk2_28_24_8_0 lg 68387814962450984 ≤ 110489367656383989 := by decide +kernel
theorem cert : Cert pk2_28_24_8_0 vx1 110489367656383989 := approve _ lg mn tickets _ success 68387814962450984 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_28_24_8_0 110489367656383989 ≤ 114713520492985204 := by decide +kernel
end pk2_28_24_8_0_v
namespace pk2_28_28_12_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![858389821530,36075768668,13420047148,0],
vx0,
vx0,
![0,105328359122,0,1466105562],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,250624346941,267293517,146191221],
![11347281053684,404881791672,181231453020,1635338657],
vx0,
![31297819838112,642048648678,0,0],
vx7] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx69
  | some i => match i.val with
    | 1 => ![339162358799,51041099754,8669967027,546762934]
    | 3 => ![693339279802,59411799342,14014070270,259534836]
    | 4 => ![594651716802,55292408863,12524991395,305435323]
    | 5 => vx32
    | 7 => vx32
    | 9 => ![1387678220734,118380345744,21126235754,665067500]
    | 10 => vx32
    | 12 => ![1411822016453,118836421723,21497582524,652442010]
    | 13 => vx32
    | 15 => ![1501512141878,121000169884,22934256240,612627364]
    | 16 => ![1955037902453,135334493252,29585367079,467899216]
    | 17 => vx32
    | 18 => ![1383724224124,118305673662,20878747876,667135400]
    | 23 => vx69
    | 24 => vx69
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1,rt0,rt5,rt583,rt469,rt470,rt550,rt471,rt3,rt1,(127070966,2107070),rt3,rt1,rt0,rt0,rt5,(162182690,1624936),rt1,(218157244,1175238),(58004129,4779067),(30554447,9195399),rt825,rt678,rt208,rt209] [rt37,rt37,rt37,rt37,rt37,rt37,rt37,rt37,rt393,rt393,rt393,rt251,rt251,rt251,rt393,rt251,rt251,rt251,rt393,rt251,rt251,rt364,rt364,rt208,rt209],
quote90 11937 59411015665 8080632420 231576223 1099413 202730764 1262918 143251903 1854704 117197297 2296764 [rt3,rt0,rt1,rt2,rt3,rt472,rt1,rt473,rt0,rt5,rt3,rt1,rt0,rt2,rt1,rt3,rt3,rt0,rt3,(70578490,3903801),(37306332,7506889),(243586766,1031546),(150452594,1758973),rt895,rt896] [rt38,rt38,rt38,rt38,rt38,rt38,rt38,rt38,rt394,rt394,rt394,rt315,rt315,rt315,rt394,rt315,rt315,rt315,rt394,rt315,(61177347,4524634),(106691542,2538008),(106691542,2538008),rt895,rt896],
quote90 11937 55291623984 8034058003 173874708 1502064 173874708 1502064 122861880 2187936 100515804 2702963 [rt2,rt586,rt1,rt551,rt671,rt474,rt475,rt476,rt0,rt3,(146942226,1799097),rt2,rt5,rt1,rt0,rt0,rt0,rt0,rt0,(67074775,4116511),(35424989,7912044),(241779895,1041756),(149336571,1771726),rt897,rt898] [rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt39,rt395,rt395,rt395,rt316,rt316,rt316,rt395,rt316,rt316,rt316,rt395,rt316,(58092199,4771293),(105900129,2556890),(105900129,2556890),rt897,rt898],
quote90 11937 116672496486 5019723992 157895052 1673930 0 0 0 0 0 0 [rt3,rt0,rt1,rt5,rt0,rt0,rt1,rt68,rt12,rt3,rt3,rt1,rt3,rt1,rt5,rt180,rt7,rt7,rt12,rt396,rt397,(247178774,1011249),rt929,rt212,rt195] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt5,rt66,rt66,rt33,rt33,rt33,rt66,rt33,rt33,rt33,rt66,rt33,rt398,rt426,rt426,rt212,rt195],
quote90 11937 116672496486 5274286907 157895052 1673930 0 0 0 0 0 0 [rt0,rt2,rt0,rt2,rt2,rt134,rt1,rt68,rt0,rt3,rt899,rt2,rt0,rt1,rt1,rt3,rt3,rt3,rt0,rt396,rt397,(247178774,1011249),rt929,rt212,rt195] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt66,rt66,rt66,rt33,rt33,rt33,rt66,rt33,rt33,rt33,rt66,rt33,rt398,rt426,rt426,rt212,rt195],
quote90 11937 118379564233 4841453720 169229049 1544419 0 0 0 0 0 0 [rt0,rt1,rt1,rt2,rt1,rt1,(264077901,944377),(130408811,2048227),rt3,rt5,rt0,rt3,rt3,rt0,rt2,rt0,(227278139,1123699),rt3,rt1,(81285325,3371524),(42818133,6523620),(248880388,1001633),(153722226,1721612),rt901,rt902] [rt252,rt252,rt252,rt252,rt252,rt252,rt252,rt252,rt516,rt516,rt516,rt253,rt253,rt253,rt516,rt253,rt253,rt253,rt3,rt253,rt253,(109010160,2482690),(109010160,2482690),rt901,rt902],
quote90 11937 116672496486 5380624886 157895052 1673930 0 0 0 0 0 0 [rt3,rt0,rt7,rt0,rt1,rt134,rt1,rt68,rt3,rt5,rt5,rt5,rt0,rt3,rt0,rt0,rt3,rt3,rt0,rt396,rt397,rt1,rt3,rt212,rt195] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt12,rt5,rt7,rt33,rt33,rt33,rt5,rt33,rt33,rt33,rt12,rt33,rt398,rt426,rt426,rt212,rt195],
quote90 11937 118835590547 4635013647 172173387 1516164 0 0 0 0 0 0 [rt5,rt1,rt2,rt1,rt0,(217147235,1180945),rt2,(132701074,2013687),rt0,rt1,(179987744,1451402),rt0,rt1,rt1,rt3,rt3,rt0,rt2,rt1,(82159082,3335866),(43278396,6452821),(249322432,999136),(153995257,1718492),rt903,rt904] [rt254,rt254,rt254,rt254,rt254,rt254,rt254,rt254,rt3,rt704,rt3,rt255,rt255,rt255,rt704,rt255,rt255,rt255,rt3,rt255,rt255,(109203777,2478071),(109203777,2478071),rt903,rt904],
quote90 11937 116672496486 5480913983 157895052 1673930 0 0 0 0 0 0 [rt7,rt1,rt1,rt3,rt0,rt134,rt1,rt68,rt18,rt3,rt18,rt180,rt0,rt7,rt0,rt5,rt18,rt1,rt3,rt396,rt397,rt0,rt929,rt212,rt195] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt66,rt66,rt66,rt33,rt33,rt33,rt66,rt33,rt33,rt33,rt66,rt33,rt398,rt426,rt426,rt212,rt195],
quote90 11937 120999376373 4485854318 183111233 1425516 0 0 0 0 0 0 [rt3,rt0,rt7,rt1,rt0,rt5,rt3,(141569430,1880056),rt0,rt1,rt3,rt0,rt12,rt3,rt7,rt0,rt180,rt7,rt5,(85539491,3197912),(44988217,6202677),rt2,(155009532,1706902),rt905,(138317997,1929049)] [rt256,rt256,rt256,rt256,rt256,rt256,rt256,rt256,rt648,rt3,rt648,rt257,rt257,rt257,rt3,rt257,rt257,rt257,rt648,rt257,rt257,(109923037,2460911),(109923037,2460911),rt905,(138317997,1929049)],
quote90 11937 135333703000 978254713 238419233 1060745 0 0 0 0 0 0 [rt2,rt2,rt0,rt2,rt9,rt1,rt9,(182625670,1429540),rt3,rt3,rt0,rt1,rt2,rt9,rt0,rt3,rt0,rt5,rt0,(101189163,2683431),(53634045,5181360),rt2,(160138288,1648297),rt906,rt907] [rt258,rt258,rt258,rt258,rt258,rt258,rt258,rt258,rt400,rt400,rt400,rt317,rt317,rt317,rt400,rt317,rt317,rt317,rt400,rt317,(87952592,3105493),(113560029,2374139),(113560029,2374139),rt906,rt907],
quote90 11937 116672496486 5329051653 157895052 1673930 0 0 0 0 0 0 [rt0,rt3,rt0,rt5,rt1,rt134,rt3,rt68,rt5,rt1,rt12,rt1,rt5,rt0,rt0,rt7,rt0,rt0,rt1,rt396,rt397,rt1,rt929,rt212,rt195] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt66,rt66,rt66,rt33,rt33,rt33,rt66,rt33,rt33,rt33,rt66,rt33,rt398,rt426,rt426,rt212,rt195],
quote90 11937 118304879587 5245924779 168746847 1549929 0 0 0 0 0 0 [rt5,rt1,rt5,rt2,rt1,rt552,rt0,rt477,rt2,rt1,rt0,rt3,rt1,rt1,rt1,rt3,rt1,rt0,rt2,(80703000,3395289),(42742754,6535215),(248807993,1002043),(153677511,1722123),rt908,rt909] [rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt40,rt401,rt401,rt401,rt318,rt318,rt318,rt401,rt318,rt318,rt318,rt401,rt318,(70092345,3930355),(108978451,2483447),(108978451,2483447),rt908,rt909],
quote90 11937 122988577743 2292650114 192451227 1348110 0 0 0 0 0 0 [rt1,rt9,rt2,rt2,rt2,rt1,rt1,rt144,rt3,rt0,rt0,rt2,rt1,rt1,rt0,rt1,rt3,rt0,rt3,rt649,rt650,rt2,(155875637,1697005),rt342,rt343] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt123,rt123,rt123,rt64,rt64,rt64,rt123,rt64,rt64,rt64,rt123,rt64,rt651,rt658,rt658,rt342,rt343],
quote90 11937 122988577743 1011746781 192451227 1348110 0 0 0 0 0 0 [rt2,rt2,rt9,rt0,rt2,rt279,rt1,rt144,rt1,rt2,rt3,rt2,rt0,rt3,rt0,rt3,rt1,rt0,rt3,rt649,rt650,rt0,(155875637,1697005),rt342,rt343] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt123,rt123,rt123,rt64,rt64,rt64,rt123,rt64,rt64,rt64,rt123,rt64,rt651,rt658,rt658,rt342,rt343],
quote90 11937 122988577743 4873312536 192451227 1348110 0 0 0 0 0 0 [rt9,rt2,rt2,rt2,rt2,rt1,rt1,rt144,rt1,rt3,rt0,rt1,rt1,rt2,rt3,rt0,rt5,rt3,rt1,rt649,rt650,rt1,(155875637,1697005),rt342,rt343] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt123,rt123,rt123,rt64,rt64,rt64,rt123,rt64,rt64,rt64,rt123,rt64,rt651,rt658,rt658,rt342,rt343]]
private theorem success : checkAll pk2_28_28_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨27718230508348988,46189226219286312,41545222179089824,53773893204225744,36377894220752224,50098580359326488,48305576889390672,55783938342163520⟩,⟨27718229999024636,42791045795848392,37120584335128408,48729547944893888,33517111949294688,45994139640965872,42054602364798240,51067777869411168⟩,⟨18741885655691812,35354998587685328,33802105863202276,41130717902478880,31382967268419056,39146946143566096,37225091754473992,43585095085976232⟩,⟨18741883222092156,33635393236563540,33802103429602620,40372139836743576,29583918965725504,38343303791310864,37225089320874336,42926776518063184⟩,⟨16275564066343836,31740912830643248,32432989886217324,38827735988744072,27414047362199712,36669075255386768,36100869351662200,41451336109957464⟩,⟨16275563939428052,31740912703727464,29201504595326844,37410371230208128,26148310497118488,36109056671113760,33776913891453128,40144371018727632⟩,⟨13820184031556482,28862829551500592,29201502042734168,35882709640182392,25267885667428572,33840561647636216,33424956777619968,38722725290015552⟩,⟨13820183218112958,28862828738057068,27278836477893432,35005223815653640,24313909717662368,33425749826181388,31978114942276764,37853518170806208⟩,⟨8853180603795148,28218854598804224,25356168954717636,33934423259719368,20144865469336728,32314738687115568,29807199549000524,36509142313399488⟩,⟨8853179987529740,26036806208453284,25356168338452228,32967858778101648,20144864853071320,30943484750537052,29807198932735116,35753993216638428⟩,⟨8853179542251484,26036805763175028,25356167893173972,32967858332823392,20144864407793064,30943484305258796,29807198487456860,35753992771360172⟩,⟨8593095489310621,23909306516116336,25138013190485148,32025455896779592,20144861740467764,29606509650628216,29807195820131560,35017720335551608⟩,⟨8593093522943629,23909304549749344,22380524940589068,29326395546759072,19289173385126168,29184492637260340,27765969292346660,33860806399124888⟩,⟨5731592504,16697612120470668,16865551960507896,22944983497577312,15010741027230158,22135303280152092,21371371094064440,26501513022548852⟩,⟨5564016604,6452259335878023,7292645293484401,13744899065345818,8655272174007351,15174579542142436,15947911903475146,22467219271610228⟩]
private theorem credit : claim92 pk2_28_28_12_0 mn introIndices startCap (flat92 56979984695219728) qs92 = true := by decide +kernel
private theorem amount : price pk2_28_28_12_0 lg 56979984695219728 ≤ 94929218749198077 := by decide +kernel
theorem cert : Cert pk2_28_28_12_0 vx1 94929218749198077 := approve _ lg mn tickets _ success 56979984695219728 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_28_28_12_0 94929218749198077 ≤ 99153371585799292 := by decide +kernel
end pk2_28_28_12_0_v
namespace pk2_28_28_24_0_v
private def lg : Ledger := ⟨vx1,vx6,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![753975032177,18860854284,8632135627,0],
![0,0,6855830696,0],
vx0,
![0,97588173137,0,1252933243],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,212953005367,6336373607,135000519],
![7201496633964,363054607978,118393718876,2073497912],
![0,8246367469,3923060967,0],
![33804119729130,738255906847,43696972744,0],
vx9] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx70
  | some i => match i.val with
    | 1 => ![339162325144,51041108255,8669967031,546763208]
    | 3 => ![738601132802,59411246451,13243075954,259539130]
    | 4 => ![914551630373,70570931743,17519895973,193422830]
    | 5 => ![1706379840978,131726208490,19536080265,714399217]
    | 7 => vx45
    | 9 => ![1811201466978,132967047845,24377708463,672076890]
    | 10 => vx45
    | 12 => ![1791446454649,132825838805,23662600601,679915474]
    | 13 => vx45
    | 15 => ![1904720345299,133636699940,24762888245,637259104]
    | 16 => ![2601166650349,147772900382,29780347421,458260324]
    | 17 => vx45
    | 18 => ![1775597232511,132414995728,22778739056,686204150]
    | 23 => vx70
    | 24 => vx70
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt1,(182747759,1428528),rt3,rt0,rt3,rt546,rt572,rt547,rt1,rt1,(138238780,1930243),rt0,rt0,rt0,rt0,rt1,rt0,rt0,(237330306,1066899),(63101908,4384015),(33239771,8441152),rt850,rt851,rt163,rt127] [rt44,rt44,rt44,rt44,rt44,rt44,rt44,rt44,rt714,rt714,rt714,rt527,rt527,rt527,rt714,rt527,rt527,rt527,rt714,rt527,rt527,rt510,rt510,rt163,rt127],
quote90 11937 59410463919 8080643165 246693760 1013989 200652611 1280141 152603536 1734395 117195308 2296802 [rt3,rt1,rt0,rt665,rt0,rt548,rt3,rt549,rt9,rt3,(161811506,1629177),rt3,rt1,rt1,rt5,rt1,rt0,rt1,rt0,(73862164,3724438),(40854511,6842634),(171089400,1525148),(105674230,2562280),rt578,rt579] [rt45,rt45,rt45,rt45,rt45,rt45,rt45,rt45,rt715,rt715,rt715,rt564,rt564,rt564,rt715,rt564,rt564,rt564,rt715,rt564,(66995881,4121424),(98372082,2765145),(98372082,2765145),rt578,rt579],
quote90 11937 70570144689 7704201388 265452915 939542 265452915 939542 188956942 1377069 154589520 1711702 [rt2,rt2,rt2,rt1,rt1,rt1,rt1,(124569660,2155126),rt9,rt0,(183856971,1419336),rt1,rt0,rt3,rt0,rt1,rt1,rt5,rt3,(83925270,3263788),(44208760,6313081),(174310874,1498449),(107663990,2514808),(128976901,2070453),(135359102,1973635)] [rt528,rt528,rt528,rt528,rt528,rt528,rt528,rt528,rt716,rt716,rt716,rt529,rt529,rt529,rt716,rt529,rt529,rt529,rt716,rt529,rt529,(100224348,2711417),(100224348,2711417),(128976901,2070453),(135359102,1973635)],
quote90 11937 131725413271 4485184059 165559930 1586345 0 0 0 0 0 0 [rt12,rt0,rt3,rt5,rt0,rt3,rt0,rt78,rt7,rt1,rt0,rt0,rt7,rt3,rt0,rt12,rt5,rt5,rt3,rt717,rt718,rt930,rt719,rt5,rt129] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt178,rt178,rt178,rt81,rt81,rt81,rt178,rt81,rt81,rt81,rt178,rt81,rt720,rt427,rt427,rt5,rt129],
quote90 11937 131725413271 4771327800 165559930 1586345 0 0 0 0 0 0 [rt5,rt2,rt3,rt1,rt2,rt165,rt667,rt78,rt0,rt0,(180536285,1446856),rt2,rt0,rt1,rt1,rt0,rt3,rt0,rt3,rt717,rt718,rt930,rt719,rt128,rt129] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt178,rt178,rt178,rt81,rt81,rt81,rt178,rt81,rt81,rt81,rt178,rt81,rt720,rt427,rt427,rt128,rt129],
quote90 11937 132966264395 4309522078 206590679 1240596 0 0 0 0 0 0 [rt3,rt1,rt0,rt1,rt2,(246239418,1016557),rt2,(150479630,1758664),rt0,rt9,rt0,rt0,rt3,rt0,rt1,rt5,rt2,rt0,rt2,(93801541,2902786),(48901486,5695764),(178817843,1461098),(110447742,2448392),(129709721,2058761),(135860450,1966080)] [rt530,rt530,rt530,rt530,rt530,rt530,rt530,rt530,rt721,rt721,rt721,rt531,rt531,rt531,rt721,rt531,rt531,rt531,rt721,rt531,rt531,(102815742,2636250),(102815742,2636250),(129709721,2058761),(135860450,1966080)],
quote90 11937 131725413271 4890857965 165559930 1586345 0 0 0 0 0 0 [rt3,rt3,rt5,rt3,rt0,rt165,rt0,rt78,rt3,rt180,(180536285,1446856),rt3,rt3,rt3,rt0,rt3,rt3,rt1,rt1,rt717,rt718,rt930,rt719,rt128,rt129] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt178,rt7,rt18,rt81,rt81,rt81,rt12,rt81,rt81,rt81,rt7,rt81,rt720,rt427,rt427,rt128,rt129],
quote90 11937 132825033955 4103361352 200530441 1281153 0 0 0 0 0 0 [rt0,rt2,rt1,rt2,rt0,(239016104,1057373),rt2,(146065383,1812309),rt0,rt0,(201807008,1270573),rt0,rt9,rt1,rt5,rt3,rt5,rt2,rt5,(92118934,2961100),(48524884,5740500),(178456149,1464095),(110224340,2453722),(129650911,2059647),(135820215,1966686)] [rt532,rt532,rt532,rt532,rt532,rt532,rt532,rt532,rt722,rt722,rt722,rt533,rt533,rt533,rt722,rt533,rt533,rt533,rt722,rt533,rt533,(102607776,2642282),(102607776,2642282),(129650911,2059647),(135820215,1966686)],
quote90 11937 131725413271 5003588829 165559930 1586345 0 0 0 0 0 0 [rt1,rt3,rt3,rt0,rt0,rt3,rt3,rt78,rt3,rt3,rt3,rt18,rt0,rt5,rt5,rt7,rt3,rt0,rt3,rt717,rt718,rt930,rt719,rt128,rt129] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt178,rt178,rt178,rt81,rt81,rt81,rt178,rt81,rt81,rt81,rt178,rt81,rt720,rt427,rt427,rt128,rt129],
quote90 11937 133635900343 3998888042 209854913 1222151 0 0 0 0 0 0 [rt5,rt3,rt18,rt3,rt1,rt0,rt0,(152857282,1731496),rt3,rt3,rt0,rt1,rt7,rt0,rt18,rt1,rt18,rt7,rt7,(94707846,2871431),(50684291,5489858),(180530078,1446907),(111505313,2423161),(129988126,2054566),(136050916,1963210)] [rt534,rt534,rt534,rt534,rt534,rt534,rt534,rt534,rt723,rt723,rt723,rt565,rt565,rt565,rt723,rt565,rt565,rt565,rt723,rt565,(83115393,3296839),(103800233,2607693),(103800233,2607693),(129988126,2054566),(136050916,1963210)],
quote90 11039 147772055442 237939421 250671290 991514 0 0 0 0 0 0 [rt9,rt2,rt0,rt2,rt2,rt2,rt9,rt766,rt2,rt3,rt0,rt0,rt3,rt0,rt1,rt2,rt1,rt3,rt0,(106513632,2542253),(63961065,4323492),(193281304,1341231),(119381171,2254807),(132061438,2023325),(137469340,1941837)] [rt97,rt97,rt97,rt97,rt97,rt97,rt97,rt97,(169966649,1535990),(169966649,1535990),rt3,rt566,rt566,rt566,rt3,rt566,rt566,rt566,(169966649,1535990),rt566,(104887509,2581049),(108625118,2491877),(111131866,2432070),(132061438,2023325),(137469340,1941837)],
quote90 11937 131725413271 4832886607 165559930 1586345 0 0 0 0 0 0 [rt3,rt0,rt5,rt3,rt3,rt165,rt5,rt78,rt7,rt0,rt5,rt3,rt1,rt0,rt0,rt7,rt0,rt1,rt0,rt717,rt718,rt0,rt719,rt128,rt129] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt178,rt178,rt178,rt81,rt81,rt81,rt178,rt81,rt81,rt81,rt178,rt81,rt720,rt427,rt427,rt128,rt129],
quote90 11937 132414209251 4777497389 193040091 1343230 0 0 0 0 0 0 [rt3,rt2,rt3,rt1,rt2,rt0,rt1,(140609448,1894521),rt2,rt2,(197251021,1308331),rt1,rt2,rt1,rt0,rt0,rt1,rt3,rt5,(90039260,3033176),(48222742,5776391),(178165967,1466500),(110045108,2457999),(129603728,2060358),(135787936,1967173)] [rt535,rt535,rt535,rt535,rt535,rt535,rt535,rt535,rt724,rt724,rt724,rt567,rt567,rt567,rt724,rt567,rt567,rt567,rt724,rt567,(79078786,3470392),(102440929,2647122),(102440929,2647122),(129603728,2060358),(135787936,1967173)],
quote90 11937 135225714690 1618176933 201793583 1270685 0 0 0 0 0 0 [rt1,rt1,rt9,rt2,rt1,rt214,rt2,rt166,rt1,rt0,rt0,rt3,rt0,rt3,rt0,rt1,rt3,rt0,rt3,(92469642,2948946),(54022516,5143312),(183736162,1420337),(113485567,2375916),rt201,rt202] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt326,rt326,rt326,rt179,rt179,rt179,rt326,rt179,rt179,rt179,rt326,rt179,(88589631,3083416),(104811255,2582869),(105643651,2563009),rt201,rt202],
quote90 10181 135225714690 221058815 201793583 1270685 0 0 0 0 0 0 [rt2,rt9,rt2,rt1,rt2,rt214,rt0,rt166,rt2,rt0,rt0,rt0,rt0,rt1,rt3,rt2,rt1,rt0,rt0,(92469642,2948946),(54022516,5143312),(183736162,1420337),(113485567,2375916),rt201,rt202] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt326,rt326,rt326,rt179,rt179,rt179,rt326,rt179,rt179,rt179,rt326,rt179,(88589631,3083416),(104811255,2582869),(105643651,2563009),rt201,rt202],
quote90 11937 135225714690 4446228486 201793583 1270685 0 0 0 0 0 0 [rt2,rt9,rt1,rt1,rt1,rt214,(297645594,826355),rt166,rt2,rt5,(202575311,1264206),rt0,rt3,rt0,rt0,rt2,rt3,rt0,rt0,(92469642,2948946),(54022516,5143312),(183736162,1420337),(113485567,2375916),rt201,rt202] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt326,rt326,rt326,rt179,rt179,rt179,rt5,rt179,rt179,rt179,rt326,rt179,(88589631,3083416),(104811255,2582869),(105643651,2563009),rt201,rt202]]
private theorem success : checkAll pk2_28_28_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨32929292330473132,51400288041410464,46756284001213968,58984955026349888,41588956042876368,55309642181450632,53516638711514816,60995000164287664⟩,⟨32929292098808428,48002107895632184,42331646434912200,53940610044677688,38728174049078448,51205201740749664,47265664464582032,56278839969194960⟩,⟨28826633768960620,37938769552434736,39013168282664056,46341780321940648,35600934201439224,44284961444947952,42436154173935752,48796157505438000⟩,⟨20200552769467296,36995580202750552,38913964547059368,45583201324726032,32515027564992716,43386085084488256,42436150808856784,48137838006045640⟩,⟨17412563826001626,34859222223557772,37212741098456872,43837074537993888,30000022763952664,41274281359882040,41093258438334392,46606147856867328⟩,⟨17412562925535010,34859221323091156,33252704743499208,42041503174640048,28569628802355248,40545296466651304,38235757487140040,45142242920371432⟩,⟨14912287163076602,31612417409164328,33252700486516688,40405915353117872,27711388708694248,37800927402034456,37852441480646688,43591486733778816⟩,⟨14912286646630602,31612416892718328,30960148304640680,39306727593677680,26644796396780112,37285217719515944,36116087612451136,42570921408599176⟩,⟨9454396473979240,30436122020139628,28667591680716128,37997288698823152,22046454965930352,35851545126275276,33592494018908784,40994365746393840⟩,⟨9454395816877360,28071983273329536,28667591023614248,36946054574892312,22046454308828472,34296041352514808,33592493361806904,40160351373519000⟩,⟨9454395674590600,28071983131042776,28667590881327488,36946054432605552,22046454166541712,34296041210228048,33592493219520144,40160351231232240⟩,⟨8797439321760497,25766944324950124,28667586712700344,35921097633820172,22044661105974556,32779421502858784,33592489050893000,39347183689726456⟩,⟨8797438318159789,25766943321349416,25355894477276324,32514641355514308,21063384414654292,32259977745338920,31200297791346904,37954495069086816⟩,⟨8797437904067737,18819283250154364,11849193583553152,25277936131782724,16157005561964436,24133232206706900,23780323855761752,29421490144580644⟩,⟨11092473424,6706014582873540,8412602088803933,15118605579204048,9549361800788512,16322418900872084,17961952797119022,24735009897202592⟩]
private theorem credit : claim92 pk2_28_28_24_0 mn introIndices startCap (flat92 62191049321846480) qs92 = true := by decide +kernel
private theorem amount : price pk2_28_28_24_0 lg 62191049321846480 ≤ 102038109347089719 := by decide +kernel
theorem cert : Cert pk2_28_28_24_0 vx1 102038109347089719 := approve _ lg mn tickets _ success 62191049321846480 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_28_28_24_0 102038109347089719 ≤ 106262262183690934 := by decide +kernel
end pk2_28_28_24_0_v
namespace pk2_28_8_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1523900824038,139826850952,20468072689,0],
vx0,
vx0,
![0,0,0,943914744],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,27067211276,150004677718,1870492783],
![14485249214657,701678891798,0,0],
![0,570385961054,37441147594,0],
![29925221619630,0,0,0],
vx35] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2706974110945,147432674022,25872311401,531600894]
  | some i => match i.val with
    | 1 => ![339162338038,51041126941,8669967149,546762889]
    | 3 => ![767009209252,58285707578,12759173074,270022592]
    | 4 => ![1439923268122,52578385776,19735360649,354778694]
    | 5 => vx4
    | 7 => vx4
    | 9 => ![2200961660305,144683740463,23705125274,661684732]
    | 10 => vx4
    | 12 => ![2171285179213,144480360298,22729980709,671514828]
    | 13 => vx4
    | 15 => ![2342662260484,145654827270,25263679790,620333964]
    | 16 => ![3153358555645,154765865646,30138695353,452860732]
    | 17 => vx4
    | 18 => ![2198087592355,144568671256,22880653749,662636870]
    | 23 => ![2706974110945,147432674022,25872311401,531600894]
    | 24 => ![2701267335955,147375235750,25817769004,532901796]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt3,rt0,rt0,rt3,rt453,rt430,rt570,rt431,rt1,(326848076,723681),(166793592,1572248),rt2,rt1,rt0,rt2,rt1,rt0,rt1,rt3,(76136340,3610056),(52766464,5266335),rt1,rt837,rt184,rt142] [rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt410,rt410,rt410,rt268,rt268,rt268,rt410,rt268,rt268,rt268,rt410,rt268,rt268,rt498,rt498,rt184,rt142],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt5,rt2,rt0,rt440,rt0,rt433,rt0,rt434,rt3,rt1,rt3,rt3,rt0,rt0,rt0,rt2,rt0,rt0,rt3,(85758001,3188994),(60922762,4544774),rt2,(199948134,1285979),rt458,rt459] [rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt411,rt411,rt411,rt319,rt319,rt319,rt411,rt319,rt319,rt319,rt411,rt319,(75934144,3619653),(118521340,2271327),(118521340,2271327),rt458,rt459],
quote90 11937 52577601679 8092652564 209487095 1224230 209487095 1224230 164951584 1593296 86967603 3139630 [rt2,rt9,rt2,rt1,rt1,(231871503,1097744),rt2,(141699238,1878100),rt0,rt1,(223831703,1143174),rt0,rt0,rt0,rt0,rt1,rt0,rt1,rt1,(102172560,2654906),(73750924,3730514),rt2,(207557873,1235131),(143726442,1847553),(144074200,1842313)] [rt536,rt536,rt536,rt536,rt536,rt536,rt536,rt536,rt725,rt725,rt725,rt568,rt568,rt568,rt725,rt568,rt568,rt568,rt725,rt568,(91923168,2967885),(123032093,2184666),(123032093,2184666),(143726442,1847553),(144074200,1842313)],
quote90 11937 144072471852 4046731102 165559964 1586345 0 0 0 0 0 0 [rt7,rt0,rt1,rt0,rt3,rt0,rt3,rt42,rt5,rt0,rt3,rt0,rt18,rt0,rt12,rt12,rt3,rt7,rt3,rt412,rt413,rt0,rt931,rt76,rt77] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt3,rt126,rt126,rt34,rt34,rt34,rt3,rt34,rt34,rt34,rt3,rt34,rt414,rt428,rt428,rt76,rt77],
quote90 11937 144072471852 4358778813 165559964 1586345 0 0 0 0 0 0 [rt3,rt1,rt3,rt2,rt1,rt65,rt1,rt42,rt0,rt5,rt5,rt2,rt1,rt1,rt5,rt0,rt0,rt3,rt1,rt412,rt413,rt2,rt931,rt76,rt77] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt126,rt126,rt126,rt34,rt34,rt34,rt126,rt34,rt34,rt34,rt126,rt34,rt414,rt428,rt428,rt76,rt77],
quote90 11937 144682931812 3882251614 200890821 1278166 0 0 0 0 0 0 [rt5,rt1,rt5,rt1,(324727699,731136),(239445647,1054946),(296314019,831037),(146327881,1808354),rt3,rt9,rt3,rt2,rt1,rt2,rt1,rt3,rt0,rt0,rt1,rt12,(71009273,3880270),rt2,rt1,(143298303,1854004),(143781296,1846727)] [rt537,rt537,rt537,rt537,rt537,rt537,rt537,rt537,rt726,rt726,rt726,rt538,rt538,rt538,rt726,rt538,rt538,rt538,rt726,rt538,rt538,(122068049,2203187),(122068049,2203187),(143298303,1854004),(143781296,1846727)],
quote90 11937 144072471852 4489129784 165559964 1586345 0 0 0 0 0 0 [rt7,rt1,rt12,rt5,rt1,rt65,rt1,rt42,rt0,rt12,rt0,rt5,rt3,rt2,rt0,rt0,rt0,rt3,rt3,rt412,rt413,rt1,rt931,rt76,rt77] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt5,rt126,rt3,rt34,rt34,rt34,rt126,rt34,rt34,rt34,rt126,rt34,rt414,rt428,rt428,rt76,rt77],
quote90 11937 144479554386 3660445050 192626884 1346654 0 0 0 0 0 0 [rt1,rt2,rt2,rt2,rt1,(229595702,1110604),rt1,(140308470,1899056),rt0,rt1,(222670340,1149736),rt0,rt2,rt3,rt3,rt0,rt1,rt2,rt1,(101642432,2670283),(70443532,3911172),rt2,(205595910,1246217),(143209956,1855336),(143720855,1847637)] [rt269,rt269,rt269,rt269,rt269,rt269,rt269,rt269,rt415,rt415,rt415,rt270,rt270,rt270,rt415,rt270,rt270,rt270,rt415,rt270,rt270,(121869118,2207009),(121869118,2207009),(143209956,1855336),(143720855,1847637)],
quote90 11937 144072471852 4612065928 165559964 1586345 0 0 0 0 0 0 [rt0,rt5,rt3,rt1,rt0,rt65,rt0,rt42,rt12,rt0,rt18,rt7,rt1,rt7,rt1,rt5,rt7,rt5,rt5,rt412,rt413,rt1,rt3,rt76,rt77] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt5,rt5,rt7,rt34,rt34,rt34,rt18,rt34,rt34,rt34,rt5,rt34,rt414,rt428,rt428,rt76,rt77],
quote90 11937 145654025786 3535752626 214098910 1198170 0 0 0 0 0 0 [rt5,rt0,rt5,rt5,rt0,rt5,rt1,rt560,rt3,rt0,rt3,rt0,rt7,rt0,rt12,rt3,rt5,rt5,rt5,(107604077,2516237),(73710592,3732717),rt2,rt1,rt640,rt641] [rt41,rt41,rt41,rt41,rt41,rt41,rt41,rt41,rt709,rt709,rt5,rt271,rt271,rt271,rt3,rt271,rt271,rt271,rt709,rt271,rt271,(123017911,2184938),(123017911,2184938),rt640,rt641],
quote90 2091 154764967266 8542533 250671290 991514 0 0 0 0 0 0 [rt9,rt2,rt1,rt1,rt2,rt1,rt2,rt330,rt0,rt5,rt2,rt0,rt5,rt2,rt1,rt2,rt0,rt0,rt0,(119074701,2260695),(89165382,3063462),rt0,rt1,rt462,rt463] [rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt416,rt416,rt416,rt320,rt320,rt320,rt416,rt320,rt320,rt320,rt416,rt320,(111135752,2431978),(128186131,2085646),(128452262,2080533),rt462,rt463],
quote90 11937 144072471852 4425910406 165559964 1586345 0 0 0 0 0 0 [rt0,rt0,rt1,rt0,rt1,rt0,rt0,rt42,rt5,rt3,rt7,rt0,rt3,rt1,rt1,rt7,rt0,rt5,rt0,rt412,rt413,rt0,rt931,rt76,rt77] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt3,rt3,rt126,rt34,rt34,rt34,rt126,rt34,rt34,rt34,rt3,rt34,rt414,rt428,rt428,rt76,rt77],
quote90 11937 144567882405 4373997468 193903774 1336072 0 0 0 0 0 0 [rt0,rt2,rt0,rt2,rt1,rt1,rt0,(141238551,1885041),rt2,rt2,rt0,rt2,rt0,rt1,rt2,rt1,rt1,rt1,rt0,(101996957,2660000),(70954481,3883263),rt1,(205899007,1244505),(143289747,1854133),(143775442,1846815)] [rt272,rt272,rt272,rt272,rt272,rt272,rt272,rt272,rt417,rt417,rt417,rt321,rt321,rt321,rt417,rt321,rt321,rt321,rt417,rt321,(88437681,3088682),(122048782,2203557),(122048782,2203557),(143289747,1854133),(143775442,1846815)],
quote90 11937 147431854901 945412196 219256805 1169025 0 0 0 0 0 0 [rt1,rt2,rt9,rt0,rt2,rt2,rt2,rt139,rt3,rt3,rt0,rt3,rt3,rt0,rt0,rt1,rt1,rt0,rt0,rt912,rt913,rt1,(211653819,1211986),rt217,rt218] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt196,rt196,rt196,rt133,rt133,rt133,rt196,rt133,rt133,rt133,rt196,rt133,rt914,rt932,rt932,rt217,rt218],
quote90 0 147374452577 0 218794581 1171637 0 0 0 0 0 0 [rt9,rt2,rt0,rt9,rt2,rt1,rt2,rt331,rt2,rt0,rt3,rt0,rt0,rt0,rt1,rt2,rt3,rt0,rt0,(108907816,2485132),(80546897,3401659),(310095520,782582),rt1,rt464,rt465] [rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt418,rt418,rt418,rt322,rt322,rt322,rt418,rt322,rt322,rt322,rt418,rt322,(100393672,2706506),(125421753,2138755),(125421753,2138755),rt464,rt465],
quote90 11937 147431854901 4020226241 219256805 1169025 0 0 0 0 0 0 [rt9,rt2,rt1,rt2,rt1,rt2,rt705,rt139,rt0,rt5,(238867922,1058210),rt3,rt0,rt3,rt0,rt1,rt3,rt0,rt3,rt912,rt913,rt1,(211653819,1211986),rt217,rt218] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt196,rt196,rt196,rt133,rt133,rt133,rt196,rt133,rt133,rt133,rt196,rt133,rt914,rt932,rt932,rt217,rt218]]
private theorem success : checkAll pk2_28_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨39126044396831600,57597040107768928,52953036067572440,65181707092708360,47785708109234832,61506394247809096,59713390777873280,67191752230646136⟩,⟨39126043417429136,54198859214252896,48528397753532904,60137361363298392,44924925367699160,57401953059370368,53462415783202744,62475591287815656⟩,⟨23319431114705108,43031869275177336,45209918718516336,52538530757792952,40525153063264576,49580174339912488,48632904609788056,54992907941290296⟩,⟨23319426879257604,40991454773996744,44994901166190632,51779950890209800,36841660376313984,48642895972320728,48632900374340552,54334587571529408⟩,⟨20267591340637008,38743540654548568,43024398999084696,49810210457931728,34043563268513240,46284795092724664,47098050066721888,52693690954076784⟩,⟨20267591233215600,38515798862169864,38473037359973752,47596876389833680,32478111805651348,45427834253692328,43803730413330904,50978384937504128⟩,⟨17544748539386316,35119827493504656,38473032881898680,45898937742524592,31538836514311828,42410359514135536,43393672623459128,49355167738177608⟩,⟨17544748345809708,35119827299928048,35856997145508028,44551548767820488,30372662322824760,41802814985506360,41407249518678176,48159106704197800⟩,⟨11666307110996142,33222262010555688,33240956516606336,42984580280572312,25324988741283164,40114710672875024,38590786477474192,46341538891259944⟩,⟨11666306276700534,30793421187577320,33240955682310728,41886706346111520,25324987906987556,38448262296991600,38590785643178584,45468213841326504⟩,⟨11666306070463126,30793420981339912,33240955476073320,41886706139874112,25324987700750148,38448262090754192,38590785436941176,45468213635089096⟩,⟨10658627003494334,28425297454968464,33240950938667568,40816275329807312,25291546601692428,36823471200300320,38590780899535424,44616717987436456⟩,⟨10658625263458990,28425295714933120,29477228542770020,35216299497689304,24207624891420188,36201382516166320,35863350364149240,42979565399749072⟩,⟨10658624854065842,21151259939537880,12266741219577238,28180468172475716,18788024630842560,27235040605974024,27500550588059664,33205777101465300⟩,⟨4169819084,7011265622854415,9674636881637150,16685898334672480,11172586491837872,18256704373550324,20847219203655940,27931337085368392⟩]
private theorem credit : claim92 pk2_28_8_0_0 mn introIndices startCap (flat92 68387804144652736) qs92 = true := by decide +kernel
private theorem amount : price pk2_28_8_0_0 lg 68387804144652736 ≤ 114153718732978716 := by decide +kernel
theorem cert : Cert pk2_28_8_0_0 vx1 114153718732978716 := approve _ lg mn tickets _ success 68387804144652736 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_28_8_0_0 114153718732978716 ≤ 118377871569579931 := by decide +kernel
end pk2_28_8_0_0_v
namespace pk2_28_8_8_0_v
private def lg : Ledger := ⟨vx1,vx68,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![679720457806,13425196678,17669385556,0],
![0,3056540799,0,0],
vx0,
![0,87815757820,0,1073790541],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,169979526249,11147648797,1854486703],
![14764453557401,584564212208,154327921832,0],
![0,0,11163784404,0],
![27564707872140,580117681328,0,0],
vx7] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2706973990433,147432658804,25872311360,531600714]
  | some i => match i.val with
    | 1 => ![339162330499,51041128461,8669967115,546763225]
    | 3 => ![767009209252,58285707578,12759173040,270022592]
    | 4 => ![1441854788907,51596681600,19931799226,385046874]
    | 5 => vx33
    | 7 => vx33
    | 9 => ![2194047133173,147487337061,24474625742,663975242]
    | 10 => vx33
    | 12 => ![2136767919226,148755285992,25650400082,682948394]
    | 13 => vx33
    | 15 => ![2342662247432,148253501148,25263679832,620333964]
    | 16 => ![3153358730432,155026044898,30138694911,452860732]
    | 17 => vx33
    | 18 => ![2203648593174,145750196075,22539082826,660794744]
    | 23 => ![2706973990433,149043248444,25872311380,531600714]
    | 24 => ![2701267292158,148972475667,25817768932,532901796]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [(236835562,1069694),rt0,rt0,rt3,(162216129,1624554),(119613884,2250336),(148022212,1786745),(73097359,3766214),rt0,rt1,(152119376,1739927),rt0,rt5,rt5,rt0,rt1,(194152371,1334012),rt3,rt1,(69437992,3969324),(36577389,7658193),rt2,(188663738,1379499),rt208,rt209] [rt157,rt157,rt157,rt157,rt157,rt157,rt157,rt157,rt289,rt289,rt289,rt158,rt158,rt158,rt289,rt158,rt158,rt158,rt289,rt158,rt158,rt637,rt637,rt208,rt209],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt5,rt1,rt1,(241378531,1044024),rt5,(160918995,1639376),rt3,(98339371,2766094),rt3,rt3,rt0,rt3,rt0,rt1,rt1,rt2,rt3,rt3,rt1,(79059653,3471301),(44733687,6238729),rt1,(193502101,1339401),rt917,rt918] [rt159,rt159,rt159,rt159,rt159,rt159,rt159,rt159,rt290,rt290,rt290,rt172,rt172,rt172,rt290,rt172,rt172,rt172,rt290,rt172,(73357205,3752020),(114700387,2346932),(114700387,2346932),rt917,rt918],
quote90 11937 51595897299 8113847135 204849302 1250436 204849302 1250436 160421219 1645064 80404011 3407490 [rt2,rt1,rt2,rt2,rt0,(233369764,1089278),(288795113,857473),(142614841,1864303),rt0,rt0,(210170057,1220371),rt5,rt1,rt5,rt3,rt0,rt1,rt0,rt3,(95936420,2835795),(57598673,4814859),rt2,(201133685,1276154),(135008059,1978924),(139021774,1918444)] [rt539,rt539,rt539,rt539,rt539,rt539,rt539,rt539,rt727,rt727,rt727,rt569,rt569,rt569,rt727,rt569,rt569,rt569,rt727,rt569,(94454045,2880172),(119224088,2257825),(119224088,2257825),(135008059,1978924),(139021774,1918444)],
quote90 11937 144072471852 4046731102 165559964 1586345 0 0 0 0 0 0 [rt5,rt3,rt0,rt0,rt3,rt65,rt1,rt42,rt5,rt5,rt0,rt0,rt3,rt0,rt3,rt12,rt3,rt5,rt3,rt291,rt292,rt2,rt933,rt197,rt198] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt35,rt35,rt35,rt20,rt20,rt20,rt35,rt20,rt20,rt20,rt35,rt20,rt293,rt429,rt429,rt197,rt198],
quote90 11937 144072471852 4358778813 165559964 1586345 0 0 0 0 0 0 [rt0,rt2,rt0,rt2,rt2,rt65,rt329,rt42,rt0,rt1,rt0,rt1,rt1,rt1,rt1,rt0,rt0,rt0,rt1,rt291,rt292,(320191129,747086),rt933,rt197,rt198] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt35,rt35,rt35,rt20,rt20,rt20,rt35,rt20,rt20,rt20,rt35,rt20,rt293,rt429,rt429,rt197,rt198],
quote90 11937 147486542085 3780012657 207412012 1235955 0 0 0 0 0 0 [rt3,rt1,rt5,rt1,rt1,(247218380,1011025),rt2,(151077885,1751828),rt1,rt2,rt0,rt2,rt3,rt1,rt9,rt0,rt2,rt1,rt1,(99162333,2742222),(54784341,5068696),rt1,(199464207,1289990),(134568571,1985547),(138721105,1922975)] [rt274,rt274,rt274,rt274,rt274,rt274,rt274,rt274,rt423,rt423,rt423,rt324,rt324,rt324,rt423,rt324,rt324,rt324,rt423,rt324,(89838921,3040119),(118234487,2276838),(118234487,2276838),(134568571,1985547),(138721105,1922975)],
quote90 11937 144072471852 4489129784 165559964 1586345 0 0 0 0 0 0 [rt7,rt0,rt12,rt0,rt0,rt65,rt1,rt42,rt3,rt5,rt0,rt5,rt5,rt1,rt5,rt0,rt3,rt3,rt3,rt291,rt292,rt3,rt3,rt197,rt198] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt35,rt35,rt35,rt20,rt20,rt20,rt35,rt20,rt20,rt20,rt35,rt20,rt293,rt429,rt429,rt197,rt198],
quote90 11937 148754497309 3497980887 217376200 1179651 0 0 0 0 0 0 [rt0,rt1,rt2,rt1,rt0,rt1,rt2,(158335750,1668894),rt3,rt0,rt1,rt3,rt2,rt3,rt1,rt1,rt3,rt9,rt3,(101928861,2661975),(53692396,5175645),rt2,(198816459,1295358),rt920,rt921] [rt160,rt160,rt160,rt160,rt160,rt160,rt160,rt160,rt294,rt294,rt294,rt161,rt161,rt161,rt294,rt161,rt161,rt161,rt294,rt161,rt161,(117850528,2284214),(117850528,2284214),rt920,rt921],
quote90 11937 144072471852 4612065928 165559964 1586345 0 0 0 0 0 0 [rt1,rt3,rt0,rt2,rt3,rt0,rt0,rt42,rt0,rt5,rt5,rt7,rt3,rt7,rt1,rt18,rt5,rt0,rt5,rt291,rt292,rt1,rt933,rt197,rt198] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt7,rt12,rt35,rt20,rt20,rt20,rt35,rt20,rt20,rt20,rt7,rt20,rt293,rt429,rt429,rt197,rt198],
quote90 11937 148252713015 3435608548 170456489 1530393 0 0 0 0 0 0 [rt5,rt0,rt5,rt2,rt1,rt3,rt1,rt560,rt1,rt0,rt3,rt0,rt7,rt1,rt7,rt0,rt3,rt5,rt5,(101018931,2688369),(57617478,4813199),rt1,(201144841,1276061),rt922,rt923] [rt41,rt41,rt41,rt41,rt41,rt41,rt41,rt41,rt295,rt295,rt295,rt173,rt173,rt173,rt295,rt173,rt173,rt173,rt295,rt173,(94484884,2879103),(119230701,2257698),(119230701,2257698),rt922,rt923],
quote90 1758 155025191008 6040582 250671290 991514 0 0 0 0 0 0 [rt2,rt9,rt3,rt2,rt2,(304431199,802497),rt2,rt330,rt1,rt0,(246433367,1015461),rt1,rt0,rt1,rt5,rt1,rt0,rt0,rt0,(112489554,2399679),(73072268,3767584),rt2,(210312711,1219565),rt924,rt925] [rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt296,rt296,rt296,rt174,rt174,rt174,rt296,rt174,rt174,rt174,rt296,rt174,(119828652,2246210),(124665051,2153293),(124665051,2153293),rt924,rt925],
quote90 11937 144072471852 4425910406 165559964 1586345 0 0 0 0 0 0 [rt2,rt0,rt0,rt3,rt3,rt65,rt0,rt42,rt5,rt0,rt12,rt3,rt3,rt3,rt0,rt7,rt1,rt5,rt0,rt291,rt292,rt0,rt933,rt197,rt198] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt35,rt35,rt35,rt20,rt20,rt20,rt35,rt20,rt20,rt20,rt35,rt20,rt293,rt429,rt429,rt197,rt198],
quote90 11937 145749390969 4334771581 191009106 1360062 0 0 0 0 0 0 [rt3,rt2,rt0,rt2,rt1,rt1,rt2,(139130089,1916812),rt0,rt2,rt3,rt2,rt3,rt2,rt2,rt2,rt7,rt1,rt0,(94608114,2874832),(54967382,5050768),rt2,(199572788,1289090),(134597154,1985116),(138740660,1922680)] [rt275,rt275,rt275,rt275,rt275,rt275,rt275,rt275,rt424,rt424,rt424,rt325,rt325,rt325,rt424,rt325,rt325,rt325,rt424,rt325,(90139084,3029716),(118298850,2275601),(118298850,2275601),(134597154,1985116),(138740660,1922680)],
quote90 11937 149042435919 856641946 219256805 1169025 0 0 0 0 0 0 [rt2,rt2,rt1,rt2,rt9,rt2,rt705,rt139,rt0,rt3,rt711,rt0,rt3,rt0,rt1,rt1,rt3,rt1,rt0,rt655,rt656,rt1,rt1,rt525,rt526] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt125,rt125,rt125,rt175,rt175,rt175,rt125,rt175,rt175,rt175,rt125,rt175,rt657,rt934,rt934,rt525,rt526],
quote90 0 148971665069 0 218794581 1171637 0 0 0 0 0 0 [rt1,rt1,rt1,rt1,rt1,rt2,rt664,rt331,rt2,rt3,rt0,rt3,rt0,rt5,rt3,rt2,rt3,rt5,rt1,(102322670,2650552),(64453784,4288783),rt2,(205200176,1248453),rt927,rt928] [rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt297,rt297,rt297,rt176,rt176,rt176,rt297,rt176,rt176,rt176,rt297,rt176,(105695502,2561772),(121634543,2211515),(121634543,2211515),rt927,rt928],
quote90 11937 147431854901 4020226241 219256805 1169025 0 0 0 0 0 0 [rt0,rt9,rt1,rt2,rt2,rt1,rt705,rt139,rt1,rt0,rt711,rt5,rt0,rt1,rt1,rt1,rt0,rt5,rt3,rt655,rt656,rt2,(205264711,1248089),rt525,rt526] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt125,rt125,rt125,rt177,rt177,rt177,rt125,rt177,rt177,rt177,rt125,rt177,rt657,rt934,rt934,rt525,rt526]]
private theorem success : checkAll pk2_28_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨39126037167645096,57597032878582424,52953028838385936,65181699863521856,47785700880048328,61506387018622592,59713383548686776,67191745001459632⟩,⟨39126036199643784,54198851996467544,48528390535747552,60137354145513040,44924918149913808,57401945841585016,53462408565417392,62475584070030304⟩,⟨30943199745737468,42151622160572736,45209911830214504,52538523869491096,40553854879030208,49576852748009912,48632897721486224,54992901052988464⟩,⟨23319421369369380,40991449264108520,44994895656302408,51779945380321552,36841654866425760,48642890462432504,48632894864452328,54334582061641184⟩,⟨20267587295569312,38743536609480872,43024394954016992,49810206412864016,34043559223445544,46284791047656968,47098046021654192,52693686909009088⟩,⟨20267585000351520,38515792629305784,38473031127109672,47596870156969592,32478105572787268,45427828020828264,43803724180466824,50978378704640048⟩,⟨17544743762588614,35119822716706944,38473028105100976,45898932965726880,31538831737514284,42410354737337832,43393667846661424,49355162961379904⟩,⟨17544743611276302,35119822565394632,35856992410974620,44551544033287080,30372657588291496,41802810250972944,41407244784144808,48159101969664400⟩,⟨11666304042988002,33222258942547552,33240953448598192,42984577212564168,25324985673275032,40114707604866872,38590783409466072,46341535823251824⟩,⟨11666303251330994,30793418162207780,33240952656941184,41886703320741976,25324984881618024,38448259271622056,38590782617809064,45468210815956984⟩,⟨11666302968386770,30793417879263556,33240952373996960,41886703037797752,25324984598673800,38448258988677832,38590782334864840,45468210533012760⟩,⟨10658625376826590,28425295828300692,33240949311999792,40816273703139536,25291544975024680,36823469573632544,38590779272867672,44616716360768704⟩,⟨10658623127427470,28425293578901572,29477226406738472,35216297361657760,24207622755388664,36201380380134776,35863348228117716,42979563263717536⟩,⟨10658622955546418,15855842477383178,21949784923133020,28180466273956280,18788022732323132,27235038707454588,27500548689540236,33205775202945860⟩,⟨2291725660,7011263744760991,9674635003543726,16685896456579056,11172584613744448,18256702495456900,20847217325562516,27931335207274960⟩]
private theorem credit : claim92 pk2_28_8_8_0 mn introIndices startCap (flat92 68387798939624904) qs92 = true := by decide +kernel
private theorem amount : price pk2_28_8_8_0 lg 68387798939624904 ≤ 110544568805559944 := by decide +kernel
theorem cert : Cert pk2_28_8_8_0 vx1 110544568805559944 := approve _ lg mn tickets _ success 68387798939624904 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_28_8_8_0 110544568805559944 ≤ 114768721642161159 := by decide +kernel
end pk2_28_8_8_0_v
namespace pk2_29_0_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2308611988614,166307651584,22064886638,0],
vx0,
![0,0,740841816,0],
vx62,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,699672647378,398147156,0],
![13686868686680,0,145760475612,1994871623],
![0,409128423987,1781493088,0],
![29938890983030,0,37168053693,0],
![22461283544191,163850192132,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2706974110946,147432658804,25872311833,531600714]
  | some i => match i.val with
    | 1 => ![339162335895,51041092743,8669967009,546762889]
    | 3 => ![767009209253,58285707578,12759172987,270022592]
    | 4 => ![1436494784802,54320831969,19386698828,319950399]
    | 5 => vx34
    | 7 => vx34
    | 9 => ![2200063094485,143881400872,23805139459,661982374]
    | 10 => vx34
    | 12 => ![2190191190738,143888715084,21130388438,665252368]
    | 13 => vx34
    | 15 => ![2342662260485,144360323724,25263679959,620333964]
    | 16 => ![3153358555646,154765825066,30138695515,452860732]
    | 17 => vx34
    | 18 => ![2221590989485,143865631593,21437043928,654851622]
    | 23 => ![2706974110946,147432658804,25872311833,531600714]
    | 24 => ![2701267335956,147375235750,25817769034,532901796]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt5,rt0,rt0,rt729,rt453,rt430,rt3,rt431,rt0,rt2,rt0,rt2,rt5,rt2,rt2,rt0,rt3,rt0,rt0,(81636706,3357184),(67725881,4075958),rt2,(194955189,1327358),rt184,rt142] [rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt21,rt283,rt283,rt283,rt149,rt149,rt149,rt283,rt149,rt149,rt149,rt283,rt149,rt149,rt866,rt866,rt184,rt142],
quote90 11937 58284925494 8102562692 250179801 994291 193320749 1340904 158472946 1667326 112912981 2389576 [rt0,rt2,rt5,rt440,rt0,rt433,rt3,rt434,rt5,rt0,rt3,rt3,rt3,rt0,rt1,rt9,rt0,rt1,rt1,(91258367,2990925),(75882178,3622120),rt1,(199793552,1287260),rt458,rt459] [rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt31,rt284,rt284,rt284,rt168,rt168,rt168,rt284,rt168,rt168,rt168,rt284,rt168,(79012179,3473554),(118174631,2277988),(118429710,2273087),rt458,rt459],
quote90 11937 54320046280 8055033943 217718796 1177716 217718796 1177716 172826437 1510752 96087418 2831415 [rt2,rt2,rt1,rt2,rt2,(228349662,1117645),(282582738,879315),(139547002,1910530),rt3,rt0,rt1,rt1,rt0,rt3,rt0,rt3,rt3,rt3,rt0,(106852544,2534167),(88644981,3081497),rt2,rt1,rt867,rt868] [rt150,rt150,rt150,rt150,rt150,rt150,rt150,rt150,rt311,rt311,rt311,rt151,rt151,rt151,rt311,rt151,rt151,rt151,rt311,rt151,rt151,(122409472,2196627),(122917480,2186867),rt867,rt868],
quote90 11937 144072471852 4046731102 165559964 1586345 0 0 0 0 0 0 [rt18,rt0,rt1,rt1,rt5,rt65,rt1,rt42,rt12,rt1,rt0,rt0,rt7,rt3,rt3,rt7,rt12,rt5,rt0,rt285,rt286,rt0,rt1,rt76,rt77] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt5,rt138,rt19,rt19,rt19,rt138,rt19,rt19,rt19,rt0,rt19,rt287,rt384,rt385,rt76,rt77],
quote90 11937 144072471852 4358778813 165559964 1586345 0 0 0 0 0 0 [rt0,rt2,rt1,rt1,rt1,rt65,rt329,rt42,rt1,rt0,rt1,rt1,rt3,rt2,rt1,rt3,rt0,rt0,rt5,rt285,rt286,rt2,rt870,rt76,rt77] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt138,rt138,rt138,rt19,rt19,rt19,rt138,rt19,rt19,rt19,rt138,rt19,rt287,rt384,rt385,rt76,rt77],
quote90 11937 143880618131 3911509502 201738398 1271142 0 0 0 0 0 0 [rt0,rt2,rt1,rt0,rt2,(240455891,1049237),rt2,rt3,rt3,rt2,rt5,rt1,rt1,rt2,rt2,rt5,rt1,rt1,rt2,(109672584,2466886),(85951557,3181095),rt1,(205766765,1245252),(143295628,1854045),(143779466,1846754)] [rt259,rt259,rt259,rt259,rt259,rt259,rt259,rt259,rt403,rt403,rt403,rt260,rt260,rt260,rt403,rt260,rt260,rt260,rt403,rt260,rt260,(121970394,2205063),(121970394,2205063),(143295628,1854045),(143779466,1846754)],
quote90 11937 144072471852 4489129784 165559964 1586345 0 0 0 0 0 0 [rt5,rt1,rt7,rt0,rt3,rt65,rt3,rt42,rt1,rt7,rt5,rt7,rt0,rt5,rt0,rt1,rt0,rt0,rt1,rt285,rt286,rt5,rt1,rt76,rt77] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt3,rt138,rt19,rt19,rt19,rt0,rt19,rt19,rt19,rt138,rt19,rt287,rt384,rt385,rt76,rt77],
quote90 11937 143887924706 3682929238 179071017 1458999 0 0 0 0 0 0 [rt7,rt2,rt9,rt2,rt0,(213438205,1201904),rt2,(130434444,2047841),rt1,rt0,(226474792,1128239),rt1,rt2,rt3,rt0,rt1,rt0,rt2,rt0,(103379052,2619910),(85763366,3188775),rt1,rt1,rt871,rt872] [rt152,rt152,rt152,rt152,rt152,rt152,rt152,rt152,rt288,rt288,rt288,rt153,rt153,rt153,rt288,rt153,rt153,rt153,rt288,rt153,rt153,(121466191,2214750),(121904221,2206334),rt871,rt872],
quote90 11937 144072471852 4612065928 165559964 1586345 0 0 0 0 0 0 [rt0,rt0,rt0,rt3,rt0,rt5,rt0,rt42,rt12,rt1,rt7,rt3,rt1,rt180,rt0,rt5,rt3,rt1,rt0,rt285,rt286,rt1,rt1,rt76,rt77] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt5,rt7,rt12,rt19,rt19,rt19,rt5,rt19,rt19,rt19,rt12,rt19,rt287,rt384,rt385,rt76,rt77],
quote90 11937 144359526300 3585637990 202924386 1261313 0 0 0 0 0 0 [rt0,rt0,rt180,rt5,rt1,rt1,rt3,rt5,rt0,rt0,rt3,rt1,rt3,rt1,rt7,rt1,rt7,rt5,rt18,(113104444,2385008),(88670009,3080630),(306837244,794038),(207379367,1236140),rt640,rt641] [rt41,rt41,rt41,rt41,rt41,rt41,rt41,rt41,rt0,rt3,rt701,rt154,rt154,rt154,rt3,rt154,rt154,rt154,rt3,rt154,rt154,rt873,rt873,rt640,rt641],
quote90 2091 154764967266 8542533 202924386 1261313 0 0 0 0 0 0 [rt2,rt1,rt1,rt1,rt2,rt2,rt2,rt330,rt3,rt5,rt2,rt3,rt1,rt0,rt0,rt1,rt3,rt3,rt0,(124575067,2155022),(104124798,2599246),rt2,rt1,rt462,rt463] [rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt22,rt328,rt1,rt328,rt169,rt169,rt169,rt328,rt169,rt169,rt169,rt328,rt169,(108419755,2496776),(127222297,2104163),(128360632,2082293),rt462,rt463],
quote90 11937 144072471852 4425910406 165559964 1586345 0 0 0 0 0 0 [rt3,rt0,rt3,rt0,rt0,rt65,rt329,rt42,rt5,rt0,rt7,rt3,rt5,rt3,rt1,rt5,rt3,rt0,rt0,rt285,rt286,rt5,rt870,rt76,rt77] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt138,rt0,rt19,rt19,rt19,rt5,rt19,rt19,rt19,rt0,rt19,rt287,rt384,rt385,rt76,rt77],
quote90 11937 143864684210 4397343531 181669787 1437462 0 0 0 0 0 0 [rt0,rt2,rt1,rt2,rt2,(216535729,1184401),rt1,(132327376,2019318),rt2,rt9,rt0,rt2,rt0,rt1,rt2,rt2,rt0,rt5,rt3,(104100593,2599824),(86361957,3164347),rt2,(206010217,1243876),rt874,rt875] [rt155,rt155,rt155,rt155,rt155,rt155,rt155,rt155,rt312,rt312,rt312,rt156,rt156,rt156,rt312,rt156,rt156,rt156,rt0,rt156,rt156,(121662137,2210985),(122114703,2202291),rt874,rt875],
quote90 11937 147431854901 945412196 219256805 1169025 0 0 0 0 0 0 [rt2,rt1,rt2,rt1,rt1,rt2,rt2,rt139,rt0,rt0,rt0,rt5,rt0,rt1,rt1,rt1,rt1,rt1,rt5,rt642,rt643,rt2,rt876,rt217,rt218] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt1,rt170,rt170,rt62,rt62,rt62,rt1,rt62,rt62,rt62,rt170,rt62,rt644,rt877,rt878,rt217,rt218],
quote90 0 147374452577 0 170456489 1530393 0 0 0 0 0 0 [rt2,rt1,rt2,rt1,rt2,rt2,rt2,rt331,rt1,rt1,rt1,rt1,rt1,rt5,rt0,rt1,rt0,rt0,rt0,(114408183,2353904),(95506314,2848271),rt2,rt0,rt464,rt465] [rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt23,rt1,rt340,rt1,rt171,rt171,rt171,rt340,rt171,rt171,rt171,rt340,rt171,(99445774,2734001),(124461322,2157207),(125330123,2140516),rt464,rt465],
quote90 11937 147431854901 2908087761 219256805 1169025 0 0 0 0 0 0 [rt1,rt2,rt1,rt2,rt2,rt0,rt705,rt139,rt0,rt0,rt2,rt0,rt5,rt1,rt5,rt3,rt0,rt1,rt0,rt642,rt643,rt1,rt876,rt217,rt218] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt170,rt170,rt170,rt62,rt62,rt62,rt170,rt62,rt62,rt62,rt170,rt62,rt644,rt877,rt878,rt217,rt218]]
private theorem success : checkAll pk2_29_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨35638583913467040,54109579624404368,49465575584207880,61694246609343792,44298247625870272,58018933764444536,56225930294508720,63704291747281576⟩,⟨35638582963232400,50711398760056152,45040937299336168,56649900909101656,41437464913502424,53914492605173632,49974955329006000,58988130833618920⟩,⟨27689084792074808,38637225535676752,41722456641463744,49051068680740328,36986735395678000,46098595589359888,45145442532735448,51505445864237688⟩,⟨19831963722137120,37503991616876256,41507438009070144,48292487733089304,33354197219193500,45155432815200240,45145437217220072,50847124414408920⟩,⟨16780127037121358,35256076351032912,39536934695569040,46322746154416056,30556098964997588,42797330789209008,43610585763206240,49206226650561136⟩,⟨16780126875315894,35028334504270148,34985573002074044,44109412031933968,28990647447751640,41940369895792624,40316266055431200,47490920579604416⟩,⟨14057283041077204,31632361995195544,34985567383589580,42411472244215488,28051371016002888,38922894015826432,39906207125150032,45867702239868496⟩,⟨14057282885706540,31632361839824880,32369531685404868,41064083307717328,26885196862721748,38315349525403200,37919784058575048,44671641244094640⟩,⟨8178840342802215,29734795242361760,29753489748412408,39497113512378384,21837521973089240,36627243904681104,35103319709280292,42854072123066032⟩,⟨8178839508494227,27305954419371008,29753488914104420,38399239577905216,21837521138781252,34960795528785288,35103318874972304,41980747073120208⟩,⟨8178839285398747,27305954196275528,29753488691008940,38399239354809736,21837520915685772,34960795305689808,35103318651876824,41980746850024728⟩,⟨7171159063639019,24937829515113128,29753482998812236,37328807389951976,21804078661837108,33336003260444984,35103312959680120,41129250047581144⟩,⟨7171158579793059,24937829031267168,25989761859104072,31728832814023392,20720158207754256,32713915832500364,32375883680483316,39492098716083136⟩,⟨2513261600,14329240501383182,18462320086274164,24693001437097428,15300557895464274,23747573870595728,24013083852681380,29718310366087004⟩,⟨2386422976,6644774202176869,8086490739158239,14731262554912130,9639753751977044,16357381996408054,17726242104712306,24443870349143320⟩]
private theorem credit : claim92 pk2_29_0_0_0 mn introIndices startCap (flat92 64900335856440632) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_0_0_0 lg 64900335856440632 ≤ 111773435752793311 := by decide +kernel
theorem cert : Cert pk2_29_0_0_0 vx1 111773435752793311 := approve _ lg mn tickets _ success 64900335856440632 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_0_0_0 111773435752793311 ≤ 115710591096551322 := by decide +kernel
end pk2_29_0_0_0_v
namespace pk2_29_12_0_0_v
private def lg : Ledger := ⟨vx1,vx6,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1548770304503,40220659880,17731615442,0],
vx0,
![0,0,613085179,0],
![0,112781341766,0,1041737277],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,721055351141,389202887,1798639316],
![14714746150699,0,150933375719,0],
![0,412806718765,38806145830,0],
![29925221619630,0,0,0],
vx55] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx71
  | some i => match i.val with
    | 1 => ![339162338038,51041099859,8669967073,546762984]
    | 3 => ![738601170142,59411246451,13243075954,259539130]
    | 4 => ![910585878417,70354138665,18259271950,194288297]
    | 5 => vx46
    | 7 => ![1706379934428,131726359664,19536080130,714398446]
    | 9 => ![1812563279358,132296477532,24508521717,671536524]
    | 10 => vx46
    | 12 => ![1822173519657,132353871536,21062848985,667723452]
    | 13 => vx46
    | 15 => ![1904719821078,133046682908,24787907367,637259330]
    | 16 => ![2601166651387,145707349760,29780347158,475690248]
    | 17 => vx46
    | 18 => ![1806514105578,132260368786,20879784641,673936870]
    | 23 => vx71
    | 24 => vx71
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11937 51040303442 8668178438 138659983 1923896 99170269 2741992 70074859 3931310 57329668 4838605 [rt0,rt0,rt0,rt0,rt789,rt546,rt572,rt547,rt0,rt1,(152964215,1730274),rt2,rt5,rt2,rt1,rt3,(195230653,1325075),rt1,rt2,(69823636,3945305),(48391427,5756353),rt2,rt837,rt184,rt142] [rt44,rt44,rt44,rt44,rt44,rt44,rt44,rt44,rt386,rt386,rt386,rt243,rt243,rt243,rt386,rt243,rt243,rt243,rt386,rt243,rt243,rt498,rt498,rt184,rt142],
quote90 11937 59410463919 8080643165 246693760 1013989 200652611 1280141 152603536 1734395 117195308 2296802 [rt0,(256507578,970994),rt0,rt665,rt1,rt548,rt3,rt549,rt2,rt3,rt0,rt1,rt3,rt3,rt1,rt2,rt1,rt0,rt3,(80583892,3400149),(56006167,4955437),rt2,(199626878,1288641),rt604,rt605] [rt45,rt45,rt45,rt45,rt45,rt45,rt45,rt45,rt438,rt438,rt438,rt313,rt313,rt313,rt438,rt313,rt313,rt313,rt438,rt313,(69806100,3946398),rt879,rt879,rt604,rt605],
quote90 11937 70353356679 7708881747 266253175 936729 266253175 936729 188137574 1383860 153919178 1719361 [rt2,rt1,rt2,rt1,(286570768,865293),rt1,rt2,rt5,rt9,rt0,(202393622,1265712),rt3,rt0,rt1,rt5,rt1,rt0,rt3,rt0,(92386706,2951820),(59284815,4674349),(301085139,814262),(201571791,1272523),(142150611,1871298),(142996120,1858558)] [rt540,rt540,rt540,rt540,rt540,rt540,rt540,rt540,rt5,rt3,(157540237,1677984),rt541,rt541,rt541,(157540237,1677984),rt541,rt541,rt541,(157540237,1677984),rt541,rt541,(119483780,2252836),(119483780,2252836),(142150611,1871298),(142996120,1858558)],
quote90 11937 131725413271 4485184059 165559930 1586345 0 0 0 0 0 0 [rt5,rt0,rt0,rt1,rt3,rt165,rt3,rt78,rt7,rt0,rt0,rt0,rt3,rt0,rt12,rt3,rt12,rt12,rt5,rt387,rt388,rt1,rt881,rt113,rt131] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt122,rt122,rt122,rt32,rt32,rt32,rt122,rt32,rt32,rt32,rt122,rt32,rt389,rt194,rt194,rt113,rt131],
quote90 11937 131725413271 4771327800 165559930 1586345 0 0 0 0 0 0 [rt1,rt2,rt1,rt2,(267617493,931932),rt0,rt1,rt78,rt1,rt3,(195261719,1324818),rt1,rt0,rt2,rt1,rt0,rt0,rt3,rt0,rt387,rt388,rt1,rt1,rt113,rt131] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt122,rt122,rt122,rt32,rt32,rt32,rt122,rt32,rt32,rt32,rt122,rt32,rt389,rt194,rt194,rt113,rt131],
quote90 11937 132295694275 4333975687 207699265 1234332 0 0 0 0 0 0 [rt3,rt2,rt0,rt1,rt2,rt573,rt1,rt574,rt0,rt2,rt1,rt2,rt1,rt1,rt1,rt1,rt1,rt3,rt2,(100831065,2693818),(64079104,4315177),rt1,(204415791,1252886),rt606,rt607] [rt48,rt48,rt48,rt48,rt48,rt48,rt48,rt48,rt390,rt390,rt390,rt244,rt244,rt244,rt390,rt244,rt244,rt244,rt390,rt244,rt244,rt882,rt882,rt606,rt607],
quote90 11937 131725413271 4890857965 165559930 1586345 0 0 0 0 0 0 [rt12,rt0,rt7,rt0,rt1,rt165,rt0,rt78,rt5,rt3,rt3,rt7,rt1,rt3,rt0,rt0,rt1,rt0,rt3,rt387,rt388,rt1,rt881,rt113,rt131] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt5,rt18,rt5,rt32,rt32,rt32,rt18,rt32,rt32,rt32,rt5,rt32,rt389,rt194,rt194,rt113,rt131],
quote90 11937 132353077858 4121297486 178498648 1463743 0 0 0 0 0 0 [rt5,rt1,rt1,rt2,rt3,(212755987,1205759),rt1,(130017533,2054123),rt1,rt0,rt1,rt0,rt2,rt0,rt1,rt5,rt1,rt1,rt0,(92723599,2940144),(64262310,4302271),rt2,(204524470,1252272),rt883,rt884] [rt245,rt245,rt245,rt245,rt245,rt245,rt245,rt245,rt391,rt391,rt391,rt246,rt246,rt246,rt391,rt246,rt246,rt246,rt391,rt246,rt246,rt885,rt885,rt883,rt884],
quote90 11937 131725413271 5003588829 165559930 1586345 0 0 0 0 0 0 [rt5,rt0,rt0,rt3,rt3,rt0,rt1,rt78,rt12,rt3,rt12,rt7,rt3,rt0,rt0,rt12,rt7,rt2,rt0,rt387,rt388,rt0,rt0,rt113,rt142] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt122,rt122,rt3,rt32,rt32,rt32,rt122,rt32,rt32,rt32,rt122,rt32,rt389,rt194,rt194,rt113,rt142],
quote90 11937 133045887317 4021625026 202924386 1261313 0 0 0 0 0 0 [rt12,rt0,rt18,rt1,rt0,rt1,rt1,rt3,rt5,rt1,rt3,rt0,rt5,rt3,rt3,rt0,rt3,rt18,rt12,(101488443,2674750),(65835939,4193668),rt2,(205457956,1246997),rt886,rt887] [rt247,rt247,rt247,rt247,rt247,rt247,rt247,rt247,rt702,rt0,rt702,rt248,rt248,rt248,rt3,rt248,rt248,rt248,rt0,rt248,rt248,rt888,rt888,rt886,rt887],
quote90 11937 145706555742 359562428 250671290 991514 0 0 0 0 0 0 [rt1,rt2,rt5,rt2,rt2,rt2,rt1,rt766,rt9,rt0,rt1,rt1,rt1,rt0,rt1,rt1,rt0,rt0,rt3,(113235360,2381885),(79112721,3468782),rt1,rt1,rt889,rt890] [rt97,rt97,rt97,rt97,rt97,rt97,rt97,rt97,rt0,rt3,rt3,rt314,rt314,rt314,rt0,rt314,rt314,rt314,(210229834,1220033),rt314,(98606114,2758356),rt891,rt891,rt889,rt890],
quote90 11937 131725413271 4832886607 165559930 1586345 0 0 0 0 0 0 [rt3,rt3,rt1,rt0,rt1,rt165,rt1,rt78,rt5,rt0,rt5,rt3,rt0,rt1,rt5,rt18,rt0,rt5,rt0,rt387,rt388,rt3,rt881,rt113,rt131] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt122,rt122,rt122,rt32,rt32,rt32,rt3,rt32,rt32,rt32,rt5,rt32,rt389,rt194,rt194,rt113,rt131],
quote90 11937 132259574173 4782631248 176947256 1476600 0 0 0 0 0 0 [rt5,rt2,rt5,(316360318,760555),rt2,rt1,rt2,(128887507,2072171),rt1,rt9,rt0,rt2,rt1,rt9,rt2,rt1,rt0,rt1,rt5,(92292860,2955072),(63963785,4323300),rt2,(204347384,1253272),rt892,rt893] [rt249,rt249,rt249,rt249,rt249,rt249,rt249,rt249,rt392,rt392,rt392,rt250,rt250,rt250,rt392,rt250,rt250,rt250,rt392,rt250,rt250,rt894,rt894,rt892,rt893],
quote90 11937 135225714690 1618176933 201793583 1270685 0 0 0 0 0 0 [rt2,rt1,rt1,rt1,rt1,rt214,rt2,rt166,rt2,rt3,rt1,rt1,rt3,rt0,rt3,rt9,rt3,rt0,rt1,rt645,rt646,rt0,rt703,rt206,rt207] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt3,rt0,rt3,rt63,rt63,rt63,rt0,rt63,rt63,rt63,rt211,rt63,rt647,rt341,rt341,rt206,rt207],
quote90 10181 135225714690 221058815 170456489 1530393 0 0 0 0 0 0 [rt2,rt1,rt2,rt1,rt2,rt214,rt1,rt166,rt1,rt3,rt5,rt0,rt1,rt2,rt0,rt2,rt3,rt3,rt0,rt645,rt646,rt2,rt703,rt206,rt207] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt211,rt211,rt211,rt63,rt63,rt63,rt211,rt63,rt63,rt63,rt211,rt63,rt647,rt341,rt341,rt206,rt207],
quote90 11937 135225714690 3423342253 201793583 1270685 0 0 0 0 0 0 [rt2,rt0,rt1,rt2,rt2,rt214,rt1,rt166,rt2,rt0,(217300745,1180078),rt0,rt0,rt1,rt0,rt2,rt0,rt3,rt3,rt645,rt646,(305653831,798199),rt703,rt206,rt207] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt0,rt0,rt0,rt63,rt63,rt63,rt0,rt63,rt63,rt63,rt211,rt63,rt647,rt341,rt341,rt206,rt207]]
private theorem success : checkAll pk2_29_12_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨29661549254166576,48132544965103904,43488540924907416,55717211950043336,38321212966569816,52041899105144072,50248895635208256,57727257087981112⟩,⟨29661548809215800,44734364606039560,39063903145319568,50672866755085056,35460430759485824,47937458451157032,43997921174989400,53011096679602336⟩,⟨16932812857328256,35666992186039520,35745425005446044,43074037044722632,32274250830328252,41024023384050272,39168410896717752,45528414228219992⟩,⟨16932798906134520,33727826339417776,35646210683726596,42315447461393248,29247273701659936,40118331221155480,39168396945524016,44870084142712864⟩,⟨14144799303359716,31591457700915856,33944976575814960,40569310015351984,26732258241310756,38006516837240136,37825493915692488,43338383334225424⟩,⟨14144798783884588,31591457181440728,29984940601848788,38773739032989632,25301864660704832,37277532325000888,34967993345489624,41874478778721008⟩,⟨11644512626207226,28344642872294952,29984925949647308,37138140816248488,24443614171824868,34533152865165072,34584666943777308,40323712196909424⟩,⟨11644512467587970,28344642713675696,27692374125598040,36038953414635040,23377022217737472,34017443540473308,32848313433408500,39303147229556544⟩,⟨6186610680029615,27168336226190004,25399805886766504,34729502904873524,18778669171980728,32583759332325648,30324708224959152,37726579952444216⟩,⟨6186610168153471,24804197624605648,25399805374890360,33678268926168420,18778668660104584,31028255703790916,30324707713083008,36892565724795112⟩,⟨6186610052505279,24804197508957456,25399805259242168,33678268810520228,18778668544456392,31028255588142724,30324707597434816,36892565609146920⟩,⟨5529642839381401,22499147842571028,25399790230321248,32653301151441068,18776864623595460,29511625020479688,30324692568513896,36079387207347352⟩,⟨5529642589311945,22499147592501572,22088098748428484,29246845626666424,17795588685806444,28992182016491076,27932502062499056,34686699340238964⟩,⟨3793557476,13299183550079730,15464715928626576,22010140460871628,12889209891053352,20865436535795820,20512528184850660,26153694473669556⟩,⟨3637957808,6305623827330747,6955934817555886,13261555006928824,8138609261292060,14511283060348454,15094540440890138,21467214239946532⟩]
private theorem credit : claim92 pk2_29_12_0_0 mn introIndices startCap (flat92 58923303411671048) qs92 = true := by decide +kernel
private theorem amount : price pk2_29_12_0_0 lg 58923303411671048 ≤ 102677921715651285 := by decide +kernel
theorem cert : Cert pk2_29_12_0_0 vx1 102677921715651285 := approve _ lg mn tickets _ success 58923303411671048 qs92 credit amount (by decide +kernel)
theorem total : totalFee pk2_29_12_0_0 102677921715651285 ≤ 106615077059409296 := by decide +kernel
end pk2_29_12_0_0_v

end
end Band78A1.Early80

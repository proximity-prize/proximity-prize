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

section Prof_pk1_18_2_0_0
def pk1_18_2_0_0 : Profile := ⟨HS176, ML342, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def pk1_18_2_0_0_seedTab (i : ℕ) : Mass := ML343.getD i (fun _ => 0)
private theorem pk1_18_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_2_0_0.cutWeight 0) i k = pk1_18_2_0_0_seedTab i k := running_eq_table_fast 25 (pk1_18_2_0_0.cutWeight 0) pk1_18_2_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_2_0_0_seedLimit_eq : pk1_18_2_0_0.seedLimit = 1387381304 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_2_0_0.cutWeight 0) pk1_18_2_0_0.history pk1_18_2_0_0_seedTab pk1_18_2_0_0_seedRun]; decide +kernel
private def pk1_18_2_0_0_pointTab (i : ℕ) : Mass := ML344.getD i (fun _ => 0)
private theorem pk1_18_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_2_0_0.cutWeight 2) i k = pk1_18_2_0_0_pointTab i k := running_eq_table_fast 25 (pk1_18_2_0_0.cutWeight 2) pk1_18_2_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_2_0_0_pointLimit_eq : pk1_18_2_0_0.pointLimit = 776635303800 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_2_0_0.cutWeight 2) (fun _ => pk1_18_2_0_0.initialMass) pk1_18_2_0_0_pointTab pk1_18_2_0_0_pointRun]; decide +kernel
theorem pk1_18_2_0_0_valid : pk1_18_2_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_18_2_0_0 W14 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_18_2_0_0

section Prof_pk1_18_2_2_0
def pk1_18_2_2_0 : Profile := ⟨HS177, ML345, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def pk1_18_2_2_0_seedTab (i : ℕ) : Mass := ML346.getD i (fun _ => 0)
private theorem pk1_18_2_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_2_2_0.cutWeight 0) i k = pk1_18_2_2_0_seedTab i k := running_eq_table_fast 25 (pk1_18_2_2_0.cutWeight 0) pk1_18_2_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_2_2_0_seedLimit_eq : pk1_18_2_2_0.seedLimit = 1253807272 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_2_2_0.cutWeight 0) pk1_18_2_2_0.history pk1_18_2_2_0_seedTab pk1_18_2_2_0_seedRun]; decide +kernel
private def pk1_18_2_2_0_pointTab (i : ℕ) : Mass := ML347.getD i (fun _ => 0)
private theorem pk1_18_2_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_2_2_0.cutWeight 2) i k = pk1_18_2_2_0_pointTab i k := running_eq_table_fast 25 (pk1_18_2_2_0.cutWeight 2) pk1_18_2_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_2_2_0_pointLimit_eq : pk1_18_2_2_0.pointLimit = 741212195520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_2_2_0.cutWeight 2) (fun _ => pk1_18_2_2_0.initialMass) pk1_18_2_2_0_pointTab pk1_18_2_2_0_pointRun]; decide +kernel
theorem pk1_18_2_2_0_valid : pk1_18_2_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_18_2_2_0 W15 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_2_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_18_2_2_0

section Prof_pk1_22_18_0_0
def pk1_22_18_0_0 : Profile := ⟨HS178, ML348, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk1_22_18_0_0_seedTab (i : ℕ) : Mass := ML349.getD i (fun _ => 0)
private theorem pk1_22_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_22_18_0_0.cutWeight 0) i k = pk1_22_18_0_0_seedTab i k := running_eq_table_fast 25 (pk1_22_18_0_0.cutWeight 0) pk1_22_18_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_22_18_0_0_seedLimit_eq : pk1_22_18_0_0.seedLimit = 1338105843 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_22_18_0_0.cutWeight 0) pk1_22_18_0_0.history pk1_22_18_0_0_seedTab pk1_22_18_0_0_seedRun]; decide +kernel
private def pk1_22_18_0_0_pointTab (i : ℕ) : Mass := ML350.getD i (fun _ => 0)
private theorem pk1_22_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_22_18_0_0.cutWeight 2) i k = pk1_22_18_0_0_pointTab i k := running_eq_table_fast 25 (pk1_22_18_0_0.cutWeight 2) pk1_22_18_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_22_18_0_0_pointLimit_eq : pk1_22_18_0_0.pointLimit = 776635303800 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_22_18_0_0.cutWeight 2) (fun _ => pk1_22_18_0_0.initialMass) pk1_22_18_0_0_pointTab pk1_22_18_0_0_pointRun]; decide +kernel
theorem pk1_22_18_0_0_valid : pk1_22_18_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_22_18_0_0 W18 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_22_18_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_22_18_0_0

section Prof_pk1_22_22_4_0
def pk1_22_22_4_0 : Profile := ⟨HS179, ML351, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk1_22_22_4_0_seedTab (i : ℕ) : Mass := ML352.getD i (fun _ => 0)
private theorem pk1_22_22_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_22_22_4_0.cutWeight 0) i k = pk1_22_22_4_0_seedTab i k := running_eq_table_fast 25 (pk1_22_22_4_0.cutWeight 0) pk1_22_22_4_0_seedTab (by decide) (by decide +kernel)
theorem pk1_22_22_4_0_seedLimit_eq : pk1_22_22_4_0.seedLimit = 1289285172 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_22_22_4_0.cutWeight 0) pk1_22_22_4_0.history pk1_22_22_4_0_seedTab pk1_22_22_4_0_seedRun]; decide +kernel
private def pk1_22_22_4_0_pointTab (i : ℕ) : Mass := ML353.getD i (fun _ => 0)
private theorem pk1_22_22_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_22_22_4_0.cutWeight 2) i k = pk1_22_22_4_0_pointTab i k := running_eq_table_fast 25 (pk1_22_22_4_0.cutWeight 2) pk1_22_22_4_0_pointTab (by decide) (by decide +kernel)
theorem pk1_22_22_4_0_pointLimit_eq : pk1_22_22_4_0.pointLimit = 776635303800 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_22_22_4_0.cutWeight 2) (fun _ => pk1_22_22_4_0.initialMass) pk1_22_22_4_0_pointTab pk1_22_22_4_0_pointRun]; decide +kernel
theorem pk1_22_22_4_0_valid : pk1_22_22_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_22_22_4_0 W44 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_22_22_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_22_22_4_0

section Prof_pk1_26_10_0_0
def pk1_26_10_0_0 : Profile := ⟨HS180, ML354, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def pk1_26_10_0_0_seedTab (i : ℕ) : Mass := ML144.getD i (fun _ => 0)
private theorem pk1_26_10_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_0_0.cutWeight 0) i k = pk1_26_10_0_0_seedTab i k := running_eq_table_fast 25 (pk1_26_10_0_0.cutWeight 0) pk1_26_10_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_10_0_0_seedLimit_eq : pk1_26_10_0_0.seedLimit = (81770426833 / 63 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_0_0.cutWeight 0) pk1_26_10_0_0.history pk1_26_10_0_0_seedTab pk1_26_10_0_0_seedRun]; decide +kernel
private def pk1_26_10_0_0_pointTab (i : ℕ) : Mass := ML145.getD i (fun _ => 0)
private theorem pk1_26_10_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_0_0.cutWeight 2) i k = pk1_26_10_0_0_pointTab i k := running_eq_table_fast 25 (pk1_26_10_0_0.cutWeight 2) pk1_26_10_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_10_0_0_pointLimit_eq : pk1_26_10_0_0.pointLimit = 776635303800 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_0_0.cutWeight 2) (fun _ => pk1_26_10_0_0.initialMass) pk1_26_10_0_0_pointTab pk1_26_10_0_0_pointRun]; decide +kernel
theorem pk1_26_10_0_0_valid : pk1_26_10_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_10_0_0 W33 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_10_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_10_0_0

section Prof_pk1_26_10_2_0
def pk1_26_10_2_0 : Profile := ⟨HS181, ML355, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def pk1_26_10_2_0_seedTab (i : ℕ) : Mass := ML141.getD i (fun _ => 0)
private theorem pk1_26_10_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_2_0.cutWeight 0) i k = pk1_26_10_2_0_seedTab i k := running_eq_table_fast 25 (pk1_26_10_2_0.cutWeight 0) pk1_26_10_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_10_2_0_seedLimit_eq : pk1_26_10_2_0.seedLimit = 1164889219 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_2_0.cutWeight 0) pk1_26_10_2_0.history pk1_26_10_2_0_seedTab pk1_26_10_2_0_seedRun]; decide +kernel
private def pk1_26_10_2_0_pointTab (i : ℕ) : Mass := ML142.getD i (fun _ => 0)
private theorem pk1_26_10_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_2_0.cutWeight 2) i k = pk1_26_10_2_0_pointTab i k := running_eq_table_fast 25 (pk1_26_10_2_0.cutWeight 2) pk1_26_10_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_10_2_0_pointLimit_eq : pk1_26_10_2_0.pointLimit = 741212195520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_2_0.cutWeight 2) (fun _ => pk1_26_10_2_0.initialMass) pk1_26_10_2_0_pointTab pk1_26_10_2_0_pointRun]; decide +kernel
theorem pk1_26_10_2_0_valid : pk1_26_10_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_10_2_0 W34 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_10_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_10_2_0

section Prof_pk1_26_10_8_0
def pk1_26_10_8_0 : Profile := ⟨HS182, ML356, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def pk1_26_10_8_0_seedTab (i : ℕ) : Mass := ML144.getD i (fun _ => 0)
private theorem pk1_26_10_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_8_0.cutWeight 0) i k = pk1_26_10_8_0_seedTab i k := running_eq_table_fast 25 (pk1_26_10_8_0.cutWeight 0) pk1_26_10_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_10_8_0_seedLimit_eq : pk1_26_10_8_0.seedLimit = 1281958653 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_8_0.cutWeight 0) pk1_26_10_8_0.history pk1_26_10_8_0_seedTab pk1_26_10_8_0_seedRun]; decide +kernel
private def pk1_26_10_8_0_pointTab (i : ℕ) : Mass := ML145.getD i (fun _ => 0)
private theorem pk1_26_10_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_8_0.cutWeight 2) i k = pk1_26_10_8_0_pointTab i k := running_eq_table_fast 25 (pk1_26_10_8_0.cutWeight 2) pk1_26_10_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_10_8_0_pointLimit_eq : pk1_26_10_8_0.pointLimit = 776635303800 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_8_0.cutWeight 2) (fun _ => pk1_26_10_8_0.initialMass) pk1_26_10_8_0_pointTab pk1_26_10_8_0_pointRun]; decide +kernel
theorem pk1_26_10_8_0_valid : pk1_26_10_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_10_8_0 W28 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_10_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_10_8_0

section Prof_pk1_26_18_0_0
def pk1_26_18_0_0 : Profile := ⟨HS183, ML357, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk1_26_18_0_0_seedTab (i : ℕ) : Mass := ML358.getD i (fun _ => 0)
private theorem pk1_26_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_0_0.cutWeight 0) i k = pk1_26_18_0_0_seedTab i k := running_eq_table_fast 25 (pk1_26_18_0_0.cutWeight 0) pk1_26_18_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_18_0_0_seedLimit_eq : pk1_26_18_0_0.seedLimit = 1316046779 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_0_0.cutWeight 0) pk1_26_18_0_0.history pk1_26_18_0_0_seedTab pk1_26_18_0_0_seedRun]; decide +kernel
private def pk1_26_18_0_0_pointTab (i : ℕ) : Mass := ML359.getD i (fun _ => 0)
private theorem pk1_26_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_0_0.cutWeight 2) i k = pk1_26_18_0_0_pointTab i k := running_eq_table_fast 25 (pk1_26_18_0_0.cutWeight 2) pk1_26_18_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_18_0_0_pointLimit_eq : pk1_26_18_0_0.pointLimit = 776635303800 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_0_0.cutWeight 2) (fun _ => pk1_26_18_0_0.initialMass) pk1_26_18_0_0_pointTab pk1_26_18_0_0_pointRun]; decide +kernel
theorem pk1_26_18_0_0_valid : pk1_26_18_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_18_0_0 W14 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_18_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_18_0_0

section Prof_pk1_26_18_16_0
def pk1_26_18_16_0 : Profile := ⟨HS184, ML360, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def pk1_26_18_16_0_seedTab (i : ℕ) : Mass := ML361.getD i (fun _ => 0)
private theorem pk1_26_18_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_16_0.cutWeight 0) i k = pk1_26_18_16_0_seedTab i k := running_eq_table_fast 25 (pk1_26_18_16_0.cutWeight 0) pk1_26_18_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_18_16_0_seedLimit_eq : pk1_26_18_16_0.seedLimit = 1316201869 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_16_0.cutWeight 0) pk1_26_18_16_0.history pk1_26_18_16_0_seedTab pk1_26_18_16_0_seedRun]; decide +kernel
private def pk1_26_18_16_0_pointTab (i : ℕ) : Mass := ML362.getD i (fun _ => 0)
private theorem pk1_26_18_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_16_0.cutWeight 2) i k = pk1_26_18_16_0_pointTab i k := running_eq_table_fast 25 (pk1_26_18_16_0.cutWeight 2) pk1_26_18_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_18_16_0_pointLimit_eq : pk1_26_18_16_0.pointLimit = 776635303800 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_16_0.cutWeight 2) (fun _ => pk1_26_18_16_0.initialMass) pk1_26_18_16_0_pointTab pk1_26_18_16_0_pointRun]; decide +kernel
theorem pk1_26_18_16_0_valid : pk1_26_18_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_18_16_0 W14 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_18_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_18_16_0

section Prof_pk1_26_18_18_0
def pk1_26_18_18_0 : Profile := ⟨HS185, ML363, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def pk1_26_18_18_0_seedTab (i : ℕ) : Mass := ML364.getD i (fun _ => 0)
private theorem pk1_26_18_18_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_18_0.cutWeight 0) i k = pk1_26_18_18_0_seedTab i k := running_eq_table_fast 25 (pk1_26_18_18_0.cutWeight 0) pk1_26_18_18_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_18_18_0_seedLimit_eq : pk1_26_18_18_0.seedLimit = 1182627837 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_18_0.cutWeight 0) pk1_26_18_18_0.history pk1_26_18_18_0_seedTab pk1_26_18_18_0_seedRun]; decide +kernel
private def pk1_26_18_18_0_pointTab (i : ℕ) : Mass := ML365.getD i (fun _ => 0)
private theorem pk1_26_18_18_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_18_0.cutWeight 2) i k = pk1_26_18_18_0_pointTab i k := running_eq_table_fast 25 (pk1_26_18_18_0.cutWeight 2) pk1_26_18_18_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_18_18_0_pointLimit_eq : pk1_26_18_18_0.pointLimit = 741212195520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_18_0.cutWeight 2) (fun _ => pk1_26_18_18_0.initialMass) pk1_26_18_18_0_pointTab pk1_26_18_18_0_pointRun]; decide +kernel
theorem pk1_26_18_18_0_valid : pk1_26_18_18_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_18_18_0 W15 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_18_18_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_18_18_0

section Prof_pk1_26_18_2_0
def pk1_26_18_2_0 : Profile := ⟨HS186, ML366, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk1_26_18_2_0_seedTab (i : ℕ) : Mass := ML367.getD i (fun _ => 0)
private theorem pk1_26_18_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_2_0.cutWeight 0) i k = pk1_26_18_2_0_seedTab i k := running_eq_table_fast 25 (pk1_26_18_2_0.cutWeight 0) pk1_26_18_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_18_2_0_seedLimit_eq : pk1_26_18_2_0.seedLimit = 1182472747 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_2_0.cutWeight 0) pk1_26_18_2_0.history pk1_26_18_2_0_seedTab pk1_26_18_2_0_seedRun]; decide +kernel
private def pk1_26_18_2_0_pointTab (i : ℕ) : Mass := ML368.getD i (fun _ => 0)
private theorem pk1_26_18_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_2_0.cutWeight 2) i k = pk1_26_18_2_0_pointTab i k := running_eq_table_fast 25 (pk1_26_18_2_0.cutWeight 2) pk1_26_18_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_18_2_0_pointLimit_eq : pk1_26_18_2_0.pointLimit = 741212195520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_2_0.cutWeight 2) (fun _ => pk1_26_18_2_0.initialMass) pk1_26_18_2_0_pointTab pk1_26_18_2_0_pointRun]; decide +kernel
theorem pk1_26_18_2_0_valid : pk1_26_18_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_18_2_0 W15 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_18_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_18_2_0

section Prof_pk1_26_26_10_0
def pk1_26_26_10_0 : Profile := ⟨HS187, ML369, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk1_26_26_10_0_seedTab (i : ℕ) : Mass := ML180.getD i (fun _ => 0)
private theorem pk1_26_26_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_10_0.cutWeight 0) i k = pk1_26_26_10_0_seedTab i k := running_eq_table_fast 25 (pk1_26_26_10_0.cutWeight 0) pk1_26_26_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_26_10_0_seedLimit_eq : pk1_26_26_10_0.seedLimit = 1150832039 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_10_0.cutWeight 0) pk1_26_26_10_0.history pk1_26_26_10_0_seedTab pk1_26_26_10_0_seedRun]; decide +kernel
private def pk1_26_26_10_0_pointTab (i : ℕ) : Mass := ML181.getD i (fun _ => 0)
private theorem pk1_26_26_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_10_0.cutWeight 2) i k = pk1_26_26_10_0_pointTab i k := running_eq_table_fast 25 (pk1_26_26_10_0.cutWeight 2) pk1_26_26_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_26_10_0_pointLimit_eq : pk1_26_26_10_0.pointLimit = 741212195520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_10_0.cutWeight 2) (fun _ => pk1_26_26_10_0.initialMass) pk1_26_26_10_0_pointTab pk1_26_26_10_0_pointRun]; decide +kernel
theorem pk1_26_26_10_0_valid : pk1_26_26_10_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_26_10_0 W2 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_26_10_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_26_10_0

section Prof_pk1_26_26_18_0
def pk1_26_26_18_0 : Profile := ⟨HS188, ML370, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def pk1_26_26_18_0_seedTab (i : ℕ) : Mass := ML183.getD i (fun _ => 0)
private theorem pk1_26_26_18_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_18_0.cutWeight 0) i k = pk1_26_26_18_0_seedTab i k := running_eq_table_fast 25 (pk1_26_26_18_0.cutWeight 0) pk1_26_26_18_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_26_18_0_seedLimit_eq : pk1_26_26_18_0.seedLimit = 1165358887 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_18_0.cutWeight 0) pk1_26_26_18_0.history pk1_26_26_18_0_seedTab pk1_26_26_18_0_seedRun]; decide +kernel
private def pk1_26_26_18_0_pointTab (i : ℕ) : Mass := ML184.getD i (fun _ => 0)
private theorem pk1_26_26_18_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_18_0.cutWeight 2) i k = pk1_26_26_18_0_pointTab i k := running_eq_table_fast 25 (pk1_26_26_18_0.cutWeight 2) pk1_26_26_18_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_26_18_0_pointLimit_eq : pk1_26_26_18_0.pointLimit = 741212195520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_18_0.cutWeight 2) (fun _ => pk1_26_26_18_0.initialMass) pk1_26_26_18_0_pointTab pk1_26_26_18_0_pointRun]; decide +kernel
theorem pk1_26_26_18_0_valid : pk1_26_26_18_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_26_18_0 W15 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_26_18_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_26_18_0

section Prof_pk1_26_26_24_0
def pk1_26_26_24_0 : Profile := ⟨HS189, ML371, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def pk1_26_26_24_0_seedTab (i : ℕ) : Mass := ML174.getD i (fun _ => 0)
private theorem pk1_26_26_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_24_0.cutWeight 0) i k = pk1_26_26_24_0_seedTab i k := running_eq_table_fast 25 (pk1_26_26_24_0.cutWeight 0) pk1_26_26_24_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_26_24_0_seedLimit_eq : pk1_26_26_24_0.seedLimit = 1282428321 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_24_0.cutWeight 0) pk1_26_26_24_0.history pk1_26_26_24_0_seedTab pk1_26_26_24_0_seedRun]; decide +kernel
private def pk1_26_26_24_0_pointTab (i : ℕ) : Mass := ML175.getD i (fun _ => 0)
private theorem pk1_26_26_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_24_0.cutWeight 2) i k = pk1_26_26_24_0_pointTab i k := running_eq_table_fast 25 (pk1_26_26_24_0.cutWeight 2) pk1_26_26_24_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_26_24_0_pointLimit_eq : pk1_26_26_24_0.pointLimit = 776635303800 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_24_0.cutWeight 2) (fun _ => pk1_26_26_24_0.initialMass) pk1_26_26_24_0_pointTab pk1_26_26_24_0_pointRun]; decide +kernel
theorem pk1_26_26_24_0_valid : pk1_26_26_24_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_26_24_0 W32 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_26_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_26_24_0

section Prof_pk1_26_26_2_0
def pk1_26_26_2_0 : Profile := ⟨HS190, ML372, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk1_26_26_2_0_seedTab (i : ℕ) : Mass := ML180.getD i (fun _ => 0)
private theorem pk1_26_26_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_2_0.cutWeight 0) i k = pk1_26_26_2_0_seedTab i k := running_eq_table_fast 25 (pk1_26_26_2_0.cutWeight 0) pk1_26_26_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_26_2_0_seedLimit_eq : pk1_26_26_2_0.seedLimit = 1165203797 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_2_0.cutWeight 0) pk1_26_26_2_0.history pk1_26_26_2_0_seedTab pk1_26_26_2_0_seedRun]; decide +kernel
private def pk1_26_26_2_0_pointTab (i : ℕ) : Mass := ML181.getD i (fun _ => 0)
private theorem pk1_26_26_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_2_0.cutWeight 2) i k = pk1_26_26_2_0_pointTab i k := running_eq_table_fast 25 (pk1_26_26_2_0.cutWeight 2) pk1_26_26_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_26_2_0_pointLimit_eq : pk1_26_26_2_0.pointLimit = 741212195520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_2_0.cutWeight 2) (fun _ => pk1_26_26_2_0.initialMass) pk1_26_26_2_0_pointTab pk1_26_26_2_0_pointRun]; decide +kernel
theorem pk1_26_26_2_0_valid : pk1_26_26_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_26_2_0 W34 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_26_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_26_2_0

section Prof_pk1_26_26_8_0
def pk1_26_26_8_0 : Profile := ⟨HS191, ML373, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk1_26_26_8_0_seedTab (i : ℕ) : Mass := ML177.getD i (fun _ => 0)
private theorem pk1_26_26_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_8_0.cutWeight 0) i k = pk1_26_26_8_0_seedTab i k := running_eq_table_fast 25 (pk1_26_26_8_0.cutWeight 0) pk1_26_26_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_26_8_0_seedLimit_eq : pk1_26_26_8_0.seedLimit = 1282273231 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_8_0.cutWeight 0) pk1_26_26_8_0.history pk1_26_26_8_0_seedTab pk1_26_26_8_0_seedRun]; decide +kernel
private def pk1_26_26_8_0_pointTab (i : ℕ) : Mass := ML178.getD i (fun _ => 0)
private theorem pk1_26_26_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_8_0.cutWeight 2) i k = pk1_26_26_8_0_pointTab i k := running_eq_table_fast 25 (pk1_26_26_8_0.cutWeight 2) pk1_26_26_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_26_8_0_pointLimit_eq : pk1_26_26_8_0.pointLimit = 776635303800 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_8_0.cutWeight 2) (fun _ => pk1_26_26_8_0.initialMass) pk1_26_26_8_0_pointTab pk1_26_26_8_0_pointRun]; decide +kernel
theorem pk1_26_26_8_0_valid : pk1_26_26_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_26_8_0 W28 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_26_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_26_8_0

section Prof_pk1_26_2_0_0
def pk1_26_2_0_0 : Profile := ⟨HS192, ML374, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def pk1_26_2_0_0_seedTab (i : ℕ) : Mass := ML137.getD i (fun _ => 0)
private theorem pk1_26_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_2_0_0.cutWeight 0) i k = pk1_26_2_0_0_seedTab i k := running_eq_table_fast 25 (pk1_26_2_0_0.cutWeight 0) pk1_26_2_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_2_0_0_seedLimit_eq : pk1_26_2_0_0.seedLimit = 1315732201 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_2_0_0.cutWeight 0) pk1_26_2_0_0.history pk1_26_2_0_0_seedTab pk1_26_2_0_0_seedRun]; decide +kernel
private def pk1_26_2_0_0_pointTab (i : ℕ) : Mass := ML138.getD i (fun _ => 0)
private theorem pk1_26_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_2_0_0.cutWeight 2) i k = pk1_26_2_0_0_pointTab i k := running_eq_table_fast 25 (pk1_26_2_0_0.cutWeight 2) pk1_26_2_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_2_0_0_pointLimit_eq : pk1_26_2_0_0.pointLimit = 776635303800 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_2_0_0.cutWeight 2) (fun _ => pk1_26_2_0_0.initialMass) pk1_26_2_0_0_pointTab pk1_26_2_0_0_pointRun]; decide +kernel
theorem pk1_26_2_0_0_valid : pk1_26_2_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_2_0_0 W27 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_2_0_0

section Prof_pk1_2_2_0_0
def pk1_2_2_0_0 : Profile := ⟨HS193, ML375, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def pk1_2_2_0_0_seedTab (i : ℕ) : Mass := ML376.getD i (fun _ => 0)
private theorem pk1_2_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_0_0.cutWeight 0) i k = pk1_2_2_0_0_seedTab i k := running_eq_table_fast 25 (pk1_2_2_0_0.cutWeight 0) pk1_2_2_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_2_2_0_0_seedLimit_eq : pk1_2_2_0_0.seedLimit = 1409053048 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_2_2_0_0.cutWeight 0) pk1_2_2_0_0.history pk1_2_2_0_0_seedTab pk1_2_2_0_0_seedRun]; decide +kernel
private def pk1_2_2_0_0_pointTab (i : ℕ) : Mass := ML377.getD i (fun _ => 0)
private theorem pk1_2_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_0_0.cutWeight 2) i k = pk1_2_2_0_0_pointTab i k := running_eq_table_fast 25 (pk1_2_2_0_0.cutWeight 2) pk1_2_2_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_2_2_0_0_pointLimit_eq : pk1_2_2_0_0.pointLimit = 776635303800 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_2_2_0_0.cutWeight 2) (fun _ => pk1_2_2_0_0.initialMass) pk1_2_2_0_0_pointTab pk1_2_2_0_0_pointRun]; decide +kernel
theorem pk1_2_2_0_0_valid : pk1_2_2_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_2_2_0_0 W27 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_2_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_2_2_0_0

section Prof_pk1_2_2_2_0
def pk1_2_2_2_0 : Profile := ⟨HS194, ML378, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def pk1_2_2_2_0_seedTab (i : ℕ) : Mass := ML379.getD i (fun _ => 0)
private theorem pk1_2_2_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_2_0.cutWeight 0) i k = pk1_2_2_2_0_seedTab i k := running_eq_table_fast 25 (pk1_2_2_2_0.cutWeight 0) pk1_2_2_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_2_2_2_0_seedLimit_eq : pk1_2_2_2_0.seedLimit = 1275479016 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_2_2_2_0.cutWeight 0) pk1_2_2_2_0.history pk1_2_2_2_0_seedTab pk1_2_2_2_0_seedRun]; decide +kernel
private def pk1_2_2_2_0_pointTab (i : ℕ) : Mass := ML380.getD i (fun _ => 0)
private theorem pk1_2_2_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_2_0.cutWeight 2) i k = pk1_2_2_2_0_pointTab i k := running_eq_table_fast 25 (pk1_2_2_2_0.cutWeight 2) pk1_2_2_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_2_2_2_0_pointLimit_eq : pk1_2_2_2_0.pointLimit = 741212195520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_2_2_2_0.cutWeight 2) (fun _ => pk1_2_2_2_0.initialMass) pk1_2_2_2_0_pointTab pk1_2_2_2_0_pointRun]; decide +kernel
theorem pk1_2_2_2_0_valid : pk1_2_2_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_2_2_2_0 W34 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_2_2_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_2_2_2_0

section Prof_pk1_30_10_0_0
def pk1_30_10_0_0 : Profile := ⟨HS195, ML381, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def pk1_30_10_0_0_seedTab (i : ℕ) : Mass := ML213.getD i (fun _ => 0)
private theorem pk1_30_10_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_0_0.cutWeight 0) i k = pk1_30_10_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_10_0_0.cutWeight 0) pk1_30_10_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_10_0_0_seedLimit_eq : pk1_30_10_0_0.seedLimit = 1260049047 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_0_0.cutWeight 0) pk1_30_10_0_0.history pk1_30_10_0_0_seedTab pk1_30_10_0_0_seedRun]; decide +kernel
private def pk1_30_10_0_0_pointTab (i : ℕ) : Mass := ML214.getD i (fun _ => 0)
private theorem pk1_30_10_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_0_0.cutWeight 2) i k = pk1_30_10_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_10_0_0.cutWeight 2) pk1_30_10_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_10_0_0_pointLimit_eq : pk1_30_10_0_0.pointLimit = 776635303800 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_0_0.cutWeight 2) (fun _ => pk1_30_10_0_0.initialMass) pk1_30_10_0_0_pointTab pk1_30_10_0_0_pointRun]; decide +kernel
theorem pk1_30_10_0_0_valid : pk1_30_10_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_10_0_0 W35 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_10_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_10_0_0

section Prof_pk1_30_10_10_0
def pk1_30_10_10_0 : Profile := ⟨HS196, ML382, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def pk1_30_10_10_0_seedTab (i : ℕ) : Mass := ML383.getD i (fun _ => 0)
private theorem pk1_30_10_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_10_0.cutWeight 0) i k = pk1_30_10_10_0_seedTab i k := running_eq_table_fast 25 (pk1_30_10_10_0.cutWeight 0) pk1_30_10_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_10_10_0_seedLimit_eq : pk1_30_10_10_0.seedLimit = 1116201955 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_10_0.cutWeight 0) pk1_30_10_10_0.history pk1_30_10_10_0_seedTab pk1_30_10_10_0_seedRun]; decide +kernel
private def pk1_30_10_10_0_pointTab (i : ℕ) : Mass := ML384.getD i (fun _ => 0)
private theorem pk1_30_10_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_10_0.cutWeight 2) i k = pk1_30_10_10_0_pointTab i k := running_eq_table_fast 25 (pk1_30_10_10_0.cutWeight 2) pk1_30_10_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_10_10_0_pointLimit_eq : pk1_30_10_10_0.pointLimit = 741212195520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_10_0.cutWeight 2) (fun _ => pk1_30_10_10_0.initialMass) pk1_30_10_10_0_pointTab pk1_30_10_10_0_pointRun]; decide +kernel
theorem pk1_30_10_10_0_valid : pk1_30_10_10_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_10_10_0 W7 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_10_10_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_10_10_0

section Prof_pk1_30_10_2_0
def pk1_30_10_2_0 : Profile := ⟨HS197, ML385, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def pk1_30_10_2_0_seedTab (i : ℕ) : Mass := ML386.getD i (fun _ => 0)
private theorem pk1_30_10_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_2_0.cutWeight 0) i k = pk1_30_10_2_0_seedTab i k := running_eq_table_fast 25 (pk1_30_10_2_0.cutWeight 0) pk1_30_10_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_10_2_0_seedLimit_eq : pk1_30_10_2_0.seedLimit = 1132111455 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_2_0.cutWeight 0) pk1_30_10_2_0.history pk1_30_10_2_0_seedTab pk1_30_10_2_0_seedRun]; decide +kernel
private def pk1_30_10_2_0_pointTab (i : ℕ) : Mass := ML387.getD i (fun _ => 0)
private theorem pk1_30_10_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_2_0.cutWeight 2) i k = pk1_30_10_2_0_pointTab i k := running_eq_table_fast 25 (pk1_30_10_2_0.cutWeight 2) pk1_30_10_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_10_2_0_pointLimit_eq : pk1_30_10_2_0.pointLimit = 741212195520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_2_0.cutWeight 2) (fun _ => pk1_30_10_2_0.initialMass) pk1_30_10_2_0_pointTab pk1_30_10_2_0_pointRun]; decide +kernel
theorem pk1_30_10_2_0_valid : pk1_30_10_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_10_2_0 W36 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_10_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_10_2_0

end
end Koala6978.Band78A1.WideProfiles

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

section Prof_pk1_30_10_8_0
def pk1_30_10_8_0 : Profile := ⟨HS198, ML388, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def pk1_30_10_8_0_seedTab (i : ℕ) : Mass := ML217.getD i (fun _ => 0)
private theorem pk1_30_10_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_8_0.cutWeight 0) i k = pk1_30_10_8_0_seedTab i k := running_eq_table_fast 25 (pk1_30_10_8_0.cutWeight 0) pk1_30_10_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_10_8_0_seedLimit_eq : pk1_30_10_8_0.seedLimit = 1244139547 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_8_0.cutWeight 0) pk1_30_10_8_0.history pk1_30_10_8_0_seedTab pk1_30_10_8_0_seedRun]; decide +kernel
private def pk1_30_10_8_0_pointTab (i : ℕ) : Mass := ML218.getD i (fun _ => 0)
private theorem pk1_30_10_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_8_0.cutWeight 2) i k = pk1_30_10_8_0_pointTab i k := running_eq_table_fast 25 (pk1_30_10_8_0.cutWeight 2) pk1_30_10_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_10_8_0_pointLimit_eq : pk1_30_10_8_0.pointLimit = 776635303800 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_8_0.cutWeight 2) (fun _ => pk1_30_10_8_0.initialMass) pk1_30_10_8_0_pointTab pk1_30_10_8_0_pointRun]; decide +kernel
theorem pk1_30_10_8_0_valid : pk1_30_10_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_10_8_0 W9 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_10_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_10_8_0

section Prof_pk1_30_12_12_0
def pk1_30_12_12_0 : Profile := ⟨HS199, ML389, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def pk1_30_12_12_0_seedTab (i : ℕ) : Mass := ML207.getD i (fun _ => 0)
private theorem pk1_30_12_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_12_12_0.cutWeight 0) i k = pk1_30_12_12_0_seedTab i k := running_eq_table_fast 25 (pk1_30_12_12_0.cutWeight 0) pk1_30_12_12_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_12_12_0_seedLimit_eq : pk1_30_12_12_0.seedLimit = 1349726650 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_12_12_0.cutWeight 0) pk1_30_12_12_0.history pk1_30_12_12_0_seedTab pk1_30_12_12_0_seedRun]; decide +kernel
private def pk1_30_12_12_0_pointTab (i : ℕ) : Mass := ML208.getD i (fun _ => 0)
private theorem pk1_30_12_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_12_12_0.cutWeight 2) i k = pk1_30_12_12_0_pointTab i k := running_eq_table_fast 25 (pk1_30_12_12_0.cutWeight 2) pk1_30_12_12_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_12_12_0_pointLimit_eq : pk1_30_12_12_0.pointLimit = 810648393960 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_12_12_0.cutWeight 2) (fun _ => pk1_30_12_12_0.initialMass) pk1_30_12_12_0_pointTab pk1_30_12_12_0_pointRun]; decide +kernel
theorem pk1_30_12_12_0_valid : pk1_30_12_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_12_12_0 W11 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_12_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_12_12_0

section Prof_pk1_30_14_12_0
def pk1_30_14_12_0 : Profile := ⟨HS200, ML390, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def pk1_30_14_12_0_seedTab (i : ℕ) : Mass := ML391.getD i (fun _ => 0)
private theorem pk1_30_14_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_12_0.cutWeight 0) i k = pk1_30_14_12_0_seedTab i k := running_eq_table_fast 25 (pk1_30_14_12_0.cutWeight 0) pk1_30_14_12_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_14_12_0_seedLimit_eq : pk1_30_14_12_0.seedLimit = 1223691155 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_12_0.cutWeight 0) pk1_30_14_12_0.history pk1_30_14_12_0_seedTab pk1_30_14_12_0_seedRun]; decide +kernel
private def pk1_30_14_12_0_pointTab (i : ℕ) : Mass := ML392.getD i (fun _ => 0)
private theorem pk1_30_14_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_12_0.cutWeight 2) i k = pk1_30_14_12_0_pointTab i k := running_eq_table_fast 25 (pk1_30_14_12_0.cutWeight 2) pk1_30_14_12_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_14_12_0_pointLimit_eq : pk1_30_14_12_0.pointLimit = 776635303800 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_12_0.cutWeight 2) (fun _ => pk1_30_14_12_0.initialMass) pk1_30_14_12_0_pointTab pk1_30_14_12_0_pointRun]; decide +kernel
theorem pk1_30_14_12_0_valid : pk1_30_14_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_14_12_0 W9 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_14_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_14_12_0

section Prof_pk1_30_14_4_0
def pk1_30_14_4_0 : Profile := ⟨HS201, ML393, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def pk1_30_14_4_0_seedTab (i : ℕ) : Mass := ML394.getD i (fun _ => 0)
private theorem pk1_30_14_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_4_0.cutWeight 0) i k = pk1_30_14_4_0_seedTab i k := running_eq_table_fast 25 (pk1_30_14_4_0.cutWeight 0) pk1_30_14_4_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_14_4_0_seedLimit_eq : pk1_30_14_4_0.seedLimit = 1243011127 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_4_0.cutWeight 0) pk1_30_14_4_0.history pk1_30_14_4_0_seedTab pk1_30_14_4_0_seedRun]; decide +kernel
private def pk1_30_14_4_0_pointTab (i : ℕ) : Mass := ML395.getD i (fun _ => 0)
private theorem pk1_30_14_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_4_0.cutWeight 2) i k = pk1_30_14_4_0_pointTab i k := running_eq_table_fast 25 (pk1_30_14_4_0.cutWeight 2) pk1_30_14_4_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_14_4_0_pointLimit_eq : pk1_30_14_4_0.pointLimit = 776635303800 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_4_0.cutWeight 2) (fun _ => pk1_30_14_4_0.initialMass) pk1_30_14_4_0_pointTab pk1_30_14_4_0_pointRun]; decide +kernel
theorem pk1_30_14_4_0_valid : pk1_30_14_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_14_4_0 W35 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_14_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_14_4_0

section Prof_pk1_30_14_8_0
def pk1_30_14_8_0 : Profile := ⟨HS202, ML396, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def pk1_30_14_8_0_seedTab (i : ℕ) : Mass := ML391.getD i (fun _ => 0)
private theorem pk1_30_14_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_8_0.cutWeight 0) i k = pk1_30_14_8_0_seedTab i k := running_eq_table_fast 25 (pk1_30_14_8_0.cutWeight 0) pk1_30_14_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_14_8_0_seedLimit_eq : pk1_30_14_8_0.seedLimit = 1228051015 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_8_0.cutWeight 0) pk1_30_14_8_0.history pk1_30_14_8_0_seedTab pk1_30_14_8_0_seedRun]; decide +kernel
private def pk1_30_14_8_0_pointTab (i : ℕ) : Mass := ML392.getD i (fun _ => 0)
private theorem pk1_30_14_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_8_0.cutWeight 2) i k = pk1_30_14_8_0_pointTab i k := running_eq_table_fast 25 (pk1_30_14_8_0.cutWeight 2) pk1_30_14_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_14_8_0_pointLimit_eq : pk1_30_14_8_0.pointLimit = 776635303800 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_8_0.cutWeight 2) (fun _ => pk1_30_14_8_0.initialMass) pk1_30_14_8_0_pointTab pk1_30_14_8_0_pointRun]; decide +kernel
theorem pk1_30_14_8_0_valid : pk1_30_14_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_14_8_0 W9 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_14_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_14_8_0

section Prof_pk1_30_18_0_0
def pk1_30_18_0_0 : Profile := ⟨HS203, ML397, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk1_30_18_0_0_seedTab (i : ℕ) : Mass := ML236.getD i (fun _ => 0)
private theorem pk1_30_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_0_0.cutWeight 0) i k = pk1_30_18_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_18_0_0.cutWeight 0) pk1_30_18_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_18_0_0_seedLimit_eq : pk1_30_18_0_0.seedLimit = 1277542087 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_0_0.cutWeight 0) pk1_30_18_0_0.history pk1_30_18_0_0_seedTab pk1_30_18_0_0_seedRun]; decide +kernel
private def pk1_30_18_0_0_pointTab (i : ℕ) : Mass := ML237.getD i (fun _ => 0)
private theorem pk1_30_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_0_0.cutWeight 2) i k = pk1_30_18_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_18_0_0.cutWeight 2) pk1_30_18_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_18_0_0_pointLimit_eq : pk1_30_18_0_0.pointLimit = 776635303800 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_0_0.cutWeight 2) (fun _ => pk1_30_18_0_0.initialMass) pk1_30_18_0_0_pointTab pk1_30_18_0_0_pointRun]; decide +kernel
theorem pk1_30_18_0_0_valid : pk1_30_18_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_18_0_0 W37 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_18_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_18_0_0

section Prof_pk1_30_18_16_0
def pk1_30_18_16_0 : Profile := ⟨HS204, ML398, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def pk1_30_18_16_0_seedTab (i : ℕ) : Mass := ML239.getD i (fun _ => 0)
private theorem pk1_30_18_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_16_0.cutWeight 0) i k = pk1_30_18_16_0_seedTab i k := running_eq_table_fast 25 (pk1_30_18_16_0.cutWeight 0) pk1_30_18_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_18_16_0_seedLimit_eq : pk1_30_18_16_0.seedLimit = 1277697177 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_16_0.cutWeight 0) pk1_30_18_16_0.history pk1_30_18_16_0_seedTab pk1_30_18_16_0_seedRun]; decide +kernel
private def pk1_30_18_16_0_pointTab (i : ℕ) : Mass := ML240.getD i (fun _ => 0)
private theorem pk1_30_18_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_16_0.cutWeight 2) i k = pk1_30_18_16_0_pointTab i k := running_eq_table_fast 25 (pk1_30_18_16_0.cutWeight 2) pk1_30_18_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_18_16_0_pointLimit_eq : pk1_30_18_16_0.pointLimit = 776635303800 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_16_0.cutWeight 2) (fun _ => pk1_30_18_16_0.initialMass) pk1_30_18_16_0_pointTab pk1_30_18_16_0_pointRun]; decide +kernel
theorem pk1_30_18_16_0_valid : pk1_30_18_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_18_16_0 W37 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_18_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_18_16_0

section Prof_pk1_30_18_2_0
def pk1_30_18_2_0 : Profile := ⟨HS205, ML399, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk1_30_18_2_0_seedTab (i : ℕ) : Mass := ML244.getD i (fun _ => 0)
private theorem pk1_30_18_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_2_0.cutWeight 0) i k = pk1_30_18_2_0_seedTab i k := running_eq_table_fast 25 (pk1_30_18_2_0.cutWeight 0) pk1_30_18_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_18_2_0_seedLimit_eq : pk1_30_18_2_0.seedLimit = 1149604495 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_2_0.cutWeight 0) pk1_30_18_2_0.history pk1_30_18_2_0_seedTab pk1_30_18_2_0_seedRun]; decide +kernel
private def pk1_30_18_2_0_pointTab (i : ℕ) : Mass := ML245.getD i (fun _ => 0)
private theorem pk1_30_18_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_2_0.cutWeight 2) i k = pk1_30_18_2_0_pointTab i k := running_eq_table_fast 25 (pk1_30_18_2_0.cutWeight 2) pk1_30_18_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_18_2_0_pointLimit_eq : pk1_30_18_2_0.pointLimit = 741212195520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_2_0.cutWeight 2) (fun _ => pk1_30_18_2_0.initialMass) pk1_30_18_2_0_pointTab pk1_30_18_2_0_pointRun]; decide +kernel
theorem pk1_30_18_2_0_valid : pk1_30_18_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_18_2_0 W38 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_18_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_18_2_0

section Prof_pk1_30_22_16_0
def pk1_30_22_16_0 : Profile := ⟨HS206, ML400, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def pk1_30_22_16_0_seedTab (i : ℕ) : Mass := ML401.getD i (fun _ => 0)
private theorem pk1_30_22_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_22_16_0.cutWeight 0) i k = pk1_30_22_16_0_seedTab i k := running_eq_table_fast 25 (pk1_30_22_16_0.cutWeight 0) pk1_30_22_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_22_16_0_seedLimit_eq : pk1_30_22_16_0.seedLimit = 1265207373 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_22_16_0.cutWeight 0) pk1_30_22_16_0.history pk1_30_22_16_0_seedTab pk1_30_22_16_0_seedRun]; decide +kernel
private def pk1_30_22_16_0_pointTab (i : ℕ) : Mass := ML402.getD i (fun _ => 0)
private theorem pk1_30_22_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_22_16_0.cutWeight 2) i k = pk1_30_22_16_0_pointTab i k := running_eq_table_fast 25 (pk1_30_22_16_0.cutWeight 2) pk1_30_22_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_22_16_0_pointLimit_eq : pk1_30_22_16_0.pointLimit = 776635303800 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_22_16_0.cutWeight 2) (fun _ => pk1_30_22_16_0.initialMass) pk1_30_22_16_0_pointTab pk1_30_22_16_0_pointRun]; decide +kernel
theorem pk1_30_22_16_0_valid : pk1_30_22_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_22_16_0 W37 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_22_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_22_16_0

section Prof_pk1_30_24_0_0
def pk1_30_24_0_0 : Profile := ⟨HS207, ML403, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk1_30_24_0_0_seedTab (i : ℕ) : Mass := ML251.getD i (fun _ => 0)
private theorem pk1_30_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_24_0_0.cutWeight 0) i k = pk1_30_24_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_24_0_0.cutWeight 0) pk1_30_24_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_24_0_0_seedLimit_eq : pk1_30_24_0_0.seedLimit = 1373468872 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_24_0_0.cutWeight 0) pk1_30_24_0_0.history pk1_30_24_0_0_seedTab pk1_30_24_0_0_seedRun]; decide +kernel
private def pk1_30_24_0_0_pointTab (i : ℕ) : Mass := ML252.getD i (fun _ => 0)
private theorem pk1_30_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_24_0_0.cutWeight 2) i k = pk1_30_24_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_24_0_0.cutWeight 2) pk1_30_24_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_24_0_0_pointLimit_eq : pk1_30_24_0_0.pointLimit = 810648393960 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_24_0_0.cutWeight 2) (fun _ => pk1_30_24_0_0.initialMass) pk1_30_24_0_0_pointTab pk1_30_24_0_0_pointRun]; decide +kernel
theorem pk1_30_24_0_0_valid : pk1_30_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_24_0_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_24_0_0

section Prof_pk1_30_26_0_0
def pk1_30_26_0_0 : Profile := ⟨HS208, ML404, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk1_30_26_0_0_seedTab (i : ℕ) : Mass := ML405.getD i (fun _ => 0)
private theorem pk1_30_26_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_0_0.cutWeight 0) i k = pk1_30_26_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_0_0.cutWeight 0) pk1_30_26_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_0_0_seedLimit_eq : pk1_30_26_0_0.seedLimit = 1260363625 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_0_0.cutWeight 0) pk1_30_26_0_0.history pk1_30_26_0_0_seedTab pk1_30_26_0_0_seedRun]; decide +kernel
private def pk1_30_26_0_0_pointTab (i : ℕ) : Mass := ML406.getD i (fun _ => 0)
private theorem pk1_30_26_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_0_0.cutWeight 2) i k = pk1_30_26_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_0_0.cutWeight 2) pk1_30_26_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_0_0_pointLimit_eq : pk1_30_26_0_0.pointLimit = 776635303800 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_0_0.cutWeight 2) (fun _ => pk1_30_26_0_0.initialMass) pk1_30_26_0_0_pointTab pk1_30_26_0_0_pointRun]; decide +kernel
theorem pk1_30_26_0_0_valid : pk1_30_26_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_0_0 W35 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_0_0

section Prof_pk1_30_26_10_0
def pk1_30_26_10_0 : Profile := ⟨HS209, ML407, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk1_30_26_10_0_seedTab (i : ℕ) : Mass := ML408.getD i (fun _ => 0)
private theorem pk1_30_26_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_10_0.cutWeight 0) i k = pk1_30_26_10_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_10_0.cutWeight 0) pk1_30_26_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_10_0_seedLimit_eq : pk1_30_26_10_0.seedLimit = 1116516533 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_10_0.cutWeight 0) pk1_30_26_10_0.history pk1_30_26_10_0_seedTab pk1_30_26_10_0_seedRun]; decide +kernel
private def pk1_30_26_10_0_pointTab (i : ℕ) : Mass := ML409.getD i (fun _ => 0)
private theorem pk1_30_26_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_10_0.cutWeight 2) i k = pk1_30_26_10_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_10_0.cutWeight 2) pk1_30_26_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_10_0_pointLimit_eq : pk1_30_26_10_0.pointLimit = 741212195520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_10_0.cutWeight 2) (fun _ => pk1_30_26_10_0.initialMass) pk1_30_26_10_0_pointTab pk1_30_26_10_0_pointRun]; decide +kernel
theorem pk1_30_26_10_0_valid : pk1_30_26_10_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_10_0 W7 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_10_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_10_0

section Prof_pk1_30_26_16_0
def pk1_30_26_16_0 : Profile := ⟨HS210, ML410, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def pk1_30_26_16_0_seedTab (i : ℕ) : Mass := ML411.getD i (fun _ => 0)
private theorem pk1_30_26_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_16_0.cutWeight 0) i k = pk1_30_26_16_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_16_0.cutWeight 0) pk1_30_26_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_16_0_seedLimit_eq : pk1_30_26_16_0.seedLimit = 1260518715 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_16_0.cutWeight 0) pk1_30_26_16_0.history pk1_30_26_16_0_seedTab pk1_30_26_16_0_seedRun]; decide +kernel
private def pk1_30_26_16_0_pointTab (i : ℕ) : Mass := ML412.getD i (fun _ => 0)
private theorem pk1_30_26_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_16_0.cutWeight 2) i k = pk1_30_26_16_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_16_0.cutWeight 2) pk1_30_26_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_16_0_pointLimit_eq : pk1_30_26_16_0.pointLimit = 776635303800 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_16_0.cutWeight 2) (fun _ => pk1_30_26_16_0.initialMass) pk1_30_26_16_0_pointTab pk1_30_26_16_0_pointRun]; decide +kernel
theorem pk1_30_26_16_0_valid : pk1_30_26_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_16_0 W37 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_16_0

section Prof_pk1_30_26_24_0
def pk1_30_26_24_0 : Profile := ⟨HS211, ML413, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def pk1_30_26_24_0_seedTab (i : ℕ) : Mass := ML258.getD i (fun _ => 0)
private theorem pk1_30_26_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_24_0.cutWeight 0) i k = pk1_30_26_24_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_24_0.cutWeight 0) pk1_30_26_24_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_24_0_seedLimit_eq : pk1_30_26_24_0.seedLimit = 1244609215 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_24_0.cutWeight 0) pk1_30_26_24_0.history pk1_30_26_24_0_seedTab pk1_30_26_24_0_seedRun]; decide +kernel
private def pk1_30_26_24_0_pointTab (i : ℕ) : Mass := ML259.getD i (fun _ => 0)
private theorem pk1_30_26_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_24_0.cutWeight 2) i k = pk1_30_26_24_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_24_0.cutWeight 2) pk1_30_26_24_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_24_0_pointLimit_eq : pk1_30_26_24_0.pointLimit = 776635303800 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_24_0.cutWeight 2) (fun _ => pk1_30_26_24_0.initialMass) pk1_30_26_24_0_pointTab pk1_30_26_24_0_pointRun]; decide +kernel
theorem pk1_30_26_24_0_valid : pk1_30_26_24_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_24_0 W35 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_24_0

section Prof_pk1_30_26_26_0
def pk1_30_26_26_0 : Profile := ⟨HS212, ML414, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def pk1_30_26_26_0_seedTab (i : ℕ) : Mass := ML415.getD i (fun _ => 0)
private theorem pk1_30_26_26_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_26_0.cutWeight 0) i k = pk1_30_26_26_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_26_0.cutWeight 0) pk1_30_26_26_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_26_0_seedLimit_eq : pk1_30_26_26_0.seedLimit = 1116671623 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_26_0.cutWeight 0) pk1_30_26_26_0.history pk1_30_26_26_0_seedTab pk1_30_26_26_0_seedRun]; decide +kernel
private def pk1_30_26_26_0_pointTab (i : ℕ) : Mass := ML416.getD i (fun _ => 0)
private theorem pk1_30_26_26_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_26_0.cutWeight 2) i k = pk1_30_26_26_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_26_0.cutWeight 2) pk1_30_26_26_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_26_0_pointLimit_eq : pk1_30_26_26_0.pointLimit = 741212195520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_26_0.cutWeight 2) (fun _ => pk1_30_26_26_0.initialMass) pk1_30_26_26_0_pointTab pk1_30_26_26_0_pointRun]; decide +kernel
theorem pk1_30_26_26_0_valid : pk1_30_26_26_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_26_0 W36 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_26_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_26_0

section Prof_pk1_30_26_2_0
def pk1_30_26_2_0 : Profile := ⟨HS213, ML417, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk1_30_26_2_0_seedTab (i : ℕ) : Mass := ML261.getD i (fun _ => 0)
private theorem pk1_30_26_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_2_0.cutWeight 0) i k = pk1_30_26_2_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_2_0.cutWeight 0) pk1_30_26_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_2_0_seedLimit_eq : pk1_30_26_2_0.seedLimit = 1132426033 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_2_0.cutWeight 0) pk1_30_26_2_0.history pk1_30_26_2_0_seedTab pk1_30_26_2_0_seedRun]; decide +kernel
private def pk1_30_26_2_0_pointTab (i : ℕ) : Mass := ML262.getD i (fun _ => 0)
private theorem pk1_30_26_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_2_0.cutWeight 2) i k = pk1_30_26_2_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_2_0.cutWeight 2) pk1_30_26_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_2_0_pointLimit_eq : pk1_30_26_2_0.pointLimit = 741212195520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_2_0.cutWeight 2) (fun _ => pk1_30_26_2_0.initialMass) pk1_30_26_2_0_pointTab pk1_30_26_2_0_pointRun]; decide +kernel
theorem pk1_30_26_2_0_valid : pk1_30_26_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_2_0 W36 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_2_0

section Prof_pk1_30_26_8_0
def pk1_30_26_8_0 : Profile := ⟨HS214, ML418, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk1_30_26_8_0_seedTab (i : ℕ) : Mass := ML264.getD i (fun _ => 0)
private theorem pk1_30_26_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_8_0.cutWeight 0) i k = pk1_30_26_8_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_8_0.cutWeight 0) pk1_30_26_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_8_0_seedLimit_eq : pk1_30_26_8_0.seedLimit = 1244454125 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_8_0.cutWeight 0) pk1_30_26_8_0.history pk1_30_26_8_0_seedTab pk1_30_26_8_0_seedRun]; decide +kernel
private def pk1_30_26_8_0_pointTab (i : ℕ) : Mass := ML265.getD i (fun _ => 0)
private theorem pk1_30_26_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_8_0.cutWeight 2) i k = pk1_30_26_8_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_8_0.cutWeight 2) pk1_30_26_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_8_0_pointLimit_eq : pk1_30_26_8_0.pointLimit = 776635303800 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_8_0.cutWeight 2) (fun _ => pk1_30_26_8_0.initialMass) pk1_30_26_8_0_pointTab pk1_30_26_8_0_pointRun]; decide +kernel
theorem pk1_30_26_8_0_valid : pk1_30_26_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_8_0 W9 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_8_0

section Prof_pk1_30_2_0_0
def pk1_30_2_0_0 : Profile := ⟨HS215, ML419, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def pk1_30_2_0_0_seedTab (i : ℕ) : Mass := ML293.getD i (fun _ => 0)
private theorem pk1_30_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_2_0_0.cutWeight 0) i k = pk1_30_2_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_2_0_0.cutWeight 0) pk1_30_2_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_2_0_0_seedLimit_eq : pk1_30_2_0_0.seedLimit = 1277227509 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_2_0_0.cutWeight 0) pk1_30_2_0_0.history pk1_30_2_0_0_seedTab pk1_30_2_0_0_seedRun]; decide +kernel
private def pk1_30_2_0_0_pointTab (i : ℕ) : Mass := ML294.getD i (fun _ => 0)
private theorem pk1_30_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_2_0_0.cutWeight 2) i k = pk1_30_2_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_2_0_0.cutWeight 2) pk1_30_2_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_2_0_0_pointLimit_eq : pk1_30_2_0_0.pointLimit = 776635303800 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_2_0_0.cutWeight 2) (fun _ => pk1_30_2_0_0.initialMass) pk1_30_2_0_0_pointTab pk1_30_2_0_0_pointRun]; decide +kernel
theorem pk1_30_2_0_0_valid : pk1_30_2_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_2_0_0 W35 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_2_0_0

section Prof_pk1_30_2_2_0
def pk1_30_2_2_0 : Profile := ⟨HS216, ML420, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def pk1_30_2_2_0_seedTab (i : ℕ) : Mass := ML297.getD i (fun _ => 0)
private theorem pk1_30_2_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_2_2_0.cutWeight 0) i k = pk1_30_2_2_0_seedTab i k := running_eq_table_fast 25 (pk1_30_2_2_0.cutWeight 0) pk1_30_2_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_2_2_0_seedLimit_eq : pk1_30_2_2_0.seedLimit = 1149289917 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_2_2_0.cutWeight 0) pk1_30_2_2_0.history pk1_30_2_2_0_seedTab pk1_30_2_2_0_seedRun]; decide +kernel
private def pk1_30_2_2_0_pointTab (i : ℕ) : Mass := ML298.getD i (fun _ => 0)
private theorem pk1_30_2_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_2_2_0.cutWeight 2) i k = pk1_30_2_2_0_pointTab i k := running_eq_table_fast 25 (pk1_30_2_2_0.cutWeight 2) pk1_30_2_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_2_2_0_pointLimit_eq : pk1_30_2_2_0.pointLimit = 741212195520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_2_2_0.cutWeight 2) (fun _ => pk1_30_2_2_0.initialMass) pk1_30_2_2_0_pointTab pk1_30_2_2_0_pointRun]; decide +kernel
theorem pk1_30_2_2_0_valid : pk1_30_2_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_2_2_0 W36 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_2_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_2_2_0

section Prof_pk1_30_30_0_0
def pk1_30_30_0_0 : Profile := ⟨HS217, ML421, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk1_30_30_0_0_seedTab (i : ℕ) : Mass := ML267.getD i (fun _ => 0)
private theorem pk1_30_30_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_0_0.cutWeight 0) i k = pk1_30_30_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_0_0.cutWeight 0) pk1_30_30_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_0_0_seedLimit_eq : pk1_30_30_0_0.seedLimit = 1247563837 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_0_0.cutWeight 0) pk1_30_30_0_0.history pk1_30_30_0_0_seedTab pk1_30_30_0_0_seedRun]; decide +kernel
private def pk1_30_30_0_0_pointTab (i : ℕ) : Mass := ML268.getD i (fun _ => 0)
private theorem pk1_30_30_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_0_0.cutWeight 2) i k = pk1_30_30_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_0_0.cutWeight 2) pk1_30_30_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_0_0_pointLimit_eq : pk1_30_30_0_0.pointLimit = 776635303800 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_0_0.cutWeight 2) (fun _ => pk1_30_30_0_0.initialMass) pk1_30_30_0_0_pointTab pk1_30_30_0_0_pointRun]; decide +kernel
theorem pk1_30_30_0_0_valid : pk1_30_30_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_0_0 W35 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_0_0

section Prof_pk1_30_30_10_0
def pk1_30_30_10_0 : Profile := ⟨HS218, ML422, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk1_30_30_10_0_seedTab (i : ℕ) : Mass := ML270.getD i (fun _ => 0)
private theorem pk1_30_30_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_10_0.cutWeight 0) i k = pk1_30_30_10_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_10_0.cutWeight 0) pk1_30_30_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_10_0_seedLimit_eq : pk1_30_30_10_0.seedLimit = 1099462301 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_10_0.cutWeight 0) pk1_30_30_10_0.history pk1_30_30_10_0_seedTab pk1_30_30_10_0_seedRun]; decide +kernel
private def pk1_30_30_10_0_pointTab (i : ℕ) : Mass := ML271.getD i (fun _ => 0)
private theorem pk1_30_30_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_10_0.cutWeight 2) i k = pk1_30_30_10_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_10_0.cutWeight 2) pk1_30_30_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_10_0_pointLimit_eq : pk1_30_30_10_0.pointLimit = 741212195520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_10_0.cutWeight 2) (fun _ => pk1_30_30_10_0.initialMass) pk1_30_30_10_0_pointTab pk1_30_30_10_0_pointRun]; decide +kernel
theorem pk1_30_30_10_0_valid : pk1_30_30_10_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_10_0 W7 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_10_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_10_0

section Prof_pk1_30_30_12_0
def pk1_30_30_12_0 : Profile := ⟨HS219, ML423, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk1_30_30_12_0_seedTab (i : ℕ) : Mass := ML424.getD i (fun _ => 0)
private theorem pk1_30_30_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_12_0.cutWeight 0) i k = pk1_30_30_12_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_12_0.cutWeight 0) pk1_30_30_12_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_12_0_seedLimit_eq : pk1_30_30_12_0.seedLimit = 1224005733 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_12_0.cutWeight 0) pk1_30_30_12_0.history pk1_30_30_12_0_seedTab pk1_30_30_12_0_seedRun]; decide +kernel
private def pk1_30_30_12_0_pointTab (i : ℕ) : Mass := ML425.getD i (fun _ => 0)
private theorem pk1_30_30_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_12_0.cutWeight 2) i k = pk1_30_30_12_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_12_0.cutWeight 2) pk1_30_30_12_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_12_0_pointLimit_eq : pk1_30_30_12_0.pointLimit = 776635303800 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_12_0.cutWeight 2) (fun _ => pk1_30_30_12_0.initialMass) pk1_30_30_12_0_pointTab pk1_30_30_12_0_pointRun]; decide +kernel
theorem pk1_30_30_12_0_valid : pk1_30_30_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_12_0 W9 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_12_0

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
private def vx2:Vec:=![1032521344331,87647904617,15551151904,488401234]
private def vx3:Vec:=![308363763001,33952894410,2414065640,317616893]
private def vx4:Vec:=![25641829913,23328747909,1141339892,379893564]
private def vx5:Vec:=![133681522815,37361075810,0,333890205]
private def vx6:Vec:=![195455276147,63064012932,0,525739630]
private def vx7:Vec:=![1032521388793,87647928543,15551151613,488400481]
private def vx8:Vec:=![1032521267966,87647904617,15551151904,488401352]
private def vx9:Vec:=![1032521267968,87647904617,15551151905,488401291]
private def vx10:Vec:=![1032521344331,87647904617,15551151904,488400999]
private def vx11:Vec:=![635935335964,51513251478,12004901819,249721277]
private def vx12:Vec:=![24282261553196,215265965476,0,0]
private def vx13:Vec:=![1032521344331,87647904617,15551151903,488401234]
private def vx14:Vec:=![1032521267967,87647904617,15551151649,488400655]
private def vx15:Vec:=![1032521301950,87647904617,15551151714,488400507]
private def vx16:Vec:=![1032521267967,87647904617,15551151505,488400352]
private def vx17:Vec:=![1032521344332,87647904617,15551151903,488401235]
private def vx18:Vec:=![1032521267966,87647941213,15551151902,488400489]
private def vx19:Vec:=![1032521344331,87647904617,15551151903,488400999]
private def vx20:Vec:=![585363813137,51513487354,11046669222,249721465]
private def vx21:Vec:=![1338519965038,95737736321,16617081554,456014154]
private def vx22:Vec:=![1032521344332,87647904617,15551151904,488400998]
private def vx23:Vec:=![1032521267966,87647904617,15551151650,488400654]
private def vx24:Vec:=![1032521301950,87647904617,15551151714,488400276]
private def vx25:Vec:=![1032521301948,87647904617,15551151714,488400276]
private def vx26:Vec:=![1338519965038,95737736321,16617081510,456013817]
private def vx27:Vec:=![1032521267965,87647904617,15551151619,488400660]
private def vx28:Vec:=![1032521267966,87647904617,15551151741,488401182]
private def vx29:Vec:=![1032521267966,87647904617,15551151520,488400352]
private def vx30:Vec:=![1032521267965,87647904617,15551151621,488401361]
private def vx31:Vec:=![718212128717,77543462707,14326504736,532028952]
private def vx32:Vec:=![718212124400,77543387789,14326504830,532029271]
private def vx33:Vec:=![718212124400,77543387789,14326504534,532028552]
private def vx34:Vec:=![718212128287,77543387789,14326504857,532028408]
private def vx35:Vec:=![718212128782,77543387789,14326504868,532028409]
private def vx36:Vec:=![1240277826965,87647904617,15551151904,488401234]
private def vx37:Vec:=![1211761180967,87647904617,15551151904,488401234]
private def vx38:Vec:=![718212139531,77543387789,14326504533,532028552]
private def vx39:Vec:=![718212128782,77543387789,14326504858,532028409]
private def vx40:Vec:=![718212128782,77543387789,14326504489,532028191]
private def vx41:Vec:=![718212139531,77543387789,14326504496,532028672]
private def vx42:Vec:=![1032521267966,87647904617,15551151520,488400659]
private def vx43:Vec:=![718212132174,77543387789,14326504858,532029142]
private def vx44:Vec:=![0,4066581045,0,171145470]
private def vx45:Vec:=![0,361068772691,0,0]
private def vx46:Vec:=![585363842949,51513339612,11046669530,249722045]
private def vx47:Vec:=![24732343923641,0,0,0]
private def vx48:Vec:=![718212133859,77543387789,14326504506,532028818]
private def vx49:Vec:=![585363811677,51513487353,11046669337,249721349]
private def vx50:Vec:=![718212133859,77543387789,14326504433,532028453]
private def vx51:Vec:=![0,0,0,1273472933]
private def vx52:Vec:=![0,0,0,1019346837]
private def vx53:Vec:=![718212133858,77543387789,14326504396,532028327]
private def vx54:Vec:=![585363813384,51513487353,11046669221,249721464]
private def vx55:Vec:=![585363813149,51513487353,11046669243,249721354]
private def vx56:Vec:=![1032521344331,87647904617,15947329086,488401234]
private def vx57:Vec:=![718212133858,77543387789,14326504433,532028453]
private def vx58:Vec:=![308363763000,33952894410,2414065640,317616893]
private def vx59:Vec:=![24732343923641,220890702874,0,0]
private def vx60:Vec:=![718212133859,77543387789,14326504345,532028447]
private def vx61:Vec:=![16982449788805,0,0,0]
private def vx62:Vec:=![24615451164691,0,0,0]
private def vx63:Vec:=![24615451164691,198966336033,0,0]
private def vx64:Vec:=![1032521267967,87647904617,15551151492,488401361]
private def vx65:Vec:=![718212128717,77543406038,14326504420,532028377]
private def vx66:Vec:=![0,0,0,1135446876]
private def vx67:Vec:=![16907999857001,270653930373,0,0]
private def vx68:Vec:=![1997651909951,122903807368,34486940132,409996364]
private def vx69:Vec:=![1416134715,21031497789,0,283057177]
private def rt0:Nat×Nat:=(170456489,1529432)
private def rt1:Nat×Nat:=(146945252,1797921)
private def rt2:Nat×Nat:=(202924386,1260521)
private def rt3:Nat×Nat:=(93120600,2924548)
private def rt4:Nat×Nat:=(129133709,2066143)
private def rt5:Nat×Nat:=(85787400,3185793)
private def rt6:Nat×Nat:=(250671290,990891)
private def rt7:Nat×Nat:=(80603135,3397230)
private def rt8:Nat×Nat:=(72982039,3770144)
private def rt9:Nat×Nat:=(115173309,2334183)
private def rt10:Nat×Nat:=(94698056,2869912)
private def rt11:Nat×Nat:=(73088256,3764346)
private def rt12:Nat×Nat:=(57426661,4827010)
private def rt13:Nat×Nat:=(55343022,5010828)
private def rt14:Nat×Nat:=(103936890,2602094)
private def rt15:Nat×Nat:=(81940337,3342693)
private def rt16:Nat×Nat:=(59909504,4622027)
private def rt17:Nat×Nat:=(59109266,4685293)
private def rt18:Nat×Nat:=(66261519,4164546)
private def rt19:Nat×Nat:=(99503400,2730614)
private def rt20:Nat×Nat:=(106514685,2540632)
private def rt21:Nat×Nat:=(53838460,5158098)
private def rt22:Nat×Nat:=(113599186,2371715)
private def rt23:Nat×Nat:=(107760627,2510924)
private def rt24:Nat×Nat:=(47008833,5926613)
private def rt25:Nat×Nat:=(71038897,3876217)
private def rt26:Nat×Nat:=(57314961,4836864)
private def rt27:Nat×Nat:=(113929282,2363844)
private def rt28:Nat×Nat:=(120377196,2234268)
private def rt29:Nat×Nat:=(87975409,3102753)
private def rt30:Nat×Nat:=(127171820,2103811)
private def rt31:Nat×Nat:=(60270430,4593493)
private def rt32:Nat×Nat:=(178748801,1460752)
private def rt33:Nat×Nat:=(327800896,719879)
private def rt34:Nat×Nat:=(52610033,5278340)
private def rt35:Nat×Nat:=(132069125,2021939)
private def rt36:Nat×Nat:=(128314315,2081875)
private def rt37:Nat×Nat:=(72439080,3799783)
private def rt38:Nat×Nat:=(123856055,2167474)
private def rt39:Nat×Nat:=(60159650,4602251)
private def rt40:Nat×Nat:=(57537441,4817237)
private def rt41:Nat×Nat:=(48869693,5695962)
private def rt42:Nat×Nat:=(113835247,2366086)
private def rt43:Nat×Nat:=(125561559,2134728)
private def rt44:Nat×Nat:=(120415505,2233532)
private def rt45:Nat×Nat:=(113637495,2370801)
private def rt46:Nat×Nat:=(98126691,2770522)
private def rt47:Nat×Nat:=(81180681,3373675)
private def rt48:Nat×Nat:=(74967213,3663247)
private def rt49:Nat×Nat:=(51912919,5353661)
private def rt50:Nat×Nat:=(58870247,4704189)
private def rt51:Nat×Nat:=(54950895,5049210)
private def rt52:Nat×Nat:=(58252131,4754187)
private def rt53:Nat×Nat:=(81848108,3346454)
private def rt54:Nat×Nat:=(113599362,2371710)
private def rt55:Nat×Nat:=(68271628,4039430)
private def rt56:Nat×Nat:=(44006732,6337714)
private def rt57:Nat×Nat:=(85389729,3202011)
private def rt58:Nat×Nat:=(76429002,3593907)
private def rt59:Nat×Nat:=(75998061,3614348)
private def rt60:Nat×Nat:=(56221375,4933340)
private def rt61:Nat×Nat:=(60063227,4609874)
private def rt62:Nat×Nat:=(103459629,2615929)
private def rt63:Nat×Nat:=(136205021,1959657)
private def rt64:Nat×Nat:=(119124712,2258316)
private def rt65:Nat×Nat:=(113637688,2370797)
private def rt66:Nat×Nat:=(161457816,1632193)
private def rt67:Nat×Nat:=(123766744,2169188)
private def rt68:Nat×Nat:=(118711525,2266249)
private def rt69:Nat×Nat:=(107666592,2513166)
private def rt70:Nat×Nat:=(57064753,4858937)
private def rt71:Nat×Nat:=(49146003,5663160)
private def rt72:Nat×Nat:=(78194142,3510177)
private def rt73:Nat×Nat:=(46736360,5962002)
private def rt74:Nat×Nat:=(123017123,2183581)
private def rt75:Nat×Nat:=(46596483,5980170)
private def rt76:Nat×Nat:=(49587887,5610702)
private def rt77:Nat×Nat:=(54700749,5073695)
private def rt78:Nat×Nat:=(111933515,2411429)
private def rt79:Nat×Nat:=(126889145,2109238)
private def rt80:Nat×Nat:=(82069681,3337417)
private def rt81:Nat×Nat:=(113599378,2371710)
private def rt82:Nat×Nat:=(94205547,2886970)
private def rt83:Nat×Nat:=(162085644,1625024)
private def rt84:Nat×Nat:=(220407716,1161792)
private def rt85:Nat×Nat:=(97390900,2791851)
private def rt86:Nat×Nat:=(74203335,3703475)
private def rt87:Nat×Nat:=(128031640,2087302)
private def rt88:Nat×Nat:=(156343198,1690600)
private def rt89:Nat×Nat:=(149528529,1768421)
private def rt90:Nat×Nat:=(45247868,6162028)
private def rt91:Nat×Nat:=(87278981,3126874)
private def rt92:Nat×Nat:=(67511672,4086732)
private def rt93:Nat×Nat:=(78174092,3511128)
private def rt94:Nat×Nat:=(82990720,3299853)
private def rt95:Nat×Nat:=(76985512,3567508)
private def rt96:Nat×Nat:=(88226231,3094066)
private def rt97:Nat×Nat:=(57006880,4864043)
private def rt98:Nat×Nat:=(54817941,5062224)
private def rt99:Nat×Nat:=(45821642,6080808)
private def rt100:Nat×Nat:=(50134267,5545839)
private def rt101:Nat×Nat:=(71335542,3860023)
private def rt102:Nat×Nat:=(120631843,2229379)
private def rt103:Nat×Nat:=(131786450,2026195)
private def rt104:Nat×Nat:=(132004793,2022907)
private def rt105:Nat×Nat:=(58375516,4743302)
private def rt106:Nat×Nat:=(113516095,2373696)
private def rt107:Nat×Nat:=(128249983,2083110)
private def rt108:Nat×Nat:=(127107488,2105046)
private def rt109:Nat×Nat:=(201781705,1269985)
private def rt110:Nat×Nat:=(87236519,3128345)
private def rt111:Nat×Nat:=(102342814,2648304)
private def rt112:Nat×Nat:=(144404925,1836176)
private def rt113:Nat×Nat:=(156343159,1690601)
private def rt114:Nat×Nat:=(47578034,5852684)
private def rt115:Nat×Nat:=(107347440,2520776)
private def rt116:Nat×Nat:=(123573380,2172901)
private def rt117:Nat×Nat:=(95573626,2844531)
private def rt118:Nat×Nat:=(68112058,4049362)
private def rt119:Nat×Nat:=(152816647,1730872)
private def rt120:Nat×Nat:=(66860568,4127259)
private def rt121:Nat×Nat:=(180163399,1449036)
private def rt122:Nat×Nat:=(56715303,4889766)
private def rt123:Nat×Nat:=(54839195,5060144)
private def rt124:Nat×Nat:=(154721023,1709125)
private def rt125:Nat×Nat:=(92196762,2956545)
private def rt126:Nat×Nat:=(134593536,1983924)
private def rt127:Nat×Nat:=(188254989,1382018)
private def rt128:Nat×Nat:=(177730849,1469183)
private def rt129:Nat×Nat:=(161512265,1631572)
private def rt130:Nat×Nat:=(127577271,2096026)
private def rt131:Nat×Nat:=(106819167,2533372)
private def rt132:Nat×Nat:=(44034038,6333849)
private def rt133:Nat×Nat:=(114007340,2361983)
private def rt134:Nat×Nat:=(199284291,1290670)
private def rt135:Nat×Nat:=(187507789,1388207)
private def rt136:Nat×Nat:=(86967603,3137659)
private def rt137:Nat×Nat:=(170409859,1529964)
private def rt138:Nat×Nat:=(42575870,6556766)
private def rt139:Nat×Nat:=(84830077,3224837)
private def rt140:Nat×Nat:=(123791723,2168709)
private def rt141:Nat×Nat:=(124613971,2152922)
private def rt142:Nat×Nat:=(101664903,2667955)
private def rt143:Nat×Nat:=(115880741,2320600)
private def rt144:Nat×Nat:=(184672963,1411686)
private def rt145:Nat×Nat:=(189118390,1374867)
private def rt146:Nat×Nat:=(84993036,3218190)
private def rt147:Nat×Nat:=(89809664,3039223)
private def rt148:Nat×Nat:=(78877048,3477783)
private def rt149:Nat×Nat:=(83804456,3266666)
private def rt150:Nat×Nat:=(127807919,2091598)
private def rt151:Nat×Nat:=(89977411,3033413)
private def rt152:Nat×Nat:=(72058104,3820580)
private def rt153:Nat×Nat:=(67083048,4113411)
private def rt154:Nat×Nat:=(42192205,6615745)
private def rt155:Nat×Nat:=(99223056,2738740)
private def rt156:Nat×Nat:=(119030677,2260121)
private def rt157:Nat×Nat:=(55061675,5038367)
private def rt158:Nat×Nat:=(82733090,3310361)
private def rt159:Nat×Nat:=(65713830,4198636)
private def rt160:Nat×Nat:=(121972019,2203647)
private def rt161:Nat×Nat:=(44922227,6208123)
private def rt162:Nat×Nat:=(87151613,3131286)
private def rt163:Nat×Nat:=(43681091,6386865)
private def rt164:Nat×Nat:=(85262361,3207206)
private def rt165:Nat×Nat:=(70845915,3886751)
private def rt166:Nat×Nat:=(43817006,6365971)
private def rt167:Nat×Nat:=(86719329,3147785)
private def rt168:Nat×Nat:=(112697047,2393224)
private def rt169:Nat×Nat:=(126992142,2107261)
private def rt170:Nat×Nat:=(159090413,1659228)
private def rt171:Nat×Nat:=(111933691,2411425)
private def rt172:Nat×Nat:=(83474497,3280123)
private def rt173:Nat×Nat:=(94784190,2867415)
private def rt174:Nat×Nat:=(116644913,2305928)
private def rt175:Nat×Nat:=(94687371,2870282)
private def rt176:Nat×Nat:=(111933707,2411425)
private def rt177:Nat×Nat:=(68708688,4012226)
private def rt178:Nat×Nat:=(156631071,1687313)
private def rt179:Nat×Nat:=(65587307,4206511)
private def rt180:Nat×Nat:=(68708705,4012225)
private def rt181:Nat×Nat:=(115668589,2324673)
private def rt182:Nat×Nat:=(189587768,1370980)
private def rt183:Nat×Nat:=(147126714,1795849)
private def rt184:Nat×Nat:=(164798855,1594040)
private def rt185:Nat×Nat:=(127159123,2104055)
private def rt186:Nat×Nat:=(107007668,2528877)
private def rt187:Nat×Nat:=(234250528,1083620)
private def rt188:Nat×Nat:=(128134637,2085325)
private def rt189:Nat×Nat:=(45305498,6153870)
private def rt190:Nat×Nat:=(119250878,2255893)
private def rt191:Nat×Nat:=(155163640,1704071)
private def rt192:Nat×Nat:=(127404422,2099345)
private def rt193:Nat×Nat:=(107200395,2524282)
private def rt194:Nat×Nat:=(69175530,3983168)
private def rt195:Nat×Nat:=(143365669,1851826)
private def rt196:Nat×Nat:=(102842106,2633830)
private def rt197:Nat×Nat:=(74001107,3714515)
private def rt198:Nat×Nat:=(73646398,3733878)
private def rt199:Nat×Nat:=(79546373,3446033)
private def rt200:Nat×Nat:=(115548120,2326986)
private def rt201:Nat×Nat:=(95257708,2853689)
private def rt202:Nat×Nat:=(97098892,2800316)
private def rt203:Nat×Nat:=(59017774,4692526)
private def rt204:Nat×Nat:=(93602362,2907862)
private def rt205:Nat×Nat:=(58339512,4746479)
private def rt206:Nat×Nat:=(58033105,4773510)
private def rt207:Nat×Nat:=(101057510,2685563)
private def rt208:Nat×Nat:=(88391960,3088326)
private def rt209:Nat×Nat:=(92717050,2938525)
private def rt210:Nat×Nat:=(131889447,2024644)
private def rt211:Nat×Nat:=(244206889,1027396)
private def rt212:Nat×Nat:=(61248885,4516137)
private def rt213:Nat×Nat:=(78065862,3516262)
private def rt214:Nat×Nat:=(76445605,3593119)
private def rt215:Nat×Nat:=(113666645,2370106)
private def rt216:Nat×Nat:=(119475057,2251589)
private def rt217:Nat×Nat:=(171091090,1524176)
private def rt218:Nat×Nat:=(46410719,6004297)
private def rt219:Nat×Nat:=(122159987,2200038)
private def rt220:Nat×Nat:=(133210780,2004747)
private def rt221:Nat×Nat:=(113565841,2372510)
private def rt222:Nat×Nat:=(124513464,2154851)
private def rt223:Nat×Nat:=(104949426,2577952)
private def rt224:Nat×Nat:=(133210813,2004746)
private def rt225:Nat×Nat:=(114707781,2345282)
private def rt226:Nat×Nat:=(165087215,1590747)
private def rt227:Nat×Nat:=(49859103,5578505)
private def rt228:Nat×Nat:=(143238054,1853748)
private def rt229:Nat×Nat:=(63209522,4373686)
private def rt230:Nat×Nat:=(61923256,4464239)
private def rt231:Nat×Nat:=(95713588,2840474)
private def rt232:Nat×Nat:=(242822054,1035216)
private def rt233:Nat×Nat:=(118814295,2264276)
private def rt234:Nat×Nat:=(94526221,2875864)
private def rt235:Nat×Nat:=(139838443,1904942)
private def rt236:Nat×Nat:=(92555244,2944129)
private def rt237:Nat×Nat:=(87749088,3110592)
private def rt238:Nat×Nat:=(70168575,3923726)
private def rt239:Nat×Nat:=(94571100,2874309)
private def rt240:Nat×Nat:=(129944594,2053932)
private def rt241:Nat×Nat:=(107497990,2517186)
private def rt242:Nat×Nat:=(123676377,2170923)
private def rt243:Nat×Nat:=(87925611,3104478)
private def rt244:Nat×Nat:=(80865689,3386522)
private def rt245:Nat×Nat:=(179513002,1454423)
private def rt246:Nat×Nat:=(145567867,1818663)
private def rt247:Nat×Nat:=(145606176,1818086)
private def rt248:Nat×Nat:=(98446995,2761237)
private def rt249:Nat×Nat:=(93996495,2894211)
private def rt250:Nat×Nat:=(70985427,3879135)
private def rt251:Nat×Nat:=(113637672,2370797)
private def rt252:Nat×Nat:=(68835210,4004351)
private def rt253:Nat×Nat:=(87458266,3120665)
private def rt254:Nat×Nat:=(113566017,2372505)
private def rt255:Nat×Nat:=(68835227,4004350)
private def rt256:Nat×Nat:=(98759997,2752163)
private def rt257:Nat×Nat:=(109228229,2475932)
private def rt258:Nat×Nat:=(187336659,1389624)
private def rt259:Nat×Nat:=(200070306,1284160)
private def rt260:Nat×Nat:=(113815575,2366555)
private def rt261:Nat×Nat:=(156631110,1687313)
private def rt262:Nat×Nat:=(143094502,1855909)
private def rt263:Nat×Nat:=(244740579,1024382)
private def rt264:Nat×Nat:=(102572168,2641655)
private def rt265:Nat×Nat:=(202249824,1266108)
private def rt266:Nat×Nat:=(115660304,2324832)
private def rt267:Nat×Nat:=(46315107,6016716)
private def rt268:Nat×Nat:=(155262284,1702944)
private def rt269:Nat×Nat:=(56532668,4905878)
private def rt270:Nat×Nat:=(50796821,5474252)
private def rt271:Nat×Nat:=(58907143,4701273)
private def rt272:Nat×Nat:=(54131893,5129376)
private def rt273:Nat×Nat:=(118814488,2264272)
private def rt274:Nat×Nat:=(98514963,2759267)
private def rt275:Nat×Nat:=(161838369,1627848)
private def rt276:Nat×Nat:=(161793055,1628365)
private def rt277:Nat×Nat:=(169310946,1542514)
private def rt278:Nat×Nat:=(83479463,3279920)
private def rt279:Nat×Nat:=(104091076,2598418)
private def rt280:Nat×Nat:=(53689051,5172723)
private def rt281:Nat×Nat:=(131599014,2029018)
private def rt282:Nat×Nat:=(87786368,3109301)
private def rt283:Nat×Nat:=(150890880,1752864)
private def rt284:Nat×Nat:=(43097224,6476620)
private def rt285:Nat×Nat:=(85033994,3216520)
private def rt286:Nat×Nat:=(89850043,3037825)
private def rt287:Nat×Nat:=(68718308,4011627)
private def rt288:Nat×Nat:=(153159224,1726960)
private def rt289:Nat×Nat:=(171662053,1519447)
private def rt290:Nat×Nat:=(133456079,2001053)
private def rt291:Nat×Nat:=(121745250,2208001)
private def rt292:Nat×Nat:=(118754111,2265431)
private def rt293:Nat×Nat:=(86212632,3168450)
private def rt294:Nat×Nat:=(86079703,3173871)
private def rt295:Nat×Nat:=(61747526,4476715)
private def rt296:Nat×Nat:=(123644812,2171530)
private def rt297:Nat×Nat:=(128701494,2074441)
private def rt298:Nat×Nat:=(79963715,3426236)
private def rt299:Nat×Nat:=(132568528,2014418)
private def rt300:Nat×Nat:=(82098736,3336232)
private def rt301:Nat×Nat:=(83687513,3271435)
private def rt302:Nat×Nat:=(54082380,5134223)
private def rt303:Nat×Nat:=(46163630,6036390)
private def rt304:Nat×Nat:=(73627660,3734900)
private def rt305:Nat×Nat:=(78444288,3498311)
private def rt306:Nat×Nat:=(171145539,1523725)
private def rt307:Nat×Nat:=(127594950,2095687)
private def rt308:Nat×Nat:=(127536871,2096802)
private def rt309:Nat×Nat:=(89417759,3052797)
private def rt310:Nat×Nat:=(73430385,3745669)
private def rt311:Nat×Nat:=(76126565,3608253)
private def rt312:Nat×Nat:=(103680978,2609513)
private def rt313:Nat×Nat:=(62155640,4447879)
private def rt314:Nat×Nat:=(147875442,1787299)
private def rt315:Nat×Nat:=(152826175,1730763)
private def rt316:Nat×Nat:=(60767639,4554184)
private def rt317:Nat×Nat:=(48695011,5716699)
private def rt318:Nat×Nat:=(61565655,4491094)
private def rt319:Nat×Nat:=(54340444,5108963)
private def rt320:Nat×Nat:=(64556684,4278845)
private def rt321:Nat×Nat:=(58541496,4730180)
private def rt322:Nat×Nat:=(61777549,4474497)
private def rt323:Nat×Nat:=(90673455,3009305)
private def rt324:Nat×Nat:=(51501169,5398149)
private def rt325:Nat×Nat:=(127225223,2102786)
private def rt326:Nat×Nat:=(44400114,6282030)
private def rt327:Nat×Nat:=(147839507,1787709)
private def rt328:Nat×Nat:=(47921684,5808503)
private def rt329:Nat×Nat:=(47615277,5847846)
private def rt330:Nat×Nat:=(90639682,3010475)
private def rt331:Nat×Nat:=(42030001,6642736)
private def rt332:Nat×Nat:=(46846629,5947680)
private def rt333:Nat×Nat:=(52342175,5307281)
private def rt334:Nat×Nat:=(55557339,4991921)
private def rt335:Nat×Nat:=(60762532,4554588)
private def rt336:Nat×Nat:=(59411482,4661400)
private def rt337:Nat×Nat:=(86965896,3137729)
private def rt338:Nat×Nat:=(50638270,5491383)
private def rt339:Nat×Nat:=(128367718,2080850)
private def rt340:Nat×Nat:=(76052258,3611778)
private def rt341:Nat×Nat:=(161926705,1626839)
private def rt342:Nat×Nat:=(142806635,1860244)
private def rt343:Nat×Nat:=(164465451,1597847)
private def rt344:Nat×Nat:=(155062124,1705230)
private def rt345:Nat×Nat:=(127542923,2096686)
private def rt346:Nat×Nat:=(115544108,2327063)
private def rt347:Nat×Nat:=(137311173,1942999)
private def rt348:Nat×Nat:=(126608852,2114620)
private def rt349:Nat×Nat:=(207088185,1237008)
private def rt350:Nat×Nat:=(178412536,1463537)
private def rt351:Nat×Nat:=(132492255,2015567)
private def rt352:Nat×Nat:=(132434176,2016441)
private def rt353:Nat×Nat:=(165574203,1585186)
private def rt354:Nat×Nat:=(128737445,2073751)
private def rt355:Nat×Nat:=(128679366,2074866)
private def rt356:Nat×Nat:=(94624300,2872467)
private def rt357:Nat×Nat:=(44338360,6290771)
private def rt358:Nat×Nat:=(86923246,3139468)
private def rt359:Nat×Nat:=(141502302,1879886)
private def rt360:Nat×Nat:=(175449628,1488077)
private def rt361:Nat×Nat:=(133030864,2007456)
private def rt362:Nat×Nat:=(160175614,1646836)
private def rt363:Nat×Nat:=(112697223,2393220)
private def rt364:Nat×Nat:=(140299182,1898004)
private def rt365:Nat×Nat:=(80404011,3405351)
private def rt366:Nat×Nat:=(108379115,2496178)
private def rt367:Nat×Nat:=(124279185,2159350)
private def rt368:Nat×Nat:=(108294222,2498202)
private def rt369:Nat×Nat:=(124221106,2160465)
private def rt370:Nat×Nat:=(119778316,2245766)
private def rt371:Nat×Nat:=(88735529,3076426)
private def rt372:Nat×Nat:=(112697239,2393220)
private def rt373:Nat×Nat:=(116472368,2309241)
private def rt374:Nat×Nat:=(129137463,2066086)
private def rt375:Nat×Nat:=(122545389,2192638)
private def rt376:Nat×Nat:=(63207591,4373822)
private def rt377:Nat×Nat:=(143825694,1844898)
private def rt378:Nat×Nat:=(116493732,2308830)
private def rt379:Nat×Nat:=(60086210,4608057)
private def rt380:Nat×Nat:=(108114378,2502490)
private def rt381:Nat×Nat:=(89431776,3052311)
private def rt382:Nat×Nat:=(107378136,2520044)
private def rt383:Nat×Nat:=(61759603,4475760)
private def rt384:Nat×Nat:=(78816021,3480678)
private def rt385:Nat×Nat:=(81848088,3346455)
private def rt386:Nat×Nat:=(143825733,1844898)
private def rt387:Nat×Nat:=(133456112,2001052)
private def rt388:Nat×Nat:=(215778519,1187933)
private def rt389:Nat×Nat:=(160400948,1644262)
private def rt390:Nat×Nat:=(45826852,6080131)
private def rt391:Nat×Nat:=(120623159,2229545)
private def rt392:Nat×Nat:=(138971971,1917990)
private def rt393:Nat×Nat:=(189197974,1374208)
private def rt394:Nat×Nat:=(61421885,4502460)
private def rt395:Nat×Nat:=(123517444,2173975)
private def rt396:Nat×Nat:=(128022754,2087473)
private def rt397:Nat×Nat:=(114547770,2349097)
private def rt398:Nat×Nat:=(114462877,2351122)
private def rt399:Nat×Nat:=(168723687,1549220)
private def rt400:Nat×Nat:=(183605220,1420529)
private def rt401:Nat×Nat:=(185950406,1401106)
private def rt402:Nat×Nat:=(147781407,1788373)
private def rt403:Nat×Nat:=(152761843,1731498)
private def rt404:Nat×Nat:=(120587449,2230231)
private def rt405:Nat×Nat:=(136723168,1951854)
private def rt406:Nat×Nat:=(189546323,1371323)
private def rt407:Nat×Nat:=(113808904,2366714)
private def rt408:Nat×Nat:=(128376795,2080675)
private def rt409:Nat×Nat:=(179592761,1453762)
private def rt410:Nat×Nat:=(122545421,2192638)
private def rt411:Nat×Nat:=(63207608,4373821)
private def rt412:Nat×Nat:=(60006644,4614347)
private def rt413:Nat×Nat:=(150105423,1761833)
private def rt414:Nat×Nat:=(233397784,1088436)
private def rt415:Nat×Nat:=(217791452,1176566)
private def rt416:Nat×Nat:=(94836314,2865904)
private def rt417:Nat×Nat:=(105053875,2575462)
private def rt418:Nat×Nat:=(99318028,2735987)
private def rt419:Nat×Nat:=(107428350,2518847)
private def rt420:Nat×Nat:=(102653099,2639309)
private def rt421:Nat×Nat:=(72449645,3799206)
private def rt422:Nat×Nat:=(46148551,6038348)
private def rt423:Nat×Nat:=(86227456,3167845)
private def rt424:Nat×Nat:=(85800063,3185276)
private def rt425:Nat×Nat:=(103147460,2624979)
private def rt426:Nat×Nat:=(45854567,6076532)
private def rt427:Nat×Nat:=(86112470,3172535)
private def rt428:Nat×Nat:=(84513797,3237736)
private def rt429:Nat×Nat:=(132225663,2019581)
private def rt430:Nat×Nat:=(192069434,1350426)
private def rt431:Nat×Nat:=(144289816,1837909)
private def rt432:Nat×Nat:=(215676638,1188508)
private def rt433:Nat×Nat:=(114933689,2339896)
private def rt434:Nat×Nat:=(76615918,3585040)
private def rt435:Nat×Nat:=(123606285,2172269)
private def rt436:Nat×Nat:=(189197927,1374209)
private def rt437:Nat×Nat:=(115263972,2332442)
private def rt438:Nat×Nat:=(113643715,2370653)
private def rt439:Nat×Nat:=(180951217,1442511)
private def rt440:Nat×Nat:=(83856071,3264561)
private def rt441:Nat×Nat:=(76630859,3584332)
private def rt442:Nat×Nat:=(105352746,2568336)
private def rt443:Nat×Nat:=(121183149,2218794)
private def rt444:Nat×Nat:=(86847100,3142574)
private def rt445:Nat×Nat:=(80831912,3387899)
private def rt446:Nat×Nat:=(180602821,1445396)
private def rt447:Nat×Nat:=(87802404,3108745)
private def rt448:Nat×Nat:=(109614117,2466731)
private def rt449:Nat×Nat:=(130835024,2040523)
private def rt450:Nat×Nat:=(86182147,3169693)
private def rt451:Nat×Nat:=(64210743,4303200)
private def rt452:Nat×Nat:=(161410423,1632735)
private def rt453:Nat×Nat:=(128421520,2079817)
private def rt454:Nat×Nat:=(133950831,1993602)
private def rt455:Nat×Nat:=(68598562,4019081)
private def rt456:Nat×Nat:=(162037648,1625572)
private def rt457:Nat×Nat:=(169177296,1544040)
private def rt458:Nat×Nat:=(121922369,2204600)
private def rt459:Nat×Nat:=(62886244,4396445)
private def rt460:Nat×Nat:=(60316664,4589837)
private def rt461:Nat×Nat:=(123085160,2182275)
private def rt462:Nat×Nat:=(126608676,2114623)
private def rt463:Nat×Nat:=(125719121,2131703)
private def rt464:Nat×Nat:=(182315490,1431211)
private def rt465:Nat×Nat:=(139435896,1911004)
private def rt466:Nat×Nat:=(210691599,1216659)
private def rt467:Nat×Nat:=(182369940,1430760)
private def rt468:Nat×Nat:=(132350798,2017697)
private def rt469:Nat×Nat:=(132091808,2021597)
private def rt470:Nat×Nat:=(132458012,2016082)
private def rt471:Nat×Nat:=(132242396,2019329)
private def rt472:Nat×Nat:=(168870005,1547549)
private def rt473:Nat×Nat:=(140018471,1902231)
private def rt474:Nat×Nat:=(83933252,3261413)
private def rt475:Nat×Nat:=(89591669,3046773)
private def rt476:Nat×Nat:=(120936692,2223525)
private def rt477:Nat×Nat:=(113915041,2364184)
private def rt478:Nat×Nat:=(93032385,2927603)
private def rt479:Nat×Nat:=(145576082,1818540)
private def rt480:Nat×Nat:=(109221597,2476090)
private def rt481:Nat×Nat:=(125061136,2144336)
private def rt482:Nat×Nat:=(187264945,1390218)
private def rt483:Nat×Nat:=(92994076,2928930)
private def rt484:Nat×Nat:=(114341002,2354027)
private def rt485:Nat×Nat:=(128595988,2076467)
private def rt486:Nat×Nat:=(113962438,2363054)
private def rt487:Nat×Nat:=(128336998,2081439)
private def rt488:Nat×Nat:=(114497717,2350291)
private def rt489:Nat×Nat:=(128703202,2074408)
private def rt490:Nat×Nat:=(114182552,2357805)
private def rt491:Nat×Nat:=(128487586,2078548)
private def rt492:Nat×Nat:=(127453493,2098403)
private def rt493:Nat×Nat:=(174335675,1497303)
private def rt494:Nat×Nat:=(127194503,2103375)
private def rt495:Nat×Nat:=(114149419,2358595)
private def rt496:Nat×Nat:=(128224045,2083608)
private def rt497:Nat×Nat:=(116099002,2316409)
private def rt498:Nat×Nat:=(128791490,2072713)
private def rt499:Nat×Nat:=(127560707,2096344)
private def rt500:Nat×Nat:=(127345091,2100484)
private def rt501:Nat×Nat:=(106094956,2550639)
private def rt502:Nat×Nat:=(112131267,2406714)
private def rt503:Nat×Nat:=(117459041,2290296)
private def rt504:Nat×Nat:=(147462255,1792017)
private def rt505:Nat×Nat:=(152543500,1733992)
private def rt506:Nat×Nat:=(143902196,1843746)
private def rt507:Nat×Nat:=(185158283,1407666)
private def rt508:Nat×Nat:=(90042697,3031152)
private def rt509:Nat×Nat:=(78783951,3482199)
private def rt510:Nat×Nat:=(143825710,1844898)
private def rt511:Nat×Nat:=(108317402,2497649)
private def rt512:Nat×Nat:=(83233318,3289959)
private def rt513:Nat×Nat:=(191000869,1359276)
private def rt514:Nat×Nat:=(124490274,2155297)
private def rt515:Nat×Nat:=(86705591,3148345)
private def rt516:Nat×Nat:=(103731949,2608035)
private def rt517:Nat×Nat:=(53503817,5190854)
private def rt518:Nat×Nat:=(121677070,2209310)
private def rt519:Nat×Nat:=(62759721,4405352)
private def rt520:Nat×Nat:=(135571088,1969203)
private def rt521:Nat×Nat:=(143825749,1844898)
private def rt522:Nat×Nat:=(112127758,2406798)
private def rt523:Nat×Nat:=(159253925,1657361)
private def rt524:Nat×Nat:=(57834287,4791049)
private def rt525:Nat×Nat:=(112263611,2403559)
private def rt526:Nat×Nat:=(124769989,2149926)
private def rt527:Nat×Nat:=(153025573,1728486)
private def rt528:Nat×Nat:=(121677108,2209309)
private def rt529:Nat×Nat:=(62759741,4405350)
private def rt530:Nat×Nat:=(90330354,3021189)
private def rt531:Nat×Nat:=(117284597,2293646)
private def rt532:Nat×Nat:=(152928510,1729595)
private def rt533:Nat×Nat:=(85061042,3215417)
private def rt534:Nat×Nat:=(106199550,2548145)
private def rt535:Nat×Nat:=(55169047,5027857)
private def rt536:Nat×Nat:=(305925739,796742)
private def rt537:Nat×Nat:=(286398559,865355)
private def rt538:Nat×Nat:=(61528985,4493993)
private def rt539:Nat×Nat:=(154489790,1711766)
private def rt540:Nat×Nat:=(61265560,4514819)
private def rt541:Nat×Nat:=(122770589,2188315)
private def rt542:Nat×Nat:=(127696923,2093729)
private def rt543:Nat×Nat:=(69798443,3944396)
private def rt544:Nat×Nat:=(86495609,3156909)
private def rt545:Nat×Nat:=(60916227,4542437)
private def rt546:Nat×Nat:=(47250297,5895251)
private def rt547:Nat×Nat:=(53610235,5180438)
private def rt548:Nat×Nat:=(133051582,2007144)
private def rt549:Nat×Nat:=(56853922,4877537)
private def rt550:Nat×Nat:=(114772158,2343747)
private def rt551:Nat×Nat:=(118501666,2270278)
private def rt552:Nat×Nat:=(61867846,4468140)
private def rt553:Nat×Nat:=(77243885,3555252)
private def rt554:Nat×Nat:=(52997477,5240416)
private def rt555:Nat×Nat:=(75291518,3647864)
private def rt556:Nat×Nat:=(78985161,3472654)
private def rt557:Nat×Nat:=(115383530,2330146)
private def rt558:Nat×Nat:=(73946199,3717512)
private def rt559:Nat×Nat:=(196432991,1314285)
private def rt560:Nat×Nat:=(89621676,3045734)
private def rt561:Nat×Nat:=(48878179,5694954)
private def rt562:Nat×Nat:=(128654712,2075339)
private def rt563:Nat×Nat:=(83569333,3276255)
private def rt564:Nat×Nat:=(59504546,4654043)
private def rt565:Nat×Nat:=(156624907,1687383)
private def rt566:Nat×Nat:=(48584195,5729854)
private def rt567:Nat×Nat:=(127880900,2090197)
private def rt568:Nat×Nat:=(83593602,3275265)
private def rt569:Nat×Nat:=(78396851,3500561)
private def rt570:Nat×Nat:=(78437253,3498645)
private def rt571:Nat×Nat:=(64363548,4292442)
private def rt572:Nat×Nat:=(148541124,1779697)
private def rt573:Nat×Nat:=(68563381,4021270)
private def rt574:Nat×Nat:=(103147969,2624964)
private def rt575:Nat×Nat:=(73831971,3723747)
private def rt576:Nat×Nat:=(73919413,3718974)
private def rt577:Nat×Nat:=(53956532,5146541)
private def rt578:Nat×Nat:=(89281384,3057520)
private def rt579:Nat×Nat:=(116719105,2304503)
private def rt580:Nat×Nat:=(83531593,3277794)
private def rt581:Nat×Nat:=(90325072,3021372)
private def rt582:Nat×Nat:=(116073291,2316903)
private def rt583:Nat×Nat:=(85037833,3216363)
private def rt584:Nat×Nat:=(105595848,2562540)
private def rt585:Nat×Nat:=(167683166,1561102)
private def rt586:Nat×Nat:=(151400268,1747047)
private def rt587:Nat×Nat:=(53709078,5170763)
private def rt588:Nat×Nat:=(44277046,6299450)
private def rt589:Nat×Nat:=(85495456,3197699)
private def rt590:Nat×Nat:=(58743076,4714243)
private def rt591:Nat×Nat:=(181062026,1441593)
private def rt592:Nat×Nat:=(106892231,2531630)
private def rt593:Nat×Nat:=(43693859,6384902)
private def rt594:Nat×Nat:=(47454619,5868713)
private def rt595:Nat×Nat:=(83785871,3267424)
private def rt596:Nat×Nat:=(55863746,4964890)
private def rt597:Nat×Nat:=(98581744,2757331)
private def rt598:Nat×Nat:=(60764390,4554441)
private def rt599:Nat×Nat:=(189546370,1371323)
private def rt600:Nat×Nat:=(61722170,4478720)
private def rt601:Nat×Nat:=(47193923,5902573)
private def rt602:Nat×Nat:=(51241152,5426243)
private def rt603:Nat×Nat:=(83195670,3291495)
private def rt604:Nat×Nat:=(132997272,2007962)
private def rt605:Nat×Nat:=(45518182,6123764)
private def rt606:Nat×Nat:=(87384708,3123212)
private def rt607:Nat×Nat:=(60772188,4553824)
private def rt608:Nat×Nat:=(103083422,2626835)
private def rt609:Nat×Nat:=(60766094,4554306)
private def rt610:Nat×Nat:=(61750762,4476459)
private def rt611:Nat×Nat:=(51798125,5366064)
private def rt612:Nat×Nat:=(91890137,2967165)
private def rt613:Nat×Nat:=(56542007,4905054)
private def rt614:Nat×Nat:=(91126596,2993611)
private def rt615:Nat×Nat:=(180693606,1444644)
private def rt616:Nat×Nat:=(220880319,1159123)
private def rt617:Nat×Nat:=(94473769,2877680)
private def rt618:Nat×Nat:=(164522520,1597196)
private def rt619:Nat×Nat:=(186425666,1397169)
private def rt620:Nat×Nat:=(167855272,1559137)
private def rt621:Nat×Nat:=(204986091,1248879)
private def rt622:Nat×Nat:=(89053019,3065430)
private def rt623:Nat×Nat:=(143987822,1842457)
private def rt624:Nat×Nat:=(143004877,1857259)
private def rt625:Nat×Nat:=(163926490,1604002)
private def rt626:Nat×Nat:=(100939969,2688970)
private def rt627:Nat×Nat:=(47389687,5877147)
private def rt628:Nat×Nat:=(88116708,3097859)
private def rt629:Nat×Nat:=(120692875,2228207)
private def rt630:Nat×Nat:=(120564238,2230677)
private def rt631:Nat×Nat:=(56900799,4873401)
private def rt632:Nat×Nat:=(91836780,2969013)
private def rt633:Nat×Nat:=(123742187,2169660)
private def rt634:Nat×Nat:=(134371232,1987272)
private def rt635:Nat×Nat:=(133151404,2005641)
private def rt636:Nat×Nat:=(47095703,5915330)
private def rt637:Nat×Nat:=(88001722,3101842)
private def rt638:Nat×Nat:=(181187546,1440553)
private def rt639:Nat×Nat:=(77105471,3561818)
private def rt640:Nat×Nat:=(274485910,907213)
private def rt641:Nat×Nat:=(227815847,1119957)
private def rt642:Nat×Nat:=(133120553,2006105)
private def rt643:Nat×Nat:=(92470357,2947069)
private def rt644:Nat×Nat:=(144860086,1829322)
private def rt645:Nat×Nat:=(77973401,3520648)
private def rt646:Nat×Nat:=(161906488,1627070)
private def rt647:Nat×Nat:=(80556919,3399115)
private def rt648:Nat×Nat:=(121683556,2209186)
private def rt649:Nat×Nat:=(89283094,3057461)
private def rt650:Nat×Nat:=(109702873,2464615)
private def rt651:Nat×Nat:=(81167542,3374211)
private def rt652:Nat×Nat:=(114277510,2355541)
private def rt653:Nat×Nat:=(82385361,3324543)
private def rt654:Nat×Nat:=(82278168,3328914)
private def rt655:Nat×Nat:=(111447668,2423014)
private def rt656:Nat×Nat:=(126378487,2119043)
private def rt657:Nat×Nat:=(93328575,2917345)
private def rt658:Nat×Nat:=(122059385,2201970)
private def rt659:Nat×Nat:=(108172347,2501108)
private def rt660:Nat×Nat:=(124137728,2162066)
private def rt661:Nat×Nat:=(132276946,2018809)
private def rt662:Nat×Nat:=(107793783,2510134)
private def rt663:Nat×Nat:=(123878738,2167038)
private def rt664:Nat×Nat:=(126541099,2115921)
private def rt665:Nat×Nat:=(89455190,3051500)
private def rt666:Nat×Nat:=(108329062,2497371)
private def rt667:Nat×Nat:=(124244942,2160007)
private def rt668:Nat×Nat:=(134651421,1983052)
private def rt669:Nat×Nat:=(124029326,2164147)
private def rt670:Nat×Nat:=(129876171,2054962)
private def rt671:Nat×Nat:=(63882653,4326297)
private def rt672:Nat×Nat:=(114149611,2358591)
private def rt673:Nat×Nat:=(126109541,2124207)
private def rt674:Nat×Nat:=(89407246,3053161)
private def rt675:Nat×Nat:=(113915057,2364183)
private def rt676:Nat×Nat:=(182902650,1426348)
private def rt677:Nat×Nat:=(128687655,2074707)
private def rt678:Nat×Nat:=(118862075,2263358)
private def rt679:Nat×Nat:=(206894420,1238102)
private def rt680:Nat×Nat:=(94460043,2878156)
private def rt681:Nat×Nat:=(206948869,1237795)
private def rt682:Nat×Nat:=(88992702,3067519)
private def rt683:Nat×Nat:=(127434329,2098771)
private def rt684:Nat×Nat:=(65729255,4197675)
private def rt685:Nat×Nat:=(149563612,1768021)
private def rt686:Nat×Nat:=(195002993,1326129)
private def rt687:Nat×Nat:=(158715479,1663510)
private def rt688:Nat×Nat:=(133274054,2003794)
private def rt689:Nat×Nat:=(130485056,2045793)
private def rt690:Nat×Nat:=(121382672,2214963)
private def rt691:Nat×Nat:=(144834631,1829705)
private def rt692:Nat×Nat:=(62607874,4416042)
private def rt693:Nat×Nat:=(142461086,1865448)
private def rt694:Nat×Nat:=(98892733,2748316)
private def rt695:Nat×Nat:=(111317639,2426114)
private def rt696:Nat×Nat:=(114308668,2354798)
private def rt697:Nat×Nat:=(112675282,2393743)
private def rt698:Nat×Nat:=(181245478,1440074)
private def rt699:Nat×Nat:=(139368896,1912013)
private def rt700:Nat×Nat:=(50106141,5549178)
private def rt701:Nat×Nat:=(87775384,3109681)
private def rt702:Nat×Nat:=(113809080,2366710)
private def rt703:Nat×Nat:=(121098482,2220419)
private def rt704:Nat×Nat:=(128687639,2074707)
private def rt705:Nat×Nat:=(109163317,2477480)
private def rt706:Nat×Nat:=(94136084,2889376)
private def rt707:Nat×Nat:=(201998529,1268189)
private def rt708:Nat×Nat:=(182159402,1432504)
private def rt709:Nat×Nat:=(108763382,2487015)
private def rt710:Nat×Nat:=(96005476,2832012)
private def rt711:Nat×Nat:=(147329442,1793534)
private def rt712:Nat×Nat:=(65248723,4230126)
private def rt713:Nat×Nat:=(82305141,3327814)
private def rt714:Nat×Nat:=(149563651,1768020)
private def rt715:Nat×Nat:=(94435962,2878990)
private def rt716:Nat×Nat:=(136631634,1953233)
private def rt717:Nat×Nat:=(131624755,2028630)
private def rt718:Nat×Nat:=(124399543,2157039)
private def rt719:Nat×Nat:=(134615784,1983589)
private def rt720:Nat×Nat:=(104666396,2584701)
private def rt721:Nat×Nat:=(188894684,1376720)
private def rt722:Nat×Nat:=(145267610,1823185)
private def rt723:Nat×Nat:=(105131842,2573603)
private def rt724:Nat×Nat:=(125519498,2135536)
private def rt725:Nat×Nat:=(198864465,1294147)
private def rt726:Nat×Nat:=(192757759,1344725)
private def rt727:Nat×Nat:=(170196805,1532397)
private def rt728:Nat×Nat:=(287055203,863048)
private def rt729:Nat×Nat:=(177345381,1472376)
private def rt730:Nat×Nat:=(169808888,1536827)
private def rt731:Nat×Nat:=(203861321,1255230)
private def rt732:Nat×Nat:=(46673652,5970147)
private def rt733:Nat×Nat:=(87836646,3107559)
private def rt734:Nat×Nat:=(45362685,6145775)
private def rt735:Nat×Nat:=(87323889,3125319)
private def rt736:Nat×Nat:=(54887451,5055420)
private def rt737:Nat×Nat:=(91049302,2996288)
private def rt738:Nat×Nat:=(47216354,5899660)
private def rt739:Nat×Nat:=(88048913,3100207)
private def rt740:Nat×Nat:=(46124938,6041415)
private def rt741:Nat×Nat:=(87622028,3114993)
private def rt742:Nat×Nat:=(168981863,1546272)
private def rt743:Nat×Nat:=(208897091,1226793)
private def rt744:Nat×Nat:=(203159173,1259195)
private def rt745:Nat×Nat:=(95130340,2857381)
private def rt746:Nat×Nat:=(45432516,6135890)
private def rt747:Nat×Nat:=(85947394,3179267)
private def rt748:Nat×Nat:=(44121549,6321462)
private def rt749:Nat×Nat:=(85434637,3200180)
private def rt750:Nat×Nat:=(49332943,5640967)
private def rt751:Nat×Nat:=(87472965,3120156)
private def rt752:Nat×Nat:=(52205264,5322074)
private def rt753:Nat×Nat:=(88596413,3081245)
private def rt754:Nat×Nat:=(45975218,6060861)
private def rt755:Nat×Nat:=(86159661,3170610)
private def rt756:Nat×Nat:=(44883802,6213562)
private def rt757:Nat×Nat:=(85732776,3188021)
private def rt758:Nat×Nat:=(102527130,2642961)
private def rt759:Nat×Nat:=(104092427,2598386)
private def rt760:Nat×Nat:=(156586876,1687818)
private def rt761:Nat×Nat:=(108293480,2498219)
private def rt762:Nat×Nat:=(165454874,1586549)
private def rt763:Nat×Nat:=(161755887,1628790)
private def rt764:Nat×Nat:=(136797060,1950741)
private def rt765:Nat×Nat:=(176812282,1476791)
private def rt766:Nat×Nat:=(148522266,1779913)
private def rt767:Nat×Nat:=(127434362,2098770)
private def rt768:Nat×Nat:=(65729272,4197674)
private def rt769:Nat×Nat:=(158715518,1663509)
private def rt770:Nat×Nat:=(249739120,996155)
private def rt771:Nat×Nat:=(196223595,1316019)
private def rt772:Nat×Nat:=(195103137,1325300)
private def rt773:Nat×Nat:=(60838018,4548620)
private def rt774:Nat×Nat:=(123289077,2178360)
private def rt775:Nat×Nat:=(226618237,1126720)
private def rt776:Nat×Nat:=(126805788,2110839)
private def rt777:Nat×Nat:=(97071071,2801123)
private def rt778:Nat×Nat:=(179948088,1450819)
private def rt779:Nat×Nat:=(90085969,3029653)
private def rt780:Nat×Nat:=(128312656,2081907)
private def rt781:Nat×Nat:=(185567220,1404279)
private def rt782:Nat×Nat:=(117148625,2296256)
private def rt783:Nat×Nat:=(226991868,1124610)
private def rt784:Nat×Nat:=(117148817,2296253)
private def rt785:Nat×Nat:=(96849292,2807552)
private def rt786:Nat×Nat:=(115381860,2330178)
private def rt787:Nat×Nat:=(129520118,2060324)
private def rt788:Nat×Nat:=(191343856,1356435)
private def rt789:Nat×Nat:=(151240368,1748873)
private def rt790:Nat×Nat:=(133276051,2003764)
private def rt791:Nat×Nat:=(80568298,3398650)
private def rt792:Nat×Nat:=(150302139,1759587)
private def rt793:Nat×Nat:=(148955198,1774969)
private def rt794:Nat×Nat:=(144771355,1830658)
private def rt795:Nat×Nat:=(123293141,2178282)
private def rt796:Nat×Nat:=(133973483,1993261)
private def rt797:Nat×Nat:=(140991564,1887577)
private def rt798:Nat×Nat:=(130929380,2039102)
private def rt799:Nat×Nat:=(147204023,1794966)
private def rt800:Nat×Nat:=(151172978,1749642)
private def rt801:Nat×Nat:=(229857402,1108429)
private def rt802:Nat×Nat:=(113792200,2367113)
private def rt803:Nat×Nat:=(128378232,2080648)
private def rt804:Nat×Nat:=(99093015,2742510)
private def rt805:Nat×Nat:=(93795917,2901158)
private def rt806:Nat×Nat:=(132226133,2019574)
private def rt807:Nat×Nat:=(90815138,3004398)
private def rt808:Nat×Nat:=(95013735,2860761)
private def rt809:Nat×Nat:=(94971419,2861988)
private def rt810:Nat×Nat:=(117616323,2287277)
private def rt811:Nat×Nat:=(130836747,2040497)
private def rt812:Nat×Nat:=(105956950,2553930)
private def rt813:Nat×Nat:=(90700152,3008381)
private def rt814:Nat×Nat:=(94901972,2864001)
private def rt815:Nat×Nat:=(264419241,942585)
private def rt816:Nat×Nat:=(193002863,1342695)
private def rt817:Nat×Nat:=(82297992,3328106)
private def rt818:Nat×Nat:=(79161708,3464280)
private def rt819:Nat×Nat:=(242114093,1039214)
private def rt820:Nat×Nat:=(48162144,5779958)
private def rt821:Nat×Nat:=(126769999,2111526)
private def rt822:Nat×Nat:=(46851177,5947090)
private def rt823:Nat×Nat:=(123319339,2177779)
private def rt824:Nat×Nat:=(57319582,4836457)
private def rt825:Nat×Nat:=(96599043,2814806)
private def rt826:Nat×Nat:=(48704846,5715531)
private def rt827:Nat×Nat:=(128198473,2084099)
private def rt828:Nat×Nat:=(47613430,5848086)
private def rt829:Nat×Nat:=(108013897,2504886)
private def rt830:Nat×Nat:=(125325703,2139256)
private def rt831:Nat×Nat:=(93757607,2902485)
private def rt832:Nat×Nat:=(132171684,2020394)
private def rt833:Nat×Nat:=(115468564,2328514)
private def rt834:Nat×Nat:=(129367391,2062624)
private def rt835:Nat×Nat:=(95200092,2855359)
private def rt836:Nat×Nat:=(116985376,2299391)
private def rt837:Nat×Nat:=(130405094,2046997)
private def rt838:Nat×Nat:=(103929795,2602300)
private def rt839:Nat×Nat:=(161530314,1631366)
private def rt840:Nat×Nat:=(162239857,1623263)
private def rt841:Nat×Nat:=(73598139,3736512)
private def rt842:Nat×Nat:=(179238398,1456697)
private def rt843:Nat×Nat:=(85263623,3207155)
private def rt844:Nat×Nat:=(106858488,2532434)
private def rt845:Nat×Nat:=(150791821,1753995)
private def rt846:Nat×Nat:=(108076306,2503398)
private def rt847:Nat×Nat:=(107953642,2506322)
private def rt848:Nat×Nat:=(112894799,2388509)
private def rt849:Nat×Nat:=(159371203,1656022)
private def rt850:Nat×Nat:=(115467320,2328538)
private def rt851:Nat×Nat:=(129366540,2062636)
private def rt852:Nat×Nat:=(114347171,2353880)
private def rt853:Nat×Nat:=(116712883,2304623)
private def rt854:Nat×Nat:=(130218673,2049804)
private def rt855:Nat×Nat:=(124349122,2158007)
private def rt856:Nat×Nat:=(118222573,2275637)
private def rt857:Nat×Nat:=(166943544,1569548)
private def rt858:Nat×Nat:=(119743200,2246441)
private def rt859:Nat×Nat:=(119440391,2252255)
private def rt860:Nat×Nat:=(122811753,2187524)
private def rt861:Nat×Nat:=(134591557,1983954)
private def rt862:Nat×Nat:=(130383606,2047321)
private def rt863:Nat×Nat:=(119658307,2248071)
private def rt864:Nat×Nat:=(147612805,1790298)
private def rt865:Nat×Nat:=(152646497,1732815)
private def rt866:Nat×Nat:=(83236848,3289815)
private def rt867:Nat×Nat:=(153375619,1724489)
private def rt868:Nat×Nat:=(78845138,3479296)
private def rt869:Nat×Nat:=(106834892,2532997)
private def rt870:Nat×Nat:=(172398586,1513347)
private def rt871:Nat×Nat:=(150816645,1753712)
private def rt872:Nat×Nat:=(99784279,2722471)
private def rt873:Nat×Nat:=(76676323,3582175)
private def rt874:Nat×Nat:=(91266495,2988765)
private def rt875:Nat×Nat:=(93425685,2913981)
private def rt876:Nat×Nat:=(156936272,1683828)
private def rt877:Nat×Nat:=(111452771,2422892)
private def rt878:Nat×Nat:=(48187954,5776893)
private def rt879:Nat×Nat:=(194303339,1331924)
private def rt880:Nat×Nat:=(117960109,2280676)
private def rt881:Nat×Nat:=(83233354,3289958)
private def rt882:Nat×Nat:=(123742769,2169649)
private def rt883:Nat×Nat:=(181510152,1437882)
private def rt884:Nat×Nat:=(115388273,2330055)
private def rt885:Nat×Nat:=(109227785,2475943)
private def rt886:Nat×Nat:=(193632969,1337476)
private def rt887:Nat×Nat:=(164184272,1601058)
private def rt888:Nat×Nat:=(111011679,2433409)
private def rt889:Nat×Nat:=(194270457,1332196)
private def rt890:Nat×Nat:=(157668769,1675463)
private def rt891:Nat×Nat:=(57258625,4841834)
private def rt892:Nat×Nat:=(103026643,2628481)
private def rt893:Nat×Nat:=(83233334,3289959)
private def rt894:Nat×Nat:=(194136860,1333303)
private def rt895:Nat×Nat:=(83225181,3290291)
private def rt896:Nat×Nat:=(112035628,2408995)
private def rt897:Nat×Nat:=(119081549,2259144)
private def rt898:Nat×Nat:=(66676457,4138719)
private def rt899:Nat×Nat:=(125044292,2144659)
private def rt900:Nat×Nat:=(112375014,2400903)
private def rt901:Nat×Nat:=(87458230,3120666)
private def rt902:Nat×Nat:=(113027143,2385354)
private def rt903:Nat×Nat:=(159559303,1653874)
private def rt904:Nat×Nat:=(114244961,2356317)
private def rt905:Nat×Nat:=(115391484,2329994)
private def rt906:Nat×Nat:=(129519290,2060336)
private def rt907:Nat×Nat:=(114139001,2358844)
private def rt908:Nat×Nat:=(117294273,2293460)
private def rt909:Nat×Nat:=(130616422,2043815)
private def rt910:Nat×Nat:=(126703490,2112803)
private def rt911:Nat×Nat:=(86120698,3172199)
private def rt912:Nat×Nat:=(105962612,2553795)
private def rt913:Nat×Nat:=(108178516,2500961)
private def rt914:Nat×Nat:=(113809096,2366710)
private def rt915:Nat×Nat:=(117326697,2292837)
private def rt916:Nat×Nat:=(130289170,2048743)
private def rt917:Nat×Nat:=(130289141,2048743)
private def rt918:Nat×Nat:=(173165112,1506998)
private def rt919:Nat×Nat:=(144860410,1829317)

namespace pk1_18_2_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![161077463982,76355444412,0,544672636],
![0,0,11667003246,0],
![1407366686949,0,11759286551,0],
vx0,
![1493234233008,0,0,313523857],
![0,118920807930,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1895310549094,222496418873,22182246162,0],
![24674403423000,303333560994,99824954450,1283921366],
vx0,
![12190567692694,717380526149,0,0],
![21991459820307,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx7
  | some i => match i.val with
    | 1 => ![635935335965,51513310536,12004901539,249721277]
    | 3 => ![585363810037,51513310536,11046669528,249721295]
    | 4 => ![585363810037,51513310536,11046669528,249721295]
    | 5 => ![1240277826966,87647928543,15551151613,488400481]
    | 7 => vx7
    | 9 => vx7
    | 10 => vx7
    | 12 => ![1032521388793,87647928543,15947328973,488400481]
    | 13 => vx7
    | 15 => ![1625416753966,87930667873,15777131306,485375931]
    | 16 => ![2396512339967,115271564201,27475272317,403571266]
    | 17 => ![1211761285243,87647928543,15551151613,488400481]
    | 18 => vx7
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt0,rt6,rt0,rt2,rt226,rt0,rt413,rt4,rt0,(193088015,1341989),rt2,rt1,rt1,rt0,rt1,rt1,rt0,rt2,(99592735,2728024),rt773,rt774,(181033288,1441831),(127314634,2101069),rt210] [rt7,rt7,rt7,rt7,rt7,rt7,rt227,rt227,rt775,rt775,rt615,rt294,rt294,rt294,rt615,rt294,rt294,rt294,rt615,rt294,rt776,rt348,rt348,(127314634,2101069),rt210],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt263,rt6,rt0,rt349,rt124,rt1,rt228,rt1,rt2,(188199074,1382481),rt4,rt0,rt2,rt0,rt2,rt0,rt1,rt0,rt777,rt460,rt461,rt778,rt462,rt103] [rt7,rt7,rt7,rt7,rt7,rt7,rt114,rt114,rt616,rt616,rt350,rt146,rt146,rt146,rt350,rt146,rt146,rt146,rt350,rt146,rt463,rt348,rt348,rt462,rt103],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt0,rt2,rt2,rt1,rt1,rt0,rt228,rt1,rt2,rt1,rt0,rt1,rt1,rt0,rt2,rt2,rt4,rt0,rt777,rt460,rt461,rt778,rt462,rt103] [rt7,rt7,rt7,rt7,rt7,rt7,rt114,rt114,rt616,rt616,rt350,rt146,rt146,rt146,rt350,rt146,rt146,rt146,rt350,rt146,rt463,rt348,rt348,rt462,rt103],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt2,rt2,rt0,rt1,rt2,rt32,rt2,rt0,rt1,rt1,rt1,rt0,rt0,rt0,rt1,rt0,rt2,rt1,rt6,rt264,(63889345,4325826),(124482539,2155445),rt464,(128195759,2084151),rt351] [rt3,rt3,rt3,rt3,rt3,rt3,rt229,rt229,rt0,rt2,rt0,rt147,rt147,rt147,rt1,rt147,rt147,rt147,rt0,rt147,(133165726,2005425),rt130,rt130,(128195759,2084151),rt351],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt1,rt2,rt2,rt6,rt4,rt32,rt0,rt83,rt0,rt0,rt0,rt2,rt0,rt4,rt1,rt1,rt2,rt0,rt2,rt264,rt295,rt296,rt464,rt130,rt35] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt0,rt0,rt0,rt29,rt29,rt29,rt0,rt29,rt29,rt29,rt4,rt29,rt297,rt130,rt130,rt130,rt35],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt0,rt2,rt2,rt0,rt1,rt32,rt0,rt83,rt0,rt6,rt1,rt6,rt2,rt0,rt2,rt0,rt1,rt1,rt0,rt264,rt295,rt296,rt464,rt130,rt35] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt0,rt0,rt144,rt29,rt29,rt29,rt144,rt29,rt29,rt29,rt144,rt29,rt297,rt130,rt130,rt130,rt35],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt0,rt0,rt2,rt4,rt0,rt32,rt0,rt83,rt1,rt0,rt0,rt1,rt0,rt4,rt1,rt0,rt4,rt0,rt0,rt264,rt295,rt296,rt464,rt130,rt35] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt2,rt414,rt144,rt29,rt29,rt29,rt144,rt29,rt29,rt29,rt144,rt29,rt297,rt130,rt130,rt130,rt35],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt14,rt0,rt9,rt2,rt0,rt14,rt0,rt83,rt0,rt1,rt4,rt0,rt14,rt1,rt9,rt2,rt4,rt1,rt10,(103614740,2611433),rt295,rt296,(182764162,1427495),rt130,rt35] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt0,rt2,rt144,rt29,rt29,rt29,rt0,rt29,rt29,rt29,rt144,rt29,rt297,rt130,rt130,rt130,rt35],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt1,rt1,rt6,rt0,rt2,rt0,rt2,rt83,rt2,rt0,rt725,rt1,rt0,rt4,rt4,rt4,rt1,rt0,rt2,rt264,rt295,rt296,rt464,rt130,rt35] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt414,rt414,rt144,rt29,rt29,rt29,rt144,rt29,rt29,rt29,rt144,rt29,rt297,rt130,rt130,rt130,rt35],
quote90 12055 87929879130 4960704619 144744250 1831066 0 0 [rt0,rt0,rt0,rt2,rt0,rt0,rt1,rt0,rt0,rt6,rt0,rt2,rt2,rt0,rt6,rt4,rt1,rt0,rt0,(103166850,2624416),(67859850,4065060),(126035519,2125628),(182571413,1429092),(128454410,2079185),(133276652,2003755)] [rt617,rt617,rt617,rt617,rt617,rt617,(80581598,3398108),(80581598,3398108),rt0,rt2,rt1,rt530,rt530,rt530,rt1,rt530,rt530,rt530,rt1,rt530,(141441520,1880801),(127702781,2093616),(127702781,2093616),(128454410,2079185),(133276652,2003755)],
quote90 9626 115270774254 230065220 202924386 1260521 0 0 [rt0,rt0,rt14,rt1,rt0,rt0,rt1,rt0,rt1,rt1,rt1,rt1,rt0,rt0,rt2,rt1,rt0,rt0,rt0,(133951432,1993593),(75809289,3623303),(129144776,2065976),(195819591,1319366),(131637855,2028433),(134847111,1980105)] [rt618,rt618,rt618,rt618,rt618,rt618,(115362637,2330547),(115362637,2330547),rt2,rt1,(246197140,1016157),rt531,rt531,rt531,(246197140,1016157),rt531,rt531,rt531,(246197140,1016157),rt531,(158010682,1671558),(137775814,1936003),(137775814,1936003),(131637855,2028433),(134847111,1980105)],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt2,rt0,rt2,rt0,rt0,rt0,rt0,rt619,rt0,rt0,rt725,rt0,rt1,rt0,rt0,rt6,rt0,rt6,rt0,rt264,(63595361,4346523),(124367553,2157653),rt464,(128110866,2085781),rt352] [rt3,rt3,rt3,rt3,rt3,rt3,rt230,rt230,rt414,rt414,rt726,rt147,rt147,rt147,rt726,rt147,rt147,rt147,rt726,rt147,(132552968,2014653),rt130,rt130,(128110866,2085781),rt352],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt1,rt0,rt33,rt0,rt0,rt32,rt2,rt83,rt0,rt2,rt0,rt1,rt2,rt0,rt0,rt2,rt1,rt1,rt0,rt264,rt295,rt296,rt464,rt130,rt35] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt414,rt2,rt144,rt29,rt29,rt29,rt144,rt29,rt29,rt29,rt144,rt29,rt297,rt130,rt130,rt130,rt35],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt1,rt9,rt9,rt4,rt4,rt10,rt1,rt10,rt0,rt1,rt725,rt0,rt14,rt0,rt2,rt4,rt2,rt4,rt4,rt264,rt295,rt296,rt464,rt130,rt35] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt0,rt1,rt4,rt29,rt29,rt29,rt0,rt29,rt29,rt29,rt0,rt29,rt297,rt130,rt130,rt130,rt35]]
private theorem success : checkAll pk1_18_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_18_2_0_0 lg mn ≤ 97068411810094622 := by decide +kernel
theorem cert : Cert pk1_18_2_0_0 vx1 97068411810094622 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_18_2_0_0 97068411810094622 ≤ 100041231980559958 := by decide +kernel
end pk1_18_2_0_0_v

namespace pk1_18_2_2_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![365229005750,95258374184,11565928776,573817388],
![0,113298199910,0,0],
![739908921003,0,10478747977,0],
vx0,
![1954636540730,0,0,358331160],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2179936398639,219840243621,23788497268,1160783700],
![24674403423001,303333560994,100873042136,0],
vx0,
![12299632015213,706756379649,0,0],
![21882395497788,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![834875124876,77543462707,14326504736,532028952]
  | some i => match i.val with
    | 1 => ![635935335963,51513310537,12004901511,249721244]
    | 3 => ![585363811893,51513310537,11046669528,249721244]
    | 4 => ![585363811893,51513310537,11046669528,249721244]
    | 5 => ![888100506876,77543462707,14326504736,532028952]
    | 7 => vx31
    | 9 => vx31
    | 10 => vx31
    | 12 => vx31
    | 13 => ![760936555023,77543462707,14326504736,532028952]
    | 15 => ![1269710616876,78472277145,14871862777,522094372]
    | 16 => ![1882540326877,100809829043,24045974919,459631767]
    | 17 => ![940742580876,77543462707,14326504360,532028952]
    | 18 => vx31
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt0,rt2,rt388,rt265,rt266,rt6,rt465,rt6,rt0,(179545470,1454154),rt0,rt1,rt0,rt0,rt2,rt0,rt2,rt2,(92607633,2942315),rt773,rt774,(181033288,1441831),(127372207,2099963),rt210] [rt8,rt8,rt8,rt8,rt8,rt8,rt267,rt267,(210724009,1216476),(210724009,1216476),rt620,rt298,rt298,rt298,rt620,rt298,rt298,rt298,rt620,rt298,rt776,rt348,rt348,(127372207,2099963),rt210],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt466,rt0,rt134,rt135,rt131,rt6,rt299,rt6,rt1,rt4,rt1,rt2,rt0,rt2,rt33,rt2,rt1,rt2,rt779,rt460,rt461,rt778,rt462,rt103] [rt8,rt8,rt8,rt8,rt8,rt8,rt132,rt132,rt621,rt621,rt353,rt148,rt148,rt148,rt353,rt148,rt148,rt148,rt353,rt148,rt463,rt348,rt348,rt462,rt103],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt0,rt211,rt134,rt0,rt131,rt6,rt299,rt6,rt2,rt0,rt1,rt0,rt2,rt0,rt6,rt0,rt0,rt2,rt779,rt460,rt461,rt778,rt462,rt103] [rt8,rt8,rt8,rt8,rt8,rt8,rt132,rt132,rt2,rt2,rt353,rt148,rt148,rt148,rt353,rt148,rt148,rt148,rt353,rt148,rt463,rt348,rt348,rt462,rt103],
quote90 12055 77542600340 5715895589 119208089 2256715 0 0 [rt1,rt0,rt4,rt1,rt1,rt268,rt2,rt727,rt2,rt2,rt1,rt0,rt0,rt0,rt0,rt0,rt6,rt0,rt6,rt231,(63173310,4376235),(124202477,2160822),rt467,rt780,rt468] [rt5,rt5,rt5,rt5,rt5,rt5,rt269,rt269,rt2,rt0,rt1,rt149,rt149,rt149,(178072833,1466351),rt149,rt149,rt149,rt4,rt149,(131673280,2027900),rt150,rt150,rt780,rt468],
quote90 12055 77542600340 5920516119 96404311 2820451 0 0 [rt0,rt1,rt2,rt1,rt0,rt43,rt2,rt1,rt1,rt1,rt0,rt1,rt2,rt1,rt0,rt2,rt6,rt1,rt2,rt231,rt394,rt395,rt467,rt150,rt104] [rt5,rt5,rt5,rt5,rt5,rt5,rt41,rt41,rt0,rt2,rt137,rt47,rt47,rt47,rt137,rt47,rt47,rt47,rt137,rt47,rt396,rt150,rt150,rt150,rt104],
quote90 12055 77542600340 5686091317 96404311 2820451 0 0 [rt0,rt4,rt1,rt0,rt2,rt43,rt1,rt1,rt2,rt2,rt0,rt6,rt0,rt2,rt1,rt2,rt2,rt1,rt0,rt231,rt394,rt395,rt467,rt150,rt104] [rt5,rt5,rt5,rt5,rt5,rt5,rt41,rt41,rt0,rt2,rt137,rt47,rt47,rt47,rt137,rt47,rt47,rt47,rt137,rt47,rt396,rt150,rt150,rt150,rt104],
quote90 12055 77542600340 6025062481 96404311 2820451 0 0 [rt0,rt1,rt728,rt2,rt84,rt43,rt2,rt4,rt6,rt0,rt781,rt0,rt2,rt1,rt0,rt2,rt0,rt0,rt0,rt231,rt394,rt395,rt467,rt150,rt104] [rt5,rt5,rt5,rt5,rt5,rt5,rt41,rt41,rt2,rt2,rt137,rt47,rt47,rt47,rt137,rt47,rt47,rt47,rt137,rt47,rt396,rt150,rt150,rt150,rt104],
quote90 12055 77542600340 5545853952 96404311 2820451 0 0 [rt0,rt0,rt6,rt2,rt84,rt43,rt33,rt1,rt6,rt0,rt781,rt0,rt0,rt0,rt0,rt2,rt0,rt1,rt0,rt231,rt394,rt395,rt467,rt150,rt104] [rt5,rt5,rt5,rt5,rt5,rt5,rt41,rt41,rt415,rt2,rt137,rt47,rt47,rt47,rt137,rt47,rt47,rt47,rt137,rt47,rt396,rt150,rt150,rt150,rt104],
quote90 12055 77542600340 6087537359 102139133 2654208 0 0 [rt0,rt1,rt2,rt2,rt1,rt4,rt14,rt532,rt9,rt1,rt0,rt14,rt0,rt9,rt9,rt2,rt4,rt0,rt2,rt231,(61862343,4468527),(123689720,2170667),rt467,(127935109,2089156),rt469] [rt5,rt5,rt5,rt5,rt5,rt5,rt270,rt270,rt0,rt0,rt0,rt300,rt300,rt300,rt0,rt300,rt300,rt300,rt0,rt300,(128940809,2069846),rt150,rt150,(127935109,2089156),rt469],
quote90 12055 78471434157 5415270766 136439037 1956133 0 0 [rt1,rt1,rt1,rt1,rt0,(170940883,1525420),rt0,rt1,rt2,rt6,(188349660,1381234),rt6,rt1,rt1,rt33,rt0,rt0,rt0,rt0,(97148742,2798871),(67107435,4111893),(125741228,2131278),(182987559,1425645),(128747204,2073563),(133128008,2005993)] [rt622,rt622,rt622,rt622,rt622,rt622,(73745574,3728464),(73745574,3728464),rt2,rt0,rt0,rt533,rt533,rt533,rt1,rt533,rt533,rt533,rt0,rt533,(139873248,1904418),(128220201,2083682),(128220201,2083682),(128747204,2073563),(133128008,2005993)],
quote90 12055 100809043203 1324038350 220605205 1160676 0 0 [rt0,rt1,rt14,rt2,rt2,rt2,rt1,rt0,rt0,rt0,rt0,rt1,rt1,rt0,rt2,rt1,rt0,rt2,rt0,(121291142,2216720),(73425268,3745949),(128212316,2083833),(193377267,1339594),(131274110,2033911),(134376133,1987198)] [rt623,rt623,rt623,rt623,rt623,rt623,(101387876,2675986),(101387876,2675986),rt2,rt4,rt0,rt534,rt534,rt534,rt1,rt534,rt534,rt534,rt0,rt534,(153041623,1728303),(136057430,1961879),(136057430,1961879),(131274110,2033911),(134376133,1987198)],
quote90 12055 77542600340 5872977722 126274145 2121046 0 0 [rt4,rt0,rt2,rt232,rt84,rt343,rt2,rt729,rt6,rt0,rt0,rt4,rt0,rt0,rt0,rt0,rt0,rt2,rt0,rt231,(63716012,4338029),(124414744,2156747),rt0,rt780,rt470] [rt5,rt5,rt5,rt5,rt5,rt5,rt271,rt271,rt415,rt2,(180447309,1446684),rt149,rt149,rt149,(180447309,1446684),rt149,rt149,rt149,(180447309,1446684),rt149,(132804444,2010866),rt150,rt150,rt780,rt470],
quote90 12055 77542600340 6087537359 96404311 2820451 0 0 [rt2,rt4,rt6,rt187,rt84,rt43,rt2,rt1,rt6,rt4,rt781,rt4,rt0,rt1,rt0,rt6,rt0,rt0,rt0,rt231,rt394,rt395,rt467,rt150,rt104] [rt5,rt5,rt5,rt5,rt5,rt5,rt41,rt41,rt2,rt415,rt137,rt47,rt47,rt47,rt137,rt47,rt47,rt47,rt137,rt47,rt396,rt150,rt150,rt150,rt104],
quote90 12055 77542600340 6087537359 112063768 2408324 0 0 [rt4,rt14,rt14,rt2,rt4,rt9,rt0,rt9,rt2,rt4,rt9,rt1,rt9,rt0,rt2,rt0,rt6,rt0,rt0,rt231,(62624596,4414865),(123987859,2164943),rt467,(128155223,2084930),rt471] [rt5,rt5,rt5,rt5,rt5,rt5,rt272,rt272,rt1,rt0,rt0,rt301,rt301,rt301,rt1,rt301,rt301,rt301,(175672058,1486235),rt301,(130529587,2045122),rt150,rt150,(128155223,2084930),rt471]]
private theorem success : checkAll pk1_18_2_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_18_2_2_0 lg mn ≤ 89165924999575852 := by decide +kernel
theorem cert : Cert pk1_18_2_2_0 vx1 89165924999575852 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_18_2_2_0 89165924999575852 ≤ 92028547962296284 := by decide +kernel
end pk1_18_2_2_0_v

namespace pk1_22_18_0_0_v
private def lg : Ledger := ⟨vx1,vx58,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx5,
vx0,
![1489476752196,24248641469,24446918464,0],
![0,4457318912,0,0],
vx0,
![0,170744214080,0,1327026225],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,109114207929,0],
vx0,
![3287079956022,184193828750,0,0],
![24504346821001,251909195716,0,692349674],
![9463804015760,0,0,0],
![0,534852056486,0,4634],
![23091419091241,230720427134,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx8
  | some i => match i.val with
    | 1 => ![635935335965,51513251478,12004901889,249721277]
    | 3 => ![585363826943,51513375787,11046669507,249721434]
    | 4 => ![585363826943,51513375787,11046669507,249721434]
    | 5 => ![1240277826965,87647904617,15551151904,488401352]
    | 7 => vx8
    | 9 => vx8
    | 10 => vx8
    | 12 => ![1032521267966,87647904617,15947329271,488401352]
    | 13 => vx8
    | 15 => ![1625121733967,87941629678,15785890381,483894261]
    | 16 => ![2402174427966,114993583339,27375735549,390151167]
    | 17 => ![1211761180967,87647904617,15551151904,488401352]
    | 18 => vx8
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt2,rt2,rt0,rt1,rt226,rt1,rt256,rt2,rt0,rt0,rt6,rt2,rt6,rt0,rt1,rt2,rt4,rt2,(149357599,1770373),(60356052,4586723),(122414854,2195145),(167587803,1562191),(117912156,2281597),rt188] [rt7,rt7,rt7,rt7,rt7,rt7,rt212,rt212,rt2,rt0,(145878246,1813989),rt535,rt535,rt535,(145878246,1813989),rt535,rt535,rt535,(145878246,1813989),rt535,(125801217,2130127),(117912349,2281593),(117912349,2281593),(117912156,2281597),rt188],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt536,rt263,rt6,rt0,rt2,rt124,rt182,rt125,rt6,rt0,rt4,rt6,rt0,rt2,rt2,rt0,rt0,rt0,rt0,(146415697,1805896),(59834698,4627941),(122210937,2199060),(166502602,1574584),rt782,rt87] [rt7,rt7,rt7,rt7,rt7,rt7,rt105,rt105,rt783,rt783,rt624,rt302,rt302,rt302,rt624,rt302,rt302,rt302,rt624,rt302,(124714551,2150991),rt784,rt784,rt782,rt87],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt536,rt2,rt537,rt4,rt2,rt1,rt0,rt125,rt0,rt0,rt1,rt6,rt0,rt0,rt1,rt1,rt1,rt1,rt0,(146415697,1805896),(59834698,4627941),(122210937,2199060),(166502602,1574584),rt782,rt87] [rt7,rt7,rt7,rt7,rt7,rt7,rt105,rt105,rt783,rt783,rt624,rt302,rt302,rt302,rt624,rt302,rt302,rt302,rt624,rt302,(124714551,2150991),rt784,rt784,rt782,rt87],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt0,rt4,rt0,rt1,rt4,rt32,rt1,rt20,rt0,rt0,rt2,rt4,rt0,rt0,rt2,rt0,(289841051,853259),rt0,rt2,(166575679,1573749),(63407379,4359757),(123608316,2172230),rt472,rt233,rt354] [rt3,rt3,rt3,rt3,rt3,rt3,rt213,rt213,rt0,rt2,rt4,rt538,rt538,rt538,(162695223,1618063),rt538,rt538,rt538,rt1,rt538,(132161155,2020553),rt273,rt273,rt233,rt354],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt6,rt2,rt2,rt2,rt0,rt32,rt1,rt20,rt1,rt2,rt2,rt0,rt1,rt4,rt4,rt2,rt6,rt0,rt1,rt539,rt540,rt541,rt472,rt233,rt36] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt2,rt0,rt283,rt70,rt70,rt70,rt283,rt70,rt70,rt70,rt283,rt70,rt542,rt273,rt273,rt233,rt36],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt4,rt2,rt2,rt2,rt1,rt1,rt1,rt20,rt0,rt2,rt1,rt6,rt0,rt33,rt1,rt0,rt1,rt1,rt1,rt539,rt540,rt541,rt472,rt233,rt36] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,(231105408,1101381),(239509333,1053923),rt283,rt70,rt70,rt70,rt283,rt70,rt70,rt70,rt283,rt70,rt542,rt273,rt273,rt233,rt36],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt0,rt0,rt0,rt0,rt2,rt1,rt1,rt20,rt33,rt2,rt2,rt6,rt0,rt6,rt0,rt0,rt2,rt0,rt1,rt539,rt540,rt541,rt472,rt233,rt36] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt2,(239509333,1053923),rt283,rt70,rt70,rt70,rt283,rt70,rt70,rt70,rt283,rt70,rt542,rt273,rt273,rt233,rt36],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt9,rt4,rt9,rt6,rt0,rt4,rt0,rt257,rt1,rt4,rt4,rt1,rt9,rt0,rt10,rt1,rt9,rt10,rt1,rt539,rt540,rt541,(169318677,1542425),rt233,rt36] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt1,rt1,rt4,rt70,rt70,rt70,rt9,rt70,rt70,rt70,rt14,rt70,rt542,(119130167,2258211),(119130167,2258211),rt233,rt36],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt2,rt4,rt6,rt0,rt0,rt0,rt1,rt20,rt6,rt0,rt2,rt33,rt0,rt6,rt0,rt2,rt4,rt2,rt0,rt539,rt540,rt541,rt472,rt233,rt36] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,(231105408,1101381),(239509333,1053923),rt283,rt70,rt70,rt70,rt283,rt70,rt70,rt70,rt283,rt70,rt542,rt273,rt273,rt233,rt36],
quote90 12055 87940839594 4960177866 144824611 1829856 0 0 [rt4,rt2,rt0,rt1,rt0,rt1,rt0,(108122484,2502297),rt0,rt2,rt4,rt6,rt0,rt0,rt6,rt2,rt0,rt0,rt0,(188963350,1376151),(67374844,4095249),(125160107,2142436),(169135847,1544513),(119001338,2260684),(129521241,2060307)] [rt234,rt234,rt234,rt234,rt234,rt234,(83083539,3296068),(83083539,3296068),rt2,rt0,(184561363,1412610),rt543,rt543,rt543,(184561363,1412610),rt543,rt543,rt543,(184561363,1412610),rt543,(140430614,1896024),(119001530,2260681),(119001530,2260681),(119001338,2260684),(129521241,2060307)],
quote90 9982 114992798114 247395612 250671290 990891 0 0 [rt6,rt1,rt14,rt4,rt1,rt0,rt4,(187504983,1388230),rt0,rt1,rt4,rt0,rt0,rt1,rt4,rt0,rt0,rt4,rt2,rt0,(75385696,3643396),(128293384,2082277),(182261379,1431660),(122891736,2185989),(131103833,2036475)] [rt625,rt625,rt625,rt625,rt625,rt625,(144082723,1841028),(144082723,1841028),rt2,rt1,rt1,rt544,rt544,rt544,rt4,rt544,rt544,rt544,rt2,rt544,(157127779,1681641),(128236467,2083370),(128236467,2083370),(122891736,2185989),(131103833,2036475)],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt0,rt0,rt6,rt0,rt4,rt0,rt2,rt20,rt6,rt0,rt2,rt2,rt0,rt6,rt4,rt1,rt2,rt6,rt2,(164916777,1592693),(63113395,4380453),(123493330,2174438),rt472,rt233,rt355] [rt3,rt3,rt3,rt3,rt3,rt3,rt214,rt214,(231105408,1101381),rt2,(161074966,1636565),rt545,rt545,rt545,(161074966,1636565),rt545,rt545,rt545,(161074966,1636565),rt545,(131548398,2029780),rt273,rt273,rt233,rt355],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt2,rt1,rt6,rt0,rt0,rt32,rt0,rt20,rt33,rt2,rt0,rt6,rt1,rt6,rt1,rt4,rt1,rt0,rt0,rt539,rt540,rt541,rt472,rt233,rt36] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt2,rt2,rt283,rt70,rt70,rt70,rt283,rt70,rt70,rt70,rt283,rt70,rt542,rt273,rt273,rt233,rt36],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt1,rt9,rt4,rt0,rt4,rt9,rt1,rt10,rt2,rt0,rt9,rt0,rt9,rt2,rt0,rt2,rt4,rt2,rt0,rt539,rt540,rt541,rt472,rt233,rt36] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt1,rt4,rt9,rt70,rt70,rt70,rt4,rt70,rt70,rt70,rt10,rt70,rt542,rt273,rt273,rt233,rt36]]
private theorem success : checkAll pk1_22_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_22_18_0_0 lg mn ≤ 92959993361559912 := by decide +kernel
theorem cert : Cert pk1_22_18_0_0 vx1 92959993361559912 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_22_18_0_0 92959993361559912 ≤ 95932813532025248 := by decide +kernel
end pk1_22_18_0_0_v

namespace pk1_22_22_4_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx44,
vx0,
![1254635487510,42596335814,108085222517,0],
vx0,
![0,219930593230,0,0],
![0,0,0,1881311492],
vx0,
vx0,
vx0,
vx0,
![0,0,0,922027542],
vx0,
vx0,
vx0,
![3227673857522,186622703412,0,0],
![22948664819000,244948530424,0,0],
vx0,
![9806490071360,519431311559,20917079074,0],
vx59] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx9
  | some i => match i.val with
    | 1 => ![635935335966,51513251478,12004901820,249721277]
    | 3 => ![585363808968,51513481146,11046669161,249721380]
    | 4 => ![585363808968,51513481146,11046669168,249721380]
    | 5 => ![1240277826967,87647904617,15551151905,488401291]
    | 7 => vx9
    | 9 => vx9
    | 10 => vx9
    | 12 => ![1032521267968,87647904617,15947329050,488400276]
    | 13 => vx9
    | 15 => ![1624570427968,87962124589,15802269875,481121036]
    | 16 => ![2340140580108,118039040586,28466245210,255415904]
    | 17 => ![1211761180968,87647904617,15551151905,488401291]
    | 18 => vx9
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt2,rt2,rt0,rt2,rt1,rt2,rt256,rt0,rt0,rt0,rt0,rt1,rt0,rt4,rt0,rt0,rt0,rt2,(127919392,2089458),(55944414,4957773),(114416423,2352229),(138736269,1921539),rt215,rt188] [rt7,rt7,rt7,rt7,rt7,rt7,rt165,rt165,(198316590,1298685),rt1,rt4,rt546,rt546,rt546,rt0,rt546,rt546,rt546,rt0,rt546,(116605960,2306676),(97612824,2785418),(97612824,2785418),rt215,rt188],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt2,rt6,rt0,rt2,rt1,rt182,rt125,rt1,rt0,rt0,rt4,rt2,rt0,rt1,rt0,rt1,rt2,rt2,(124977489,2145942),(55423060,5003767),(114212506,2357091),(137651068,1937881),rt106,rt87] [rt7,rt7,rt7,rt7,rt7,rt7,rt165,rt165,rt0,rt1,rt1,rt303,rt303,rt303,rt0,rt303,rt303,rt303,(199847725,1286003),rt303,(115519293,2327540),rt785,rt785,rt106,rt87],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt0,rt2,rt6,rt0,rt0,rt124,rt182,rt125,rt0,rt4,rt2,rt4,rt2,rt0,rt1,rt1,rt2,rt2,rt1,(124977489,2145942),(55423060,5003767),(114212506,2357091),(137651068,1937881),rt106,rt87] [rt7,rt7,rt7,rt7,rt7,rt7,rt165,rt165,rt0,rt1,rt1,rt303,rt303,rt303,rt1,rt303,rt303,rt303,rt0,rt303,(115519293,2327540),rt785,rt785,rt106,rt87],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt1,rt0,rt0,rt2,rt0,rt32,rt2,rt20,rt1,rt0,rt2,rt0,rt6,rt0,rt0,rt1,rt6,rt0,rt2,(145137471,1825144),(58995741,4694268),(115609885,2325800),rt473,rt397,rt354] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt0,rt2,rt0,rt547,rt547,rt547,rt0,rt547,rt547,rt547,rt0,rt547,(122965898,2184565),rt274,rt274,rt397,rt354],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt2,rt0,rt2,rt0,rt1,rt32,rt0,rt20,rt1,rt2,rt1,rt2,rt6,rt1,rt2,rt1,rt6,rt0,rt0,rt548,rt549,rt550,rt473,rt27,rt36] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt0,rt1,rt4,rt71,rt71,rt71,rt0,rt71,rt71,rt71,rt2,rt71,rt551,rt274,rt274,rt27,rt36],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt1,rt4,rt0,rt0,rt0,rt0,rt2,rt20,rt1,rt0,rt2,rt4,rt6,rt2,rt2,rt0,rt6,rt0,rt2,rt548,rt549,rt550,rt473,rt27,rt36] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt2,rt1,rt0,rt71,rt71,rt71,rt2,rt71,rt71,rt71,rt1,rt71,rt551,rt274,rt274,rt27,rt36],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt2,rt1,rt6,rt0,rt0,rt1,rt2,rt20,rt0,rt0,rt2,rt2,rt2,rt1,rt0,rt0,rt0,rt1,rt2,rt548,rt549,rt550,rt473,rt27,rt36] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt1,rt0,rt2,rt71,rt71,rt71,rt1,rt71,rt71,rt71,rt4,rt71,rt551,rt274,rt274,rt27,rt36],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt1,rt2,rt33,rt1,rt1,rt0,rt0,rt257,rt1,rt2,rt0,rt0,rt2,rt1,rt1,rt2,rt2,rt0,rt2,rt548,rt549,rt550,(140467143,1895474),rt27,rt36] [rt3,rt3,rt3,rt3,rt3,rt3,rt474,rt474,rt1,rt0,rt0,rt71,rt71,rt71,rt0,rt71,rt71,rt71,rt1,rt71,rt551,(98830642,2750116),(98830642,2750116),rt27,rt36],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt6,rt4,rt0,rt4,rt1,rt14,rt0,rt20,rt1,rt9,rt1,rt14,rt2,rt9,rt0,rt2,rt14,rt2,rt1,rt548,rt549,rt550,rt473,rt27,rt36] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt10,rt14,rt4,rt71,rt71,rt71,rt9,rt71,rt71,rt71,rt9,rt71,rt551,rt274,rt274,rt27,rt36],
quote90 12055 87961334513 4959192895 144974879 1827593 0 0 [rt0,rt0,rt2,rt1,rt1,rt0,rt1,(108234670,2499622),rt0,rt1,rt0,rt0,rt2,rt0,rt1,rt2,rt2,rt2,rt1,(167493070,1563273),(62957522,4391427),(117159453,2296049),(140302863,1897948),rt786,rt787] [rt356,rt356,rt356,rt356,rt356,rt356,(83169781,3292551),(83169781,3292551),rt0,rt1,rt1,rt552,rt552,rt552,rt1,rt552,rt552,rt552,rt1,rt552,(131223510,2034673),(98715057,2753466),(98715057,2753466),rt786,rt787],
quote90 6082 118038254256 91838046 250671290 990891 0 0 [rt0,rt2,rt6,rt1,rt1,rt2,rt1,(194974229,1326367),rt4,rt0,rt0,rt0,rt1,rt4,rt2,rt4,rt2,rt0,rt2,(209120184,1225533),(70334533,3914667),(120044816,2240650),(154644851,1709995),(117822049,2283327),(130977491,2038377)] [rt0,rt0,rt0,rt0,rt0,rt0,(149822284,1765067),(149822284,1765067),rt0,rt0,rt4,rt553,rt553,rt553,rt1,rt553,rt553,rt553,rt0,rt553,(146599548,1803127),(108805874,2486002),(108805874,2486002),(117822049,2283327),(130977491,2038377)],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt1,rt0,rt2,rt1,rt0,rt32,rt0,rt20,rt1,rt2,rt2,rt1,rt0,rt2,rt6,rt4,rt0,rt0,rt1,(143478570,1850126),(58701757,4717510),(115494899,2328008),rt473,rt398,rt355] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt1,rt2,rt0,rt554,rt554,rt554,rt2,rt554,rt554,rt554,rt1,rt554,(122353140,2196330),rt274,rt274,rt398,rt355],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt0,rt6,rt0,rt4,rt1,rt0,rt20,rt0,rt2,rt2,rt1,rt0,rt0,rt0,rt1,rt1,rt1,rt1,rt548,rt549,rt550,rt473,rt27,rt36] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt0,rt0,rt2,rt71,rt71,rt71,rt1,rt71,rt71,rt71,rt0,rt71,rt551,rt274,rt274,rt27,rt36],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt9,rt4,rt1,rt0,rt9,rt9,rt2,rt14,rt0,rt1,rt9,rt1,rt14,rt0,rt2,rt0,rt4,rt2,rt2,rt548,rt549,rt550,rt473,rt27,rt36] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt0,rt0,rt2,rt71,rt71,rt71,rt0,rt71,rt71,rt71,rt0,rt71,rt551,rt274,rt274,rt27,rt36]]
private theorem success : checkAll pk1_22_22_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_22_22_4_0 lg mn ≤ 89081536319610171 := by decide +kernel
theorem cert : Cert pk1_22_22_4_0 vx1 89081536319610171 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_22_22_4_0 89081536319610171 ≤ 92054356490075507 := by decide +kernel
end pk1_22_22_4_0_v

namespace pk1_26_10_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![161077463982,76355444412,18493700468,544672636],
vx0,
![1079866384740,0,0,0],
![0,65157194792,0,508937904],
![103167707745,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2012410550566,432672364709,36853999842,1262000511],
![17256144161001,272151105213,80174644713,0],
![18790716631905,0,0,0],
![0,358313050300,221218,0],
![24410036969096,233837598933,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx10
  | some i => match i.val with
    | 1 => vx11
    | 3 => ![585363815432,51513496084,11046669202,249721295]
    | 4 => ![585363815432,51513496084,11046669202,249721295]
    | 5 => ![1240277826965,87647904617,15551151904,488400999]
    | 7 => vx10
    | 9 => vx10
    | 10 => vx10
    | 12 => ![1032521344331,87647904617,15947329062,488400999]
    | 13 => vx10
    | 15 => ![1625121733967,87941629678,15785890242,483894294]
    | 16 => ![2162855533965,127391731159,31582782944,407317959]
    | 17 => ![1211761180967,87647904617,15551151904,488400999]
    | 18 => vx10
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt0,rt6,rt1,rt0,rt226,rt2,rt413,rt1,rt0,(167921742,1558378),rt0,rt4,rt0,rt0,rt1,rt4,rt2,rt0,(86612237,3152152),rt357,rt358,rt730,rt216,rt210] [rt7,rt7,rt7,rt7,rt7,rt7,rt227,rt227,(197081774,1308912),(197081774,1308912),(103221038,2622846),rt555,rt555,rt555,(103221038,2622846),rt555,rt555,rt555,(103221038,2622846),rt555,rt359,rt216,rt216,rt216,rt210],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt263,rt2,rt2,rt349,rt124,rt1,rt228,rt1,rt1,(163032802,1614208),rt0,rt1,rt1,rt1,rt6,rt0,rt0,rt0,(84090573,3254997),rt166,rt167,rt399,rt68,rt103] [rt7,rt7,rt7,rt7,rt7,rt7,rt114,rt114,rt788,rt788,rt626,rt304,rt304,rt304,rt626,rt304,rt304,rt304,rt626,rt304,rt4,rt68,rt68,rt68,rt103],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt2,rt537,rt0,rt2,rt124,rt1,rt228,rt1,rt0,rt1,rt1,rt1,rt0,rt0,rt1,rt0,rt0,rt2,(84090573,3254997),rt166,rt167,rt399,rt68,rt103] [rt7,rt7,rt7,rt7,rt7,rt7,rt114,rt114,rt788,rt788,rt626,rt304,rt304,rt304,rt626,rt304,rt304,rt304,rt626,rt304,rt235,rt68,rt68,rt68,rt103],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt2,rt2,rt6,rt2,rt2,rt32,rt6,rt4,rt4,rt2,rt1,rt0,rt0,rt0,rt0,rt1,rt2,rt0,rt6,rt475,rt627,rt628,rt217,rt28,rt351] [rt3,rt3,rt3,rt3,rt3,rt3,rt229,rt229,rt0,rt1,(116571457,2307338),rt305,rt305,rt305,(116571457,2307338),rt305,rt305,rt305,(116571457,2307338),rt305,rt789,rt28,rt28,rt28,rt351],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt1,rt1,rt0,rt2,rt2,rt32,rt0,rt83,rt2,rt4,rt0,rt2,rt4,rt1,rt0,rt0,(246701790,1013307),rt0,rt0,rt475,rt90,rt91,rt217,rt28,rt35] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt1,rt2,rt193,rt72,rt72,rt72,rt193,rt72,rt72,rt72,rt193,rt72,rt112,rt28,rt28,rt28,rt35],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt0,rt1,rt2,rt0,rt0,rt1,rt1,rt83,rt2,rt2,rt1,rt2,rt0,rt0,rt0,rt1,rt1,rt0,rt2,rt475,rt90,rt91,rt217,rt28,rt35] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt731,rt731,rt193,rt72,rt72,rt72,rt193,rt72,rt72,rt72,rt193,rt72,rt112,rt28,rt28,rt28,rt35],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt0,rt4,rt1,rt0,rt1,rt4,rt6,rt1,rt33,rt0,rt1,rt0,rt2,rt2,rt6,rt0,rt2,rt0,rt0,rt475,rt90,rt91,rt217,rt28,rt35] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt731,rt2,rt193,rt72,rt72,rt72,rt193,rt72,rt72,rt72,rt193,rt72,rt112,rt28,rt28,rt28,rt35],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt9,rt2,rt9,rt1,rt0,rt10,rt1,rt83,rt0,rt4,rt4,rt0,rt4,rt4,rt9,rt1,rt4,rt1,rt4,(90634242,3010664),rt90,rt91,rt0,rt28,rt35] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt0,rt2,rt193,rt72,rt72,rt72,rt193,rt72,rt72,rt72,rt193,rt72,rt112,rt629,rt629,rt28,rt35],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt1,rt0,rt6,rt1,rt0,rt0,rt1,rt83,rt0,rt0,rt0,rt0,rt2,rt0,rt4,rt0,rt1,rt0,rt0,rt475,rt90,rt91,rt217,rt28,rt35] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt731,rt2,rt193,rt72,rt72,rt72,rt193,rt72,rt72,rt72,rt193,rt72,rt112,rt28,rt28,rt28,rt35],
quote90 12055 87940839594 4960177866 144824611 1829856 0 0 [rt4,rt0,rt4,rt2,rt0,rt1,rt2,rt0,rt0,rt33,rt1,rt0,rt0,rt2,rt2,rt0,rt2,rt1,rt2,(90209403,3025378),(51357152,5413710),(89668499,3044112),rt0,rt630,rt790] [rt234,rt234,rt234,rt234,rt234,rt234,rt791,rt791,rt1,rt2,(133930233,1993913),rt556,rt556,rt556,(133930233,1993913),rt556,rt556,rt556,(133930233,1993913),rt556,(163902211,1604279),rt630,rt630,rt630,rt790],
quote90 0 127390948846 0 250671290 990891 0 0 [rt0,rt1,rt2,rt1,rt0,rt2,rt1,rt6,rt1,rt0,rt2,rt4,rt1,rt0,rt4,rt1,rt1,rt0,rt1,(131780172,2026290),rt631,rt632,(189246958,1373803),rt633,rt634] [rt145,rt145,rt145,rt145,rt145,rt145,(104823317,2580959),(104823317,2580959),rt2,rt6,(158185251,1669565),rt557,rt557,rt557,(158185251,1669565),rt557,rt557,rt557,(158185251,1669565),rt557,rt0,rt635,rt635,rt633,rt634],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt0,rt2,rt2,rt1,rt2,rt32,rt2,rt619,rt0,rt0,rt0,rt0,rt0,rt1,rt0,rt2,rt1,rt0,rt1,rt475,rt636,rt637,rt217,rt28,rt352] [rt3,rt3,rt3,rt3,rt3,rt3,rt230,rt230,rt0,rt1,(115285191,2332034),rt305,rt305,rt305,(115285191,2332034),rt305,rt305,rt305,(115285191,2332034),rt305,rt792,rt28,rt28,rt28,rt352],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt1,rt2,rt6,rt0,rt1,rt32,rt0,rt83,rt0,rt2,(173698193,1502583),rt0,rt0,rt0,rt1,rt0,rt0,rt1,rt4,rt475,rt90,rt91,rt217,rt28,rt35] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt731,rt0,rt193,rt72,rt72,rt72,rt193,rt72,rt72,rt72,rt193,rt72,rt112,rt28,rt28,rt28,rt35],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt4,rt4,rt14,rt2,rt14,rt10,rt0,rt14,rt1,rt0,rt1,rt1,rt9,rt2,rt0,rt1,rt2,rt0,rt2,rt475,rt90,rt91,rt217,rt28,rt35] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt1,rt1,rt193,rt72,rt72,rt72,rt193,rt72,rt72,rt72,rt193,rt72,rt112,rt28,rt28,rt28,rt35]]
private theorem success : checkAll pk1_26_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_10_0_0 lg mn ≤ 88391014550650607 := by decide +kernel
theorem cert : Cert pk1_26_10_0_0 vx1 88391014550650607 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_10_0_0 88391014550650607 ≤ 91363834721115943 := by decide +kernel
end pk1_26_10_0_0_v

namespace pk1_26_10_2_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![365229005750,95258374184,14646373940,1150251706],
vx0,
![492629652417,58147244100,2465713485,0],
vx0,
![583085492116,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2198299889838,431403532129,37950706226,18747054],
![17256144161000,272151105213,81732277121,1102061284],
vx0,
![18835172401752,358313050300,221218,0],
![24365581199249,223213452432,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![834875124878,77543387789,14326504345,532028326]
  | some i => match i.val with
    | 1 => ![635935335965,51513247379,12004901818,249721244]
    | 3 => ![585363811893,51513496085,11046669233,249721244]
    | 4 => ![585363811893,51513496085,11046669233,249721244]
    | 5 => ![888100506878,77543387789,14326504419,532028326]
    | 7 => ![718212133859,77543387789,14326504419,532028447]
    | 9 => vx60
    | 10 => vx60
    | 12 => vx60
    | 13 => ![760936554143,77543387789,14326504345,532028326]
    | 15 => ![1266050518879,78077086001,14980594235,519469624]
    | 16 => ![1684838942879,111071024488,27521417629,462689576]
    | 17 => ![940742580878,77543387789,14326504419,532028326]
    | 18 => ![718212133859,77543387789,14326504419,532028447]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt4,rt0,rt0,rt388,rt265,rt266,(322286863,739253),rt465,rt2,rt0,(154379198,1713029),rt0,rt2,rt1,rt0,rt2,rt2,rt1,rt0,(79627135,3442202),rt357,rt358,rt730,rt216,rt210] [rt8,rt8,rt8,rt8,rt8,rt8,rt267,rt267,rt638,rt638,rt416,rt194,rt194,rt194,rt416,rt194,rt194,rt194,rt416,rt194,rt359,rt216,rt216,rt216,rt210],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt466,rt211,rt134,rt135,rt131,(306413886,795027),rt299,rt6,rt1,rt1,rt0,rt1,rt4,rt1,rt6,rt1,rt1,rt4,rt639,rt166,rt167,rt399,rt68,rt103] [rt8,rt8,rt8,rt8,rt8,rt8,rt132,rt132,rt360,rt360,rt236,rt92,rt92,rt92,rt236,rt92,rt92,rt92,rt236,rt92,rt235,rt68,rt68,rt68,rt103],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt640,rt0,rt211,rt134,rt135,rt131,(306413886,795027),rt299,rt0,rt2,(149490257,1768858),rt1,rt1,rt6,rt1,rt6,rt0,rt4,rt0,rt639,rt166,rt167,rt399,rt68,rt103] [rt8,rt8,rt8,rt8,rt8,rt8,rt132,rt132,rt360,rt360,rt236,rt92,rt92,rt92,rt236,rt92,rt92,rt92,rt236,rt92,rt235,rt68,rt68,rt68,rt103],
quote90 12055 77542600340 5715895589 119208089 2256715 0 0 [rt1,rt1,rt0,rt4,rt2,rt268,rt0,rt727,rt2,rt2,rt389,rt2,rt1,rt0,rt2,rt0,rt641,rt0,rt6,rt158,rt732,rt733,rt306,rt44,rt468] [rt5,rt5,rt5,rt5,rt5,rt5,rt269,rt269,rt1,rt0,rt417,rt37,rt37,rt37,rt417,rt37,rt37,rt37,rt417,rt37,rt793,rt44,rt44,rt44,rt468],
quote90 12055 77542600340 5920516119 96404311 2820451 0 0 [rt0,rt2,rt4,rt0,rt0,rt43,rt0,rt183,rt0,rt1,rt389,rt0,rt0,rt0,rt2,rt2,rt641,rt2,rt2,rt158,rt161,rt162,rt306,rt44,rt104] [rt5,rt5,rt5,rt5,rt5,rt5,rt41,rt41,rt127,rt1,rt85,rt25,rt25,rt25,rt85,rt25,rt25,rt25,rt85,rt25,rt195,rt44,rt44,rt44,rt104],
quote90 12055 77542600340 5686091317 96404311 2820451 0 0 [rt1,rt0,rt1,rt1,rt84,rt43,rt1,rt1,rt1,rt33,rt1,rt6,rt2,rt6,rt1,rt0,rt2,rt0,rt1,rt158,rt161,rt162,rt306,rt44,rt104] [rt5,rt5,rt5,rt5,rt5,rt5,rt41,rt41,rt127,rt0,rt85,rt25,rt25,rt25,rt85,rt25,rt25,rt25,rt85,rt25,rt195,rt44,rt44,rt44,rt104],
quote90 12055 77542600340 6025062481 96404311 2820451 0 0 [rt0,rt2,rt6,rt187,rt2,rt43,rt2,rt183,rt33,rt0,rt1,rt0,rt1,rt1,rt6,rt6,rt2,rt0,rt2,rt158,rt161,rt162,rt306,rt44,rt104] [rt5,rt5,rt5,rt5,rt5,rt5,rt41,rt41,rt127,rt127,rt85,rt25,rt25,rt25,rt85,rt25,rt25,rt25,rt85,rt25,rt195,rt44,rt44,rt44,rt104],
quote90 12055 77542600340 5545853952 96404311 2820451 0 0 [rt14,rt0,rt10,rt0,rt4,rt43,rt1,rt183,rt2,rt4,rt4,rt4,rt9,rt2,rt10,rt4,rt9,rt136,rt10,rt158,rt161,rt162,rt4,rt44,rt104] [rt5,rt5,rt5,rt5,rt5,rt5,rt41,rt41,rt0,rt1,rt85,rt25,rt25,rt25,rt85,rt25,rt25,rt25,rt85,rt25,rt195,rt44,rt44,rt44,rt104],
quote90 12055 77542600340 6087537359 102139133 2654208 0 0 [rt0,rt0,(304131313,803047),rt232,rt0,rt361,rt6,rt532,rt6,rt1,rt1,rt1,rt1,rt0,rt0,rt6,rt1,rt0,rt1,rt158,rt734,rt735,rt306,rt44,rt469] [rt5,rt5,rt5,rt5,rt5,rt5,rt270,rt270,rt127,rt127,rt418,rt37,rt37,rt37,rt418,rt37,rt37,rt37,rt418,rt37,rt794,rt44,rt44,rt44,rt469],
quote90 12055 78076300108 5434260628 137436572 1941111 0 0 [rt1,rt1,rt0,rt0,rt4,rt0,rt0,rt2,rt0,rt6,(163738139,1606153),rt6,rt1,rt0,rt6,rt2,rt2,rt1,rt0,(84454378,3240159),(50570045,5498755),(89360639,3054775),(171886298,1517590),rt476,rt642] [rt237,rt237,rt237,rt237,rt237,rt237,(73580488,3737476),(73580488,3737476),rt1,rt0,(122101694,2201157),rt558,rt558,rt558,(122101694,2201157),rt558,rt558,rt558,(122101694,2201157),rt558,(161390223,1632965),rt476,rt476,rt476,rt642],
quote90 12055 111070239516 537426023 226152863 1129348 0 0 [rt1,rt4,rt4,rt0,rt0,rt2,rt2,rt0,rt0,rt0,rt0,rt1,rt2,rt1,rt1,rt0,rt1,rt4,rt1,(117456545,2290344),rt736,rt737,(186088816,1399959),rt795,rt796] [rt184,rt184,rt4,rt4,rt184,rt184,rt643,rt643,rt0,rt4,rt797,rt196,rt196,rt196,rt4,rt196,rt196,rt196,rt4,rt196,rt0,rt798,rt798,rt795,rt796],
quote90 12055 77542600340 5872977722 126274145 2121046 0 0 [rt2,rt2,(304819187,800630),rt232,rt2,rt343,rt6,rt729,rt33,rt1,rt389,rt2,rt1,rt1,rt4,rt33,rt0,rt4,rt0,rt158,rt738,rt739,rt0,rt44,rt470] [rt5,rt5,rt5,rt5,rt5,rt5,rt271,rt271,rt127,rt127,rt419,rt37,rt37,rt37,rt419,rt37,rt37,rt37,rt419,rt37,rt1,rt44,rt44,rt44,rt470],
quote90 12055 77542600340 6087537359 96404311 2820451 0 0 [rt2,rt1,rt6,rt0,rt2,rt43,rt2,rt4,rt2,rt1,rt389,rt2,rt1,rt4,rt2,rt2,rt1,rt1,rt0,rt158,rt161,rt162,rt306,rt44,rt104] [rt5,rt5,rt5,rt5,rt5,rt5,rt41,rt41,rt127,rt127,rt85,rt25,rt25,rt25,rt85,rt25,rt25,rt25,rt85,rt25,rt195,rt44,rt44,rt44,rt104],
quote90 12055 77542600340 6087537359 112063768 2408324 0 0 [rt9,rt9,rt9,rt1,rt4,(145957181,1812801),rt0,rt9,rt1,rt0,rt4,rt1,rt4,rt2,rt0,rt0,rt1,rt2,rt1,rt158,rt740,rt741,rt306,rt44,rt471] [rt5,rt5,rt5,rt5,rt5,rt5,rt272,rt272,rt0,rt4,rt420,rt37,rt37,rt37,rt420,rt37,rt37,rt37,rt420,rt37,rt799,rt44,rt44,rt44,rt471]]
private theorem success : checkAll pk1_26_10_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_10_2_0 lg mn ≤ 80576667190448620 := by decide +kernel
theorem cert : Cert pk1_26_10_2_0 vx1 80576667190448620 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_10_2_0 80576667190448620 ≤ 83439290153169052 := by decide +kernel
end pk1_26_10_2_0_v

namespace pk1_26_10_8_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![161077463982,76355444412,13833582986,1185776353],
vx0,
![500832302445,0,0,0],
![0,35427440206,0,0],
![0,0,2335591987,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2574222148606,750369135573,52997750791,62358278],
![16907999857001,0,57849237928,1239972170],
vx61,
vx45,
vx12] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx13
  | some i => match i.val with
    | 1 => ![635935335964,51513253241,12004901818,249721349]
    | 3 => ![585363811676,51513487353,11046669337,249721349]
    | 4 => ![585363811676,51513487353,11046669337,249721349]
    | 5 => ![1240277826965,87647904617,15551151903,488401234]
    | 7 => vx13
    | 9 => vx13
    | 10 => vx13
    | 12 => ![1032521344331,87647904617,15947329085,488401234]
    | 13 => vx13
    | 15 => ![1624869515966,87951001085,15793385390,482625724]
    | 16 => ![2035814700738,124628721605,33816064353,407257954]
    | 17 => ![1211761180967,87647904617,15551151903,488401234]
    | 18 => vx13
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt6,rt2,rt0,rt226,rt1,rt413,rt0,rt2,(156061918,1693813),rt0,rt1,rt4,rt2,rt6,rt1,rt4,rt0,(80495064,3401637),rt284,rt285,rt362,rt168,rt169] [rt7,rt7,rt7,rt7,rt7,rt7,rt227,rt227,rt644,rt644,rt421,rt55,rt55,rt55,rt421,rt55,rt55,rt55,rt421,rt55,rt0,rt363,rt363,rt168,rt169],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt536,rt0,rt2,rt4,rt349,rt124,rt2,rt228,rt1,rt1,rt800,rt1,rt2,rt0,rt0,rt2,rt2,rt0,rt0,rt645,rt138,rt139,rt170,rt78,rt79] [rt7,rt7,rt7,rt7,rt7,rt7,rt114,rt114,rt364,rt364,rt238,rt55,rt55,rt55,rt238,rt55,rt55,rt55,rt238,rt55,rt4,rt171,rt171,rt78,rt79],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt4,rt537,rt1,rt0,rt124,rt1,rt228,rt0,rt2,rt800,rt2,rt0,rt1,rt0,rt33,rt4,(180342839,1447550),rt0,rt645,rt138,rt139,rt170,rt78,rt79] [rt7,rt7,rt7,rt7,rt7,rt7,rt114,rt114,rt364,rt364,rt238,rt55,rt55,rt55,rt238,rt55,rt55,rt55,rt238,rt55,rt1,rt171,rt171,rt78,rt79],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt0,rt1,rt0,rt1,rt2,rt32,rt1,rt1,rt0,rt0,rt275,rt2,rt0,rt0,rt2,rt2,rt2,rt0,rt6,rt172,rt422,rt423,rt66,rt22,rt307] [rt3,rt3,rt3,rt3,rt3,rt3,rt229,rt229,rt0,(171553699,1520345),rt424,rt11,rt11,rt11,rt424,rt11,rt11,rt11,rt424,rt11,rt0,rt54,rt54,rt22,rt307],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt0,rt0,rt0,rt0,rt2,rt32,rt4,rt83,rt0,rt0,rt275,rt1,rt4,rt0,rt0,rt0,rt801,rt559,rt0,rt172,rt56,rt57,rt66,rt22,rt30] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt119,rt1,rt58,rt11,rt11,rt11,rt58,rt11,rt11,rt11,rt58,rt11,rt0,rt54,rt54,rt22,rt30],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt1,rt0,rt0,rt1,rt0,rt0,rt2,rt83,rt0,rt6,rt275,rt33,rt4,rt6,rt1,rt2,rt1,rt4,rt0,rt172,rt56,rt57,rt66,rt22,rt30] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt119,rt119,rt58,rt11,rt11,rt11,rt58,rt11,rt11,rt11,rt58,rt11,rt1,rt54,rt54,rt22,rt30],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt4,rt0,rt33,rt1,rt0,rt1,rt2,rt83,rt2,rt2,rt275,rt1,rt0,rt0,rt2,rt2,rt2,rt1,rt2,rt172,rt56,rt57,rt66,rt22,rt30] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt119,rt119,rt58,rt11,rt11,rt11,rt58,rt11,rt11,rt11,rt58,rt11,rt258,rt54,rt54,rt22,rt30],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt4,rt1,rt6,rt1,rt2,rt1,rt0,rt83,rt1,rt0,(163859683,1604765),rt2,rt0,rt0,rt0,rt2,rt0,rt1,rt0,(84517069,3237602),rt56,rt57,rt646,rt22,rt30] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt119,rt119,rt58,rt197,rt197,rt197,rt58,rt197,rt197,rt197,rt58,rt197,rt0,rt477,rt477,rt22,rt30],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt0,rt2,rt2,rt1,rt4,rt9,rt83,rt4,rt4,rt1,rt9,rt0,rt14,rt9,rt2,rt4,rt0,rt1,rt172,rt56,rt57,rt66,rt22,rt30] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt14,rt9,rt58,rt11,rt11,rt11,rt58,rt11,rt11,rt11,rt58,rt11,rt0,rt54,rt54,rt22,rt30],
quote90 12055 87950217584 4959727167 144893370 1828820 0 0 [rt0,rt0,rt0,rt0,rt0,rt1,rt2,rt2,rt0,rt2,rt1,rt2,rt0,rt4,rt2,rt0,rt0,rt2,rt0,(84111953,3254125),(50113415,5548315),(87778230,3109583),(161732146,1629061),rt802,rt803] [rt239,rt239,rt239,rt239,rt239,rt239,rt647,rt647,rt0,rt1,rt425,rt198,rt198,rt198,rt425,rt198,rt198,rt198,rt425,rt198,rt4,(113792377,2367108),(113792377,2367108),rt802,rt803],
quote90 0 124627940119 0 250671290 990891 0 0 [rt1,rt1,rt6,rt0,rt0,rt6,rt1,rt2,rt4,rt0,rt4,rt0,rt2,rt0,rt6,rt6,rt1,rt0,rt2,(131540057,2029906),(54349964,5108031),(89435267,3052191),(182142881,1432641),(116585978,2307059),(129215188,2064916)] [rt400,rt400,rt400,rt400,rt400,rt400,rt804,rt804,rt2,(243301267,1032510),rt648,rt9,rt9,rt9,rt648,rt9,rt9,rt9,rt648,rt9,rt2,(128153077,2084971),(128153077,2084971),(116585978,2307059),(129215188,2064916)],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt2,rt4,rt0,rt1,rt2,rt32,rt4,rt1,rt0,rt0,rt275,rt2,rt0,rt0,rt1,rt2,rt4,rt2,rt2,rt172,rt426,rt427,rt66,rt22,rt308] [rt3,rt3,rt3,rt3,rt3,rt3,rt230,rt230,rt4,rt742,rt428,rt11,rt11,rt11,rt428,rt11,rt11,rt11,rt428,rt11,(195202889,1324473),rt54,rt54,rt22,rt308],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt1,rt6,rt0,rt0,rt0,rt0,rt83,rt0,rt2,rt275,rt2,rt1,rt1,rt1,rt33,rt2,rt9,rt2,rt172,rt56,rt57,rt66,rt22,rt30] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt119,rt119,rt58,rt11,rt11,rt11,rt58,rt11,rt11,rt11,rt58,rt11,rt0,rt54,rt54,rt22,rt30],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt9,rt14,rt14,rt2,rt14,rt14,rt2,rt4,rt0,rt2,rt275,rt2,rt4,rt2,rt0,rt0,rt2,rt559,rt1,rt172,rt56,rt57,rt66,rt22,rt30] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt119,rt1,rt58,rt11,rt11,rt11,rt58,rt11,rt11,rt11,rt58,rt11,rt258,rt54,rt54,rt22,rt30]]
private theorem success : checkAll pk1_26_10_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_10_8_0 lg mn ≤ 85673172075068448 := by decide +kernel
theorem cert : Cert pk1_26_10_8_0 vx1 85673172075068448 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_10_8_0 85673172075068448 ≤ 88645992245533784 := by decide +kernel
end pk1_26_10_8_0_v

namespace pk1_26_18_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![161077463982,76355444412,11667003246,962330230],
vx0,
![1224128172727,0,8799855169,0],
![601938466560,0,0,0],
![0,88036757346,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1513761727764,390650887554,19818172547,2151014385],
![17780971077000,272439444732,63009973550,0],
vx0,
![15955587327360,390113521440,25707297080,0],
vx59] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx14
  | some i => match i.val with
    | 1 => ![635935335965,51513251478,12004901643,249721277]
    | 3 => ![585363810037,51513481146,11046669235,249721277]
    | 4 => ![585363810037,51513481146,11046669235,249721277]
    | 5 => ![1240277826966,87647904617,15551151649,488400655]
    | 7 => vx14
    | 9 => vx14
    | 10 => vx14
    | 12 => ![1032521267967,87647904617,15947329025,488400507]
    | 13 => vx14
    | 15 => ![1624570427967,87962124589,15802269873,481121655]
    | 16 => ![2271035278583,183754112129,29681063595,255415904]
    | 17 => ![1211761180967,87647904617,15551151649,488400655]
    | 18 => vx14
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt1,rt6,rt4,(221830220,1153759),rt226,rt0,rt413,rt4,rt0,rt1,rt0,rt2,rt0,rt0,rt1,rt0,rt2,rt0,(91804758,2970122),rt390,rt560,(133311334,2003232),rt215,rt188] [rt7,rt7,rt7,rt7,rt7,rt7,rt227,rt227,rt743,rt743,rt429,rt199,rt199,rt199,rt429,rt199,rt199,rt199,rt429,rt199,rt391,rt805,rt805,rt215,rt188],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt263,rt6,rt1,rt349,rt124,rt1,rt228,rt2,rt1,rt0,rt4,rt0,rt0,rt2,rt2,rt1,rt0,rt0,rt649,rt189,rt309,rt806,rt106,rt87] [rt7,rt7,rt7,rt7,rt7,rt7,rt114,rt114,rt2,rt2,rt240,rt93,rt93,rt93,rt240,rt93,rt93,rt93,rt240,rt93,rt190,rt478,rt478,rt106,rt87],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt0,rt6,rt1,rt0,rt1,rt0,rt228,rt1,rt0,rt1,rt2,rt0,rt0,rt0,rt1,rt0,rt0,rt1,rt649,rt189,rt309,rt806,rt106,rt87] [rt7,rt7,rt7,rt7,rt7,rt7,rt114,rt114,rt744,rt2,rt240,rt93,rt93,rt93,rt240,rt93,rt93,rt93,rt240,rt93,rt190,rt478,rt478,rt106,rt87],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt2,rt6,rt2,rt1,rt1,rt32,rt1,rt0,rt2,rt1,rt1,rt1,rt1,rt0,rt1,rt4,rt6,rt2,rt6,rt173,rt561,rt807,rt126,rt397,rt354] [rt3,rt3,rt3,rt3,rt3,rt3,rt229,rt229,rt1,rt1,rt4,rt94,rt94,rt94,rt479,rt94,rt94,rt94,rt479,rt94,rt562,rt10,rt10,rt397,rt354],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt0,rt4,rt2,rt1,rt1,rt32,rt0,rt83,rt2,rt0,rt1,rt2,rt2,rt2,rt0,rt2,rt6,rt0,rt0,rt173,rt73,rt151,rt126,rt27,rt36] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt1,rt0,rt4,rt15,rt15,rt15,rt63,rt15,rt15,rt15,rt63,rt15,rt74,rt10,rt10,rt27,rt36],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt0,rt1,rt2,rt1,rt0,rt32,rt4,rt83,rt2,rt6,rt0,rt2,rt4,rt6,rt0,rt0,rt0,rt0,rt0,rt173,rt73,rt151,rt126,rt27,rt36] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt0,rt4,rt63,rt15,rt15,rt15,rt63,rt15,rt15,rt15,rt63,rt15,rt74,rt10,rt10,rt27,rt36],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt0,rt1,rt6,rt0,rt1,rt32,rt0,rt83,rt1,rt0,rt1,rt2,rt0,rt4,rt0,rt0,rt1,rt1,rt2,rt173,rt73,rt151,rt126,rt27,rt36] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt2,rt2,rt63,rt15,rt15,rt15,rt63,rt15,rt15,rt15,rt63,rt15,rt74,rt10,rt10,rt27,rt36],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt0,rt0,rt6,rt1,rt1,(180510702,1446159),rt0,rt83,rt0,rt0,rt0,rt0,rt0,rt4,rt0,rt9,rt0,rt1,rt0,(95826762,2837193),rt73,rt151,(135042208,1977167),rt27,rt36] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,(218048958,1175112),(218048958,1175112),rt63,rt15,rt15,rt15,rt63,rt15,rt15,rt15,rt63,rt15,rt74,rt808,rt808,rt27,rt36],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt1,rt0,rt2,rt1,rt0,rt9,rt9,rt1,rt9,rt4,(183765326,1419203),rt14,rt4,rt14,rt1,rt4,rt1,rt1,rt1,rt173,rt73,rt151,rt126,rt27,rt36] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt9,rt4,rt63,rt15,rt15,rt15,rt63,rt15,rt15,rt15,rt63,rt15,rt74,rt10,rt10,rt27,rt36],
quote90 12055 87961334513 4959192895 144974879 1827593 0 0 [rt1,rt2,rt1,rt0,rt0,(181635213,1436846),rt2,rt4,rt1,rt33,rt1,rt2,rt0,rt1,rt2,rt0,rt0,rt1,rt2,(95445027,2848259),(52839960,5255834),(92364706,2950728),(134877928,1979641),rt786,rt787] [rt356,rt356,rt356,rt356,rt356,rt356,(80543430,3399665),(80543430,3399665),rt0,rt0,(162909990,1615610),rt563,rt563,rt563,rt1,rt563,rt563,rt563,(162909990,1615610),rt563,rt4,(94898150,2864112),(94898150,2864112),rt786,rt787],
quote90 0 183753331310 0 202924386 1260521 0 0 [rt4,rt2,rt1,rt1,rt2,rt4,rt1,rt1,rt0,rt2,rt2,rt2,rt1,rt4,rt0,rt0,rt0,rt0,rt0,(131968168,2023459),rt564,rt809,(150595701,1756235),rt810,rt811] [rt0,rt128,rt128,rt128,rt128,rt128,rt650,rt650,rt0,rt0,rt430,rt200,rt200,rt200,rt430,rt200,rt200,rt200,rt430,rt200,rt565,rt812,rt812,rt810,rt811],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt1,rt1,rt6,rt2,rt0,rt1,rt2,rt619,rt2,rt0,rt1,rt1,rt2,rt0,rt0,rt0,rt0,rt2,rt0,rt173,rt566,rt813,rt126,rt398,rt355] [rt3,rt3,rt3,rt3,rt3,rt3,rt230,rt230,rt2,rt2,rt431,rt94,rt94,rt94,rt431,rt94,rt94,rt94,rt431,rt94,rt567,rt10,rt10,rt398,rt355],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt0,rt6,rt0,rt2,rt0,rt1,rt83,rt4,rt1,rt0,rt1,rt2,rt1,rt0,rt2,rt1,rt0,rt2,rt173,rt73,rt151,rt126,rt27,rt36] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt432,rt2,rt63,rt15,rt15,rt15,rt63,rt15,rt15,rt15,rt63,rt15,rt74,rt10,rt10,rt27,rt36],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt1,rt14,rt1,rt1,rt9,rt9,rt1,rt4,rt2,rt0,rt1,rt1,rt10,rt2,rt0,rt0,rt4,rt2,rt0,rt173,rt73,rt151,rt126,rt27,rt36] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt0,rt2,rt63,rt15,rt15,rt15,rt63,rt15,rt15,rt15,rt63,rt15,rt74,rt10,rt10,rt27,rt36]]
private theorem success : checkAll pk1_26_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_18_0_0 lg mn ≤ 89006529501808095 := by decide +kernel
theorem cert : Cert pk1_26_18_0_0 vx1 89006529501808095 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_18_0_0 89006529501808095 ≤ 91979349672273431 := by decide +kernel
end pk1_26_18_0_0_v

namespace pk1_26_18_16_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![161077463982,76355444412,2246513395,544672636],
![0,0,18220345020,0],
![1197823889877,88036757346,0,0],
![628242749410,0,0,0],
![0,0,0,417657594],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1513761727764,626938453571,24078099237,2744052047],
![19090484699017,0,42901412686,0],
![12573960804294,0,0,0],
![0,647156103028,33814269229,0],
vx62] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx15
  | some i => match i.val with
    | 1 => ![635935335964,51513251478,12004901708,249721277]
    | 3 => vx46
    | 4 => vx46
    | 5 => ![1240277826965,87647904617,15551151714,488400276]
    | 7 => vx15
    | 9 => vx15
    | 10 => vx15
    | 12 => ![1032521301950,87647904617,15947329420,488400507]
    | 13 => vx15
    | 15 => ![1624215865907,87975298412,15812802430,479337854]
    | 16 => ![2271035285950,121684695154,29681063409,300253567]
    | 17 => ![1211761180967,87647904617,15551151714,488400276]
    | 18 => vx15
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt6,rt4,rt2,rt226,rt0,rt413,rt2,rt0,rt1,rt0,rt2,rt1,rt0,rt4,rt0,rt0,rt2,(91804758,2970122),rt390,rt814,(115362711,2330546),rt241,rt242] [rt7,rt7,rt7,rt7,rt7,rt7,rt227,rt227,rt0,rt743,rt429,rt199,rt199,rt199,rt429,rt199,rt199,rt199,rt429,rt199,rt391,rt651,rt651,rt241,rt242],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt263,rt0,rt0,rt2,rt1,rt2,rt228,rt0,rt2,rt1,rt1,rt0,rt0,rt0,rt6,rt0,rt4,rt1,rt649,rt189,rt10,rt652,rt115,rt116] [rt7,rt7,rt7,rt7,rt7,rt7,rt114,rt114,rt744,rt2,rt240,rt93,rt93,rt93,rt240,rt93,rt93,rt93,rt240,rt93,rt190,rt365,rt365,rt115,rt116],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt2,rt6,rt0,rt2,rt124,rt2,rt228,rt1,rt1,rt1,rt0,rt2,rt1,rt1,rt1,rt1,rt0,rt1,rt649,rt189,rt10,rt652,rt115,rt116] [rt7,rt7,rt7,rt7,rt7,rt7,rt114,rt114,rt2,rt744,rt240,rt93,rt93,rt93,rt240,rt93,rt93,rt93,rt240,rt93,rt190,rt365,rt365,rt115,rt116],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt1,rt0,rt0,rt2,rt0,rt32,rt1,rt0,rt0,rt0,rt1,rt0,rt1,rt0,rt4,rt2,rt6,rt2,rt6,rt173,rt561,(96095435,2829405),rt174,rt366,rt367] [rt3,rt3,rt3,rt3,rt3,rt3,rt229,rt229,rt1,rt0,rt479,rt94,rt94,rt94,rt479,rt94,rt94,rt94,rt479,rt94,rt562,rt80,rt80,rt366,rt367],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt0,rt0,rt1,rt1,rt0,rt32,rt0,rt4,rt4,rt2,rt1,rt0,rt0,rt4,rt2,rt0,rt6,rt1,rt0,rt173,rt73,rt201,rt174,rt23,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt2,rt4,rt63,rt15,rt15,rt15,rt63,rt15,rt15,rt15,rt63,rt15,rt74,rt80,rt80,rt23,rt38],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt2,rt0,rt33,rt2,rt0,rt1,rt2,rt83,rt1,rt2,rt0,rt1,rt1,rt0,rt1,rt2,rt0,rt4,rt0,rt173,rt73,rt201,rt174,rt23,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt432,rt432,rt63,rt15,rt15,rt15,rt63,rt15,rt15,rt15,rt63,rt15,rt74,rt80,rt80,rt23,rt38],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt1,rt0,rt2,rt2,rt1,rt1,rt6,rt83,rt6,rt4,rt0,rt0,rt1,rt2,rt6,rt0,rt4,rt0,rt0,rt173,rt73,rt201,rt174,rt23,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt432,rt2,rt63,rt15,rt15,rt15,rt63,rt15,rt15,rt15,rt63,rt15,rt74,rt80,rt80,rt23,rt38],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt1,rt0,rt9,rt1,rt2,rt14,rt1,rt83,rt0,rt14,rt10,rt1,rt1,rt0,rt4,rt0,rt1,rt1,rt4,(95826762,2837193),rt73,rt201,(117093585,2297313),rt23,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt2,rt2,rt63,rt15,rt15,rt15,rt63,rt15,rt15,rt15,rt63,rt15,rt74,rt653,rt653,rt23,rt38],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt0,rt6,rt0,rt1,rt32,rt1,rt83,rt0,rt2,(183765326,1419203),rt4,rt1,rt6,rt1,rt1,rt0,rt1,rt0,rt173,rt73,rt201,rt174,rt23,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt2,rt432,rt63,rt15,rt15,rt15,rt63,rt15,rt15,rt15,rt63,rt15,rt74,rt80,rt80,rt23,rt38],
quote90 12055 87974514089 4958559494 145071511 1826138 0 0 [rt4,rt0,rt0,rt1,rt4,(181756281,1435843),rt2,rt0,rt2,rt6,rt0,rt6,rt0,rt0,rt6,rt2,rt1,rt1,rt1,(95472745,2847455),(52836305,5256192),(97643573,2784527),(116941233,2300238),rt480,rt481] [rt175,rt175,rt175,rt175,rt175,rt175,(80527438,3400317),(80527438,3400317),rt4,rt1,rt1,rt568,rt568,rt568,(162893998,1615793),rt568,rt568,rt568,(162893998,1615793),rt568,(139073094,1916467),rt654,rt654,rt480,rt481],
quote90 1413 121683910002 4958077 170456489 1529432 0 0 [rt2,rt1,rt9,rt4,rt2,rt2,rt1,rt0,rt1,rt1,rt2,rt0,rt0,rt0,rt0,rt1,rt1,rt1,rt2,(131968168,2023459),rt564,(100251716,2708921),(132647078,2013235),rt655,rt656] [rt128,rt128,rt128,rt128,rt1,rt0,rt650,rt650,rt1,rt2,rt430,rt200,rt200,rt200,rt430,rt200,rt200,rt200,rt430,rt200,rt565,rt657,rt657,rt655,rt656],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt1,rt0,rt6,rt1,rt1,rt32,rt2,rt619,rt1,rt2,rt0,rt0,rt0,rt1,rt1,rt0,rt2,rt1,rt0,rt173,rt566,(95980449,2832738),rt174,rt368,rt369] [rt3,rt3,rt3,rt3,rt3,rt3,rt230,rt230,rt432,rt2,rt431,rt94,rt94,rt94,rt431,rt94,rt94,rt94,rt431,rt94,rt567,rt80,rt80,rt368,rt369],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt9,rt0,rt2,rt0,rt4,rt0,rt0,rt83,rt0,rt2,rt0,rt0,rt0,rt4,rt0,rt0,rt0,rt4,rt0,rt173,rt73,rt201,rt174,rt23,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt2,rt432,rt63,rt15,rt15,rt15,rt63,rt15,rt15,rt15,rt63,rt15,rt74,rt80,rt80,rt23,rt38],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt1,rt4,rt9,rt0,rt14,rt4,rt1,rt9,rt2,rt0,rt0,rt0,rt9,rt6,rt2,rt0,rt1,rt0,rt1,rt173,rt73,rt201,rt174,rt23,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt0,rt0,rt63,rt15,rt15,rt15,rt63,rt15,rt15,rt15,rt63,rt15,rt74,rt80,rt80,rt23,rt38]]
private theorem success : checkAll pk1_26_18_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_18_16_0 lg mn ≤ 87928732829794369 := by decide +kernel
theorem cert : Cert pk1_26_18_16_0 vx1 87928732829794369 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_18_16_0 87928732829794369 ≤ 90901553000259705 := by decide +kernel
end pk1_26_18_16_0_v

namespace pk1_26_18_18_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![365229005750,95258374184,5609655798,1057822954],
![0,81737166145,13475589573,0],
![591547486691,0,0,0],
vx0,
![1087703154140,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1739148117541,624959261501,25461482161,2660238595],
![19090484699017,0,42613279036,0],
vx0,
![12573960804294,448189766995,35373358748,0],
![24615451164691,188342189533,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![834875209747,77543387789,14326504830,532029271]
  | some i => match i.val with
    | 1 => ![635935335963,51513247379,12004901587,249721244]
    | 3 => ![585363842948,51513399081,11046669484,249721997]
    | 4 => ![585363842948,51513399081,11046669484,249721997]
    | 5 => ![888100506876,77543387789,14326504830,532029271]
    | 7 => vx32
    | 9 => vx32
    | 10 => vx32
    | 12 => vx32
    | 13 => ![760936716007,77543387789,14326504830,532029271]
    | 15 => ![1267449768861,78594086263,14939025428,509601260]
    | 16 => ![1776371819587,156896010509,25912336539,300253567]
    | 17 => ![940742580876,77543387789,14326504830,532029271]
    | 18 => vx32
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt1,rt815,rt2,rt265,rt266,rt6,rt465,rt6,rt4,rt1,rt1,rt4,rt1,rt1,rt33,rt1,rt0,rt0,(84819656,3225262),rt390,rt814,(113597037,2371766),rt241,rt242] [rt8,rt8,rt8,rt8,rt8,rt8,rt267,rt267,rt816,rt816,rt658,rt310,rt310,rt310,rt658,rt310,rt310,rt310,rt658,rt310,rt391,(79925240,3428061),(79925240,3428061),rt241,rt242],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt0,rt211,rt134,rt135,rt131,rt6,rt299,rt2,rt1,(159557390,1653896),rt0,rt0,rt0,rt0,rt6,rt0,rt0,rt0,rt817,rt189,rt10,(112511837,2397640),rt115,rt116] [rt8,rt8,rt8,rt8,rt8,rt8,rt132,rt132,rt482,rt482,rt370,rt152,rt152,rt152,rt370,rt152,rt152,rt152,rt370,rt152,rt190,rt818,rt818,rt115,rt116],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt1,rt211,rt134,rt135,rt131,rt6,rt299,rt6,rt0,(159557390,1653896),rt1,rt1,rt0,rt4,rt2,rt2,rt1,rt2,rt817,rt189,rt10,(112511837,2397640),rt115,rt116] [rt8,rt8,rt8,rt8,rt8,rt8,rt132,rt132,rt482,rt482,rt370,rt152,rt152,rt152,rt370,rt152,rt152,rt152,rt370,rt152,rt190,rt818,rt818,rt115,rt116],
quote90 12055 77542600340 5715895589 119208089 2256715 0 0 [rt2,rt0,rt0,rt0,rt1,rt268,rt1,rt727,rt1,rt0,(170468080,1529336),rt1,rt1,rt2,rt0,rt0,rt819,rt2,rt2,rt243,rt820,(95815373,2837523),rt433,rt659,rt660] [rt5,rt5,rt5,rt5,rt5,rt5,rt269,rt269,rt1,rt0,rt661,rt95,rt95,rt95,rt661,rt95,rt95,rt95,rt661,rt95,rt821,rt244,rt244,rt659,rt660],
quote90 12055 77542600340 5920516119 96404311 2820451 0 0 [rt0,rt1,rt4,rt4,rt0,rt43,rt2,rt1,rt2,rt2,rt0,rt2,rt1,rt1,rt0,rt2,rt819,rt4,rt0,rt243,rt218,rt745,rt433,rt69,rt140] [rt5,rt5,rt5,rt5,rt5,rt5,rt41,rt41,rt0,rt259,rt141,rt48,rt48,rt48,rt141,rt48,rt48,rt48,rt141,rt48,rt219,rt244,rt244,rt69,rt140],
quote90 12055 77542600340 5686091317 96404311 2820451 0 0 [rt1,rt0,rt0,rt0,rt1,rt43,rt0,rt183,rt0,rt6,rt4,rt6,rt2,rt6,rt1,rt1,rt2,rt0,rt0,rt243,rt218,rt745,rt433,rt69,rt140] [rt5,rt5,rt5,rt5,rt5,rt5,rt41,rt41,rt0,rt0,rt141,rt48,rt48,rt48,rt141,rt48,rt48,rt48,rt141,rt48,rt219,rt244,rt244,rt69,rt140],
quote90 12055 77542600340 6025062481 96404311 2820451 0 0 [rt0,rt2,rt6,rt187,rt84,rt43,rt6,rt183,rt6,rt2,rt1,rt0,rt1,rt2,rt1,rt6,rt0,rt1,rt1,rt243,rt218,rt745,rt433,rt69,rt140] [rt5,rt5,rt5,rt5,rt5,rt5,rt41,rt41,rt259,rt259,rt141,rt48,rt48,rt48,rt141,rt48,rt48,rt48,rt141,rt48,rt219,rt244,rt244,rt69,rt140],
quote90 12055 77542600340 5545853952 96404311 2820451 0 0 [rt9,rt0,rt9,rt2,rt1,rt43,rt1,rt1,rt0,rt14,rt10,rt1,rt1,rt1,rt9,rt4,rt1,rt4,rt9,rt243,rt218,rt745,rt433,rt69,rt140] [rt5,rt5,rt5,rt5,rt5,rt5,rt41,rt41,rt1,rt1,rt141,rt48,rt48,rt48,rt141,rt48,rt48,rt48,rt141,rt48,rt219,rt244,rt244,rt69,rt140],
quote90 12055 77542600340 6087537359 102139133 2654208 0 0 [rt0,rt1,(304131313,803047),rt232,rt2,rt361,rt6,rt532,rt6,rt6,rt1,rt0,rt1,rt0,rt0,rt6,rt4,rt0,rt6,rt243,rt822,(95302616,2852387),rt433,rt662,rt663] [rt5,rt5,rt5,rt5,rt5,rt5,rt270,rt270,rt259,rt259,rt664,rt311,rt311,rt311,rt664,rt311,rt311,rt311,rt664,rt311,rt823,rt244,rt244,rt662,rt663],
quote90 12055 78593305303 5409413725 137055208 1946854 0 0 [rt1,rt0,rt0,rt0,rt0,rt1,rt2,rt4,rt0,rt2,rt0,rt2,rt0,rt2,rt2,rt2,rt0,rt2,rt2,(89537508,3048649),(52072962,5336369),(97345008,2793182),(115627370,2325465),(109301666,2474181),(124910333,2147231)] [rt665,rt665,rt665,rt665,rt665,rt665,(73643601,3734030),(73643601,3734030),rt0,rt0,(149387879,1770028),rt569,rt569,rt569,rt4,rt569,rt569,rt569,rt1,rt569,(137063861,1946724),(81353753,3366616),(81353753,3366616),(109301666,2474181),(124910333,2147231)],
quote90 0 156895229690 0 237727788 1063984 0 0 [rt2,rt0,rt4,rt4,rt1,rt4,rt1,rt0,rt2,rt2,rt1,rt2,rt0,rt0,rt1,rt1,rt1,rt0,rt0,(118414643,2271949),rt824,(99397113,2733695),(128054676,2086860),(110816721,2438057),(125946834,2127331)] [rt191,rt191,rt191,rt191,rt1,rt191,rt825,rt825,rt2,rt0,rt1,rt312,rt312,rt312,rt1,rt312,rt312,rt312,rt0,rt312,(150873752,1753059),(90097427,3029256),(90097427,3029256),(110816721,2438057),(125946834,2127331)],
quote90 12055 77542600340 5872977722 126274145 2121046 0 0 [rt0,rt1,rt0,rt2,rt84,rt343,rt6,rt1,rt6,rt2,rt1,rt1,rt0,rt2,rt0,rt2,rt0,rt2,rt2,rt243,rt826,(96027640,2831370),rt433,rt666,rt667] [rt5,rt5,rt5,rt5,rt5,rt5,rt271,rt271,rt259,rt259,rt668,rt95,rt95,rt95,rt668,rt95,rt95,rt95,rt668,rt95,rt827,rt244,rt244,rt666,rt667],
quote90 12055 77542600340 6087537359 96404311 2820451 0 0 [rt0,rt0,rt728,rt2,rt84,rt43,rt2,rt1,rt6,rt0,(170468080,1529336),rt0,rt4,rt0,rt0,rt6,rt4,rt0,rt2,rt243,rt218,rt745,rt433,rt69,rt140] [rt5,rt5,rt5,rt5,rt5,rt5,rt41,rt41,rt259,rt259,rt141,rt48,rt48,rt48,rt141,rt48,rt48,rt48,rt141,rt48,rt219,rt244,rt244,rt69,rt140],
quote90 12055 77542600340 6087537359 112063768 2408324 0 0 [rt9,rt4,rt4,rt0,rt14,(145957181,1812801),rt0,rt9,rt0,rt0,rt1,rt0,rt10,rt0,rt0,rt2,rt0,rt1,rt0,rt243,rt828,(95600755,2843744),rt433,rt829,rt669] [rt5,rt5,rt5,rt5,rt5,rt5,rt272,rt272,rt0,rt0,rt670,rt95,rt95,rt95,rt670,rt95,rt95,rt95,rt670,rt95,rt830,rt244,rt244,rt829,rt669]]
private theorem success : checkAll pk1_26_18_18_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_18_18_0 lg mn ≤ 80077992411951285 := by decide +kernel
theorem cert : Cert pk1_26_18_18_0 vx1 80077992411951285 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_18_18_0 80077992411951285 ≤ 82940615374671717 := by decide +kernel
end pk1_26_18_18_0_v

namespace pk1_26_18_2_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![365229005750,95258374184,19085245370,1057822954],
vx0,
![1679250640830,0,0,0],
vx0,
vx0,
![0,81737166145,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1739148117541,661111140215,25436996904,55327555],
![17780971077000,0,59997409353,1956566209],
vx0,
![15955587327360,600380077814,25755375712,0],
vx47] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![834875209749,77543387789,14326504534,532028552]
  | some i => match i.val with
    | 1 => ![635935335965,51513247379,12004901809,249721244]
    | 3 => ![585363811893,51513383227,11046669718,249721244]
    | 4 => ![585363811397,51513383227,11046669718,249721244]
    | 5 => ![888100506878,77543387789,14326504534,532028552]
    | 7 => vx33
    | 9 => vx33
    | 10 => vx33
    | 12 => vx33
    | 13 => ![760936716009,77543387789,14326504534,532028552]
    | 15 => ![1266859500669,78376007762,14956559742,513764537]
    | 16 => ![1776371819589,106278521525,25912336955,284580617]
    | 17 => ![940742580878,77543387789,14326504534,532028552]
    | 18 => vx33
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt2,rt6,rt388,rt265,rt266,rt2,rt465,rt6,rt2,(164446330,1598066),rt0,rt0,rt0,rt1,rt6,rt0,rt0,rt2,(84819656,3225262),rt390,rt560,(133256885,2004052),rt215,rt188] [rt8,rt8,rt8,rt8,rt8,rt8,rt267,rt267,rt816,rt816,rt658,rt310,rt310,rt310,rt658,rt310,rt310,rt310,rt658,rt310,rt391,rt831,rt831,rt215,rt188],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt2,rt211,rt134,rt135,rt131,rt2,rt299,rt2,rt1,rt1,rt6,rt1,rt0,rt0,rt2,rt1,rt1,rt1,rt817,rt189,rt309,rt832,rt106,rt87] [rt8,rt8,rt8,rt8,rt8,rt8,rt132,rt132,rt482,rt482,rt370,rt152,rt152,rt152,rt370,rt152,rt152,rt152,rt370,rt152,rt190,rt483,rt483,rt106,rt87],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt2,rt211,rt134,rt135,rt131,rt6,rt4,rt33,rt1,(159557390,1653896),rt0,rt0,rt2,rt2,rt6,rt1,rt0,rt0,rt817,rt189,rt309,rt832,rt106,rt87] [rt8,rt8,rt8,rt8,rt8,rt8,rt132,rt132,rt482,rt482,rt370,rt152,rt152,rt152,rt370,rt152,rt152,rt152,rt370,rt152,rt190,rt483,rt483,rt106,rt87],
quote90 12055 77542600340 5715895589 119208089 2256715 0 0 [rt2,rt1,rt2,rt1,rt0,rt268,rt0,rt1,rt1,rt0,rt4,rt1,rt2,rt1,rt2,rt1,rt819,rt4,rt2,rt243,rt820,(90535076,3014098),rt126,rt484,rt485] [rt5,rt5,rt5,rt5,rt5,rt5,rt269,rt269,rt0,rt1,rt661,rt95,rt95,rt95,rt661,rt95,rt95,rt95,rt661,rt95,rt821,rt10,rt10,rt484,rt485],
quote90 12055 77542600340 5920516119 96404311 2820451 0 0 [rt1,rt0,rt1,rt0,rt1,rt43,rt2,rt1,rt1,rt2,rt0,rt0,rt2,rt2,rt1,rt2,rt819,rt2,rt0,rt243,rt218,rt286,rt126,rt42,rt107] [rt5,rt5,rt5,rt5,rt5,rt5,rt41,rt41,rt0,rt1,rt141,rt48,rt48,rt48,rt141,rt48,rt48,rt48,rt141,rt48,rt219,rt10,rt10,rt42,rt107],
quote90 12055 77542600340 5686091317 96404311 2820451 0 0 [rt0,rt1,rt6,rt2,rt84,rt43,rt6,rt183,rt2,rt1,rt0,rt2,rt0,rt4,rt0,rt33,rt0,rt0,rt2,rt243,rt218,rt286,rt126,rt42,rt107] [rt5,rt5,rt5,rt5,rt5,rt5,rt41,rt41,rt259,rt259,rt141,rt48,rt48,rt48,rt141,rt48,rt48,rt48,rt141,rt48,rt219,rt10,rt10,rt42,rt107],
quote90 12055 77542600340 6025062481 96404311 2820451 0 0 [rt1,rt1,rt0,rt0,rt0,rt43,rt0,rt183,rt6,rt0,rt1,rt1,rt2,rt6,rt6,rt6,rt1,rt1,rt4,rt243,rt218,rt286,rt126,rt42,rt107] [rt5,rt5,rt5,rt5,rt5,rt5,rt41,rt41,rt259,rt259,rt141,rt48,rt48,rt48,rt141,rt48,rt48,rt48,rt141,rt48,rt219,rt10,rt10,rt42,rt107],
quote90 12055 77542600340 5545853952 96404311 2820451 0 0 [rt4,rt1,rt4,rt2,rt0,rt43,rt1,rt183,rt1,rt1,rt14,rt0,rt4,rt1,rt14,rt2,rt9,rt1,rt9,rt243,rt218,rt286,rt126,rt42,rt107] [rt5,rt5,rt5,rt5,rt5,rt5,rt41,rt41,rt4,rt0,rt141,rt48,rt48,rt48,rt141,rt48,rt48,rt48,rt141,rt48,rt219,rt10,rt10,rt42,rt107],
quote90 12055 77542600340 6087537359 102139133 2654208 0 0 [rt2,rt4,rt6,rt232,rt84,rt361,rt6,rt532,rt0,rt2,rt0,rt2,rt0,rt1,rt2,rt2,rt0,rt0,rt0,rt243,rt822,(90022319,3031858),rt126,rt486,rt487] [rt5,rt5,rt5,rt5,rt5,rt5,rt270,rt270,rt259,rt259,rt664,rt311,rt311,rt311,rt664,rt311,rt311,rt311,rt664,rt311,rt823,rt10,rt10,rt486,rt487],
quote90 12055 78375224337 5419894542 137216073 1944432 0 0 [rt0,rt0,rt0,rt0,rt0,(171914411,1517357),rt1,rt0,rt1,rt6,rt0,rt6,rt4,rt0,(303944652,803703),rt0,rt0,rt2,rt0,(89583651,3047051),(52066877,5337026),(92062331,2961201),(135307075,1973179),rt833,rt834] [rt371,rt371,rt371,rt371,rt371,rt371,(73616979,3735484),(73616979,3735484),rt0,rt2,(149361257,1770332),rt570,rt570,rt570,rt1,rt570,rt570,rt570,(149361257,1770332),rt570,(137047845,1946965),rt835,rt835,rt833,rt834],
quote90 12055 106277732654 904814470 202924386 1260521 0 0 [rt0,rt1,rt6,rt0,rt6,rt1,rt6,rt1,rt6,rt2,rt1,rt2,rt0,rt2,rt2,rt6,rt2,rt0,rt0,(118414643,2271949),rt824,(94116816,2890044),(147714523,1789137),rt836,rt837] [rt191,rt191,rt191,rt191,rt191,rt191,rt825,rt825,rt6,rt6,rt0,rt312,rt312,rt312,(172343321,1513805),rt312,rt312,rt312,(172343321,1513805),rt312,rt4,rt838,rt838,rt836,rt837],
quote90 12055 77542600340 5872977722 126274145 2121046 0 0 [rt0,rt2,rt0,rt1,rt2,rt343,rt0,rt0,rt2,rt2,(170468080,1529336),rt2,rt2,rt2,rt0,rt1,rt1,rt1,rt1,rt243,rt826,(90747343,3006746),rt126,rt488,rt489] [rt5,rt5,rt5,rt5,rt5,rt5,rt271,rt271,rt0,rt0,rt668,rt95,rt95,rt95,rt668,rt95,rt95,rt95,rt668,rt95,rt827,rt10,rt10,rt488,rt489],
quote90 12055 77542600340 6087537359 96404311 2820451 0 0 [rt0,rt0,rt6,rt2,rt84,rt43,rt2,rt1,rt6,rt1,rt4,rt2,rt2,rt2,rt1,rt2,rt1,rt0,rt0,rt243,rt218,rt286,rt126,rt42,rt107] [rt5,rt5,rt5,rt5,rt5,rt5,rt41,rt41,rt259,rt259,rt141,rt48,rt48,rt48,rt141,rt48,rt48,rt48,rt141,rt48,rt219,rt10,rt10,rt42,rt107],
quote90 12055 77542600340 6087537359 112063768 2408324 0 0 [rt10,rt14,rt9,rt0,rt1,rt9,rt0,rt9,rt2,rt1,rt14,rt1,rt9,rt0,rt2,rt1,rt2,rt2,rt2,rt243,rt828,(90320458,3021532),rt126,rt490,rt491] [rt5,rt5,rt5,rt5,rt5,rt5,rt272,rt272,rt4,rt0,rt670,rt95,rt95,rt95,rt670,rt95,rt95,rt95,rt670,rt95,rt830,rt10,rt10,rt490,rt491]]
private theorem success : checkAll pk1_26_18_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_18_2_0 lg mn ≤ 81150919052009452 := by decide +kernel
theorem cert : Cert pk1_26_18_2_0 vx1 81150919052009452 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_18_2_0 81150919052009452 ≤ 84013542014729884 := by decide +kernel
end pk1_26_18_2_0_v
end
end Band78A1.Early80
namespace Band78A1.Early80
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000
open Band78A1.C10 (totalFee)
open Koala6978.Band78A1.WideData (introIndices)
open Koala6978.Band78A1.WideProfiles

namespace pk1_26_26_10_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![365229005750,95258374184,11565928776,573817388],
vx0,
![376097152701,27030842065,3221633153,0],
vx0,
![63946638496,0,0,726949231],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2713581051175,750486950442,51689978099,1142565938],
![16907999857001,0,61811349412,0],
![17026905558652,0,0,0],
vx45,
![24237805783349,204641818975,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![834875124876,77543387789,14326504857,532028408]
  | some i => match i.val with
    | 1 => ![635935335963,51513247379,12004901818,249721244]
    | 3 => ![585363812320,51513487354,11046669220,249721278]
    | 4 => ![585363812320,51513487354,11046669220,249721278]
    | 5 => ![888100506876,77543387789,14326504857,532028408]
    | 7 => vx34
    | 9 => vx34
    | 10 => vx34
    | 12 => vx34
    | 13 => ![760936549254,77543387789,14326504857,532028408]
    | 15 => ![1266441862877,78221676128,14968968645,516709878]
    | 16 => ![1545057033876,118627640135,29978680372,463766448]
    | 17 => ![940742580876,77543387789,14326504857,532028408]
    | 18 => vx34
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt0,rt815,rt388,rt265,rt266,rt6,rt465,rt6,rt1,(142519374,1864570),rt1,rt0,rt0,rt0,rt6,rt0,rt1,rt2,(73509962,3741325),rt284,rt285,rt362,rt168,rt169] [rt8,rt8,rt8,rt8,rt8,rt8,rt267,rt267,(167268232,1565841),(167268232,1565841),(66163722,4170633),rt571,rt571,rt571,(66163722,4170633),rt571,rt571,rt571,(66163722,4170633),rt571,(183464881,1421692),rt372,rt372,rt168,rt169],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt0,rt2,rt211,rt134,rt135,rt131,rt0,rt299,rt6,rt1,(137630433,1938192),rt0,rt2,rt1,rt0,rt6,rt0,rt1,rt1,(70988298,3878979),rt138,rt139,rt170,rt78,rt79] [rt8,rt8,rt8,rt8,rt8,rt8,rt132,rt132,rt839,rt839,rt671,rt313,rt313,rt313,rt671,rt313,rt313,rt313,rt671,rt313,rt0,rt176,rt176,rt78,rt79],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt0,rt2,rt211,rt134,rt135,rt131,rt6,rt299,rt2,rt4,(137630433,1938192),rt0,rt0,rt0,rt2,rt2,(195475116,1322219),(164187158,1601025),rt0,(70988298,3878979),rt138,rt139,rt170,rt78,rt79] [rt8,rt8,rt8,rt8,rt8,rt8,rt132,rt132,rt839,rt839,rt671,rt313,rt313,rt313,rt671,rt313,rt313,rt313,rt671,rt313,rt0,rt176,rt176,rt78,rt79],
quote90 12055 77542600340 5715895589 119208089 2256715 0 0 [rt1,rt1,rt0,rt0,rt2,rt268,rt1,rt727,rt0,rt2,rt572,rt0,rt4,rt2,rt0,rt0,(210971459,1215079),(196310348,1315301),rt2,rt434,rt746,rt747,rt129,rt45,rt492] [rt5,rt5,rt5,rt5,rt5,rt5,rt269,rt269,rt4,rt1,(76381283,3596170),rt153,rt153,rt153,(76381283,3596170),rt153,rt153,rt153,(76381283,3596170),rt153,rt1,rt65,rt65,rt45,rt492],
quote90 12055 77542600340 5920516119 96404311 2820451 0 0 [rt2,rt0,rt0,rt1,rt0,rt43,rt6,rt183,rt1,rt2,rt572,rt0,rt2,rt4,rt2,rt2,(210971459,1215079),rt1,rt2,rt434,rt163,rt164,rt129,rt45,rt108] [rt5,rt5,rt5,rt5,rt5,rt5,rt41,rt41,rt1,rt493,rt287,rt120,rt120,rt120,rt287,rt120,rt120,rt120,rt287,rt120,rt0,rt65,rt65,rt45,rt108],
quote90 12055 77542600340 5686091317 96404311 2820451 0 0 [rt0,rt0,rt2,rt2,rt84,rt43,rt6,rt183,rt6,rt0,rt572,rt0,rt0,rt0,rt2,rt6,rt0,rt4,rt4,rt434,rt163,rt164,rt129,rt45,rt108] [rt5,rt5,rt5,rt5,rt5,rt5,rt41,rt41,rt493,rt0,rt287,rt120,rt120,rt120,rt287,rt120,rt120,rt120,rt287,rt120,rt401,rt65,rt65,rt45,rt108],
quote90 12055 77542600340 6025062481 96404311 2820451 0 0 [rt2,rt0,rt4,rt0,rt2,rt43,rt6,rt183,rt2,rt0,rt1,rt1,rt4,rt6,(259946986,958299),rt0,rt0,rt1,rt2,rt434,rt163,rt164,rt129,rt45,rt108] [rt5,rt5,rt5,rt5,rt5,rt5,rt41,rt41,rt493,rt0,rt287,rt120,rt120,rt120,rt287,rt120,rt120,rt120,rt287,rt120,rt0,rt65,rt65,rt45,rt108],
quote90 12055 77542600340 5545853952 96404311 2820451 0 0 [rt1,rt2,rt728,rt187,rt84,rt43,rt6,rt1,rt6,rt0,rt572,rt0,rt2,rt0,rt1,rt2,rt0,rt4,rt0,rt434,rt163,rt164,rt129,rt45,rt108] [rt5,rt5,rt5,rt5,rt5,rt5,rt41,rt41,rt493,rt493,rt287,rt120,rt120,rt120,rt287,rt120,rt120,rt120,rt287,rt120,rt401,rt65,rt65,rt45,rt108],
quote90 12055 77542600340 6087537359 102139133 2654208 0 0 [rt0,rt0,rt2,rt1,rt0,rt361,rt9,rt532,rt10,rt9,rt572,rt4,rt1,rt4,rt9,rt0,rt9,rt1,rt1,rt434,rt748,rt749,rt129,rt45,rt494] [rt5,rt5,rt5,rt5,rt5,rt5,rt270,rt270,rt0,rt0,(70645436,3897695),rt153,rt153,rt153,(70645436,3897695),rt153,rt153,rt153,(70645436,3897695),rt153,rt1,rt65,rt65,rt45,rt494],
quote90 12055 78220890194 5427311731 137329917 1942717 0 0 [rt1,rt0,rt1,rt2,rt0,rt4,rt1,rt0,rt0,rt33,rt1,rt2,rt1,rt1,rt6,rt0,rt0,rt2,rt0,(78306613,3504842),rt750,rt751,rt840,rt495,rt496] [rt96,rt96,rt96,rt96,rt96,rt96,rt841,rt841,rt0,rt0,(93446753,2913251),rt573,rt573,rt573,(93446753,2913251),rt573,rt573,rt573,(93446753,2913251),rt573,rt0,rt672,rt672,rt495,rt496],
quote90 5328 118626852359 70490037 207390180 1235302 0 0 [rt0,rt2,rt2,rt6,rt2,rt4,rt6,rt2,rt6,rt0,rt2,rt2,rt2,rt0,rt0,rt6,rt1,rt1,rt1,(117805853,2283638),rt752,rt753,rt842,rt497,rt498] [rt245,rt245,rt245,rt245,rt245,rt245,(86165351,3170378),(86165351,3170378),rt6,rt2,(106013966,2552570),rt574,rt574,rt574,(106013966,2552570),rt574,rt574,rt574,(106013966,2552570),rt574,rt1,rt673,rt673,rt497,rt498],
quote90 12055 77542600340 5872977722 126274145 2121046 0 0 [rt0,rt0,rt0,rt2,rt0,rt343,rt0,rt729,rt0,rt1,rt572,rt1,rt2,rt1,rt0,rt0,rt0,rt1,rt0,rt434,rt754,rt755,rt129,rt45,rt499] [rt5,rt5,rt5,rt5,rt5,rt5,rt271,rt271,rt0,rt1,(78755758,3483536),rt153,rt153,rt153,(78755758,3483536),rt153,rt153,rt153,(78755758,3483536),rt153,rt0,rt65,rt65,rt45,rt499],
quote90 12055 77542600340 6087537359 96404311 2820451 0 0 [rt2,rt1,rt6,rt187,rt84,rt43,rt6,rt183,rt2,rt2,rt572,rt0,rt2,rt4,rt1,rt33,rt0,rt0,rt0,rt434,rt163,rt164,rt129,rt45,rt108] [rt5,rt5,rt5,rt5,rt5,rt5,rt41,rt41,rt493,rt493,rt287,rt120,rt120,rt120,rt287,rt120,rt120,rt120,rt287,rt120,rt1,rt65,rt65,rt45,rt108],
quote90 12055 77542600340 6087537359 112063768 2408324 0 0 [rt4,rt4,rt4,rt0,rt9,rt4,rt4,rt4,rt0,rt4,rt1,rt6,rt1,rt2,rt4,rt2,rt0,rt0,rt2,rt434,rt756,rt757,rt1,rt45,rt500] [rt5,rt5,rt5,rt5,rt5,rt5,rt272,rt272,rt0,rt493,(73980508,3715639),rt153,rt153,rt153,(73980508,3715639),rt153,rt153,rt153,(73980508,3715639),rt153,rt0,rt65,rt65,rt45,rt500]]
private theorem success : checkAll pk1_26_26_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_26_10_0 lg mn ≤ 77978855193006515 := by decide +kernel
theorem cert : Cert pk1_26_26_10_0 vx1 77978855193006515 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_26_10_0 77978855193006515 ≤ 80841478155726947 := by decide +kernel
end pk1_26_26_10_0_v

namespace pk1_26_26_18_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![365229005750,95258374184,17112087425,573817388],
![0,58147244100,0,576434318],
![492629652417,0,0,0],
![583085492116,0,0,0],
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
![2198299889838,431403532129,38024109673,18747054],
![17256144161001,272151105213,39681711924,2236740177],
vx0,
![14552685066310,581526502732,27715456293,0],
vx62] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![834875209748,77543387789,14326504506,532028818]
  | some i => match i.val with
    | 1 => ![635935335964,51513247379,12004901781,249721244]
    | 3 => ![585363811893,51513468655,11046669654,249721244]
    | 4 => ![585363811893,51513468655,11046669654,249721244]
    | 5 => ![888100506877,77543387789,14326504506,532028818]
    | 7 => ![718212124887,77543387789,14326504506,532028818]
    | 9 => vx48
    | 10 => vx48
    | 12 => vx48
    | 13 => ![760936716008,77543387789,14326504506,532028818]
    | 15 => ![1267719209879,78579561363,14931019121,511091653]
    | 16 => ![1684838942878,162540982563,27521417571,389809321]
    | 17 => ![940742580877,77543387789,14326504506,532028818]
    | 18 => vx48
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt1,rt2,rt2,rt265,rt266,rt0,rt465,rt6,rt1,rt1,rt6,rt1,rt0,rt0,rt2,rt0,rt0,rt4,(79627135,3442202),rt357,rt358,(122269634,2197933),rt241,rt242] [rt8,rt8,rt8,rt8,rt8,rt8,rt267,rt267,rt638,rt638,rt416,rt194,rt194,rt194,rt416,rt194,rt194,rt194,rt416,rt194,rt359,(86027154,3176014),(86027154,3176014),rt241,rt242],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt2,rt211,rt134,rt135,rt131,rt6,rt299,rt6,rt2,rt1,rt0,rt2,rt0,rt0,rt6,rt2,rt1,rt0,rt639,rt166,rt167,(121184433,2218769),rt115,rt116] [rt8,rt8,rt8,rt8,rt8,rt8,rt132,rt132,rt360,rt360,rt236,rt92,rt92,rt92,rt236,rt92,rt92,rt92,rt236,rt92,rt4,rt843,rt843,rt115,rt116],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt0,rt211,rt134,rt135,rt131,rt6,rt299,rt6,rt0,rt1,rt0,rt1,rt4,rt1,rt6,rt2,rt0,rt0,rt639,rt166,rt167,(121184433,2218769),rt115,rt116] [rt8,rt8,rt8,rt8,rt8,rt8,rt132,rt132,rt360,rt360,rt236,rt92,rt92,rt92,rt236,rt92,rt92,rt92,rt236,rt92,rt235,rt843,rt843,rt115,rt116],
quote90 12055 77542600340 5715895589 119208089 2256715 0 0 [rt1,rt6,rt2,rt1,rt1,rt268,rt2,rt1,rt0,rt2,rt389,rt1,rt0,rt2,rt0,rt1,rt641,rt0,(311273132,777953),rt158,rt732,rt733,rt435,rt659,rt660] [rt5,rt5,rt5,rt5,rt5,rt5,rt269,rt269,rt1,rt0,rt417,rt37,rt37,rt37,rt417,rt37,rt37,rt37,rt417,rt37,rt793,rt136,rt136,rt659,rt660],
quote90 12055 77542600340 5920516119 96404311 2820451 0 0 [rt2,rt1,rt0,rt1,rt0,rt43,rt0,rt1,rt0,rt1,rt1,rt6,rt2,rt2,rt0,rt2,rt2,rt2,rt0,rt158,rt161,rt162,rt435,rt69,rt140] [rt5,rt5,rt5,rt5,rt5,rt5,rt41,rt41,rt0,rt0,rt85,rt25,rt25,rt25,rt85,rt25,rt25,rt25,rt85,rt25,rt4,rt136,rt136,rt69,rt140],
quote90 12055 77542600340 5686091317 96404311 2820451 0 0 [rt0,rt0,rt2,rt1,rt4,rt43,rt0,rt1,rt0,rt6,rt389,rt6,rt2,rt6,rt4,rt0,rt641,rt0,rt0,rt158,rt161,rt162,rt435,rt69,rt140] [rt5,rt5,rt5,rt5,rt5,rt5,rt41,rt41,rt4,rt0,rt85,rt25,rt25,rt25,rt85,rt25,rt25,rt25,rt85,rt25,rt195,rt136,rt136,rt69,rt140],
quote90 12055 77542600340 6025062481 96404311 2820451 0 0 [rt0,rt0,rt2,rt2,rt2,rt43,rt33,rt183,rt6,rt0,rt1,rt1,rt0,rt2,rt4,rt6,rt0,rt1,rt0,rt158,rt161,rt162,rt435,rt69,rt140] [rt5,rt5,rt5,rt5,rt5,rt5,rt41,rt41,rt127,rt127,rt85,rt25,rt25,rt25,rt85,rt25,rt25,rt25,rt85,rt25,rt195,rt136,rt136,rt69,rt140],
quote90 12055 77542600340 5545853952 96404311 2820451 0 0 [rt9,rt0,rt9,rt2,rt4,rt43,rt0,rt183,rt0,rt9,rt9,rt0,rt4,rt4,rt1,rt0,rt14,rt9,rt10,rt158,rt161,rt162,rt435,rt69,rt140] [rt5,rt5,rt5,rt5,rt5,rt5,rt41,rt41,rt127,rt127,rt85,rt25,rt25,rt25,rt85,rt25,rt25,rt25,rt85,rt25,rt195,rt136,rt136,rt69,rt140],
quote90 12055 77542600340 6087537359 102139133 2654208 0 0 [rt0,rt0,rt2,rt232,rt84,rt361,rt6,rt532,rt6,rt4,rt389,rt0,rt0,rt1,rt0,rt33,rt2,rt1,rt1,rt158,rt734,rt735,rt435,rt662,rt663] [rt5,rt5,rt5,rt5,rt5,rt5,rt270,rt270,rt127,rt127,rt418,rt37,rt37,rt37,rt418,rt37,rt37,rt37,rt418,rt37,rt794,rt136,rt136,rt662,rt663],
quote90 12055 78578776846 5410111953 136981753 1947960 0 0 [rt0,rt0,rt2,rt0,rt2,(171620837,1519788),rt1,rt0,rt2,rt2,rt1,rt2,rt2,rt0,rt2,rt0,rt2,rt0,rt4,(84323917,3245480),(50587249,5496896),(89367367,3054542),(124290899,2159125),(109302468,2474162),(124910882,2147221)] [rt674,rt674,rt674,rt674,rt674,rt674,(73655758,3733367),(73655758,3733367),(191874836,1352037),rt0,(122176964,2199712),rt575,rt575,rt575,(122176964,2199712),rt575,rt575,rt575,(122176964,2199712),rt575,(161445127,1632338),(87449288,3120976),(87449288,3120976),(109302468,2474162),(124910882,2147221)],
quote90 0 162540201744 0 226152863 1129348 0 0 [rt4,rt1,rt1,rt1,rt4,rt1,rt1,rt2,rt2,rt1,rt4,rt2,rt1,rt1,rt1,rt0,rt4,rt1,rt1,(117456545,2290344),rt736,rt737,(138549561,1924351),(110544228,2444554),(125760413,2130910)] [rt184,rt184,rt184,rt184,rt9,rt184,rt643,rt643,rt0,rt2,rt4,rt196,rt196,rt196,rt797,rt196,rt196,rt196,rt797,rt196,rt4,(97481478,2789226),(97481478,2789226),(110544228,2444554),(125760413,2130910)],
quote90 12055 77542600340 5872977722 126274145 2121046 0 0 [rt2,rt1,rt6,rt232,rt84,rt343,rt2,rt1,rt2,rt0,rt1,rt1,rt0,rt0,rt0,rt6,rt0,rt0,rt0,rt158,rt738,rt739,rt435,rt666,rt667] [rt5,rt5,rt5,rt5,rt5,rt5,rt271,rt271,rt127,rt127,rt419,rt37,rt37,rt37,rt419,rt37,rt37,rt37,rt419,rt37,rt1,rt136,rt136,rt666,rt667],
quote90 12055 77542600340 6087537359 96404311 2820451 0 0 [rt2,rt4,rt2,rt187,rt84,rt43,rt6,rt183,rt6,rt0,rt389,rt0,rt2,rt2,rt1,rt6,rt0,rt2,rt0,rt158,rt161,rt162,rt435,rt69,rt140] [rt5,rt5,rt5,rt5,rt5,rt5,rt41,rt41,rt127,rt127,rt85,rt25,rt25,rt25,rt85,rt25,rt25,rt25,rt85,rt25,rt195,rt136,rt136,rt69,rt140],
quote90 12055 77542600340 6087537359 112063768 2408324 0 0 [rt4,rt14,rt4,rt1,rt4,rt14,rt1,rt4,rt2,rt0,rt9,rt0,rt4,rt2,rt2,rt1,rt2,rt0,rt1,rt158,rt740,rt741,rt435,rt829,rt669] [rt5,rt5,rt5,rt5,rt5,rt5,rt272,rt272,rt0,rt0,rt420,rt37,rt37,rt37,rt420,rt37,rt37,rt37,rt420,rt37,rt799,rt136,rt136,rt829,rt669]]
private theorem success : checkAll pk1_26_26_18_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_26_18_0 lg mn ≤ 78778807596006655 := by decide +kernel
theorem cert : Cert pk1_26_26_18_0 vx1 78778807596006655 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_26_18_0 78778807596006655 ≤ 81641430558727087 := by decide +kernel
end pk1_26_26_18_0_v

namespace pk1_26_26_24_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![161077463982,76355444412,13098327588,1185776353],
vx0,
![500832302444,35427440206,0,0],
![0,0,3070847385,0],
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
![2574222148606,750369135573,53540898710,62358278],
![16907999857001,0,49978433477,1414680347],
![15021219562310,0,0,0],
![0,377368402134,1572132407,0],
vx63] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx16
  | some i => match i.val with
    | 1 => ![635935335965,51513253241,12004901499,249721349]
    | 3 => vx49
    | 4 => vx49
    | 5 => ![1240277826966,87647904617,15551151505,488400352]
    | 7 => vx16
    | 9 => vx16
    | 10 => vx16
    | 12 => ![1032521267967,87647904617,15947328817,488400352]
    | 13 => vx16
    | 15 => ![1624869515967,87951001085,15793385253,482624842]
    | 16 => ![2035814853767,124628721605,33816065008,399026782]
    | 17 => ![1211761180968,87647904617,15551151505,488400352]
    | 18 => vx16
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt4,rt2,rt0,rt0,rt226,rt2,rt413,rt1,rt0,(156061918,1693813),rt1,rt1,rt1,rt0,rt2,rt1,rt1,rt0,(80495064,3401637),rt284,rt285,(151877022,1741602),rt241,rt242] [rt7,rt7,rt7,rt7,rt7,rt7,rt227,rt227,rt644,rt644,rt421,rt55,rt55,rt55,rt421,rt55,rt55,rt55,rt421,rt55,rt0,rt844,rt844,rt241,rt242],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt263,rt6,rt0,rt349,rt1,rt1,rt228,rt0,rt4,rt800,rt1,rt1,rt2,rt9,rt2,rt0,(180342839,1447550),rt2,rt645,rt138,rt139,rt845,rt115,rt116] [rt7,rt7,rt7,rt7,rt7,rt7,rt114,rt114,rt364,rt364,rt238,rt55,rt55,rt55,rt238,rt55,rt55,rt55,rt238,rt55,rt0,rt501,rt501,rt115,rt116],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt0,rt2,rt0,rt2,rt124,rt0,rt228,rt1,rt0,rt1,rt1,rt0,rt0,rt2,rt33,rt2,rt1,rt1,rt645,rt138,rt139,rt845,rt115,rt116] [rt7,rt7,rt7,rt7,rt7,rt7,rt114,rt114,rt364,rt364,rt238,rt55,rt55,rt55,rt238,rt55,rt55,rt55,rt238,rt55,rt0,rt501,rt501,rt115,rt116],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt0,rt0,rt0,rt0,rt2,rt32,rt0,rt1,rt2,rt1,rt275,rt1,rt0,rt4,rt4,rt1,rt801,rt0,rt2,rt172,rt422,rt423,rt288,rt366,rt367] [rt3,rt3,rt3,rt3,rt3,rt3,rt229,rt229,(171553699,1520345),rt4,rt424,rt11,rt11,rt11,rt424,rt11,rt11,rt11,rt424,rt11,(196454382,1314108),rt23,rt23,rt366,rt367],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt2,rt2,rt0,rt0,rt2,rt32,rt4,rt83,rt2,rt2,rt275,rt1,rt0,rt1,rt0,rt0,rt801,rt0,rt1,rt172,rt56,rt57,rt288,rt23,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt1,rt1,rt58,rt11,rt11,rt11,rt58,rt11,rt11,rt11,rt58,rt11,rt0,rt23,rt23,rt23,rt38],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt0,rt2,rt6,rt2,rt1,rt0,rt2,rt83,rt1,rt0,rt1,rt2,rt2,rt0,rt1,rt0,rt0,rt0,rt6,rt172,rt56,rt57,rt288,rt23,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt119,rt119,rt58,rt11,rt11,rt11,rt58,rt11,rt11,rt11,rt58,rt11,rt0,rt23,rt23,rt23,rt38],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt6,rt1,rt2,rt1,rt2,rt1,rt6,rt4,rt2,rt2,rt275,rt1,rt1,rt6,rt6,rt0,rt4,rt1,rt4,rt172,rt56,rt57,rt288,rt23,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt119,rt119,rt58,rt11,rt11,rt11,rt58,rt11,rt11,rt11,rt58,rt11,rt1,rt23,rt23,rt23,rt38],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt10,rt1,rt4,rt0,rt2,rt4,rt0,rt83,rt2,rt9,rt9,rt0,rt0,rt1,rt4,rt1,rt10,rt9,rt9,(84517069,3237602),rt56,rt57,rt1,rt23,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt119,rt119,rt58,rt197,rt197,rt197,rt58,rt197,rt197,rt197,rt58,rt197,rt0,rt846,rt846,rt23,rt38],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt0,rt2,rt1,rt0,rt0,rt0,rt83,rt2,rt1,rt4,rt0,rt2,rt2,rt2,rt6,rt0,rt559,rt0,rt172,rt56,rt57,rt288,rt23,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt119,rt119,rt58,rt11,rt11,rt11,rt58,rt11,rt11,rt11,rt58,rt11,rt0,rt23,rt23,rt23,rt38],
quote90 12055 87950217584 4959727167 144893370 1828820 0 0 [rt2,rt0,rt0,rt0,rt1,rt0,rt1,rt1,rt1,rt6,rt4,rt6,rt1,rt0,rt6,rt0,rt0,rt0,rt4,(84111953,3254125),(50113415,5548315),(87778230,3109583),(153433554,1723827),rt847,(125062467,2144311)] [rt239,rt239,rt239,rt239,rt239,rt239,rt647,rt647,rt1,(191392507,1356032),rt425,rt198,rt198,rt198,rt425,rt198,rt198,rt198,rt425,rt198,rt0,rt847,rt847,rt847,(125062467,2144311)],
quote90 0 124627940119 0 273263716 911507 0 0 [rt0,rt0,rt1,rt0,rt1,rt1,rt0,rt0,rt1,rt0,rt0,rt2,rt2,rt2,rt4,rt2,rt1,rt0,rt0,(131540057,2029906),(54349964,5108031),(89435267,3052191),(173844290,1501373),(110747420,2439710),(125899423,2128241)] [rt400,rt400,rt400,rt400,rt0,rt0,rt804,rt804,rt0,rt1,rt648,rt9,rt9,rt9,rt648,rt9,rt9,rt9,rt648,rt9,(231367795,1099899),(122314343,2197075),(122314343,2197075),(110747420,2439710),(125899423,2128241)],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt0,rt0,rt6,rt2,rt1,rt0,rt0,rt619,rt2,rt2,rt1,rt0,rt0,rt4,rt2,rt6,rt0,rt1,rt4,rt172,rt426,rt427,rt288,rt368,rt369] [rt3,rt3,rt3,rt3,rt3,rt3,rt230,rt230,rt742,rt742,rt428,rt11,rt11,rt11,rt428,rt11,rt11,rt11,rt428,rt11,(195202889,1324473),rt23,rt23,rt368,rt369],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt4,rt2,rt4,rt1,rt0,rt2,rt83,rt1,rt2,rt275,rt0,rt1,rt1,rt1,rt6,rt0,rt559,rt2,rt172,rt56,rt57,rt288,rt23,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt119,rt119,rt58,rt11,rt11,rt11,rt58,rt11,rt11,rt11,rt58,rt11,rt1,rt23,rt23,rt23,rt38],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt1,rt14,rt1,rt14,rt1,rt1,rt9,rt2,rt2,rt1,rt0,rt1,rt0,rt1,rt0,rt1,rt559,rt1,rt172,rt56,rt57,rt288,rt23,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt119,rt119,rt58,rt11,rt11,rt11,rt58,rt11,rt11,rt11,rt58,rt11,rt0,rt23,rt23,rt23,rt38]]
private theorem success : checkAll pk1_26_26_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_26_24_0 lg mn ≤ 85009117058921936 := by decide +kernel
theorem cert : Cert pk1_26_26_24_0 vx1 85009117058921936 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_26_24_0 85009117058921936 ≤ 87981937229387272 := by decide +kernel
end pk1_26_26_24_0_v

namespace pk1_26_26_2_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![365229005750,95258374184,17112087425,573817388],
![0,0,0,576434318],
![1075715144533,0,0,0],
vx0,
![0,58147244100,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2198299889838,431403532129,37967919423,1287163481],
![17256144161000,272151105213,73456820157,0],
vx0,
![16624797967360,371259946359,1738200335,0],
![24732343923641,210266556374,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![834875209749,77543387789,14326504345,532028453]
  | some i => match i.val with
    | 1 => ![635935335965,51513247379,12004901708,249721244]
    | 3 => ![585363811893,51513481146,11046669233,249721244]
    | 4 => ![585363811893,51513481146,11046669233,249721244]
    | 5 => ![888100506878,77543387789,14326504433,532028453]
    | 7 => vx50
    | 9 => vx50
    | 10 => vx50
    | 12 => ![718212124887,77543387789,14326504433,532028453]
    | 13 => ![760936716009,77543387789,14326504433,532028453]
    | 15 => ![1266441862879,78221676128,14968968645,516709923]
    | 16 => ![1684838942879,111071024488,27521417407,454892388]
    | 17 => ![940742580878,77543387789,14326504433,532028453]
    | 18 => vx50
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt6,rt2,rt265,rt266,rt2,rt465,rt6,rt4,(154379198,1713029),rt1,rt0,rt0,rt0,rt6,rt0,rt4,rt0,(79627135,3442202),rt357,rt358,(160456404,1643629),rt215,rt188] [rt8,rt8,rt8,rt8,rt8,rt8,rt267,rt267,rt638,rt638,rt416,rt194,rt194,rt194,rt416,rt194,rt194,rt194,rt416,rt194,rt359,rt848,rt848,rt215,rt188],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt640,rt466,rt0,rt134,rt135,rt131,rt2,rt299,rt2,rt0,(149490257,1768858),rt4,rt0,rt0,rt4,rt6,rt4,rt4,rt0,rt639,rt166,rt167,rt849,rt106,rt87] [rt8,rt8,rt8,rt8,rt8,rt8,rt132,rt132,rt360,rt360,rt236,rt92,rt92,rt92,rt236,rt92,rt92,rt92,rt236,rt92,rt235,rt502,rt502,rt106,rt87],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt2,rt2,rt134,rt135,rt131,rt6,rt299,rt2,rt0,(149490257,1768858),rt4,rt2,rt0,rt0,rt2,rt4,rt0,rt4,rt639,rt166,rt167,rt849,rt106,rt87] [rt8,rt8,rt8,rt8,rt8,rt8,rt132,rt132,rt360,rt360,rt236,rt92,rt92,rt92,rt236,rt92,rt92,rt92,rt236,rt92,rt235,rt502,rt502,rt106,rt87],
quote90 12055 77542600340 5715895589 119208089 2256715 0 0 [rt1,rt0,rt2,rt1,rt2,rt268,rt1,rt727,rt1,rt4,rt1,rt0,rt2,rt0,rt0,rt1,rt641,rt0,rt2,rt158,rt732,rt733,rt276,rt484,rt485] [rt5,rt5,rt5,rt5,rt5,rt5,rt269,rt269,rt0,rt1,rt417,rt37,rt37,rt37,rt417,rt37,rt37,rt37,rt417,rt37,rt793,rt42,rt42,rt484,rt485],
quote90 12055 77542600340 5920516119 96404311 2820451 0 0 [rt1,rt0,rt2,rt0,rt2,rt43,rt0,rt183,rt2,rt0,rt1,rt0,rt0,rt0,rt0,rt0,rt641,rt0,rt0,rt158,rt161,rt162,rt276,rt42,rt107] [rt5,rt5,rt5,rt5,rt5,rt5,rt41,rt41,rt0,rt127,rt85,rt25,rt25,rt25,rt85,rt25,rt25,rt25,rt85,rt25,rt195,rt42,rt42,rt42,rt107],
quote90 12055 77542600340 5686091317 96404311 2820451 0 0 [rt0,rt2,rt6,rt2,rt2,rt43,rt6,rt183,rt6,rt1,rt389,rt2,rt0,rt1,rt0,rt6,rt0,rt4,rt2,rt158,rt161,rt162,rt276,rt42,rt107] [rt5,rt5,rt5,rt5,rt5,rt5,rt41,rt41,rt127,rt127,rt85,rt25,rt25,rt25,rt85,rt25,rt25,rt25,rt85,rt25,rt195,rt42,rt42,rt42,rt107],
quote90 12055 77542600340 6025062481 96404311 2820451 0 0 [rt4,rt1,rt0,rt1,rt0,rt43,rt6,rt183,rt6,rt0,rt4,rt0,rt6,rt6,rt6,rt0,rt0,rt1,rt0,rt158,rt161,rt162,rt276,rt42,rt107] [rt5,rt5,rt5,rt5,rt5,rt5,rt41,rt41,rt127,rt127,rt85,rt25,rt25,rt25,rt85,rt25,rt25,rt25,rt85,rt25,rt195,rt42,rt42,rt42,rt107],
quote90 12055 77542600340 5545853952 96404311 2820451 0 0 [rt9,rt4,rt1,rt0,rt0,rt43,rt1,rt1,rt0,rt4,rt10,rt2,rt9,rt1,rt4,rt1,rt1,rt9,rt4,rt158,rt161,rt162,rt276,rt42,rt107] [rt5,rt5,rt5,rt5,rt5,rt5,rt41,rt41,rt1,rt0,rt85,rt25,rt25,rt25,rt85,rt25,rt25,rt25,rt85,rt25,rt4,rt42,rt42,rt42,rt107],
quote90 12055 77542600340 6087537359 102139133 2654208 0 0 [rt2,rt0,rt2,rt232,rt2,rt361,rt6,rt532,rt2,rt0,rt389,rt2,rt1,rt1,rt2,rt6,rt1,rt2,rt0,rt158,rt734,rt735,rt276,rt486,rt487] [rt5,rt5,rt5,rt5,rt5,rt5,rt270,rt270,rt127,rt127,rt418,rt37,rt37,rt37,rt418,rt37,rt37,rt37,rt418,rt37,rt794,rt42,rt42,rt486,rt487],
quote90 12055 78220890194 5427311731 137329917 1942717 0 0 [rt6,rt0,rt2,rt2,rt0,rt4,rt2,rt0,rt0,rt2,(163678826,1606830),rt33,rt2,rt1,rt2,rt0,rt1,rt1,rt2,(84423785,3241407),(50574079,5498319),(89362217,3054721),(162520647,1620056),rt850,rt851] [rt96,rt96,rt96,rt96,rt96,rt96,rt841,rt841,rt1,(192102080,1350155),(122119345,2200819),rt576,rt576,rt576,(122119345,2200819),rt576,rt576,rt576,(122119345,2200819),rt576,(161403098,1632818),rt852,rt852,rt850,rt851],
quote90 12055 111070239516 537426023 226152863 1129348 0 0 [rt2,rt2,rt4,rt1,rt2,rt2,rt0,rt1,rt0,rt1,rt1,rt2,rt1,rt0,rt1,rt2,rt0,rt0,rt2,(117456545,2290344),rt736,rt737,(176736331,1477420),rt853,rt854] [rt184,rt184,rt1,rt184,rt184,rt1,rt643,rt643,rt2,rt0,rt4,rt196,rt196,rt196,rt4,rt196,rt196,rt196,rt797,rt196,rt0,rt855,rt855,rt853,rt854],
quote90 12055 77542600340 5872977722 126274145 2121046 0 0 [rt4,rt1,rt2,rt232,rt84,rt1,rt0,rt729,rt2,rt1,rt1,rt0,rt4,rt1,rt1,rt2,rt0,rt1,rt0,rt158,rt738,rt739,rt276,rt488,rt489] [rt5,rt5,rt5,rt5,rt5,rt5,rt271,rt271,rt127,rt127,rt419,rt37,rt37,rt37,rt419,rt37,rt37,rt37,rt419,rt37,rt1,rt42,rt42,rt488,rt489],
quote90 12055 77542600340 6087537359 96404311 2820451 0 0 [rt0,rt1,rt6,rt187,rt2,rt43,rt33,rt183,rt6,rt1,rt389,rt1,rt0,rt1,rt0,rt6,rt2,rt1,rt2,rt158,rt161,rt162,rt276,rt42,rt107] [rt5,rt5,rt5,rt5,rt5,rt5,rt41,rt41,rt127,rt127,rt85,rt25,rt25,rt25,rt85,rt25,rt25,rt25,rt85,rt25,rt195,rt42,rt42,rt42,rt107],
quote90 12055 77542600340 6087537359 112063768 2408324 0 0 [rt1,rt9,rt4,rt0,rt9,(145957181,1812801),rt0,rt9,rt2,rt2,rt4,rt0,rt9,rt0,rt4,rt0,rt0,rt1,rt2,rt158,rt740,rt741,rt1,rt490,rt491] [rt5,rt5,rt5,rt5,rt5,rt5,rt272,rt272,rt127,rt127,rt420,rt37,rt37,rt37,rt420,rt37,rt37,rt37,rt420,rt37,rt799,rt42,rt42,rt490,rt491]]
private theorem success : checkAll pk1_26_26_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_26_2_0 lg mn ≤ 79788745217309816 := by decide +kernel
theorem cert : Cert pk1_26_26_2_0 vx1 79788745217309816 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_26_2_0 79788745217309816 ≤ 82651368180030248 := by decide +kernel
end pk1_26_26_2_0_v

namespace pk1_26_26_8_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![161077463982,76355444412,13833582986,544672636],
![0,0,0,641103717],
![500832302444,0,2335591987,0],
vx0,
vx0,
![0,35427440206,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2574222148606,750369135573,56106646934,1302330447],
![16907999857001,0,54740341785,0],
vx0,
![16982449788805,361068772691,0,0],
vx12] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx17
  | some i => match i.val with
    | 1 => ![635935335965,51513253241,12004901818,249721349]
    | 3 => vx49
    | 4 => vx49
    | 5 => ![1240277826966,87647904617,15551151903,488401235]
    | 7 => vx17
    | 9 => vx17
    | 10 => vx17
    | 12 => ![1032521344332,87647904617,15947329085,488401235]
    | 13 => vx17
    | 15 => ![1624869515967,87951001085,15793385380,482625725]
    | 16 => ![1997651909952,122903807368,34486940131,409996365]
    | 17 => ![1211761180968,87647904617,15551151903,488401235]
    | 18 => vx17
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt1,rt6,(244389220,1026366),rt1,rt4,rt0,rt413,rt1,rt2,rt1,rt2,rt4,rt0,rt4,rt6,rt0,(186205499,1398993),rt0,(80495064,3401637),rt284,rt285,rt362,rt168,rt169] [rt7,rt7,rt7,rt7,rt7,rt7,rt227,rt227,rt644,rt644,rt421,rt55,rt55,rt55,rt421,rt55,rt55,rt55,rt421,rt55,rt0,rt372,rt372,rt168,rt169],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt2,rt6,rt2,rt349,rt124,rt0,rt228,rt0,rt2,rt4,rt2,rt0,rt0,rt2,rt33,rt2,rt1,rt2,rt645,rt138,rt139,rt170,rt78,rt79] [rt7,rt7,rt7,rt7,rt7,rt7,rt114,rt114,rt364,rt364,rt238,rt55,rt55,rt55,rt238,rt55,rt55,rt55,rt238,rt55,rt0,rt176,rt176,rt78,rt79],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt536,rt0,rt6,rt2,rt2,rt124,rt1,rt228,rt0,rt0,rt800,rt1,rt1,rt0,rt0,rt2,rt0,rt1,rt1,rt645,rt138,rt139,rt170,rt78,rt79] [rt7,rt7,rt7,rt7,rt7,rt7,rt114,rt114,rt364,rt364,rt238,rt55,rt55,rt55,rt238,rt55,rt55,rt55,rt238,rt55,rt0,rt176,rt176,rt78,rt79],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt4,rt2,rt0,rt1,rt2,rt32,rt1,rt1,rt2,rt1,rt275,rt1,rt2,rt2,rt0,rt0,rt801,rt0,rt2,rt172,rt422,rt423,rt66,rt22,rt307] [rt3,rt3,rt3,rt3,rt3,rt3,rt229,rt229,rt0,rt0,rt424,rt11,rt11,rt11,rt424,rt11,rt11,rt11,rt424,rt11,(196454382,1314108),rt81,rt81,rt22,rt307],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt0,rt0,rt0,rt0,rt2,rt32,rt0,rt1,rt2,rt1,rt4,rt0,rt0,rt1,rt0,rt2,rt2,rt559,rt4,rt172,rt56,rt57,rt66,rt22,rt30] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt119,rt119,rt58,rt11,rt11,rt11,rt58,rt11,rt11,rt11,rt58,rt11,rt4,rt81,rt81,rt22,rt30],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt1,rt0,rt4,rt2,rt0,rt0,rt1,rt1,rt4,rt6,rt4,rt2,rt0,rt6,rt2,rt0,rt2,rt559,rt2,rt172,rt56,rt57,rt66,rt22,rt30] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt119,rt119,rt58,rt11,rt11,rt11,rt58,rt11,rt11,rt11,rt58,rt11,rt0,rt81,rt81,rt22,rt30],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt0,rt2,rt6,rt0,rt0,rt0,rt1,rt83,rt2,rt1,rt275,rt2,rt0,rt2,rt2,rt33,rt0,rt0,rt1,rt172,rt56,rt57,rt66,rt22,rt30] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt119,rt119,rt58,rt11,rt11,rt11,rt58,rt11,rt11,rt11,rt58,rt11,rt1,rt81,rt81,rt22,rt30],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt10,rt2,rt14,rt0,rt0,rt14,rt4,rt4,rt0,rt14,rt1,rt1,rt1,rt2,rt9,rt2,rt10,rt9,rt4,(84517069,3237602),rt56,rt57,rt646,rt22,rt30] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt119,rt119,rt58,rt197,rt197,rt197,rt58,rt197,rt197,rt197,rt58,rt197,rt0,rt675,rt675,rt22,rt30],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt2,rt6,rt1,rt1,rt0,rt0,rt83,rt1,rt1,rt275,rt0,rt0,rt0,rt4,rt6,rt2,rt0,rt1,rt172,rt56,rt57,rt66,rt22,rt30] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt119,rt119,rt58,rt11,rt11,rt11,rt58,rt11,rt11,rt11,rt58,rt11,rt258,rt81,rt81,rt22,rt30],
quote90 12055 87950217584 4959727167 144893370 1828820 0 0 [rt1,rt4,rt0,rt4,rt0,(181533093,1437692),rt0,rt2,rt2,rt2,(163074254,1613734),rt6,rt0,rt2,rt2,rt0,rt1,rt2,rt1,(84111953,3254125),(50113415,5548315),(87778230,3109583),(161732146,1629061),rt802,rt803] [rt239,rt239,rt239,rt239,rt239,rt239,rt647,rt647,rt0,rt1,rt425,rt198,rt198,rt198,rt425,rt198,rt198,rt198,rt425,rt198,rt2,(113792393,2367108),(113792393,2367108),rt802,rt803],
quote90 0 122903019346 0 250671290 990891 0 0 [rt0,rt2,rt1,rt4,rt1,rt2,rt4,rt2,rt0,rt0,rt0,rt1,rt0,rt1,rt1,rt1,rt0,rt4,rt0,(133305519,2003320),rt577,rt578,rt676,rt373,rt374] [rt121,rt121,rt121,rt121,rt1,rt0,(97371638,2792410),(97371638,2792410),rt1,rt0,(119962180,2242236),rt579,rt579,rt579,(119962180,2242236),rt579,rt579,rt579,(119962180,2242236),rt579,(229692955,1109357),rt677,rt677,rt373,rt374],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt2,rt0,rt6,rt2,rt1,rt0,rt0,rt619,rt0,rt2,rt275,rt1,rt1,rt0,rt0,rt2,rt0,rt0,rt2,rt172,rt426,rt427,rt66,rt22,rt308] [rt3,rt3,rt3,rt3,rt3,rt3,rt230,rt230,rt742,rt742,rt428,rt11,rt11,rt11,rt428,rt11,rt11,rt11,rt428,rt11,rt4,rt81,rt81,rt22,rt308],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt2,rt0,rt6,rt0,rt2,rt0,rt2,rt83,rt0,rt2,rt275,rt1,rt0,rt0,rt0,rt6,rt2,rt1,rt0,rt172,rt56,rt57,rt66,rt22,rt30] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt119,rt119,rt58,rt11,rt11,rt11,rt58,rt11,rt11,rt11,rt58,rt11,rt258,rt81,rt81,rt22,rt30],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt4,rt136,rt1,rt2,rt9,rt4,rt0,rt4,rt4,rt1,rt4,rt1,rt4,rt2,rt2,rt1,rt2,rt0,rt0,rt172,rt56,rt57,rt66,rt22,rt30] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt119,rt1,rt58,rt11,rt11,rt11,rt58,rt11,rt11,rt11,rt58,rt11,rt0,rt81,rt81,rt22,rt30]]
private theorem success : checkAll pk1_26_26_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_26_8_0 lg mn ≤ 85731419239924194 := by decide +kernel
theorem cert : Cert pk1_26_26_8_0 vx1 85731419239924194 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_26_8_0 85731419239924194 ≤ 88704239410389530 := by decide +kernel
end pk1_26_26_8_0_v

namespace pk1_26_2_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![161077463982,76355444412,946899874,544672636],
![0,0,7166460168,0],
![1210874620101,88036757346,12353498373,417657594],
![615192019186,0,0,0],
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
![1513761727764,390650887554,24115679711,1383460699],
![17780971077000,272439444732,89367939954,0],
![17700784218660,0,0,0],
![0,377166625382,1572088163,0],
![24830758742341,233837598933,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1032521267967,87647904617,15551151517,488401361]
  | some i => match i.val with
    | 1 => ![635935335965,51513251478,12004901555,249721277]
    | 3 => ![585363810037,51513496084,11046669505,249721295]
    | 4 => ![585363810037,51513496084,11046669505,249721295]
    | 5 => ![1240277826966,87647904617,15551151494,488401361]
    | 7 => ![1032521267967,87647904617,15551151494,488401361]
    | 9 => vx64
    | 10 => vx64
    | 12 => ![1032521267967,87647904617,15947328715,488401361]
    | 13 => vx64
    | 15 => ![1625121733967,87941629678,15785890480,483893401]
    | 16 => ![2271035278583,121684695154,29681063397,399557401]
    | 17 => ![1211761180967,87647904617,15551151494,488401361]
    | 18 => ![1032521267967,87647904617,15551151494,488401361]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt2,rt2,rt0,rt4,rt226,rt1,rt413,rt2,rt0,rt0,rt1,rt1,rt1,rt2,rt4,rt4,rt1,rt2,(91804758,2970122),rt390,rt560,(168028744,1557156),rt678,rt210] [rt7,rt7,rt7,rt7,rt7,rt7,rt227,rt227,rt743,rt743,rt429,rt199,rt199,rt199,rt429,rt199,rt199,rt199,rt429,rt199,rt391,rt856,rt856,rt678,rt210],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt536,rt2,rt6,rt0,rt2,rt124,rt0,rt228,rt1,rt0,rt0,rt2,rt1,rt4,rt0,rt6,rt2,rt0,rt6,rt649,rt189,rt309,rt857,rt68,rt103] [rt7,rt7,rt7,rt7,rt7,rt7,rt114,rt114,rt744,rt0,rt240,rt93,rt93,rt93,rt240,rt93,rt93,rt93,rt240,rt93,rt190,rt503,rt503,rt68,rt103],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt1,rt6,rt0,rt0,rt4,rt2,rt228,rt0,rt1,(173099935,1507538),rt0,rt1,rt0,rt2,rt1,rt0,rt4,rt0,rt649,rt189,rt309,rt857,rt68,rt103] [rt7,rt7,rt7,rt7,rt7,rt7,rt114,rt114,rt2,rt744,rt240,rt93,rt93,rt93,rt240,rt93,rt93,rt93,rt240,rt93,rt190,rt503,rt503,rt68,rt103],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt0,rt1,rt0,rt0,rt4,rt32,rt1,rt1,rt2,rt4,rt0,rt2,rt1,rt1,rt0,rt0,rt2,rt0,rt6,rt173,rt561,rt807,rt277,rt858,rt351] [rt3,rt3,rt3,rt3,rt3,rt3,rt229,rt229,rt0,rt1,rt479,rt94,rt94,rt94,rt479,rt94,rt94,rt94,rt479,rt94,rt562,rt64,rt64,rt858,rt351],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt1,rt0,rt4,rt2,rt2,rt32,rt0,rt83,rt6,rt2,rt1,rt1,rt1,rt1,rt0,rt2,rt2,rt1,rt1,rt173,rt73,rt151,rt277,rt64,rt35] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt2,rt0,rt63,rt15,rt15,rt15,rt63,rt15,rt15,rt15,rt4,rt15,rt74,rt64,rt64,rt64,rt35],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt0,rt2,rt0,rt1,rt0,rt0,rt2,rt83,rt6,rt2,rt0,rt6,rt0,rt2,rt0,rt1,rt0,rt4,rt2,rt173,rt73,rt151,rt277,rt64,rt35] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt2,rt1,rt63,rt15,rt15,rt15,rt63,rt15,rt15,rt15,rt63,rt15,rt74,rt64,rt64,rt64,rt35],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt1,rt0,rt2,rt0,rt0,rt1,rt1,rt83,rt1,rt0,rt4,rt4,rt2,rt1,rt0,rt0,rt4,rt2,rt0,rt173,rt73,rt151,rt277,rt64,rt35] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt432,rt2,rt63,rt15,rt15,rt15,rt63,rt15,rt15,rt15,rt63,rt15,rt74,rt64,rt64,rt64,rt35],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt9,rt0,rt10,rt1,rt1,rt10,rt1,rt83,rt0,rt4,rt9,rt2,rt10,rt0,rt1,rt2,rt1,rt14,rt4,(95826762,2837193),rt73,rt151,rt1,rt64,rt35] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt0,rt2,rt63,rt15,rt15,rt15,rt63,rt15,rt15,rt15,rt63,rt15,rt74,rt859,rt859,rt64,rt35],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt1,rt2,rt2,rt0,rt4,rt1,rt83,rt2,rt0,rt1,rt1,rt2,rt4,rt0,rt2,rt0,rt4,rt1,rt173,rt73,rt151,rt277,rt64,rt35] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt432,rt2,rt63,rt15,rt15,rt15,rt63,rt15,rt15,rt15,rt63,rt15,rt74,rt64,rt64,rt64,rt35],
quote90 12055 87940839594 4960177866 144824611 1829856 0 0 [rt2,rt2,rt2,rt4,rt0,rt1,rt2,rt1,rt0,rt6,rt1,rt2,rt0,rt0,(323685221,734340),rt0,rt2,rt1,rt0,(95401924,2849508),(52845644,5255278),(92366929,2950651),(169576789,1539478),rt630,rt790] [rt234,rt234,rt234,rt234,rt234,rt234,rt791,rt791,rt2,rt1,(162934858,1615326),rt580,rt580,rt580,rt1,rt580,rt580,rt580,rt4,rt580,(139097675,1916097),(119311755,2254724),(119311755,2254724),rt630,rt790],
quote90 1413 121683910002 4958077 250671290 990891 0 0 [rt1,rt0,rt6,rt0,rt0,rt0,rt0,rt2,rt2,rt1,rt0,rt0,rt2,rt2,rt4,rt1,rt6,rt1,rt1,(131968168,2023459),rt564,rt809,(185313111,1406384),rt860,rt861] [rt128,rt128,rt128,rt128,rt128,rt128,rt650,rt650,(300286888,816555),rt6,rt430,rt200,rt200,rt200,rt430,rt200,rt200,rt200,rt430,rt200,rt565,rt862,rt862,rt860,rt861],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt2,rt0,rt0,rt4,rt0,rt32,rt2,rt4,rt2,rt2,rt1,rt2,rt4,rt1,rt1,rt0,rt2,rt2,rt2,rt173,rt566,rt813,rt277,rt863,rt352] [rt3,rt3,rt3,rt3,rt3,rt3,rt230,rt230,rt2,rt2,rt431,rt94,rt94,rt94,rt431,rt94,rt94,rt94,rt431,rt94,rt567,rt64,rt64,rt863,rt352],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt1,rt2,rt0,rt2,rt32,rt2,rt83,rt2,rt2,rt4,rt0,rt2,rt4,rt1,rt0,rt0,rt0,rt0,rt173,rt73,rt151,rt277,rt64,rt35] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt2,rt2,rt63,rt15,rt15,rt15,rt63,rt15,rt15,rt15,rt63,rt15,rt74,rt64,rt64,rt64,rt35],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt14,rt14,rt9,rt1,rt9,rt14,rt1,rt1,rt0,rt2,(183765326,1419203),rt0,rt9,rt2,rt4,rt2,rt0,rt0,rt0,rt173,rt73,rt151,rt277,rt64,rt35] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt0,rt4,rt4,rt15,rt15,rt15,rt63,rt15,rt15,rt15,rt63,rt15,rt74,rt64,rt64,rt64,rt35]]
private theorem success : checkAll pk1_26_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_2_0_0 lg mn ≤ 89847347664612550 := by decide +kernel
theorem cert : Cert pk1_26_2_0_0 vx1 89847347664612550 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_2_0_0 89847347664612550 ≤ 92820167835077886 := by decide +kernel
end pk1_26_2_0_0_v

namespace pk1_2_2_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![161077463982,76355444412,2246513395,544672636],
![0,0,17146179911,0],
![1407366686949,118920807930,4033596492,0],
![1493234233008,0,0,0],
vx0,
![0,0,0,313523857],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1895310549095,222496418873,143710395236,935830793],
![24674403423000,438791568660,0,0],
![19008926484960,0,0,0],
![0,316963577960,4468047360,0],
![25364812578041,264958940523,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx18
  | some i => match i.val with
    | 1 => ![635935335964,51513339665,12004901538,249721277]
    | 3 => ![585363810037,51513261048,11046669168,249721295]
    | 4 => ![585363810037,51513261048,11046669168,249721295]
    | 5 => ![1240277826965,87647941213,15551151902,488400489]
    | 7 => vx18
    | 9 => vx18
    | 10 => vx18
    | 12 => ![1032521267966,87647941213,15947329075,488400489]
    | 13 => vx18
    | 15 => ![1625493840965,87927935383,15774838612,485764989]
    | 16 => ![2340140580106,118039040586,28466245239,393248899]
    | 17 => ![1211761180966,87647941213,15551151902,488400489]
    | 18 => vx18
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt4,rt6,rt2,rt1,rt226,rt1,rt413,rt1,rt0,(193088015,1341989),rt2,rt1,rt0,rt0,rt2,rt2,rt0,rt4,(99592735,2728024),rt773,rt774,rt0,rt864,rt865] [rt7,rt7,rt7,rt7,rt7,rt7,rt227,rt227,rt775,rt775,rt615,rt294,rt294,rt294,rt615,rt294,rt294,rt294,rt615,rt294,rt776,(144480516,1835037),(144480516,1835037),rt864,rt865],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt263,rt2,rt4,rt349,rt124,rt0,rt228,rt1,rt2,(188199074,1382481),rt2,rt1,rt1,rt0,rt2,rt2,rt1,rt2,rt777,rt460,rt461,rt2,rt504,rt505] [rt7,rt7,rt7,rt7,rt7,rt7,rt114,rt114,rt2,rt616,rt350,rt146,rt146,rt146,rt350,rt146,rt146,rt146,rt350,rt146,rt463,rt506,rt506,rt504,rt505],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt536,rt2,rt6,rt0,rt0,rt124,rt2,rt228,rt0,rt1,rt4,rt2,rt2,rt2,rt1,rt1,rt0,rt1,rt1,rt777,rt460,rt461,rt2,rt504,rt505] [rt7,rt7,rt7,rt7,rt7,rt7,rt114,rt114,rt616,rt2,rt350,rt146,rt146,rt146,rt350,rt146,rt146,rt146,rt350,rt146,rt463,rt506,rt506,rt504,rt505],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt1,rt0,rt2,rt0,rt0,rt32,rt2,(190298088,1365097),rt1,rt0,rt1,rt2,rt2,rt4,rt0,rt2,rt6,rt1,rt6,rt264,(63889345,4325826),(124482539,2155445),rt679,(148493930,1780236),(153249305,1725932)] [rt3,rt3,rt3,rt3,rt3,rt3,rt229,rt229,rt0,rt0,rt0,rt147,rt147,rt147,rt0,rt147,rt147,rt147,rt0,rt147,(133165726,2005425),rt246,rt246,(148493930,1780236),(153249305,1725932)],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt4,rt4,rt1,rt0,rt1,rt32,rt0,rt83,rt0,rt0,rt0,rt1,rt1,rt2,rt2,rt2,rt2,rt0,rt1,rt264,rt295,rt296,rt2,rt314,rt315] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt1,rt0,rt0,rt29,rt29,rt29,rt144,rt29,rt29,rt29,rt1,rt29,rt297,rt246,rt246,rt314,rt315],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt2,rt2,rt2,rt2,rt2,rt0,rt1,rt83,rt0,rt33,rt0,rt2,rt1,rt2,rt0,rt0,rt0,rt1,rt0,rt264,rt295,rt296,rt679,rt314,rt315] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt2,rt0,rt144,rt29,rt29,rt29,rt144,rt29,rt29,rt29,rt144,rt29,rt297,rt246,rt246,rt314,rt315],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt1,rt0,rt2,rt1,rt2,rt32,rt6,rt83,rt2,rt0,rt725,rt0,rt0,rt0,rt2,rt0,rt4,rt1,rt1,rt264,rt295,rt296,rt679,rt314,rt315] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt2,rt2,rt144,rt29,rt29,rt29,rt144,rt29,rt29,rt29,rt144,rt29,rt297,rt246,rt246,rt314,rt315],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt9,rt0,rt4,rt0,rt0,rt9,rt0,rt83,rt1,rt14,rt4,rt0,rt9,rt2,rt9,rt0,rt14,rt4,rt4,(103614740,2611433),rt295,rt296,(207343092,1235568),rt314,rt315] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt0,rt2,rt0,rt29,rt29,rt29,rt144,rt29,rt29,rt29,rt1,rt29,rt297,rt246,rt246,rt314,rt315],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt4,rt0,rt2,rt1,rt0,rt32,rt6,rt83,rt0,rt4,rt725,rt2,rt2,rt2,rt2,rt0,rt2,rt2,rt0,rt264,rt295,rt296,rt679,rt314,rt315] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt414,rt414,rt144,rt29,rt29,rt29,rt144,rt29,rt29,rt29,rt144,rt29,rt297,rt246,rt246,rt314,rt315],
quote90 12055 87927010873 4960842465 144723220 1831383 0 0 [rt2,rt1,rt0,rt2,rt4,rt0,rt0,rt4,rt0,rt6,(200005726,1284694),rt6,rt2,rt2,rt2,rt2,rt2,rt0,rt0,(103160818,2624591),(67860645,4065011),(126035830,2125622),(207147746,1236671),(149306162,1770961),(154033859,1716972)] [rt680,rt680,rt680,rt680,rt680,rt680,(80585078,3397966),(80585078,3397966),rt0,rt0,rt0,rt581,rt581,rt581,rt1,rt581,rt581,rt581,rt0,rt581,(141443178,1880776),(145707361,1816563),(145707361,1816563),(149306162,1770961),(154033859,1716972)],
quote90 6082 118038254256 91838046 250671290 990891 0 0 [rt1,rt1,rt2,rt1,rt1,rt0,rt0,rt33,rt0,rt2,rt1,rt2,rt0,rt6,rt1,rt0,rt4,rt4,rt4,(136559256,1954322),(75228137,3650870),(128917470,2070294),(221520800,1155506),(151768209,1742845),(155489351,1700351)] [rt0,rt0,rt0,rt0,rt0,rt0,(112819934,2390294),(112819934,2390294),rt2,rt6,rt2,rt582,rt582,rt582,(243654436,1030516),rt582,rt582,rt582,(243654436,1030516),rt582,(156799376,1685391),(155858778,1696132),(155858778,1696132),(151768209,1742845),(155489351,1700351)],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt2,rt1,rt0,rt0,rt1,rt32,rt0,rt0,rt0,rt0,rt0,rt0,rt1,rt0,rt0,rt1,rt0,rt0,rt2,rt264,(63595361,4346523),(124367553,2157653),rt679,(148409037,1781206),(153191226,1726595)] [rt3,rt3,rt3,rt3,rt3,rt3,rt230,rt230,rt1,rt1,rt726,rt147,rt147,rt147,rt0,rt147,rt147,rt147,rt726,rt147,(132552968,2014653),rt246,rt246,(148409037,1781206),(153191226,1726595)],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt2,rt6,rt0,rt0,rt1,rt1,rt83,rt0,rt1,rt0,rt1,rt1,rt1,rt1,rt0,rt0,rt2,rt1,rt264,rt295,rt296,rt679,rt314,rt315] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt414,rt2,rt144,rt29,rt29,rt29,rt144,rt29,rt29,rt29,rt144,rt29,rt297,rt246,rt246,rt314,rt315],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt4,rt4,rt9,rt2,rt9,rt10,rt0,rt4,rt0,rt0,rt0,rt0,rt9,rt2,rt0,rt1,rt0,rt0,rt6,rt264,rt295,rt296,rt2,rt314,rt315] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt2,rt0,rt0,rt29,rt29,rt29,rt0,rt29,rt29,rt29,rt144,rt29,rt297,rt246,rt246,rt314,rt315]]
private theorem success : checkAll pk1_2_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_2_2_0_0 lg mn ≤ 104930852818152861 := by decide +kernel
theorem cert : Cert pk1_2_2_0_0 vx1 104930852818152861 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_2_2_0_0 104930852818152861 ≤ 107903672988618197 := by decide +kernel
end pk1_2_2_0_0_v

namespace pk1_2_2_2_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![365229005750,95258374184,9736129175,573817388],
![0,0,12308547578,358331160],
![739908921003,0,0,0],
vx0,
![1954636540730,0,0,0],
![0,113298199910,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2179936398639,658189049659,146364734027,0],
![24674403423001,0,0,817526833],
![19008926484960,0,0,0],
![0,571741134604,4468047360,0],
![25364812578040,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![834875209747,77543406038,14326504420,532028259]
  | some i => match i.val with
    | 1 => ![635935335964,51513251558,12004901465,249721244]
    | 3 => ![585363811893,51513275760,11046669212,249721244]
    | 4 => ![585363811047,51513275760,11046669212,249721244]
    | 5 => ![888100506877,77543406038,14326504387,532028259]
    | 7 => vx65
    | 9 => ![718212128717,77543406038,14326504339,532028377]
    | 10 => vx65
    | 12 => ![718212128717,77543406038,14326504339,532028377]
    | 13 => ![760936716007,77543406038,14326504420,532028259]
    | 15 => ![1270049518877,78453941947,14861790316,523967394]
    | 16 => ![1854445153279,102190729641,24539866083,446260304]
    | 17 => ![940742580877,77543406038,14326504420,532028259]
    | 18 => vx65
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt2,rt815,rt388,rt265,rt266,(322286863,739253),rt465,rt33,rt4,rt4,rt2,rt0,rt0,rt1,rt2,rt2,rt4,rt0,(92607633,2942315),rt773,rt774,rt2,rt864,rt865] [rt8,rt8,rt8,rt8,rt8,rt8,rt267,rt267,(210724009,1216476),rt2,rt620,rt298,rt298,rt298,rt620,rt298,rt298,rt298,rt620,rt298,rt776,(144259851,1838360),(144259851,1838360),rt864,rt865],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt640,rt466,rt211,rt134,rt135,rt131,(306413886,795027),rt299,rt6,rt1,(174656529,1494646),rt0,rt0,rt2,rt0,rt2,rt0,rt1,rt0,rt779,rt460,rt461,(204527017,1251471),rt504,rt505] [rt8,rt8,rt8,rt8,rt8,rt8,rt132,rt132,rt621,rt621,rt353,rt148,rt148,rt148,rt353,rt148,rt148,rt148,rt353,rt148,rt463,rt506,rt506,rt504,rt505],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt640,rt1,rt2,rt134,rt135,rt131,rt6,rt4,rt6,rt0,rt0,rt0,rt2,rt0,rt1,rt6,rt0,rt1,rt0,rt779,rt460,rt461,(204527017,1251471),rt504,rt505] [rt8,rt8,rt8,rt8,rt8,rt8,rt132,rt132,rt621,rt621,rt353,rt148,rt148,rt148,rt353,rt148,rt148,rt148,rt353,rt148,rt463,rt506,rt506,rt504,rt505],
quote90 12055 77542600340 5715895589 119208089 2256715 0 0 [rt2,rt2,rt0,rt2,rt4,rt268,rt0,rt4,rt0,rt0,rt0,rt1,rt4,rt1,rt2,rt0,(263559248,945606),rt2,rt33,rt231,(63173310,4376235),(124202477,2160822),rt2,(148287162,1782597),(153107848,1727547)] [rt5,rt5,rt5,rt5,rt5,rt5,rt269,rt269,rt415,rt2,(178072833,1466351),rt149,rt149,rt149,(178072833,1466351),rt149,rt149,rt149,rt1,rt149,(131673280,2027900),rt247,rt247,(148287162,1782597),(153107848,1727547)],
quote90 12055 77542600340 5920516119 96404311 2820451 0 0 [rt6,rt1,rt1,rt4,rt0,rt43,rt4,rt183,rt1,rt1,rt1,rt0,rt0,rt2,rt0,rt1,rt6,rt2,rt2,rt231,rt394,rt395,rt681,rt402,rt403] [rt5,rt5,rt5,rt5,rt5,rt5,rt41,rt41,rt0,rt0,rt137,rt47,rt47,rt47,rt137,rt47,rt47,rt47,rt137,rt47,rt396,rt247,rt247,rt402,rt403],
quote90 12055 77542600340 5686091317 96404311 2820451 0 0 [rt2,rt1,rt1,rt1,rt0,rt43,rt1,rt1,rt0,rt33,rt0,rt33,rt2,rt2,rt0,rt0,rt0,rt0,rt0,rt231,rt394,rt395,rt0,rt402,rt403] [rt5,rt5,rt5,rt5,rt5,rt5,rt41,rt41,rt0,rt0,rt137,rt47,rt47,rt47,rt137,rt47,rt47,rt47,rt137,rt47,rt396,rt247,rt247,rt402,rt403],
quote90 12055 77542600340 6025062481 96404311 2820451 0 0 [rt2,rt1,rt2,rt187,rt2,rt43,rt2,rt183,rt6,rt2,rt1,rt1,rt1,rt0,rt1,rt6,rt1,rt0,rt2,rt231,rt394,rt395,rt681,rt402,rt403] [rt5,rt5,rt5,rt5,rt5,rt5,rt41,rt41,rt415,rt415,rt137,rt47,rt47,rt47,rt137,rt47,rt47,rt47,rt137,rt47,rt396,rt247,rt247,rt402,rt403],
quote90 12055 77542600340 5545853952 96404311 2820451 0 0 [rt9,rt2,rt14,rt1,rt1,rt9,rt0,rt183,rt1,rt9,rt1,rt0,rt1,rt0,rt4,rt0,rt9,rt4,rt10,rt231,rt394,rt395,rt2,rt402,rt403] [rt5,rt5,rt5,rt5,rt5,rt5,rt41,rt41,rt1,rt1,rt137,rt47,rt47,rt47,rt137,rt47,rt47,rt47,rt137,rt47,rt396,rt247,rt247,rt402,rt403],
quote90 12055 77542600340 6087537359 102139133 2654208 0 0 [rt2,rt1,rt6,rt232,rt84,rt361,rt6,rt1,rt6,rt0,rt781,rt2,rt2,rt1,rt1,rt2,rt0,rt2,rt2,rt231,(61862343,4468527),(123689720,2170667),rt681,(147908598,1786920),(152848858,1730504)] [rt5,rt5,rt5,rt5,rt5,rt5,rt270,rt270,rt415,rt415,(172336987,1513857),rt300,rt300,rt300,(172336987,1513857),rt300,rt300,rt300,(172336987,1513857),rt300,(128940809,2069846),rt247,rt247,(147908598,1786920),(152848858,1730504)],
quote90 12055 78453156398 5416149182 136346627 1957524 0 0 [rt2,rt2,rt0,rt2,rt0,rt1,rt0,rt1,rt0,rt2,rt1,rt2,rt0,rt0,rt2,rt0,rt0,rt2,rt2,(97122234,2799639),(67110930,4111676),(125742595,2131252),(207555081,1234371),(149424220,1769613),(153885748,1718664)] [rt682,rt682,rt682,rt682,rt682,rt682,(73760868,3727629),(73760868,3727629),rt1,rt2,rt0,rt583,rt583,rt583,rt1,rt583,rt583,rt583,rt0,rt583,(139880534,1904308),(146032699,1811663),(146032699,1811663),(149424220,1769613),(153885748,1718664)],
quote90 12055 102189948249 1218179647 225136313 1135089 0 0 [rt0,rt2,rt6,rt6,rt2,rt2,rt6,rt1,rt6,rt1,rt2,rt0,rt2,rt0,rt1,rt6,rt0,rt0,rt2,(122590855,2191766),(73135628,3761760),(128099029,2086008),(218515530,1172477),(151163959,1749745),(155075963,1705072)] [rt1,rt1,rt1,rt1,rt1,rt1,(100120619,2712721),(100120619,2712721),rt6,rt2,(221660784,1154715),rt584,rt584,rt584,rt2,rt584,rt584,rt584,(221660784,1154715),rt584,(152437921,1735197),(153744313,1720279),(153744313,1720279),(151163959,1749745),(155075963,1705072)],
quote90 12055 77542600340 5872977722 126274145 2121046 0 0 [rt0,rt0,rt6,rt1,rt0,rt343,rt2,rt729,rt1,rt0,rt1,rt1,rt2,rt0,rt0,rt0,rt0,rt1,rt1,rt231,(63716012,4338029),(124414744,2156747),rt681,(148443877,1780808),(153215062,1726323)] [rt5,rt5,rt5,rt5,rt5,rt5,rt271,rt271,rt2,rt0,rt1,rt149,rt149,rt149,rt0,rt149,rt149,rt149,rt0,rt149,(132804444,2010866),rt247,rt247,(148443877,1780808),(153215062,1726323)],
quote90 12055 77542600340 6087537359 96404311 2820451 0 0 [rt2,rt2,rt6,rt187,rt84,rt43,rt6,rt183,rt6,rt2,rt0,rt1,rt2,rt4,rt1,rt6,rt1,rt2,rt1,rt231,rt394,rt395,rt681,rt402,rt403] [rt5,rt5,rt5,rt5,rt5,rt5,rt41,rt41,rt415,rt2,rt137,rt47,rt47,rt47,rt137,rt47,rt47,rt47,rt137,rt47,rt396,rt247,rt247,rt402,rt403],
quote90 12055 77542600340 6087537359 112063768 2408324 0 0 [rt4,rt10,rt10,rt0,rt14,rt10,rt2,rt14,rt2,rt0,rt14,rt0,rt4,rt1,rt0,rt0,rt2,rt0,rt0,rt231,(62624596,4414865),(123987859,2164943),rt681,(148128712,1784407),(152999446,1728785)] [rt5,rt5,rt5,rt5,rt5,rt5,rt272,rt272,rt0,rt0,(175672058,1486235),rt301,rt301,rt301,rt4,rt301,rt301,rt301,rt4,rt301,(130529587,2045122),rt247,rt247,(148128712,1784407),(152999446,1728785)]]
private theorem success : checkAll pk1_2_2_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_2_2_2_0 lg mn ≤ 96999696014444532 := by decide +kernel
theorem cert : Cert pk1_2_2_2_0 vx1 96999696014444532 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_2_2_2_0 96999696014444532 ≤ 99862318977164964 := by decide +kernel
end pk1_2_2_2_0_v

namespace pk1_30_10_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx5,
vx0,
![593634496691,0,10558167391,0],
![0,114755480412,0,0],
![61052236571,0,0,0],
vx51,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2568153850957,422068447690,44746403515,708247913],
![17256144161000,272151105213,80217774118,0],
![18790716631905,0,0,0],
![0,358313050300,221218,0],
![24410036969096,233837598933,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx19
  | some i => match i.val with
    | 1 => ![635935335964,51513251478,12004901818,249721277]
    | 3 => ![585363821984,51513496085,11046669345,249721296]
    | 4 => ![585363821984,51513496085,11046669345,249721296]
    | 5 => ![1240277826965,87647904617,15551151903,488400999]
    | 7 => vx19
    | 9 => vx19
    | 10 => vx19
    | 12 => ![1032521344331,87647904617,15947329048,488400999]
    | 13 => vx19
    | 15 => ![1624141257966,87830933696,15815019418,483334564]
    | 16 => ![2162855533965,190425717753,31582782943,407317959]
    | 17 => ![1211761180966,87647904617,15551151903,488400999]
    | 18 => vx19
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt2,rt6,rt0,rt1,rt226,rt2,rt256,rt6,rt0,rt683,rt6,rt0,rt6,rt1,rt2,rt1,(200865653,1277572),rt0,rt684,rt357,rt358,rt730,rt216,rt210] [rt7,rt7,rt7,rt7,rt7,rt7,rt212,rt212,rt685,rt685,rt248,rt97,rt97,rt97,rt248,rt97,rt97,rt97,rt248,rt97,rt359,rt216,rt216,rt216,rt210],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt536,rt263,rt6,rt1,rt2,rt124,rt182,rt125,rt6,rt1,rt375,rt6,rt1,rt6,rt2,rt1,rt0,rt4,rt1,rt376,rt166,rt167,rt399,rt68,rt103] [rt7,rt7,rt7,rt7,rt7,rt7,rt105,rt105,rt377,rt377,rt117,rt13,rt13,rt13,rt117,rt13,rt13,rt13,rt117,rt13,rt235,rt68,rt68,rt68,rt103],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt0,rt2,rt1,rt0,rt124,rt1,rt125,rt6,rt0,rt375,(324579695,731197),rt1,rt6,rt0,rt2,(174049980,1499669),rt686,rt0,rt376,rt166,rt167,rt399,rt68,rt103] [rt7,rt7,rt7,rt7,rt7,rt7,rt105,rt105,rt377,rt377,rt117,rt13,rt13,rt13,rt117,rt13,rt13,rt13,rt117,rt13,rt235,rt68,rt68,rt68,rt103],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt0,rt0,rt1,rt0,(239248441,1055397),rt32,rt4,rt20,rt2,rt1,rt220,rt0,rt0,rt2,rt2,rt1,rt436,rt1,rt6,rt177,rt627,rt628,rt217,rt28,rt351] [rt3,rt3,rt3,rt3,rt3,rt3,rt213,rt213,rt113,rt113,rt437,rt39,rt39,rt39,rt437,rt39,rt39,rt39,rt437,rt39,rt789,rt28,rt28,rt28,rt351],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt1,rt0,rt1,rt1,rt1,rt32,rt1,rt20,rt0,rt2,rt220,rt0,rt2,rt0,rt2,rt0,rt436,rt1,rt2,rt177,rt90,rt91,rt217,rt28,rt35] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt113,rt1,rt62,rt16,rt16,rt16,rt62,rt16,rt16,rt16,rt62,rt16,rt112,rt28,rt28,rt28,rt35],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt0,rt4,rt2,rt0,rt2,rt0,rt2,rt20,rt0,rt6,rt220,rt6,rt2,rt6,rt0,rt0,rt436,rt0,rt0,rt177,rt90,rt91,rt0,rt28,rt35] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt113,rt113,rt62,rt16,rt16,rt16,rt62,rt16,rt16,rt16,rt62,rt16,rt4,rt28,rt28,rt28,rt35],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt1,rt0,rt2,rt1,rt1,rt32,rt0,rt20,rt6,rt0,rt4,rt6,rt0,rt33,rt1,rt0,rt4,rt0,rt0,rt177,rt90,rt91,rt217,rt28,rt35] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt113,rt113,rt62,rt16,rt16,rt16,rt62,rt16,rt16,rt16,rt62,rt16,rt112,rt28,rt28,rt28,rt35],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt0,rt0,rt0,rt2,rt4,(180510702,1446159),rt1,rt257,rt2,rt0,(135232093,1974308),rt6,rt0,rt2,rt2,rt0,(192068778,1350431),rt4,rt0,(69751260,3947333),rt90,rt91,(171539762,1520460),rt28,rt35] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt687,rt687,rt62,rt16,rt16,rt16,rt62,rt16,rt16,rt16,rt62,rt16,rt112,rt629,rt629,rt28,rt35],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt1,rt0,rt0,rt0,rt1,rt4,rt1,rt20,rt1,rt4,rt220,rt136,rt1,rt4,rt9,rt2,rt4,rt2,rt0,rt177,rt90,rt91,rt217,rt28,rt35] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt10,rt14,rt62,rt16,rt16,rt16,rt62,rt16,rt16,rt16,rt62,rt16,rt112,rt28,rt28,rt28,rt35],
quote90 12055 87830146096 4965497717 145091848 1825832 0 0 [rt2,rt1,rt0,rt0,rt0,rt0,rt2,(108321996,2497540),rt0,rt6,(134557042,1984473),rt2,rt0,rt1,(235474843,1076707),rt1,rt1,rt0,rt2,(69403076,3969005),(51347044,5414802),(89664545,3044249),(171389921,1521701),rt404,rt688] [rt249,rt249,rt249,rt249,rt249,rt249,rt866,rt866,(157923204,1672557),(157923204,1672557),(137074402,1946565),rt316,rt316,rt316,(137074402,1946565),rt316,rt316,rt316,(137074402,1946565),rt316,(163869952,1604648),rt404,rt404,rt404,rt688],
quote90 0 190424936934 0 202924386 1260521 0 0 [rt4,rt0,rt9,rt0,rt4,rt0,rt0,rt2,rt1,rt0,rt1,rt1,rt1,rt2,rt2,rt4,rt0,rt0,rt0,(110897190,2436139),rt631,rt632,(189246958,1373803),rt633,rt634] [rt145,rt145,rt145,rt145,rt145,rt0,rt689,rt689,rt4,rt2,rt585,rt202,rt202,rt202,rt1,rt202,rt202,rt202,rt585,rt202,rt0,rt635,rt635,rt633,rt634],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt4,rt1,rt33,rt4,rt2,rt1,rt4,rt20,rt33,rt1,rt220,rt6,rt0,rt2,rt4,rt4,rt0,rt0,rt0,rt177,rt636,rt637,rt217,rt28,rt352] [rt3,rt3,rt3,rt3,rt3,rt3,rt214,rt214,rt113,rt113,rt438,rt39,rt39,rt39,rt438,rt39,rt39,rt39,rt438,rt39,rt1,rt28,rt28,rt28,rt352],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt2,rt4,rt2,rt0,rt2,rt32,rt2,rt20,rt2,rt0,rt220,rt6,rt2,rt33,rt0,rt1,rt1,rt2,rt0,rt177,rt90,rt91,rt217,rt28,rt35] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt113,rt113,rt62,rt16,rt16,rt16,rt62,rt16,rt16,rt16,rt62,rt16,rt112,rt28,rt28,rt28,rt35],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt1,rt14,rt14,rt4,rt9,rt1,rt1,rt20,rt2,rt1,rt136,rt0,rt4,rt4,rt4,rt1,rt0,rt4,rt2,rt177,rt90,rt91,rt0,rt28,rt35] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt1,rt113,rt10,rt16,rt16,rt16,rt62,rt16,rt16,rt16,rt62,rt16,rt4,rt28,rt28,rt28,rt35]]
private theorem success : checkAll pk1_30_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_10_0_0 lg mn ≤ 86681822049365965 := by decide +kernel
theorem cert : Cert pk1_30_10_0_0 vx1 86681822049365965 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_10_0_0 86681822049365965 ≤ 89654642219831301 := by decide +kernel
end pk1_30_10_0_0_v

namespace pk1_30_10_10_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx6,
vx0,
![338185452712,0,10644768481,0],
![0,63438297466,0,0],
![54125866491,0,0,0],
vx66,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2931087252771,746273856293,117644120958,0],
![16907999857001,0,0,782146050],
vx0,
![17026905558652,565710591666,0,0],
![24237805783349,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![834875124877,77543387789,14326504868,532028409]
  | some i => match i.val with
    | 1 => ![635935335964,51513247379,12004901819,249721244]
    | 3 => vx20
    | 4 => vx20
    | 5 => ![888100506877,77543387789,14326504868,532028409]
    | 7 => vx35
    | 9 => vx35
    | 10 => vx35
    | 12 => vx35
    | 13 => ![760936555853,77543387789,14326504868,532028409]
    | 15 => ![1266441862878,78221676128,14968968655,516709879]
    | 16 => ![1545057033877,118627640135,29978680383,463766449]
    | 17 => ![940742580877,77543387789,14326504868,532028409]
    | 18 => vx35
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt0,rt6,rt388,rt265,rt266,rt507,rt508,rt6,rt0,rt690,rt6,rt1,(318710085,751821),rt0,rt1,rt0,rt691,rt1,rt692,rt284,rt285,rt362,rt168,rt169] [rt8,rt8,rt8,rt8,rt8,rt8,rt317,rt317,rt693,rt693,rt250,rt98,rt98,rt98,rt250,rt98,rt98,rt98,rt250,rt98,(183464881,1421692),rt363,rt363,rt168,rt169],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt2,rt211,rt134,rt135,rt131,rt289,rt278,rt6,rt2,rt378,rt6,(195685966,1320472),rt6,rt1,rt0,rt1,rt392,rt2,rt379,rt138,rt139,rt170,rt78,rt79] [rt8,rt8,rt8,rt8,rt8,rt8,rt99,rt99,rt405,rt405,rt118,rt34,rt34,rt34,rt118,rt34,rt34,rt34,rt118,rt34,rt4,rt171,rt171,rt78,rt79],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt640,rt2,rt2,rt0,rt135,rt131,rt289,rt278,rt2,rt0,rt378,rt2,rt0,rt6,rt2,rt1,rt1,rt392,rt0,rt379,rt138,rt139,rt170,rt78,rt79] [rt8,rt8,rt8,rt8,rt8,rt8,rt99,rt99,rt405,rt405,rt118,rt34,rt34,rt34,rt118,rt34,rt34,rt34,rt118,rt34,rt1,rt171,rt171,rt78,rt79],
quote90 12055 77542600340 5715895589 119208089 2256715 0 0 [rt1,rt1,rt1,rt0,rt2,rt268,rt0,rt46,rt1,rt1,rt192,rt2,rt0,rt1,rt0,rt2,rt439,rt1,(247240271,1010266),rt159,rt746,rt747,rt129,rt45,rt492] [rt5,rt5,rt5,rt5,rt5,rt5,rt318,rt318,rt89,rt4,rt440,rt40,rt40,rt40,rt440,rt40,rt40,rt40,rt440,rt40,rt1,rt251,rt251,rt45,rt492],
quote90 12055 77542600340 5920516119 96404311 2820451 0 0 [rt1,rt1,rt4,rt2,rt1,rt43,rt1,rt46,rt0,rt1,rt192,rt2,rt2,rt0,rt1,rt2,rt439,rt1,rt0,rt159,rt163,rt164,rt129,rt45,rt108] [rt5,rt5,rt5,rt5,rt5,rt5,rt49,rt49,rt1,rt89,rt86,rt26,rt26,rt26,rt86,rt26,rt26,rt26,rt86,rt26,rt0,rt251,rt251,rt45,rt108],
quote90 12055 77542600340 5686091317 96404311 2820451 0 0 [rt4,rt0,rt6,rt2,rt84,rt43,rt109,rt46,rt6,rt0,rt192,rt2,rt0,rt6,rt4,rt1,rt1,rt1,rt0,rt159,rt163,rt164,rt129,rt45,rt108] [rt5,rt5,rt5,rt5,rt5,rt5,rt49,rt49,rt89,rt89,rt86,rt26,rt26,rt26,rt86,rt26,rt26,rt26,rt86,rt26,rt401,rt251,rt251,rt45,rt108],
quote90 12055 77542600340 6025062481 96404311 2820451 0 0 [rt1,rt0,rt2,rt0,rt0,rt43,rt109,rt46,rt6,rt2,rt192,rt6,rt2,rt33,(222957758,1147391),rt2,rt1,rt586,rt0,rt159,rt163,rt164,rt129,rt45,rt108] [rt5,rt5,rt5,rt5,rt5,rt5,rt49,rt49,rt1,rt89,rt86,rt26,rt26,rt26,rt86,rt26,rt26,rt26,rt86,rt26,rt401,rt251,rt251,rt45,rt108],
quote90 12055 77542600340 5545853952 96404311 2820451 0 0 [rt14,rt2,rt4,rt0,rt2,rt14,rt1,rt46,rt0,rt14,rt9,rt1,rt1,rt0,rt4,rt1,rt9,rt14,rt14,rt159,rt163,rt164,rt1,rt45,rt108] [rt5,rt5,rt5,rt5,rt5,rt5,rt49,rt49,rt89,rt89,rt86,rt26,rt26,rt26,rt86,rt26,rt26,rt26,rt86,rt26,rt401,rt251,rt251,rt45,rt108],
quote90 12055 77542600340 6087537359 102139133 2654208 0 0 [rt4,rt4,rt6,rt232,rt2,rt4,rt109,rt46,rt2,rt2,rt192,rt6,rt0,rt6,rt0,rt0,rt4,(156353250,1690486),rt1,rt159,rt748,rt749,rt129,rt45,rt494] [rt5,rt5,rt5,rt5,rt5,rt5,rt319,rt319,rt89,rt89,rt441,rt40,rt40,rt40,rt441,rt40,rt40,rt40,rt441,rt40,rt0,rt251,rt251,rt45,rt494],
quote90 12055 78220890194 5427311731 137329917 1942717 0 0 [rt1,rt9,rt0,rt0,rt2,rt0,rt2,rt758,rt0,rt2,(130682301,2042823),rt2,rt0,rt0,(228694045,1114998),rt0,(185606754,1403952),rt1,rt4,(67404525,4093401),rt750,rt751,rt840,rt495,rt496] [rt96,rt96,rt96,rt96,rt96,rt96,rt509,rt509,rt1,rt867,rt442,rt203,rt203,rt203,rt442,rt203,rt203,rt203,rt442,rt203,rt0,(114149595,2358591),(114149595,2358591),rt495,rt496],
quote90 5328 118626852359 70490037 207390180 1235302 0 0 [rt1,rt0,rt33,rt6,rt2,rt1,rt2,rt0,rt2,rt0,rt0,rt2,rt0,rt33,rt0,rt4,rt0,rt4,rt2,(106903765,2531355),rt752,rt753,rt842,rt497,rt498] [rt245,rt245,rt245,rt245,rt245,rt0,rt694,rt694,rt0,rt2,rt443,rt204,rt204,rt204,rt443,rt204,rt204,rt204,rt443,rt204,rt1,(126109525,2124207),(126109525,2124207),rt497,rt498],
quote90 12055 77542600340 5872977722 126274145 2121046 0 0 [rt2,rt0,rt1,rt0,rt0,rt343,rt1,rt46,rt4,rt1,rt192,rt1,rt2,rt1,rt0,rt1,rt439,rt0,rt1,rt159,rt754,rt755,rt129,rt45,rt499] [rt5,rt5,rt5,rt5,rt5,rt5,rt320,rt320,rt89,rt89,rt444,rt40,rt40,rt40,rt444,rt40,rt40,rt40,rt444,rt40,rt0,rt251,rt251,rt45,rt499],
quote90 12055 77542600340 6087537359 96404311 2820451 0 0 [rt4,rt0,rt6,rt187,rt84,rt43,rt109,rt46,rt2,rt0,rt192,rt6,rt1,rt33,rt2,rt4,rt0,rt586,rt0,rt159,rt163,rt164,rt129,rt45,rt108] [rt5,rt5,rt5,rt5,rt5,rt5,rt49,rt49,rt89,rt1,rt86,rt26,rt26,rt26,rt86,rt26,rt26,rt26,rt86,rt26,rt401,rt251,rt251,rt45,rt108],
quote90 12055 77542600340 6087537359 112063768 2408324 0 0 [rt14,rt4,rt9,rt0,rt14,rt10,rt109,rt46,rt2,rt2,rt136,rt0,rt14,rt0,rt0,rt0,rt0,rt1,rt0,rt159,rt756,rt757,rt1,rt45,rt500] [rt5,rt5,rt5,rt5,rt5,rt5,rt321,rt321,rt89,rt89,rt445,rt40,rt40,rt40,rt445,rt40,rt40,rt40,rt445,rt40,rt0,rt251,rt251,rt45,rt500]]
private theorem success : checkAll pk1_30_10_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_10_10_0 lg mn ≤ 77078662591439199 := by decide +kernel
theorem cert : Cert pk1_30_10_10_0 vx1 77078662591439199 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_10_10_0 77078662591439199 ≤ 79941285554159631 := by decide +kernel
end pk1_30_10_10_0_v

namespace pk1_30_10_2_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx6,
vx0,
![432536508536,0,11830893139,0],
![443098404482,99676689791,0,0],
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
![2568153850957,694219552902,43231900512,0],
![17256144161000,0,81732277121,725973576],
vx0,
![18835172401752,581526502732,221219,0],
![24365581199249,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![834875124877,77543387789,14326504396,532028327]
  | some i => match i.val with
    | 1 => ![635935335964,51513247379,12004901818,249721244]
    | 3 => ![585363821984,51513468656,11046669345,249721296]
    | 4 => ![585363821984,51513468656,11046669345,249721296]
    | 5 => ![888100506877,77543387789,14326504396,532028327]
    | 7 => vx53
    | 9 => ![718212128547,77543387789,14326504396,532028327]
    | 10 => vx53
    | 12 => vx53
    | 13 => ![760936555853,77543387789,14326504396,532028327]
    | 15 => ![1266050518878,78077086001,14980594235,519469624]
    | 16 => ![1684838942878,111071024488,27521417629,462689577]
    | 17 => ![940742580877,77543387789,14326504396,532028327]
    | 18 => vx53
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt1,rt6,rt2,rt265,rt266,rt507,rt508,rt33,rt1,rt683,rt33,rt0,rt0,rt1,rt9,(180993692,1442159),rt0,rt2,rt684,rt357,rt358,rt730,rt216,rt210] [rt8,rt8,rt8,rt8,rt8,rt8,rt317,rt317,(149563628,1768021),rt4,rt248,rt97,rt97,rt97,rt248,rt97,rt97,rt97,rt248,rt97,rt359,rt216,rt216,rt216,rt210],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt2,rt211,rt134,rt135,rt131,rt0,rt278,rt6,rt0,rt375,rt0,rt2,rt6,rt0,rt2,(174049980,1499669),rt686,rt2,rt376,rt166,rt167,rt399,rt68,rt103] [rt8,rt8,rt8,rt8,rt8,rt8,rt99,rt99,rt510,rt510,rt117,rt13,rt13,rt13,rt117,rt13,rt13,rt13,rt117,rt13,rt235,rt68,rt68,rt68,rt103],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt0,rt2,rt134,rt135,rt131,rt289,rt278,rt2,rt2,rt375,rt6,rt1,rt6,rt4,rt0,rt1,rt686,rt0,rt376,rt166,rt167,rt399,rt68,rt103] [rt8,rt8,rt8,rt8,rt8,rt8,rt99,rt99,rt510,rt510,rt117,rt13,rt13,rt13,rt117,rt13,rt13,rt13,rt117,rt13,rt235,rt68,rt68,rt68,rt103],
quote90 12055 77542600340 5715895589 119208089 2256715 0 0 [rt0,rt0,rt2,rt1,rt4,rt268,rt109,rt46,rt0,rt1,rt290,rt1,rt0,rt1,rt0,rt0,rt406,rt1,rt2,rt252,rt732,rt733,rt306,rt44,rt468] [rt5,rt5,rt5,rt5,rt5,rt5,rt318,rt318,rt178,rt178,rt695,rt31,rt31,rt31,rt695,rt31,rt31,rt31,rt695,rt31,rt793,rt44,rt44,rt44,rt468],
quote90 12055 77542600340 5920516119 96404311 2820451 0 0 [rt1,rt0,rt0,rt1,rt1,rt43,rt1,rt46,rt4,rt1,rt290,rt2,rt1,rt2,rt1,rt2,rt406,rt1,rt0,rt252,rt161,rt162,rt0,rt44,rt104] [rt5,rt5,rt5,rt5,rt5,rt5,rt49,rt49,rt178,rt1,rt142,rt50,rt50,rt50,rt142,rt50,rt50,rt50,rt142,rt50,rt195,rt44,rt44,rt44,rt104],
quote90 12055 77542600340 5686091317 96404311 2820451 0 0 [rt2,rt0,rt6,rt187,rt84,rt43,rt109,rt46,rt6,rt2,rt290,rt6,rt1,rt6,rt0,rt0,rt406,rt4,rt0,rt252,rt161,rt162,rt306,rt44,rt104] [rt5,rt5,rt5,rt5,rt5,rt5,rt49,rt49,rt1,rt178,rt142,rt50,rt50,rt50,rt142,rt50,rt50,rt50,rt142,rt50,rt4,rt44,rt44,rt44,rt104],
quote90 12055 77542600340 6025062481 96404311 2820451 0 0 [rt0,rt4,rt4,rt0,rt1,rt43,rt109,rt46,rt33,rt0,rt290,rt33,rt0,rt6,(233548157,1087587),rt2,rt0,rt2,rt2,rt252,rt161,rt162,rt306,rt44,rt104] [rt5,rt5,rt5,rt5,rt5,rt5,rt49,rt49,rt178,rt1,rt142,rt50,rt50,rt50,rt142,rt50,rt50,rt50,rt142,rt50,rt195,rt44,rt44,rt44,rt104],
quote90 12055 77542600340 5545853952 96404311 2820451 0 0 [rt1,rt0,rt6,rt187,rt84,rt43,rt109,rt46,rt2,rt2,rt290,rt6,rt2,rt0,rt4,rt0,rt406,rt2,rt4,rt252,rt161,rt162,rt306,rt44,rt104] [rt5,rt5,rt5,rt5,rt5,rt5,rt49,rt49,rt1,rt178,rt142,rt50,rt50,rt50,rt142,rt50,rt50,rt50,rt142,rt50,rt195,rt44,rt44,rt44,rt104],
quote90 12055 77542600340 6087537359 102139133 2654208 0 0 [rt6,rt0,rt1,rt2,rt2,rt136,rt9,rt46,rt10,rt14,rt290,rt9,rt0,rt10,rt10,rt0,rt10,rt0,rt0,rt252,rt734,rt735,rt306,rt44,rt469] [rt5,rt5,rt5,rt5,rt5,rt5,rt319,rt319,rt178,rt1,rt14,rt31,rt31,rt31,rt759,rt31,rt31,rt31,rt759,rt31,rt4,rt44,rt44,rt44,rt469],
quote90 12055 78076300108 5434260628 137436572 1941111 0 0 [rt2,rt0,rt0,rt4,rt0,rt0,rt0,(102606756,2640653),rt0,rt6,rt4,rt6,rt0,rt2,(239388243,1054607),rt1,rt1,rt0,rt0,(70556499,3902550),(50570045,5498755),(89360639,3054775),(171886298,1517590),rt476,rt642] [rt237,rt237,rt237,rt237,rt237,rt237,rt868,rt868,rt1,(160547776,1642586),(132792079,2011052),rt322,rt322,rt322,(132792079,2011052),rt322,rt322,rt322,(132792079,2011052),rt322,(161390223,1632965),rt476,rt476,rt476,rt642],
quote90 12055 111070239516 537426023 226152863 1129348 0 0 [rt2,rt0,rt6,rt2,rt33,rt1,rt6,rt1,rt6,rt4,(200777063,1278306),rt2,rt0,rt2,rt0,rt1,rt1,rt1,rt1,(103558665,2613058),rt736,rt737,(186088816,1399959),rt795,rt796] [rt184,rt184,rt184,rt184,rt1,rt184,rt869,rt869,rt0,rt2,rt760,rt323,rt323,rt323,rt760,rt323,rt323,rt323,rt760,rt323,rt1,rt798,rt798,rt795,rt796],
quote90 12055 77542600340 5872977722 126274145 2121046 0 0 [rt2,rt0,rt1,rt0,rt1,rt343,rt0,rt46,rt0,rt1,rt290,rt1,rt0,rt0,rt2,rt2,rt0,rt1,rt0,rt252,rt738,rt739,rt306,rt44,rt470] [rt5,rt5,rt5,rt5,rt5,rt5,rt320,rt320,rt178,rt178,rt696,rt31,rt31,rt31,rt696,rt31,rt31,rt31,rt696,rt31,(150687188,1755190),rt44,rt44,rt44,rt470],
quote90 12055 77542600340 6087537359 96404311 2820451 0 0 [rt0,rt0,rt6,rt2,rt84,rt43,rt109,rt46,rt6,rt2,rt290,rt0,rt0,rt6,rt0,rt1,rt0,rt0,rt0,rt252,rt161,rt162,rt306,rt44,rt104] [rt5,rt5,rt5,rt5,rt5,rt5,rt49,rt49,rt178,rt1,rt142,rt50,rt50,rt50,rt142,rt50,rt50,rt50,rt142,rt50,rt195,rt44,rt44,rt44,rt104],
quote90 12055 77542600340 6087537359 112063768 2408324 0 0 [rt14,rt9,rt4,rt2,rt4,rt9,rt0,rt46,rt1,rt0,rt4,rt1,rt4,rt1,rt0,rt0,rt406,(220955861,1158696),rt0,rt252,rt740,rt741,rt0,rt44,rt471] [rt5,rt5,rt5,rt5,rt5,rt5,rt321,rt321,rt1,rt178,rt761,rt31,rt31,rt31,rt761,rt31,rt31,rt31,rt761,rt31,rt799,rt44,rt44,rt44,rt471]]
private theorem success : checkAll pk1_30_10_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_10_2_0 lg mn ≤ 79411631509609319 := by decide +kernel
theorem cert : Cert pk1_30_10_2_0 vx1 79411631509609319 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_10_2_0 79411631509609319 ≤ 82274254472329751 := by decide +kernel
end pk1_30_10_2_0_v
end
end Band78A1.Early80
namespace Band78A1.Early80
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000
open Band78A1.C10 (totalFee)
open Koala6978.Band78A1.WideData (introIndices)
open Koala6978.Band78A1.WideProfiles

namespace pk1_30_10_8_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx5,
vx0,
![171363139447,78517088088,9372042733,0],
vx0,
vx0,
![0,0,0,1389572973],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2931087252771,475619925920,117644120958,764638348],
vx67,
vx0,
![16982449788805,576334738167,0,5275],
![24282261553196,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx2
  | some i => match i.val with
    | 1 => vx11
    | 3 => vx54
    | 4 => vx54
    | 5 => vx36
    | 7 => vx2
    | 9 => vx2
    | 10 => vx2
    | 12 => ![1032521344331,87647904617,15947328944,488401234]
    | 13 => vx2
    | 15 => ![1624163858967,87874613324,15814348403,482125234]
    | 16 => vx68
    | 17 => vx37
    | 18 => vx2
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt1,rt2,rt0,rt4,rt226,rt0,rt256,rt6,rt0,rt690,rt6,rt0,rt2,rt0,rt0,rt870,rt691,rt0,rt692,rt284,rt285,rt362,rt168,rt169] [rt7,rt7,rt7,rt7,rt7,rt7,rt212,rt212,rt697,rt697,rt250,rt98,rt98,rt98,rt250,rt98,rt98,rt98,rt250,rt98,rt0,rt363,rt363,rt168,rt169],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt263,rt537,rt1,rt2,rt124,rt182,rt125,rt6,rt0,rt378,rt2,rt0,rt6,rt0,rt4,rt762,rt392,rt0,rt379,rt138,rt139,rt170,rt78,rt79] [rt7,rt7,rt7,rt7,rt7,rt7,rt105,rt105,rt380,rt380,rt118,rt34,rt34,rt34,rt118,rt34,rt34,rt34,rt118,rt34,rt698,rt171,rt171,rt78,rt79],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt263,rt6,rt0,rt2,rt124,rt1,rt125,rt6,rt0,rt378,rt2,rt0,rt6,rt2,rt2,rt762,rt392,rt0,rt379,rt138,rt139,rt170,rt78,rt79] [rt7,rt7,rt7,rt7,rt7,rt7,rt105,rt105,rt380,rt380,rt118,rt34,rt34,rt34,rt118,rt34,rt34,rt34,rt118,rt34,rt698,rt171,rt171,rt78,rt79],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt0,rt0,rt1,rt0,rt2,rt32,rt0,rt20,rt2,rt2,rt185,rt1,rt0,rt1,rt1,rt0,rt446,(179147034,1457454),(246764245,1012955),rt179,rt422,rt423,rt66,rt22,rt307] [rt3,rt3,rt3,rt3,rt3,rt3,rt213,rt213,rt699,rt699,rt447,rt12,rt12,rt12,rt447,rt12,rt12,rt12,rt447,rt12,rt0,rt54,rt54,rt22,rt307],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt4,rt0,rt0,rt2,rt0,rt32,rt2,rt20,rt1,rt0,rt185,rt0,rt0,rt4,rt0,rt2,rt446,rt344,rt0,rt179,rt56,rt57,rt66,rt22,rt30] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt102,rt102,rt59,rt12,rt12,rt12,rt59,rt12,rt12,rt12,rt59,rt12,rt0,rt54,rt54,rt22,rt30],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt2,rt1,rt2,rt2,rt1,rt1,rt4,rt20,rt1,rt6,rt185,rt6,rt2,rt6,rt0,rt0,rt0,rt344,rt2,rt179,rt56,rt57,rt66,rt22,rt30] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt102,rt102,rt59,rt12,rt12,rt12,rt59,rt12,rt12,rt12,rt59,rt12,rt0,rt54,rt54,rt22,rt30],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt0,rt0,rt2,rt1,rt0,rt4,rt1,rt20,rt6,rt0,rt185,(285073717,870010),rt0,rt2,rt2,rt0,rt446,rt344,rt1,rt179,rt56,rt57,rt66,rt22,rt30] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt102,rt102,rt59,rt12,rt12,rt12,rt59,rt12,rt12,rt12,rt59,rt12,rt258,rt54,rt54,rt22,rt30],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt9,rt1,rt9,rt1,rt0,rt4,rt0,rt257,rt4,rt4,rt9,rt2,rt9,rt0,rt10,rt1,rt4,rt14,rt4,(66629879,4141618),rt56,rt57,rt4,rt22,rt30] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt102,rt102,rt59,rt205,rt205,rt205,rt59,rt205,rt205,rt205,rt59,rt205,rt1,rt477,rt477,rt22,rt30],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt2,rt0,rt6,rt0,rt1,rt32,rt0,rt20,rt6,rt2,rt185,rt6,(218342455,1173454),rt2,rt1,rt0,rt1,rt9,rt0,rt179,rt56,rt57,rt66,rt22,rt30] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt102,rt102,rt59,rt12,rt12,rt12,rt59,rt12,rt12,rt12,rt59,rt12,rt1,rt54,rt54,rt22,rt30],
quote90 12055 87873830457 4963398278 145085694 1825924 0 0 [rt2,rt0,rt0,rt0,rt4,rt1,rt2,rt511,rt0,rt6,(128501964,2078272),rt6,rt2,rt1,(224878456,1136545),rt0,rt1,rt1,rt1,(66279930,4163400),rt700,rt701,rt763,rt407,rt408] [rt82,rt82,rt82,rt82,rt82,rt82,rt512,rt512,rt4,rt871,rt448,rt206,rt206,rt206,rt448,rt206,rt206,rt206,rt448,rt206,rt1,rt702,rt702,rt407,rt408],
quote90 0 122903019346 0 250671290 990891 0 0 [rt0,rt1,rt2,rt0,rt4,rt1,rt0,rt2,rt6,rt2,rt2,rt6,rt1,rt6,rt1,rt2,rt1,rt1,rt1,(115418329,2329478),rt577,rt578,rt676,rt373,rt374] [rt121,rt121,rt121,rt121,rt121,rt121,rt703,rt703,(207674642,1233696),rt2,rt449,rt207,rt207,rt207,rt449,rt207,rt207,rt207,rt449,rt207,rt0,rt704,rt704,rt373,rt374],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt1,rt0,rt0,rt6,rt2,rt32,rt0,rt20,rt6,rt4,rt185,rt0,rt2,rt2,rt0,rt6,rt0,rt1,rt2,rt179,rt426,rt427,rt66,rt22,rt308] [rt3,rt3,rt3,rt3,rt3,rt3,rt214,rt214,rt764,rt4,rt450,rt12,rt12,rt12,rt450,rt12,rt12,rt12,rt450,rt12,rt0,rt54,rt54,rt22,rt308],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt6,rt1,rt6,rt2,rt0,rt1,rt0,rt20,rt6,rt1,rt185,(285073717,870010),rt0,rt6,rt2,rt1,rt0,rt344,rt0,rt179,rt56,rt57,rt66,rt22,rt30] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt102,rt102,rt59,rt12,rt12,rt12,rt59,rt12,rt12,rt12,rt59,rt12,rt0,rt54,rt54,rt22,rt30],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt4,rt1,rt1,rt1,rt9,rt4,rt1,rt20,rt1,rt0,rt185,rt0,rt4,rt2,rt0,rt1,rt0,rt344,rt2,rt179,rt56,rt57,rt66,rt22,rt30] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt102,rt102,rt59,rt12,rt12,rt12,rt59,rt12,rt12,rt12,rt59,rt12,rt258,rt54,rt54,rt22,rt30]]
private theorem success : checkAll pk1_30_10_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_10_8_0 lg mn ≤ 84341793359933882 := by decide +kernel
theorem cert : Cert pk1_30_10_8_0 vx1 84341793359933882 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_10_8_0 84341793359933882 ≤ 87314613530399218 := by decide +kernel
end pk1_30_10_8_0_v

namespace pk1_30_12_12_0_v
private def lg : Ledger := ⟨vx1,![588141858073,42300503528,3521843132,272713145],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,0,158179729],
vx0,
![0,15199638531,7783018416,0],
![0,93352138247,0,0],
vx0,
![0,0,0,1662184551],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2956353819960,745252634294,118125367783,701127326],
![16907999857001,0,0,0],
vx0,
![16945028558206,361068772691,0,0],
![24319682783795,223613574594,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx21
  | some i => match i.val with
    | 1 => ![635935335965,51513249772,12004901819,249721230]
    | 3 => ![585363811289,51513487354,11046669221,249721240]
    | 4 => ![585363811289,51513487354,11046669221,249721240]
    | 5 => ![1582229779038,95737736321,16617081554,456014154]
    | 7 => vx21
    | 9 => vx21
    | 10 => vx21
    | 12 => ![1338519965038,95737736321,17742282014,456014154]
    | 13 => vx21
    | 15 => ![1963380459039,95737736321,16617081554,456014154]
    | 16 => ![2435646487083,150491387080,38608233269,367945784]
    | 17 => ![1472091219039,95737736321,16617081554,456014154]
    | 18 => vx21
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt1,rt1,rt1,rt0,rt0,rt2,(106347514,2544617),rt2,rt1,(118927331,2262105),rt0,(199816677,1286260),rt1,rt0,rt0,rt4,(141905514,1873814),rt0,(61341435,4508820),rt284,rt285,rt362,rt168,rt169] [rt110,rt110,rt110,rt110,rt110,rt110,(81719651,3351693),(81719651,3351693),(90995908,2998137),(90995908,2998137),(113867624,2365314),rt587,rt587,rt587,(113867624,2365314),rt587,rt587,rt587,(113867624,2365314),rt587,(183464881,1421692),rt363,rt363,rt168,rt169],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt6,rt6,rt0,rt2,(167454098,1563718),rt0,rt872,rt1,rt0,(114038391,2361243),rt1,(191561486,1354633),rt4,(199567204,1288326),rt0,rt1,(136042854,1962099),rt1,(58819771,4708180),rt138,rt139,rt170,rt78,rt79] [rt110,rt110,rt110,rt110,rt110,rt110,rt873,rt873,rt110,rt110,rt705,rt324,rt324,rt324,rt705,rt324,rt324,rt324,rt705,rt324,rt698,rt171,rt171,rt78,rt79],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt0,rt6,rt0,rt0,(167454098,1563718),rt1,rt872,rt0,rt0,(114038391,2361243),rt0,(191561486,1354633),rt0,rt0,rt2,(161967578,1626372),(136042854,1962099),rt1,(58819771,4708180),rt138,rt139,rt170,rt78,rt79] [rt110,rt110,rt110,rt110,rt110,rt110,rt873,rt873,rt110,rt110,rt705,rt324,rt324,rt324,rt705,rt324,rt324,rt324,rt705,rt324,rt0,rt171,rt171,rt78,rt79],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt0,rt0,rt0,rt0,rt2,rt513,rt2,rt260,rt2,rt1,rt514,rt2,(232381844,1094173),rt2,rt0,rt1,rt765,rt1,rt1,rt451,(46789520,5955098),(86478158,3157621),rt452,rt221,(127721577,2093256)] [rt19,rt19,rt19,rt19,rt19,rt19,rt253,rt253,(117620405,2287198),(117620405,2287198),rt453,rt60,rt60,rt60,rt453,rt60,rt60,rt60,rt453,rt60,rt0,rt254,rt254,rt221,(127721577,2093256)],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt0,rt2,rt1,rt1,rt2,rt513,rt1,rt260,rt1,rt2,rt514,rt2,rt2,rt1,rt1,rt1,rt765,rt1,rt2,rt451,rt588,rt589,rt452,rt221,rt325] [rt19,rt19,rt19,rt19,rt19,rt19,rt253,rt253,rt19,rt19,rt222,rt60,rt60,rt60,rt222,rt60,rt60,rt60,rt222,rt60,rt0,rt254,rt254,rt221,rt325],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt0,rt0,rt1,rt0,rt0,rt1,rt2,rt260,rt0,rt0,rt514,rt1,rt2,rt4,rt1,rt4,rt765,(155172704,1703967),rt0,rt451,rt588,rt589,rt452,rt221,rt325] [rt19,rt19,rt19,rt19,rt19,rt19,rt253,rt253,rt19,rt19,rt222,rt60,rt60,rt60,rt222,rt60,rt60,rt60,rt222,rt60,rt1,rt254,rt254,rt221,rt325],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt2,rt0,rt1,rt1,rt4,rt0,rt1,rt260,rt0,rt0,rt514,rt1,rt2,rt0,rt0,rt1,rt0,rt1,rt0,rt451,rt588,rt589,rt452,rt221,rt325] [rt19,rt19,rt19,rt19,rt19,rt19,rt253,rt253,rt19,rt19,rt222,rt60,rt60,rt60,rt222,rt60,rt60,rt60,rt222,rt60,rt0,rt254,rt254,rt221,rt325],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt0,rt0,rt2,rt0,rt2,rt0,rt0,(121522427,2212279),rt1,rt0,(130231093,2049617),rt0,rt2,rt0,rt2,rt1,(184965909,1409260),rt4,rt1,(67171797,4107887),rt588,rt589,(162684716,1618183),rt221,rt325] [rt19,rt19,rt19,rt19,rt19,rt19,(93380373,2915550),(93380373,2915550),rt19,rt19,rt222,rt590,rt590,rt590,rt222,rt590,rt590,rt590,rt222,rt590,rt1,(114462591,2351128),(114462591,2351128),rt221,rt325],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt0,rt0,rt1,rt2,rt10,rt9,rt260,rt14,rt1,rt514,rt4,rt1,rt1,rt9,rt1,rt9,(155172704,1703967),rt1,rt451,rt588,rt589,rt452,rt221,rt325] [rt19,rt19,rt19,rt19,rt19,rt19,rt253,rt253,rt19,rt19,rt222,rt60,rt60,rt60,rt222,rt60,rt60,rt60,rt14,rt60,rt1,rt254,rt254,rt221,rt325],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt0,rt0,rt1,rt1,rt2,rt513,rt0,rt260,rt0,rt0,rt514,rt4,(232381844,1094173),rt1,rt0,rt4,rt1,rt0,rt2,rt451,(50718908,5482670),(88015056,3101380),rt452,rt221,(128497851,2078351)] [rt19,rt19,rt19,rt19,rt19,rt19,rt253,rt253,(145954531,1812841),rt4,rt453,rt60,rt60,rt60,rt453,rt60,rt60,rt60,rt453,rt60,rt0,rt254,rt254,rt221,(128497851,2078351)],
quote90 0 150490601387 0 250671290 990891 0 0 [rt0,rt2,rt1,rt4,rt0,rt0,rt4,rt6,rt1,rt2,rt0,rt4,rt1,rt4,rt0,rt0,rt6,rt0,rt0,(122082194,2201532),(55587630,4989249),(89919354,3035424),(186315465,1398082),(116831974,2302336),(129459696,2061234)] [rt591,rt591,rt591,rt591,rt591,rt591,(203201169,1258958),(203201169,1258958),rt591,rt0,rt0,rt592,rt592,rt592,rt2,rt592,rt592,rt592,rt2,rt592,(236636540,1070146),(131088847,2036700),(131088847,2036700),(116831974,2302336),(129459696,2061234)],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt0,rt0,rt0,rt0,rt0,rt0,rt0,rt260,rt2,rt0,rt514,rt0,(232381844,1094173),rt2,rt0,rt2,rt9,rt0,rt0,rt451,(45654071,6104528),(86034051,3175733),rt452,rt221,(127497262,2097562)] [rt19,rt19,rt19,rt19,rt19,rt19,rt253,rt253,(109432885,2471052),(109432885,2471052),rt453,rt60,rt60,rt60,rt453,rt60,rt60,rt60,rt453,rt60,rt1,rt254,rt254,rt221,(127497262,2097562)],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt1,rt2,rt0,rt4,rt1,rt0,rt260,rt1,rt0,rt514,rt1,rt2,rt1,rt0,rt2,rt765,(155172704,1703967),rt1,rt451,rt588,rt589,rt452,rt221,rt325] [rt19,rt19,rt19,rt19,rt19,rt19,rt253,rt253,rt19,rt19,rt222,rt60,rt60,rt60,rt222,rt60,rt60,rt60,rt222,rt60,rt4,rt254,rt254,rt221,rt325],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt14,rt14,rt9,rt1,rt1,rt1,rt1,rt260,rt4,rt0,rt10,rt2,rt9,rt4,rt2,rt1,rt765,rt4,rt1,rt451,rt588,rt589,rt452,rt221,rt325] [rt19,rt19,rt19,rt19,rt19,rt19,rt253,rt253,rt19,rt19,rt222,rt60,rt60,rt60,rt222,rt60,rt60,rt60,rt222,rt60,(188487385,1380094),rt254,rt254,rt221,rt325]]
private theorem success : checkAll pk1_30_12_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_12_12_0 lg mn ≤ 90880393364636215 := by decide +kernel
theorem cert : Cert pk1_30_12_12_0 vx1 90880393364636215 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_12_12_0 90880393364636215 ≤ 93959024338963839 := by decide +kernel
end pk1_30_12_12_0_v

namespace pk1_30_14_12_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx44,
vx0,
![67664035122,5495329965,4850705413,0],
vx0,
![0,120736496133,0,0],
![0,0,0,2132751588],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3168467879911,461199682675,122165458278,184209743],
vx67,
vx0,
![16982449788805,361068772691,0,0],
vx12] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx2
  | some i => match i.val with
    | 1 => vx11
    | 3 => vx55
    | 4 => vx55
    | 5 => vx36
    | 7 => vx2
    | 9 => vx2
    | 10 => vx2
    | 12 => vx56
    | 13 => vx2
    | 15 => ![1624163858967,87874619712,15814348403,482124979]
    | 16 => ![1997651909951,133728493577,34486940132,409996364]
    | 17 => vx37
    | 18 => vx2
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt1,rt6,rt1,rt0,rt226,rt0,rt256,rt1,rt2,(98314625,2765074),rt2,(165191463,1589557),rt4,rt0,rt1,(139635272,1908001),(117315430,2293054),rt0,(50709618,5483674),rt284,rt285,rt362,rt168,rt169] [rt7,rt7,rt7,rt7,rt7,rt7,rt165,rt165,rt874,rt874,rt706,rt326,rt326,rt326,rt706,rt326,rt326,rt326,rt706,rt326,rt1,rt363,rt363,rt168,rt169],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt263,rt2,rt0,rt349,rt1,rt182,rt125,rt0,rt0,rt875,rt0,rt876,rt2,(163494967,1608930),rt0,(132691560,2012565),rt877,rt0,rt878,rt138,rt139,rt170,rt78,rt79] [rt7,rt7,rt7,rt7,rt7,rt7,rt165,rt165,rt515,rt515,rt381,rt154,rt154,rt154,rt381,rt154,rt154,rt154,rt381,rt154,rt1,rt171,rt171,rt78,rt79],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt1,rt6,rt0,rt0,rt4,rt182,rt125,rt2,rt0,rt875,rt4,rt876,rt0,(163494967,1608930),rt0,(132691560,2012565),rt877,rt0,rt878,rt138,rt139,rt170,rt78,rt79] [rt7,rt7,rt7,rt7,rt7,rt7,rt165,rt165,rt515,rt515,rt381,rt154,rt154,rt154,rt381,rt154,rt154,rt154,rt381,rt154,rt0,rt171,rt171,rt78,rt79],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt0,rt0,rt0,rt0,rt1,rt32,rt1,rt20,rt2,rt0,rt279,rt2,rt879,rt2,rt0,rt0,rt327,(151627833,1744448),rt707,rt280,rt422,rt423,rt66,rt22,rt307] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt880,rt880,rt382,rt24,rt24,rt24,rt382,rt24,rt24,rt24,rt382,rt24,rt0,rt54,rt54,rt22,rt307],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt0,rt0,rt1,rt2,rt2,rt32,rt0,rt20,rt0,rt2,rt279,rt2,rt409,rt4,rt708,rt2,rt327,rt345,rt707,rt280,rt56,rt57,rt66,rt22,rt30] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt155,rt155,rt111,rt24,rt24,rt24,rt111,rt24,rt24,rt24,rt111,rt24,rt258,rt54,rt54,rt22,rt30],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt2,rt1,rt2,rt1,rt0,rt0,rt4,rt20,rt1,rt0,rt279,rt0,rt409,rt0,rt0,rt6,rt327,rt345,rt707,rt280,rt56,rt57,rt66,rt22,rt30] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt155,rt155,rt111,rt24,rt24,rt24,rt111,rt24,rt24,rt24,rt111,rt24,rt1,rt54,rt54,rt22,rt30],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt0,rt1,rt6,rt1,rt0,rt32,rt1,rt20,rt1,rt1,rt279,rt1,rt409,rt2,rt1,rt2,rt4,rt345,rt1,rt280,rt56,rt57,rt66,rt22,rt30] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt155,rt155,rt111,rt24,rt24,rt24,rt111,rt24,rt24,rt24,rt111,rt24,rt1,rt54,rt54,rt22,rt30],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt9,rt1,rt9,rt0,rt0,rt1,rt0,rt257,rt2,rt4,(106112389,2550224),rt0,rt4,rt1,rt9,rt2,rt9,rt14,rt14,(54731623,5070673),rt56,rt57,rt646,rt22,rt30] [rt3,rt3,rt3,rt3,rt3,rt3,rt474,rt474,rt155,rt155,rt111,rt328,rt328,rt328,rt111,rt328,rt328,rt328,rt111,rt328,rt0,rt477,rt477,rt22,rt30],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt4,rt1,rt6,rt4,rt0,rt1,rt2,rt20,rt0,rt1,rt279,rt0,rt409,rt1,rt4,rt1,rt327,rt345,rt707,rt280,rt56,rt57,rt66,rt22,rt30] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt155,rt155,rt111,rt24,rt24,rt24,rt111,rt24,rt24,rt24,rt111,rt24,rt0,rt54,rt54,rt22,rt30],
quote90 12055 87873830457 4963398278 145085694 1825924 0 0 [rt0,rt2,rt4,rt0,rt0,rt4,rt4,rt511,rt0,rt2,(105433916,2566400),rt2,(196809975,1311163),rt1,(184509373,1413041),rt2,(149746730,1765930),rt4,rt1,(54381674,5104927),rt700,rt701,rt763,rt407,rt408] [rt82,rt82,rt82,rt82,rt82,rt82,rt881,rt881,rt882,rt882,rt709,rt329,rt329,rt329,rt709,rt329,rt329,rt329,rt709,rt329,rt0,rt702,rt702,rt407,rt408],
quote90 0 133727702391 0 202924386 1260521 0 0 [rt1,rt2,rt4,rt2,rt2,rt0,rt2,rt0,rt6,rt0,rt0,rt0,rt1,rt0,rt2,rt0,rt0,rt1,rt0,(103520073,2614177),rt577,rt578,rt676,rt373,rt374] [rt121,rt121,rt121,rt121,rt1,rt0,rt883,rt883,rt0,rt0,(192122401,1349987),rt330,rt330,rt330,rt1,rt330,rt330,rt330,rt0,rt330,rt2,rt704,rt704,rt373,rt374],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt2,rt0,rt6,rt1,rt0,rt4,rt0,rt20,rt2,rt0,rt279,rt1,rt879,rt1,rt1,rt4,rt327,rt4,rt0,rt280,rt426,rt427,rt66,rt22,rt308] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt884,rt884,rt382,rt24,rt24,rt24,rt382,rt24,rt24,rt24,rt382,rt24,rt1,rt54,rt54,rt22,rt308],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt1,rt0,rt6,rt1,rt0,rt32,rt1,rt20,rt0,rt4,rt279,rt2,rt409,rt0,rt0,rt1,rt327,rt345,rt0,rt280,rt56,rt57,rt66,rt22,rt30] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt155,rt155,rt111,rt24,rt24,rt24,rt111,rt24,rt24,rt24,rt111,rt24,rt258,rt54,rt54,rt22,rt30],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt9,rt9,rt9,rt4,rt14,rt9,rt0,rt20,rt0,rt0,rt279,rt0,rt4,rt0,rt1,rt2,rt327,rt345,rt0,rt280,rt56,rt57,rt4,rt22,rt30] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt155,rt155,rt111,rt24,rt24,rt24,rt111,rt24,rt24,rt24,rt111,rt24,rt258,rt54,rt54,rt22,rt30]]
private theorem success : checkAll pk1_30_14_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_14_12_0 lg mn ≤ 83356450589876917 := by decide +kernel
theorem cert : Cert pk1_30_14_12_0 vx1 83356450589876917 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_14_12_0 83356450589876917 ≤ 86329270760342253 := by decide +kernel
end pk1_30_14_12_0_v

namespace pk1_30_14_4_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx44,
vx0,
![343694398040,5864509915,4780316490,0],
![40037912714,171270301257,0,0],
vx0,
![0,0,0,2144465582],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2972789796279,665134716908,50524254415,0],
![17256144161000,0,80217774118,0],
vx0,
![18790716631905,592150649232,221219,0],
![24410036969096,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx22
  | some i => match i.val with
    | 1 => ![635935335965,51513251478,12004901819,249721277]
    | 3 => ![585363808968,51513468655,11046669250,249721454]
    | 4 => ![585363808968,51513468655,11046669250,249721454]
    | 5 => ![1240277826966,87647904617,15551151904,488400998]
    | 7 => vx22
    | 9 => vx22
    | 10 => vx22
    | 12 => ![1032521344332,87647907507,15947329049,488400998]
    | 13 => vx22
    | 15 => ![1624141257967,87830933696,15815019419,483334563]
    | 16 => ![2162855533966,190425717753,31582782944,407317958]
    | 17 => ![1211761180967,87647904617,15551151904,488400998]
    | 18 => vx22
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt1,rt6,rt4,rt0,rt1,rt1,rt256,rt0,rt2,(97955498,2775485),rt0,(182850260,1426782),rt2,rt0,rt4,(139125208,1915682),(153956779,1717852),(190091863,1366805),(50524384,5503688),rt357,rt358,rt730,rt216,rt210] [rt7,rt7,rt7,rt7,rt7,rt7,rt165,rt165,(114965703,2339133),(114965703,2339133),(101048803,2685815),rt593,rt593,rt593,(101048803,2685815),rt593,rt593,rt593,(101048803,2685815),rt593,rt359,rt216,rt216,rt216,rt210],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt263,rt537,rt0,rt2,rt124,rt182,rt125,rt0,rt1,(93066557,2926420),rt1,rt1,rt1,(162866495,1616107),rt0,(132181495,2020246),(148094119,1784802),rt1,(48002720,5798883),rt166,rt167,rt399,rt68,rt103] [rt7,rt7,rt7,rt7,rt7,rt7,rt165,rt165,rt885,rt885,rt710,rt331,rt331,rt331,rt710,rt331,rt331,rt331,rt710,rt331,rt4,rt68,rt68,rt68,rt103],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt2,rt6,rt1,rt2,rt124,rt0,rt125,rt1,rt2,(93066557,2926420),rt1,rt0,rt2,rt1,rt0,(132181495,2020246),rt1,(180604414,1445383),(48002720,5798883),rt166,rt167,rt399,rt68,rt103] [rt7,rt7,rt7,rt7,rt7,rt7,rt165,rt165,rt885,rt885,rt710,rt331,rt331,rt331,rt710,rt331,rt331,rt331,rt710,rt331,rt235,rt68,rt68,rt68,rt103],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt0,rt1,rt0,rt0,rt2,rt32,rt1,rt20,rt0,rt1,rt516,rt0,rt886,rt0,rt1,rt0,rt711,(188269182,1381901),(201301609,1273962),rt517,rt627,rt628,rt0,rt28,rt351] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt291,rt291,rt186,rt332,rt332,rt332,rt186,rt332,rt332,rt332,rt186,rt332,rt1,rt28,rt28,rt28,rt351],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt0,rt2,rt1,rt0,rt4,rt32,rt2,rt20,rt0,rt4,rt516,rt2,rt886,rt0,rt0,rt1,rt711,rt887,rt1,rt517,rt90,rt91,rt217,rt28,rt35] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt291,rt291,rt186,rt75,rt75,rt75,rt186,rt75,rt75,rt75,rt186,rt75,rt112,rt28,rt28,rt28,rt35],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt1,rt0,rt6,rt0,rt4,rt0,rt0,rt20,rt0,rt2,rt516,rt0,rt886,rt4,rt0,rt4,rt1,rt1,rt0,rt517,rt90,rt91,rt217,rt28,rt35] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt291,rt291,rt186,rt75,rt75,rt75,rt186,rt75,rt75,rt75,rt186,rt75,rt112,rt28,rt28,rt28,rt35],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt4,rt2,rt4,rt0,rt1,rt32,rt2,rt20,rt1,rt4,rt516,rt0,rt0,rt2,rt0,rt1,rt711,rt1,rt0,rt517,rt90,rt91,rt217,rt28,rt35] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt291,rt291,rt186,rt75,rt75,rt75,rt186,rt75,rt75,rt75,rt186,rt75,rt112,rt28,rt28,rt28,rt35],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt1,rt1,rt33,rt0,rt2,(180510702,1446159),rt4,rt257,rt0,rt2,(105753262,2558786),rt0,rt0,rt2,(185068228,1408412),rt2,(150200293,1760750),rt1,rt0,(54546389,5088804),rt90,rt91,(171539762,1520460),rt28,rt35] [rt3,rt3,rt3,rt3,rt3,rt3,rt474,rt474,(124117570,2162453),(124117570,2162453),(109092813,2479161),rt75,rt75,rt75,(109092813,2479161),rt75,rt75,rt75,(109092813,2479161),rt75,rt4,rt629,rt629,rt28,rt35],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt2,rt0,rt0,rt0,rt0,rt14,rt10,rt20,rt4,rt4,rt516,rt4,rt886,rt1,rt10,rt0,rt14,rt887,rt0,rt517,rt90,rt91,rt217,rt28,rt35] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt291,rt9,rt186,rt75,rt75,rt75,rt136,rt75,rt75,rt75,rt186,rt75,rt112,rt28,rt28,rt28,rt35],
quote90 12055 87830146096 4965497717 145091848 1825832 0 0 [rt2,rt0,rt0,rt2,rt2,rt1,rt1,(108321996,2497540),rt1,rt2,(105078211,2574882),rt0,rt0,rt2,(183886889,1418197),rt2,rt4,rt0,rt0,(54198205,5122886),(51347044,5414802),(89664545,3044249),(171389921,1521701),rt404,rt688] [rt249,rt249,rt249,rt249,rt249,rt249,(83236884,3289814),(83236884,3289814),(123325295,2177664),(123325295,2177664),(108396445,2495764),rt594,rt594,rt594,(108396445,2495764),rt594,rt594,rt594,(108396445,2495764),rt594,(163869952,1604648),rt404,rt404,rt404,rt688],
quote90 0 190424936934 0 250671290 990891 0 0 [rt1,rt1,rt9,rt1,rt0,rt0,rt4,rt0,rt2,rt0,rt4,rt0,rt4,rt2,rt1,rt0,rt2,rt1,rt1,(95692319,2841090),rt631,rt632,(189246958,1373803),rt633,rt634] [rt145,rt145,rt145,rt145,rt145,rt1,(166225113,1577753),(166225113,1577753),rt0,rt1,rt0,rt595,rt595,rt595,rt4,rt595,rt595,rt595,rt0,rt595,rt0,rt635,rt635,rt633,rt634],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt0,rt2,rt6,rt2,rt0,rt1,rt0,rt20,rt0,rt4,rt516,rt0,rt1,rt2,(181530929,1437709),rt1,rt711,rt1,rt0,rt517,rt636,rt637,rt217,rt28,rt352] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt291,rt291,rt186,rt332,rt332,rt332,rt186,rt332,rt332,rt332,rt186,rt332,rt792,rt28,rt28,rt28,rt352],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt1,rt1,rt33,rt2,rt0,rt4,rt0,rt20,rt1,rt4,rt516,rt1,rt0,rt4,rt1,rt0,rt711,rt887,rt1,rt517,rt90,rt91,rt217,rt28,rt35] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt291,rt291,rt186,rt75,rt75,rt75,rt186,rt75,rt75,rt75,rt186,rt75,rt112,rt28,rt28,rt28,rt35],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt1,rt136,rt4,rt0,rt10,rt4,rt1,rt20,rt0,rt4,rt516,rt4,rt9,rt0,(181530929,1437709),rt0,rt711,rt887,(201301609,1273962),rt517,rt90,rt91,rt1,rt28,rt35] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt291,rt291,rt186,rt75,rt75,rt75,rt186,rt75,rt75,rt75,rt186,rt75,rt112,rt28,rt28,rt28,rt35]]
private theorem success : checkAll pk1_30_14_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_14_4_0 lg mn ≤ 85566243139597825 := by decide +kernel
theorem cert : Cert pk1_30_14_4_0 vx1 85566243139597825 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_14_4_0 85566243139597825 ≤ 88539063310063161 := by decide +kernel
end pk1_30_14_4_0_v

namespace pk1_30_14_8_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx69,
vx0,
![247215720079,0,8297560224,0],
![0,97126754241,0,0],
vx0,
![0,0,0,1556500787],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2987500060239,473339837788,61412513458,0],
![16907999857001,270653930373,57306090009,648548837],
vx61,
vx45,
vx12] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx2
  | some i => match i.val with
    | 1 => vx11
    | 3 => ![585363812853,51513487353,11046669256,249721277]
    | 4 => ![585363812853,51513487353,11046669256,249721277]
    | 5 => vx36
    | 7 => vx2
    | 9 => vx2
    | 10 => vx2
    | 12 => vx56
    | 13 => vx2
    | 15 => ![1624163858967,87874613324,15814348403,482124979]
    | 16 => vx68
    | 17 => vx37
    | 18 => vx2
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt2,(306786480,793718),rt2,rt2,rt226,rt1,rt256,rt0,rt2,(115900619,2320218),rt0,rt4,rt1,(202826102,1261335),rt1,(164612481,1596168),(138294774,1928188),rt2,(59780289,4632243),rt284,rt285,rt362,rt168,rt169] [rt7,rt7,rt7,rt7,rt7,rt7,rt712,rt712,(107587547,2515051),(107587547,2515051),rt713,rt333,rt333,rt333,rt713,rt333,rt333,rt333,rt713,rt333,rt1,rt363,rt363,rt168,rt169],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt2,rt2,rt1,rt0,rt124,rt182,rt125,rt0,rt0,rt888,rt2,rt0,rt0,rt889,rt1,rt890,rt4,rt0,rt891,rt138,rt139,rt170,rt78,rt79] [rt7,rt7,rt7,rt7,rt7,rt7,rt383,rt383,rt892,rt892,rt384,rt100,rt100,rt100,rt384,rt100,rt100,rt100,rt384,rt100,rt698,rt171,rt171,rt78,rt79],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt2,rt0,rt0,rt4,rt4,rt1,rt125,rt1,(247253307,1010193),rt888,rt4,rt0,rt4,rt889,rt0,rt890,(132432114,2016472),rt0,rt891,rt138,rt139,rt170,rt78,rt79] [rt7,rt7,rt7,rt7,rt7,rt7,rt383,rt383,rt892,rt892,rt384,rt100,rt100,rt100,rt384,rt100,rt100,rt100,rt384,rt100,rt1,rt171,rt171,rt78,rt79],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt4,rt0,rt0,rt0,rt1,rt32,rt0,rt20,rt0,rt0,rt518,rt2,rt1,rt1,rt0,rt0,rt0,rt0,(236125804,1073030),rt519,rt422,rt423,rt66,rt22,rt307] [rt3,rt3,rt3,rt3,rt3,rt3,rt385,rt385,(134281160,1988628),(134281160,1988628),(102725921,2637198),rt51,rt51,rt51,(102725921,2637198),rt51,rt51,rt51,(102725921,2637198),rt51,(196454382,1314108),rt54,rt54,rt22,rt307],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt1,rt2,rt1,rt2,rt1,rt32,rt4,rt20,rt1,rt0,rt518,rt0,rt1,rt1,rt1,rt1,(172816716,1509884),rt766,(236125804,1073030),rt519,rt56,rt57,rt66,rt22,rt30] [rt3,rt3,rt3,rt3,rt3,rt3,rt101,rt101,rt346,rt346,rt208,rt51,rt51,rt51,rt208,rt51,rt51,rt51,rt208,rt51,rt258,rt54,rt54,rt22,rt30],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt1,rt1,rt6,rt2,rt1,rt32,rt0,rt20,rt2,rt6,rt518,rt0,rt0,rt0,rt2,rt4,rt0,rt766,rt2,rt519,rt56,rt57,rt66,rt22,rt30] [rt3,rt3,rt3,rt3,rt3,rt3,rt101,rt101,rt346,rt346,rt208,rt51,rt51,rt51,rt208,rt51,rt51,rt51,rt208,rt51,rt1,rt54,rt54,rt22,rt30],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt0,rt0,rt0,rt1,rt2,rt0,rt2,rt20,rt2,rt2,rt518,rt0,rt1,rt2,(212934891,1203991),rt2,rt0,rt766,rt0,rt519,rt56,rt57,rt66,rt22,rt30] [rt3,rt3,rt3,rt3,rt3,rt3,rt101,rt101,rt346,rt346,rt208,rt51,rt51,rt51,rt208,rt51,rt51,rt51,rt208,rt51,rt0,rt54,rt54,rt22,rt30],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt0,rt1,rt6,rt0,rt1,rt0,rt0,rt257,rt0,rt2,(123698383,2170501),rt0,rt2,rt6,(216472189,1184016),rt0,(175687567,1486106),rt4,rt0,(63802293,4331955),rt56,rt57,rt646,rt22,rt30] [rt3,rt3,rt3,rt3,rt3,rt3,rt101,rt101,rt346,rt346,rt208,rt596,rt596,rt596,rt208,rt596,rt596,rt596,rt208,rt596,rt0,rt477,rt477,rt22,rt30],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt2,rt1,rt2,rt2,rt2,rt0,rt9,rt20,rt1,rt14,rt518,rt9,rt1,rt9,rt10,rt2,rt4,rt766,rt0,rt519,rt56,rt57,rt66,rt22,rt30] [rt3,rt3,rt3,rt3,rt3,rt3,rt101,rt101,rt9,rt346,rt208,rt51,rt51,rt51,rt208,rt51,rt51,rt51,rt208,rt51,rt258,rt54,rt54,rt22,rt30],
quote90 12055 87873830457 4963398278 145085694 1825924 0 0 [rt0,rt2,rt2,rt0,rt0,rt0,rt2,rt511,rt0,rt2,(123019910,2183528),rt0,rt2,rt2,rt2,rt4,rt4,rt1,rt0,(63452344,4356591),rt700,rt701,rt763,rt407,rt408] [rt82,rt82,rt82,rt82,rt82,rt82,rt893,rt893,(144382618,1836512),(144382618,1836512),(126904704,2108940),rt334,rt334,rt334,(126904704,2108940),rt334,rt334,rt334,(126904704,2108940),rt334,rt0,rt702,rt702,rt407,rt408],
quote90 0 122903019346 0 250671290 990891 0 0 [rt4,rt0,rt33,rt2,rt0,rt2,rt1,(236211865,1072544),rt0,rt2,rt2,rt6,rt0,rt2,rt6,rt0,rt0,rt0,rt2,(112590743,2395759),rt577,rt578,rt676,rt373,rt374] [rt121,rt121,rt121,rt121,rt121,rt121,(137923824,1933774),(137923824,1933774),rt0,rt0,(154980242,1706165),rt597,rt597,rt597,(154980242,1706165),rt597,rt597,rt597,(154980242,1706165),rt597,rt0,rt704,rt704,rt373,rt374],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt0,rt2,rt0,rt1,rt4,rt32,rt0,rt20,rt0,rt1,rt518,rt1,rt0,rt1,rt1,rt6,(172816716,1509884),rt1,rt0,rt519,rt426,rt427,rt66,rt22,rt308] [rt3,rt3,rt3,rt3,rt3,rt3,rt385,rt385,(131709324,2027357),(131709324,2027357),(100758451,2694232),rt51,rt51,rt51,(100758451,2694232),rt51,rt51,rt51,(100758451,2694232),rt51,(195202889,1324473),rt54,rt54,rt22,rt308],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt1,rt0,rt6,rt0,rt2,rt0,rt2,rt20,rt2,rt2,rt518,rt1,rt0,rt0,(212934891,1203991),rt0,rt0,rt766,rt1,rt519,rt56,rt57,rt66,rt22,rt30] [rt3,rt3,rt3,rt3,rt3,rt3,rt101,rt101,rt346,rt346,rt208,rt51,rt51,rt51,rt208,rt51,rt51,rt51,rt208,rt51,rt258,rt54,rt54,rt22,rt30],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt1,rt14,rt14,rt1,rt14,rt1,rt2,rt20,rt0,rt2,rt518,rt2,rt136,rt0,rt0,rt0,(172816716,1509884),rt4,rt0,rt519,rt56,rt57,rt66,rt22,rt30] [rt3,rt3,rt3,rt3,rt3,rt3,rt101,rt101,rt346,rt346,rt208,rt51,rt51,rt51,rt208,rt51,rt51,rt51,rt208,rt51,rt1,rt54,rt54,rt22,rt30]]
private theorem success : checkAll pk1_30_14_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_14_8_0 lg mn ≤ 83879260151370294 := by decide +kernel
theorem cert : Cert pk1_30_14_8_0 vx1 83879260151370294 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_14_8_0 83879260151370294 ≤ 86852080321835630 := by decide +kernel
end pk1_30_14_8_0_v

namespace pk1_30_18_0_0_v
private def lg : Ledger := ⟨vx1,vx58,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx5,
vx0,
![593634925472,0,10558173849,0],
![418457047558,147115405142,0,0],
vx0,
vx51,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2355132335189,643006053091,33985657376,1505981478],
![17780971077000,0,58751173286,0],
![15955587327360,0,0,0],
![0,390113521440,25707297080,0],
![24732343923640,220890702874,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx23
  | some i => match i.val with
    | 1 => ![635935335966,51513251478,12004901644,249721277]
    | 3 => ![585363824751,51513481147,11046669345,249721296]
    | 4 => ![585363824751,51513481147,11046669345,249721296]
    | 5 => ![1240277826966,87647904617,15551151650,488400654]
    | 7 => vx23
    | 9 => vx23
    | 10 => vx23
    | 12 => ![1032521267966,87647904617,15947329026,488400276]
    | 13 => vx23
    | 15 => ![1624188762966,87922767179,15813609272,480792844]
    | 16 => ![2271035278582,121684695154,29681063596,255415904]
    | 17 => ![1211761180966,87647904617,15551151650,488400654]
    | 18 => vx23
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt1,rt6,rt0,rt4,rt1,rt0,rt256,rt33,rt1,rt767,rt2,rt1,rt6,rt0,rt0,(180993739,1442159),rt0,rt0,rt768,rt390,rt560,(133311334,2003232),rt215,rt188] [rt7,rt7,rt7,rt7,rt7,rt7,rt212,rt212,rt714,rt714,rt292,rt122,rt122,rt122,rt292,rt122,rt122,rt122,rt292,rt122,rt391,rt805,rt805,rt215,rt188],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt263,rt537,rt2,rt349,rt1,rt182,rt125,rt2,rt2,rt410,rt0,rt1,rt6,rt2,rt0,rt1,rt0,rt1,rt411,rt189,rt309,rt806,rt106,rt87] [rt7,rt7,rt7,rt7,rt7,rt7,rt105,rt105,rt386,rt386,rt143,rt13,rt13,rt13,rt143,rt13,rt13,rt13,rt143,rt13,rt190,rt478,rt478,rt106,rt87],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt0,rt2,rt0,rt2,rt1,rt0,rt125,rt6,rt2,rt410,rt2,rt1,rt6,rt0,rt0,rt1,rt1,rt0,rt411,rt189,rt309,rt806,rt106,rt87] [rt7,rt7,rt7,rt7,rt7,rt7,rt105,rt105,rt386,rt386,rt143,rt13,rt13,rt13,rt143,rt13,rt13,rt13,rt143,rt13,rt190,rt478,rt478,rt106,rt87],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt0,rt0,rt1,rt1,rt0,rt32,(219030256,1169570),rt20,rt0,rt0,rt224,rt0,rt0,rt2,rt0,rt1,rt393,rt1,rt2,rt180,rt561,rt807,rt126,rt397,rt354] [rt3,rt3,rt3,rt3,rt3,rt3,rt213,rt213,rt88,rt88,rt4,rt39,rt39,rt39,rt520,rt39,rt39,rt39,rt520,rt39,rt562,rt10,rt10,rt397,rt354],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt1,rt1,rt4,rt0,rt0,rt32,rt0,rt20,rt2,rt0,rt224,rt6,rt1,rt0,rt4,rt0,rt393,rt0,rt0,rt180,rt73,rt151,rt126,rt27,rt36] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt88,rt88,rt67,rt17,rt17,rt17,rt67,rt17,rt17,rt17,rt67,rt17,rt74,rt10,rt10,rt27,rt36],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt0,rt1,rt0,rt0,rt0,rt0,rt4,rt20,rt0,rt6,rt224,rt6,rt0,rt6,rt2,rt2,rt393,rt1,rt1,rt180,rt73,rt151,rt126,rt27,rt36] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt88,rt88,rt67,rt17,rt17,rt17,rt67,rt17,rt17,rt17,rt67,rt17,rt74,rt10,rt10,rt27,rt36],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt0,rt2,rt2,rt2,rt0,rt0,rt0,rt20,rt6,rt1,rt224,rt2,rt0,rt6,rt0,rt2,rt393,rt0,rt0,rt180,rt73,rt151,rt126,rt27,rt36] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt88,rt88,rt67,rt17,rt17,rt17,rt67,rt17,rt17,rt17,rt67,rt17,rt74,rt10,rt10,rt27,rt36],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt4,rt1,rt10,rt2,rt0,rt9,rt0,rt257,rt4,rt1,rt4,rt1,rt4,rt1,rt1,rt2,rt4,rt9,rt4,(69751277,3947332),rt73,rt151,(135042208,1977167),rt27,rt36] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt769,rt769,rt10,rt17,rt17,rt17,rt67,rt17,rt17,rt17,rt9,rt17,rt74,rt808,rt808,rt27,rt36],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt1,rt1,rt6,rt0,rt4,rt1,rt1,rt20,rt6,rt2,rt4,rt6,rt0,rt6,rt1,rt1,rt0,rt0,rt0,rt180,rt73,rt151,rt126,rt27,rt36] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt88,rt88,rt67,rt17,rt17,rt17,rt67,rt17,rt17,rt17,rt67,rt17,rt74,rt10,rt10,rt27,rt36],
quote90 12055 87921978776 4961084304 145078911 1826026 0 0 [rt0,rt0,rt4,rt0,rt2,(181765553,1435766),rt2,(108312338,2497770),rt1,rt2,rt4,rt2,rt0,rt0,rt2,rt0,rt0,rt0,rt4,(69399382,3969235),(52836025,5256219),(92363167,2950782),(134890770,1979448),(115390895,2330005),(129519341,2060335)] [rt715,rt715,rt715,rt715,rt715,rt715,(83229427,3290118),(83229427,3290118),(157914799,1672653),(157914799,1672653),(138798763,1920598),rt598,rt598,rt598,(138798763,1920598),rt598,rt598,rt598,(138798763,1920598),rt598,(139072357,1916478),(94907185,2863850),(94907185,2863850),(115390895,2330005),(129519341,2060335)],
quote90 1413 121683910002 4958077 250671290 990891 0 0 [rt4,rt0,rt4,rt1,rt1,rt4,rt2,rt2,rt2,rt0,rt4,rt0,rt0,rt2,rt2,rt4,rt0,rt1,rt0,(105892682,2555462),rt564,rt809,(150595701,1756235),rt810,rt811] [rt128,rt128,rt128,rt128,rt0,rt0,rt716,rt716,rt2,rt0,rt0,rt209,rt209,rt209,rt0,rt209,rt209,rt209,rt894,rt209,rt565,rt812,rt812,rt810,rt811],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt0,rt0,rt2,rt0,rt1,rt0,rt0,rt20,rt6,rt2,rt224,rt2,rt0,rt2,rt0,rt1,rt0,rt1,rt0,rt180,rt566,rt813,rt126,rt398,rt355] [rt3,rt3,rt3,rt3,rt3,rt3,rt214,rt214,rt88,rt88,rt454,rt39,rt39,rt39,rt454,rt39,rt39,rt39,rt454,rt39,rt567,rt10,rt10,rt398,rt355],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt2,rt2,rt2,rt0,rt0,rt0,rt20,rt2,rt1,rt224,rt6,rt0,rt6,rt2,rt0,rt4,rt2,rt0,rt180,rt73,rt151,rt126,rt27,rt36] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt88,rt88,rt67,rt17,rt17,rt17,rt67,rt17,rt17,rt17,rt67,rt17,rt74,rt10,rt10,rt27,rt36],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt4,rt9,rt9,rt2,rt9,rt4,rt2,rt10,rt0,rt0,rt9,rt0,rt4,rt0,rt0,rt4,rt0,rt1,rt0,rt180,rt73,rt151,rt126,rt27,rt36] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt88,rt88,rt67,rt17,rt17,rt17,rt67,rt17,rt17,rt17,rt9,rt17,rt74,rt10,rt10,rt27,rt36]]
private theorem success : checkAll pk1_30_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_18_0_0 lg mn ≤ 86960340163502431 := by decide +kernel
theorem cert : Cert pk1_30_18_0_0 vx1 86960340163502431 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_18_0_0 86960340163502431 ≤ 89933160333967767 := by decide +kernel
end pk1_30_18_0_0_v

namespace pk1_30_18_16_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx5,
vx0,
![1012091973029,0,10558173849,0],
![0,147115405142,0,0],
vx0,
vx51,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2355132335189,606854174377,29726857113,2099019139],
![19090484699017,0,47161339376,0],
vx0,
![12573960804294,647156103028,33814269229,0],
![24615451164690,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx24
  | some i => match i.val with
    | 1 => ![635935335965,51513251478,12004901708,249721277]
    | 3 => vx46
    | 4 => vx46
    | 5 => ![1240277826966,87647904617,15551151714,488400276]
    | 7 => vx24
    | 9 => vx24
    | 10 => vx24
    | 12 => ![1032521301950,87647904617,15947329420,488400276]
    | 13 => vx24
    | 15 => ![1624215850967,87975298412,15812802325,479337854]
    | 16 => ![2271035285950,183754112129,29681063409,300253567]
    | 17 => ![1211761180967,87647904617,15551151714,488400276]
    | 18 => vx24
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt4,(306786480,793718),rt0,rt0,rt226,rt2,rt256,rt6,rt1,rt767,rt6,rt1,rt6,rt2,rt4,rt1,rt0,rt2,rt768,rt390,rt814,(115362711,2330546),rt241,rt242] [rt7,rt7,rt7,rt7,rt7,rt7,rt212,rt212,rt714,rt714,rt292,rt122,rt122,rt122,rt292,rt122,rt122,rt122,rt292,rt122,rt391,rt651,rt651,rt241,rt242],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt263,rt6,rt0,rt349,rt124,rt182,rt125,rt6,rt2,rt410,rt2,rt0,rt2,rt2,rt1,rt0,rt0,rt0,rt411,rt189,rt10,rt652,rt115,rt116] [rt7,rt7,rt7,rt7,rt7,rt7,rt105,rt105,rt386,rt386,rt143,rt13,rt13,rt13,rt143,rt13,rt13,rt13,rt143,rt13,rt190,rt365,rt365,rt115,rt116],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt1,rt2,rt0,rt0,rt124,rt1,rt125,rt6,rt2,rt410,rt2,rt0,rt6,rt2,rt0,rt0,rt2,rt0,rt411,rt189,rt10,rt652,rt115,rt116] [rt7,rt7,rt7,rt7,rt7,rt7,rt105,rt105,rt386,rt386,rt143,rt13,rt13,rt13,rt143,rt13,rt13,rt13,rt143,rt13,rt190,rt365,rt365,rt115,rt116],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt0,rt0,rt2,rt0,rt0,rt32,rt0,rt20,rt0,rt0,rt4,rt2,(248660182,1002248),rt2,rt2,rt4,rt393,rt0,rt6,rt180,rt561,(96095435,2829405),rt174,rt366,rt367] [rt3,rt3,rt3,rt3,rt3,rt3,rt213,rt213,rt88,rt88,rt520,rt39,rt39,rt39,rt520,rt39,rt39,rt39,rt520,rt39,rt562,rt80,rt80,rt366,rt367],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt0,rt2,rt2,rt0,rt0,rt32,rt4,rt20,rt2,rt2,rt224,rt1,rt1,rt0,rt1,rt0,rt393,rt1,rt0,rt180,rt73,rt201,rt174,rt23,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt88,rt4,rt67,rt17,rt17,rt17,rt67,rt17,rt17,rt17,rt67,rt17,rt74,rt80,rt80,rt23,rt38],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt2,rt0,rt2,rt1,rt0,rt32,rt1,rt20,rt0,rt6,rt224,rt6,rt0,rt2,rt0,rt4,rt0,rt0,rt0,rt180,rt73,rt201,rt174,rt23,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt88,rt88,rt67,rt17,rt17,rt17,rt67,rt17,rt17,rt17,rt67,rt17,rt74,rt80,rt80,rt23,rt38],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt0,rt0,rt2,rt2,rt0,rt1,rt1,rt20,rt6,rt1,rt224,rt6,rt4,rt6,rt0,rt1,rt0,rt1,rt2,rt180,rt73,rt201,rt174,rt23,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt88,rt88,rt67,rt17,rt17,rt17,rt67,rt17,rt17,rt17,rt67,rt17,rt74,rt80,rt80,rt23,rt38],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt4,rt0,rt6,rt2,rt2,rt1,rt2,rt257,rt33,rt0,(135232126,1974308),rt2,rt1,rt6,rt2,rt2,rt1,rt2,rt0,(69751277,3947332),rt73,rt201,(117093585,2297313),rt23,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt769,rt769,rt67,rt17,rt17,rt17,rt67,rt17,rt17,rt17,rt67,rt17,rt74,rt653,rt653,rt23,rt38],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt2,rt4,rt1,rt0,rt0,rt4,rt136,rt20,rt1,rt1,rt224,rt14,rt1,rt10,rt10,rt1,rt9,rt0,rt1,rt180,rt73,rt201,rt174,rt23,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt4,rt14,rt9,rt17,rt17,rt17,rt67,rt17,rt17,rt17,rt10,rt17,rt74,rt80,rt80,rt23,rt38],
quote90 12055 87974514089 4958559494 145071511 1826138 0 0 [rt2,rt2,rt1,rt0,rt4,rt0,rt0,(108306813,2497902),rt1,rt0,(134545766,1984643),rt6,rt2,rt0,rt2,rt0,rt0,rt2,rt2,(69397259,3969367),(52836305,5256192),(97643573,2784527),(116941233,2300238),rt480,rt481] [rt175,rt175,rt175,rt175,rt175,rt175,rt895,rt895,(157909969,1672708),(157909969,1672708),(138794517,1920662),rt335,rt335,rt335,(138794517,1920662),rt335,rt335,rt335,(138794517,1920662),rt335,rt4,rt654,rt654,rt480,rt481],
quote90 0 183753331310 0 250671290 990891 0 0 [rt0,rt0,rt9,rt2,rt0,rt0,rt1,rt0,rt1,rt0,rt0,rt2,rt0,rt2,rt0,rt4,rt0,rt1,rt0,(105892682,2555462),rt564,(100251716,2708921),(132647078,2013235),rt655,rt656] [rt128,rt128,rt128,rt128,rt1,rt128,rt716,rt716,rt2,rt0,rt4,rt209,rt209,rt209,rt0,rt209,rt209,rt209,rt0,rt209,rt565,rt657,rt657,rt655,rt656],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt1,rt0,rt6,rt1,rt0,rt0,rt0,rt20,rt33,rt1,rt224,rt6,rt2,rt6,rt2,rt0,rt0,rt0,rt0,rt180,rt566,(95980449,2832738),rt174,rt368,rt369] [rt3,rt3,rt3,rt3,rt3,rt3,rt214,rt214,rt88,rt88,rt454,rt39,rt39,rt39,rt454,rt39,rt39,rt39,rt454,rt39,rt567,rt80,rt80,rt368,rt369],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt1,rt0,rt2,rt2,rt2,rt1,rt1,rt20,rt6,rt0,rt224,rt6,rt0,rt6,rt2,rt1,rt1,rt2,rt2,rt180,rt73,rt201,rt174,rt23,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt88,rt88,rt67,rt17,rt17,rt17,rt67,rt17,rt17,rt17,rt67,rt17,rt74,rt80,rt80,rt23,rt38],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt1,rt0,rt14,rt2,rt1,rt4,rt0,rt20,rt1,rt4,rt9,rt4,rt14,rt0,rt0,rt1,rt0,rt1,rt2,rt180,rt73,rt201,rt174,rt23,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt88,rt88,rt67,rt17,rt17,rt17,rt67,rt17,rt17,rt17,rt14,rt17,rt74,rt80,rt80,rt23,rt38]]
private theorem success : checkAll pk1_30_18_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_18_16_0 lg mn ≤ 85882542569282580 := by decide +kernel
theorem cert : Cert pk1_30_18_16_0 vx1 85882542569282580 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_18_16_0 85882542569282580 ≤ 88855362739747916 := by decide +kernel
end pk1_30_18_16_0_v

namespace pk1_30_18_2_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx6,
vx0,
![397648265283,0,11830899597,0],
![835391887503,0,0,0],
![0,132036614520,0,0],
vx52,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2355132335189,643006053091,32691342678,0],
![17780971077000,0,59997409353,1524630251],
vx0,
![15955587327360,600380077814,25755375712,0],
vx47] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![834875209748,77543387789,14326504533,532028552]
  | some i => match i.val with
    | 1 => ![635935335964,51513247379,12004901808,249721244]
    | 3 => ![585363824750,51513383228,11046669717,249721296]
    | 4 => ![585363824750,51513383228,11046669717,249721296]
    | 5 => ![888100506877,77543387789,14326504533,532028552]
    | 7 => vx38
    | 9 => vx38
    | 10 => vx38
    | 12 => vx38
    | 13 => ![760936716008,77543387789,14326504533,532028552]
    | 15 => ![1266859500668,78376007762,14956559741,513764537]
    | 16 => ![1776371819588,106278521525,25912336954,284580617]
    | 17 => ![940742580877,77543387789,14326504533,532028552]
    | 18 => vx38
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt0,rt6,rt388,rt265,rt266,rt507,rt508,rt6,rt2,rt767,rt6,rt1,rt6,rt2,rt0,(180993739,1442159),rt4,rt0,rt768,rt390,rt560,(133256885,2004052),rt215,rt188] [rt8,rt8,rt8,rt8,rt8,rt8,rt317,rt317,(149563667,1768020),rt1,rt292,rt122,rt122,rt122,rt292,rt122,rt122,rt122,rt292,rt122,rt391,rt831,rt831,rt215,rt188],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt2,rt2,rt134,rt135,rt131,rt289,rt278,rt6,rt1,rt410,rt6,rt0,rt6,rt4,rt2,rt0,rt0,rt2,rt411,rt189,rt309,rt832,rt106,rt87] [rt8,rt8,rt8,rt8,rt8,rt8,rt99,rt99,rt521,rt521,rt143,rt13,rt13,rt13,rt143,rt13,rt13,rt13,rt143,rt13,rt190,rt483,rt483,rt106,rt87],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt1,rt2,rt134,rt135,rt131,rt289,rt278,rt6,rt1,rt410,(324579782,731197),rt1,rt6,rt2,rt0,(174050027,1499669),rt0,rt1,rt411,rt189,rt309,rt832,rt106,rt87] [rt8,rt8,rt8,rt8,rt8,rt8,rt99,rt99,rt521,rt521,rt143,rt13,rt13,rt13,rt143,rt13,rt13,rt13,rt143,rt13,rt190,rt483,rt483,rt106,rt87],
quote90 12055 77542600340 5715895589 119208089 2256715 0 0 [rt0,rt0,rt1,rt4,rt2,rt268,rt109,rt46,rt2,rt0,rt387,rt0,rt4,rt2,rt4,rt2,rt599,rt0,rt2,rt255,rt820,(90535076,3014098),rt126,rt484,rt485] [rt5,rt5,rt5,rt5,rt5,rt5,rt318,rt318,rt261,rt4,rt717,rt31,rt31,rt31,rt717,rt31,rt31,rt31,rt717,rt31,rt821,rt10,rt10,rt484,rt485],
quote90 12055 77542600340 5920516119 96404311 2820451 0 0 [rt2,rt1,rt0,rt2,rt84,rt43,rt1,rt46,rt1,rt2,rt387,rt0,rt0,rt1,rt4,rt0,rt599,rt0,rt0,rt255,rt218,rt286,rt126,rt42,rt107] [rt5,rt5,rt5,rt5,rt5,rt5,rt49,rt49,rt1,rt1,rt160,rt52,rt52,rt52,rt160,rt52,rt52,rt52,rt160,rt52,rt219,rt10,rt10,rt42,rt107],
quote90 12055 77542600340 5686091317 96404311 2820451 0 0 [rt2,rt1,rt0,rt0,rt0,rt43,rt1,rt46,rt1,(297243181,827250),rt387,rt6,rt2,rt6,rt4,rt2,rt599,rt2,rt2,rt255,rt218,rt286,rt126,rt42,rt107] [rt5,rt5,rt5,rt5,rt5,rt5,rt49,rt49,rt261,rt261,rt160,rt52,rt52,rt52,rt160,rt52,rt52,rt52,rt160,rt52,rt219,rt10,rt10,rt42,rt107],
quote90 12055 77542600340 6025062481 96404311 2820451 0 0 [rt2,rt0,rt6,rt187,rt84,rt43,rt109,rt46,rt6,rt0,rt4,rt6,rt0,rt6,rt4,rt0,rt0,rt2,rt1,rt255,rt218,rt286,rt126,rt42,rt107] [rt5,rt5,rt5,rt5,rt5,rt5,rt49,rt49,rt1,rt1,rt160,rt52,rt52,rt52,rt160,rt52,rt52,rt52,rt160,rt52,rt219,rt10,rt10,rt42,rt107],
quote90 12055 77542600340 5545853952 96404311 2820451 0 0 [rt10,rt0,rt9,rt0,rt4,rt14,rt0,rt46,rt0,rt9,rt4,rt4,rt14,rt2,rt4,rt2,rt4,rt1,rt0,rt255,rt218,rt286,rt126,rt42,rt107] [rt5,rt5,rt5,rt5,rt5,rt5,rt49,rt49,rt1,rt4,rt9,rt52,rt52,rt52,rt14,rt52,rt52,rt52,rt14,rt52,rt219,rt10,rt10,rt42,rt107],
quote90 12055 77542600340 6087537359 102139133 2654208 0 0 [rt6,rt0,(304131313,803047),rt232,rt84,rt361,rt109,rt46,rt6,rt1,rt4,rt6,rt0,rt2,rt1,rt0,rt0,rt2,rt2,rt255,rt822,(90022319,3031858),rt126,rt486,rt487] [rt5,rt5,rt5,rt5,rt5,rt5,rt319,rt319,rt1,rt1,rt718,rt336,rt336,rt336,rt718,rt336,rt336,rt336,rt718,rt336,rt823,rt10,rt10,rt486,rt487],
quote90 12055 78375224337 5419894542 137216073 1944432 0 0 [rt2,rt0,rt0,rt0,rt0,rt1,rt0,(102442137,2645425),rt1,rt2,(136670679,1952645),rt6,rt2,rt2,rt2,rt0,rt1,rt1,rt0,(70493267,3906002),(52066877,5337026),(92062331,2961201),(135307075,1973179),rt833,rt834] [rt371,rt371,rt371,rt371,rt371,rt371,(78718641,3485297),(78718641,3485297),(160403896,1644229),rt1,(140986534,1887653),rt600,rt600,rt600,(140986534,1887653),rt600,rt600,rt600,(140986534,1887653),rt600,(137047845,1946965),rt835,rt835,rt833,rt834],
quote90 12055 106277732654 904814470 202924386 1260521 0 0 [rt0,rt1,rt0,rt4,rt0,rt0,rt2,rt0,rt2,rt2,rt1,rt1,rt0,rt0,rt0,rt0,rt4,rt0,rt2,(99324259,2735807),rt824,(94116816,2890044),(147714523,1789137),rt836,rt837] [rt191,rt191,rt191,rt191,rt191,rt191,rt896,rt896,rt0,rt4,rt1,rt337,rt337,rt337,rt1,rt337,rt337,rt337,rt0,rt337,(150873752,1753059),rt838,rt838,rt836,rt837],
quote90 12055 77542600340 5872977722 126274145 2121046 0 0 [rt0,rt1,rt6,rt2,rt84,rt343,rt109,rt46,rt2,rt4,rt387,rt2,rt0,rt2,rt2,rt0,rt4,rt1,rt0,rt255,rt826,(90747343,3006746),rt126,rt488,rt489] [rt5,rt5,rt5,rt5,rt5,rt5,rt320,rt320,rt1,rt4,rt719,rt31,rt31,rt31,rt719,rt31,rt31,rt31,rt719,rt31,rt827,rt10,rt10,rt488,rt489],
quote90 12055 77542600340 6087537359 96404311 2820451 0 0 [rt6,rt2,rt2,rt2,rt84,rt43,rt109,rt46,rt33,rt1,rt4,rt2,rt0,rt33,rt0,rt1,rt1,rt4,rt0,rt255,rt218,rt286,rt126,rt42,rt107] [rt5,rt5,rt5,rt5,rt5,rt5,rt49,rt49,rt4,rt1,rt160,rt52,rt52,rt52,rt160,rt52,rt52,rt52,rt160,rt52,rt219,rt10,rt10,rt42,rt107],
quote90 12055 77542600340 6087537359 112063768 2408324 0 0 [rt14,rt9,rt14,rt2,rt10,rt9,rt109,rt46,rt1,rt2,rt387,rt1,rt9,rt1,rt2,rt2,rt4,rt1,rt2,rt255,rt828,(90320458,3021532),rt126,rt490,rt491] [rt5,rt5,rt5,rt5,rt5,rt5,rt321,rt321,rt4,rt261,rt9,rt31,rt31,rt31,rt10,rt31,rt31,rt31,(128600596,2076378),rt31,rt830,rt10,rt10,rt490,rt491]]
private theorem success : checkAll pk1_30_18_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_18_2_0 lg mn ≤ 79696735488743532 := by decide +kernel
theorem cert : Cert pk1_30_18_2_0 vx1 79696735488743532 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_18_2_0 79696735488743532 ≤ 82559358451463964 := by decide +kernel
end pk1_30_18_2_0_v

namespace pk1_30_22_16_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx69,
vx0,
![451536798071,0,6425895071,0],
vx0,
![192880939502,188203442496,0,0],
![149057739869,0,0,1788677310],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2706014218878,345808149027,38119062581,0],
![19090484699017,236287566018,42901412686,1634647790],
![12573960804294,0,0,0],
![0,448189766995,33814269229,0],
vx63] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx25
  | some i => match i.val with
    | 1 => ![635935335962,51513251478,12004901708,249721277]
    | 3 => ![585363842947,51513399080,11046669530,249722045]
    | 4 => ![585363842947,51513399080,11046669530,249722045]
    | 5 => ![1240277826963,87647904617,15551151714,488400276]
    | 7 => vx25
    | 9 => vx25
    | 10 => vx25
    | 12 => ![1032521301948,87647904617,15947329420,488400276]
    | 13 => vx25
    | 15 => ![1624215865905,87975298412,15812802430,479337854]
    | 16 => ![2271035285948,183754112129,29681063409,300253567]
    | 17 => ![1211761180965,87647904617,15551151714,488400276]
    | 18 => vx25
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt0,rt6,rt0,(221830220,1153759),rt226,rt0,rt256,rt1,(236873389,1068809),(106351307,2544527),rt0,rt0,rt1,(186114806,1399744),rt2,rt1,rt0,rt2,(54854854,5058611),rt390,rt814,(115362711,2330546),rt241,rt242] [rt7,rt7,rt7,rt7,rt7,rt7,rt712,rt712,(124819466,2148976),(124819466,2148976),(109709724,2464452),rt601,rt601,rt601,(109709724,2464452),rt601,rt601,rt601,(109709724,2464452),rt601,rt391,rt651,rt651,rt241,rt242],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt2,rt6,rt1,rt349,rt124,rt182,rt125,rt0,(225984385,1130300),(101462367,2673826),rt2,rt0,rt0,(177559161,1470605),rt0,(144105978,1840678),rt0,rt1,(52333190,5308252),rt189,rt10,rt652,rt115,rt116] [rt7,rt7,rt7,rt7,rt7,rt7,rt383,rt383,rt897,rt897,rt720,rt99,rt99,rt99,rt720,rt99,rt99,rt99,rt720,rt99,rt190,rt365,rt365,rt115,rt116],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt1,rt6,rt0,rt0,rt124,rt1,rt125,rt6,rt2,(101462367,2673826),rt0,(189396416,1372565),rt1,(177559161,1470605),rt0,(144105978,1840678),(191217511,1357482),(196897271,1310440),(52333190,5308252),rt189,rt10,rt652,rt115,rt116] [rt7,rt7,rt7,rt7,rt7,rt7,rt383,rt383,rt897,rt897,rt720,rt99,rt99,rt99,rt720,rt99,rt99,rt99,rt720,rt99,rt190,rt365,rt365,rt115,rt116],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt0,rt2,rt0,rt1,rt0,rt32,rt4,rt20,rt0,rt1,rt522,rt2,rt2,rt1,rt0,rt1,rt523,rt0,(217594466,1177678),rt524,rt561,(96095435,2829405),rt174,rt366,rt367] [rt3,rt3,rt3,rt3,rt3,rt3,rt385,rt385,rt281,rt281,rt181,rt338,rt338,rt338,rt181,rt338,rt338,rt338,rt181,rt338,rt562,rt80,rt80,rt366,rt367],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt0,rt0,rt2,rt0,rt0,rt32,rt1,rt20,rt4,rt2,rt522,rt1,rt0,rt2,rt0,rt2,rt523,rt0,rt2,rt524,rt73,rt201,rt174,rt23,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt101,rt101,rt281,rt281,rt181,rt76,rt76,rt76,rt181,rt76,rt76,rt76,rt181,rt76,rt74,rt80,rt80,rt23,rt38],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt4,rt4,rt6,rt1,rt1,rt0,rt1,rt20,rt1,rt770,rt522,rt0,rt2,rt0,rt0,rt0,rt523,rt2,rt1,rt524,rt73,rt201,rt174,rt23,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt101,rt101,rt281,rt281,rt181,rt76,rt76,rt76,rt181,rt76,rt76,rt76,rt181,rt76,rt74,rt80,rt80,rt23,rt38],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt0,rt0,rt1,rt0,rt1,rt4,(219030256,1169570),rt20,rt2,rt770,rt522,rt1,rt0,rt0,rt771,rt2,rt523,rt0,rt4,rt524,rt73,rt201,rt174,rt23,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt101,rt101,rt281,rt281,rt181,rt76,rt76,rt76,rt181,rt76,rt76,rt76,rt181,rt76,rt74,rt80,rt80,rt23,rt38],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt4,rt1,rt10,rt0,rt2,rt4,rt2,rt257,rt0,rt14,rt14,rt2,rt9,rt1,rt9,rt2,rt4,rt10,rt14,(58876859,4703667),rt73,rt201,(117093585,2297313),rt23,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt101,rt101,(133971333,1993294),(133971333,1993294),rt14,rt76,rt76,rt76,(117753733,2284638),rt76,rt76,rt76,rt14,rt76,rt74,rt653,rt653,rt23,rt38],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt4,rt0,rt6,rt2,rt2,rt1,rt0,rt20,rt0,rt770,rt522,rt0,rt0,rt0,rt771,rt1,rt523,rt1,rt0,rt524,rt73,rt201,rt174,rt23,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt101,rt101,rt281,rt281,rt181,rt76,rt76,rt76,rt181,rt76,rt76,rt76,rt181,rt76,rt74,rt80,rt80,rt23,rt38],
quote90 12055 87974514089 4958559494 145071511 1826138 0 0 [rt2,rt2,rt1,rt1,rt0,rt1,rt1,(108306813,2497902),rt2,rt6,(113462711,2374969),rt2,rt4,rt2,(198559763,1296670),rt0,(161149945,1635709),rt0,rt1,(58522841,4731655),(52836305,5256192),(97643573,2784527),(116941233,2300238),rt480,rt481] [rt175,rt175,rt175,rt175,rt175,rt175,(83225198,3290290),(83225198,3290290),(133165785,2005424),(133165785,2005424),(117045698,2298233),rt602,rt602,rt602,(117045698,2298233),rt602,rt602,rt602,(117045698,2298233),rt602,(139073094,1916467),rt654,rt654,rt480,rt481],
quote90 0 183753331310 0 250671290 990891 0 0 [rt0,rt2,rt9,rt0,rt0,rt4,rt1,rt2,rt2,rt2,(184219143,1415445),rt2,rt6,rt2,rt0,rt2,rt0,rt0,rt2,(95018265,2860630),rt564,(100251716,2708921),(132647078,2013235),rt655,rt656] [rt128,rt0,rt128,rt0,rt1,rt128,(156216044,1692052),(156216044,1692052),rt1,rt4,rt1,rt603,rt603,rt603,(190036544,1367263),rt603,rt603,rt603,rt4,rt603,rt565,rt657,rt657,rt655,rt656],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt0,rt2,rt6,rt2,rt2,rt4,rt4,rt20,rt2,rt770,rt522,rt1,rt1,rt2,rt771,rt0,rt523,(211317671,1213124),rt0,rt524,rt566,(95980449,2832738),rt174,rt368,rt369] [rt3,rt3,rt3,rt3,rt3,rt3,rt385,rt385,rt281,rt281,rt181,rt338,rt338,rt338,rt181,rt338,rt338,rt338,rt181,rt338,rt567,rt80,rt80,rt368,rt369],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt4,rt6,rt1,rt2,rt1,rt1,rt20,rt1,rt770,rt522,rt2,rt1,rt0,rt771,rt0,rt523,rt1,rt2,rt524,rt73,rt201,rt174,rt23,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt101,rt101,rt281,rt281,rt181,rt76,rt76,rt76,rt181,rt76,rt76,rt76,rt181,rt76,rt74,rt80,rt80,rt23,rt38],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt4,rt4,rt10,rt4,rt1,rt4,rt0,rt20,rt0,rt0,rt522,rt0,rt10,rt0,rt771,rt1,rt523,rt2,rt2,rt524,rt73,rt201,rt174,rt23,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt101,rt101,rt281,rt281,rt181,rt76,rt76,rt76,rt181,rt76,rt76,rt76,rt181,rt76,rt74,rt80,rt80,rt23,rt38]]
private theorem success : checkAll pk1_30_22_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_22_16_0 lg mn ≤ 85323006280845035 := by decide +kernel
theorem cert : Cert pk1_30_22_16_0 vx1 85323006280845035 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_22_16_0 85323006280845035 ≤ 88295826451310371 := by decide +kernel
end pk1_30_22_16_0_v

namespace pk1_30_24_0_0_v
private def lg : Ledger := ⟨vx1,![588141858073,42300503528,3521843132,272713145],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,23967624814,0,263923013],
vx0,
![508590161004,119801322290,9450389899,0],
vx0,
vx0,
![0,0,0,1388343873],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2568153850957,422068447690,45901170698,0],
![17256144161001,272151105213,71110665450,856013672],
vx0,
![16624797967360,600498258351,1432298053,0],
![24732343923640,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx26
  | some i => match i.val with
    | 1 => ![635935335965,51513249772,12004901908,249721230]
    | 3 => ![585363821985,51513468655,11046669345,249721316]
    | 4 => ![585363821985,51513468655,11046669345,249721316]
    | 5 => ![1582229779038,95737736321,16617081510,456013817]
    | 7 => vx26
    | 9 => vx26
    | 10 => vx26
    | 12 => ![1338519965038,95737736321,17742281973,456013817]
    | 13 => vx26
    | 15 => ![1963380459038,95737736321,16617081510,456013817]
    | 16 => ![2624527525038,133524096434,35287846210,356969217]
    | 17 => ![1472091219038,95737736321,16617081510,456013817]
    | 18 => vx26
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt2,rt1,rt0,rt2,rt0,rt1,(106347514,2544617),rt6,rt1,rt683,rt2,rt0,rt6,rt4,rt1,(180993692,1442159),rt0,rt0,rt684,rt357,rt358,(160802839,1639673),rt215,rt188] [rt110,rt110,rt110,rt110,rt110,rt110,(69549827,3959871),(69549827,3959871),(128803681,2072479),(128803681,2072479),rt248,rt97,rt97,rt97,rt248,rt97,rt97,rt97,rt248,rt97,rt359,(113138546,2382698),(113138546,2382698),rt215,rt188],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt0,rt6,rt1,rt2,rt4,rt0,rt872,rt6,rt0,rt375,rt6,rt0,(324579705,731197),(214454449,1195410),rt1,rt0,rt4,rt0,rt376,rt166,rt167,(159717638,1652066),rt106,rt87] [rt110,rt110,rt110,rt110,rt110,rt110,rt898,rt898,rt899,rt899,rt117,rt13,rt13,rt13,rt117,rt13,rt13,rt13,rt117,rt13,rt235,rt900,rt900,rt106,rt87],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt33,rt2,rt6,rt0,rt1,rt4,rt0,rt872,rt6,rt1,rt375,rt2,rt0,rt2,rt0,rt1,rt1,rt0,rt2,rt376,rt166,rt167,(159717638,1652066),rt106,rt87] [rt110,rt110,rt110,rt110,rt110,rt110,rt898,rt898,rt899,rt899,rt117,rt13,rt13,rt13,rt117,rt13,rt13,rt13,rt117,rt13,rt235,rt900,rt900,rt106,rt87],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt0,rt0,rt0,rt2,rt2,rt513,rt0,rt260,rt2,rt1,rt4,rt0,rt0,rt0,rt0,rt1,rt721,rt0,rt6,rt455,(48030656,5795567),(88367410,3089176),rt456,(114732861,2344684),(128864072,2071320)] [rt19,rt19,rt19,rt19,rt19,rt19,rt901,rt901,(155428178,1701050),(155428178,1701050),(118796582,2264616),rt61,rt61,rt61,(118796582,2264616),rt61,rt61,rt61,(118796582,2264616),rt61,(153285967,1725513),rt133,rt133,(114732861,2344684),(128864072,2071320)],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt0,rt1,rt2,rt0,rt1,rt513,rt2,rt260,rt1,rt0,rt604,rt4,rt2,rt0,rt1,rt0,rt721,rt2,rt2,rt455,rt605,rt606,rt456,rt133,rt339] [rt19,rt19,rt19,rt19,rt19,rt19,rt340,rt340,rt347,rt347,rt223,rt61,rt61,rt61,rt223,rt61,rt61,rt61,rt223,rt61,rt722,rt133,rt133,rt133,rt339],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt0,rt0,rt2,rt2,rt1,rt513,rt0,rt260,rt6,rt0,rt604,rt2,rt0,rt6,rt2,rt1,rt721,rt0,rt2,rt455,rt605,rt606,rt456,rt133,rt339] [rt19,rt19,rt19,rt19,rt19,rt19,rt340,rt340,rt347,rt347,rt223,rt61,rt61,rt61,rt223,rt61,rt61,rt61,rt223,rt61,rt722,rt133,rt133,rt133,rt339],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt2,rt6,rt2,rt2,rt2,rt513,(234043354,1084790),rt260,rt6,rt6,rt604,rt6,rt2,rt6,rt2,rt0,rt721,rt2,rt0,rt455,rt605,rt606,rt456,rt133,rt339] [rt19,rt19,rt19,rt19,rt19,rt19,rt340,rt340,rt347,rt347,rt223,rt61,rt61,rt61,rt223,rt61,rt61,rt61,rt223,rt61,rt722,rt133,rt133,rt133,rt339],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt0,rt2,rt4,rt2,rt0,rt0,rt0,(121522427,2212279),rt33,rt0,(138738091,1921512),rt2,rt1,rt33,rt1,rt0,rt1,rt0,rt0,(71559616,3847791),rt605,rt606,(163311941,1611020),rt133,rt339] [rt19,rt19,rt19,rt19,rt19,rt19,rt340,rt340,rt347,rt347,rt223,rt607,rt607,rt607,rt223,rt607,rt607,rt607,rt223,rt607,rt722,(114903914,2340606),(114903914,2340606),rt133,rt339],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt2,rt1,rt1,rt2,rt1,rt10,rt260,rt9,rt10,rt604,rt4,rt0,rt9,rt10,rt0,rt9,rt0,rt0,rt455,rt605,rt606,rt456,rt133,rt339] [rt19,rt19,rt19,rt19,rt19,rt19,rt340,rt340,rt9,rt347,rt223,rt61,rt61,rt61,rt223,rt61,rt61,rt61,rt223,rt61,rt722,rt133,rt133,rt133,rt339],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt1,rt1,rt0,rt2,rt1,rt513,rt0,rt260,rt0,rt6,rt604,rt2,rt1,rt0,(232745245,1092121),rt0,rt721,rt0,rt4,rt455,(51960044,5348569),(89904308,3035945),rt456,(115148421,2334776),(129640346,2058513)] [rt19,rt19,rt19,rt19,rt19,rt19,rt901,rt901,(156092561,1693463),(156092561,1693463),(137197124,1944717),rt61,rt61,rt61,(137197124,1944717),rt61,rt61,rt61,(137197124,1944717),rt61,(165826293,1582307),rt133,rt133,(115148421,2334776),(129640346,2058513)],
quote90 0 133523302147 0 323741639 734142 0 0 [rt0,rt2,rt9,rt0,rt0,rt2,rt1,(241697525,1041567),rt1,rt1,rt0,rt2,rt1,rt2,rt0,rt4,rt0,rt0,rt4,(117732154,2285053),(58775993,4711641),(92570223,2943610),(183182342,1424032),(117835769,2283063),(130986878,2038236)] [rt772,rt0,rt772,rt772,rt772,rt772,(149120874,1773077),(149120874,1773077),rt2,rt2,rt1,rt608,rt608,rt608,(178018043,1466804),rt608,rt608,rt608,rt0,rt608,rt0,(128884443,2070929),(128884443,2070929),(117835769,2283063),(130986878,2038236)],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt0,rt1,rt0,rt2,rt2,rt1,rt0,rt260,rt2,rt0,rt604,rt6,rt0,rt6,rt4,rt1,rt1,rt0,rt0,rt455,(46895207,5941371),(87923303,3104558),rt456,(114404980,2352502),(128639757,2075626)] [rt19,rt19,rt19,rt19,rt19,rt19,(83641544,3273310),(83641544,3273310),(147240658,1794548),(147240658,1794548),(112538712,2397000),rt61,rt61,rt61,(112538712,2397000),rt61,rt61,rt61,(112538712,2397000),rt61,(149662274,1766894),rt133,rt133,(114404980,2352502),(128639757,2075626)],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt2,rt0,rt0,rt2,rt1,rt1,rt0,rt260,rt6,rt0,rt604,rt6,rt0,rt6,rt0,rt1,rt721,rt2,rt2,rt455,rt605,rt606,rt456,rt133,rt339] [rt19,rt19,rt19,rt19,rt19,rt19,rt340,rt340,rt347,rt347,rt223,rt61,rt61,rt61,rt223,rt61,rt61,rt61,rt223,rt61,rt722,rt133,rt133,rt133,rt339],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt4,rt9,rt4,rt0,rt14,rt14,rt2,rt14,rt0,rt4,rt4,rt0,rt9,rt1,rt4,rt2,rt4,rt2,rt0,rt455,rt605,rt606,rt456,rt133,rt339] [rt19,rt19,rt19,rt19,rt19,rt19,rt340,rt340,rt347,rt347,rt223,rt61,rt61,rt61,rt14,rt61,rt61,rt61,rt223,rt61,rt4,rt133,rt133,rt133,rt339]]
private theorem success : checkAll pk1_30_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_24_0_0 lg mn ≤ 93297468078552288 := by decide +kernel
theorem cert : Cert pk1_30_24_0_0 vx1 93297468078552288 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_24_0_0 93297468078552288 ≤ 96376099052879912 := by decide +kernel
end pk1_30_24_0_0_v

namespace pk1_30_26_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx5,
vx0,
![654686733262,0,10558167391,0],
vx0,
![0,1412519722,0,0],
![0,113342960691,0,1273472933],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2568153850957,422068447690,37664951508,0],
![17256144161001,272151105213,79207074441,870866132],
vx0,
![16624797967360,592150649232,1572108253,0],
vx47] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx27
  | some i => match i.val with
    | 1 => ![635935335963,51513251478,12004901489,249721277]
    | 3 => ![585363821984,51513468654,11046669442,249721296]
    | 4 => ![585363821984,51513468654,11046669442,249721296]
    | 5 => ![1240277826964,87647904617,15551151619,488400660]
    | 7 => vx27
    | 9 => vx27
    | 10 => vx27
    | 12 => ![1032521267965,87647904617,15947329307,488400660]
    | 13 => vx27
    | 15 => ![1624163858966,87874626432,15814348772,482125660]
    | 16 => ![2162855533964,190425717753,31582782565,400068740]
    | 17 => ![1211761180966,87647904617,15551151619,488400660]
    | 18 => vx27
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt4,rt0,rt6,rt0,rt0,rt226,rt1,rt256,rt6,rt2,rt683,rt6,rt2,rt6,rt0,rt2,rt0,(200865653,1277572),rt0,rt684,rt357,rt358,(160644503,1641481),rt215,rt188] [rt7,rt7,rt7,rt7,rt7,rt7,rt212,rt212,rt685,rt685,rt248,rt97,rt97,rt97,rt248,rt97,rt97,rt97,rt248,rt97,rt359,rt902,rt902,rt215,rt188],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt263,rt6,rt0,rt2,rt124,rt182,rt125,rt6,rt2,rt375,rt6,rt0,rt6,rt0,rt0,rt1,rt686,rt0,rt376,rt166,rt167,rt903,rt106,rt87] [rt7,rt7,rt7,rt7,rt7,rt7,rt105,rt105,rt377,rt377,rt117,rt13,rt13,rt13,rt117,rt13,rt13,rt13,rt117,rt13,rt235,rt525,rt525,rt106,rt87],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt0,rt6,rt2,rt1,rt124,rt1,rt125,rt6,rt2,rt375,rt6,rt0,rt2,rt0,rt0,rt4,rt0,rt1,rt376,rt166,rt167,rt903,rt106,rt87] [rt7,rt7,rt7,rt7,rt7,rt7,rt105,rt105,rt377,rt377,rt117,rt13,rt13,rt13,rt117,rt13,rt13,rt13,rt117,rt13,rt4,rt525,rt525,rt106,rt87],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt1,rt0,rt2,rt0,rt0,rt32,rt0,rt20,rt0,rt2,rt220,rt2,rt1,rt1,rt0,rt0,rt436,rt0,rt6,rt177,rt627,rt628,rt341,rt397,rt354] [rt3,rt3,rt3,rt3,rt3,rt3,rt213,rt213,rt113,rt113,rt437,rt39,rt39,rt39,rt437,rt39,rt39,rt39,rt437,rt39,rt1,rt27,rt27,rt397,rt354],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt1,rt1,rt0,rt2,rt0,rt32,rt1,rt20,rt2,rt0,rt220,rt0,rt2,rt2,rt4,rt0,rt436,rt0,rt0,rt177,rt90,rt91,rt341,rt27,rt36] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt113,rt113,rt62,rt16,rt16,rt16,rt62,rt16,rt16,rt16,rt62,rt16,rt112,rt27,rt27,rt27,rt36],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt2,rt0,rt2,rt0,rt0,rt4,rt0,rt20,rt0,(296696760,829170),rt220,rt6,rt2,rt33,rt0,rt0,rt0,rt2,rt2,rt177,rt90,rt91,rt341,rt27,rt36] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt113,rt113,rt62,rt16,rt16,rt16,rt62,rt16,rt16,rt16,rt62,rt16,rt112,rt27,rt27,rt27,rt36],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt0,rt2,rt2,rt1,rt1,rt0,rt2,rt20,rt0,rt0,rt220,rt2,rt4,rt33,rt0,rt1,rt436,rt1,rt0,rt177,rt90,rt91,rt341,rt27,rt36] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt113,rt113,rt62,rt16,rt16,rt16,rt62,rt16,rt16,rt16,rt62,rt16,rt112,rt27,rt27,rt27,rt36],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt14,rt1,rt1,rt2,rt2,rt9,rt0,rt257,rt1,rt4,rt10,rt1,rt4,rt2,rt1,rt2,rt4,rt10,rt4,(69751260,3947333),rt90,rt91,(162375378,1621715),rt27,rt36] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt687,rt687,rt62,rt16,rt16,rt16,rt62,rt16,rt16,rt16,rt62,rt16,rt112,rt904,rt904,rt27,rt36],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt2,rt2,rt6,rt0,rt0,rt32,rt0,rt20,rt33,rt0,rt220,rt6,rt0,rt33,rt0,rt0,rt0,rt0,rt4,rt177,rt90,rt91,rt341,rt27,rt36] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt113,rt113,rt62,rt16,rt16,rt16,rt62,rt16,rt16,rt16,rt62,rt16,rt112,rt27,rt27,rt27,rt36],
quote90 12055 87873830457 4963398278 145085694 1825924 0 0 [rt2,rt1,rt0,rt1,rt1,rt0,rt2,rt511,rt4,rt6,(134553620,1984525),rt6,rt4,rt1,(235468855,1076740),rt2,rt0,rt0,rt0,(69401311,3969115),(51347277,5414777),(89664636,3044246),(162224777,1623435),rt905,rt906] [rt82,rt82,rt82,rt82,rt82,rt82,rt512,rt512,(157919188,1672603),rt1,(137075685,1946546),rt609,rt609,rt609,(137075685,1946546),rt609,rt609,rt609,(137075685,1946546),rt609,rt4,rt907,rt907,rt905,rt906],
quote90 0 190424936934 0 250671290 990891 0 0 [rt1,rt2,rt14,rt0,rt2,rt0,rt1,rt4,rt4,rt0,rt0,rt0,rt1,rt2,rt0,rt2,rt0,rt2,rt2,(110897190,2436139),rt631,rt632,(180082573,1449705),rt908,rt909] [rt145,rt145,rt145,rt145,rt145,rt0,rt689,rt689,rt4,rt0,rt4,rt202,rt202,rt202,rt585,rt202,rt202,rt202,rt585,rt202,rt0,rt910,rt910,rt908,rt909],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt0,rt4,rt2,rt4,rt0,rt1,rt0,rt20,rt6,rt0,rt220,rt2,rt2,rt2,rt2,rt1,rt1,rt0,rt2,rt177,rt636,rt637,rt341,rt398,rt355] [rt3,rt3,rt3,rt3,rt3,rt3,rt214,rt214,rt113,rt113,rt438,rt39,rt39,rt39,rt438,rt39,rt39,rt39,rt438,rt39,rt1,rt27,rt27,rt398,rt355],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt2,rt2,rt2,rt4,rt0,rt32,rt4,rt20,rt2,rt0,rt4,rt6,rt0,rt6,rt0,rt0,rt4,rt4,rt2,rt177,rt90,rt91,rt341,rt27,rt36] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt113,rt113,rt62,rt16,rt16,rt16,rt62,rt16,rt16,rt16,rt62,rt16,rt4,rt27,rt27,rt27,rt36],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt1,rt9,rt10,rt0,rt10,rt1,rt2,rt136,rt2,rt2,rt9,rt0,rt10,rt2,rt0,rt0,rt436,rt2,rt2,rt177,rt90,rt91,rt1,rt27,rt36] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt4,rt113,rt62,rt16,rt16,rt16,rt62,rt16,rt16,rt16,rt62,rt16,rt112,rt27,rt27,rt27,rt36]]
private theorem success : checkAll pk1_30_26_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_0_0 lg mn ≤ 85887760674267357 := by decide +kernel
theorem cert : Cert pk1_30_26_0_0 vx1 85887760674267357 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_0_0 85887760674267357 ≤ 88860580844732693 := by decide +kernel
end pk1_30_26_0_0_v
end
end Band78A1.Early80
namespace Band78A1.Early80
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000
open Band78A1.C10 (totalFee)
open Koala6978.Band78A1.WideData (introIndices)
open Koala6978.Band78A1.WideProfiles

namespace pk1_30_26_10_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx6,
vx0,
![392311319203,63438297466,10644768481,0],
vx0,
vx0,
vx66,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2931087252771,475619925920,57953280573,782146050],
![16907999857001,270653930373,59690840385,0],
vx0,
![17026905558652,361068772691,0,0],
![24237805783349,204641818975,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![834875124877,77543387789,14326504858,532028409]
  | some i => match i.val with
    | 1 => ![635935335964,51513247379,12004901819,249721244]
    | 3 => vx20
    | 4 => vx20
    | 5 => ![888100506877,77543387789,14326504858,532028409]
    | 7 => vx39
    | 9 => vx39
    | 10 => vx39
    | 12 => vx39
    | 13 => ![760936555853,77543387789,14326504858,532028409]
    | 15 => ![1266441862878,78221676128,14968968655,516709879]
    | 16 => ![1545057033877,171161543271,29978680373,463766449]
    | 17 => ![940742580877,77543387789,14326504858,532028409]
    | 18 => vx39
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt1,rt6,rt388,rt265,rt266,rt507,rt508,(317575886,755806),rt1,rt690,rt6,rt0,rt6,rt4,rt1,rt870,rt691,rt2,rt692,rt284,rt285,rt362,rt168,rt169] [rt8,rt8,rt8,rt8,rt8,rt8,rt317,rt317,rt693,rt693,rt250,rt98,rt98,rt98,rt250,rt98,rt98,rt98,rt250,rt98,rt0,rt372,rt372,rt168,rt169],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt466,rt2,rt134,rt135,rt131,rt289,rt278,rt6,rt1,rt378,rt6,rt0,rt6,rt0,rt0,rt762,rt392,rt4,rt379,rt138,rt139,rt170,rt78,rt79] [rt8,rt8,rt8,rt8,rt8,rt8,rt99,rt99,rt4,rt405,rt118,rt34,rt34,rt34,rt118,rt34,rt34,rt34,rt118,rt34,rt0,rt176,rt176,rt78,rt79],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt0,rt211,rt134,rt135,rt131,rt289,rt278,rt2,rt1,rt378,(255492803,973950),rt1,(305809242,797151),rt1,rt0,rt1,rt392,rt1,rt379,rt138,rt139,rt170,rt78,rt79] [rt8,rt8,rt8,rt8,rt8,rt8,rt99,rt99,rt405,rt405,rt118,rt34,rt34,rt34,rt118,rt34,rt34,rt34,rt118,rt34,rt698,rt176,rt176,rt78,rt79],
quote90 12055 77542600340 5715895589 119208089 2256715 0 0 [rt0,rt0,rt1,rt2,rt2,rt268,rt0,rt46,rt2,rt0,rt192,rt0,rt0,rt2,rt1,rt0,rt0,(171095161,1524142),rt2,rt159,rt746,rt747,rt129,rt45,rt492] [rt5,rt5,rt5,rt5,rt5,rt5,rt318,rt318,rt89,rt89,rt440,rt40,rt40,rt40,rt440,rt40,rt40,rt40,rt440,rt40,rt0,rt65,rt65,rt45,rt492],
quote90 12055 77542600340 5920516119 96404311 2820451 0 0 [rt0,rt0,rt1,rt2,rt0,rt43,rt1,rt46,rt0,rt0,rt192,rt2,rt2,rt1,rt1,rt0,rt439,rt9,rt0,rt159,rt163,rt164,rt129,rt45,rt108] [rt5,rt5,rt5,rt5,rt5,rt5,rt49,rt49,rt89,rt89,rt86,rt26,rt26,rt26,rt86,rt26,rt26,rt26,rt86,rt26,rt0,rt65,rt65,rt45,rt108],
quote90 12055 77542600340 5686091317 96404311 2820451 0 0 [rt1,rt2,rt1,rt2,rt0,rt43,rt1,rt46,rt0,rt2,rt192,rt6,rt0,rt6,rt2,rt4,rt439,rt586,rt0,rt159,rt163,rt164,rt129,rt45,rt108] [rt5,rt5,rt5,rt5,rt5,rt5,rt49,rt49,rt89,rt1,rt86,rt26,rt26,rt26,rt86,rt26,rt26,rt26,rt86,rt26,rt0,rt65,rt65,rt45,rt108],
quote90 12055 77542600340 6025062481 96404311 2820451 0 0 [rt2,rt0,rt728,rt187,rt84,rt43,rt109,rt46,rt6,rt0,rt192,rt6,rt1,rt2,rt1,rt0,rt1,rt1,(244016949,1028469),rt159,rt163,rt164,rt129,rt45,rt108] [rt5,rt5,rt5,rt5,rt5,rt5,rt49,rt49,rt89,rt89,rt86,rt26,rt26,rt26,rt86,rt26,rt26,rt26,rt86,rt26,rt1,rt65,rt65,rt45,rt108],
quote90 12055 77542600340 5545853952 96404311 2820451 0 0 [rt4,rt1,rt4,rt0,rt0,rt9,rt4,rt46,rt1,rt10,rt14,rt4,rt9,rt2,rt4,rt2,rt4,rt14,rt1,rt159,rt163,rt164,rt129,rt45,rt108] [rt5,rt5,rt5,rt5,rt5,rt5,rt49,rt49,rt89,rt4,rt86,rt26,rt26,rt26,rt86,rt26,rt26,rt26,rt86,rt26,rt0,rt65,rt65,rt45,rt108],
quote90 12055 77542600340 6087537359 102139133 2654208 0 0 [rt4,rt0,rt2,rt232,rt84,rt361,rt109,rt46,rt2,rt0,rt192,rt2,rt0,rt2,rt0,rt6,rt1,rt4,rt2,rt159,rt748,rt749,rt129,rt45,rt494] [rt5,rt5,rt5,rt5,rt5,rt5,rt319,rt319,rt89,rt89,rt441,rt40,rt40,rt40,rt441,rt40,rt40,rt40,rt441,rt40,rt1,rt65,rt65,rt45,rt494],
quote90 12055 78220890194 5427311731 137329917 1942717 0 0 [rt2,rt0,rt2,rt0,(230291780,1105976),rt4,rt1,rt758,rt2,rt6,(130682301,2042823),rt6,rt2,rt2,rt2,rt0,rt0,rt2,rt0,(67404525,4093401),rt750,rt751,rt840,rt495,rt496] [rt96,rt96,rt96,rt96,rt96,rt96,rt509,rt509,rt867,rt867,rt442,rt203,rt203,rt203,rt442,rt203,rt203,rt203,rt442,rt203,rt0,rt672,rt672,rt495,rt496],
quote90 0 171160762452 0 207390180 1235302 0 0 [rt0,rt2,rt9,rt1,rt0,rt0,rt0,rt4,rt1,rt0,rt1,rt2,rt2,rt1,rt2,rt1,rt0,rt2,rt0,(106903765,2531355),rt752,rt753,rt842,rt497,rt498] [rt245,rt245,rt0,rt0,rt1,rt0,rt694,rt694,rt4,rt1,rt443,rt204,rt204,rt204,rt443,rt204,rt204,rt204,rt443,rt204,(222237807,1151457),rt673,rt673,rt497,rt498],
quote90 12055 77542600340 5872977722 126274145 2121046 0 0 [rt4,rt4,rt6,rt232,rt84,rt1,rt109,rt46,rt0,rt0,rt192,rt6,rt0,rt6,rt4,rt1,rt439,rt0,rt4,rt159,rt754,rt755,rt129,rt45,rt499] [rt5,rt5,rt5,rt5,rt5,rt5,rt320,rt320,rt89,rt89,rt444,rt40,rt40,rt40,rt444,rt40,rt40,rt40,rt444,rt40,rt0,rt65,rt65,rt45,rt499],
quote90 12055 77542600340 6087537359 96404311 2820451 0 0 [rt2,rt2,rt6,rt0,rt84,rt43,rt109,rt46,rt6,rt0,rt192,rt6,rt4,rt6,rt0,rt1,rt0,rt1,rt0,rt159,rt163,rt164,rt129,rt45,rt108] [rt5,rt5,rt5,rt5,rt5,rt5,rt49,rt49,rt89,rt89,rt86,rt26,rt26,rt26,rt86,rt26,rt26,rt26,rt86,rt26,rt401,rt65,rt65,rt45,rt108],
quote90 12055 77542600340 6087537359 112063768 2408324 0 0 [rt9,rt9,rt10,rt2,rt136,rt14,rt0,rt46,rt0,rt1,rt9,rt1,rt4,rt0,rt1,rt0,rt1,rt1,rt0,rt159,rt756,rt757,rt129,rt45,rt500] [rt5,rt5,rt5,rt5,rt5,rt5,rt321,rt321,rt89,rt89,rt445,rt40,rt40,rt40,rt445,rt40,rt40,rt40,rt445,rt40,(191070346,1358701),rt65,rt65,rt45,rt500]]
private theorem success : checkAll pk1_30_26_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_10_0 lg mn ≤ 77136954202588512 := by decide +kernel
theorem cert : Cert pk1_30_26_10_0 vx1 77136954202588512 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_10_0 77136954202588512 ≤ 79999577165308944 := by decide +kernel
end pk1_30_26_10_0_v

namespace pk1_30_26_16_0_v
private def lg : Ledger := ⟨vx1,vx58,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx5,
vx0,
![593634496691,0,10558167391,0],
![0,1313045272,0,0],
![61052236571,0,0,0],
![0,113442435141,0,1273472933],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2568153850957,422068447690,44749685666,0],
![17256144161000,272151105213,39312959362,1806414145],
![14552685066310,0,0,0],
![0,592150649232,26639827148,0],
vx62] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx28
  | some i => match i.val with
    | 1 => ![635935335965,51513251478,12004901735,249721277]
    | 3 => ![585363821985,51513468654,11046669634,249721296]
    | 4 => ![585363821985,51513468654,11046669634,249721296]
    | 5 => ![1240277826965,87647904617,15551151741,488401182]
    | 7 => vx28
    | 9 => vx28
    | 10 => vx28
    | 12 => ![1032521267966,87647904617,15947329117,488400276]
    | 13 => vx28
    | 15 => ![1624215861718,87975301226,15812802409,479338827]
    | 16 => ![2162855533965,127391731159,31582782565,255415904]
    | 17 => ![1211761180966,87647904617,15551151741,488401182]
    | 18 => vx28
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt1,rt6,rt2,rt1,rt226,rt0,rt256,rt2,rt2,rt683,rt6,rt0,rt6,rt2,rt2,rt0,rt0,rt0,rt684,rt357,rt358,(123487787,2174544),rt241,rt242] [rt7,rt7,rt7,rt7,rt7,rt7,rt212,rt212,rt685,rt685,rt248,rt97,rt97,rt97,rt248,rt97,rt97,rt97,rt248,rt97,rt359,(86884229,3141059),(86884229,3141059),rt241,rt242],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt263,rt537,rt1,rt0,rt124,rt182,rt125,rt2,rt0,rt375,rt6,rt2,rt2,rt1,rt1,(174049980,1499669),rt686,rt0,rt376,rt166,rt167,(122402586,2195380),rt115,rt116] [rt7,rt7,rt7,rt7,rt7,rt7,rt105,rt105,rt377,rt377,rt117,rt13,rt13,rt13,rt117,rt13,rt13,rt13,rt117,rt13,rt4,rt911,rt911,rt115,rt116],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt1,rt2,rt1,rt1,rt124,rt182,rt125,rt6,rt2,rt375,rt6,rt0,(324579705,731197),rt1,rt2,rt1,rt1,rt0,rt376,rt166,rt167,(122402586,2195380),rt115,rt116] [rt7,rt7,rt7,rt7,rt7,rt7,rt105,rt105,rt377,rt377,rt117,rt13,rt13,rt13,rt117,rt13,rt13,rt13,rt117,rt13,rt235,rt911,rt911,rt115,rt116],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt0,rt2,rt0,rt2,rt0,rt32,rt2,rt20,rt0,rt2,rt220,rt0,rt0,rt2,rt0,rt0,rt436,rt0,rt0,rt177,rt627,rt628,rt526,rt366,rt367] [rt3,rt3,rt3,rt3,rt3,rt3,rt213,rt213,rt113,rt1,rt437,rt39,rt39,rt39,rt437,rt39,rt39,rt39,rt437,rt39,rt789,rt282,rt282,rt366,rt367],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt1,rt1,rt2,rt0,rt0,rt32,rt0,rt20,rt0,rt0,rt220,rt1,rt0,rt4,rt0,rt0,rt436,rt2,rt0,rt177,rt90,rt91,rt526,rt23,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt4,rt113,rt62,rt16,rt16,rt16,rt62,rt16,rt16,rt16,rt62,rt16,rt112,rt282,rt282,rt23,rt38],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt0,rt1,rt0,rt0,rt0,rt32,rt1,rt20,rt1,rt6,rt220,rt2,rt4,rt6,rt2,rt1,rt4,rt2,rt0,rt177,rt90,rt91,rt526,rt23,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt113,rt113,rt62,rt16,rt16,rt16,rt62,rt16,rt16,rt16,rt62,rt16,rt112,rt282,rt282,rt23,rt38],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt0,rt2,rt6,rt0,rt1,rt1,rt2,rt20,rt6,rt0,rt220,rt2,rt1,rt6,rt4,rt1,rt0,rt2,rt2,rt177,rt90,rt91,rt526,rt23,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt113,rt113,rt62,rt16,rt16,rt16,rt62,rt16,rt16,rt16,rt62,rt16,rt112,rt282,rt282,rt23,rt38],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt0,rt6,rt2,rt1,rt2,rt4,rt0,rt257,rt6,rt1,(135232093,1974308),rt6,rt0,rt2,rt2,rt1,rt1,rt0,rt4,(69751260,3947333),rt90,rt91,(125218661,2141312),rt23,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt687,rt687,rt62,rt16,rt16,rt16,rt62,rt16,rt16,rt16,rt62,rt16,rt112,(88102047,3098367),(88102047,3098367),rt23,rt38],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt4,rt0,rt0,rt2,rt14,rt9,rt20,rt14,rt9,rt220,rt4,rt4,rt9,rt9,rt0,rt10,rt1,rt0,rt177,rt90,rt91,rt526,rt23,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt9,rt9,rt62,rt16,rt16,rt16,rt62,rt16,rt16,rt16,rt62,rt16,rt112,rt282,rt282,rt23,rt38],
quote90 12055 87974514089 4958559494 145071511 1826138 0 0 [rt2,rt2,rt2,rt2,rt2,(181756281,1435843),rt2,(108306813,2497902),rt2,rt6,(134545733,1984644),rt33,rt4,rt1,rt0,rt1,rt1,rt1,rt0,(69397242,3969368),(51347813,5414719),(89664846,3044239),(125066309,2144237),rt480,rt481] [rt175,rt175,rt175,rt175,rt175,rt175,rt895,rt895,(157909930,1672709),rt1,(137078641,1946501),rt335,rt335,rt335,(137078641,1946501),rt335,rt335,rt335,(137078641,1946501),rt335,(163872407,1604620),(87994855,3102080),(87994855,3102080),rt480,rt481],
quote90 0 127390948846 0 250671290 990891 0 0 [rt1,rt1,rt9,rt0,rt2,rt2,rt1,rt2,rt0,rt0,rt1,rt1,rt2,rt0,rt0,rt0,rt0,rt1,rt0,(110897190,2436139),rt631,rt632,(142925856,1858449),(111125618,2430692),(126158162,2123273)] [rt145,rt145,rt145,rt145,rt145,rt0,rt689,rt689,rt0,rt4,rt585,rt202,rt202,rt202,rt585,rt202,rt202,rt202,rt585,rt202,(181594313,1437184),(100560576,2699968),(100560576,2699968),(111125618,2430692),(126158162,2123273)],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt2,rt2,rt2,rt2,rt1,rt32,rt0,rt20,rt2,rt1,rt220,rt6,rt0,rt2,(233118884,1090011),rt4,rt0,rt0,rt2,rt177,rt636,rt637,rt526,rt368,rt369] [rt3,rt3,rt3,rt3,rt3,rt3,rt214,rt214,rt113,rt113,rt438,rt39,rt39,rt39,rt438,rt39,rt39,rt39,rt438,rt39,rt792,rt282,rt282,rt368,rt369],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt0,rt6,rt2,rt0,rt4,rt0,rt20,rt2,rt0,rt220,rt33,rt4,rt33,rt2,rt0,rt1,rt1,rt1,rt177,rt90,rt91,rt526,rt23,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt113,rt113,rt62,rt16,rt16,rt16,rt62,rt16,rt16,rt16,rt62,rt16,rt112,rt282,rt282,rt23,rt38],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt9,rt14,rt10,rt0,rt4,rt14,rt0,rt20,rt0,rt4,rt220,rt0,rt10,rt1,rt0,rt0,rt4,rt0,rt2,rt177,rt90,rt91,rt526,rt23,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt4,rt113,rt62,rt16,rt16,rt16,rt62,rt16,rt16,rt16,rt62,rt16,rt112,rt282,rt282,rt23,rt38]]
private theorem success : checkAll pk1_30_26_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_16_0 lg mn ≤ 84871105209903070 := by decide +kernel
theorem cert : Cert pk1_30_26_16_0 vx1 84871105209903070 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_16_0 84871105209903070 ≤ 87843925380368406 := by decide +kernel
end pk1_30_26_16_0_v

namespace pk1_30_26_24_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx5,
vx0,
![171363139447,0,9372042733,0],
vx0,
vx0,
![0,78517088088,0,1389572973],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2931087252771,746273856293,56380939118,939351800],
![16907999857001,0,53935525308,0],
vx0,
![15021219562310,377368402134,1572132407,0],
vx63] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx29
  | some i => match i.val with
    | 1 => ![635935335964,51513251478,12004901500,249721277]
    | 3 => ![585363813384,51513487353,11046669169,249721464]
    | 4 => ![585363813384,51513487353,11046669169,249721464]
    | 5 => ![1240277826965,87647904617,15551151520,488400352]
    | 7 => vx29
    | 9 => vx29
    | 10 => vx29
    | 12 => ![1032521267966,87647904617,15947328944,488400352]
    | 13 => vx29
    | 15 => ![1624163858967,87874613324,15814348774,482125352]
    | 16 => ![1997651785967,122903807368,34486940319,402426577]
    | 17 => ![1211761180967,87647904617,15551151520,488400352]
    | 18 => vx29
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt1,rt6,rt0,rt0,rt226,rt0,rt256,rt6,rt2,rt690,rt6,rt0,rt2,rt2,rt0,rt870,rt691,rt2,rt692,rt284,rt285,(151877022,1741602),rt241,rt242] [rt7,rt7,rt7,rt7,rt7,rt7,rt212,rt212,rt697,rt697,rt250,rt98,rt98,rt98,rt250,rt98,rt98,rt98,rt250,rt98,rt0,rt844,rt844,rt241,rt242],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt2,rt6,rt0,rt349,rt1,rt182,rt125,rt6,rt0,rt378,(255492803,973950),rt4,rt6,rt0,rt2,rt762,rt392,rt2,rt379,rt138,rt139,rt845,rt115,rt116] [rt7,rt7,rt7,rt7,rt7,rt7,rt105,rt105,rt380,rt380,rt118,rt34,rt34,rt34,rt118,rt34,rt34,rt34,rt118,rt34,rt0,rt501,rt501,rt115,rt116],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt2,rt6,rt1,rt2,rt124,rt0,rt125,rt6,rt1,rt378,rt2,(195685966,1320472),rt6,rt0,rt1,rt1,rt4,rt1,rt379,rt138,rt139,rt845,rt115,rt116] [rt7,rt7,rt7,rt7,rt7,rt7,rt105,rt105,rt380,rt380,rt118,rt34,rt34,rt34,rt118,rt34,rt34,rt34,rt118,rt34,rt0,rt501,rt501,rt115,rt116],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt1,rt0,rt4,rt0,rt2,rt32,rt0,rt20,rt6,rt2,rt185,rt4,rt0,rt2,rt0,rt2,rt446,rt1,rt0,rt179,rt422,rt423,rt288,rt366,rt367] [rt3,rt3,rt3,rt3,rt3,rt3,rt213,rt213,rt699,rt699,rt447,rt12,rt12,rt12,rt447,rt12,rt12,rt12,rt447,rt12,rt0,rt23,rt23,rt366,rt367],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt6,rt0,rt0,rt4,rt0,rt32,rt0,rt20,rt0,rt0,rt185,rt0,rt0,rt2,rt1,rt1,rt446,rt1,rt1,rt179,rt56,rt57,rt288,rt23,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt102,rt102,rt59,rt12,rt12,rt12,rt59,rt12,rt12,rt12,rt59,rt12,rt0,rt23,rt23,rt23,rt38],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt1,rt2,rt6,rt0,rt2,rt0,rt1,rt20,rt6,rt6,rt185,rt2,rt9,rt6,rt0,rt0,rt0,rt344,rt1,rt179,rt56,rt57,rt288,rt23,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt102,rt102,rt59,rt12,rt12,rt12,rt59,rt12,rt12,rt12,rt59,rt12,rt4,rt23,rt23,rt23,rt38],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt2,rt0,rt1,rt1,(239248441,1055397),rt0,rt2,rt20,rt2,rt2,rt185,rt2,rt0,rt6,rt2,rt2,rt446,rt344,rt0,rt179,rt56,rt57,rt288,rt23,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt102,rt102,rt59,rt12,rt12,rt12,rt59,rt12,rt12,rt12,rt59,rt12,rt0,rt23,rt23,rt23,rt38],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt14,rt0,rt4,rt1,rt1,rt14,rt1,rt257,rt1,rt9,rt4,rt1,rt9,rt2,rt1,rt0,rt0,rt14,rt14,(66629879,4141618),rt56,rt57,rt1,rt23,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt102,rt102,rt59,rt205,rt205,rt205,rt59,rt205,rt205,rt205,rt59,rt205,rt1,rt846,rt846,rt23,rt38],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt1,rt2,rt2,rt6,rt0,rt32,rt0,rt20,rt33,rt1,rt185,(285073717,870010),rt0,rt6,rt4,rt1,rt0,rt344,rt2,rt179,rt56,rt57,rt288,rt23,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt102,rt102,rt59,rt12,rt12,rt12,rt59,rt12,rt12,rt12,rt59,rt12,rt258,rt23,rt23,rt23,rt38],
quote90 12055 87873830457 4963398278 145085694 1825924 0 0 [rt4,rt1,rt2,rt1,rt1,rt4,rt2,rt511,rt2,rt6,(128501964,2078272),rt33,rt1,rt0,(224878456,1136545),rt0,rt1,rt0,rt1,(66279930,4163400),rt700,rt701,(153457295,1723556),(109222829,2476061),(125061030,2144338)] [rt82,rt82,rt82,rt82,rt82,rt82,rt512,rt512,rt871,rt871,rt448,rt206,rt206,rt206,rt448,rt206,rt206,rt206,rt448,rt206,rt0,(107970346,2505924),(107970346,2505924),(109222829,2476061),(125061030,2144338)],
quote90 0 122903019346 0 250671290 990891 0 0 [rt1,rt1,rt6,rt1,rt2,rt0,rt0,(236211865,1072544),rt6,rt1,rt1,rt6,rt2,rt6,rt2,rt1,rt0,rt2,rt4,(115418329,2329478),rt577,rt578,(174604058,1495080),(110633809,2442419),(125821698,2129733)] [rt121,rt121,rt121,rt121,rt121,rt121,rt703,rt703,rt2,(207674642,1233696),rt449,rt207,rt207,rt207,rt449,rt207,rt207,rt207,rt449,rt207,rt4,(122848905,2186811),(122848905,2186811),(110633809,2442419),(125821698,2129733)],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt1,rt0,rt4,rt0,rt1,rt32,rt1,rt20,rt2,rt2,rt185,rt2,rt2,rt0,rt4,rt1,rt0,(175841155,1484834),rt0,rt179,rt426,rt427,rt288,rt368,rt369] [rt3,rt3,rt3,rt3,rt3,rt3,rt214,rt214,rt764,rt764,rt450,rt12,rt12,rt12,rt450,rt12,rt12,rt12,rt450,rt12,rt4,rt23,rt23,rt368,rt369],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt2,rt1,rt2,rt1,rt1,rt1,rt1,rt20,rt6,rt1,rt185,rt6,rt1,rt33,rt0,rt6,rt0,rt344,rt0,rt179,rt56,rt57,rt288,rt23,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt102,rt102,rt59,rt12,rt12,rt12,rt59,rt12,rt12,rt12,rt59,rt12,rt4,rt23,rt23,rt23,rt38],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt10,rt9,rt9,rt1,rt9,rt4,rt1,rt20,rt2,rt2,rt9,rt1,rt4,rt0,rt0,rt0,rt0,rt344,rt1,rt179,rt56,rt57,rt1,rt23,rt38] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt102,rt102,rt59,rt12,rt12,rt12,rt59,rt12,rt12,rt12,rt59,rt12,rt1,rt23,rt23,rt23,rt38]]
private theorem success : checkAll pk1_30_26_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_24_0 lg mn ≤ 83677738370658360 := by decide +kernel
theorem cert : Cert pk1_30_26_24_0 vx1 83677738370658360 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_24_0 83677738370658360 ≤ 86650558541123696 := by decide +kernel
end pk1_30_26_24_0_v

namespace pk1_30_26_26_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx6,
vx0,
![338185452712,0,10644768481,0],
vx0,
![54125866491,63438297466,0,0],
vx66,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2931087252771,746273856293,110150372344,0],
![16907999857001,0,0,960814387],
![15021219562310,0,0,0],
![0,377368402134,1738224489,0],
![24615451164691,188342189533,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![834875124877,77543387789,14326504489,532028191]
  | some i => match i.val with
    | 1 => ![635935335964,51513247379,12004901706,249721244]
    | 3 => vx20
    | 4 => vx20
    | 5 => ![888100506877,77543387789,14326504489,532028191]
    | 7 => vx40
    | 9 => vx40
    | 10 => vx40
    | 12 => vx40
    | 13 => ![760936716008,77543387789,14326504489,532028191]
    | 15 => ![1266441862878,78221676128,14968968655,516710872]
    | 16 => ![1545057033877,171161543271,29978679873,458372197]
    | 17 => ![940742580877,77543387789,14326504489,532028191]
    | 18 => vx40
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt2,rt0,rt388,rt265,rt266,rt507,rt508,rt2,rt2,rt690,rt6,rt0,rt2,rt0,rt0,rt0,rt691,rt2,rt692,rt284,rt285,(151688922,1743750),rt241,rt242] [rt8,rt8,rt8,rt8,rt8,rt8,rt317,rt317,rt693,rt693,rt250,rt98,rt98,rt98,rt250,rt98,rt98,rt98,rt250,rt98,rt1,(106726144,2535590),(106726144,2535590),rt241,rt242],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt2,rt2,rt134,rt135,rt131,rt289,rt278,rt2,rt0,rt378,rt2,rt1,rt2,rt4,rt2,rt1,rt392,rt1,rt379,rt138,rt139,(150603721,1756143),rt115,rt116] [rt8,rt8,rt8,rt8,rt8,rt8,rt99,rt99,rt405,rt405,rt118,rt34,rt34,rt34,rt118,rt34,rt34,rt34,rt118,rt34,rt1,rt912,rt912,rt115,rt116],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt640,rt2,rt211,rt134,rt135,rt131,rt289,rt278,rt6,rt1,rt378,rt2,(195685966,1320472),rt6,rt0,rt0,rt1,rt392,rt0,rt379,rt138,rt139,(150603721,1756143),rt115,rt116] [rt8,rt8,rt8,rt8,rt8,rt8,rt99,rt99,rt405,rt9,rt118,rt34,rt34,rt34,rt118,rt34,rt34,rt34,rt118,rt34,rt0,rt912,rt912,rt115,rt116],
quote90 12055 77542600340 5715895589 119208089 2256715 0 0 [rt0,rt0,rt0,rt2,rt4,rt268,rt1,rt46,rt0,rt2,rt192,rt1,rt4,rt4,rt1,rt0,rt439,(171095161,1524142),rt2,rt159,rt746,rt747,rt527,rt659,rt660] [rt5,rt5,rt5,rt5,rt5,rt5,rt318,rt318,rt89,rt1,rt440,rt40,rt40,rt40,rt440,rt40,rt40,rt40,rt440,rt40,rt1,rt69,rt69,rt659,rt660],
quote90 12055 77542600340 5920516119 96404311 2820451 0 0 [rt0,rt0,rt1,rt0,rt0,rt43,rt0,rt46,rt4,rt2,rt192,rt0,rt0,rt2,rt1,rt0,rt439,rt586,rt2,rt159,rt163,rt164,rt527,rt69,rt140] [rt5,rt5,rt5,rt5,rt5,rt5,rt49,rt49,rt89,rt89,rt86,rt26,rt26,rt26,rt86,rt26,rt26,rt26,rt86,rt26,rt0,rt69,rt69,rt69,rt140],
quote90 12055 77542600340 5686091317 96404311 2820451 0 0 [rt2,rt1,rt0,rt2,rt2,rt43,rt1,rt46,rt0,rt6,rt192,rt6,rt0,rt33,rt1,rt0,rt439,rt586,rt0,rt159,rt163,rt164,rt527,rt69,rt140] [rt5,rt5,rt5,rt5,rt5,rt5,rt49,rt49,rt89,rt1,rt86,rt26,rt26,rt26,rt86,rt26,rt26,rt26,rt86,rt26,rt4,rt69,rt69,rt69,rt140],
quote90 12055 77542600340 6025062481 96404311 2820451 0 0 [rt0,rt0,rt728,rt187,rt84,rt43,rt109,rt46,rt2,rt0,rt192,rt2,rt2,rt33,rt0,rt0,rt0,rt586,rt0,rt159,rt163,rt164,rt527,rt69,rt140] [rt5,rt5,rt5,rt5,rt5,rt5,rt49,rt49,rt89,rt89,rt86,rt26,rt26,rt26,rt86,rt26,rt26,rt26,rt86,rt26,rt1,rt69,rt69,rt69,rt140],
quote90 12055 77542600340 5545853952 96404311 2820451 0 0 [rt4,rt2,rt9,rt2,rt1,rt10,rt0,rt46,rt2,rt14,rt9,rt1,rt4,rt0,rt14,rt6,rt9,rt4,rt9,rt159,rt163,rt164,rt1,rt69,rt140] [rt5,rt5,rt5,rt5,rt5,rt5,rt49,rt49,rt89,rt1,rt86,rt26,rt26,rt26,rt86,rt26,rt26,rt26,rt86,rt26,rt401,rt69,rt69,rt69,rt140],
quote90 12055 77542600340 6087537359 102139133 2654208 0 0 [rt1,rt0,rt6,rt232,rt84,rt4,rt109,rt46,rt2,rt2,rt192,rt6,rt0,rt33,rt0,rt2,rt1,(156353250,1690486),rt0,rt159,rt748,rt749,rt527,rt662,rt663] [rt5,rt5,rt5,rt5,rt5,rt5,rt319,rt319,rt89,rt89,rt441,rt40,rt40,rt40,rt441,rt40,rt40,rt40,rt441,rt40,rt0,rt69,rt69,rt662,rt663],
quote90 12055 78220890194 5427311731 137329917 1942717 0 0 [rt0,rt0,rt4,rt1,rt2,rt0,rt2,rt758,rt0,rt2,(130682301,2042823),rt2,rt1,rt2,(228694045,1114998),rt2,rt0,rt0,rt4,(67404525,4093401),rt750,rt751,(153753166,1720178),rt913,(124908280,2147271)] [rt96,rt96,rt96,rt96,rt96,rt96,rt509,rt509,rt1,rt867,rt442,rt203,rt203,rt203,rt442,rt203,rt203,rt203,rt442,rt203,rt1,rt913,rt913,rt913,(124908280,2147271)],
quote90 0 171160762452 0 207390180 1235302 0 0 [rt0,rt4,rt9,rt0,rt0,rt0,rt2,rt4,rt1,rt2,rt0,rt4,rt0,rt1,rt1,rt1,rt1,rt0,rt1,(106903765,2531355),rt752,rt753,(170751706,1526987),(110128099,2454476),(125475725,2136376)] [rt245,rt245,rt0,rt4,rt0,rt4,rt694,rt694,rt1,rt0,rt443,rt204,rt204,rt204,rt443,rt204,rt204,rt204,rt443,rt204,rt0,(120138445,2238852),(120138445,2238852),(110128099,2454476),(125475725,2136376)],
quote90 12055 77542600340 5872977722 126274145 2121046 0 0 [rt0,rt0,rt6,rt2,rt84,rt4,rt109,rt46,rt2,rt0,rt192,rt6,rt0,rt2,rt0,rt0,rt0,rt0,rt0,rt159,rt754,rt755,rt527,rt666,rt667] [rt5,rt5,rt5,rt5,rt5,rt5,rt320,rt320,rt89,rt4,rt444,rt40,rt40,rt40,rt444,rt40,rt40,rt40,rt444,rt40,(195716502,1320219),rt69,rt69,rt666,rt667],
quote90 12055 77542600340 6087537359 96404311 2820451 0 0 [rt2,rt0,rt2,rt2,rt2,rt43,rt109,rt46,rt6,rt1,rt192,rt6,rt0,rt6,rt4,rt2,rt4,rt586,rt0,rt159,rt163,rt164,rt527,rt69,rt140] [rt5,rt5,rt5,rt5,rt5,rt5,rt49,rt49,rt89,rt1,rt86,rt26,rt26,rt26,rt86,rt26,rt26,rt26,rt86,rt26,rt401,rt69,rt69,rt69,rt140],
quote90 12055 77542600340 6087537359 112063768 2408324 0 0 [rt1,rt4,rt1,rt2,rt4,rt9,rt1,rt46,rt2,rt1,rt192,rt1,rt4,rt1,rt1,rt2,rt0,(164924840,1592601),rt1,rt159,rt756,rt757,rt527,rt69,rt669] [rt5,rt5,rt5,rt5,rt5,rt5,rt321,rt321,rt89,rt89,rt445,rt40,rt40,rt40,rt445,rt40,rt40,rt40,rt445,rt40,(191070346,1358701),rt69,rt69,rt69,rt669]]
private theorem success : checkAll pk1_30_26_26_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_26_0 lg mn ≤ 76420307096279508 := by decide +kernel
theorem cert : Cert pk1_30_26_26_0 vx1 76420307096279508 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_26_0 76420307096279508 ≤ 79282930058999940 := by decide +kernel
end pk1_30_26_26_0_v

namespace pk1_30_26_2_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx6,
vx0,
![875634913018,0,11830893139,0],
vx0,
![0,99676689791,0,0],
vx52,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2568153850957,422068447690,43249113709,892328720],
![17256144161000,272151105213,73456820157,0],
![16624797967360,0,0,0],
![0,581526502732,1738200335,0],
vx47] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![834875209748,77543387789,14326504433,532028453]
  | some i => match i.val with
    | 1 => ![635935335964,51513247379,12004901708,249721244]
    | 3 => ![585363821984,51513468655,11046669345,249721296]
    | 4 => ![585363821984,51513468655,11046669345,249721296]
    | 5 => ![888100506877,77543387789,14326504433,532028453]
    | 7 => vx57
    | 9 => vx57
    | 10 => vx57
    | 12 => ![718212128547,77543387789,14326504396,532028453]
    | 13 => ![760936716008,77543387789,14326504433,532028453]
    | 15 => ![1266441862878,78221676128,14968968512,516709923]
    | 16 => ![1684838942878,111071024488,27521417324,454892388]
    | 17 => ![940742580877,77543387789,14326504433,532028453]
    | 18 => vx57
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt4,rt815,rt388,rt265,rt266,rt507,rt508,rt6,rt2,rt683,rt6,rt2,rt6,rt2,rt0,rt1,(200865653,1277572),rt0,rt684,rt357,rt358,(160456404,1643629),rt215,rt188] [rt8,rt8,rt8,rt8,rt8,rt8,rt317,rt317,(149563628,1768021),(149563628,1768021),rt248,rt97,rt97,rt97,rt248,rt97,rt97,rt97,rt248,rt97,rt359,rt848,rt848,rt215,rt188],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt466,rt2,rt134,rt135,rt131,rt289,rt278,rt0,rt0,rt375,rt6,rt0,rt2,rt4,rt1,rt0,rt686,rt0,rt376,rt166,rt167,rt849,rt106,rt87] [rt8,rt8,rt8,rt8,rt8,rt8,rt99,rt99,rt510,rt510,rt117,rt13,rt13,rt13,rt117,rt13,rt13,rt13,rt117,rt13,rt4,rt502,rt502,rt106,rt87],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt0,rt211,rt134,rt135,rt131,rt289,rt278,rt33,rt1,rt375,(324579695,731197),rt0,rt2,rt0,rt0,rt0,rt0,rt1,rt376,rt166,rt167,rt849,rt106,rt87] [rt8,rt8,rt8,rt8,rt8,rt8,rt99,rt99,rt510,rt510,rt117,rt13,rt13,rt13,rt117,rt13,rt13,rt13,rt117,rt13,rt235,rt502,rt502,rt106,rt87],
quote90 12055 77542600340 5715895589 119208089 2256715 0 0 [rt0,rt4,rt1,rt0,rt2,rt268,rt109,rt46,rt2,rt0,rt290,rt0,rt0,rt2,rt0,rt4,rt406,rt0,(258984079,961682),rt252,rt732,rt733,rt276,rt484,rt485] [rt5,rt5,rt5,rt5,rt5,rt5,rt318,rt318,rt178,rt178,rt695,rt31,rt31,rt31,rt695,rt31,rt31,rt31,rt695,rt31,rt9,rt42,rt42,rt484,rt485],
quote90 12055 77542600340 5920516119 96404311 2820451 0 0 [rt1,rt1,rt2,rt1,rt0,rt43,rt1,rt46,rt2,rt0,rt290,rt0,rt2,rt2,rt0,rt0,rt406,rt2,rt0,rt252,rt161,rt162,rt276,rt42,rt107] [rt5,rt5,rt5,rt5,rt5,rt5,rt49,rt49,rt178,rt1,rt142,rt50,rt50,rt50,rt142,rt50,rt50,rt50,rt142,rt50,rt195,rt42,rt42,rt42,rt107],
quote90 12055 77542600340 5686091317 96404311 2820451 0 0 [rt1,rt0,rt0,rt1,rt0,rt43,rt109,rt46,rt6,rt2,rt290,rt2,rt1,rt6,rt1,rt4,rt406,rt1,rt2,rt252,rt161,rt162,rt276,rt42,rt107] [rt5,rt5,rt5,rt5,rt5,rt5,rt49,rt49,rt178,rt178,rt142,rt50,rt50,rt50,rt142,rt50,rt50,rt50,rt142,rt50,rt195,rt42,rt42,rt42,rt107],
quote90 12055 77542600340 6025062481 96404311 2820451 0 0 [rt2,rt1,rt2,rt187,rt84,rt43,rt0,rt46,rt6,rt0,rt290,rt2,rt0,rt6,rt0,rt4,rt1,rt4,rt1,rt252,rt161,rt162,rt276,rt42,rt107] [rt5,rt5,rt5,rt5,rt5,rt5,rt49,rt49,rt178,rt178,rt142,rt50,rt50,rt50,rt142,rt50,rt50,rt50,rt142,rt50,rt195,rt42,rt42,rt42,rt107],
quote90 12055 77542600340 5545853952 96404311 2820451 0 0 [rt4,rt0,rt9,rt187,rt1,rt43,rt109,rt46,rt1,rt9,rt14,rt0,rt14,rt2,rt1,rt0,rt9,rt1,rt14,rt252,rt161,rt162,rt1,rt42,rt107] [rt5,rt5,rt5,rt5,rt5,rt5,rt49,rt49,rt178,rt178,rt142,rt50,rt50,rt50,rt142,rt50,rt50,rt50,rt142,rt50,rt4,rt42,rt42,rt42,rt107],
quote90 12055 77542600340 6087537359 102139133 2654208 0 0 [rt0,rt1,rt2,rt232,rt84,rt361,rt109,rt46,rt6,rt2,rt4,rt33,rt0,rt6,rt0,rt1,rt0,rt2,rt2,rt252,rt734,rt735,rt276,rt486,rt487] [rt5,rt5,rt5,rt5,rt5,rt5,rt319,rt319,rt1,rt1,rt759,rt31,rt31,rt31,rt759,rt31,rt31,rt31,rt759,rt31,rt794,rt42,rt42,rt486,rt487],
quote90 12055 78220890194 5427311731 137329917 1942717 0 0 [rt1,rt2,rt4,rt2,rt1,rt0,rt1,rt758,rt1,rt2,(136733957,1951692),rt2,rt4,rt2,(239284444,1055193),rt2,(194201860,1332764),rt1,rt1,(70525905,3904220),(50574079,5498319),(89362217,3054721),(162520647,1620056),rt850,rt851] [rt96,rt96,rt96,rt96,rt96,rt96,rt509,rt509,(160478162,1643381),(160478162,1643381),(132814314,2010717),rt610,rt610,rt610,(132814314,2010717),rt610,rt610,rt610,(132814314,2010717),rt610,(161403098,1632818),rt852,rt852,rt850,rt851],
quote90 12055 111070239516 537426023 226152863 1129348 0 0 [rt1,rt0,rt9,rt1,rt1,rt0,rt0,(188502806,1379966),rt2,rt1,rt1,rt0,rt4,rt2,rt0,rt2,rt0,rt1,rt0,(103558665,2613058),rt736,rt737,(176736331,1477420),rt853,rt854] [rt184,rt184,rt184,rt1,rt184,rt184,rt869,rt869,rt0,rt0,rt1,rt323,rt323,rt323,rt760,rt323,rt323,rt323,rt760,rt323,(175168877,1490402),rt855,rt855,rt853,rt854],
quote90 12055 77542600340 5872977722 126274145 2121046 0 0 [rt4,rt2,(304819187,800630),rt2,rt0,rt343,rt109,rt46,rt2,rt0,rt290,rt6,rt0,rt6,rt1,rt1,rt1,rt0,rt0,rt252,rt738,rt739,rt276,rt488,rt489] [rt5,rt5,rt5,rt5,rt5,rt5,rt320,rt320,rt1,rt178,rt696,rt31,rt31,rt31,rt696,rt31,rt31,rt31,rt696,rt31,(150687188,1755190),rt42,rt42,rt488,rt489],
quote90 12055 77542600340 6087537359 96404311 2820451 0 0 [rt0,rt1,rt6,rt187,rt2,rt43,rt109,rt46,rt6,rt2,rt290,rt6,rt0,rt6,rt4,rt0,rt406,rt0,rt2,rt252,rt161,rt162,rt276,rt42,rt107] [rt5,rt5,rt5,rt5,rt5,rt5,rt49,rt49,rt178,rt1,rt142,rt50,rt50,rt50,rt142,rt50,rt50,rt50,rt142,rt50,rt195,rt42,rt42,rt42,rt107],
quote90 12055 77542600340 6087537359 112063768 2408324 0 0 [rt14,rt14,rt10,rt2,rt9,rt10,rt0,rt46,rt0,rt0,rt290,rt0,rt4,rt0,rt0,rt1,rt406,rt1,rt0,rt252,rt740,rt741,rt276,rt490,rt491] [rt5,rt5,rt5,rt5,rt5,rt5,rt321,rt321,rt178,rt178,rt14,rt31,rt31,rt31,rt761,rt31,rt31,rt31,rt761,rt31,rt1,rt42,rt42,rt490,rt491]]
private theorem success : checkAll pk1_30_26_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_2_0 lg mn ≤ 78623710617617022 := by decide +kernel
theorem cert : Cert pk1_30_26_2_0 vx1 78623710617617022 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_2_0 78623710617617022 ≤ 81486333580337454 := by decide +kernel
end pk1_30_26_2_0_v

namespace pk1_30_26_8_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx5,
vx0,
![171363139447,0,8725520200,0],
![0,78517088088,646522533,0],
vx0,
![0,0,0,1389572973],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2931087252771,746273856293,56380939118,0],
![16907999857001,0,61263181840,764637869],
vx0,
![16982449788805,361068772691,0,5754],
vx12] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx2
  | some i => match i.val with
    | 1 => vx11
    | 3 => vx54
    | 4 => vx54
    | 5 => vx36
    | 7 => vx2
    | 9 => vx2
    | 10 => vx2
    | 12 => vx56
    | 13 => vx2
    | 15 => ![1624163858967,87874613324,15814348403,482125713]
    | 16 => vx68
    | 17 => vx37
    | 18 => vx2
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt2,rt6,rt1,rt0,rt4,rt0,rt256,rt6,rt4,rt690,rt2,rt1,(318710085,751821),rt2,rt0,rt870,rt691,rt2,rt692,rt284,rt285,rt362,rt168,rt169] [rt7,rt7,rt7,rt7,rt7,rt7,rt212,rt212,rt697,rt697,rt250,rt98,rt98,rt98,rt250,rt98,rt98,rt98,rt250,rt98,rt0,rt372,rt372,rt168,rt169],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt2,rt6,rt0,rt2,rt1,rt182,rt125,(304720953,800975),rt2,rt378,(255492803,973950),rt0,rt6,rt1,rt1,rt762,rt392,rt0,rt379,rt138,rt139,rt170,rt78,rt79] [rt7,rt7,rt7,rt7,rt7,rt7,rt105,rt105,rt380,rt380,rt118,rt34,rt34,rt34,rt118,rt34,rt34,rt34,rt118,rt34,rt698,rt176,rt176,rt78,rt79],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt2,rt6,rt2,rt2,rt4,rt182,rt125,rt6,rt0,rt378,rt2,rt1,(305809242,797151),rt0,rt0,rt1,rt392,rt4,rt379,rt138,rt139,rt170,rt78,rt79] [rt7,rt7,rt7,rt7,rt7,rt7,rt105,rt105,rt380,rt380,rt118,rt34,rt34,rt34,rt118,rt34,rt34,rt34,rt118,rt34,rt0,rt176,rt176,rt78,rt79],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt1,rt1,rt0,rt0,rt0,rt32,rt4,rt20,rt2,rt2,rt185,rt0,rt4,rt0,rt1,rt0,rt446,rt1,(246764245,1012955),rt179,rt422,rt423,rt66,rt22,rt307] [rt3,rt3,rt3,rt3,rt3,rt3,rt213,rt213,rt699,rt699,rt447,rt12,rt12,rt12,rt447,rt12,rt12,rt12,rt447,rt12,rt0,rt81,rt81,rt22,rt307],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt1,rt1,rt0,rt1,rt2,rt32,rt4,rt20,rt0,rt4,rt185,rt2,rt2,rt0,rt0,rt6,rt446,rt1,rt4,rt179,rt56,rt57,rt66,rt22,rt30] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt102,rt102,rt59,rt12,rt12,rt12,rt59,rt12,rt12,rt12,rt59,rt12,rt1,rt81,rt81,rt22,rt30],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt4,rt1,rt1,rt2,rt0,rt1,rt1,rt20,rt0,rt6,rt185,rt6,rt2,rt2,rt2,rt0,rt1,rt1,rt2,rt179,rt56,rt57,rt66,rt22,rt30] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt102,rt102,rt59,rt12,rt12,rt12,rt59,rt12,rt12,rt12,rt59,rt12,rt258,rt81,rt81,rt22,rt30],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt0,rt0,rt33,rt0,rt4,rt0,rt2,rt20,rt6,rt1,rt185,rt6,rt0,rt6,rt0,rt0,rt1,rt344,rt2,rt179,rt56,rt57,rt66,rt22,rt30] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt102,rt102,rt59,rt12,rt12,rt12,rt59,rt12,rt12,rt12,rt59,rt12,rt0,rt81,rt81,rt22,rt30],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt1,rt0,rt6,rt2,rt0,rt4,rt1,rt257,rt33,rt0,(129180437,2065439),rt6,rt0,rt33,rt1,rt0,rt0,rt344,rt0,(66629879,4141618),rt56,rt57,rt646,rt22,rt30] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt102,rt102,rt59,rt205,rt205,rt205,rt59,rt205,rt205,rt205,rt59,rt205,rt0,rt675,rt675,rt22,rt30],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt4,rt0,rt4,rt2,rt0,rt9,rt9,rt20,rt9,rt10,rt185,rt9,rt1,rt9,rt10,rt1,rt0,rt4,rt0,rt179,rt56,rt57,rt66,rt22,rt30] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt102,rt14,rt59,rt12,rt12,rt12,rt59,rt12,rt12,rt12,rt59,rt12,rt258,rt81,rt81,rt22,rt30],
quote90 12055 87873830457 4963398278 145085694 1825924 0 0 [rt2,rt2,rt1,rt1,rt1,rt0,rt0,rt511,rt1,rt6,(128501964,2078272),rt6,rt2,rt2,(224878456,1136545),rt0,rt1,rt2,rt0,(66279930,4163400),rt700,rt701,rt763,rt407,rt408] [rt82,rt82,rt82,rt82,rt82,rt82,rt512,rt512,rt1,rt871,rt448,rt206,rt206,rt206,rt448,rt206,rt206,rt206,rt448,rt206,rt4,rt914,rt914,rt407,rt408],
quote90 0 122903019346 0 268141178 929507 0 0 [rt2,rt4,rt9,rt0,rt0,rt4,rt1,rt4,rt1,rt2,rt1,rt1,rt4,rt2,rt0,rt2,rt0,rt0,rt6,(115418329,2329478),rt577,rt578,rt676,rt373,rt374] [rt121,rt0,rt121,rt121,rt0,rt0,rt703,rt703,rt4,rt0,rt449,rt207,rt207,rt207,rt449,rt207,rt207,rt207,rt449,rt207,(229692955,1109357),rt677,rt677,rt373,rt374],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt2,rt1,rt2,rt4,rt4,rt1,rt0,rt20,rt2,rt0,rt185,(323274894,735782),rt0,rt6,rt2,rt0,rt1,rt1,rt2,rt179,rt426,rt427,rt66,rt22,rt308] [rt3,rt3,rt3,rt3,rt3,rt3,rt214,rt214,rt764,rt764,rt450,rt12,rt12,rt12,rt450,rt12,rt12,rt12,rt450,rt12,rt0,rt81,rt81,rt22,rt308],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt1,rt0,rt6,rt4,rt0,rt0,rt1,rt20,rt6,rt4,rt185,rt2,rt1,rt2,rt0,rt2,rt446,rt344,rt2,rt179,rt56,rt57,rt66,rt22,rt30] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt102,rt102,rt59,rt12,rt12,rt12,rt59,rt12,rt12,rt12,rt59,rt12,rt0,rt81,rt81,rt22,rt30],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt9,rt14,rt14,rt2,rt9,rt0,rt0,rt14,rt0,rt0,rt185,rt2,rt4,rt2,rt0,rt1,rt0,rt1,rt2,rt179,rt56,rt57,rt4,rt22,rt30] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt102,rt102,rt59,rt12,rt12,rt12,rt59,rt12,rt12,rt12,rt59,rt12,rt258,rt81,rt81,rt22,rt30]]
private theorem success : checkAll pk1_30_26_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_8_0 lg mn ≤ 84400040521064688 := by decide +kernel
theorem cert : Cert pk1_30_26_8_0 vx1 84400040521064688 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_8_0 84400040521064688 ≤ 87372860691530024 := by decide +kernel
end pk1_30_26_8_0_v

namespace pk1_30_2_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx5,
vx0,
![593634925472,0,10558173849,0],
vx0,
![418457047558,147115405142,0,0],
vx51,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2355132335189,643006053091,29726857113,0],
![17780971077001,0,93665447117,738427791],
vx0,
![17700784218660,377166625382,1572088163,0],
![24830758742341,233837598933,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx30
  | some i => match i.val with
    | 1 => ![635935335963,51513251478,12004901499,249721277]
    | 3 => ![585363824750,51513496085,11046669506,249721296]
    | 4 => ![585363824750,51513496085,11046669506,249721296]
    | 5 => ![1240277826964,87647904617,15551151621,488401361]
    | 7 => vx30
    | 9 => vx30
    | 10 => vx30
    | 12 => ![1032521267965,87647904617,15947328981,488401361]
    | 13 => vx30
    | 15 => ![1624141257966,87830933696,15815019418,483334926]
    | 16 => ![2271035278582,121684695154,29681063398,399557401]
    | 17 => ![1211761180966,87647904617,15551151621,488401361]
    | 18 => vx30
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt1,rt6,rt0,rt0,rt4,rt2,rt256,rt6,rt0,rt767,rt0,rt0,rt2,rt0,rt0,rt0,rt0,rt0,rt768,rt390,rt560,(168028744,1557156),rt678,rt210] [rt7,rt7,rt7,rt7,rt7,rt7,rt212,rt212,rt714,rt714,rt292,rt122,rt122,rt122,rt292,rt122,rt122,rt122,rt292,rt122,rt391,rt856,rt856,rt678,rt210],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt2,rt6,rt4,rt0,rt124,rt182,rt125,rt6,rt1,rt410,(324579782,731197),rt1,(324579793,731197),rt0,rt0,rt0,rt1,rt4,rt411,rt189,rt309,rt857,rt68,rt103] [rt7,rt7,rt7,rt7,rt7,rt7,rt105,rt105,rt386,rt386,rt143,rt13,rt13,rt13,rt143,rt13,rt13,rt13,rt143,rt13,rt190,rt503,rt503,rt68,rt103],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt0,rt6,rt4,rt2,rt124,rt0,rt125,rt33,rt2,rt410,rt2,rt1,rt6,rt1,rt2,(174050027,1499669),rt4,rt1,rt411,rt189,rt309,rt857,rt68,rt103] [rt7,rt7,rt7,rt7,rt7,rt7,rt105,rt105,rt386,rt386,rt143,rt13,rt13,rt13,rt143,rt13,rt13,rt13,rt143,rt13,rt190,rt503,rt503,rt68,rt103],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt1,rt0,rt1,rt0,rt0,rt32,rt0,rt20,rt0,rt2,rt224,rt2,rt0,rt1,rt0,rt1,rt393,rt1,rt6,rt180,rt561,rt807,rt277,rt858,rt351] [rt3,rt3,rt3,rt3,rt3,rt3,rt213,rt213,rt1,rt88,rt520,rt39,rt39,rt39,rt520,rt39,rt39,rt39,rt520,rt39,rt562,rt64,rt64,rt858,rt351],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt1,rt0,rt0,rt0,rt0,rt32,rt1,rt20,rt2,rt0,rt224,rt0,rt0,rt1,rt0,rt2,rt393,rt0,rt2,rt180,rt73,rt151,rt277,rt64,rt35] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt88,rt88,rt67,rt17,rt17,rt17,rt67,rt17,rt17,rt17,rt67,rt17,rt74,rt64,rt64,rt64,rt35],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt1,rt0,rt0,rt0,rt0,rt32,rt0,rt20,rt1,rt6,rt4,rt6,rt0,rt2,rt2,rt6,rt393,rt2,rt4,rt180,rt73,rt151,rt277,rt64,rt35] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt88,rt88,rt67,rt17,rt17,rt17,rt67,rt17,rt17,rt17,rt67,rt17,rt74,rt64,rt64,rt64,rt35],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt0,rt1,rt33,rt0,rt2,rt32,rt0,rt20,rt2,rt4,rt224,rt33,rt2,rt2,rt1,rt1,rt0,rt1,rt0,rt180,rt73,rt151,rt277,rt64,rt35] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt88,rt88,rt67,rt17,rt17,rt17,rt67,rt17,rt17,rt17,rt67,rt17,rt74,rt64,rt64,rt64,rt35],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt1,rt2,rt9,rt4,rt0,rt4,rt0,rt257,rt2,rt1,rt9,rt0,rt4,rt1,rt10,rt0,rt9,rt9,rt9,(69751277,3947332),rt73,rt151,(169759618,1537390),rt64,rt35] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt1,rt769,rt67,rt17,rt17,rt17,rt9,rt17,rt17,rt17,rt9,rt17,rt74,rt859,rt859,rt64,rt35],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt1,rt6,rt1,rt4,rt0,rt0,rt20,rt6,rt0,rt224,rt33,rt0,rt6,rt0,rt0,rt0,rt2,rt2,rt180,rt73,rt151,rt277,rt64,rt35] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt88,rt88,rt67,rt17,rt17,rt17,rt67,rt17,rt17,rt17,rt67,rt17,rt74,rt64,rt64,rt64,rt35],
quote90 12055 87830146096 4965497717 145091848 1825832 0 0 [rt1,rt2,rt2,rt2,rt0,rt1,rt0,(108321996,2497540),rt0,rt6,(134557075,1984473),rt0,rt1,rt0,rt2,rt2,rt0,rt1,rt0,(69403093,3969004),(52835536,5256267),(92362975,2950788),(169609777,1539101),rt404,rt688] [rt249,rt249,rt249,rt249,rt249,rt249,rt866,rt866,(157923243,1672557),(157923243,1672557),(138806184,1920486),rt316,rt316,rt316,(138806184,1920486),rt316,rt316,rt316,(138806184,1920486),rt316,(129262702,2064200),(119334965,2254279),(119334965,2254279),rt404,rt688],
quote90 1413 121683910002 4958077 250671290 990891 0 0 [rt0,rt0,rt6,rt1,rt2,rt6,rt2,(203294901,1258429),rt6,rt6,rt0,rt2,rt2,rt6,rt2,rt0,rt2,rt2,rt1,(105892682,2555462),rt564,rt809,(185313111,1406384),rt860,rt861] [rt128,rt128,rt128,rt128,rt128,rt128,rt716,rt716,(240953447,1045768),(240953447,1045768),rt894,rt209,rt209,rt209,rt894,rt209,rt209,rt209,rt894,rt209,rt565,rt862,rt862,rt860,rt861],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt2,rt0,rt0,rt1,rt0,rt32,rt0,rt20,rt0,rt1,rt224,rt0,rt2,rt1,rt2,rt1,rt393,rt0,rt1,rt180,rt566,rt813,rt277,rt863,rt352] [rt3,rt3,rt3,rt3,rt3,rt3,rt214,rt214,rt88,rt88,rt454,rt39,rt39,rt39,rt454,rt39,rt39,rt39,rt454,rt39,rt567,rt64,rt64,rt863,rt352],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt1,rt2,rt6,rt0,rt0,rt1,rt2,rt20,rt6,rt1,rt224,rt2,rt0,rt6,rt2,rt0,rt393,rt0,rt4,rt180,rt73,rt151,rt277,rt64,rt35] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt88,rt88,rt67,rt17,rt17,rt17,rt67,rt17,rt17,rt17,rt67,rt17,rt74,rt64,rt64,rt64,rt35],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt4,rt10,rt9,rt2,rt10,rt14,rt1,rt20,rt2,rt1,rt224,rt0,rt9,rt0,rt0,rt1,rt1,rt1,rt0,rt180,rt73,rt151,rt277,rt64,rt35] [rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt88,rt88,rt10,rt17,rt17,rt17,rt67,rt17,rt17,rt17,rt14,rt17,rt74,rt64,rt64,rt64,rt35]]
private theorem success : checkAll pk1_30_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_2_0_0 lg mn ≤ 87801158342248253 := by decide +kernel
theorem cert : Cert pk1_30_2_0_0 vx1 87801158342248253 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_2_0_0 87801158342248253 ≤ 90773978512713589 := by decide +kernel
end pk1_30_2_0_0_v

namespace pk1_30_2_2_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx6,
vx0,
![1233040152786,0,11830899597,0],
![0,132036614520,0,0],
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
![2355132335189,643006053091,29480770474,0],
![17780971077000,0,93745441674,759342426],
vx0,
![17700784218660,377166625382,1738180245,0],
![24830758742341,223213452432,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![834875209748,77543387789,14326504496,532028672]
  | some i => match i.val with
    | 1 => ![635935335964,51513247379,12004901771,249721244]
    | 3 => ![585363824750,51513496086,11046669345,249721296]
    | 4 => ![585363824750,51513496086,11046669345,249721296]
    | 5 => ![888100506877,77543387789,14326504496,532028672]
    | 7 => vx41
    | 9 => vx41
    | 10 => vx41
    | 12 => vx41
    | 13 => ![760936716008,77543387789,14326504496,532028672]
    | 15 => ![1266050518878,78077086001,14980594143,519469887]
    | 16 => ![1776371819588,106278521525,25912336553,456122507]
    | 17 => ![940742580877,77543387789,14326504497,532028672]
    | 18 => vx41
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt6,rt2,rt265,rt266,rt507,rt508,rt2,rt0,rt767,rt2,rt0,rt6,rt4,rt2,rt0,rt0,rt2,rt768,rt390,rt560,(167840645,1559304),rt678,rt210] [rt8,rt8,rt8,rt8,rt8,rt8,rt317,rt317,rt1,rt1,rt292,rt122,rt122,rt122,rt292,rt122,rt122,rt122,rt292,rt122,rt391,(118090229,2278178),(118090229,2278178),rt678,rt210],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt466,rt211,rt134,rt135,rt131,rt289,rt278,rt6,rt0,rt410,rt6,rt0,rt6,rt4,rt0,rt1,rt0,rt2,rt411,rt189,rt309,(166755444,1571697),rt68,rt103] [rt8,rt8,rt8,rt8,rt8,rt8,rt99,rt99,rt521,rt521,rt143,rt13,rt13,rt13,rt143,rt13,rt13,rt13,rt143,rt13,rt190,rt915,rt915,rt68,rt103],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt0,rt1,rt2,rt134,rt135,rt131,rt289,rt278,rt2,rt2,rt410,(324579782,731197),rt2,rt2,rt2,rt1,(174050027,1499669),rt0,rt0,rt411,rt189,rt309,(166755444,1571697),rt68,rt103] [rt8,rt8,rt8,rt8,rt8,rt8,rt99,rt99,rt521,rt521,rt143,rt13,rt13,rt13,rt143,rt13,rt13,rt13,rt143,rt13,rt190,rt915,rt915,rt68,rt103],
quote90 12055 77542600340 5715895589 119208089 2256715 0 0 [rt1,rt1,rt0,rt1,rt2,rt268,rt1,rt46,rt0,rt2,rt387,rt1,rt2,rt2,rt2,rt0,rt599,rt2,rt2,rt255,rt820,(90535076,3014098),rt457,(119536432,2250411),rt468] [rt5,rt5,rt5,rt5,rt5,rt5,rt318,rt318,rt1,rt261,rt717,rt31,rt31,rt31,rt717,rt31,rt31,rt31,rt717,rt31,rt821,rt156,rt156,(119536432,2250411),rt468],
quote90 12055 77542600340 5920516119 96404311 2820451 0 0 [rt1,rt1,rt2,rt1,rt0,rt43,rt0,rt46,rt0,rt1,rt4,rt2,rt4,rt2,rt0,rt2,rt599,rt0,rt0,rt255,rt218,rt286,rt457,rt156,rt104] [rt5,rt5,rt5,rt5,rt5,rt5,rt49,rt49,rt261,rt1,rt160,rt52,rt52,rt52,rt160,rt52,rt52,rt52,rt160,rt52,rt219,rt156,rt156,rt156,rt104],
quote90 12055 77542600340 5686091317 96404311 2820451 0 0 [rt1,rt0,rt6,rt187,rt84,rt43,rt109,rt46,rt6,rt4,rt387,rt33,rt1,rt6,rt0,rt1,rt1,rt1,rt0,rt255,rt218,rt286,rt457,rt156,rt104] [rt5,rt5,rt5,rt5,rt5,rt5,rt49,rt49,rt261,rt261,rt160,rt52,rt52,rt52,rt160,rt52,rt52,rt52,rt160,rt52,rt219,rt156,rt156,rt156,rt104],
quote90 12055 77542600340 6025062481 96404311 2820451 0 0 [rt2,rt0,rt1,rt4,rt1,rt43,rt109,rt46,rt6,(297243181,827250),rt387,rt2,rt1,rt0,(233548215,1087586),rt0,rt599,rt2,rt1,rt255,rt218,rt286,rt457,rt156,rt104] [rt5,rt5,rt5,rt5,rt5,rt5,rt49,rt49,rt261,rt261,rt160,rt52,rt52,rt52,rt160,rt52,rt52,rt52,rt160,rt52,rt219,rt156,rt156,rt156,rt104],
quote90 12055 77542600340 5545853952 96404311 2820451 0 0 [rt9,rt0,rt4,rt1,rt0,rt14,rt0,rt46,rt1,rt4,rt387,rt0,rt10,rt2,rt4,rt1,rt10,rt9,rt10,rt255,rt218,rt286,rt457,rt156,rt104] [rt5,rt5,rt5,rt5,rt5,rt5,rt49,rt49,rt261,rt261,rt160,rt52,rt52,rt52,rt160,rt52,rt52,rt52,rt9,rt52,rt219,rt156,rt156,rt156,rt104],
quote90 12055 77542600340 6087537359 102139133 2654208 0 0 [rt2,rt1,rt6,rt232,rt84,rt361,rt109,rt46,rt6,rt4,rt387,rt33,rt1,rt2,rt0,rt2,rt599,rt0,rt0,rt255,rt822,(90022319,3031858),rt457,(119157868,2257679),rt469] [rt5,rt5,rt5,rt5,rt5,rt5,rt319,rt319,rt261,rt261,rt718,rt336,rt336,rt336,rt718,rt336,rt336,rt336,rt718,rt336,rt823,rt156,rt156,(119157868,2257679),rt469],
quote90 12055 78076300108 5434260628 137436572 1941111 0 0 [rt0,rt0,rt0,rt4,rt0,rt0,rt0,(102606756,2640653),rt1,(304676018,801133),(136793304,1950798),rt6,rt0,rt1,(239388301,1054607),rt1,rt1,rt0,rt0,(70556516,3902549),(52058537,5337927),(92059069,2961314),(169918054,1535581),(120661585,2228808),rt642] [rt237,rt237,rt237,rt237,rt237,rt237,rt868,rt868,(160547814,1642585),(160547814,1642585),(141113030,1885748),rt322,rt322,rt322,(141113030,1885748),rt322,rt322,rt322,(141113030,1885748),rt322,(129705592,2057531),(119551864,2250114),(119551864,2250114),(120661585,2228808),rt642],
quote90 12055 106277732654 904814470 237727788 1063984 0 0 [rt2,rt0,rt1,rt0,rt0,rt1,rt1,(177481705,1471247),rt0,rt0,rt0,rt0,rt1,rt0,rt2,rt1,rt0,rt0,rt2,(99324259,2735807),rt824,(94116816,2890044),(182298283,1431354),(122180806,2199638),(134159904,1990454)] [rt191,rt191,rt191,rt191,rt4,rt191,rt896,rt896,rt0,rt0,rt1,rt337,rt337,rt337,rt0,rt337,rt337,rt337,(182094728,1433040),rt337,(150873752,1753059),(128262416,2082871),(128262416,2082871),(122180806,2199638),(134159904,1990454)],
quote90 12055 77542600340 5872977722 126274145 2121046 0 0 [rt0,rt0,rt6,rt232,rt84,rt343,rt109,rt46,rt33,rt2,rt387,rt6,rt0,rt6,rt2,rt0,rt4,rt1,rt0,rt255,rt826,(90747343,3006746),rt457,(119693147,2247402),rt470] [rt5,rt5,rt5,rt5,rt5,rt5,rt320,rt320,rt261,rt4,rt719,rt31,rt31,rt31,rt719,rt31,rt31,rt31,rt719,rt31,rt827,rt156,rt156,(119693147,2247402),rt470],
quote90 12055 77542600340 6087537359 96404311 2820451 0 0 [rt2,rt2,rt6,rt187,rt0,rt43,rt109,rt46,rt2,rt1,rt387,rt2,rt2,rt33,rt1,rt1,rt4,rt1,rt1,rt255,rt218,rt286,rt457,rt156,rt104] [rt5,rt5,rt5,rt5,rt5,rt5,rt49,rt49,rt261,rt1,rt160,rt52,rt52,rt52,rt160,rt52,rt52,rt52,rt160,rt52,rt219,rt156,rt156,rt156,rt104],
quote90 12055 77542600340 6087537359 112063768 2408324 0 0 [rt9,rt10,rt4,rt2,rt1,rt4,rt0,rt46,rt2,rt1,rt10,rt0,rt4,rt0,rt2,rt2,rt1,rt4,rt1,rt255,rt828,(90320458,3021532),rt457,(119377982,2253453),rt471] [rt5,rt5,rt5,rt5,rt5,rt5,rt321,rt321,rt261,rt1,(128600596,2076378),rt31,rt31,rt31,(128600596,2076378),rt31,rt31,rt31,rt9,rt31,rt830,rt156,rt156,(119377982,2253453),rt471]]
private theorem success : checkAll pk1_30_2_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_2_2_0 lg mn ≤ 80531531651528405 := by decide +kernel
theorem cert : Cert pk1_30_2_2_0 vx1 80531531651528405 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_2_2_0 80531531651528405 ≤ 83394154614248837 := by decide +kernel
end pk1_30_2_2_0_v

namespace pk1_30_30_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx69,
vx0,
![628637229725,0,8297567832,0],
![0,139319495317,0,0],
vx0,
![0,0,0,1556500787],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2726468742593,685985116019,41789631174,0],
![17256144161001,0,77342994332,638671307],
vx0,
![16624797967360,371259946359,1572108253,0],
vx59] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1032521267966,87647904617,15551151468,488400659]
  | some i => match i.val with
    | 1 => ![635935335964,51513251478,12004901532,249721277]
    | 3 => ![585363814151,51513481146,11046669444,249721277]
    | 4 => ![585363814151,51513481146,11046669444,249721277]
    | 5 => ![1240277826965,87647904617,15551151534,488400659]
    | 7 => vx42
    | 9 => vx42
    | 10 => vx42
    | 12 => ![1032521267966,87647904617,15947329309,488400659]
    | 13 => vx42
    | 15 => ![1624163858967,87874613324,15814348774,482125659]
    | 16 => ![2162855533965,127391731159,31582782494,400068739]
    | 17 => ![1211761180967,87647904617,15551151520,488400659]
    | 18 => vx42
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt2,rt6,rt1,rt0,rt4,rt0,rt256,rt2,rt0,(115900658,2320217),rt4,rt1,rt2,(202826170,1261335),rt0,(164612536,1596168),rt0,rt2,(59780309,4632241),rt357,rt358,(160644503,1641481),rt215,rt188] [rt7,rt7,rt7,rt7,rt7,rt7,rt712,rt712,rt4,(136027088,1962336),(108620962,2490411),rt611,rt611,rt611,(108620962,2490411),rt611,rt611,rt611,(108620962,2490411),rt611,rt359,rt902,rt902,rt215,rt188],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt2,rt6,rt0,rt2,rt1,rt182,rt125,rt2,(247253394,1010192),(111011717,2433408),rt2,rt0,rt0,(194270525,1332196),rt1,(157668824,1675462),rt0,rt0,(57258645,4841832),rt166,rt167,rt903,rt106,rt87] [rt7,rt7,rt7,rt7,rt7,rt7,rt383,rt383,rt916,rt916,rt723,rt100,rt100,rt100,rt723,rt100,rt100,rt100,rt723,rt100,rt235,rt525,rt525,rt106,rt87],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt2,rt6,rt2,rt2,rt4,rt182,rt125,rt2,(247253394,1010192),(111011717,2433408),rt1,rt1,rt6,(194270525,1332196),rt0,rt1,(176649771,1478137),rt4,(57258645,4841832),rt166,rt167,rt903,rt106,rt87] [rt7,rt7,rt7,rt7,rt7,rt7,rt383,rt383,rt916,rt916,rt723,rt100,rt100,rt100,rt723,rt100,rt100,rt100,rt723,rt100,rt235,rt525,rt525,rt106,rt87],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt1,rt1,rt0,rt0,rt0,rt32,rt4,rt20,rt2,rt2,rt528,rt0,rt4,rt0,rt1,rt0,(172816771,1509883),rt1,(236125880,1073030),rt529,rt627,rt628,rt341,rt397,rt354] [rt3,rt3,rt3,rt3,rt3,rt3,rt385,rt385,rt342,rt342,rt724,rt51,rt51,rt51,rt724,rt51,rt51,rt51,rt724,rt51,rt789,rt27,rt27,rt397,rt354],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt1,rt1,rt0,rt1,rt2,rt32,rt4,rt20,rt0,rt4,rt528,rt2,rt2,rt0,rt0,rt6,(172816771,1509883),rt1,rt2,rt529,rt90,rt91,rt341,rt27,rt36] [rt3,rt3,rt3,rt3,rt3,rt3,rt101,rt101,rt342,rt342,rt225,rt77,rt77,rt77,rt225,rt77,rt77,rt77,rt225,rt77,rt112,rt27,rt27,rt27,rt36],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt4,rt1,rt1,rt2,rt0,rt1,rt1,rt20,rt0,rt6,rt528,rt0,rt2,rt1,rt2,rt0,rt1,rt1,rt2,rt529,rt90,rt91,rt341,rt27,rt36] [rt3,rt3,rt3,rt3,rt3,rt3,rt101,rt101,rt342,rt342,rt225,rt77,rt77,rt77,rt225,rt77,rt77,rt77,rt225,rt77,rt112,rt27,rt27,rt27,rt36],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt0,rt0,rt33,rt0,rt4,rt0,rt2,rt20,rt2,rt2,rt528,rt0,rt0,rt0,(212934959,1203991),rt0,rt1,(192739923,1344873),rt2,rt529,rt90,rt91,rt341,rt27,rt36] [rt3,rt3,rt3,rt3,rt3,rt3,rt101,rt101,rt342,rt342,rt225,rt77,rt77,rt77,rt225,rt77,rt77,rt77,rt225,rt77,rt112,rt27,rt27,rt27,rt36],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt1,rt0,rt6,rt2,rt0,rt4,rt1,rt257,rt2,rt6,(123698422,2170500),rt0,rt0,rt2,rt2,rt0,rt0,(192739923,1344873),rt0,(63802314,4331953),rt90,rt91,(162375378,1621715),rt27,rt36] [rt3,rt3,rt3,rt3,rt3,rt3,rt101,rt101,(145178955,1824520),(145178955,1824520),rt225,rt77,rt77,rt77,rt225,rt77,rt77,rt77,rt225,rt77,rt112,rt904,rt904,rt27,rt36],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt4,rt0,rt4,rt2,rt0,rt9,rt9,rt20,rt9,rt10,rt528,rt9,rt1,rt9,rt10,rt1,rt0,rt4,rt0,rt529,rt90,rt91,rt341,rt27,rt36] [rt3,rt3,rt3,rt3,rt3,rt3,rt101,rt101,rt4,rt14,rt14,rt77,rt77,rt77,rt14,rt77,rt77,rt77,rt225,rt77,rt112,rt27,rt27,rt27,rt36],
quote90 12055 87873830457 4963398278 145085694 1825924 0 0 [rt2,rt2,rt1,rt1,rt1,rt0,rt0,rt511,rt1,rt6,(123019949,2183527),rt0,rt2,rt2,(215284930,1190720),rt0,rt1,rt2,rt0,(63452364,4356590),(51347277,5414777),(89664636,3044246),(162224777,1623435),rt905,rt906] [rt82,rt82,rt82,rt82,rt82,rt82,rt893,rt893,(144382663,1836511),(144382663,1836511),(126904744,2108939),rt334,rt334,rt334,(126904744,2108939),rt334,rt334,rt334,(126904744,2108939),rt334,rt4,rt907,rt907,rt905,rt906],
quote90 0 127390948846 0 289750228 853578 0 0 [rt2,rt4,rt9,rt0,rt0,rt4,rt1,rt4,rt1,rt2,rt1,rt1,rt4,rt2,rt0,rt2,rt0,rt0,rt6,(104948244,2577980),rt631,rt632,(180082573,1449705),rt908,rt909] [rt145,rt0,rt145,rt145,rt0,rt0,(149321899,1770781),(149321899,1770781),rt4,rt0,(192694138,1345252),rt612,rt612,rt612,(192694138,1345252),rt612,rt612,rt612,rt0,rt612,rt0,rt910,rt910,rt908,rt909],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt2,rt1,rt2,rt4,rt4,rt1,rt0,rt20,rt1,rt6,rt528,rt2,rt0,rt0,(212934959,1203991),rt0,rt1,rt1,rt2,rt529,rt636,rt637,rt341,rt398,rt355] [rt3,rt3,rt3,rt3,rt3,rt3,rt385,rt385,rt342,rt342,rt724,rt51,rt51,rt51,rt724,rt51,rt51,rt51,rt724,rt51,rt792,rt27,rt27,rt398,rt355],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt1,rt0,rt6,rt4,rt0,rt0,rt1,rt20,rt0,rt0,rt528,rt1,rt1,rt1,(212934959,1203991),rt2,(172816771,1509883),rt0,rt2,rt529,rt90,rt91,rt341,rt27,rt36] [rt3,rt3,rt3,rt3,rt3,rt3,rt101,rt101,rt342,rt342,rt225,rt77,rt77,rt77,rt225,rt77,rt77,rt77,rt225,rt77,rt112,rt27,rt27,rt27,rt36],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt9,rt14,rt14,rt2,rt9,rt0,rt0,rt14,rt0,rt0,rt528,rt2,rt4,rt2,rt0,rt1,rt0,rt1,rt2,rt529,rt90,rt91,rt4,rt27,rt36] [rt3,rt3,rt3,rt3,rt3,rt3,rt101,rt101,rt342,rt342,rt225,rt77,rt77,rt77,rt225,rt77,rt77,rt77,rt225,rt77,rt112,rt27,rt27,rt27,rt36]]
private theorem success : checkAll pk1_30_30_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_0_0 lg mn ≤ 85376712448565878 := by decide +kernel
theorem cert : Cert pk1_30_30_0_0 vx1 85376712448565878 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_0_0 85376712448565878 ≤ 88349532619031214 := by decide +kernel
end pk1_30_30_0_0_v

namespace pk1_30_30_10_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![151524193602,37121422081,0,373270624],
vx0,
![379829594280,0,9570285972,0],
vx0,
![0,91660976449,0,0],
![0,0,0,1404010669],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2987500060239,743993768161,60041531777,0],
![16907999857000,0,58677071690,666045510],
vx0,
![17026905558652,565710591666,0,5754],
![24237805783349,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![834875124878,77543387789,14326504858,532029142]
  | some i => match i.val with
    | 1 => ![635935335965,51513247379,12004901819,249721244]
    | 3 => ![585363812853,51513487354,11046669256,249721276]
    | 4 => ![585363812853,51513487354,11046669256,249721276]
    | 5 => ![888100506878,77543387789,14326504858,532029142]
    | 7 => vx43
    | 9 => vx43
    | 10 => vx43
    | 12 => vx43
    | 13 => ![760936548762,77543387789,14326504858,532029142]
    | 15 => ![1266441862879,78221676128,14968968571,516710612]
    | 16 => ![1545057033878,171161543271,29978680373,463766448]
    | 17 => ![940742580878,77543387789,14326504858,532029142]
    | 18 => vx43
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt6,rt388,rt265,rt266,rt507,rt508,rt1,rt6,(115900619,2320218),rt0,rt1,rt0,(202826102,1261335),rt1,(164612481,1596168),rt4,rt1,(59780289,4632243),rt284,rt285,rt362,rt168,rt169] [rt8,rt8,rt8,rt8,rt8,rt8,(56099153,4944122),(56099153,4944122),rt4,(136027059,1962337),rt713,rt333,rt333,rt333,rt713,rt333,rt333,rt333,rt713,rt333,rt1,rt372,rt372,rt168,rt169],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt466,rt211,rt134,rt135,rt131,rt289,rt278,rt1,(247253307,1010193),rt888,rt0,rt1,rt2,rt889,rt1,rt890,(132432114,2016472),rt1,rt891,rt138,rt139,rt170,rt78,rt79] [rt8,rt8,rt8,rt8,rt8,rt8,rt34,rt34,rt917,rt917,rt384,rt100,rt100,rt100,rt384,rt100,rt100,rt100,rt384,rt100,rt1,rt176,rt176,rt78,rt79],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt2,rt211,rt134,rt135,rt131,rt289,rt278,rt0,rt2,rt888,rt2,rt0,rt2,rt889,rt0,rt890,(132432114,2016472),rt0,rt891,rt138,rt139,rt170,rt78,rt79] [rt8,rt8,rt8,rt8,rt8,rt8,rt34,rt34,rt917,rt917,rt384,rt100,rt100,rt100,rt384,rt100,rt100,rt100,rt384,rt100,rt1,rt176,rt176,rt78,rt79],
quote90 12055 77542600340 5715895589 119208089 2256715 0 0 [rt2,rt2,rt4,rt0,rt0,rt268,rt0,rt46,rt2,rt0,rt458,rt1,rt4,rt0,rt0,rt6,rt918,(164555304,1596821),(236601830,1070342),rt459,rt746,rt747,rt129,rt45,rt492] [rt5,rt5,rt5,rt5,rt5,rt5,(71727918,3838604),(71727918,3838604),rt262,rt262,(97933907,2776110),rt157,rt157,rt157,(97933907,2776110),rt157,rt157,rt157,(97933907,2776110),rt157,(193406219,1339354),rt65,rt65,rt45,rt492],
quote90 12055 77542600340 5920516119 96404311 2820451 0 0 [rt0,rt0,rt0,rt0,rt0,rt43,rt109,rt46,rt0,rt1,rt458,rt0,rt2,rt0,rt2,rt9,rt918,rt919,(233476439,1087992),rt459,rt163,rt164,rt129,rt45,rt108] [rt5,rt5,rt5,rt5,rt5,rt5,rt412,rt412,rt262,rt262,rt293,rt123,rt123,rt123,rt293,rt123,rt123,rt123,rt293,rt123,rt0,rt65,rt65,rt45,rt108],
quote90 12055 77542600340 5686091317 96404311 2820451 0 0 [rt1,rt2,rt0,rt4,rt1,rt43,rt0,rt46,rt0,rt6,rt458,rt4,rt1,rt0,rt2,rt2,rt918,rt919,rt0,rt459,rt163,rt164,rt129,rt45,rt108] [rt5,rt5,rt5,rt5,rt5,rt5,rt412,rt412,rt262,rt262,rt293,rt123,rt123,rt123,rt293,rt123,rt123,rt123,rt293,rt123,rt0,rt65,rt65,rt45,rt108],
quote90 12055 77542600340 6025062481 96404311 2820451 0 0 [rt0,rt0,rt6,rt187,rt84,rt43,rt109,rt46,rt1,(271554390,917514),rt458,rt1,rt0,rt1,rt0,rt0,rt4,rt919,rt1,rt459,rt163,rt164,rt129,rt45,rt108] [rt5,rt5,rt5,rt5,rt5,rt5,rt412,rt412,rt4,rt262,rt293,rt123,rt123,rt123,rt293,rt123,rt123,rt123,rt293,rt123,rt401,rt65,rt65,rt45,rt108],
quote90 12055 77542600340 5545853952 96404311 2820451 0 0 [rt1,rt0,rt6,rt0,rt84,rt43,rt109,rt46,rt0,rt0,rt458,rt2,rt1,rt2,(213364165,1201567),rt0,rt0,rt919,rt1,rt459,rt163,rt164,rt129,rt45,rt108] [rt5,rt5,rt5,rt5,rt5,rt5,rt412,rt412,rt262,rt262,rt293,rt123,rt123,rt123,rt293,rt123,rt123,rt123,rt293,rt123,rt0,rt65,rt65,rt45,rt108],
quote90 12055 77542600340 6087537359 102139133 2654208 0 0 [rt1,rt0,rt0,rt2,rt4,rt361,rt10,rt46,rt14,rt14,rt458,rt4,rt1,rt14,rt14,rt6,rt14,(149813393,1765168),rt0,rt459,rt748,rt749,rt129,rt45,rt494] [rt5,rt5,rt5,rt5,rt5,rt5,(62954376,4391648),(62954376,4391648),rt262,rt262,(89160364,3061712),rt157,rt157,rt157,(89160364,3061712),rt157,rt157,rt157,(89160364,3061712),rt157,rt0,rt65,rt65,rt45,rt494],
quote90 12055 78220890194 5427311731 137329917 1942717 0 0 [rt0,rt1,rt0,rt0,rt0,rt1,rt0,rt758,rt0,rt2,(125200247,2141665),rt1,rt4,rt0,rt2,rt1,(177820649,1468439),rt1,rt0,(64576939,4277420),rt750,rt751,rt840,rt495,rt496] [rt96,rt96,rt96,rt96,rt96,rt96,(78783967,3482198),(78783967,3482198),(146941592,1797977),rt4,(124037224,2163995),rt613,rt613,rt613,(124037224,2163995),rt613,rt613,rt613,(124037224,2163995),rt613,rt0,rt672,rt672,rt495,rt496],
quote90 0 171160762452 0 202924386 1260521 0 0 [rt2,rt1,rt10,rt2,rt0,rt1,rt0,rt1,rt0,rt0,rt4,rt1,rt0,rt0,rt0,rt2,rt0,rt2,rt4,(104076180,2598773),rt752,rt753,rt842,rt497,rt498] [rt245,rt245,rt0,rt245,rt1,rt1,(117054024,2298073),(117054024,2298073),rt1,rt2,(143260013,1853417),rt614,rt614,rt614,(143260013,1853417),rt614,rt614,rt614,rt4,rt614,(222237807,1151457),rt673,rt673,rt497,rt498],
quote90 12055 77542600340 5872977722 126274145 2121046 0 0 [rt2,rt0,rt6,rt2,rt84,rt343,rt109,rt46,rt4,rt2,rt458,rt2,rt2,rt2,(213364165,1201567),rt1,rt918,rt1,rt0,rt459,rt754,rt755,rt129,rt45,rt499] [rt5,rt5,rt5,rt5,rt5,rt5,(75359912,3644619),(75359912,3644619),rt262,rt262,(101565900,2670825),rt157,rt157,rt157,(101565900,2670825),rt157,rt157,rt157,(101565900,2670825),rt157,rt1,rt65,rt65,rt45,rt499],
quote90 12055 77542600340 6087537359 96404311 2820451 0 0 [rt2,rt2,rt2,rt187,rt2,rt43,rt109,rt46,rt0,rt6,rt458,rt0,rt2,rt4,rt2,rt0,rt4,rt4,rt2,rt459,rt163,rt164,rt129,rt45,rt108] [rt5,rt5,rt5,rt5,rt5,rt5,rt412,rt412,rt262,rt262,rt293,rt123,rt123,rt123,rt293,rt123,rt123,rt123,rt293,rt123,rt0,rt65,rt65,rt45,rt108],
quote90 12055 77542600340 6087537359 112063768 2408324 0 0 [rt4,rt14,rt14,rt1,rt14,rt9,rt0,rt46,rt4,rt0,rt458,rt1,rt9,rt0,rt2,rt2,rt1,(158384982,1667284),rt0,rt459,rt756,rt757,rt129,rt45,rt500] [rt5,rt5,rt5,rt5,rt5,rt5,(68055696,4052870),(68055696,4052870),rt262,rt262,(94261684,2885026),rt157,rt157,rt157,(94261684,2885026),rt157,rt157,rt157,(94261684,2885026),rt157,rt4,rt65,rt65,rt45,rt500]]
private theorem success : checkAll pk1_30_30_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_10_0 lg mn ≤ 76735455275935297 := by decide +kernel
theorem cert : Cert pk1_30_30_10_0 vx1 76735455275935297 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_10_0 76735455275935297 ≤ 79598078238655729 := by decide +kernel
end pk1_30_30_10_0_v

namespace pk1_30_30_12_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx44,
vx0,
![67664035122,5495329965,4850705413,0],
![0,120736496133,0,0],
vx0,
![0,0,0,2132751588],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3168467879911,461199682675,122165458278,184209743],
vx67,
vx61,
vx45,
vx12] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx2
  | some i => match i.val with
    | 1 => vx11
    | 3 => vx55
    | 4 => vx55
    | 5 => vx36
    | 7 => vx2
    | 9 => vx2
    | 10 => vx2
    | 12 => vx56
    | 13 => vx2
    | 15 => ![1624163858967,87874619712,15814348403,482124979]
    | 16 => ![1997651909951,133728493577,34486940132,409996364]
    | 17 => vx37
    | 18 => vx2
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt0,rt6,rt0,rt0,rt4,rt2,rt256,rt1,rt0,(98314625,2765074),rt0,(165191463,1589557),rt1,rt1,rt2,(139635272,1908001),(117315430,2293054),rt0,(50709618,5483674),rt284,rt285,rt362,rt168,rt169] [rt7,rt7,rt7,rt7,rt7,rt7,rt165,rt165,rt874,rt874,rt706,rt326,rt326,rt326,rt706,rt326,rt326,rt326,rt706,rt326,rt0,rt372,rt372,rt168,rt169],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt2,rt6,rt0,rt2,rt4,rt182,rt125,rt0,rt0,rt875,rt2,rt876,rt0,rt4,rt1,rt4,rt877,rt0,rt878,rt138,rt139,rt170,rt78,rt79] [rt7,rt7,rt7,rt7,rt7,rt7,rt165,rt165,rt515,rt515,rt381,rt154,rt154,rt154,rt381,rt154,rt154,rt154,rt381,rt154,rt1,rt176,rt176,rt78,rt79],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt0,rt2,rt0,rt0,rt124,rt182,rt125,rt2,rt1,rt875,rt2,rt876,rt2,(163494967,1608930),rt0,(132691560,2012565),rt877,rt1,rt878,rt138,rt139,rt170,rt78,rt79] [rt7,rt7,rt7,rt7,rt7,rt7,rt165,rt165,rt515,rt515,rt381,rt154,rt154,rt154,rt381,rt154,rt154,rt154,rt381,rt154,rt1,rt176,rt176,rt78,rt79],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt2,rt0,rt0,rt2,rt1,rt32,rt2,rt20,rt2,rt2,rt279,rt2,rt879,rt1,rt708,rt0,rt327,rt1,rt707,rt280,rt422,rt423,rt66,rt22,rt307] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt880,rt880,rt382,rt24,rt24,rt24,rt382,rt24,rt24,rt24,rt382,rt24,rt0,rt81,rt81,rt22,rt307],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt1,rt1,rt0,rt1,rt0,rt32,rt0,rt20,rt6,rt0,rt279,rt2,rt409,rt0,rt708,rt0,rt327,rt345,rt0,rt280,rt56,rt57,rt66,rt22,rt30] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt155,rt155,rt111,rt24,rt24,rt24,rt111,rt24,rt24,rt24,rt111,rt24,rt1,rt81,rt81,rt22,rt30],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt0,rt1,rt0,rt0,rt0,rt1,rt0,rt20,rt0,rt1,rt279,rt1,rt409,rt0,rt1,rt1,rt327,rt345,rt0,rt280,rt56,rt57,rt66,rt22,rt30] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt155,rt155,rt111,rt24,rt24,rt24,rt111,rt24,rt24,rt24,rt111,rt24,rt0,rt81,rt81,rt22,rt30],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt4,rt0,rt6,rt1,rt0,rt32,rt1,rt20,rt0,rt4,rt279,rt2,rt409,rt2,rt0,rt4,rt327,rt345,rt707,rt280,rt56,rt57,rt66,rt22,rt30] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt155,rt155,rt111,rt24,rt24,rt24,rt111,rt24,rt24,rt24,rt111,rt24,rt1,rt81,rt81,rt22,rt30],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt4,rt0,rt6,rt4,rt1,rt0,rt0,rt257,rt0,rt2,(106112389,2550224),rt0,rt409,rt4,rt1,rt0,(150710358,1754925),rt345,rt2,(54731623,5070673),rt56,rt57,rt646,rt22,rt30] [rt3,rt3,rt3,rt3,rt3,rt3,rt474,rt474,rt155,rt155,rt111,rt328,rt328,rt328,rt111,rt328,rt328,rt328,rt111,rt328,rt258,rt675,rt675,rt22,rt30],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt2,rt1,rt2,rt4,rt2,rt1,rt4,rt20,rt9,rt4,rt279,rt1,rt4,rt14,rt9,rt4,rt10,rt345,rt1,rt280,rt56,rt57,rt66,rt22,rt30] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt155,rt155,rt10,rt24,rt24,rt24,rt136,rt24,rt24,rt24,rt111,rt24,rt0,rt81,rt81,rt22,rt30],
quote90 12055 87873830457 4963398278 145085694 1825924 0 0 [rt0,rt6,rt0,rt0,rt0,rt1,rt0,rt511,rt0,rt0,(105433916,2566400),rt0,(196809975,1311163),rt0,rt0,rt0,(149746730,1765930),rt0,rt2,(54381674,5104927),rt700,rt701,rt763,rt407,rt408] [rt82,rt82,rt82,rt82,rt82,rt82,rt881,rt881,rt882,rt882,rt709,rt329,rt329,rt329,rt709,rt329,rt329,rt329,rt709,rt329,rt1,rt914,rt914,rt407,rt408],
quote90 0 133727702391 0 250671290 990891 0 0 [rt2,rt0,rt2,rt0,rt1,rt0,rt6,rt2,rt1,rt4,rt0,rt1,rt2,rt0,rt1,rt0,rt1,rt2,rt1,(103520073,2614177),rt577,rt578,rt676,rt373,rt374] [rt121,rt121,rt121,rt121,rt121,rt121,rt883,rt883,rt4,(186265855,1398493),rt4,rt330,rt330,rt330,rt1,rt330,rt330,rt330,rt4,rt330,rt4,rt677,rt677,rt373,rt374],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt0,rt0,rt4,rt4,rt2,rt32,rt0,rt20,rt1,rt2,rt279,rt0,rt879,rt1,rt708,rt2,rt327,(148321954,1782200),rt0,rt280,rt426,rt427,rt66,rt22,rt308] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt884,rt884,rt382,rt24,rt24,rt24,rt382,rt24,rt24,rt24,rt382,rt24,rt4,rt81,rt81,rt22,rt308],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt0,rt6,rt0,rt0,rt32,rt0,rt20,rt2,rt0,rt279,rt0,rt409,rt1,rt708,rt4,rt327,rt345,rt4,rt280,rt56,rt57,rt66,rt22,rt30] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt155,rt155,rt111,rt24,rt24,rt24,rt111,rt24,rt24,rt24,rt111,rt24,rt0,rt81,rt81,rt22,rt30],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt1,rt9,rt10,rt0,rt10,rt9,rt0,rt20,rt1,rt1,rt279,rt2,rt9,rt0,rt708,rt4,rt327,rt345,rt1,rt280,rt56,rt57,rt1,rt22,rt30] [rt3,rt3,rt3,rt3,rt3,rt3,rt53,rt53,rt155,rt155,rt111,rt24,rt24,rt24,rt111,rt24,rt24,rt24,rt111,rt24,rt1,rt81,rt81,rt22,rt30]]
private theorem success : checkAll pk1_30_30_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_12_0 lg mn ≤ 83414697751007723 := by decide +kernel
theorem cert : Cert pk1_30_30_12_0 vx1 83414697751007723 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_12_0 83414697751007723 ≤ 86387517921473059 := by decide +kernel
end pk1_30_30_12_0_v
end
end Band78A1.Early80

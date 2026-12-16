import ProximityPrize.SubmissionLower.Mid80_Profile1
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

section Prof_pk1_30_30_14_0
def pk1_30_30_14_0 : Profile := ⟨HS220, ML426, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk1_30_30_14_0_seedTab (i : ℕ) : Mass := ML273.getD i (fun _ => 0)
private theorem pk1_30_30_14_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_14_0.cutWeight 0) i k = pk1_30_30_14_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_14_0.cutWeight 0) pk1_30_30_14_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_14_0_seedLimit_eq : pk1_30_30_14_0.seedLimit = 1084096013 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_14_0.cutWeight 0) pk1_30_30_14_0.history pk1_30_30_14_0_seedTab pk1_30_30_14_0_seedRun]; decide +kernel
private def pk1_30_30_14_0_pointTab (i : ℕ) : Mass := ML274.getD i (fun _ => 0)
private theorem pk1_30_30_14_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_14_0.cutWeight 2) i k = pk1_30_30_14_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_14_0.cutWeight 2) pk1_30_30_14_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_14_0_pointLimit_eq : pk1_30_30_14_0.pointLimit = 741212195520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_14_0.cutWeight 2) (fun _ => pk1_30_30_14_0.initialMass) pk1_30_30_14_0_pointTab pk1_30_30_14_0_pointRun]; decide +kernel
theorem pk1_30_30_14_0_valid : pk1_30_30_14_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_14_0 W7 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_14_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_14_0

section Prof_pk1_30_30_16_0
def pk1_30_30_16_0 : Profile := ⟨HS221, ML427, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def pk1_30_30_16_0_seedTab (i : ℕ) : Mass := ML276.getD i (fun _ => 0)
private theorem pk1_30_30_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_16_0.cutWeight 0) i k = pk1_30_30_16_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_16_0.cutWeight 0) pk1_30_30_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_16_0_seedLimit_eq : pk1_30_30_16_0.seedLimit = 1247718927 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_16_0.cutWeight 0) pk1_30_30_16_0.history pk1_30_30_16_0_seedTab pk1_30_30_16_0_seedRun]; decide +kernel
private def pk1_30_30_16_0_pointTab (i : ℕ) : Mass := ML277.getD i (fun _ => 0)
private theorem pk1_30_30_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_16_0.cutWeight 2) i k = pk1_30_30_16_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_16_0.cutWeight 2) pk1_30_30_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_16_0_pointLimit_eq : pk1_30_30_16_0.pointLimit = 776635303800 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_16_0.cutWeight 2) (fun _ => pk1_30_30_16_0.initialMass) pk1_30_30_16_0_pointTab pk1_30_30_16_0_pointRun]; decide +kernel
theorem pk1_30_30_16_0_valid : pk1_30_30_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_16_0 W37 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_16_0

section Prof_pk1_30_30_24_0
def pk1_30_30_24_0 : Profile := ⟨HS222, ML428, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def pk1_30_30_24_0_seedTab (i : ℕ) : Mass := ML429.getD i (fun _ => 0)
private theorem pk1_30_30_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_24_0.cutWeight 0) i k = pk1_30_30_24_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_24_0.cutWeight 0) pk1_30_30_24_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_24_0_seedLimit_eq : pk1_30_30_24_0.seedLimit = 1228520683 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_24_0.cutWeight 0) pk1_30_30_24_0.history pk1_30_30_24_0_seedTab pk1_30_30_24_0_seedRun]; decide +kernel
private def pk1_30_30_24_0_pointTab (i : ℕ) : Mass := ML430.getD i (fun _ => 0)
private theorem pk1_30_30_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_24_0.cutWeight 2) i k = pk1_30_30_24_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_24_0.cutWeight 2) pk1_30_30_24_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_24_0_pointLimit_eq : pk1_30_30_24_0.pointLimit = 776635303800 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_24_0.cutWeight 2) (fun _ => pk1_30_30_24_0.initialMass) pk1_30_30_24_0_pointTab pk1_30_30_24_0_pointRun]; decide +kernel
theorem pk1_30_30_24_0_valid : pk1_30_30_24_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_24_0 W35 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_24_0

section Prof_pk1_30_30_26_0
def pk1_30_30_26_0 : Profile := ⟨HS223, ML431, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def pk1_30_30_26_0_seedTab (i : ℕ) : Mass := ML283.getD i (fun _ => 0)
private theorem pk1_30_30_26_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_26_0.cutWeight 0) i k = pk1_30_30_26_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_26_0.cutWeight 0) pk1_30_30_26_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_26_0_seedLimit_eq : pk1_30_30_26_0.seedLimit = 1099617391 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_26_0.cutWeight 0) pk1_30_30_26_0.history pk1_30_30_26_0_seedTab pk1_30_30_26_0_seedRun]; decide +kernel
private def pk1_30_30_26_0_pointTab (i : ℕ) : Mass := ML284.getD i (fun _ => 0)
private theorem pk1_30_30_26_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_26_0.cutWeight 2) i k = pk1_30_30_26_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_26_0.cutWeight 2) pk1_30_30_26_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_26_0_pointLimit_eq : pk1_30_30_26_0.pointLimit = 741212195520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_26_0.cutWeight 2) (fun _ => pk1_30_30_26_0.initialMass) pk1_30_30_26_0_pointTab pk1_30_30_26_0_pointRun]; decide +kernel
theorem pk1_30_30_26_0_valid : pk1_30_30_26_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_26_0 W36 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_26_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_26_0

section Prof_pk1_30_30_28_0
def pk1_30_30_28_0 : Profile := ⟨HS224, ML432, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def pk1_30_30_28_0_seedTab (i : ℕ) : Mass := ML429.getD i (fun _ => 0)
private theorem pk1_30_30_28_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_28_0.cutWeight 0) i k = pk1_30_30_28_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_28_0.cutWeight 0) pk1_30_30_28_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_28_0_seedLimit_eq : pk1_30_30_28_0.seedLimit = 1224160823 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_28_0.cutWeight 0) pk1_30_30_28_0.history pk1_30_30_28_0_seedTab pk1_30_30_28_0_seedRun]; decide +kernel
private def pk1_30_30_28_0_pointTab (i : ℕ) : Mass := ML430.getD i (fun _ => 0)
private theorem pk1_30_30_28_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_28_0.cutWeight 2) i k = pk1_30_30_28_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_28_0.cutWeight 2) pk1_30_30_28_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_28_0_pointLimit_eq : pk1_30_30_28_0.pointLimit = 776635303800 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_28_0.cutWeight 2) (fun _ => pk1_30_30_28_0.initialMass) pk1_30_30_28_0_pointTab pk1_30_30_28_0_pointRun]; decide +kernel
theorem pk1_30_30_28_0_valid : pk1_30_30_28_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_28_0 W35 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_28_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_28_0

section Prof_pk1_30_30_2_0
def pk1_30_30_2_0 : Profile := ⟨HS225, ML433, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk1_30_30_2_0_seedTab (i : ℕ) : Mass := ML434.getD i (fun _ => 0)
private theorem pk1_30_30_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_2_0.cutWeight 0) i k = pk1_30_30_2_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_2_0.cutWeight 0) pk1_30_30_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_2_0_seedLimit_eq : pk1_30_30_2_0.seedLimit = 1118660545 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_2_0.cutWeight 0) pk1_30_30_2_0.history pk1_30_30_2_0_seedTab pk1_30_30_2_0_seedRun]; decide +kernel
private def pk1_30_30_2_0_pointTab (i : ℕ) : Mass := ML435.getD i (fun _ => 0)
private theorem pk1_30_30_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_2_0.cutWeight 2) i k = pk1_30_30_2_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_2_0.cutWeight 2) pk1_30_30_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_2_0_pointLimit_eq : pk1_30_30_2_0.pointLimit = 741212195520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_2_0.cutWeight 2) (fun _ => pk1_30_30_2_0.initialMass) pk1_30_30_2_0_pointTab pk1_30_30_2_0_pointRun]; decide +kernel
theorem pk1_30_30_2_0_valid : pk1_30_30_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_2_0 W36 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_2_0

section Prof_pk1_30_30_30_0
def pk1_30_30_30_0 : Profile := ⟨HS226, ML436, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def pk1_30_30_30_0_seedTab (i : ℕ) : Mass := ML286.getD i (fun _ => 0)
private theorem pk1_30_30_30_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_30_0.cutWeight 0) i k = pk1_30_30_30_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_30_0.cutWeight 0) pk1_30_30_30_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_30_0_seedLimit_eq : pk1_30_30_30_0.seedLimit = 1084251103 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_30_0.cutWeight 0) pk1_30_30_30_0.history pk1_30_30_30_0_seedTab pk1_30_30_30_0_seedRun]; decide +kernel
private def pk1_30_30_30_0_pointTab (i : ℕ) : Mass := ML287.getD i (fun _ => 0)
private theorem pk1_30_30_30_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_30_0.cutWeight 2) i k = pk1_30_30_30_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_30_0.cutWeight 2) pk1_30_30_30_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_30_0_pointLimit_eq : pk1_30_30_30_0.pointLimit = 741212195520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_30_0.cutWeight 2) (fun _ => pk1_30_30_30_0.initialMass) pk1_30_30_30_0_pointTab pk1_30_30_30_0_pointRun]; decide +kernel
theorem pk1_30_30_30_0_valid : pk1_30_30_30_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_30_0 W36 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_30_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_30_0

section Prof_pk1_30_30_4_0
def pk1_30_30_4_0 : Profile := ⟨HS227, ML437, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk1_30_30_4_0_seedTab (i : ℕ) : Mass := ML267.getD i (fun _ => 0)
private theorem pk1_30_30_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_4_0.cutWeight 0) i k = pk1_30_30_4_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_4_0.cutWeight 0) pk1_30_30_4_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_4_0_seedLimit_eq : pk1_30_30_4_0.seedLimit = 1243325705 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_4_0.cutWeight 0) pk1_30_30_4_0.history pk1_30_30_4_0_seedTab pk1_30_30_4_0_seedRun]; decide +kernel
private def pk1_30_30_4_0_pointTab (i : ℕ) : Mass := ML268.getD i (fun _ => 0)
private theorem pk1_30_30_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_4_0.cutWeight 2) i k = pk1_30_30_4_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_4_0.cutWeight 2) pk1_30_30_4_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_4_0_pointLimit_eq : pk1_30_30_4_0.pointLimit = 776635303800 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_4_0.cutWeight 2) (fun _ => pk1_30_30_4_0.initialMass) pk1_30_30_4_0_pointTab pk1_30_30_4_0_pointRun]; decide +kernel
theorem pk1_30_30_4_0_valid : pk1_30_30_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_4_0 W35 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_4_0

section Prof_pk1_30_30_8_0
def pk1_30_30_8_0 : Profile := ⟨HS228, ML438, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk1_30_30_8_0_seedTab (i : ℕ) : Mass := ML424.getD i (fun _ => 0)
private theorem pk1_30_30_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_8_0.cutWeight 0) i k = pk1_30_30_8_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_8_0.cutWeight 0) pk1_30_30_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_8_0_seedLimit_eq : pk1_30_30_8_0.seedLimit = 1228365593 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_8_0.cutWeight 0) pk1_30_30_8_0.history pk1_30_30_8_0_seedTab pk1_30_30_8_0_seedRun]; decide +kernel
private def pk1_30_30_8_0_pointTab (i : ℕ) : Mass := ML425.getD i (fun _ => 0)
private theorem pk1_30_30_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_8_0.cutWeight 2) i k = pk1_30_30_8_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_8_0.cutWeight 2) pk1_30_30_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_8_0_pointLimit_eq : pk1_30_30_8_0.pointLimit = 776635303800 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_8_0.cutWeight 2) (fun _ => pk1_30_30_8_0.initialMass) pk1_30_30_8_0_pointTab pk1_30_30_8_0_pointRun]; decide +kernel
theorem pk1_30_30_8_0_valid : pk1_30_30_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_8_0 W9 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_8_0

section Prof_pk2_0_0_0_0
def pk2_0_0_0_0 : Profile := ⟨HS229, ML439, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def pk2_0_0_0_0_seedTab (i : ℕ) : Mass := ML440.getD i (fun _ => 0)
private theorem pk2_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_0_0_0_0.cutWeight 0) i k = pk2_0_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_0_0_0_0.cutWeight 0) pk2_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_0_0_0_0_seedLimit_eq : pk2_0_0_0_0.seedLimit = 4929704612 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_0_0_0_0.cutWeight 0) pk2_0_0_0_0.history pk2_0_0_0_0_seedTab pk2_0_0_0_0_seedRun]; decide +kernel
private def pk2_0_0_0_0_pointTab (i : ℕ) : Mass := ML441.getD i (fun _ => 0)
private theorem pk2_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_0_0_0_0.cutWeight 2) i k = pk2_0_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_0_0_0_0.cutWeight 2) pk2_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_0_0_0_0_pointLimit_eq : pk2_0_0_0_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_0_0_0_0.cutWeight 2) (fun _ => pk2_0_0_0_0.initialMass) pk2_0_0_0_0_pointTab pk2_0_0_0_0_pointRun]; decide +kernel
theorem pk2_0_0_0_0_valid : pk2_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_0_0_0_0 W45 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_0_0_0_0

section Prof_pk2_12_0_0_0
def pk2_12_0_0_0 : Profile := ⟨HS230, ML442, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def pk2_12_0_0_0_seedTab (i : ℕ) : Mass := ML443.getD i (fun _ => 0)
private theorem pk2_12_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_0_0_0.cutWeight 0) i k = pk2_12_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_12_0_0_0.cutWeight 0) pk2_12_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_12_0_0_0_seedLimit_eq : pk2_12_0_0_0.seedLimit = (12764614663 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_12_0_0_0.cutWeight 0) pk2_12_0_0_0.history pk2_12_0_0_0_seedTab pk2_12_0_0_0_seedRun]; decide +kernel
private def pk2_12_0_0_0_pointTab (i : ℕ) : Mass := ML444.getD i (fun _ => 0)
private theorem pk2_12_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_0_0_0.cutWeight 2) i k = pk2_12_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_12_0_0_0.cutWeight 2) pk2_12_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_12_0_0_0_pointLimit_eq : pk2_12_0_0_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_12_0_0_0.cutWeight 2) (fun _ => pk2_12_0_0_0.initialMass) pk2_12_0_0_0_pointTab pk2_12_0_0_0_pointRun]; decide +kernel
theorem pk2_12_0_0_0_valid : pk2_12_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_12_0_0_0 W46 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_12_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_12_0_0_0

section Prof_pk2_12_12_0_0
def pk2_12_12_0_0 : Profile := ⟨HS231, ML445, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def pk2_12_12_0_0_seedTab (i : ℕ) : Mass := ML446.getD i (fun _ => 0)
private theorem pk2_12_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_12_0_0.cutWeight 0) i k = pk2_12_12_0_0_seedTab i k := running_eq_table_fast 25 (pk2_12_12_0_0.cutWeight 0) pk2_12_12_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_12_12_0_0_seedLimit_eq : pk2_12_12_0_0.seedLimit = (11216870117 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_12_12_0_0.cutWeight 0) pk2_12_12_0_0.history pk2_12_12_0_0_seedTab pk2_12_12_0_0_seedRun]; decide +kernel
private def pk2_12_12_0_0_pointTab (i : ℕ) : Mass := ML447.getD i (fun _ => 0)
private theorem pk2_12_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_12_0_0.cutWeight 2) i k = pk2_12_12_0_0_pointTab i k := running_eq_table_fast 25 (pk2_12_12_0_0.cutWeight 2) pk2_12_12_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_12_12_0_0_pointLimit_eq : pk2_12_12_0_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_12_12_0_0.cutWeight 2) (fun _ => pk2_12_12_0_0.initialMass) pk2_12_12_0_0_pointTab pk2_12_12_0_0_pointRun]; decide +kernel
theorem pk2_12_12_0_0_valid : pk2_12_12_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_12_12_0_0 W47 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_12_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_12_12_0_0

section Prof_pk2_12_12_12_0
def pk2_12_12_12_0 : Profile := ⟨HS232, ML448, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def pk2_12_12_12_0_seedTab (i : ℕ) : Mass := ML449.getD i (fun _ => 0)
private theorem pk2_12_12_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_12_12_0.cutWeight 0) i k = pk2_12_12_12_0_seedTab i k := running_eq_table_fast 25 (pk2_12_12_12_0.cutWeight 0) pk2_12_12_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_12_12_12_0_seedLimit_eq : pk2_12_12_12_0.seedLimit = (47376178335355 / 15177 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_12_12_12_0.cutWeight 0) pk2_12_12_12_0.history pk2_12_12_12_0_seedTab pk2_12_12_12_0_seedRun]; decide +kernel
private def pk2_12_12_12_0_pointTab (i : ℕ) : Mass := ML450.getD i (fun _ => 0)
private theorem pk2_12_12_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_12_12_0.cutWeight 2) i k = pk2_12_12_12_0_pointTab i k := running_eq_table_fast 25 (pk2_12_12_12_0.cutWeight 2) pk2_12_12_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_12_12_12_0_pointLimit_eq : pk2_12_12_12_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_12_12_12_0.cutWeight 2) (fun _ => pk2_12_12_12_0.initialMass) pk2_12_12_12_0_pointTab pk2_12_12_12_0_pointRun]; decide +kernel
theorem pk2_12_12_12_0_valid : pk2_12_12_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_12_12_12_0 W48 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_12_12_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_12_12_12_0

section Prof_pk2_12_4_4_0
def pk2_12_4_4_0 : Profile := ⟨HS233, ML451, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def pk2_12_4_4_0_seedTab (i : ℕ) : Mass := ML452.getD i (fun _ => 0)
private theorem pk2_12_4_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_4_4_0.cutWeight 0) i k = pk2_12_4_4_0_seedTab i k := running_eq_table_fast 25 (pk2_12_4_4_0.cutWeight 0) pk2_12_4_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_12_4_4_0_seedLimit_eq : pk2_12_4_4_0.seedLimit = (47925594750493 / 15177 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_12_4_4_0.cutWeight 0) pk2_12_4_4_0.history pk2_12_4_4_0_seedTab pk2_12_4_4_0_seedRun]; decide +kernel
private def pk2_12_4_4_0_pointTab (i : ℕ) : Mass := ML453.getD i (fun _ => 0)
private theorem pk2_12_4_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_4_4_0.cutWeight 2) i k = pk2_12_4_4_0_pointTab i k := running_eq_table_fast 25 (pk2_12_4_4_0.cutWeight 2) pk2_12_4_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_12_4_4_0_pointLimit_eq : pk2_12_4_4_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_12_4_4_0.cutWeight 2) (fun _ => pk2_12_4_4_0.initialMass) pk2_12_4_4_0_pointTab pk2_12_4_4_0_pointRun]; decide +kernel
theorem pk2_12_4_4_0_valid : pk2_12_4_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_12_4_4_0 W49 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_12_4_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_12_4_4_0

section Prof_pk2_12_8_8_0
def pk2_12_8_8_0 : Profile := ⟨HS234, ML454, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def pk2_12_8_8_0_seedTab (i : ℕ) : Mass := ML455.getD i (fun _ => 0)
private theorem pk2_12_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_8_8_0.cutWeight 0) i k = pk2_12_8_8_0_seedTab i k := running_eq_table_fast 25 (pk2_12_8_8_0.cutWeight 0) pk2_12_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_12_8_8_0_seedLimit_eq : pk2_12_8_8_0.seedLimit = (12691877833 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_12_8_8_0.cutWeight 0) pk2_12_8_8_0.history pk2_12_8_8_0_seedTab pk2_12_8_8_0_seedRun]; decide +kernel
private def pk2_12_8_8_0_pointTab (i : ℕ) : Mass := ML456.getD i (fun _ => 0)
private theorem pk2_12_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_8_8_0.cutWeight 2) i k = pk2_12_8_8_0_pointTab i k := running_eq_table_fast 25 (pk2_12_8_8_0.cutWeight 2) pk2_12_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_12_8_8_0_pointLimit_eq : pk2_12_8_8_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_12_8_8_0.cutWeight 2) (fun _ => pk2_12_8_8_0.initialMass) pk2_12_8_8_0_pointTab pk2_12_8_8_0_pointRun]; decide +kernel
theorem pk2_12_8_8_0_valid : pk2_12_8_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_12_8_8_0 W50 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_12_8_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_12_8_8_0

section Prof_pk2_13_0_0_0
def pk2_13_0_0_0 : Profile := ⟨HS235, ML457, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def pk2_13_0_0_0_seedTab (i : ℕ) : Mass := ML443.getD i (fun _ => 0)
private theorem pk2_13_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_0_0_0.cutWeight 0) i k = pk2_13_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_0_0_0.cutWeight 0) pk2_13_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_0_0_0_seedLimit_eq : pk2_13_0_0_0.seedLimit = (12601295755 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_0_0_0.cutWeight 0) pk2_13_0_0_0.history pk2_13_0_0_0_seedTab pk2_13_0_0_0_seedRun]; decide +kernel
private def pk2_13_0_0_0_pointTab (i : ℕ) : Mass := ML444.getD i (fun _ => 0)
private theorem pk2_13_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_0_0_0.cutWeight 2) i k = pk2_13_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_0_0_0.cutWeight 2) pk2_13_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_0_0_0_pointLimit_eq : pk2_13_0_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_0_0_0.cutWeight 2) (fun _ => pk2_13_0_0_0.initialMass) pk2_13_0_0_0_pointTab pk2_13_0_0_0_pointRun]; decide +kernel
theorem pk2_13_0_0_0_valid : pk2_13_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_0_0_0 W51 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_0_0_0

section Prof_pk2_13_12_8_0
def pk2_13_12_8_0 : Profile := ⟨HS236, ML458, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def pk2_13_12_8_0_seedTab (i : ℕ) : Mass := ML459.getD i (fun _ => 0)
private theorem pk2_13_12_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_12_8_0.cutWeight 0) i k = pk2_13_12_8_0_seedTab i k := running_eq_table_fast 25 (pk2_13_12_8_0.cutWeight 0) pk2_13_12_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_12_8_0_seedLimit_eq : pk2_13_12_8_0.seedLimit = (11110410389 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_12_8_0.cutWeight 0) pk2_13_12_8_0.history pk2_13_12_8_0_seedTab pk2_13_12_8_0_seedRun]; decide +kernel
private def pk2_13_12_8_0_pointTab (i : ℕ) : Mass := ML460.getD i (fun _ => 0)
private theorem pk2_13_12_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_12_8_0.cutWeight 2) i k = pk2_13_12_8_0_pointTab i k := running_eq_table_fast 25 (pk2_13_12_8_0.cutWeight 2) pk2_13_12_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_12_8_0_pointLimit_eq : pk2_13_12_8_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_12_8_0.cutWeight 2) (fun _ => pk2_13_12_8_0.initialMass) pk2_13_12_8_0_pointTab pk2_13_12_8_0_pointRun]; decide +kernel
theorem pk2_13_12_8_0_valid : pk2_13_12_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_12_8_0 W52 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_12_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_12_8_0

section Prof_pk2_13_13_0_0
def pk2_13_13_0_0 : Profile := ⟨HS237, ML461, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def pk2_13_13_0_0_seedTab (i : ℕ) : Mass := ML446.getD i (fun _ => 0)
private theorem pk2_13_13_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_0_0.cutWeight 0) i k = pk2_13_13_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_13_0_0.cutWeight 0) pk2_13_13_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_13_0_0_seedLimit_eq : pk2_13_13_0_0.seedLimit = (11105869145 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_0_0.cutWeight 0) pk2_13_13_0_0.history pk2_13_13_0_0_seedTab pk2_13_13_0_0_seedRun]; decide +kernel
private def pk2_13_13_0_0_pointTab (i : ℕ) : Mass := ML447.getD i (fun _ => 0)
private theorem pk2_13_13_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_0_0.cutWeight 2) i k = pk2_13_13_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_13_0_0.cutWeight 2) pk2_13_13_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_13_0_0_pointLimit_eq : pk2_13_13_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_0_0.cutWeight 2) (fun _ => pk2_13_13_0_0.initialMass) pk2_13_13_0_0_pointTab pk2_13_13_0_0_pointRun]; decide +kernel
theorem pk2_13_13_0_0_valid : pk2_13_13_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_13_0_0 W53 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_13_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_13_0_0

section Prof_pk2_13_13_12_0
def pk2_13_13_12_0 : Profile := ⟨HS238, ML462, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def pk2_13_13_12_0_seedTab (i : ℕ) : Mass := ML449.getD i (fun _ => 0)
private theorem pk2_13_13_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_12_0.cutWeight 0) i k = pk2_13_13_12_0_seedTab i k := running_eq_table_fast 25 (pk2_13_13_12_0.cutWeight 0) pk2_13_13_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_13_12_0_seedLimit_eq : pk2_13_13_12_0.seedLimit = (46814624418007 / 15177 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_12_0.cutWeight 0) pk2_13_13_12_0.history pk2_13_13_12_0_seedTab pk2_13_13_12_0_seedRun]; decide +kernel
private def pk2_13_13_12_0_pointTab (i : ℕ) : Mass := ML450.getD i (fun _ => 0)
private theorem pk2_13_13_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_12_0.cutWeight 2) i k = pk2_13_13_12_0_pointTab i k := running_eq_table_fast 25 (pk2_13_13_12_0.cutWeight 2) pk2_13_13_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_13_12_0_pointLimit_eq : pk2_13_13_12_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_12_0.cutWeight 2) (fun _ => pk2_13_13_12_0.initialMass) pk2_13_13_12_0_pointTab pk2_13_13_12_0_pointRun]; decide +kernel
theorem pk2_13_13_12_0_valid : pk2_13_13_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_13_12_0 W48 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_13_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_13_12_0

section Prof_pk2_13_13_5_0
def pk2_13_13_5_0 : Profile := ⟨HS239, ML463, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def pk2_13_13_5_0_seedTab (i : ℕ) : Mass := ML464.getD i (fun _ => 0)
private theorem pk2_13_13_5_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_5_0.cutWeight 0) i k = pk2_13_13_5_0_seedTab i k := running_eq_table_fast 25 (pk2_13_13_5_0.cutWeight 0) pk2_13_13_5_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_13_5_0_seedLimit_eq : pk2_13_13_5_0.seedLimit = (46949914017247 / 15177 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_5_0.cutWeight 0) pk2_13_13_5_0.history pk2_13_13_5_0_seedTab pk2_13_13_5_0_seedRun]; decide +kernel
private def pk2_13_13_5_0_pointTab (i : ℕ) : Mass := ML465.getD i (fun _ => 0)
private theorem pk2_13_13_5_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_5_0.cutWeight 2) i k = pk2_13_13_5_0_pointTab i k := running_eq_table_fast 25 (pk2_13_13_5_0.cutWeight 2) pk2_13_13_5_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_13_5_0_pointLimit_eq : pk2_13_13_5_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_5_0.cutWeight 2) (fun _ => pk2_13_13_5_0.initialMass) pk2_13_13_5_0_pointTab pk2_13_13_5_0_pointRun]; decide +kernel
theorem pk2_13_13_5_0_valid : pk2_13_13_5_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_13_5_0 W54 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_13_5_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_13_5_0

section Prof_pk2_13_13_9_0
def pk2_13_13_9_0 : Profile := ⟨HS240, ML466, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def pk2_13_13_9_0_seedTab (i : ℕ) : Mass := ML459.getD i (fun _ => 0)
private theorem pk2_13_13_9_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_9_0.cutWeight 0) i k = pk2_13_13_9_0_seedTab i k := running_eq_table_fast 25 (pk2_13_13_9_0.cutWeight 0) pk2_13_13_9_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_13_9_0_seedLimit_eq : pk2_13_13_9_0.seedLimit = (11038161473 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_9_0.cutWeight 0) pk2_13_13_9_0.history pk2_13_13_9_0_seedTab pk2_13_13_9_0_seedRun]; decide +kernel
private def pk2_13_13_9_0_pointTab (i : ℕ) : Mass := ML460.getD i (fun _ => 0)
private theorem pk2_13_13_9_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_9_0.cutWeight 2) i k = pk2_13_13_9_0_pointTab i k := running_eq_table_fast 25 (pk2_13_13_9_0.cutWeight 2) pk2_13_13_9_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_13_9_0_pointLimit_eq : pk2_13_13_9_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_9_0.cutWeight 2) (fun _ => pk2_13_13_9_0.initialMass) pk2_13_13_9_0_pointTab pk2_13_13_9_0_pointRun]; decide +kernel
theorem pk2_13_13_9_0_valid : pk2_13_13_9_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_13_9_0 W52 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_13_9_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_13_9_0

section Prof_pk2_13_1_0_0
def pk2_13_1_0_0 : Profile := ⟨HS241, ML467, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def pk2_13_1_0_0_seedTab (i : ℕ) : Mass := ML443.getD i (fun _ => 0)
private theorem pk2_13_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_1_0_0.cutWeight 0) i k = pk2_13_1_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_1_0_0.cutWeight 0) pk2_13_1_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_1_0_0_seedLimit_eq : pk2_13_1_0_0.seedLimit = (12471801307 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_1_0_0.cutWeight 0) pk2_13_1_0_0.history pk2_13_1_0_0_seedTab pk2_13_1_0_0_seedRun]; decide +kernel
private def pk2_13_1_0_0_pointTab (i : ℕ) : Mass := ML444.getD i (fun _ => 0)
private theorem pk2_13_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_1_0_0.cutWeight 2) i k = pk2_13_1_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_1_0_0.cutWeight 2) pk2_13_1_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_1_0_0_pointLimit_eq : pk2_13_1_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_1_0_0.cutWeight 2) (fun _ => pk2_13_1_0_0.initialMass) pk2_13_1_0_0_pointTab pk2_13_1_0_0_pointRun]; decide +kernel
theorem pk2_13_1_0_0_valid : pk2_13_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_1_0_0 W51 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_1_0_0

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

section Prof_pk2_13_4_4_0
def pk2_13_4_4_0 : Profile := ⟨HS242, ML468, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def pk2_13_4_4_0_seedTab (i : ℕ) : Mass := ML452.getD i (fun _ => 0)
private theorem pk2_13_4_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_4_4_0.cutWeight 0) i k = pk2_13_4_4_0_seedTab i k := running_eq_table_fast 25 (pk2_13_4_4_0.cutWeight 0) pk2_13_4_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_4_4_0_seedLimit_eq : pk2_13_4_4_0.seedLimit = (47582411637289 / 15177 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_4_4_0.cutWeight 0) pk2_13_4_4_0.history pk2_13_4_4_0_seedTab pk2_13_4_4_0_seedRun]; decide +kernel
private def pk2_13_4_4_0_pointTab (i : ℕ) : Mass := ML453.getD i (fun _ => 0)
private theorem pk2_13_4_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_4_4_0.cutWeight 2) i k = pk2_13_4_4_0_pointTab i k := running_eq_table_fast 25 (pk2_13_4_4_0.cutWeight 2) pk2_13_4_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_4_4_0_pointLimit_eq : pk2_13_4_4_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_4_4_0.cutWeight 2) (fun _ => pk2_13_4_4_0.initialMass) pk2_13_4_4_0_pointTab pk2_13_4_4_0_pointRun]; decide +kernel
theorem pk2_13_4_4_0_valid : pk2_13_4_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_4_4_0 W49 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_4_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_4_4_0

section Prof_pk2_13_5_0_0
def pk2_13_5_0_0 : Profile := ⟨HS243, ML469, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def pk2_13_5_0_0_seedTab (i : ℕ) : Mass := ML470.getD i (fun _ => 0)
private theorem pk2_13_5_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_5_0_0.cutWeight 0) i k = pk2_13_5_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_5_0_0.cutWeight 0) pk2_13_5_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_5_0_0_seedLimit_eq : pk2_13_5_0_0.seedLimit = (11158334483 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_5_0_0.cutWeight 0) pk2_13_5_0_0.history pk2_13_5_0_0_seedTab pk2_13_5_0_0_seedRun]; decide +kernel
private def pk2_13_5_0_0_pointTab (i : ℕ) : Mass := ML471.getD i (fun _ => 0)
private theorem pk2_13_5_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_5_0_0.cutWeight 2) i k = pk2_13_5_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_5_0_0.cutWeight 2) pk2_13_5_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_5_0_0_pointLimit_eq : pk2_13_5_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_5_0_0.cutWeight 2) (fun _ => pk2_13_5_0_0.initialMass) pk2_13_5_0_0_pointTab pk2_13_5_0_0_pointRun]; decide +kernel
theorem pk2_13_5_0_0_valid : pk2_13_5_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_5_0_0 W53 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_5_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_5_0_0

section Prof_pk2_13_5_4_0
def pk2_13_5_4_0 : Profile := ⟨HS244, ML472, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def pk2_13_5_4_0_seedTab (i : ℕ) : Mass := ML452.getD i (fun _ => 0)
private theorem pk2_13_5_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_5_4_0.cutWeight 0) i k = pk2_13_5_4_0_seedTab i k := running_eq_table_fast 25 (pk2_13_5_4_0.cutWeight 0) pk2_13_5_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_5_4_0_seedLimit_eq : pk2_13_5_4_0.seedLimit = (47364040833145 / 15177 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_5_4_0.cutWeight 0) pk2_13_5_4_0.history pk2_13_5_4_0_seedTab pk2_13_5_4_0_seedRun]; decide +kernel
private def pk2_13_5_4_0_pointTab (i : ℕ) : Mass := ML453.getD i (fun _ => 0)
private theorem pk2_13_5_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_5_4_0.cutWeight 2) i k = pk2_13_5_4_0_pointTab i k := running_eq_table_fast 25 (pk2_13_5_4_0.cutWeight 2) pk2_13_5_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_5_4_0_pointLimit_eq : pk2_13_5_4_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_5_4_0.cutWeight 2) (fun _ => pk2_13_5_4_0.initialMass) pk2_13_5_4_0_pointTab pk2_13_5_4_0_pointRun]; decide +kernel
theorem pk2_13_5_4_0_valid : pk2_13_5_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_5_4_0 W49 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_5_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_5_4_0

section Prof_pk2_13_8_0_0
def pk2_13_8_0_0 : Profile := ⟨HS245, ML473, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def pk2_13_8_0_0_seedTab (i : ℕ) : Mass := ML455.getD i (fun _ => 0)
private theorem pk2_13_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_8_0_0.cutWeight 0) i k = pk2_13_8_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_8_0_0.cutWeight 0) pk2_13_8_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_8_0_0_seedLimit_eq : pk2_13_8_0_0.seedLimit = (12563370961 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_8_0_0.cutWeight 0) pk2_13_8_0_0.history pk2_13_8_0_0_seedTab pk2_13_8_0_0_seedRun]; decide +kernel
private def pk2_13_8_0_0_pointTab (i : ℕ) : Mass := ML456.getD i (fun _ => 0)
private theorem pk2_13_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_8_0_0.cutWeight 2) i k = pk2_13_8_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_8_0_0.cutWeight 2) pk2_13_8_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_8_0_0_pointLimit_eq : pk2_13_8_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_8_0_0.cutWeight 2) (fun _ => pk2_13_8_0_0.initialMass) pk2_13_8_0_0_pointTab pk2_13_8_0_0_pointRun]; decide +kernel
theorem pk2_13_8_0_0_valid : pk2_13_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_8_0_0 W51 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_8_0_0

section Prof_pk2_13_8_8_0
def pk2_13_8_8_0 : Profile := ⟨HS246, ML474, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def pk2_13_8_8_0_seedTab (i : ℕ) : Mass := ML455.getD i (fun _ => 0)
private theorem pk2_13_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_8_8_0.cutWeight 0) i k = pk2_13_8_8_0_seedTab i k := running_eq_table_fast 25 (pk2_13_8_8_0.cutWeight 0) pk2_13_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_8_8_0_seedLimit_eq : pk2_13_8_8_0.seedLimit = (12528558925 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_8_8_0.cutWeight 0) pk2_13_8_8_0.history pk2_13_8_8_0_seedTab pk2_13_8_8_0_seedRun]; decide +kernel
private def pk2_13_8_8_0_pointTab (i : ℕ) : Mass := ML456.getD i (fun _ => 0)
private theorem pk2_13_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_8_8_0.cutWeight 2) i k = pk2_13_8_8_0_pointTab i k := running_eq_table_fast 25 (pk2_13_8_8_0.cutWeight 2) pk2_13_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_8_8_0_pointLimit_eq : pk2_13_8_8_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_8_8_0.cutWeight 2) (fun _ => pk2_13_8_8_0.initialMass) pk2_13_8_8_0_pointTab pk2_13_8_8_0_pointRun]; decide +kernel
theorem pk2_13_8_8_0_valid : pk2_13_8_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_8_8_0 W55 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_8_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_8_8_0

section Prof_pk2_13_9_0_0
def pk2_13_9_0_0 : Profile := ⟨HS247, ML475, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def pk2_13_9_0_0_seedTab (i : ℕ) : Mass := ML455.getD i (fun _ => 0)
private theorem pk2_13_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_9_0_0.cutWeight 0) i k = pk2_13_9_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_9_0_0.cutWeight 0) pk2_13_9_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_9_0_0_seedLimit_eq : pk2_13_9_0_0.seedLimit = (12433876513 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_9_0_0.cutWeight 0) pk2_13_9_0_0.history pk2_13_9_0_0_seedTab pk2_13_9_0_0_seedRun]; decide +kernel
private def pk2_13_9_0_0_pointTab (i : ℕ) : Mass := ML456.getD i (fun _ => 0)
private theorem pk2_13_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_9_0_0.cutWeight 2) i k = pk2_13_9_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_9_0_0.cutWeight 2) pk2_13_9_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_9_0_0_pointLimit_eq : pk2_13_9_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_9_0_0.cutWeight 2) (fun _ => pk2_13_9_0_0.initialMass) pk2_13_9_0_0_pointTab pk2_13_9_0_0_pointRun]; decide +kernel
theorem pk2_13_9_0_0_valid : pk2_13_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_9_0_0 W51 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_9_0_0

section Prof_pk2_13_9_8_0
def pk2_13_9_8_0 : Profile := ⟨HS248, ML476, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def pk2_13_9_8_0_seedTab (i : ℕ) : Mass := ML455.getD i (fun _ => 0)
private theorem pk2_13_9_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_9_8_0.cutWeight 0) i k = pk2_13_9_8_0_seedTab i k := running_eq_table_fast 25 (pk2_13_9_8_0.cutWeight 0) pk2_13_9_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_9_8_0_seedLimit_eq : pk2_13_9_8_0.seedLimit = (12399064477 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_9_8_0.cutWeight 0) pk2_13_9_8_0.history pk2_13_9_8_0_seedTab pk2_13_9_8_0_seedRun]; decide +kernel
private def pk2_13_9_8_0_pointTab (i : ℕ) : Mass := ML456.getD i (fun _ => 0)
private theorem pk2_13_9_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_9_8_0.cutWeight 2) i k = pk2_13_9_8_0_pointTab i k := running_eq_table_fast 25 (pk2_13_9_8_0.cutWeight 2) pk2_13_9_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_9_8_0_pointLimit_eq : pk2_13_9_8_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_9_8_0.cutWeight 2) (fun _ => pk2_13_9_8_0.initialMass) pk2_13_9_8_0_pointTab pk2_13_9_8_0_pointRun]; decide +kernel
theorem pk2_13_9_8_0_valid : pk2_13_9_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_13_9_8_0 W55 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_9_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_9_8_0

section Prof_pk2_16_16_16_0
def pk2_16_16_16_0 : Profile := ⟨HS249, ML477, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def pk2_16_16_16_0_seedTab (i : ℕ) : Mass := ML478.getD i (fun _ => 0)
private theorem pk2_16_16_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_16_16_16_0.cutWeight 0) i k = pk2_16_16_16_0_seedTab i k := running_eq_table_fast 25 (pk2_16_16_16_0.cutWeight 0) pk2_16_16_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_16_16_16_0_seedLimit_eq : pk2_16_16_16_0.seedLimit = 4908502536 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_16_16_16_0.cutWeight 0) pk2_16_16_16_0.history pk2_16_16_16_0_seedTab pk2_16_16_16_0_seedRun]; decide +kernel
private def pk2_16_16_16_0_pointTab (i : ℕ) : Mass := ML479.getD i (fun _ => 0)
private theorem pk2_16_16_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_16_16_16_0.cutWeight 2) i k = pk2_16_16_16_0_pointTab i k := running_eq_table_fast 25 (pk2_16_16_16_0.cutWeight 2) pk2_16_16_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_16_16_16_0_pointLimit_eq : pk2_16_16_16_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_16_16_16_0.cutWeight 2) (fun _ => pk2_16_16_16_0.initialMass) pk2_16_16_16_0_pointTab pk2_16_16_16_0_pointRun]; decide +kernel
theorem pk2_16_16_16_0_valid : pk2_16_16_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_16_16_16_0 W56 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_16_16_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_16_16_16_0

section Prof_pk2_20_0_0_0
def pk2_20_0_0_0 : Profile := ⟨HS250, ML480, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def pk2_20_0_0_0_seedTab (i : ℕ) : Mass := ML481.getD i (fun _ => 0)
private theorem pk2_20_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_0_0_0.cutWeight 0) i k = pk2_20_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_20_0_0_0.cutWeight 0) pk2_20_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_0_0_0_seedLimit_eq : pk2_20_0_0_0.seedLimit = (12902413387 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_0_0_0.cutWeight 0) pk2_20_0_0_0.history pk2_20_0_0_0_seedTab pk2_20_0_0_0_seedRun]; decide +kernel
private def pk2_20_0_0_0_pointTab (i : ℕ) : Mass := ML482.getD i (fun _ => 0)
private theorem pk2_20_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_0_0_0.cutWeight 2) i k = pk2_20_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_20_0_0_0.cutWeight 2) pk2_20_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_0_0_0_pointLimit_eq : pk2_20_0_0_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_0_0_0.cutWeight 2) (fun _ => pk2_20_0_0_0.initialMass) pk2_20_0_0_0_pointTab pk2_20_0_0_0_pointRun]; decide +kernel
theorem pk2_20_0_0_0_valid : pk2_20_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_20_0_0_0 W57 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_0_0_0

section Prof_pk2_20_16_16_0
def pk2_20_16_16_0 : Profile := ⟨HS251, ML483, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def pk2_20_16_16_0_seedTab (i : ℕ) : Mass := ML484.getD i (fun _ => 0)
private theorem pk2_20_16_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_16_16_0.cutWeight 0) i k = pk2_20_16_16_0_seedTab i k := running_eq_table_fast 25 (pk2_20_16_16_0.cutWeight 0) pk2_20_16_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_16_16_0_seedLimit_eq : pk2_20_16_16_0.seedLimit = (12903822391 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_16_16_0.cutWeight 0) pk2_20_16_16_0.history pk2_20_16_16_0_seedTab pk2_20_16_16_0_seedRun]; decide +kernel
private def pk2_20_16_16_0_pointTab (i : ℕ) : Mass := ML485.getD i (fun _ => 0)
private theorem pk2_20_16_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_16_16_0.cutWeight 2) i k = pk2_20_16_16_0_pointTab i k := running_eq_table_fast 25 (pk2_20_16_16_0.cutWeight 2) pk2_20_16_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_16_16_0_pointLimit_eq : pk2_20_16_16_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_16_16_0.cutWeight 2) (fun _ => pk2_20_16_16_0.initialMass) pk2_20_16_16_0_pointTab pk2_20_16_16_0_pointRun]; decide +kernel
theorem pk2_20_16_16_0_valid : pk2_20_16_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_20_16_16_0 W57 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_16_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_16_16_0

section Prof_pk2_20_20_0_0
def pk2_20_20_0_0 : Profile := ⟨HS252, ML486, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk2_20_20_0_0_seedTab (i : ℕ) : Mass := ML487.getD i (fun _ => 0)
private theorem pk2_20_20_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_0_0.cutWeight 0) i k = pk2_20_20_0_0_seedTab i k := running_eq_table_fast 25 (pk2_20_20_0_0.cutWeight 0) pk2_20_20_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_20_0_0_seedLimit_eq : pk2_20_20_0_0.seedLimit = (11377510064 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_0_0.cutWeight 0) pk2_20_20_0_0.history pk2_20_20_0_0_seedTab pk2_20_20_0_0_seedRun]; decide +kernel
private def pk2_20_20_0_0_pointTab (i : ℕ) : Mass := ML488.getD i (fun _ => 0)
private theorem pk2_20_20_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_0_0.cutWeight 2) i k = pk2_20_20_0_0_pointTab i k := running_eq_table_fast 25 (pk2_20_20_0_0.cutWeight 2) pk2_20_20_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_20_0_0_pointLimit_eq : pk2_20_20_0_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_0_0.cutWeight 2) (fun _ => pk2_20_20_0_0.initialMass) pk2_20_20_0_0_pointTab pk2_20_20_0_0_pointRun]; decide +kernel
theorem pk2_20_20_0_0_valid : pk2_20_20_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_20_20_0_0 W58 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_20_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_20_0_0

section Prof_pk2_20_20_16_0
def pk2_20_20_16_0 : Profile := ⟨HS253, ML489, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def pk2_20_20_16_0_seedTab (i : ℕ) : Mass := ML490.getD i (fun _ => 0)
private theorem pk2_20_20_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_16_0.cutWeight 0) i k = pk2_20_20_16_0_seedTab i k := running_eq_table_fast 25 (pk2_20_20_16_0.cutWeight 0) pk2_20_20_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_20_16_0_seedLimit_eq : pk2_20_20_16_0.seedLimit = (11377975334 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_16_0.cutWeight 0) pk2_20_20_16_0.history pk2_20_20_16_0_seedTab pk2_20_20_16_0_seedRun]; decide +kernel
private def pk2_20_20_16_0_pointTab (i : ℕ) : Mass := ML491.getD i (fun _ => 0)
private theorem pk2_20_20_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_16_0.cutWeight 2) i k = pk2_20_20_16_0_pointTab i k := running_eq_table_fast 25 (pk2_20_20_16_0.cutWeight 2) pk2_20_20_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_20_16_0_pointLimit_eq : pk2_20_20_16_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_16_0.cutWeight 2) (fun _ => pk2_20_20_16_0.initialMass) pk2_20_20_16_0_pointTab pk2_20_20_16_0_pointRun]; decide +kernel
theorem pk2_20_20_16_0_valid : pk2_20_20_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_20_20_16_0 W58 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_20_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_20_16_0

section Prof_pk2_20_20_4_0
def pk2_20_20_4_0 : Profile := ⟨HS254, ML492, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk2_20_20_4_0_seedTab (i : ℕ) : Mass := ML493.getD i (fun _ => 0)
private theorem pk2_20_20_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_4_0.cutWeight 0) i k = pk2_20_20_4_0_seedTab i k := running_eq_table_fast 25 (pk2_20_20_4_0.cutWeight 0) pk2_20_20_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_20_4_0_seedLimit_eq : pk2_20_20_4_0.seedLimit = (48138853197364 / 15177 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_4_0.cutWeight 0) pk2_20_20_4_0.history pk2_20_20_4_0_seedTab pk2_20_20_4_0_seedRun]; decide +kernel
private def pk2_20_20_4_0_pointTab (i : ℕ) : Mass := ML494.getD i (fun _ => 0)
private theorem pk2_20_20_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_4_0.cutWeight 2) i k = pk2_20_20_4_0_pointTab i k := running_eq_table_fast 25 (pk2_20_20_4_0.cutWeight 2) pk2_20_20_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_20_4_0_pointLimit_eq : pk2_20_20_4_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_4_0.cutWeight 2) (fun _ => pk2_20_20_4_0.initialMass) pk2_20_20_4_0_pointTab pk2_20_20_4_0_pointRun]; decide +kernel
theorem pk2_20_20_4_0_valid : pk2_20_20_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_20_20_4_0 W59 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_20_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_20_4_0

section Prof_pk2_20_4_0_0
def pk2_20_4_0_0 : Profile := ⟨HS255, ML495, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def pk2_20_4_0_0_seedTab (i : ℕ) : Mass := ML496.getD i (fun _ => 0)
private theorem pk2_20_4_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_4_0_0.cutWeight 0) i k = pk2_20_4_0_0_seedTab i k := running_eq_table_fast 25 (pk2_20_4_0_0.cutWeight 0) pk2_20_4_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_4_0_0_seedLimit_eq : pk2_20_4_0_0.seedLimit = (11376566330 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_4_0_0.cutWeight 0) pk2_20_4_0_0.history pk2_20_4_0_0_seedTab pk2_20_4_0_0_seedRun]; decide +kernel
private def pk2_20_4_0_0_pointTab (i : ℕ) : Mass := ML497.getD i (fun _ => 0)
private theorem pk2_20_4_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_4_0_0.cutWeight 2) i k = pk2_20_4_0_0_pointTab i k := running_eq_table_fast 25 (pk2_20_4_0_0.cutWeight 2) pk2_20_4_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_4_0_0_pointLimit_eq : pk2_20_4_0_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_4_0_0.cutWeight 2) (fun _ => pk2_20_4_0_0.initialMass) pk2_20_4_0_0_pointTab pk2_20_4_0_0_pointRun]; decide +kernel
theorem pk2_20_4_0_0_valid : pk2_20_4_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_20_4_0_0 W58 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_4_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_4_0_0

section Prof_pk2_20_4_4_0
def pk2_20_4_4_0 : Profile := ⟨HS256, ML498, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def pk2_20_4_4_0_seedTab (i : ℕ) : Mass := ML499.getD i (fun _ => 0)
private theorem pk2_20_4_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_4_4_0.cutWeight 0) i k = pk2_20_4_4_0_seedTab i k := running_eq_table_fast 25 (pk2_20_4_4_0.cutWeight 0) pk2_20_4_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_4_4_0_seedLimit_eq : pk2_20_4_4_0.seedLimit = (48134078847058 / 15177 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_4_4_0.cutWeight 0) pk2_20_4_4_0.history pk2_20_4_4_0_seedTab pk2_20_4_4_0_seedRun]; decide +kernel
private def pk2_20_4_4_0_pointTab (i : ℕ) : Mass := ML500.getD i (fun _ => 0)
private theorem pk2_20_4_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_4_4_0.cutWeight 2) i k = pk2_20_4_4_0_pointTab i k := running_eq_table_fast 25 (pk2_20_4_4_0.cutWeight 2) pk2_20_4_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_4_4_0_pointLimit_eq : pk2_20_4_4_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_4_4_0.cutWeight 2) (fun _ => pk2_20_4_4_0.initialMass) pk2_20_4_4_0_pointTab pk2_20_4_4_0_pointRun]; decide +kernel
theorem pk2_20_4_4_0_valid : pk2_20_4_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_20_4_4_0 W59 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_4_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_4_4_0

section Prof_pk2_21_0_0_0
def pk2_21_0_0_0 : Profile := ⟨HS257, ML501, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def pk2_21_0_0_0_seedTab (i : ℕ) : Mass := ML481.getD i (fun _ => 0)
private theorem pk2_21_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_0_0_0.cutWeight 0) i k = pk2_21_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_0_0_0.cutWeight 0) pk2_21_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_0_0_0_seedLimit_eq : pk2_21_0_0_0.seedLimit = (12739094479 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_0_0_0.cutWeight 0) pk2_21_0_0_0.history pk2_21_0_0_0_seedTab pk2_21_0_0_0_seedRun]; decide +kernel
private def pk2_21_0_0_0_pointTab (i : ℕ) : Mass := ML482.getD i (fun _ => 0)
private theorem pk2_21_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_0_0_0.cutWeight 2) i k = pk2_21_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_0_0_0.cutWeight 2) pk2_21_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_0_0_0_pointLimit_eq : pk2_21_0_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_0_0_0.cutWeight 2) (fun _ => pk2_21_0_0_0.initialMass) pk2_21_0_0_0_pointTab pk2_21_0_0_0_pointRun]; decide +kernel
theorem pk2_21_0_0_0_valid : pk2_21_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_0_0_0 W60 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_0_0_0

section Prof_pk2_21_16_0_0
def pk2_21_16_0_0 : Profile := ⟨HS258, ML502, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk2_21_16_0_0_seedTab (i : ℕ) : Mass := ML503.getD i (fun _ => 0)
private theorem pk2_21_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_16_0_0.cutWeight 0) i k = pk2_21_16_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_16_0_0.cutWeight 0) pk2_21_16_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_16_0_0_seedLimit_eq : pk2_21_16_0_0.seedLimit = (12740038213 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_16_0_0.cutWeight 0) pk2_21_16_0_0.history pk2_21_16_0_0_seedTab pk2_21_16_0_0_seedRun]; decide +kernel
private def pk2_21_16_0_0_pointTab (i : ℕ) : Mass := ML504.getD i (fun _ => 0)
private theorem pk2_21_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_16_0_0.cutWeight 2) i k = pk2_21_16_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_16_0_0.cutWeight 2) pk2_21_16_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_16_0_0_pointLimit_eq : pk2_21_16_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_16_0_0.cutWeight 2) (fun _ => pk2_21_16_0_0.initialMass) pk2_21_16_0_0_pointTab pk2_21_16_0_0_pointRun]; decide +kernel
theorem pk2_21_16_0_0_valid : pk2_21_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_16_0_0 W60 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_16_0_0

section Prof_pk2_21_17_0_0
def pk2_21_17_0_0 : Profile := ⟨HS259, ML505, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk2_21_17_0_0_seedTab (i : ℕ) : Mass := ML503.getD i (fun _ => 0)
private theorem pk2_21_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_17_0_0.cutWeight 0) i k = pk2_21_17_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_17_0_0.cutWeight 0) pk2_21_17_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_17_0_0_seedLimit_eq : pk2_21_17_0_0.seedLimit = (12610543765 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_17_0_0.cutWeight 0) pk2_21_17_0_0.history pk2_21_17_0_0_seedTab pk2_21_17_0_0_seedRun]; decide +kernel
private def pk2_21_17_0_0_pointTab (i : ℕ) : Mass := ML504.getD i (fun _ => 0)
private theorem pk2_21_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_17_0_0.cutWeight 2) i k = pk2_21_17_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_17_0_0.cutWeight 2) pk2_21_17_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_17_0_0_pointLimit_eq : pk2_21_17_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_17_0_0.cutWeight 2) (fun _ => pk2_21_17_0_0.initialMass) pk2_21_17_0_0_pointTab pk2_21_17_0_0_pointRun]; decide +kernel
theorem pk2_21_17_0_0_valid : pk2_21_17_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_17_0_0 W60 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_17_0_0

section Prof_pk2_21_17_16_0
def pk2_21_17_16_0 : Profile := ⟨HS260, ML506, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def pk2_21_17_16_0_seedTab (i : ℕ) : Mass := ML484.getD i (fun _ => 0)
private theorem pk2_21_17_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_17_16_0.cutWeight 0) i k = pk2_21_17_16_0_seedTab i k := running_eq_table_fast 25 (pk2_21_17_16_0.cutWeight 0) pk2_21_17_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_17_16_0_seedLimit_eq : pk2_21_17_16_0.seedLimit = (12611009035 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_17_16_0.cutWeight 0) pk2_21_17_16_0.history pk2_21_17_16_0_seedTab pk2_21_17_16_0_seedRun]; decide +kernel
private def pk2_21_17_16_0_pointTab (i : ℕ) : Mass := ML485.getD i (fun _ => 0)
private theorem pk2_21_17_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_17_16_0.cutWeight 2) i k = pk2_21_17_16_0_pointTab i k := running_eq_table_fast 25 (pk2_21_17_16_0.cutWeight 2) pk2_21_17_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_17_16_0_pointLimit_eq : pk2_21_17_16_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_17_16_0.cutWeight 2) (fun _ => pk2_21_17_16_0.initialMass) pk2_21_17_16_0_pointTab pk2_21_17_16_0_pointRun]; decide +kernel
theorem pk2_21_17_16_0_valid : pk2_21_17_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_17_16_0 W60 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_17_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_17_16_0

section Prof_pk2_21_1_0_0
def pk2_21_1_0_0 : Profile := ⟨HS261, ML507, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def pk2_21_1_0_0_seedTab (i : ℕ) : Mass := ML481.getD i (fun _ => 0)
private theorem pk2_21_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_1_0_0.cutWeight 0) i k = pk2_21_1_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_1_0_0.cutWeight 0) pk2_21_1_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_1_0_0_seedLimit_eq : pk2_21_1_0_0.seedLimit = (12609600031 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_1_0_0.cutWeight 0) pk2_21_1_0_0.history pk2_21_1_0_0_seedTab pk2_21_1_0_0_seedRun]; decide +kernel
private def pk2_21_1_0_0_pointTab (i : ℕ) : Mass := ML482.getD i (fun _ => 0)
private theorem pk2_21_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_1_0_0.cutWeight 2) i k = pk2_21_1_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_1_0_0.cutWeight 2) pk2_21_1_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_1_0_0_pointLimit_eq : pk2_21_1_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_1_0_0.cutWeight 2) (fun _ => pk2_21_1_0_0.initialMass) pk2_21_1_0_0_pointTab pk2_21_1_0_0_pointRun]; decide +kernel
theorem pk2_21_1_0_0_valid : pk2_21_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_1_0_0 W60 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_1_0_0

section Prof_pk2_21_20_0_0
def pk2_21_20_0_0 : Profile := ⟨HS262, ML508, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk2_21_20_0_0_seedTab (i : ℕ) : Mass := ML487.getD i (fun _ => 0)
private theorem pk2_21_20_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_20_0_0.cutWeight 0) i k = pk2_21_20_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_20_0_0.cutWeight 0) pk2_21_20_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_20_0_0_seedLimit_eq : pk2_21_20_0_0.seedLimit = (11309673908 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_0_0.cutWeight 0) pk2_21_20_0_0.history pk2_21_20_0_0_seedTab pk2_21_20_0_0_seedRun]; decide +kernel
private def pk2_21_20_0_0_pointTab (i : ℕ) : Mass := ML488.getD i (fun _ => 0)
private theorem pk2_21_20_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_20_0_0.cutWeight 2) i k = pk2_21_20_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_20_0_0.cutWeight 2) pk2_21_20_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_20_0_0_pointLimit_eq : pk2_21_20_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_0_0.cutWeight 2) (fun _ => pk2_21_20_0_0.initialMass) pk2_21_20_0_0_pointTab pk2_21_20_0_0_pointRun]; decide +kernel
theorem pk2_21_20_0_0_valid : pk2_21_20_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_20_0_0 W61 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_20_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_20_0_0

section Prof_pk2_21_20_16_0
def pk2_21_20_16_0 : Profile := ⟨HS263, ML509, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def pk2_21_20_16_0_seedTab (i : ℕ) : Mass := ML490.getD i (fun _ => 0)
private theorem pk2_21_20_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_20_16_0.cutWeight 0) i k = pk2_21_20_16_0_seedTab i k := running_eq_table_fast 25 (pk2_21_20_16_0.cutWeight 0) pk2_21_20_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_20_16_0_seedLimit_eq : pk2_21_20_16_0.seedLimit = (11310139178 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_16_0.cutWeight 0) pk2_21_20_16_0.history pk2_21_20_16_0_seedTab pk2_21_20_16_0_seedRun]; decide +kernel
private def pk2_21_20_16_0_pointTab (i : ℕ) : Mass := ML491.getD i (fun _ => 0)
private theorem pk2_21_20_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_20_16_0.cutWeight 2) i k = pk2_21_20_16_0_pointTab i k := running_eq_table_fast 25 (pk2_21_20_16_0.cutWeight 2) pk2_21_20_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_20_16_0_pointLimit_eq : pk2_21_20_16_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_16_0.cutWeight 2) (fun _ => pk2_21_20_16_0.initialMass) pk2_21_20_16_0_pointTab pk2_21_20_16_0_pointRun]; decide +kernel
theorem pk2_21_20_16_0_valid : pk2_21_20_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_21_20_16_0 W61 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_20_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_20_16_0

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
private def vx2:Vec:=![1274378048633,64777183808,9030107129,236839137]
private def vx3:Vec:=![1084449264248,96917869424,19167020973,511241890]
private def vx4:Vec:=![2100982558883,120120187074,22681078119,428171391]
private def vx5:Vec:=![1608657345969,110083855006,21087696843,462457125]
private def vx6:Vec:=![1608657345969,110083855006,21087697103,462456684]
private def vx7:Vec:=![2100982475599,120120187074,22681078243,428172412]
private def vx8:Vec:=![819854348243,54481825271,7374171184,283150308]
private def vx9:Vec:=![1608657227209,110083855006,21087696885,462457892]
private def vx10:Vec:=![1608657269209,110083855006,21087696757,462457480]
private def vx11:Vec:=![2100982479600,120120187074,22681078244,428172539]
private def vx12:Vec:=![1084449264248,96917869424,19167020961,511241890]
private def vx13:Vec:=![343931239283,40709889848,5378091280,350476357]
private def vx14:Vec:=![1084449304250,96917869424,19167020954,511241266]
private def vx15:Vec:=![1084449304247,96917869424,19167020954,511241664]
private def vx16:Vec:=![1032521267967,87647904617,15551151742,488401182]
private def vx17:Vec:=![1032521267966,87647904617,15551151532,488400353]
private def vx18:Vec:=![1032521267966,87647904617,15551151537,488400352]
private def vx19:Vec:=![1032521267966,87647904617,15551151520,488400659]
private def vx20:Vec:=![1032521344331,87647904617,15551151904,488401234]
private def vx21:Vec:=![1084449304248,96917869424,19167021195,511242021]
private def vx22:Vec:=![1084449304248,96917869424,19167021195,511242020]
private def vx23:Vec:=![1608657227208,110083855006,21087696842,462456948]
private def vx24:Vec:=![3287079956022,184193828750,0,0]
private def vx25:Vec:=![2100982575518,120120193797,22681077790,428171424]
private def vx26:Vec:=![2100982432598,120120187074,22681078244,428172084]
private def vx27:Vec:=![1608657269209,110083941814,21087696929,462457621]
private def vx28:Vec:=![2100982432598,120120187074,22681078243,428172299]
private def vx29:Vec:=![2100982432598,120120187074,22681078244,428172299]
private def vx30:Vec:=![2100982432598,120120187074,22681078243,428172084]
private def vx31:Vec:=![718212127114,77543387789,14326504857,532029142]
private def vx32:Vec:=![718212132174,77543387789,14326504401,532028191]
private def vx33:Vec:=![718212133858,77543387789,14326504434,532028453]
private def vx34:Vec:=![718212127114,77543387789,14326504375,532028191]
private def vx35:Vec:=![635935335965,51513242147,12004901819,249721136]
private def vx36:Vec:=![2100982558884,120120187074,22681078119,428171391]
private def vx37:Vec:=![2920077236270,133719825844,25025492472,385189250]
private def vx38:Vec:=![0,0,0,1741694186]
private def vx39:Vec:=![2100982575518,120120193796,22681077790,428171424]
private def vx40:Vec:=![25641829913,23328747909,1141339892,379893564]
private def vx41:Vec:=![585363813149,51513487354,11046669243,249721355]
private def vx42:Vec:=![0,0,0,3328]
private def vx43:Vec:=![635935335966,51513242366,12004901819,249721137]
private def vx44:Vec:=![585363918966,51513250038,11046669234,249721245]
private def vx45:Vec:=![585363808968,51513487353,11046669295,249721169]
private def vx46:Vec:=![2458921017599,120120187074,22681078243,428171374]
private def vx47:Vec:=![2934299073599,120120187074,22681078243,428171374]
private def vx48:Vec:=![1084449264248,96917869424,19167020954,511241579]
private def vx49:Vec:=![657143989378,39488128049,16090199083,0]
private def vx50:Vec:=![585363826943,51513320852,11046669496,249721434]
private def vx51:Vec:=![2100982575518,120120193797,22681077806,428171424]
private def vx52:Vec:=![585363815615,51513461116,11046669174,249721557]
private def vx53:Vec:=![585363826943,51513375788,11046669507,249721434]
private def vx54:Vec:=![1416134715,21031497789,0,283057177]
private def vx55:Vec:=![24615451164691,0,0,0]
private def vx56:Vec:=![308363763001,33952894410,2414065640,317616893]
private def vx57:Vec:=![2920077236270,133719843417,25025492395,385188062]
private def vx58:Vec:=![179759210212,7773885989,3942132359,0]
private def vx59:Vec:=![550211049120,0,0,0]
private def vx60:Vec:=![63161971163001,0,99420462934,0]
private def vx61:Vec:=![1323144806247,96917869424,19167020973,511241890]
private def vx62:Vec:=![1836142618247,96917869424,19222675381,511240894]
private def vx63:Vec:=![0,0,0,1572034737]
private def vx64:Vec:=![2215789572600,120120187074,22681078243,428171374]
private def vx65:Vec:=![1608657269209,110083855006,21087696749,462457480]
private def vx66:Vec:=![1084449264248,96917869424,19167020964,511241579]
private def vx67:Vec:=![2100982432599,120120187074,22681078243,428171594]
private def vx68:Vec:=![2100982475599,120120187074,22681078243,428171594]
private def vx69:Vec:=![2100982432600,120120187074,22681078244,428172539]
private def vx70:Vec:=![11809108476011,753178218417,0,0]
private def vx71:Vec:=![22589726340990,0,0,0]
private def vx72:Vec:=![0,166498832823,0,0]
private def vx73:Vec:=![955142664790,62198441500,23000052639,0]
private def vx74:Vec:=![3304343439000,182789935702,0,0]
private def rt0:Nat×Nat:=(170456489,1529432)
private def rt1:Nat×Nat:=(202924386,1260521)
private def rt2:Nat×Nat:=(146945252,1797921)
private def rt3:Nat×Nat:=(119374000,2253529)
private def rt4:Nat×Nat:=(129133709,2066143)
private def rt5:Nat×Nat:=(110987800,2433978)
private def rt6:Nat×Nat:=(250671290,990891)
private def rt7:Nat×Nat:=(100879000,2690737)
private def rt8:Nat×Nat:=(105667150,2560839)
private def rt9:Nat×Nat:=(59266113,4672893)
private def rt10:Nat×Nat:=(115173309,2334183)
private def rt11:Nat×Nat:=(93120600,2924548)
private def rt12:Nat×Nat:=(96951714,2804582)
private def rt13:Nat×Nat:=(55090460,5035549)
private def rt14:Nat×Nat:=(85787400,3185793)
private def rt15:Nat×Nat:=(86446050,3158930)
private def rt16:Nat×Nat:=(61343716,4508640)
private def rt17:Nat×Nat:=(64376210,4291551)
private def rt18:Nat×Nat:=(156711727,1686392)
private def rt19:Nat×Nat:=(103936890,2602094)
private def rt20:Nat×Nat:=(131713000,2027301)
private def rt21:Nat×Nat:=(49251170,5650675)
private def rt22:Nat×Nat:=(155349796,1701945)
private def rt23:Nat×Nat:=(54950895,5049210)
private def rt24:Nat×Nat:=(56279097,4928248)
private def rt25:Nat×Nat:=(48510778,5738570)
private def rt26:Nat×Nat:=(117316152,2293040)
private def rt27:Nat×Nat:=(61487852,4497245)
private def rt28:Nat×Nat:=(67188489,4106848)
private def rt29:Nat×Nat:=(50134267,5545839)
private def rt30:Nat×Nat:=(91869695,2967873)
private def rt31:Nat×Nat:=(54082380,5134223)
private def rt32:Nat×Nat:=(49497555,5621426)
private def rt33:Nat×Nat:=(126101222,2124366)
private def rt34:Nat×Nat:=(176886977,1476172)
private def rt35:Nat×Nat:=(80603135,3397230)
private def rt36:Nat×Nat:=(144436227,1835704)
private def rt37:Nat×Nat:=(94698056,2869912)
private def rt38:Nat×Nat:=(129587591,2059308)
private def rt39:Nat×Nat:=(107760627,2510924)
private def rt40:Nat×Nat:=(72982039,3770144)
private def rt41:Nat×Nat:=(131280914,2033808)
private def rt42:Nat×Nat:=(242387251,1037672)
private def rt43:Nat×Nat:=(42192205,6615745)
private def rt44:Nat×Nat:=(46897133,5941121)
private def rt45:Nat×Nat:=(55343022,5010828)
private def rt46:Nat×Nat:=(103864726,2604186)
private def rt47:Nat×Nat:=(143004877,1857259)
private def rt48:Nat×Nat:=(50718999,5482661)
private def rt49:Nat×Nat:=(327800896,719879)
private def rt50:Nat×Nat:=(119167928,2257486)
private def rt51:Nat×Nat:=(107666592,2513166)
private def rt52:Nat×Nat:=(47119614,5912224)
private def rt53:Nat×Nat:=(55061675,5038367)
private def rt54:Nat×Nat:=(47008833,5926613)
private def rt55:Nat×Nat:=(128813726,2072286)
private def rt56:Nat×Nat:=(128813864,2072284)
private def rt57:Nat×Nat:=(128923653,2070176)
private def rt58:Nat×Nat:=(128923791,2070173)
private def rt59:Nat×Nat:=(114008794,2361948)
private def rt60:Nat×Nat:=(54700749,5073695)
private def rt61:Nat×Nat:=(44403893,6281495)
private def rt62:Nat×Nat:=(189589031,1370969)
private def rt63:Nat×Nat:=(47581990,5852170)
private def rt64:Nat×Nat:=(51342076,5415339)
private def rt65:Nat×Nat:=(55169047,5027857)
private def rt66:Nat×Nat:=(66957429,4121230)
private def rt67:Nat×Nat:=(60096365,4607254)
private def rt68:Nat×Nat:=(77172266,3558650)
private def rt69:Nat×Nat:=(61733068,4477858)
private def rt70:Nat×Nat:=(162850891,1616285)
private def rt71:Nat×Nat:=(118490570,2270491)
private def rt72:Nat×Nat:=(193918914,1335108)
private def rt73:Nat×Nat:=(111459981,2422720)
private def rt74:Nat×Nat:=(118702482,2266422)
private def rt75:Nat×Nat:=(123856055,2167474)
private def rt76:Nat×Nat:=(71335542,3860023)
private def rt77:Nat×Nat:=(88391960,3088326)
private def rt78:Nat×Nat:=(45040972,6191314)
private def rt79:Nat×Nat:=(51359545,5413451)
private def rt80:Nat×Nat:=(137905821,1934045)
private def rt81:Nat×Nat:=(58375516,4743302)
private def rt82:Nat×Nat:=(113884811,2364904)
private def rt83:Nat×Nat:=(127380470,2099805)
private def rt84:Nat×Nat:=(62321714,4436188)
private def rt85:Nat×Nat:=(123183681,2180383)
private def rt86:Nat×Nat:=(129898283,2054629)
private def rt87:Nat×Nat:=(123573380,2172901)
private def rt88:Nat×Nat:=(260701977,955646)
private def rt89:Nat×Nat:=(114058500,2360763)
private def rt90:Nat×Nat:=(89431776,3052311)
private def rt91:Nat×Nat:=(106514685,2540632)
private def rt92:Nat×Nat:=(86967603,3137659)
private def rt93:Nat×Nat:=(160449470,1643708)
private def rt94:Nat×Nat:=(111933515,2411429)
private def rt95:Nat×Nat:=(126889145,2109238)
private def rt96:Nat×Nat:=(122454652,2194381)
private def rt97:Nat×Nat:=(138081150,1931405)
private def rt98:Nat×Nat:=(122008200,2202953)
private def rt99:Nat×Nat:=(122008338,2202950)
private def rt100:Nat×Nat:=(114118583,2359331)
private def rt101:Nat×Nat:=(114118721,2359327)
private def rt102:Nat×Nat:=(114058638,2360760)
private def rt103:Nat×Nat:=(121958356,2203910)
private def rt104:Nat×Nat:=(121958494,2203907)
private def rt105:Nat×Nat:=(132277775,2018797)
private def rt106:Nat×Nat:=(110504364,2445505)
private def rt107:Nat×Nat:=(112683557,2393546)
private def rt108:Nat×Nat:=(103963963,2601449)
private def rt109:Nat×Nat:=(119223765,2256414)
private def rt110:Nat×Nat:=(119223958,2256410)
private def rt111:Nat×Nat:=(44400114,6282030)
private def rt112:Nat×Nat:=(54839195,5060144)
private def rt113:Nat×Nat:=(53661492,5175420)
private def rt114:Nat×Nat:=(145878246,1813989)
private def rt115:Nat×Nat:=(51805666,5365249)
private def rt116:Nat×Nat:=(61557684,4491724)
private def rt117:Nat×Nat:=(60496322,4575634)
private def rt118:Nat×Nat:=(120427683,2233298)
private def rt119:Nat×Nat:=(126093585,2124513)
private def rt120:Nat×Nat:=(72267781,3809134)
private def rt121:Nat×Nat:=(59209131,4677398)
private def rt122:Nat×Nat:=(119625952,2248692)
private def rt123:Nat×Nat:=(105131842,2573603)
private def rt124:Nat×Nat:=(81848108,3346454)
private def rt125:Nat×Nat:=(99404472,2733481)
private def rt126:Nat×Nat:=(113929282,2363844)
private def rt127:Nat×Nat:=(137512115,1939974)
private def rt128:Nat×Nat:=(115880741,2320600)
private def rt129:Nat×Nat:=(140122065,1900671)
private def rt130:Nat×Nat:=(128553391,2077285)
private def rt131:Nat×Nat:=(102883202,2632639)
private def rt132:Nat×Nat:=(163234860,1611900)
private def rt133:Nat×Nat:=(149144842,1772803)
private def rt134:Nat×Nat:=(51798125,5366064)
private def rt135:Nat×Nat:=(107347440,2520776)
private def rt136:Nat×Nat:=(115544108,2327063)
private def rt137:Nat×Nat:=(128031640,2087302)
private def rt138:Nat×Nat:=(113835247,2366086)
private def rt139:Nat×Nat:=(86081074,3173815)
private def rt140:Nat×Nat:=(92380040,2950197)
private def rt141:Nat×Nat:=(126738585,2112129)
private def rt142:Nat×Nat:=(137589825,1938803)
private def rt143:Nat×Nat:=(126738723,2112126)
private def rt144:Nat×Nat:=(133049221,2007180)
private def rt145:Nat×Nat:=(111933653,2411426)
private def rt146:Nat×Nat:=(127205141,2103171)
private def rt147:Nat×Nat:=(196626753,1312680)
private def rt148:Nat×Nat:=(127303481,2101283)
private def rt149:Nat×Nat:=(61187795,4520967)
private def rt150:Nat×Nat:=(114121731,2359256)
private def rt151:Nat×Nat:=(128445976,2079347)
private def rt152:Nat×Nat:=(107953076,2506336)
private def rt153:Nat×Nat:=(123987716,2164946)
private def rt154:Nat×Nat:=(46163630,6036390)
private def rt155:Nat×Nat:=(135832674,1965264)
private def rt156:Nat×Nat:=(70061033,3929597)
private def rt157:Nat×Nat:=(183082105,1424862)
private def rt158:Nat×Nat:=(58658058,4720965)
private def rt159:Nat×Nat:=(183238344,1423568)
private def rt160:Nat×Nat:=(73524424,3740536)
private def rt161:Nat×Nat:=(162039792,1625547)
private def rt162:Nat×Nat:=(42575870,6556766)
private def rt163:Nat×Nat:=(84830077,3224837)
private def rt164:Nat×Nat:=(98126691,2770522)
private def rt165:Nat×Nat:=(113724866,2368718)
private def rt166:Nat×Nat:=(108540520,2492329)
private def rt167:Nat×Nat:=(125897133,2128285)
private def rt168:Nat×Nat:=(179759902,1452378)
private def rt169:Nat×Nat:=(94205547,2886970)
private def rt170:Nat×Nat:=(101999331,2658261)
private def rt171:Nat×Nat:=(234534827,1082015)
private def rt172:Nat×Nat:=(186502644,1396532)
private def rt173:Nat×Nat:=(133126210,2006020)
private def rt174:Nat×Nat:=(110380307,2448463)
private def rt175:Nat×Nat:=(124064705,2163468)
private def rt176:Nat×Nat:=(128522965,2077869)
private def rt177:Nat×Nat:=(142547411,1864148)
private def rt178:Nat×Nat:=(201781705,1269985)
private def rt179:Nat×Nat:=(139711414,1906855)
private def rt180:Nat×Nat:=(166340010,1576441)
private def rt181:Nat×Nat:=(190111395,1366643)
private def rt182:Nat×Nat:=(114707781,2345282)
private def rt183:Nat×Nat:=(52342175,5307281)
private def rt184:Nat×Nat:=(44006732,6337714)
private def rt185:Nat×Nat:=(85389729,3202011)
private def rt186:Nat×Nat:=(102342814,2648304)
private def rt187:Nat×Nat:=(56715303,4889766)
private def rt188:Nat×Nat:=(62190866,4445399)
private def rt189:Nat×Nat:=(116888423,2301252)
private def rt190:Nat×Nat:=(46413253,6003968)
private def rt191:Nat×Nat:=(46905026,5940096)
private def rt192:Nat×Nat:=(123461076,2175057)
private def rt193:Nat×Nat:=(51487781,5399596)
private def rt194:Nat×Nat:=(88844550,3072650)
private def rt195:Nat×Nat:=(60583424,4568748)
private def rt196:Nat×Nat:=(45062886,6188212)
private def rt197:Nat×Nat:=(85802821,3185164)
private def rt198:Nat×Nat:=(69798756,3944377)
private def rt199:Nat×Nat:=(51966472,5347875)
private def rt200:Nat×Nat:=(204059258,1254112)
private def rt201:Nat×Nat:=(112880368,2388854)
private def rt202:Nat×Nat:=(113543247,2373048)
private def rt203:Nat×Nat:=(66810429,4130380)
private def rt204:Nat×Nat:=(123676377,2170923)
private def rt205:Nat×Nat:=(123791723,2168709)
private def rt206:Nat×Nat:=(60006644,4614347)
private def rt207:Nat×Nat:=(113516095,2373696)
private def rt208:Nat×Nat:=(180696484,1444621)
private def rt209:Nat×Nat:=(126170088,2123044)
private def rt210:Nat×Nat:=(119883215,2243752)
private def rt211:Nat×Nat:=(132634885,2013419)
private def rt212:Nat×Nat:=(119883353,2243750)
private def rt213:Nat×Nat:=(110808894,2438244)
private def rt214:Nat×Nat:=(131786450,2026195)
private def rt215:Nat×Nat:=(94136084,2889376)
private def rt216:Nat×Nat:=(125561559,2134728)
private def rt217:Nat×Nat:=(112697047,2393224)
private def rt218:Nat×Nat:=(126992142,2107261)
private def rt219:Nat×Nat:=(159090413,1659228)
private def rt220:Nat×Nat:=(53815573,5160339)
private def rt221:Nat×Nat:=(113637495,2370801)
private def rt222:Nat×Nat:=(107631182,2514011)
private def rt223:Nat×Nat:=(113637688,2370797)
private def rt224:Nat×Nat:=(78816021,3480678)
private def rt225:Nat×Nat:=(153025573,1728486)
private def rt226:Nat×Nat:=(113599186,2371715)
private def rt227:Nat×Nat:=(145903998,1813601)
private def rt228:Nat×Nat:=(47792514,5824826)
private def rt229:Nat×Nat:=(125797078,2130206)
private def rt230:Nat×Nat:=(64276688,4298557)
private def rt231:Nat×Nat:=(55404429,5005411)
private def rt232:Nat×Nat:=(114008656,2361952)
private def rt233:Nat×Nat:=(70225614,3920612)
private def rt234:Nat×Nat:=(200115478,1283785)
private def rt235:Nat×Nat:=(122068283,2201799)
private def rt236:Nat×Nat:=(122068421,2201796)
private def rt237:Nat×Nat:=(128863570,2071329)
private def rt238:Nat×Nat:=(128863708,2071327)
private def rt239:Nat×Nat:=(76736362,3579327)
private def rt240:Nat×Nat:=(124401307,2157005)
private def rt241:Nat×Nat:=(157058872,1682428)
private def rt242:Nat×Nat:=(160156168,1647058)
private def rt243:Nat×Nat:=(147763060,1788582)
private def rt244:Nat×Nat:=(99034360,2744210)
private def rt245:Nat×Nat:=(106286850,2546064)
private def rt246:Nat×Nat:=(169451981,1540903)
private def rt247:Nat×Nat:=(124618127,2152842)
private def rt248:Nat×Nat:=(162196031,1623763)
private def rt249:Nat×Nat:=(230767477,1103289)
private def rt250:Nat×Nat:=(104336375,2592569)
private def rt251:Nat×Nat:=(108620962,2490411)
private def rt252:Nat×Nat:=(43817006,6365971)
private def rt253:Nat×Nat:=(87786368,3109301)
private def rt254:Nat×Nat:=(62759721,4405352)
private def rt255:Nat×Nat:=(153159224,1726960)
private def rt256:Nat×Nat:=(143094502,1855909)
private def rt257:Nat×Nat:=(143094547,1855909)
private def rt258:Nat×Nat:=(116047142,2317405)
private def rt259:Nat×Nat:=(113599378,2371710)
private def rt260:Nat×Nat:=(137315032,1942941)
private def rt261:Nat×Nat:=(173409473,1504974)
private def rt262:Nat×Nat:=(162464168,1620701)
private def rt263:Nat×Nat:=(112498308,2397963)
private def rt264:Nat×Nat:=(206802805,1238619)
private def rt265:Nat×Nat:=(161522282,1631457)
private def rt266:Nat×Nat:=(162110635,1624738)
private def rt267:Nat×Nat:=(227027890,1124407)
private def rt268:Nat×Nat:=(43681091,6386865)
private def rt269:Nat×Nat:=(85262361,3207206)
private def rt270:Nat×Nat:=(121677070,2209310)
private def rt271:Nat×Nat:=(86212632,3168450)
private def rt272:Nat×Nat:=(112528453,2397244)
private def rt273:Nat×Nat:=(144075350,1841139)
private def rt274:Nat×Nat:=(118754111,2265431)
private def rt275:Nat×Nat:=(211733730,1210774)
private def rt276:Nat×Nat:=(107416810,2519122)
private def rt277:Nat×Nat:=(107926530,2506969)
private def rt278:Nat×Nat:=(117609069,2287416)
private def rt279:Nat×Nat:=(147048846,1796738)
private def rt280:Nat×Nat:=(173338629,1505561)
private def rt281:Nat×Nat:=(48670605,5719596)
private def rt282:Nat×Nat:=(83184534,3291949)
private def rt283:Nat×Nat:=(107497990,2517186)
private def rt284:Nat×Nat:=(45247868,6162028)
private def rt285:Nat×Nat:=(87278981,3126874)
private def rt286:Nat×Nat:=(144404925,1836176)
private def rt287:Nat×Nat:=(55863746,4964890)
private def rt288:Nat×Nat:=(55557339,4991921)
private def rt289:Nat×Nat:=(180163399,1449036)
private def rt290:Nat×Nat:=(98581744,2757331)
private def rt291:Nat×Nat:=(56542007,4905054)
private def rt292:Nat×Nat:=(99223056,2738740)
private def rt293:Nat×Nat:=(128134637,2085325)
private def rt294:Nat×Nat:=(39837411,7017432)
private def rt295:Nat×Nat:=(44654039,6246086)
private def rt296:Nat×Nat:=(128314315,2081875)
private def rt297:Nat×Nat:=(127171820,2103811)
private def rt298:Nat×Nat:=(87167741,3130727)
private def rt299:Nat×Nat:=(104924940,2578536)
private def rt300:Nat×Nat:=(63338739,4364589)
private def rt301:Nat×Nat:=(124267181,2159580)
private def rt302:Nat×Nat:=(148334933,1782052)
private def rt303:Nat×Nat:=(153140529,1727174)
private def rt304:Nat×Nat:=(132018087,2022707)
private def rt305:Nat×Nat:=(95048763,2859746)
private def rt306:Nat×Nat:=(151487672,1746049)
private def rt307:Nat×Nat:=(127502117,2097469)
private def rt308:Nat×Nat:=(137692822,1937252)
private def rt309:Nat×Nat:=(127502255,2097467)
private def rt310:Nat×Nat:=(45305498,6153870)
private def rt311:Nat×Nat:=(180132726,1449290)
private def rt312:Nat×Nat:=(119250878,2255893)
private def rt313:Nat×Nat:=(136110724,1961077)
private def rt314:Nat×Nat:=(45914316,6068771)
private def rt315:Nat×Nat:=(56827661,4879854)
private def rt316:Nat×Nat:=(109528125,2468782)
private def rt317:Nat×Nat:=(112697185,2393221)
private def rt318:Nat×Nat:=(44175398,6313839)
private def rt319:Nat×Nat:=(85455699,3199321)
private def rt320:Nat×Nat:=(48639013,5723347)
private def rt321:Nat×Nat:=(98974225,2745953)
private def rt322:Nat×Nat:=(273031284,912324)
private def rt323:Nat×Nat:=(57550930,4816047)
private def rt324:Nat×Nat:=(136151760,1960459)
private def rt325:Nat×Nat:=(44673180,6243376)
private def rt326:Nat×Nat:=(85650396,3191380)
private def rt327:Nat×Nat:=(64159409,4306814)
private def rt328:Nat×Nat:=(127291922,2101505)
private def rt329:Nat×Nat:=(42477226,6571930)
private def rt330:Nat×Nat:=(48795799,5704734)
private def rt331:Nat×Nat:=(132950881,2008660)
private def rt332:Nat×Nat:=(45821642,6080808)
private def rt333:Nat×Nat:=(138004161,1932564)
private def rt334:Nat×Nat:=(62851653,4398880)
private def rt335:Nat×Nat:=(70396152,3911303)
private def rt336:Nat×Nat:=(129948961,2053866)
private def rt337:Nat×Nat:=(112638570,2394619)
private def rt338:Nat×Nat:=(112180712,2405536)
private def rt339:Nat×Nat:=(124170409,2161438)
private def rt340:Nat×Nat:=(146415697,1805896)
private def rt341:Nat×Nat:=(59834698,4627941)
private def rt342:Nat×Nat:=(122210937,2199060)
private def rt343:Nat×Nat:=(124714551,2150991)
private def rt344:Nat×Nat:=(107282460,2522325)
private def rt345:Nat×Nat:=(109406613,2471679)
private def rt346:Nat×Nat:=(47250297,5895251)
private def rt347:Nat×Nat:=(54626596,5080954)
private def rt348:Nat×Nat:=(57022588,4862657)
private def rt349:Nat×Nat:=(114838128,2342174)
private def rt350:Nat×Nat:=(113977987,2362683)
private def rt351:Nat×Nat:=(128347636,2081235)
private def rt352:Nat×Nat:=(118853219,2263528)
private def rt353:Nat×Nat:=(55240629,5020851)
private def rt354:Nat×Nat:=(132200786,2019956)
private def rt355:Nat×Nat:=(119173417,2257380)
private def rt356:Nat×Nat:=(132102446,2021437)
private def rt357:Nat×Nat:=(43097224,6476620)
private def rt358:Nat×Nat:=(85033994,3216520)
private def rt359:Nat×Nat:=(148187903,1783731)
private def rt360:Nat×Nat:=(139838443,1904942)
private def rt361:Nat×Nat:=(178748801,1460752)
private def rt362:Nat×Nat:=(171407430,1521556)
private def rt363:Nat×Nat:=(255788372,972911)
private def rt364:Nat×Nat:=(192921777,1343366)
private def rt365:Nat×Nat:=(273378407,911104)
private def rt366:Nat×Nat:=(244748419,1024338)
private def rt367:Nat×Nat:=(134003331,1992812)
private def rt368:Nat×Nat:=(75402597,3642595)
private def rt369:Nat×Nat:=(61759603,4475760)
private def rt370:Nat×Nat:=(81848088,3346455)
private def rt371:Nat×Nat:=(88226231,3094066)
private def rt372:Nat×Nat:=(70845915,3886751)
private def rt373:Nat×Nat:=(152563013,1733769)
private def rt374:Nat×Nat:=(129439579,2061537)
private def rt375:Nat×Nat:=(46304022,6018155)
private def rt376:Nat×Nat:=(124401131,2157008)
private def rt377:Nat×Nat:=(126476271,2117165)
private def rt378:Nat×Nat:=(110504152,2445510)
private def rt379:Nat×Nat:=(232040709,1096099)
private def rt380:Nat×Nat:=(146531838,1804147)
private def rt381:Nat×Nat:=(221500971,1155618)
private def rt382:Nat×Nat:=(93425685,2913981)
private def rt383:Nat×Nat:=(156936272,1683828)
private def rt384:Nat×Nat:=(132691560,2012565)
private def rt385:Nat×Nat:=(111452771,2422892)
private def rt386:Nat×Nat:=(48187954,5776893)
private def rt387:Nat×Nat:=(97530162,2787814)
private def rt388:Nat×Nat:=(127107488,2105046)
private def rt389:Nat×Nat:=(92196762,2956545)
private def rt390:Nat×Nat:=(142806635,1860244)
private def rt391:Nat×Nat:=(113666645,2370106)
private def rt392:Nat×Nat:=(128249983,2083110)
private def rt393:Nat×Nat:=(182977553,1425728)
private def rt394:Nat×Nat:=(241781641,1041092)
private def rt395:Nat×Nat:=(132733323,2011937)
private def rt396:Nat×Nat:=(120646747,2229092)
private def rt397:Nat×Nat:=(132737882,2011868)
private def rt398:Nat×Nat:=(120646885,2229090)
private def rt399:Nat×Nat:=(170389250,1530200)
private def rt400:Nat×Nat:=(152377705,1735885)
private def rt401:Nat×Nat:=(220310519,1162340)
private def rt402:Nat×Nat:=(182263437,1431643)
private def rt403:Nat×Nat:=(111101811,2431260)
private def rt404:Nat×Nat:=(100440834,2703439)
private def rt405:Nat×Nat:=(140451243,1895714)
private def rt406:Nat×Nat:=(124212219,2160635)
private def rt407:Nat×Nat:=(97027031,2802399)
private def rt408:Nat×Nat:=(104666396,2584701)
private def rt409:Nat×Nat:=(147775555,1788440)
private def rt410:Nat×Nat:=(148774638,1777031)
private def rt411:Nat×Nat:=(153472723,1723380)
private def rt412:Nat×Nat:=(224412996,1139173)
private def rt413:Nat×Nat:=(131889447,2024644)
private def rt414:Nat×Nat:=(177049140,1474829)
private def rt415:Nat×Nat:=(137310111,1943015)
private def rt416:Nat×Nat:=(58399012,4741445)
private def rt417:Nat×Nat:=(119607364,2249049)
private def rt418:Nat×Nat:=(121722124,2208445)
private def rt419:Nat×Nat:=(160175614,1646836)
private def rt420:Nat×Nat:=(220407716,1161792)
private def rt421:Nat×Nat:=(179513002,1454423)
private def rt422:Nat×Nat:=(189118390,1374867)
private def rt423:Nat×Nat:=(82305141,3327814)
private def rt424:Nat×Nat:=(148522266,1779913)
private def rt425:Nat×Nat:=(62886244,4396445)
private def rt426:Nat×Nat:=(62886264,4396443)
private def rt427:Nat×Nat:=(161793055,1628365)
private def rt428:Nat×Nat:=(272405663,914522)
private def rt429:Nat×Nat:=(262595681,948992)
private def rt430:Nat×Nat:=(231334608,1100087)
private def rt431:Nat×Nat:=(191832705,1352386)
private def rt432:Nat×Nat:=(131753062,2026698)
private def rt433:Nat×Nat:=(55729973,4976691)
private def rt434:Nat×Nat:=(115068776,2336675)
private def rt435:Nat×Nat:=(59351233,4666163)
private def rt436:Nat×Nat:=(183152949,1424275)
private def rt437:Nat×Nat:=(263568425,945574)
private def rt438:Nat×Nat:=(167295004,1565535)
private def rt439:Nat×Nat:=(197652238,1304187)
private def rt440:Nat×Nat:=(140756686,1891114)
private def rt441:Nat×Nat:=(170464090,1529369)
private def rt442:Nat×Nat:=(151064608,1750880)
private def rt443:Nat×Nat:=(199284291,1290670)
private def rt444:Nat×Nat:=(106819167,2533372)
private def rt445:Nat×Nat:=(171662053,1519447)
private def rt446:Nat×Nat:=(56837733,4878965)
private def rt447:Nat×Nat:=(109649291,2465893)
private def rt448:Nat×Nat:=(111933707,2411425)
private def rt449:Nat×Nat:=(161512265,1631572)
private def rt450:Nat×Nat:=(174436514,1496468)
private def rt451:Nat×Nat:=(123881067,2166993)
private def rt452:Nat×Nat:=(44338360,6290771)
private def rt453:Nat×Nat:=(141502302,1879886)
private def rt454:Nat×Nat:=(111011717,2433408)
private def rt455:Nat×Nat:=(194270525,1332196)
private def rt456:Nat×Nat:=(57258645,4841832)
private def rt457:Nat×Nat:=(121677108,2209309)
private def rt458:Nat×Nat:=(62759741,4405350)
private def rt459:Nat×Nat:=(124769989,2149926)
private def rt460:Nat×Nat:=(103026643,2628481)
private def rt461:Nat×Nat:=(106094956,2550639)
private def rt462:Nat×Nat:=(172816716,1509884)
private def rt463:Nat×Nat:=(107970346,2505924)
private def rt464:Nat×Nat:=(52610033,5278340)
private def rt465:Nat×Nat:=(105962612,2553795)
private def rt466:Nat×Nat:=(121922369,2204600)
private def rt467:Nat×Nat:=(104091076,2598418)
private def rt468:Nat×Nat:=(147839507,1787709)
private def rt469:Nat×Nat:=(53689051,5172723)
private def rt470:Nat×Nat:=(121922408,2204600)
private def rt471:Nat×Nat:=(140433906,1895975)
private def rt472:Nat×Nat:=(50999648,5452337)
private def rt473:Nat×Nat:=(161926705,1626839)
private def rt474:Nat×Nat:=(161457816,1632193)
private def rt475:Nat×Nat:=(199520946,1288710)
private def rt476:Nat×Nat:=(263415999,946110)
private def rt477:Nat×Nat:=(171305305,1522402)
private def rt478:Nat×Nat:=(119061543,2259528)
private def rt479:Nat×Nat:=(202458650,1264378)
private def rt480:Nat×Nat:=(108047966,2504073)
private def rt481:Nat×Nat:=(173494868,1504267)
private def rt482:Nat×Nat:=(198233575,1299372)
private def rt483:Nat×Nat:=(218382845,1173226)
private def rt484:Nat×Nat:=(108429011,2494988)
private def rt485:Nat×Nat:=(108429223,2494983)
private def rt486:Nat×Nat:=(110558572,2444212)
private def rt487:Nat×Nat:=(101838978,2662909)
private def rt488:Nat×Nat:=(101121183,2683717)
private def rt489:Nat×Nat:=(126877003,2109471)
private def rt490:Nat×Nat:=(118711525,2266249)
private def rt491:Nat×Nat:=(101113627,2683936)
private def rt492:Nat×Nat:=(117148625,2296256)
private def rt493:Nat×Nat:=(117148817,2296253)
private def rt494:Nat×Nat:=(187507789,1388207)
private def rt495:Nat×Nat:=(154721023,1709125)
private def rt496:Nat×Nat:=(55553777,4992235)
private def rt497:Nat×Nat:=(91890137,2967165)
private def rt498:Nat×Nat:=(91126596,2993611)
private def rt499:Nat×Nat:=(127542923,2096686)
private def rt500:Nat×Nat:=(47921684,5808503)
private def rt501:Nat×Nat:=(47615277,5847846)
private def rt502:Nat×Nat:=(90639682,3010475)
private def rt503:Nat×Nat:=(85464700,3198954)
private def rt504:Nat×Nat:=(41501269,6730717)
private def rt505:Nat×Nat:=(98876928,2748774)
private def rt506:Nat×Nat:=(45260483,6160242)
private def rt507:Nat×Nat:=(81593281,3356847)
private def rt508:Nat×Nat:=(45826852,6080131)
private def rt509:Nat×Nat:=(272609579,913806)
private def rt510:Nat×Nat:=(181217927,1440302)
private def rt511:Nat×Nat:=(120623159,2229545)
private def rt512:Nat×Nat:=(187979436,1384301)
private def rt513:Nat×Nat:=(44141084,6318696)
private def rt514:Nat×Nat:=(45416534,6138152)
private def rt515:Nat×Nat:=(48924034,5689511)
private def rt516:Nat×Nat:=(91416465,2983571)
private def rt517:Nat×Nat:=(47193923,5902573)
private def rt518:Nat×Nat:=(47402808,5875442)
private def rt519:Nat×Nat:=(124771312,2149901)
private def rt520:Nat×Nat:=(98982736,2745707)
private def rt521:Nat×Nat:=(122966995,2184544)
private def rt522:Nat×Nat:=(160092201,1647788)
private def rt523:Nat×Nat:=(149357599,1770373)
private def rt524:Nat×Nat:=(60356052,4586723)
private def rt525:Nat×Nat:=(122414854,2195145)
private def rt526:Nat×Nat:=(125801217,2130127)
private def rt527:Nat×Nat:=(181271953,1439854)
private def rt528:Nat×Nat:=(66011801,4180089)
private def rt529:Nat×Nat:=(124626982,2152672)
private def rt530:Nat×Nat:=(137589600,1938807)
private def rt531:Nat×Nat:=(62720047,4408145)
private def rt532:Nat×Nat:=(123339481,2177392)
private def rt533:Nat×Nat:=(130728535,2042126)
private def rt534:Nat×Nat:=(70912606,3883111)
private def rt535:Nat×Nat:=(126543829,2115868)
private def rt536:Nat×Nat:=(147804437,1788110)
private def rt537:Nat×Nat:=(167128187,1567440)
private def rt538:Nat×Nat:=(63505293,4352863)
private def rt539:Nat×Nat:=(123646613,2171495)
private def rt540:Nat×Nat:=(132365238,2017480)
private def rt541:Nat×Nat:=(65656774,4202187)
private def rt542:Nat×Nat:=(65657812,4202122)
private def rt543:Nat×Nat:=(97416175,2791119)
private def rt544:Nat×Nat:=(120420860,2233429)
private def rt545:Nat×Nat:=(173807341,1501679)
private def rt546:Nat×Nat:=(119642643,2248371)
private def rt547:Nat×Nat:=(163494967,1608930)
private def rt548:Nat×Nat:=(234250528,1083620)
private def rt549:Nat×Nat:=(103378838,2618271)
private def rt550:Nat×Nat:=(111173973,2429539)
private def rt551:Nat×Nat:=(65248723,4230126)
private def rt552:Nat×Nat:=(86719329,3147785)
private def rt553:Nat×Nat:=(108379115,2496178)
private def rt554:Nat×Nat:=(124279185,2159350)
private def rt555:Nat×Nat:=(125519498,2135536)
private def rt556:Nat×Nat:=(94687371,2870282)
private def rt557:Nat×Nat:=(108294222,2498202)
private def rt558:Nat×Nat:=(124221106,2160465)
private def rt559:Nat×Nat:=(247253307,1010193)
private def rt560:Nat×Nat:=(111011679,2433409)
private def rt561:Nat×Nat:=(194270457,1332196)
private def rt562:Nat×Nat:=(132432114,2016472)
private def rt563:Nat×Nat:=(57258625,4841834)
private def rt564:Nat×Nat:=(102725921,2637198)
private def rt565:Nat×Nat:=(126904704,2108940)
private def rt566:Nat×Nat:=(100758451,2694232)
private def rt567:Nat×Nat:=(183464881,1421692)
private def rt568:Nat×Nat:=(107378136,2520044)
private def rt569:Nat×Nat:=(90997139,2998095)
private def rt570:Nat×Nat:=(122545421,2192638)
private def rt571:Nat×Nat:=(63207608,4373821)
private def rt572:Nat×Nat:=(138810149,1920427)
private def rt573:Nat×Nat:=(130549236,2044826)
private def rt574:Nat×Nat:=(138103790,1931064)
private def rt575:Nat×Nat:=(130549374,2044824)
private def rt576:Nat×Nat:=(139778332,1905847)
private def rt577:Nat×Nat:=(148022015,1785625)
private def rt578:Nat×Nat:=(142209114,1869242)
private def rt579:Nat×Nat:=(148022153,1785624)
private def rt580:Nat×Nat:=(138314973,1927883)
private def rt581:Nat×Nat:=(131662108,2028068)
private def rt582:Nat×Nat:=(99733741,2723936)
private def rt583:Nat×Nat:=(141650829,1877649)
private def rt584:Nat×Nat:=(51441583,5404587)
private def rt585:Nat×Nat:=(138391963,1926724)
private def rt586:Nat×Nat:=(128967999,2069324)
private def rt587:Nat×Nat:=(139436765,1910991)
private def rt588:Nat×Nat:=(128968137,2069322)
private def rt589:Nat×Nat:=(141886595,1874099)
private def rt590:Nat×Nat:=(140877502,1889295)
private def rt591:Nat×Nat:=(141886733,1874097)
private def rt592:Nat×Nat:=(138450162,1925848)
private def rt593:Nat×Nat:=(66670999,4139058)
private def rt594:Nat×Nat:=(128109469,2085808)
private def rt595:Nat×Nat:=(115884001,2320537)
private def rt596:Nat×Nat:=(129077652,2067219)
private def rt597:Nat×Nat:=(117932468,2281207)
private def rt598:Nat×Nat:=(130149611,2050844)
private def rt599:Nat×Nat:=(127614293,2095315)
private def rt600:Nat×Nat:=(238265599,1060947)
private def rt601:Nat×Nat:=(222747895,1148576)
private def rt602:Nat×Nat:=(144943208,1828070)
private def rt603:Nat×Nat:=(121569356,2211378)
private def rt604:Nat×Nat:=(125164662,2142348)
private def rt605:Nat×Nat:=(176810524,1476806)
private def rt606:Nat×Nat:=(133006774,2007819)
private def rt607:Nat×Nat:=(126216247,2122158)
private def rt608:Nat×Nat:=(132356468,2017612)
private def rt609:Nat×Nat:=(133974957,1993239)
private def rt610:Nat×Nat:=(126443001,2117804)
private def rt611:Nat×Nat:=(132511598,2015276)
private def rt612:Nat×Nat:=(117811062,2283538)
private def rt613:Nat×Nat:=(98314625,2765074)
private def rt614:Nat×Nat:=(165191463,1589557)
private def rt615:Nat×Nat:=(139635272,1908001)
private def rt616:Nat×Nat:=(117315430,2293054)
private def rt617:Nat×Nat:=(50709618,5483674)
private def rt618:Nat×Nat:=(181245478,1440074)
private def rt619:Nat×Nat:=(244206889,1027396)
private def rt620:Nat×Nat:=(98759997,2752163)
private def rt621:Nat×Nat:=(189587768,1370980)
private def rt622:Nat×Nat:=(157668824,1675462)
private def rt623:Nat×Nat:=(247253394,1010192)
private def rt624:Nat×Nat:=(109228229,2475932)
private def rt625:Nat×Nat:=(157668769,1675463)
private def rt626:Nat×Nat:=(154980242,1706165)
private def rt627:Nat×Nat:=(213364165,1201567)
private def rt628:Nat×Nat:=(179592761,1453762)
private def rt629:Nat×Nat:=(44922227,6208123)
private def rt630:Nat×Nat:=(87151613,3131286)
private def rt631:Nat×Nat:=(143365669,1851826)
private def rt632:Nat×Nat:=(164798855,1594040)
private def rt633:Nat×Nat:=(287649271,860961)
private def rt634:Nat×Nat:=(207372160,1235404)
private def rt635:Nat×Nat:=(262799597,948276)
private def rt636:Nat×Nat:=(171474451,1521001)
private def rt637:Nat×Nat:=(218081742,1174926)
private def rt638:Nat×Nat:=(212286415,1207653)
private def rt639:Nat×Nat:=(193374971,1339613)
private def rt640:Nat×Nat:=(102070359,2656202)
private def rt641:Nat×Nat:=(167656740,1561404)
private def rt642:Nat×Nat:=(111752898,2415736)
private def rt643:Nat×Nat:=(109709724,2464452)
private def rt644:Nat×Nat:=(124804880,2149256)
private def rt645:Nat×Nat:=(319451754,749215)
private def rt646:Nat×Nat:=(162697187,1618040)
private def rt647:Nat×Nat:=(140252013,1898714)
private def rt648:Nat×Nat:=(58920366,4700227)
private def rt649:Nat×Nat:=(119811281,2245133)
private def rt650:Nat×Nat:=(122808791,2187581)
private def rt651:Nat×Nat:=(166653376,1572862)
private def rt652:Nat×Nat:=(63599123,4346258)
private def rt653:Nat×Nat:=(121641278,2209997)
private def rt654:Nat×Nat:=(132560809,2014534)
private def rt655:Nat×Nat:=(195648518,1320782)
private def rt656:Nat×Nat:=(68737540,4010430)
private def rt657:Nat×Nat:=(123651062,2171410)
private def rt658:Nat×Nat:=(143270906,1853253)
private def rt659:Nat×Nat:=(160295204,1645470)
private def rt660:Nat×Nat:=(62472350,4425583)
private def rt661:Nat×Nat:=(121200565,2218459)
private def rt662:Nat×Nat:=(130212256,2049901)
private def rt663:Nat×Nat:=(202249824,1266108)
private def rt664:Nat×Nat:=(115660304,2324832)
private def rt665:Nat×Nat:=(185158283,1407666)
private def rt666:Nat×Nat:=(61542040,4492960)
private def rt667:Nat×Nat:=(115387209,2330076)
private def rt668:Nat×Nat:=(112697239,2393220)
private def rt669:Nat×Nat:=(82971976,3300618)
private def rt670:Nat×Nat:=(155262284,1702944)
private def rt671:Nat×Nat:=(194761231,1328131)
private def rt672:Nat×Nat:=(70784794,3890088)
private def rt673:Nat×Nat:=(78945388,3474541)
private def rt674:Nat×Nat:=(126485373,2116991)
private def rt675:Nat×Nat:=(143726218,1846396)
private def rt676:Nat×Nat:=(115900658,2320217)
private def rt677:Nat×Nat:=(59780309,4632241)
private def rt678:Nat×Nat:=(86120698,3172199)
private def rt679:Nat×Nat:=(212934959,1203991)
private def rt680:Nat×Nat:=(107587547,2515051)
private def rt681:Nat×Nat:=(106858488,2532434)
private def rt682:Nat×Nat:=(150791821,1753995)
private def rt683:Nat×Nat:=(134281160,1988628)
private def rt684:Nat×Nat:=(212934891,1203991)
private def rt685:Nat×Nat:=(108076306,2503398)
private def rt686:Nat×Nat:=(108317402,2497649)
private def rt687:Nat×Nat:=(125061030,2144338)
private def rt688:Nat×Nat:=(83233334,3289959)
private def rt689:Nat×Nat:=(144382618,1836512)
private def rt690:Nat×Nat:=(110633809,2442419)
private def rt691:Nat×Nat:=(125821698,2129733)
private def rt692:Nat×Nat:=(137923824,1933774)
private def rt693:Nat×Nat:=(122848905,2186811)
private def rt694:Nat×Nat:=(131709324,2027357)
private def rt695:Nat×Nat:=(56099153,4944122)
private def rt696:Nat×Nat:=(106726144,2535590)
private def rt697:Nat×Nat:=(83479463,3279920)
private def rt698:Nat×Nat:=(150603721,1756143)
private def rt699:Nat×Nat:=(108172347,2501108)
private def rt700:Nat×Nat:=(124137728,2162066)
private def rt701:Nat×Nat:=(71727918,3838604)
private def rt702:Nat×Nat:=(144860410,1829317)
private def rt703:Nat×Nat:=(107793783,2510134)
private def rt704:Nat×Nat:=(123878738,2167038)
private def rt705:Nat×Nat:=(62954376,4391648)
private def rt706:Nat×Nat:=(78783967,3482198)
private def rt707:Nat×Nat:=(110128099,2454476)
private def rt708:Nat×Nat:=(125475725,2136376)
private def rt709:Nat×Nat:=(120138445,2238852)
private def rt710:Nat×Nat:=(108329062,2497371)
private def rt711:Nat×Nat:=(124244942,2160007)
private def rt712:Nat×Nat:=(75359912,3644619)
private def rt713:Nat×Nat:=(124029326,2164147)
private def rt714:Nat×Nat:=(68055696,4052870)
private def rt715:Nat×Nat:=(86705591,3148345)
private def rt716:Nat×Nat:=(83933252,3261413)
private def rt717:Nat×Nat:=(83233354,3289958)
private def rt718:Nat×Nat:=(112131267,2406714)
private def rt719:Nat×Nat:=(213364232,1201567)
private def rt720:Nat×Nat:=(103529677,2613899)
private def rt721:Nat×Nat:=(112263611,2403559)
private def rt722:Nat×Nat:=(184570264,1412537)
private def rt723:Nat×Nat:=(154200159,1715073)
private def rt724:Nat×Nat:=(98313725,2765100)
private def rt725:Nat×Nat:=(60316664,4589837)
private def rt726:Nat×Nat:=(123085160,2182275)
private def rt727:Nat×Nat:=(147462255,1792017)
private def rt728:Nat×Nat:=(152543500,1733992)
private def rt729:Nat×Nat:=(125719121,2131703)
private def rt730:Nat×Nat:=(143902196,1843746)
private def rt731:Nat×Nat:=(149464057,1769158)
private def rt732:Nat×Nat:=(133662198,1997949)
private def rt733:Nat×Nat:=(122932069,2185214)
private def rt734:Nat×Nat:=(122932207,2185212)
private def rt735:Nat×Nat:=(134677323,1982662)
private def rt736:Nat×Nat:=(140422605,1896145)
private def rt737:Nat×Nat:=(136311498,1958053)
private def rt738:Nat×Nat:=(140422743,1896143)
private def rt739:Nat×Nat:=(133439597,2001301)
private def rt740:Nat×Nat:=(200511376,1280507)
private def rt741:Nat×Nat:=(127691283,2093837)
private def rt742:Nat×Nat:=(114162929,2358273)
private def rt743:Nat×Nat:=(128736085,2073777)
private def rt744:Nat×Nat:=(114163067,2358270)
private def rt745:Nat×Nat:=(117508422,2289348)
private def rt746:Nat×Nat:=(129524247,2060262)
private def rt747:Nat×Nat:=(131569826,2029457)
private def rt748:Nat×Nat:=(127749482,2092720)
private def rt749:Nat×Nat:=(220950223,1158728)
private def rt750:Nat×Nat:=(183586900,1420681)
private def rt751:Nat×Nat:=(129260158,2064238)
private def rt752:Nat×Nat:=(122545350,2192639)
private def rt753:Nat×Nat:=(63207571,4373823)
private def rt754:Nat×Nat:=(127916458,2089514)
private def rt755:Nat×Nat:=(114982507,2338732)
private def rt756:Nat×Nat:=(128931583,2070023)
private def rt757:Nat×Nat:=(117904222,2281749)
private def rt758:Nat×Nat:=(129934472,2054084)
private def rt759:Nat×Nat:=(136814787,1950474)
private def rt760:Nat×Nat:=(127693857,2093788)
private def rt761:Nat×Nat:=(255714329,973171)
private def rt762:Nat×Nat:=(201689535,1270749)
private def rt763:Nat×Nat:=(263221302,946794)
private def rt764:Nat×Nat:=(163431024,1609660)
private def rt765:Nat×Nat:=(273225981,911640)
private def rt766:Nat×Nat:=(201370378,1273392)
private def rt767:Nat×Nat:=(135487386,1970464)
private def rt768:Nat×Nat:=(69882937,3939318)
private def rt769:Nat×Nat:=(133855209,1995042)
private def rt770:Nat×Nat:=(211303118,1213206)
private def rt771:Nat×Nat:=(123347997,2177228)
private def rt772:Nat×Nat:=(133204903,2004835)
private def rt773:Nat×Nat:=(123348135,2177226)
private def rt774:Nat×Nat:=(134823392,1980463)
private def rt775:Nat×Nat:=(143661977,1847364)
private def rt776:Nat×Nat:=(136891355,1949321)
private def rt777:Nat×Nat:=(143662115,1847362)
private def rt778:Nat×Nat:=(133360033,2002499)
private def rt779:Nat×Nat:=(110636556,2442353)
private def rt780:Nat×Nat:=(110636768,2442348)
private def rt781:Nat×Nat:=(112638359,2394624)
private def rt782:Nat×Nat:=(132753553,2011632)
private def rt783:Nat×Nat:=(136828864,1950262)
private def rt784:Nat×Nat:=(142774646,1860726)
private def rt785:Nat×Nat:=(109192543,2476783)
private def rt786:Nat×Nat:=(109192755,2476778)
private def rt787:Nat×Nat:=(154109493,1716108)
private def rt788:Nat×Nat:=(124793704,2149471)
private def rt789:Nat×Nat:=(110495333,2445720)
private def rt790:Nat×Nat:=(124143398,2161957)
private def rt791:Nat×Nat:=(111894005,2412372)
private def rt792:Nat×Nat:=(208926291,1226628)
private def rt793:Nat×Nat:=(125761887,2130882)
private def rt794:Nat×Nat:=(124298528,2158978)
private def rt795:Nat×Nat:=(111322104,2426007)
private def rt796:Nat×Nat:=(157135945,1681548)
private def rt797:Nat×Nat:=(115017720,2337892)
private def rt798:Nat×Nat:=(129058953,2067578)
private def rt799:Nat×Nat:=(113607426,2371518)
private def rt800:Nat×Nat:=(115641080,2325201)
private def rt801:Nat×Nat:=(130074078,2051982)
private def rt802:Nat×Nat:=(118388269,2272455)
private def rt803:Nat×Nat:=(133986253,1993069)
private def rt804:Nat×Nat:=(115430746,2329240)
private def rt805:Nat×Nat:=(114692344,2345650)
private def rt806:Nat×Nat:=(128836352,2071852)
private def rt807:Nat×Nat:=(102602510,2640776)
private def rt808:Nat×Nat:=(144742837,1831087)
private def rt809:Nat×Nat:=(108849065,2484973)
private def rt810:Nat×Nat:=(124600693,2153177)
private def rt811:Nat×Nat:=(104887832,2579421)
private def rt812:Nat×Nat:=(109472425,2470110)
private def rt813:Nat×Nat:=(125615818,2133686)
private def rt814:Nat×Nat:=(114916183,2340313)
private def rt815:Nat×Nat:=(129135914,2066109)
private def rt816:Nat×Nat:=(109407721,2471652)
private def rt817:Nat×Nat:=(108523689,2492731)
private def rt818:Nat×Nat:=(124378092,2157451)
private def rt819:Nat×Nat:=(124977489,2145942)
private def rt820:Nat×Nat:=(55423060,5003767)
private def rt821:Nat×Nat:=(114212506,2357091)
private def rt822:Nat×Nat:=(115519293,2327540)
private def rt823:Nat×Nat:=(96849292,2807552)
private def rt824:Nat×Nat:=(104101782,2598163)
private def rt825:Nat×Nat:=(117912156,2281597)
private def rt826:Nat×Nat:=(117912349,2281593)
private def rt827:Nat×Nat:=(166502602,1574584)
private def rt828:Nat×Nat:=(129251964,2064362)
private def rt829:Nat×Nat:=(119338791,2254205)
private def rt830:Nat×Nat:=(128601658,2076358)
private def rt831:Nat×Nat:=(120613599,2229729)
private def rt832:Nat×Nat:=(130220147,2049782)
private def rt833:Nat×Nat:=(128756788,2073379)

namespace pk1_30_30_14_0_v
private def lg : Ledger := ⟨vx1,vx40,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,15915512977,0,297389453],
vx0,
![306978237572,0,6123431161,0],
![0,125007040666,0,0],
![43407730638,0,0,0],
![0,0,0,1944230933],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3168467879911,461199682675,63488386589,201706417],
![16907999857001,270653930373,58677071690,0],
![0,0,0,5754],
![17026905558652,361068772691,0,0],
![24237805783349,204641818975,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![834875124877,77543387789,14326504857,532029142]
  | some i => match i.val with
    | 1 => ![635935335964,51513247379,12004901818,249721244]
    | 3 => vx41
    | 4 => vx41
    | 5 => ![888100506877,77543387789,14326504857,532029142]
    | 7 => vx31
    | 9 => vx31
    | 10 => vx31
    | 12 => vx31
    | 13 => ![760936551040,77543387789,14326504857,532029142]
    | 15 => ![1265409542879,77840270320,14999634754,523990133]
    | 16 => ![1545057033877,118627640135,29978680372,463766448]
    | 17 => ![940742580877,77543387789,14326504857,532029142]
    | 18 => vx31
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt2,rt6,(215778519,1187933),rt663,rt664,rt665,(89839345,3038195),rt0,rt1,rt613,rt4,rt614,rt2,rt2,rt2,rt615,rt616,rt0,rt617,rt357,rt358,rt419,rt217,rt218] [rt40,rt40,rt40,rt40,rt40,rt40,rt666,rt666,rt667,rt667,rt215,rt111,rt111,rt111,rt215,rt111,rt111,rt111,rt215,rt111,rt0,rt668,rt668,rt217,rt218],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt0,rt1,rt443,rt494,rt444,rt445,rt669,rt1,rt0,rt382,rt0,rt383,rt0,rt547,rt0,rt384,rt385,rt2,rt386,rt162,rt163,rt219,rt94,rt95] [rt40,rt40,rt40,rt40,rt40,rt40,rt446,rt446,rt447,rt447,rt90,rt43,rt43,rt43,rt90,rt43,rt43,rt43,rt90,rt43,rt618,rt448,rt448,rt94,rt95],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt0,rt619,rt443,rt494,rt444,rt445,rt669,rt0,rt1,rt382,rt1,rt383,rt2,rt547,rt4,rt384,rt385,rt4,rt386,rt162,rt163,rt219,rt94,rt95] [rt40,rt40,rt40,rt40,rt40,rt40,rt446,rt446,rt447,rt447,rt90,rt43,rt43,rt43,rt90,rt43,rt43,rt43,rt90,rt43,rt0,rt448,rt448,rt94,rt95],
quote90 12055 77542600340 5715895589 119208089 2256715 0 0 [rt2,rt1,rt1,rt0,rt2,rt670,rt0,rt164,rt0,rt0,rt250,rt0,rt671,rt2,rt0,rt1,rt359,(143575960,1848659),rt0,rt220,(45432516,6135890),(85947394,3179267),rt449,rt221,(127453493,2098403)] [rt14,rt14,rt14,rt14,rt14,rt14,rt368,rt368,rt96,rt96,rt222,rt52,rt52,rt52,rt222,rt52,rt52,rt52,rt222,rt52,(193406219,1339354),rt223,rt223,rt221,(127453493,2098403)],
quote90 12055 77542600340 5920516119 96404311 2820451 0 0 [rt2,rt1,rt0,rt0,rt4,rt216,rt2,rt387,rt1,rt2,rt250,rt0,rt450,rt0,rt2,rt0,rt359,rt451,rt0,rt220,rt268,rt269,rt449,rt221,rt388] [rt14,rt14,rt14,rt14,rt14,rt14,rt203,rt203,rt96,rt96,rt125,rt44,rt44,rt44,rt125,rt44,rt44,rt44,rt125,rt44,rt0,rt223,rt223,rt221,rt388],
quote90 12055 77542600340 5686091317 96404311 2820451 0 0 [rt1,rt0,rt0,rt2,rt1,rt216,rt178,rt387,rt1,rt2,rt250,rt4,rt450,rt4,rt2,rt0,rt359,rt451,rt0,rt220,rt268,rt269,rt449,rt221,rt388] [rt14,rt14,rt14,rt14,rt14,rt14,rt203,rt203,rt96,rt96,rt125,rt44,rt44,rt44,rt125,rt44,rt44,rt44,rt125,rt44,rt2,rt223,rt223,rt221,rt388],
quote90 12055 77542600340 6025062481 96404311 2820451 0 0 [rt1,rt0,rt6,rt548,rt1,rt216,rt178,rt387,rt1,rt0,rt250,rt0,rt450,rt1,rt0,rt2,rt2,rt451,rt0,rt220,rt268,rt269,rt449,rt221,rt388] [rt14,rt14,rt14,rt14,rt14,rt14,rt203,rt203,rt96,rt96,rt125,rt44,rt44,rt44,rt125,rt44,rt44,rt44,rt125,rt44,rt0,rt223,rt223,rt221,rt388],
quote90 12055 77542600340 5545853952 96404311 2820451 0 0 [rt4,rt4,rt37,rt0,rt0,rt216,rt0,rt387,rt1,rt19,rt19,rt2,rt10,rt0,rt10,rt0,rt92,rt10,rt10,rt220,rt268,rt269,rt449,rt221,rt388] [rt14,rt14,rt14,rt14,rt14,rt14,rt203,rt203,rt96,rt96,rt125,rt44,rt44,rt44,rt125,rt44,rt44,rt44,rt125,rt44,rt2,rt223,rt223,rt221,rt388],
quote90 12055 77542600340 6087537359 102139133 2654208 0 0 [rt2,rt4,rt6,(242822054,1035216),rt420,(133030864,2007456),rt178,rt164,rt0,rt4,rt250,rt0,(181410792,1438704),rt0,rt4,rt2,rt359,(128834049,2071896),(202474555,1264247),rt220,(44121549,6321462),(85434637,3200180),rt449,rt221,(127194503,2103375)] [rt14,rt14,rt14,rt14,rt14,rt14,rt672,rt672,rt96,rt96,rt549,rt52,rt52,rt52,rt549,rt52,rt52,rt52,rt549,rt52,rt2,rt223,rt223,rt221,(127194503,2103375)],
quote90 12055 77839484370 5445641824 137611257 1938481 0 0 [rt4,rt0,rt4,rt0,rt0,(172409527,1513256),rt2,(102737172,2636872),rt2,rt2,(107770713,2510684),rt1,rt0,rt0,(188598767,1379171),rt2,(153065658,1728029),rt2,rt0,(55586969,4989307),(49322302,5642231),(87468802,3120300),(162274587,1622866),(113906128,2364396),(128221943,2083649)] [rt92,rt92,rt92,rt92,rt92,rt92,rt673,rt673,rt674,rt674,rt550,rt281,rt281,rt281,rt550,rt281,rt281,rt281,rt550,rt281,rt2,(114174046,2358008),(114174046,2358008),(113906128,2364396),(128221943,2083649)],
quote90 5328 118626852359 70490037 207390180 1235302 0 0 [rt1,rt0,rt10,rt4,rt0,rt4,rt4,rt1,rt0,rt0,rt0,rt2,rt0,rt1,rt2,rt0,rt1,rt1,rt2,(95005509,2861000),(52205264,5322074),(88596413,3081245),(179238398,1456697),(116099002,2316409),(128791490,2072713)] [rt421,rt421,rt0,rt2,rt0,rt4,rt675,rt675,rt0,rt4,rt0,rt282,rt282,rt282,rt2,rt282,rt282,rt282,(176320261,1480866),rt282,(222237807,1151457),(126109541,2124207),(126109541,2124207),(116099002,2316409),(128791490,2072713)],
quote90 12055 77542600340 5872977722 126274145 2121046 0 0 [rt0,rt1,rt6,(242822054,1035216),rt420,(164465451,1597847),rt178,rt164,rt4,rt0,rt250,rt1,rt671,rt0,rt2,rt0,rt359,(149678686,1766707),rt2,rt220,(45975218,6060861),(86159661,3170610),rt449,rt221,(127560707,2096344)] [rt14,rt14,rt14,rt14,rt14,rt14,rt368,rt368,rt96,rt96,rt222,rt52,rt52,rt52,rt222,rt52,rt52,rt52,rt222,rt52,rt0,rt223,rt223,rt221,(127560707,2096344)],
quote90 12055 77542600340 6087537359 96404311 2820451 0 0 [rt1,rt0,(287055203,863048),rt1,rt1,rt216,rt178,rt387,rt1,rt4,rt250,rt0,rt450,rt0,rt0,rt0,rt2,rt451,rt0,rt220,rt268,rt269,rt449,rt221,rt388] [rt14,rt14,rt14,rt14,rt14,rt14,rt203,rt203,rt96,rt96,rt125,rt44,rt44,rt44,rt125,rt44,rt44,rt44,rt125,rt44,rt0,rt223,rt223,rt221,rt388],
quote90 12055 77542600340 6087537359 112063768 2408324 0 0 [rt10,rt10,rt19,rt2,rt10,rt37,rt0,rt164,rt1,rt1,rt250,rt1,rt4,rt0,rt2,rt2,rt359,(137405639,1941577),rt0,rt220,(44883802,6213562),(85732776,3188021),rt2,rt221,(127345091,2100484)] [rt14,rt14,rt14,rt14,rt14,rt14,rt368,rt368,rt96,rt96,rt222,rt52,rt52,rt52,rt222,rt52,rt52,rt52,rt222,rt52,rt0,rt223,rt223,rt221,(127345091,2100484)]]
private theorem success : checkAll pk1_30_30_14_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_14_0 lg mn ≤ 76178153454474253 := by decide +kernel
theorem cert : Cert pk1_30_30_14_0 vx1 76178153454474253 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_14_0 76178153454474253 ≤ 79040776417194685 := by decide +kernel
end pk1_30_30_14_0_v

namespace pk1_30_30_16_0_v
private def lg : Ledger := ⟨vx1,![308363763000,33952894410,2414065640,317616893],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx54,
vx0,
![575806903350,0,8297567832,0],
![52830326375,0,0,0],
![0,139319495317,0,0],
![0,0,0,1556500787],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2726468742593,685985116019,47010285224,0],
![17256144161000,0,39312959362,1574219319],
vx0,
![14552685066310,592150649232,26639827148,0],
vx55] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx16
  | some i => match i.val with
    | 1 => ![635935335966,51513251478,12004901736,249721277]
    | 3 => ![585363814152,51513468655,11046669635,249721279]
    | 4 => ![585363814152,51513468655,11046669635,249721279]
    | 5 => ![1240277826966,87647904617,15551151742,488401182]
    | 7 => vx16
    | 9 => vx16
    | 10 => vx16
    | 12 => ![1032521267967,87647904617,15947329118,488400276]
    | 13 => vx16
    | 15 => ![1624215861719,87975298412,15812802410,479338827]
    | 16 => ![2162855533966,190425717753,31582782458,255415904]
    | 17 => ![1211761180967,87647904617,15551151742,488401182]
    | 18 => vx16
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt6,rt0,rt2,rt4,rt1,rt620,rt2,rt1,rt676,rt0,rt1,rt1,(202826170,1261335),rt1,(164612536,1596168),rt0,rt2,rt677,rt452,(86923246,3139468),(123487787,2174544),rt283,rt204] [rt35,rt35,rt35,rt35,rt35,rt35,rt551,rt551,(136027088,1962336),(136027088,1962336),rt251,rt134,rt134,rt134,rt251,rt134,rt134,rt134,rt251,rt134,rt453,(86884229,3141059),(86884229,3141059),rt283,rt204],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,(244740579,1024382),rt6,rt2,rt1,rt495,rt621,rt389,rt1,rt1,rt454,rt2,rt2,rt0,rt455,rt1,rt622,rt0,rt0,rt456,rt252,rt552,(122402586,2195380),rt135,rt87] [rt35,rt35,rt35,rt35,rt35,rt35,rt369,rt369,(130289170,2048743),rt4,rt123,rt29,rt29,rt29,rt123,rt29,rt29,rt29,rt123,rt29,rt360,rt678,rt678,rt135,rt87],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt0,rt6,rt1,rt2,rt2,rt0,rt389,rt0,rt623,rt454,rt0,rt1,rt1,rt455,rt0,rt4,rt0,rt2,rt456,rt252,rt552,(122402586,2195380),rt135,rt87] [rt35,rt35,rt35,rt35,rt35,rt35,rt369,rt369,(130289170,2048743),(130289170,2048743),rt123,rt29,rt29,rt29,rt123,rt29,rt29,rt29,rt123,rt29,rt360,rt678,rt678,rt135,rt87],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt1,rt2,rt2,rt4,rt2,rt361,rt0,rt91,rt0,rt1,rt457,rt0,rt0,rt0,rt0,rt1,rt0,rt0,rt1,rt458,(47389687,5877147),(88116708,3097859),rt459,rt553,rt554] [rt11,rt11,rt11,rt11,rt11,rt11,rt370,rt370,rt390,rt4,rt555,rt23,rt23,rt23,rt555,rt23,rt23,rt23,rt555,rt23,rt2,rt253,rt253,rt553,rt554],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt2,rt0,rt4,rt2,rt1,rt361,rt0,rt91,rt1,rt0,rt457,rt1,rt0,rt1,rt0,rt2,(172816771,1509883),rt2,rt1,rt458,rt284,rt285,rt459,rt39,rt75] [rt11,rt11,rt11,rt11,rt11,rt11,rt76,rt76,rt390,rt390,rt182,rt60,rt60,rt60,rt182,rt60,rt60,rt60,rt182,rt60,rt286,rt253,rt253,rt39,rt75],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt0,rt0,rt4,rt0,rt0,rt0,rt1,rt91,rt4,rt6,rt457,rt1,rt1,rt2,rt2,rt0,rt0,rt0,rt0,rt458,rt284,rt285,rt459,rt39,rt75] [rt11,rt11,rt11,rt11,rt11,rt11,rt76,rt76,rt390,rt4,rt182,rt60,rt60,rt60,rt182,rt60,rt60,rt60,rt182,rt60,rt286,rt253,rt253,rt39,rt75],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt4,rt1,rt0,rt0,rt1,rt0,rt4,rt91,rt0,rt6,rt457,rt0,rt0,rt0,rt679,rt0,rt2,rt2,rt0,rt458,rt284,rt285,rt459,rt39,rt75] [rt11,rt11,rt11,rt11,rt11,rt11,rt76,rt76,rt390,rt390,rt182,rt60,rt60,rt60,rt182,rt60,rt60,rt60,rt182,rt60,rt286,rt253,rt253,rt39,rt75],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt37,rt0,rt4,rt2,rt1,rt37,rt0,rt624,rt0,rt37,(123698422,2170500),rt0,rt37,rt0,rt2,rt1,rt2,rt2,rt2,(63802314,4331953),rt284,rt285,(125218661,2141312),rt39,rt75] [rt11,rt11,rt11,rt11,rt11,rt11,rt76,rt76,(145178955,1824520),(145178955,1824520),rt182,rt60,rt60,rt60,rt182,rt60,rt60,rt60,rt182,rt60,rt286,(88102047,3098367),(88102047,3098367),rt39,rt75],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt0,rt6,rt0,rt1,rt361,rt2,rt91,rt2,rt6,rt457,rt0,rt2,rt0,rt679,rt0,(172816771,1509883),(192739923,1344873),rt0,rt458,rt284,rt285,rt459,rt39,rt75] [rt11,rt11,rt11,rt11,rt11,rt11,rt76,rt76,rt4,rt390,rt182,rt60,rt60,rt60,rt182,rt60,rt60,rt60,rt182,rt60,rt286,rt253,rt253,rt39,rt75],
quote90 12055 87974514089 4958559494 145071511 1826138 0 0 [rt4,rt4,rt0,rt1,rt1,rt4,(222715479,1148759),(108306813,2497902),rt0,rt6,(123012061,2183678),rt1,rt4,rt0,(215271127,1190798),rt4,rt0,rt1,rt1,(63448296,4356876),(51347813,5414719),(89664846,3044239),(125066309,2144237),(109221597,2476090),(125061136,2144336)] [rt556,rt556,rt556,rt556,rt556,rt556,(83225198,3290290),(83225198,3290290),rt4,(144373406,1836650),(126896607,2109095),rt496,rt496,rt496,(126896607,2109095),rt496,rt496,rt496,(126896607,2109095),rt496,(163872407,1604620),(87994855,3102080),(87994855,3102080),(109221597,2476090),(125061136,2144336)],
quote90 0 190424936934 0 250671290 990891 0 0 [rt1,rt0,rt19,rt0,rt2,rt0,rt2,rt1,rt1,rt0,rt0,rt1,rt2,rt0,rt1,rt0,rt2,rt4,rt0,(104948244,2577980),(56900799,4873401),(91836780,2969013),(142925856,1858449),(111125618,2430692),(126158162,2123273)] [rt422,rt422,rt422,rt422,rt422,rt0,(149321899,1770781),(149321899,1770781),rt2,rt1,(192694138,1345252),rt497,rt497,rt497,rt4,rt497,rt497,rt497,rt2,rt497,rt0,(100560576,2699968),(100560576,2699968),(111125618,2430692),(126158162,2123273)],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt2,rt0,rt6,rt2,rt1,rt2,rt0,rt91,rt0,rt6,rt457,rt0,rt2,rt0,rt679,rt1,rt0,rt1,rt2,rt458,(47095703,5915330),(88001722,3101842),rt459,rt557,rt558] [rt11,rt11,rt11,rt11,rt11,rt11,rt370,rt370,rt4,rt390,rt555,rt23,rt23,rt23,rt555,rt23,rt23,rt23,rt555,rt23,(150302139,1759587),rt253,rt253,rt557,rt558],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt1,rt0,rt6,rt0,rt0,rt2,rt2,rt91,rt0,(271008129,919433),rt457,rt2,rt0,rt0,rt679,rt1,(172816771,1509883),(192739923,1344873),rt0,rt458,rt284,rt285,rt459,rt39,rt75] [rt11,rt11,rt11,rt11,rt11,rt11,rt76,rt76,rt390,rt4,rt182,rt60,rt60,rt60,rt182,rt60,rt60,rt60,rt182,rt60,rt286,rt253,rt253,rt39,rt75],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt10,rt37,rt19,rt0,rt10,rt4,rt1,rt91,rt0,rt2,rt457,rt0,rt19,rt0,rt0,rt0,rt2,rt0,rt1,rt458,rt284,rt285,rt459,rt39,rt75] [rt11,rt11,rt11,rt11,rt11,rt11,rt76,rt76,rt4,rt390,rt182,rt60,rt60,rt60,rt182,rt60,rt60,rt60,rt182,rt60,rt286,rt253,rt253,rt39,rt75]]
private theorem success : checkAll pk1_30_30_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_16_0 lg mn ≤ 84360056282273323 := by decide +kernel
theorem cert : Cert pk1_30_30_16_0 vx1 84360056282273323 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_16_0 84360056282273323 ≤ 87332876452738659 := by decide +kernel
end pk1_30_30_16_0_v

namespace pk1_30_30_24_0_v
private def lg : Ledger := ⟨vx1,![308363763001,33952894410,2414065639,317616893],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx54,
vx0,
![247215720079,0,8297560224,0],
vx0,
![0,7194624433,0,0],
![0,89932129809,0,1556500787],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2987500060239,743993768161,60869365539,0],
![16907999857001,0,50521581396,823257013],
vx0,
![15021219562310,576334738167,1572132407,0],
vx55] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx17
  | some i => match i.val with
    | 1 => ![635935335964,51513251478,12004901527,249721277]
    | 3 => ![585363812853,51513487352,11046669257,249721277]
    | 4 => ![585363812853,51513487352,11046669257,249721277]
    | 5 => ![1240277826965,87647904617,15551151532,488400353]
    | 7 => vx17
    | 9 => vx17
    | 10 => vx17
    | 12 => ![1032521267966,87647904617,15947328944,488400353]
    | 13 => vx17
    | 15 => ![1624163858967,87874625308,15814348774,482125353]
    | 16 => ![1997651787248,122903807368,34486940319,402426578]
    | 17 => ![1211761180967,87647904617,15551151532,488400353]
    | 18 => vx17
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt1,rt1,rt2,rt4,rt4,rt2,rt620,rt2,rt1,(115900619,2320218),rt2,(194732407,1328370),rt0,(202826102,1261335),rt1,(164612481,1596168),(138294774,1928188),rt2,(59780289,4632243),rt357,rt358,(151877022,1741602),rt283,rt204] [rt35,rt35,rt35,rt35,rt35,rt35,rt551,rt551,rt680,rt680,rt423,rt183,rt183,rt183,rt423,rt183,rt183,rt183,rt423,rt183,rt0,rt681,rt681,rt283,rt204],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [(305925739,796742),rt1,(286398559,865355),rt0,(207088185,1237008),rt495,rt621,rt389,rt1,rt559,rt560,rt0,rt2,rt1,rt561,rt1,rt2,rt562,rt4,rt563,rt162,rt163,rt682,rt135,rt87] [rt35,rt35,rt35,rt35,rt35,rt35,rt369,rt369,rt460,rt460,rt224,rt29,rt29,rt29,rt224,rt29,rt29,rt29,rt224,rt29,rt0,rt461,rt461,rt135,rt87],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt0,rt6,rt0,rt2,rt495,rt0,rt389,rt1,rt559,rt560,rt0,rt2,rt1,rt561,rt2,rt625,rt562,rt2,rt563,rt162,rt163,rt682,rt135,rt87] [rt35,rt35,rt35,rt35,rt35,rt35,rt369,rt369,rt460,rt460,rt224,rt29,rt29,rt29,rt224,rt29,rt29,rt29,rt224,rt29,rt0,rt461,rt461,rt135,rt87],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt2,rt0,rt4,rt1,rt0,rt361,rt0,rt91,rt0,rt0,rt270,rt4,rt1,rt4,rt2,rt4,rt462,(172607177,1511619),rt1,rt254,(46148551,6038348),(86227456,3167845),rt255,rt553,rt554] [rt11,rt11,rt11,rt11,rt11,rt11,rt370,rt370,rt683,rt683,rt564,rt23,rt23,rt23,rt564,rt23,rt23,rt23,rt564,rt23,rt2,rt39,rt39,rt553,rt554],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt0,rt0,rt2,rt0,rt0,rt361,rt1,rt91,rt0,rt0,rt270,rt4,rt2,rt0,rt0,rt2,rt462,rt2,(236125804,1073030),rt254,rt184,rt185,rt255,rt39,rt75] [rt11,rt11,rt11,rt11,rt11,rt11,rt76,rt76,rt136,rt136,rt77,rt23,rt23,rt23,rt77,rt23,rt23,rt23,rt77,rt23,rt2,rt39,rt39,rt39,rt75],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt6,rt0,rt6,rt1,rt4,rt0,rt1,rt91,rt1,rt1,rt270,rt4,rt2,rt1,rt684,rt0,rt4,rt4,rt1,rt254,rt184,rt185,rt255,rt39,rt75] [rt11,rt11,rt11,rt11,rt11,rt11,rt76,rt76,rt136,rt136,rt77,rt23,rt23,rt23,rt77,rt23,rt23,rt23,rt77,rt23,rt0,rt39,rt39,rt39,rt75],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt2,rt1,rt2,rt2,rt0,rt0,(219030256,1169570),rt91,rt0,rt6,rt270,rt1,rt0,rt0,rt1,rt0,rt0,rt424,rt0,rt254,rt184,rt185,rt255,rt39,rt75] [rt11,rt11,rt11,rt11,rt11,rt11,rt76,rt76,rt136,rt136,rt77,rt23,rt23,rt23,rt77,rt23,rt23,rt23,rt77,rt23,rt0,rt39,rt39,rt39,rt75],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt92,rt0,rt2,rt1,rt0,rt4,rt0,rt624,rt1,rt10,(123698383,2170501),rt1,rt2,rt2,rt10,rt1,rt4,rt4,rt10,(63802293,4331955),rt184,rt185,rt2,rt39,rt75] [rt11,rt11,rt11,rt11,rt11,rt11,rt76,rt76,rt136,rt136,rt77,rt287,rt287,rt287,rt77,rt287,rt287,rt287,rt77,rt287,rt0,rt685,rt685,rt39,rt75],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt0,rt6,rt1,rt2,rt0,rt0,rt91,rt1,rt6,rt270,rt0,rt1,rt0,rt1,rt4,rt462,rt424,rt0,rt254,rt184,rt185,rt255,rt39,rt75] [rt11,rt11,rt11,rt11,rt11,rt11,rt76,rt76,rt136,rt136,rt77,rt23,rt23,rt23,rt77,rt23,rt23,rt23,rt77,rt23,rt2,rt39,rt39,rt39,rt75],
quote90 12055 87873830457 4963398278 145085694 1825924 0 0 [rt2,rt6,rt1,rt2,rt0,rt0,rt0,rt686,rt0,(273998914,908924),(123019910,2183528),rt2,rt0,rt1,(215284862,1190721),rt1,rt0,rt1,rt0,(63452344,4356591),(50106141,5549178),(87775384,3109681),(153457295,1723556),rt463,rt687] [rt169,rt169,rt169,rt169,rt169,rt169,rt688,rt688,rt689,rt689,rt565,rt288,rt288,rt288,rt565,rt288,rt288,rt288,rt565,rt288,rt2,rt463,rt463,rt463,rt687],
quote90 0 122903019346 0 202924386 1260521 0 0 [rt2,rt1,rt1,rt0,rt1,rt0,rt2,rt1,rt4,rt6,rt2,rt1,rt0,rt0,rt1,rt2,rt2,rt0,rt0,(112590743,2395759),(53956532,5146541),(89281384,3057520),(174604058,1495080),rt690,rt691] [rt289,rt289,rt289,rt289,rt289,rt289,rt692,rt692,rt2,rt0,rt626,rt290,rt290,rt290,rt626,rt290,rt290,rt290,rt2,rt290,rt1,rt693,rt693,rt690,rt691],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt0,rt2,rt0,rt0,rt2,rt361,rt0,rt91,rt0,rt2,rt270,rt4,rt2,rt1,rt1,rt2,rt0,(169301297,1542624),rt0,rt254,(45854567,6076532),(86112470,3172535),rt255,rt557,rt558] [rt11,rt11,rt11,rt11,rt11,rt11,rt370,rt370,rt694,rt694,rt566,rt23,rt23,rt23,rt566,rt23,rt23,rt23,rt566,rt23,(195202889,1324473),rt39,rt39,rt557,rt558],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt2,rt2,rt1,rt2,rt2,rt0,rt1,rt91,rt4,rt6,rt270,rt0,rt0,rt2,rt684,rt0,rt462,rt424,rt0,rt254,rt184,rt185,rt255,rt39,rt75] [rt11,rt11,rt11,rt11,rt11,rt11,rt76,rt76,rt136,rt136,rt77,rt23,rt23,rt23,rt77,rt23,rt23,rt23,rt77,rt23,rt0,rt39,rt39,rt39,rt75],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt2,rt10,rt4,rt1,rt4,rt4,rt0,rt19,rt2,rt1,rt270,rt0,rt92,rt0,rt0,rt2,rt4,rt424,rt2,rt254,rt184,rt185,rt255,rt39,rt75] [rt11,rt11,rt11,rt11,rt11,rt11,rt76,rt76,rt136,rt136,rt77,rt23,rt23,rt23,rt77,rt23,rt23,rt23,rt77,rt23,rt0,rt39,rt39,rt39,rt75]]
private theorem success : checkAll pk1_30_30_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_24_0 lg mn ≤ 83215205269568702 := by decide +kernel
theorem cert : Cert pk1_30_30_24_0 vx1 83215205269568702 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_24_0 83215205269568702 ≤ 86188025440034038 := by decide +kernel
end pk1_30_30_24_0_v

namespace pk1_30_30_26_0_v
private def lg : Ledger := ⟨vx1,vx40,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![151524193602,37121422081,0,373270624],
vx0,
![379829594280,0,9570285972,0],
![0,91660976449,0,0],
vx0,
![0,0,0,1404010669],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2987500060239,743993768161,63529952354,0],
![16907999857001,0,47694902499,844719601],
![15021219562310,0,0,0],
![0,565710591666,1738224489,0],
![24615451164690,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![834875209748,77543387789,14326504401,532028191]
  | some i => match i.val with
    | 1 => ![635935335965,51513247379,12004901706,249721244]
    | 3 => ![585363812853,51513487354,11046669256,249721276]
    | 4 => ![585363812853,51513487354,11046669256,249721276]
    | 5 => ![888100506878,77543387789,14326504401,532028191]
    | 7 => vx32
    | 9 => vx32
    | 10 => vx32
    | 12 => vx32
    | 13 => ![760936716008,77543387789,14326504401,532028191]
    | 15 => ![1266441862878,78221676128,14968968626,516710871]
    | 16 => ![1545057033878,171161543271,29978679998,458372196]
    | 17 => ![940742580878,77543387789,14326504401,532028191]
    | 18 => vx32
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt1,(215778519,1187933),rt663,rt664,rt665,(90042697,3031152),rt0,rt6,(115900619,2320218),rt0,rt2,rt2,(202826102,1261335),rt2,(164612481,1596168),(138294774,1928188),rt1,(59780289,4632243),rt357,rt358,(151688922,1743750),rt283,rt204] [rt40,rt40,rt40,rt40,rt40,rt40,rt695,rt695,(136027059,1962337),(136027059,1962337),rt423,rt183,rt183,rt183,rt423,rt183,rt183,rt183,rt423,rt183,rt2,rt696,rt696,rt283,rt204],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt1,rt619,rt443,rt494,rt444,rt445,rt697,rt1,rt559,rt560,rt0,rt0,rt0,rt561,rt1,rt625,rt562,rt0,rt563,rt162,rt163,rt698,rt135,rt87] [rt40,rt40,rt40,rt40,rt40,rt40,rt464,rt464,rt4,(130289141,2048743),rt224,rt29,rt29,rt29,rt224,rt29,rt29,rt29,rt224,rt29,rt618,rt465,rt465,rt135,rt87],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt1,rt619,rt443,rt494,rt444,rt445,rt697,rt0,rt559,rt560,rt1,rt4,rt1,rt561,rt0,rt625,rt562,rt0,rt563,rt162,rt163,rt698,rt135,rt87] [rt40,rt40,rt40,rt40,rt40,rt40,rt464,rt464,(130289141,2048743),(130289141,2048743),rt224,rt29,rt29,rt29,rt224,rt29,rt29,rt29,rt224,rt29,rt0,rt465,rt465,rt135,rt87],
quote90 12055 77542600340 5715895589 119208089 2256715 0 0 [rt0,rt0,rt0,rt2,rt0,rt670,rt4,rt164,rt0,rt0,rt466,rt2,rt1,rt0,rt0,rt0,(173165112,1506998),(164555304,1596821),rt1,rt425,(45432516,6135890),(85947394,3179267),rt225,rt699,rt700] [rt14,rt14,rt14,rt14,rt14,rt14,rt701,rt701,rt256,rt256,(97933907,2776110),rt53,rt53,rt53,(97933907,2776110),rt53,rt53,rt53,(97933907,2776110),rt53,(193406219,1339354),rt51,rt51,rt699,rt700],
quote90 12055 77542600340 5920516119 96404311 2820451 0 0 [rt0,rt4,rt1,rt2,rt0,rt216,rt0,rt164,rt2,rt1,rt466,rt0,rt4,rt4,rt0,rt2,(173165112,1506998),rt702,rt1,rt425,rt268,rt269,rt225,rt51,rt205] [rt14,rt14,rt14,rt14,rt14,rt14,rt206,rt206,rt256,rt256,rt271,rt112,rt112,rt112,rt271,rt112,rt112,rt112,rt271,rt112,rt0,rt51,rt51,rt51,rt205],
quote90 12055 77542600340 5686091317 96404311 2820451 0 0 [rt4,rt0,rt1,rt548,rt420,rt216,rt178,rt164,rt1,rt0,rt466,rt1,rt0,rt6,rt627,rt0,rt0,rt702,rt1,rt425,rt268,rt269,rt225,rt51,rt205] [rt14,rt14,rt14,rt14,rt14,rt14,rt206,rt206,rt256,rt4,rt271,rt112,rt112,rt112,rt271,rt112,rt112,rt112,rt271,rt112,rt0,rt51,rt51,rt51,rt205],
quote90 12055 77542600340 6025062481 96404311 2820451 0 0 [rt0,rt2,rt2,rt2,rt1,rt216,rt178,rt164,rt0,rt6,rt466,rt0,rt0,rt0,rt627,rt0,rt2,rt702,rt1,rt425,rt268,rt269,rt225,rt51,rt205] [rt14,rt14,rt14,rt14,rt14,rt14,rt206,rt206,rt256,rt256,rt271,rt112,rt112,rt112,rt271,rt112,rt112,rt112,rt271,rt112,rt2,rt51,rt51,rt51,rt205],
quote90 12055 77542600340 5545853952 96404311 2820451 0 0 [rt4,rt1,rt10,rt0,rt0,rt216,rt178,rt164,rt4,rt2,rt10,rt1,rt10,rt0,rt2,rt1,rt37,rt4,rt10,rt425,rt268,rt269,rt225,rt51,rt205] [rt14,rt14,rt14,rt14,rt14,rt14,rt206,rt206,rt4,rt256,rt271,rt112,rt112,rt112,rt271,rt112,rt112,rt112,rt271,rt112,(185950406,1401106),rt51,rt51,rt51,rt205],
quote90 12055 77542600340 6087537359 102139133 2654208 0 0 [rt1,rt2,(304131313,803047),rt1,rt420,(133030864,2007456),rt178,rt164,rt0,rt6,rt466,rt0,rt0,rt2,rt627,rt0,rt0,(149813393,1765168),rt0,rt425,(44121549,6321462),(85434637,3200180),rt225,rt703,rt704] [rt14,rt14,rt14,rt14,rt14,rt14,rt705,rt705,rt256,rt256,(89160364,3061712),rt53,rt53,rt53,(89160364,3061712),rt53,rt53,rt53,(89160364,3061712),rt53,rt0,rt51,rt51,rt703,rt704],
quote90 12055 78220890194 5427311731 137329917 1942717 0 0 [rt2,rt0,rt1,rt0,rt2,rt2,rt1,(102527130,2642961),rt0,rt6,(125200247,2141665),rt0,(233707126,1086689),rt1,rt1,rt1,rt2,rt1,rt0,(64576939,4277420),(49332943,5640967),(87472965,3120156),(153753166,1720178),(109298665,2474253),(124908280,2147271)] [rt371,rt371,rt371,rt371,rt371,rt371,rt706,rt706,rt4,(146941592,1797977),(124037224,2163995),rt291,rt291,rt291,(124037224,2163995),rt291,rt291,rt291,(124037224,2163995),rt291,rt1,(108178516,2500961),(108178516,2500961),(109298665,2474253),(124908280,2147271)],
quote90 0 171160762452 0 207390180 1235302 0 0 [rt0,rt0,rt4,rt1,rt4,rt0,rt0,rt4,rt2,rt0,(201780407,1269996),rt2,rt1,rt0,rt1,rt1,rt1,rt1,rt0,(104076180,2598773),(52205264,5322074),(88596413,3081245),(170751706,1526987),rt707,rt708] [rt421,rt421,rt421,rt0,rt4,rt2,(117054024,2298073),(117054024,2298073),rt0,rt4,(143260013,1853417),rt498,rt498,rt498,(143260013,1853417),rt498,rt498,rt498,(143260013,1853417),rt498,rt1,rt709,rt709,rt707,rt708],
quote90 12055 77542600340 5872977722 126274145 2121046 0 0 [rt0,rt0,rt6,rt1,rt420,(164465451,1597847),rt178,rt164,rt0,(271554390,917514),rt466,rt0,rt1,rt2,rt627,rt1,rt2,rt4,rt4,rt425,(45975218,6060861),(86159661,3170610),rt225,rt710,rt711] [rt14,rt14,rt14,rt14,rt14,rt14,rt712,rt712,rt256,rt256,(101565900,2670825),rt53,rt53,rt53,(101565900,2670825),rt53,rt53,rt53,(101565900,2670825),rt53,rt2,rt51,rt51,rt710,rt711],
quote90 12055 77542600340 6087537359 96404311 2820451 0 0 [rt1,rt4,rt6,rt548,rt1,rt216,rt178,rt164,rt1,rt1,rt466,rt0,rt0,rt0,rt627,rt1,rt0,rt702,rt0,rt425,rt268,rt269,rt225,rt51,rt205] [rt14,rt14,rt14,rt14,rt14,rt14,rt206,rt206,rt256,rt256,rt271,rt112,rt112,rt112,rt271,rt112,rt112,rt112,rt271,rt112,rt2,rt51,rt51,rt51,rt205],
quote90 12055 77542600340 6087537359 112063768 2408324 0 0 [rt92,rt4,rt4,rt1,rt10,rt4,rt0,rt164,rt0,rt2,rt466,rt2,rt4,rt1,rt2,rt1,rt2,rt2,rt2,rt425,(44883802,6213562),(85732776,3188021),rt225,(108013897,2504886),rt713] [rt14,rt14,rt14,rt14,rt14,rt14,rt714,rt714,rt256,rt256,(94261684,2885026),rt53,rt53,rt53,(94261684,2885026),rt53,rt53,rt53,(94261684,2885026),rt53,rt2,rt51,rt51,(108013897,2504886),rt713]]
private theorem success : checkAll pk1_30_30_26_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_26_0 lg mn ≤ 76018806317226445 := by decide +kernel
theorem cert : Cert pk1_30_30_26_0 vx1 76018806317226445 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_26_0 76018806317226445 ≤ 78881429279946877 := by decide +kernel
end pk1_30_30_26_0_v

namespace pk1_30_30_28_0_v
private def lg : Ledger := ⟨vx1,vx56,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,4066581045,0,171145470],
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
![3168467879911,731853613047,60902276438,358917920],
![16907999857001,0,53935525308,0],
vx0,
![15021219562310,377368402134,1572132407,0],
![24615451164691,198966336033,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx18
  | some i => match i.val with
    | 1 => ![635935335964,51513251478,12004901643,249721277]
    | 3 => ![585363813149,51513487354,11046669243,249721354]
    | 4 => ![585363813149,51513487354,11046669243,249721354]
    | 5 => ![1240277826965,87647904617,15551151537,488400352]
    | 7 => vx18
    | 9 => vx18
    | 10 => vx18
    | 12 => ![1032521267966,87647904617,15947328944,488400352]
    | 13 => vx18
    | 15 => ![1624163858967,87874619712,15814348774,482125352]
    | 16 => ![1997651786378,133728493577,34486940319,402426577]
    | 17 => ![1211761180967,87647904617,15551151537,488400352]
    | 18 => vx18
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt1,rt1,rt1,rt0,(165087215,1590747),rt1,rt620,rt0,rt2,rt613,rt1,rt614,rt1,rt2,rt0,rt615,rt616,(189081260,1375175),rt617,rt357,rt358,(151877022,1741602),rt283,rt204] [rt35,rt35,rt35,rt35,rt35,rt35,rt372,rt372,(91266495,2988765),(91266495,2988765),rt215,rt111,rt111,rt111,rt215,rt111,rt111,rt111,rt215,rt111,rt567,rt681,rt681,rt283,rt204],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [(305925739,796742),rt1,(286398559,865355),rt2,(207088185,1237008),rt495,rt0,rt389,rt0,rt0,rt382,rt2,rt383,rt4,rt2,rt2,rt384,rt385,rt4,rt386,rt162,rt163,rt682,rt135,rt87] [rt35,rt35,rt35,rt35,rt35,rt35,rt372,rt372,rt715,rt715,rt90,rt43,rt43,rt43,rt90,rt43,rt43,rt43,rt90,rt43,rt0,rt461,rt461,rt135,rt87],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt1,(286398559,865355),rt0,rt4,rt495,rt0,rt389,rt0,rt0,rt382,rt0,rt383,rt0,rt547,rt0,rt384,rt385,rt2,rt386,rt162,rt163,rt682,rt135,rt87] [rt35,rt35,rt35,rt35,rt35,rt35,rt372,rt372,rt715,rt715,rt90,rt43,rt43,rt43,rt90,rt43,rt43,rt43,rt90,rt43,rt0,rt461,rt461,rt135,rt87],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt0,rt2,rt2,rt2,rt0,rt361,rt2,rt91,rt6,rt2,rt467,rt0,(194303339,1331924),rt1,rt2,rt0,rt468,rt4,rt0,rt469,(46148551,6038348),(86227456,3167845),rt255,rt553,rt554] [rt11,rt11,rt11,rt11,rt11,rt11,rt124,rt124,(117960109,2280676),(117960109,2280676),rt568,rt54,rt54,rt54,rt568,rt54,rt54,rt54,rt568,rt54,rt2,rt39,rt39,rt553,rt554],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt0,rt0,rt2,rt1,rt2,rt361,rt0,rt91,rt2,rt1,rt467,rt0,rt628,rt2,rt0,rt0,rt468,rt499,rt4,rt469,rt184,rt185,rt255,rt39,rt75] [rt11,rt11,rt11,rt11,rt11,rt11,rt124,rt124,rt292,rt292,rt186,rt54,rt54,rt54,rt186,rt54,rt54,rt54,rt186,rt54,rt0,rt39,rt39,rt39,rt75],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt2,rt0,rt49,rt0,rt2,rt2,rt1,rt91,rt0,rt0,rt467,rt0,rt628,rt1,rt2,rt1,rt468,rt499,rt0,rt469,rt184,rt185,rt255,rt39,rt75] [rt11,rt11,rt11,rt11,rt11,rt11,rt124,rt124,rt292,rt292,rt186,rt54,rt54,rt54,rt186,rt54,rt54,rt54,rt186,rt54,(187336659,1389624),rt39,rt39,rt39,rt75],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt1,rt0,rt1,rt0,rt2,rt2,rt1,rt91,rt0,rt4,rt467,rt0,rt628,rt0,(182159402,1432504),rt0,rt468,rt499,rt0,rt469,rt184,rt185,rt255,rt39,rt75] [rt11,rt11,rt11,rt11,rt11,rt11,rt124,rt124,rt292,rt292,rt186,rt54,rt54,rt54,rt186,rt54,rt54,rt54,rt186,rt54,rt0,rt39,rt39,rt39,rt75],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt19,rt0,rt19,rt0,rt0,rt0,rt0,rt624,rt6,rt4,(106112389,2550224),rt2,rt19,rt0,rt10,rt0,rt4,rt499,rt19,(54731623,5070673),rt184,rt185,(153607896,1721837),rt39,rt75] [rt11,rt11,rt11,rt11,rt11,rt11,rt716,rt716,rt292,rt292,rt186,rt500,rt500,rt500,rt186,rt500,rt500,rt500,rt186,rt500,rt0,rt685,rt685,rt39,rt75],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt2,rt1,rt1,rt0,rt0,rt2,rt91,rt6,rt2,rt467,rt2,rt628,rt1,rt2,rt0,rt468,rt499,(201998529,1268189),rt469,rt184,rt185,rt255,rt39,rt75] [rt11,rt11,rt11,rt11,rt11,rt11,rt124,rt124,rt292,rt292,rt186,rt54,rt54,rt54,rt186,rt54,rt54,rt54,rt186,rt54,rt0,rt39,rt39,rt39,rt75],
quote90 12055 87873830457 4963398278 145085694 1825924 0 0 [rt2,rt2,rt4,rt0,rt2,rt2,rt0,rt686,rt0,rt2,(105433916,2566400),rt2,(196809975,1311163),rt0,rt2,rt0,(149746730,1765930),rt2,rt0,(54381674,5104927),(50106141,5549178),(87775384,3109681),(153457295,1723556),rt463,rt687] [rt169,rt169,rt169,rt169,rt169,rt169,rt717,rt717,(123742769,2169649),(123742769,2169649),(108763382,2487015),rt501,rt501,rt501,(108763382,2487015),rt501,rt501,rt501,(108763382,2487015),rt501,rt0,rt463,rt463,rt463,rt687],
quote90 0 133727702391 0 268141178 929507 0 0 [rt0,rt1,rt19,rt2,rt0,rt2,rt1,rt2,rt4,rt2,rt2,rt2,rt0,rt1,rt1,rt1,rt2,rt0,rt2,(103520073,2614177),(53956532,5146541),(89281384,3057520),(174604058,1495080),rt690,rt691] [rt289,rt289,rt289,rt289,rt2,rt2,(181510152,1437882),(181510152,1437882),rt2,rt2,rt0,rt502,rt502,rt502,rt2,rt502,rt502,rt502,(192122401,1349987),rt502,(229692955,1109357),rt693,rt693,rt690,rt691],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt1,rt4,rt1,rt0,rt2,rt0,(219030256,1169570),rt91,rt1,rt2,rt467,rt0,(194303339,1331924),rt1,rt2,rt1,rt468,(148321954,1782200),rt4,rt469,(45854567,6076532),(86112470,3172535),rt255,rt557,rt558] [rt11,rt11,rt11,rt11,rt11,rt11,rt124,rt124,(115388273,2330055),(115388273,2330055),rt568,rt54,rt54,rt54,rt568,rt54,rt54,rt54,rt568,rt54,rt0,rt39,rt39,rt557,rt558],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt2,rt2,rt1,rt2,rt1,rt0,rt0,rt91,rt4,rt0,rt467,rt2,rt628,rt2,rt4,rt2,rt468,rt499,(201998529,1268189),rt469,rt184,rt185,rt255,rt39,rt75] [rt11,rt11,rt11,rt11,rt11,rt11,rt124,rt124,rt292,rt292,rt186,rt54,rt54,rt54,rt186,rt54,rt54,rt54,rt186,rt54,rt0,rt39,rt39,rt39,rt75],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt4,rt10,rt37,rt2,rt10,rt4,rt0,rt91,rt0,rt1,rt467,rt1,rt4,rt1,rt0,rt1,rt468,rt499,rt0,rt469,rt184,rt185,rt255,rt39,rt75] [rt11,rt11,rt11,rt11,rt11,rt11,rt124,rt124,rt292,rt292,rt186,rt54,rt54,rt54,rt186,rt54,rt54,rt54,rt186,rt54,rt0,rt39,rt39,rt39,rt75]]
private theorem success : checkAll pk1_30_30_28_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_28_0 lg mn ≤ 82692395716804688 := by decide +kernel
theorem cert : Cert pk1_30_30_28_0 vx1 82692395716804688 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_28_0 82692395716804688 ≤ 85665215887270024 := by decide +kernel
end pk1_30_30_28_0_v

namespace pk1_30_30_2_0_v
private def lg : Ledger := ⟨vx1,vx40,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![151524193602,37121422081,0,373270624],
vx0,
![328251242636,133853717525,9570293580,0],
![432999861291,0,0,0],
vx0,
![0,0,0,1404010669],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2726468742593,685985116019,45509713267,660133894],
![17256144161000,0,73456820157,0],
![16624797967360,0,0,0],
![0,371259946359,1738200335,0],
![24732343923640,210266556374,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![834875209748,77543387789,14326504434,532028453]
  | some i => match i.val with
    | 1 => ![635935335965,51513247379,12004901709,249721244]
    | 3 => ![585363814150,51513481147,11046669234,249721276]
    | 4 => ![585363814150,51513481147,11046669234,249721276]
    | 5 => ![888100506878,77543387789,14326504434,532028453]
    | 7 => vx33
    | 9 => vx33
    | 10 => vx33
    | 12 => vx33
    | 13 => ![760936716008,77543387789,14326504434,532028453]
    | 15 => ![1266441862878,78221676128,14968968564,516709923]
    | 16 => ![1684838942878,111071024488,27521417324,454892388]
    | 17 => ![940742580878,77543387789,14326504434,532028453]
    | 18 => vx33
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt0,rt6,rt1,rt663,rt664,rt665,(90042697,3031152),rt0,rt1,rt676,rt1,rt0,rt0,(202826170,1261335),rt1,(164612536,1596168),rt2,rt2,rt677,rt452,(86923246,3139468),(160456404,1643629),rt391,rt293] [rt40,rt40,rt40,rt40,rt40,rt40,rt695,rt695,(136027104,1962336),(136027104,1962336),rt251,rt134,rt134,rt134,rt251,rt134,rt134,rt134,rt251,rt134,rt453,(112894799,2388509),(112894799,2388509),rt391,rt293],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,(210691599,1216659),rt1,rt443,rt494,rt444,rt445,rt697,rt0,rt623,rt454,rt2,rt1,rt0,rt455,rt1,rt622,rt0,rt4,rt456,rt252,rt552,(159371203,1656022),rt207,rt137] [rt40,rt40,rt40,rt40,rt40,rt40,rt464,rt464,rt4,(130289186,2048742),rt123,rt29,rt29,rt29,rt123,rt29,rt29,rt29,rt123,rt29,rt360,rt718,rt718,rt207,rt137],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt0,rt619,rt443,rt0,rt444,rt445,rt697,rt2,rt623,rt454,rt1,rt1,rt0,rt455,rt2,rt622,rt0,rt0,rt456,rt252,rt552,(159371203,1656022),rt207,rt137] [rt40,rt40,rt40,rt40,rt40,rt40,rt464,rt464,(130289186,2048742),(130289186,2048742),rt123,rt29,rt29,rt29,rt123,rt29,rt29,rt29,rt123,rt29,rt360,rt718,rt718,rt207,rt137],
quote90 12055 77542600340 5715895589 119208089 2256715 0 0 [rt2,rt0,rt0,rt2,rt2,rt670,rt0,rt164,rt2,rt1,rt470,rt0,rt2,rt2,rt2,rt2,(173165167,1506998),rt1,rt1,rt426,(46673652,5970147),(87836646,3107559),rt427,(114341002,2354027),(128595988,2076467)] [rt14,rt14,rt14,rt14,rt14,rt14,rt701,rt701,rt257,rt257,(124249728,2159915),rt53,rt53,rt53,(124249728,2159915),rt53,rt53,rt53,(124249728,2159915),rt53,(148955198,1774969),rt138,rt138,(114341002,2354027),(128595988,2076467)],
quote90 12055 77542600340 5920516119 96404311 2820451 0 0 [rt1,rt1,rt0,rt2,rt1,rt216,rt2,rt164,rt0,rt1,rt470,rt1,rt10,rt1,rt4,rt0,(173165167,1506998),rt2,(236601906,1070342),rt426,rt629,rt630,rt427,rt138,rt392] [rt14,rt14,rt14,rt14,rt14,rt14,rt206,rt206,rt257,rt257,rt272,rt113,rt113,rt113,rt272,rt113,rt113,rt113,rt272,rt113,rt631,rt138,rt138,rt138,rt392],
quote90 12055 77542600340 5686091317 96404311 2820451 0 0 [rt0,rt1,rt1,rt0,rt0,rt216,rt178,rt164,rt0,rt1,rt470,rt0,rt1,rt1,rt2,rt4,rt4,rt2,rt0,rt426,rt629,rt630,rt427,rt138,rt392] [rt14,rt14,rt14,rt14,rt14,rt14,rt206,rt206,rt257,rt257,rt272,rt113,rt113,rt113,rt272,rt113,rt113,rt113,rt272,rt113,rt631,rt138,rt138,rt138,rt392],
quote90 12055 77542600340 6025062481 96404311 2820451 0 0 [rt0,rt0,rt1,rt548,rt420,rt216,rt178,rt164,rt0,rt6,rt470,rt4,rt1,rt0,rt719,rt0,(173165167,1506998),rt2,rt0,rt426,rt629,rt630,rt427,rt138,rt392] [rt14,rt14,rt14,rt14,rt14,rt14,rt206,rt206,rt257,rt257,rt272,rt113,rt113,rt113,rt272,rt113,rt113,rt113,rt272,rt113,rt631,rt138,rt138,rt138,rt392],
quote90 12055 77542600340 5545853952 96404311 2820451 0 0 [rt4,rt0,rt10,rt4,rt1,rt10,rt0,rt164,rt2,rt19,rt19,rt0,rt19,rt2,rt0,rt1,rt19,rt10,rt10,rt426,rt629,rt630,rt427,rt138,rt392] [rt14,rt14,rt14,rt14,rt14,rt14,rt206,rt206,rt257,rt257,rt272,rt113,rt113,rt113,rt272,rt113,rt113,rt113,rt272,rt113,rt631,rt138,rt138,rt138,rt392],
quote90 12055 77542600340 6087537359 102139133 2654208 0 0 [rt0,rt0,rt1,rt1,rt1,rt4,rt178,rt164,rt2,(271554477,917513),rt470,rt1,rt1,rt2,rt719,rt2,rt0,(194031050,1334179),rt0,rt426,(45362685,6145775),(87323889,3125319),rt427,(113962438,2363054),(128336998,2081439)] [rt14,rt14,rt14,rt14,rt14,rt14,rt705,rt705,rt257,rt257,(115476185,2328367),rt53,rt53,rt53,(115476185,2328367),rt53,rt53,rt53,(115476185,2328367),rt53,(144771355,1830658),rt138,rt138,(113962438,2363054),(128336998,2081439)],
quote90 12055 78220890194 5427311731 137329917 1942717 0 0 [rt0,rt0,rt2,rt2,rt2,rt0,rt0,(102527130,2642961),rt0,rt1,(125200286,2141664),rt6,rt2,rt4,(219100519,1169173),rt2,rt0,rt0,rt0,(64576959,4277418),(50574079,5498319),(89362217,3054721),(162520647,1620056),(115467320,2328538),(129366540,2062636)] [rt371,rt371,rt371,rt371,rt371,rt371,rt706,rt706,(146941638,1797976),(146941638,1797976),(129153934,2065838),rt291,rt291,rt291,(129153934,2065838),rt291,rt291,rt291,(129153934,2065838),rt291,(161403098,1632818),(114347171,2353880),(114347171,2353880),(115467320,2328538),(129366540,2062636)],
quote90 12055 111070239516 537426023 226152863 1129348 0 0 [rt2,rt1,rt4,rt2,rt0,rt0,rt0,(188502806,1379966),rt4,rt1,(189243392,1373832),rt2,rt1,rt0,rt0,rt0,rt1,rt0,rt1,(97609719,2785508),(54887451,5055420),(91049302,2996288),(176736331,1477420),(116712883,2304623),(130218673,2049804)] [rt632,rt632,rt2,rt632,rt632,rt632,(126698152,2112905),(126698152,2112905),rt1,rt1,rt4,rt503,rt503,rt503,rt0,rt503,rt503,rt503,rt2,rt503,(175168877,1490402),(124349122,2158007),(124349122,2158007),(116712883,2304623),(130218673,2049804)],
quote90 12055 77542600340 5872977722 126274145 2121046 0 0 [rt2,rt0,rt6,(242822054,1035216),rt1,rt2,rt178,rt164,rt1,rt6,rt470,rt1,rt2,rt0,rt719,rt0,rt0,rt2,rt0,rt426,(47216354,5899660),(88048913,3100207),rt427,(114497717,2350291),(128703202,2074408)] [rt14,rt14,rt14,rt14,rt14,rt14,rt712,rt712,rt257,rt257,(125772543,2130677),rt53,rt53,rt53,(125772543,2130677),rt53,rt53,rt53,(125772543,2130677),rt53,(150687188,1755190),rt138,rt138,(114497717,2350291),(128703202,2074408)],
quote90 12055 77542600340 6087537359 96404311 2820451 0 0 [rt1,rt1,rt1,rt548,rt420,rt216,rt178,rt164,rt0,rt6,rt470,rt4,rt2,rt1,rt719,rt4,rt0,rt2,rt2,rt426,rt629,rt630,rt427,rt138,rt392] [rt14,rt14,rt14,rt14,rt14,rt14,rt206,rt206,rt257,rt4,rt272,rt113,rt113,rt113,rt272,rt113,rt113,rt113,rt272,rt113,rt631,rt138,rt138,rt138,rt392],
quote90 12055 77542600340 6087537359 112063768 2408324 0 0 [rt4,rt10,rt10,rt2,rt2,rt4,rt178,rt164,rt1,rt4,rt470,rt2,rt4,rt4,rt1,rt0,rt4,(202602639,1263186),rt1,rt426,(46124938,6041415),(87622028,3114993),rt427,(114182552,2357805),(128487586,2078548)] [rt14,rt14,rt14,rt14,rt14,rt14,rt714,rt714,rt4,rt257,(120577505,2230422),rt53,rt53,rt53,(120577505,2230422),rt53,rt53,rt53,(120577505,2230422),rt53,(147204023,1794966),rt138,rt138,(114182552,2357805),(128487586,2078548)]]
private theorem success : checkAll pk1_30_30_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_2_0 lg mn ≤ 78173694478587062 := by decide +kernel
theorem cert : Cert pk1_30_30_2_0 vx1 78173694478587062 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_2_0 78173694478587062 ≤ 81036317441307494 := by decide +kernel
end pk1_30_30_2_0_v

namespace pk1_30_30_30_0_v
private def lg : Ledger := ⟨vx1,vx40,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,15915512977,0,297389453],
vx0,
![306978237572,0,6123431161,0],
![0,125007040666,0,0],
![43407730638,0,0,0],
![0,0,0,1944230933],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3168467879911,461199682675,60354108867,380380508],
![16907999857001,270653930373,54317600798,0],
vx0,
![15021219562310,565710591666,1738224489,0],
vx55] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![834875124877,77543387789,14326504535,532028191]
  | some i => match i.val with
    | 1 => ![635935335964,51513247379,12004901705,249721244]
    | 3 => vx41
    | 4 => vx41
    | 5 => ![888100506877,77543387789,14326504535,532028191]
    | 7 => vx34
    | 9 => vx34
    | 10 => vx34
    | 12 => vx34
    | 13 => ![760936716008,77543387789,14326504535,532028191]
    | 15 => ![1265409542879,77840270320,14999634669,523989871]
    | 16 => ![1545057033877,118627640135,29978679873,458372196]
    | 17 => ![940742580877,77543387789,14326504535,532028191]
    | 18 => vx34
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt0,rt0,(215778519,1187933),rt663,rt664,rt665,(89839345,3038195),rt2,rt2,rt613,rt4,rt614,rt0,(172050613,1516229),rt4,rt615,rt616,rt0,rt617,rt357,rt358,(151688922,1743750),rt283,rt204] [rt40,rt40,rt40,rt40,rt40,rt40,rt666,rt666,rt667,rt667,rt215,rt111,rt111,rt111,rt215,rt111,rt111,rt111,rt215,rt111,rt567,rt696,rt696,rt283,rt204],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,(210691599,1216659),rt1,rt443,rt494,rt444,rt445,rt669,rt0,rt4,rt382,rt0,rt383,rt1,rt2,rt4,rt384,rt385,rt2,rt386,rt162,rt163,rt698,rt135,rt87] [rt40,rt40,rt40,rt40,rt40,rt40,rt446,rt446,rt447,rt447,rt90,rt43,rt43,rt43,rt90,rt43,rt43,rt43,rt90,rt43,rt0,rt465,rt465,rt135,rt87],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt0,rt619,rt443,rt494,rt444,rt445,rt669,rt0,rt0,rt382,rt0,rt383,rt2,rt547,rt4,rt384,rt385,rt0,rt386,rt162,rt163,rt698,rt135,rt87] [rt40,rt40,rt40,rt40,rt40,rt40,rt446,rt446,rt447,rt447,rt90,rt43,rt43,rt43,rt90,rt43,rt43,rt43,rt90,rt43,rt0,rt465,rt465,rt135,rt87],
quote90 12055 77542600340 5715895589 119208089 2256715 0 0 [rt0,rt2,rt1,rt0,rt2,rt670,rt178,rt164,rt0,rt2,rt250,rt0,rt671,rt1,rt0,rt4,rt359,(143575960,1848659),(202474555,1264247),rt220,(45432516,6135890),(85947394,3179267),rt225,rt699,rt700] [rt14,rt14,rt14,rt14,rt14,rt14,rt368,rt368,rt96,rt96,rt222,rt52,rt52,rt52,rt222,rt52,rt52,rt52,rt222,rt52,rt2,rt51,rt51,rt699,rt700],
quote90 12055 77542600340 5920516119 96404311 2820451 0 0 [rt1,rt1,rt2,rt0,rt4,rt216,rt4,rt387,rt0,rt1,rt250,rt0,rt450,rt0,rt0,rt0,rt359,rt451,(199663319,1287530),rt220,rt268,rt269,rt225,rt51,rt205] [rt14,rt14,rt14,rt14,rt14,rt14,rt203,rt203,rt96,rt96,rt125,rt44,rt44,rt44,rt125,rt44,rt44,rt44,rt125,rt44,rt0,rt51,rt51,rt51,rt205],
quote90 12055 77542600340 5686091317 96404311 2820451 0 0 [rt0,rt0,rt0,rt0,rt0,rt216,rt178,rt387,rt0,rt0,rt250,rt1,rt450,rt0,rt0,rt1,rt359,rt451,rt0,rt220,rt268,rt269,rt225,rt51,rt205] [rt14,rt14,rt14,rt14,rt14,rt14,rt203,rt203,rt96,rt96,rt125,rt44,rt44,rt44,rt125,rt44,rt44,rt44,rt125,rt44,rt4,rt51,rt51,rt51,rt205],
quote90 12055 77542600340 6025062481 96404311 2820451 0 0 [rt0,rt1,rt6,rt1,rt420,rt216,rt178,rt387,rt1,rt0,rt250,rt0,rt450,rt2,rt2,rt1,rt359,rt451,(199663319,1287530),rt220,rt268,rt269,rt225,rt51,rt205] [rt14,rt14,rt14,rt14,rt14,rt14,rt203,rt203,rt96,rt96,rt125,rt44,rt44,rt44,rt125,rt44,rt44,rt44,rt125,rt44,(185950406,1401106),rt51,rt51,rt51,rt205],
quote90 12055 77542600340 5545853952 96404311 2820451 0 0 [rt4,rt1,rt2,rt2,rt0,rt216,rt4,rt387,rt0,rt37,rt250,rt2,rt4,rt2,rt10,rt1,rt10,rt10,rt4,rt220,rt268,rt269,rt225,rt51,rt205] [rt14,rt14,rt14,rt14,rt14,rt14,rt203,rt203,rt96,rt96,rt125,rt44,rt44,rt44,rt125,rt44,rt44,rt44,rt125,rt44,rt0,rt51,rt51,rt51,rt205],
quote90 12055 77542600340 6087537359 102139133 2654208 0 0 [rt0,rt2,rt1,rt1,rt1,(133030864,2007456),rt178,rt164,rt0,rt0,rt250,rt1,(181410792,1438704),rt0,rt2,rt1,rt2,(128834049,2071896),(202474555,1264247),rt220,(44121549,6321462),(85434637,3200180),rt225,rt703,rt704] [rt14,rt14,rt14,rt14,rt14,rt14,rt672,rt672,rt96,rt96,rt549,rt52,rt52,rt52,rt549,rt52,rt52,rt52,rt549,rt52,rt0,rt51,rt51,rt703,rt704],
quote90 12055 77839484370 5445641824 137611257 1938481 0 0 [rt1,rt0,rt0,rt0,rt2,rt0,rt1,(102737172,2636872),rt0,rt1,(107770713,2510684),rt2,(201171996,1275035),rt0,rt0,rt0,(153065658,1728029),rt2,rt4,(55586969,4989307),(49322302,5642231),(87468802,3120300),(153787895,1719781),(107935225,2506761),(124906178,2147311)] [rt92,rt92,rt92,rt92,rt92,rt92,rt673,rt673,rt674,rt674,rt550,rt281,rt281,rt281,rt550,rt281,rt281,rt281,rt550,rt281,rt0,(108202951,2500378),(108202951,2500378),(107935225,2506761),(124906178,2147311)],
quote90 5328 118626852359 70490037 207390180 1235302 0 0 [rt1,rt4,rt6,rt6,rt49,rt0,rt6,rt2,rt0,rt0,rt0,rt2,rt1,rt0,rt0,rt0,rt0,rt1,rt1,(95005509,2861000),(52205264,5322074),(88596413,3081245),(170751706,1526987),rt707,rt708] [rt421,rt421,rt421,rt421,rt0,rt4,rt675,rt675,rt0,rt1,rt0,rt282,rt282,rt282,(176320261,1480866),rt282,rt282,rt282,rt2,rt282,(222237807,1151457),rt709,rt709,rt707,rt708],
quote90 12055 77542600340 5872977722 126274145 2121046 0 0 [rt0,rt2,rt0,rt2,rt1,(164465451,1597847),rt2,rt164,rt0,rt0,rt250,rt0,rt671,rt0,rt0,rt0,rt359,(149678686,1766707),rt0,rt220,(45975218,6060861),(86159661,3170610),rt225,rt710,rt711] [rt14,rt14,rt14,rt14,rt14,rt14,rt368,rt368,rt96,rt96,rt222,rt52,rt52,rt52,rt222,rt52,rt52,rt52,rt222,rt52,rt0,rt51,rt51,rt710,rt711],
quote90 12055 77542600340 6087537359 96404311 2820451 0 0 [rt2,rt1,rt6,rt548,rt420,rt216,rt178,rt387,rt2,rt1,rt250,rt0,rt450,rt0,rt2,rt2,rt359,rt451,rt0,rt220,rt268,rt269,rt225,rt51,rt205] [rt14,rt14,rt14,rt14,rt14,rt14,rt203,rt203,rt96,rt96,rt125,rt44,rt44,rt44,rt125,rt44,rt44,rt44,rt125,rt44,(185950406,1401106),rt51,rt51,rt51,rt205],
quote90 12055 77542600340 6087537359 112063768 2408324 0 0 [rt4,rt10,rt10,rt4,rt37,rt10,rt2,rt164,rt1,rt0,rt19,rt1,rt19,rt2,rt0,rt2,rt359,(137405639,1941577),rt0,rt220,(44883802,6213562),(85732776,3188021),rt225,rt51,rt713] [rt14,rt14,rt14,rt14,rt14,rt14,rt368,rt368,rt96,rt96,rt222,rt52,rt52,rt52,rt222,rt52,rt52,rt52,rt222,rt52,rt0,rt51,rt51,rt51,rt713]]
private theorem success : checkAll pk1_30_30_30_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_30_0 lg mn ≤ 75461503866128388 := by decide +kernel
theorem cert : Cert pk1_30_30_30_0 vx1 75461503866128388 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_30_0 75461503866128388 ≤ 78324126828848820 := by decide +kernel
end pk1_30_30_30_0_v

namespace pk1_30_30_4_0_v
private def lg : Ledger := ⟨vx1,vx56,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,4066581045,0,171145470],
vx0,
![280513776966,3698601137,3828732461,0],
vx0,
![0,181445950043,0,0],
![36576955462,0,0,2307083801],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3039431374605,384973871688,45851275374,0],
![17256144161001,272151105213,77750185504,0],
![16624797967360,0,0,0],
![0,371259946359,1572108253,0],
![24732343923640,220890702874,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx19
  | some i => match i.val with
    | 1 => ![635935335965,51513251478,12004901549,249721277]
    | 3 => ![585363808968,51513481145,11046669443,249721299]
    | 4 => ![585363808968,51513481145,11046669443,249721299]
    | 5 => ![1240277826966,87647904617,15551151520,488400659]
    | 7 => vx19
    | 9 => vx19
    | 10 => vx19
    | 12 => ![1032521267966,87647904617,15947328948,488400659]
    | 13 => vx19
    | 15 => ![1624163858967,87874613324,15814348773,482125659]
    | 16 => ![2162855533966,190425717753,31582782509,400068739]
    | 17 => ![1211761180967,87647904617,15551151520,488400659]
    | 18 => vx19
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt1,rt6,rt2,rt1,(165087215,1590747),rt2,rt620,rt0,(207360177,1235472),(93100477,2925245),rt0,rt0,rt2,rt4,rt0,(132229671,2019521),(146231115,1808675),rt4,(48020216,5796806),rt452,(86923246,3139468),(160644503,1641481),rt391,rt293] [rt35,rt35,rt35,rt35,rt35,rt35,rt372,rt372,(109267595,2474993),(109267595,2474993),(96040466,2830998),rt504,rt504,rt504,(96040466,2830998),rt504,rt504,rt504,(96040466,2830998),rt504,rt453,(113027143,2385354),(113027143,2385354),rt391,rt293],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,(244740579,1024382),rt1,rt1,(207088185,1237008),rt2,rt621,rt389,rt2,rt0,(88211537,3094575),rt2,(164661534,1595608),rt1,(154370209,1713131),rt0,(125285959,2140019),(140368455,1896960),rt2,(45498552,6126543),rt252,rt552,(159559303,1653874),rt207,rt137] [rt35,rt35,rt35,rt35,rt35,rt35,rt372,rt372,rt720,rt720,rt569,rt294,rt294,rt294,rt569,rt294,rt294,rt294,rt569,rt294,rt360,rt721,rt721,rt207,rt137],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt0,rt6,rt0,rt0,rt495,rt4,rt389,rt0,rt0,(88211537,3094575),rt2,(164661534,1595608),rt0,rt2,rt0,(125285959,2140019),(140368455,1896960),rt0,(45498552,6126543),rt252,rt552,(159559303,1653874),rt207,rt137] [rt35,rt35,rt35,rt35,rt35,rt35,rt372,rt372,rt720,rt720,rt569,rt294,rt294,rt294,rt569,rt294,rt294,rt294,rt569,rt294,rt360,rt721,rt721,rt207,rt137],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt4,rt2,rt2,rt4,rt1,rt361,rt2,rt91,rt2,rt0,rt505,rt1,rt722,rt1,rt0,rt0,rt471,(180543518,1445888),rt2,rt472,(47389687,5877147),(88116708,3097859),rt473,(114547770,2349097),(128737445,2073751)] [rt11,rt11,rt11,rt11,rt11,rt11,rt124,rt124,rt258,rt258,rt170,rt295,rt295,rt295,rt170,rt295,rt295,rt295,rt170,rt295,(150302139,1759587),rt126,rt126,(114547770,2349097),(128737445,2073751)],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt4,rt0,rt1,rt0,rt0,rt361,rt4,rt91,rt4,rt2,rt505,rt0,rt722,rt1,rt0,rt0,rt471,rt2,rt4,rt472,rt284,rt285,rt473,rt126,rt296] [rt11,rt11,rt11,rt11,rt11,rt11,rt124,rt124,rt258,rt258,rt170,rt61,rt61,rt61,rt170,rt61,rt61,rt61,rt170,rt61,rt286,rt126,rt126,rt126,rt296],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt2,rt0,rt1,rt0,rt1,rt0,rt2,rt91,rt2,rt2,rt505,rt2,rt722,rt2,(173034643,1508079),rt1,rt471,(156458607,1689283),rt2,rt472,rt284,rt285,rt473,rt126,rt296] [rt11,rt11,rt11,rt11,rt11,rt11,rt124,rt124,rt258,rt258,rt170,rt61,rt61,rt61,rt170,rt61,rt61,rt61,rt170,rt61,rt286,rt126,rt126,rt126,rt296],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt1,rt0,rt6,rt2,rt2,rt2,rt2,rt91,rt2,rt1,rt505,rt6,rt0,rt4,rt4,rt1,rt471,rt2,rt4,rt472,rt284,rt285,rt473,rt126,rt296] [rt11,rt11,rt11,rt11,rt11,rt11,rt124,rt124,rt258,rt258,rt170,rt61,rt61,rt61,rt170,rt61,rt61,rt61,rt170,rt61,rt286,rt126,rt126,rt126,rt296],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt4,rt0,rt4,rt0,rt1,rt10,rt1,rt624,rt4,rt19,(100898241,2690179),rt0,rt2,rt0,rt4,rt0,rt19,rt10,rt10,(52042220,5339690),rt284,rt285,rt2,rt126,rt296] [rt11,rt11,rt11,rt11,rt11,rt11,rt716,rt716,(118419462,2271856),(118419462,2271856),(104084476,2598575),rt61,rt61,rt61,(104084476,2598575),rt61,rt61,rt61,(104084476,2598575),rt61,rt286,(114244961,2356317),(114244961,2356317),rt126,rt296],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt1,rt1,rt6,rt0,rt4,rt0,rt1,rt91,rt2,rt2,rt505,rt0,rt722,rt2,rt0,rt1,rt471,rt2,rt2,rt472,rt284,rt285,rt473,rt126,rt296] [rt11,rt11,rt11,rt11,rt11,rt11,rt124,rt124,rt258,rt258,rt170,rt61,rt61,rt61,rt170,rt61,rt61,rt61,rt170,rt61,rt286,rt126,rt126,rt126,rt296],
quote90 12055 87873830457 4963398278 145085694 1825924 0 0 [rt0,rt1,rt0,rt4,rt0,rt4,rt1,rt686,rt0,rt1,(100219768,2709847),rt2,rt2,rt2,rt2,rt2,(142341129,1867254),(188875692,1376877),rt0,(51692271,5377501),(51347277,5414777),(89664636,3044246),(162224777,1623435),(115391484,2329994),(129519290,2060336)] [rt169,rt169,rt169,rt169,rt169,rt169,rt717,rt717,(117623170,2287145),(117623170,2287145),(103384577,2618105),rt506,rt506,rt506,(103384577,2618105),rt506,rt506,rt506,(103384577,2618105),rt506,rt4,(114139001,2358844),(114139001,2358844),(115391484,2329994),(129519290,2060336)],
quote90 0 190424936934 0 202924386 1260521 0 0 [rt0,rt0,rt37,rt2,rt0,rt2,rt1,rt1,rt2,rt1,rt2,rt0,rt1,rt0,rt0,rt2,rt0,rt4,rt2,(93188151,2922208),(56900799,4873401),(91836780,2969013),(180082573,1449705),(117294273,2293460),(130616422,2043815)] [rt422,rt422,rt422,rt0,rt2,rt422,(166225113,1577753),(166225113,1577753),rt0,rt0,rt2,rt507,rt507,rt507,(186376337,1397578),rt507,rt507,rt507,rt0,rt507,rt4,(126703490,2112803),(126703490,2112803),(117294273,2293460),(130616422,2043815)],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt0,rt2,rt1,rt1,rt2,rt0,rt4,rt91,rt0,rt1,rt505,rt2,rt2,rt1,rt0,rt0,rt471,(177237638,1473268),(191879985,1351995),rt472,(47095703,5915330),(88001722,3101842),rt473,(114462877,2351122),(128679366,2074866)] [rt11,rt11,rt11,rt11,rt11,rt11,rt124,rt124,rt258,rt258,rt170,rt295,rt295,rt295,rt170,rt295,rt295,rt295,rt170,rt295,(150302139,1759587),rt126,rt126,(114462877,2351122),(128679366,2074866)],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt1,rt0,rt0,rt2,rt4,rt0,rt0,rt91,rt0,rt0,rt505,rt1,rt2,rt0,(173034643,1508079),rt2,rt471,rt4,rt0,rt472,rt284,rt285,rt473,rt126,rt296] [rt11,rt11,rt11,rt11,rt11,rt11,rt124,rt124,rt258,rt258,rt170,rt61,rt61,rt61,rt170,rt61,rt61,rt61,rt170,rt61,rt286,rt126,rt126,rt126,rt296],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt4,rt4,rt19,rt0,rt10,rt37,rt0,rt91,rt0,rt0,rt37,rt1,rt4,rt0,rt0,rt1,rt471,rt2,(191879985,1351995),rt472,rt284,rt285,rt473,rt126,rt296] [rt11,rt11,rt11,rt11,rt11,rt11,rt124,rt124,rt258,rt258,rt170,rt61,rt61,rt61,rt170,rt61,rt61,rt61,rt170,rt61,rt286,rt126,rt126,rt126,rt296]]
private theorem success : checkAll pk1_30_30_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_4_0 lg mn ≤ 84768907465079695 := by decide +kernel
theorem cert : Cert pk1_30_30_4_0 vx1 84768907465079695 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_4_0 84768907465079695 ≤ 87741727635545031 := by decide +kernel
end pk1_30_30_4_0_v

namespace pk1_30_30_8_0_v
private def lg : Ledger := ⟨vx1,vx56,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx54,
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
![2987500060239,473339837788,118718603467,648543083],
![16907999857001,270653930373,0,0],
![16982449788805,0,0,0],
![0,361068772691,0,5754],
![24282261553196,215265965476,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx20
  | some i => match i.val with
    | 1 => ![635935335964,51513251478,12004901819,249721277]
    | 3 => ![585363812853,51513487353,11046669256,249721277]
    | 4 => ![585363812853,51513487353,11046669256,249721277]
    | 5 => ![1240277826965,87647904617,15551151904,488401234]
    | 7 => vx20
    | 9 => vx20
    | 10 => vx20
    | 12 => ![1032521344331,87647904617,15947329086,488401234]
    | 13 => vx20
    | 15 => ![1624163858967,87874613324,15814348403,482125713]
    | 16 => ![1997651909951,122903807368,34486940132,409996364]
    | 17 => ![1211761180967,87647904617,15551151904,488401234]
    | 18 => vx20
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt2,rt6,rt0,(221830220,1153759),(165087215,1590747),rt0,rt620,rt4,(258142311,964640),(115900619,2320218),rt0,rt0,rt1,(202826102,1261335),rt0,(164612481,1596168),(138294774,1928188),rt2,(59780289,4632243),rt357,rt358,rt419,rt217,rt218] [rt35,rt35,rt35,rt35,rt35,rt35,rt551,rt551,rt680,rt680,rt423,rt183,rt183,rt183,rt423,rt183,rt183,rt183,rt423,rt183,rt4,rt668,rt668,rt217,rt218],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,(244740579,1024382),rt1,rt0,rt1,rt4,rt621,rt389,rt0,rt559,rt560,rt0,rt0,rt2,rt561,rt0,rt625,rt562,rt0,rt563,rt162,rt163,rt219,rt94,rt95] [rt35,rt35,rt35,rt35,rt35,rt35,rt369,rt369,rt460,rt460,rt224,rt29,rt29,rt29,rt224,rt29,rt29,rt29,rt224,rt29,rt0,rt448,rt448,rt94,rt95],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt1,rt6,rt1,rt2,rt495,rt621,rt389,rt1,rt559,rt560,rt0,rt2,rt0,rt561,rt1,rt625,rt562,rt2,rt563,rt162,rt163,rt219,rt94,rt95] [rt35,rt35,rt35,rt35,rt35,rt35,rt369,rt369,rt460,rt460,rt224,rt29,rt29,rt29,rt224,rt29,rt29,rt29,rt224,rt29,rt0,rt448,rt448,rt94,rt95],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt1,rt2,rt0,rt2,rt0,rt361,rt2,rt91,rt2,rt4,rt270,rt0,rt1,rt1,rt2,rt2,rt462,rt2,rt1,rt254,(46148551,6038348),(86227456,3167845),rt474,rt226,(127594950,2095687)] [rt11,rt11,rt11,rt11,rt11,rt11,rt370,rt370,rt683,rt683,rt564,rt23,rt23,rt23,rt564,rt23,rt23,rt23,rt564,rt23,rt0,rt259,rt259,rt226,(127594950,2095687)],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt2,rt2,rt0,rt0,rt1,rt361,rt2,rt91,rt0,rt4,rt270,rt0,rt1,rt0,rt2,rt0,rt462,rt424,rt1,rt254,rt184,rt185,rt474,rt226,rt297] [rt11,rt11,rt11,rt11,rt11,rt11,rt76,rt76,rt136,rt136,rt77,rt23,rt23,rt23,rt77,rt23,rt23,rt23,rt77,rt23,rt0,rt259,rt259,rt226,rt297],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt2,rt4,rt0,rt0,rt0,rt2,rt0,rt91,rt0,rt6,rt270,rt2,rt2,rt2,rt0,rt0,rt462,rt424,rt1,rt254,rt184,rt185,rt474,rt226,rt297] [rt11,rt11,rt11,rt11,rt11,rt11,rt76,rt76,rt136,rt136,rt77,rt23,rt23,rt23,rt77,rt23,rt23,rt23,rt77,rt23,rt0,rt259,rt259,rt226,rt297],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt0,rt4,rt6,rt0,rt0,rt0,rt2,rt91,rt0,rt1,rt270,rt0,rt1,rt0,rt1,rt0,rt0,rt424,rt2,rt254,rt184,rt185,rt474,rt226,rt297] [rt11,rt11,rt11,rt11,rt11,rt11,rt76,rt76,rt136,rt136,rt77,rt23,rt23,rt23,rt77,rt23,rt23,rt23,rt77,rt23,rt0,rt259,rt259,rt226,rt297],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt10,rt2,rt10,rt2,rt0,rt10,rt1,rt624,rt1,rt10,rt10,rt2,rt2,rt2,rt10,rt1,rt10,rt37,rt10,(63802293,4331955),rt184,rt185,(161906488,1627070),rt226,rt297] [rt11,rt11,rt11,rt11,rt11,rt11,rt76,rt76,rt136,rt136,rt77,rt287,rt287,rt287,rt77,rt287,rt287,rt287,rt77,rt287,rt2,(113915057,2364183),(113915057,2364183),rt226,rt297],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt2,rt0,rt6,rt1,rt1,rt361,rt2,rt91,rt2,rt6,rt270,rt0,rt0,rt0,rt684,rt0,rt0,rt2,rt4,rt254,rt184,rt185,rt474,rt226,rt297] [rt11,rt11,rt11,rt11,rt11,rt11,rt76,rt76,rt136,rt136,rt77,rt23,rt23,rt23,rt77,rt23,rt23,rt23,rt77,rt23,rt2,rt259,rt259,rt226,rt297],
quote90 12055 87873830457 4963398278 145085694 1825924 0 0 [rt1,rt0,rt2,rt1,(243297622,1032531),rt0,rt1,rt686,rt0,rt6,(123019910,2183528),rt1,rt0,rt1,(215284862,1190721),rt4,rt2,rt0,rt4,(63452344,4356591),(50106141,5549178),(87775384,3109681),(161755887,1628790),(113808904,2366714),(128376795,2080675)] [rt169,rt169,rt169,rt169,rt169,rt169,rt688,rt688,rt689,rt689,rt565,rt288,rt288,rt288,rt565,rt288,rt288,rt288,rt565,rt288,rt2,(113809096,2366710),(113809096,2366710),(113808904,2366714),(128376795,2080675)],
quote90 0 122903019346 0 250671290 990891 0 0 [rt1,rt0,rt19,rt0,rt0,rt1,rt0,rt0,rt0,rt1,rt2,rt0,rt1,rt1,rt0,rt0,rt0,rt0,rt2,(112590743,2395759),(53956532,5146541),(89281384,3057520),(182902650,1426348),(116472368,2309241),(129137463,2066086)] [rt289,rt289,rt289,rt289,rt0,rt2,rt692,rt692,(202586907,1263316),rt2,rt626,rt290,rt290,rt290,rt626,rt290,rt290,rt290,rt626,rt290,(229692955,1109357),(128687655,2074707),(128687655,2074707),(116472368,2309241),(129137463,2066086)],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt0,rt1,rt1,rt4,rt2,rt0,rt0,rt91,rt0,rt6,rt270,rt2,rt0,rt0,rt1,rt6,rt462,rt2,rt0,rt254,(45854567,6076532),(86112470,3172535),rt474,rt226,(127536871,2096802)] [rt11,rt11,rt11,rt11,rt11,rt11,rt370,rt370,rt694,rt694,rt566,rt23,rt23,rt23,rt566,rt23,rt23,rt23,rt566,rt23,rt2,rt259,rt259,rt226,(127536871,2096802)],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt0,rt49,rt1,rt1,rt4,rt0,rt91,rt0,(271008042,919433),rt270,rt0,rt0,rt1,rt684,rt1,rt0,rt424,rt1,rt254,rt184,rt185,rt474,rt226,rt297] [rt11,rt11,rt11,rt11,rt11,rt11,rt76,rt76,rt136,rt136,rt77,rt23,rt23,rt23,rt77,rt23,rt23,rt23,rt77,rt23,rt0,rt259,rt259,rt226,rt297],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt10,rt37,rt2,rt2,rt4,rt2,rt2,rt19,rt2,rt2,rt19,rt2,rt10,rt1,rt2,rt4,rt0,rt424,rt0,rt254,rt184,rt185,rt474,rt226,rt297] [rt11,rt11,rt11,rt11,rt11,rt11,rt76,rt76,rt136,rt136,rt77,rt23,rt23,rt23,rt77,rt23,rt23,rt23,rt77,rt23,(187336659,1389624),rt259,rt259,rt226,rt297]]
private theorem success : checkAll pk1_30_30_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_8_0 lg mn ≤ 83937507312501100 := by decide +kernel
theorem cert : Cert pk1_30_30_8_0 vx1 83937507312501100 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_8_0 83937507312501100 ≤ 86910327482966436 := by decide +kernel
end pk1_30_30_8_0_v

namespace pk2_0_0_0_0_v
private def lg : Ledger := ⟨vx1,![2041572150103,78686179438,11466561500,181672945],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1379105109280,26580849653,11819123625,0],
![0,4416103645,3026878804,0],
![0,119157560163,0,0],
![0,0,0,946043569],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1844675436650,661012243823,25846494722,944843334],
![24674403423000,0,117391692022,0],
vx0,
![19008926484960,627320001073,4468047360,0],
![25364812578041,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2920077236270,133719826457,25025492395,385188062]
  | some i => match i.val with
    | 1 => ![635935335966,51513271705,12004901694,249721209]
    | 3 => ![585363813067,51513250886,11046669224,249721209]
    | 4 => ![585363813067,51513250886,11046669224,249721209]
    | 5 => ![3370576572069,133719826457,25025492395,385188062]
    | 7 => ![2920077236270,133719826457,25025492407,385188062]
    | 9 => ![2920077238778,133719843417,26205347750,385188103]
    | 10 => vx57
    | 12 => ![3044274327070,135625483507,27459390821,404964895]
    | 13 => vx57
    | 15 => ![3823181845069,133719834110,25025492475,385188062]
    | 16 => ![5670828260070,193970800272,50899694241,299769539]
    | 17 => vx57
    | 18 => ![2920077238778,133719843417,25371485001,385188062]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt2,rt0,rt1,rt1,rt2,(160763393,1640123),rt0,rt2,(195497242,1322035),rt2,rt1,rt2,rt0,rt0,rt4,rt2,rt2,(100835389,2692001),(60838018,4548620),(123289077,2178360),(205612218,1245343),(147612805,1790298),(152646497,1732815)] [rt71,rt71,rt71,rt71,rt71,rt71,rt71,rt71,rt393,rt393,rt393,rt298,rt298,rt298,rt393,rt298,rt298,rt298,rt393,rt298,(126805788,2110839),(144149492,1840022),(144149492,1840022),(147612805,1790298),(152646497,1732815)],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt49,rt6,rt6,rt2,rt6,rt0,rt6,rt723,rt1,rt0,rt2,rt0,rt0,rt1,rt1,rt0,rt0,rt0,rt2,rt724,rt725,rt726,(204527017,1251471),rt727,rt728] [rt71,rt71,rt71,rt71,rt71,rt71,rt71,rt71,rt208,rt208,rt208,rt139,rt139,rt139,rt208,rt139,rt139,rt139,rt208,rt139,rt729,rt730,rt730,rt727,rt728],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt1,rt0,rt0,rt0,(258772699,962425),rt1,rt723,rt1,rt0,(190608301,1362527),rt1,rt0,rt2,rt0,rt6,rt0,rt0,rt0,rt724,rt725,rt726,(204527017,1251471),rt727,rt728] [rt71,rt71,rt71,rt71,rt71,rt71,rt71,rt71,rt208,rt208,rt208,rt139,rt139,rt139,rt208,rt139,rt139,rt139,rt208,rt139,rt729,rt730,rt730,rt727,rt728],
quote90 12055 133719044191 3190935090 229591604 1109930 0 0 [rt1,rt1,rt2,rt1,rt2,rt1,rt0,rt362,rt0,rt0,rt0,rt1,rt0,rt2,rt2,rt2,rt6,rt1,rt1,rt299,(67983060,4057391),(126083710,2124703),rt1,rt731,(154058043,1716696)] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt2,rt20,rt1,rt30,rt30,rt30,rt0,rt30,rt30,rt30,rt2,rt30,(141698330,1876934),rt227,rt227,rt731,(154058043,1716696)],
quote90 12055 133719044191 3535312433 229591604 1109930 0 0 [rt1,rt0,rt4,rt2,rt6,rt633,rt4,rt362,rt0,rt2,rt0,rt6,rt0,rt6,rt0,rt4,(288923840,856482),rt0,rt0,rt299,rt300,rt301,rt634,rt302,rt303] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt2,rt2,rt72,rt30,rt30,rt30,rt4,rt30,rt30,rt30,rt2,rt30,rt304,rt227,rt227,rt302,rt303],
quote90 12055 133719044191 3140774356 240415961 1048804 0 0 [rt2,rt4,rt2,rt0,rt0,(301210822,813309),rt2,(179488629,1454625),rt0,rt0,(135834184,1965241),rt0,rt2,rt0,rt0,rt4,rt2,rt1,rt0,(108029822,2504506),rt300,rt301,(208708350,1227859),rt302,rt303] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt72,rt72,rt72,rt140,rt140,rt140,rt72,rt140,rt140,rt140,rt72,rt140,rt304,rt227,rt227,rt302,rt303],
quote90 12055 133719044191 3711264466 202924386 1260521 0 0 [rt4,rt0,rt0,rt2,rt4,rt1,rt0,rt362,rt1,rt0,rt2,rt1,rt2,rt1,rt49,rt0,rt0,rt2,rt2,rt299,rt300,rt301,rt1,rt302,rt303] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt72,rt72,rt72,rt30,rt30,rt30,rt72,rt30,rt30,rt30,rt72,rt30,rt304,rt227,rt227,rt302,rt303],
quote90 12055 135624550159 2815168041 250671290 990891 0 0 [rt4,rt10,rt2,rt4,rt10,rt0,rt4,(188077967,1383485),rt2,rt4,rt4,rt0,rt4,rt0,rt10,rt4,rt2,rt4,rt4,(111329936,2425821),(64619121,4274450),(124767976,2149965),rt1,(148704666,1777830),(153393476,1724285)] [rt260,rt260,rt260,rt260,rt260,rt260,rt260,rt260,rt2,rt475,rt475,rt305,rt305,rt305,rt0,rt305,rt305,rt305,rt475,rt305,(134686810,1982519),(146853668,1799301),(146853668,1799301),(148704666,1777830),(153393476,1724285)],
quote90 12055 133719044191 3816409988 229591604 1109930 0 0 [rt1,rt0,rt0,rt0,rt0,rt633,rt2,rt362,rt4,rt2,rt0,rt0,rt1,rt2,rt1,rt0,rt0,rt0,rt2,rt299,rt300,rt301,rt634,rt302,rt303] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt72,rt72,rt72,rt30,rt30,rt30,rt72,rt30,rt30,rt30,rt72,rt30,rt304,rt227,rt227,rt302,rt303],
quote90 12055 133719044191 2760109868 229591604 1109930 0 0 [rt0,rt4,rt2,rt1,rt1,rt1,rt1,rt362,rt0,rt6,rt2,rt6,rt4,rt1,rt6,rt1,rt0,rt1,rt1,rt299,(72649095,3788319),(127908732,2089662),rt634,rt731,(154979846,1706169)] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt0,rt1,rt20,rt30,rt30,rt30,rt0,rt30,rt30,rt30,rt2,rt30,(151423831,1746778),rt227,rt227,rt731,(154979846,1706169)],
quote90 0 193970010775 0 250671290 990891 0 0 [rt0,rt0,rt1,rt2,rt1,rt6,rt4,rt49,rt2,rt2,rt0,rt1,rt0,rt4,rt1,rt1,rt1,rt2,rt1,(173014945,1508242),(91696997,2973855),(135358919,1972398),(236674767,1069930),(156523885,1688537),(158742873,1663197)] [rt6,rt363,rt363,rt363,rt363,rt6,rt6,rt363,rt6,rt6,rt1,rt306,rt306,rt306,(317994285,754336),rt306,rt306,rt306,rt6,rt306,(191125719,1358242),(166520892,1574375),(166520892,1574375),(156523885,1688537),(158742873,1663197)],
quote90 12055 133719044191 3455305080 229591604 1109930 0 0 [rt1,rt0,rt0,rt0,rt1,rt1,rt2,rt0,rt1,rt0,rt0,rt0,rt0,rt0,rt0,rt2,rt1,rt6,rt1,rt299,rt300,rt301,rt634,rt302,rt303] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt72,rt0,rt0,rt30,rt30,rt30,rt4,rt30,rt30,rt30,rt0,rt30,rt304,rt227,rt227,rt302,rt303],
quote90 12055 133719044191 3816409988 232765847 1092004 0 0 [rt0,rt0,rt1,rt0,rt1,rt6,rt6,(173777242,1501928),rt0,rt0,rt0,rt0,rt1,rt0,rt0,rt2,rt2,rt2,rt2,(105835447,2556827),rt300,rt301,rt1,rt302,rt303] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt72,rt72,rt72,rt140,rt140,rt140,rt72,rt140,rt140,rt140,rt72,rt140,rt304,rt227,rt227,rt302,rt303],
quote90 12055 133719044191 3816409988 229591604 1109930 0 0 [rt2,rt4,rt92,rt4,rt1,rt6,rt1,rt362,rt0,rt2,rt2,rt0,rt4,rt0,rt0,rt0,rt2,rt2,rt2,rt299,rt300,rt301,rt634,rt302,rt303] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt2,rt20,rt0,rt30,rt30,rt30,rt72,rt30,rt30,rt30,rt4,rt30,rt304,rt227,rt227,rt302,rt303]]
private theorem success : checkAll pk2_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_0_0_0_0 lg mn ≤ 143228501057934356 := by decide +kernel
theorem cert : Cert pk2_0_0_0_0 vx1 143228501057934356 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_0_0_0_0 143228501057934356 ≤ 146375074164472527 := by decide +kernel
end pk2_0_0_0_0_v

namespace pk2_12_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx58,
vx0,
vx0,
![0,145878305565,0,1688140894],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2355132335189,370566608360,37786592410,0],
![63161971163000,914267958444,97251760283,484408824],
vx0,
vx42,
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2100982432599,120120187074,22681078243,428172412]
  | some i => match i.val with
    | 1 => vx43
    | 3 => ![585363914966,51513296316,11046669346,249721296]
    | 4 => ![585363824751,51513296316,11046669346,249721296]
    | 5 => ![2458920941599,120120196095,22681078243,428172412]
    | 7 => vx7
    | 9 => vx7
    | 10 => vx7
    | 12 => ![2112098672599,120120187074,24859143293,494398724]
    | 13 => vx7
    | 15 => ![2934298960095,120120196095,22681078243,428172412]
    | 16 => ![4127813067599,177119938072,46787480938,247062983]
    | 17 => ![2215789611599,120120187074,22681078243,428172412]
    | 18 => vx7
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt0,rt0,rt1,rt2,rt394,rt2,rt273,rt6,rt0,(127434362,2098770),rt1,rt0,rt6,rt1,rt0,(180993739,1442159),rt0,rt1,(65729272,4197674),rt508,rt509,rt510,rt307,rt308] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt274,rt274,rt274,rt187,rt187,rt187,rt274,rt187,rt187,rt187,rt274,rt187,rt511,rt309,rt309,rt307,rt308],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt6,rt1,rt0,rt1,rt1,rt6,rt127,rt1,rt4,rt570,rt6,rt2,rt6,rt1,rt0,rt0,rt0,rt1,rt571,rt310,rt428,rt311,rt141,rt142] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt128,rt128,rt128,rt45,rt45,rt45,rt128,rt45,rt45,rt45,rt128,rt45,rt312,rt143,rt143,rt141,rt142],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt1,rt1,rt1,rt1,rt1,rt6,rt127,rt1,rt1,rt570,(324579782,731197),rt4,rt6,rt0,rt1,rt0,rt0,rt0,rt571,rt310,rt6,rt311,rt141,rt142] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt128,rt128,rt128,rt45,rt45,rt45,rt128,rt45,rt45,rt45,rt128,rt45,rt312,rt143,rt143,rt141,rt142],
quote90 12055 120119401129 3802197733 208083213 1231389 0 0 [rt0,rt1,rt0,rt1,rt1,rt6,rt0,rt22,rt0,rt0,rt155,rt0,rt1,rt2,rt2,rt1,rt364,rt0,rt6,rt156,(51482601,5400156),(274821707,906033),rt157,rt55,rt572] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt129,rt129,rt129,rt16,rt16,rt16,rt129,rt16,rt16,rt16,rt129,rt16,rt4,rt56,rt56,rt55,rt572],
quote90 12055 120119401129 4112741628 208083213 1231389 0 0 [rt6,rt0,rt1,rt1,rt0,rt88,rt1,rt22,rt1,rt0,rt155,rt2,rt1,rt2,rt1,rt0,rt364,rt0,rt0,rt156,rt228,rt365,rt157,rt55,rt97] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt38,rt4,rt4,rt16,rt16,rt16,rt4,rt16,rt16,rt16,rt38,rt16,rt229,rt56,rt56,rt55,rt97],
quote90 12055 120119401129 3756965054 208083213 1231389 0 0 [rt0,rt2,rt0,rt0,rt0,rt88,rt1,rt22,rt1,rt0,rt155,rt6,rt1,rt49,rt0,rt2,rt0,rt4,rt2,rt156,rt228,rt365,rt157,rt55,rt97] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt38,rt38,rt38,rt16,rt16,rt16,rt38,rt16,rt16,rt16,rt38,rt16,rt229,rt56,rt56,rt55,rt97],
quote90 12055 120119401129 4271407205 208083213 1231389 0 0 [rt2,rt0,rt0,rt2,rt4,rt1,rt1,rt22,rt1,rt6,rt155,rt6,rt0,rt6,rt1,rt1,rt4,rt2,rt0,rt156,rt228,rt365,rt157,rt55,rt97] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt38,rt38,rt38,rt16,rt16,rt16,rt38,rt16,rt16,rt16,rt38,rt16,rt229,rt56,rt56,rt55,rt97],
quote90 12055 120119401129 3544132756 228065464 1118548 0 0 [rt19,rt4,rt4,rt10,rt4,rt1,rt37,(170268052,1531584),rt0,rt37,rt2,rt2,rt4,rt2,rt19,rt1,rt2,rt10,rt4,(75792784,3624086),(47907114,5810233),rt1,rt0,rt573,rt574] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt19,rt19,rt4,rt188,rt188,rt188,rt10,rt188,rt188,rt188,rt4,rt188,(126098722,2124414),rt575,rt575,rt573,rt574],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt0,rt0,rt1,rt0,rt2,rt88,rt1,rt22,rt1,rt1,rt155,rt6,rt0,rt6,rt2,rt0,rt364,rt2,rt0,rt156,rt228,rt365,rt157,rt55,rt97] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt38,rt38,rt38,rt16,rt16,rt16,rt38,rt16,rt16,rt16,rt38,rt16,rt229,rt56,rt56,rt55,rt97],
quote90 12055 120119401129 3413699054 208083213 1231389 0 0 [rt2,rt1,rt1,rt1,rt0,rt6,rt0,rt22,rt0,rt1,rt155,rt6,rt0,rt0,(237707199,1064100),rt0,rt0,rt1,rt0,rt156,(56383406,4919046),(276738554,899298),rt157,rt55,rt576] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt129,rt129,rt129,rt16,rt16,rt16,rt129,rt16,rt16,rt16,rt129,rt16,(148409597,1781199),rt56,rt56,rt55,rt576],
quote90 0 177119145742 0 202924386 1260521 0 0 [rt4,rt0,rt0,rt0,rt0,rt6,rt1,(320462143,745665),rt6,rt1,rt1,rt6,rt1,rt6,rt4,rt0,rt1,rt0,rt2,(133498935,2000407),(68687674,4013534),(281551111,882388),(210382674,1218404),rt577,rt578] [rt171,rt171,rt171,rt171,rt171,rt171,rt171,rt171,rt366,rt366,rt366,rt189,rt189,rt189,rt366,rt189,rt189,rt189,rt366,rt189,(180796279,1443794),rt579,rt579,rt577,rt578],
quote90 12055 120119401129 4040594620 208083213 1231389 0 0 [rt1,rt1,rt0,rt0,rt1,rt1,rt2,rt22,rt0,rt0,rt155,rt2,rt0,rt1,rt0,rt2,rt364,rt0,rt1,rt156,(48976093,5683330),(273841339,909478),rt157,rt55,rt580] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt313,rt313,rt313,rt16,rt16,rt16,rt313,rt16,rt16,rt16,rt313,rt16,(128912435,2070391),rt56,rt56,rt55,rt580],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt0,rt0,rt2,rt2,rt1,rt6,rt6,rt22,rt49,rt1,rt155,rt1,rt1,rt1,rt2,rt10,rt2,rt2,rt0,rt156,rt228,rt365,rt157,rt55,rt97] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt38,rt38,rt38,rt16,rt16,rt16,rt38,rt16,rt16,rt16,rt38,rt16,rt229,rt56,rt56,rt55,rt97],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt10,rt10,rt2,rt10,rt2,rt6,rt1,rt22,rt0,rt6,rt155,rt2,rt2,rt1,rt2,rt1,rt0,rt0,rt1,rt156,rt228,rt6,rt157,rt55,rt97] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt4,rt3,rt16,rt16,rt16,rt4,rt16,rt16,rt16,rt38,rt16,rt229,rt56,rt56,rt55,rt97]]
private theorem success : checkAll pk2_12_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_12_0_0_0 lg mn ≤ 117253524123478913 := by decide +kernel
theorem cert : Cert pk2_12_0_0_0 vx1 117253524123478913 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_12_0_0_0 117253524123478913 ≤ 120400097230017084 := by decide +kernel
end pk2_12_0_0_0_v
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

namespace pk2_12_12_0_0_v
private def lg : Ledger := ⟨vx1,vx8,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![118562779198,6669290916,3337462288,0],
![0,133152771329,0,0],
vx0,
![0,0,0,1874024548],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2726468742593,654105749928,49552988178,428225957],
![60873479347000,0,79142481181,0],
![0,644558946184,0,3328],
vx0,
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx9
  | some i => match i.val with
    | 1 => ![635935335966,51513357326,12004901819,249721136]
    | 3 => vx44
    | 4 => vx44
    | 5 => ![1909628939209,110083864082,21087696885,462457892]
    | 7 => vx9
    | 9 => vx9
    | 10 => vx9
    | 12 => ![1608657227209,110083855006,22247152706,462456684]
    | 13 => vx9
    | 15 => ![2408055373209,110083864082,21087696885,462457892]
    | 16 => ![3210435140209,166041182420,44197775092,299769539]
    | 17 => ![1800331943209,110083864082,21087696885,462457892]
    | 18 => vx9
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt1,rt0,rt6,rt1,rt0,rt395,rt0,rt1,rt676,rt2,rt0,rt4,(202826170,1261335),rt0,(164612536,1596168),rt0,rt2,rt677,rt452,rt635,rt636,rt396,rt397] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt251,rt251,rt251,rt134,rt134,rt134,rt251,rt134,rt134,rt134,rt251,rt134,rt453,rt398,rt398,rt396,rt397],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt1,rt1,rt0,rt1,rt275,rt0,rt209,rt1,rt1,rt454,rt0,rt4,rt1,rt455,rt0,rt2,rt0,rt2,rt456,rt252,rt429,rt399,rt210,rt211] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt123,rt123,rt123,rt29,rt29,rt29,rt123,rt29,rt29,rt29,rt123,rt29,rt360,rt212,rt212,rt210,rt211],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt49,rt1,rt0,rt2,rt1,rt275,rt1,rt209,rt0,rt1,rt454,rt0,rt2,rt1,rt455,rt4,rt622,rt0,rt2,rt456,rt252,rt429,rt399,rt210,rt211] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt123,rt123,rt123,rt29,rt29,rt29,rt123,rt29,rt29,rt29,rt123,rt29,rt360,rt212,rt212,rt210,rt211],
quote90 12055 110083071808 4253300247 193465038 1338867 0 0 [rt1,rt1,rt2,rt2,rt0,rt42,rt0,rt36,rt0,rt0,rt247,rt4,rt1,rt0,rt4,rt0,(176993870,1475287),rt1,(241833203,1040800),rt230,(49017117,5678460),(264629595,941845),rt261,rt98,rt732] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt130,rt130,rt130,rt24,rt24,rt24,rt130,rt24,rt24,rt24,rt130,rt24,(156434177,1689561),rt99,rt99,rt98,rt732],
quote90 12055 110083071808 4538875574 193465038 1338867 0 0 [rt0,rt1,rt2,rt0,rt2,rt42,rt0,rt36,rt1,rt1,rt247,rt2,rt4,rt0,rt1,rt1,rt0,rt0,rt1,rt230,rt314,rt476,rt261,rt98,rt144] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt50,rt50,rt50,rt24,rt24,rt24,rt50,rt24,rt24,rt24,rt50,rt24,rt380,rt99,rt99,rt98,rt144],
quote90 12055 110083071808 4211704398 193465038 1338867 0 0 [rt1,rt0,rt2,rt0,rt2,rt42,rt2,rt36,rt2,rt6,rt247,rt2,rt0,rt0,rt1,rt1,rt2,(200234171,1282802),rt0,rt230,rt314,rt476,rt261,rt98,rt144] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt50,rt50,rt50,rt24,rt24,rt24,rt50,rt24,rt24,rt24,rt50,rt24,rt4,rt99,rt99,rt98,rt144],
quote90 12055 110083071808 4684784010 193465038 1338867 0 0 [rt1,rt2,rt6,rt4,rt4,rt42,rt4,rt36,rt0,rt1,rt247,rt2,rt4,rt0,rt637,rt1,rt0,(200234171,1282802),rt0,rt230,rt314,rt476,rt261,rt98,rt144] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt50,rt50,rt50,rt24,rt24,rt24,rt50,rt24,rt24,rt24,rt50,rt24,rt380,rt99,rt99,rt98,rt144],
quote90 12055 110083071808 4015984393 204102246 1253870 0 0 [rt1,rt1,rt0,rt1,rt1,rt6,rt0,rt400,rt4,rt1,(130533718,2045060),rt0,rt0,rt0,(228434025,1116466),rt1,rt4,rt2,rt2,(67327887,4098171),rt314,rt6,(174722560,1494099),rt733,rt144] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt50,rt50,rt50,rt315,rt315,rt315,rt50,rt315,rt315,rt315,rt50,rt315,rt380,rt734,rt734,rt733,rt144],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt2,rt1,rt2,rt0,rt4,rt4,rt1,rt36,rt19,rt2,rt247,rt2,rt1,rt10,rt10,rt1,rt19,rt2,rt2,rt230,rt314,rt6,rt261,rt98,rt144] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt50,rt10,rt24,rt24,rt24,rt50,rt24,rt24,rt24,rt10,rt24,rt380,rt99,rt99,rt98,rt144],
quote90 12055 110083071808 3896037913 193465038 1338867 0 0 [rt0,rt1,rt2,rt1,rt2,rt42,rt0,rt36,rt0,(277558580,896416),rt247,rt2,rt2,rt2,rt637,rt0,rt0,rt4,rt1,rt230,(54155534,5127062),(266639379,934784),rt261,rt98,rt735] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt130,rt130,rt130,rt24,rt24,rt24,rt130,rt24,rt24,rt24,rt130,rt24,rt0,rt99,rt99,rt98,rt735],
quote90 0 166040392635 0 202924386 1260521 0 0 [rt0,rt4,rt19,rt0,rt0,rt6,rt0,rt6,rt1,rt4,rt0,rt2,rt1,rt1,rt0,rt0,rt0,rt1,rt0,(125092683,2143730),(62427490,4428741),(269874781,923415),(199581702,1288206),rt736,rt737] [rt381,rt1,rt381,rt1,rt381,rt381,rt381,rt381,rt0,rt0,(229681099,1109424),rt316,rt316,rt316,rt0,rt316,rt316,rt316,rt1,rt316,(199232302,1291100),rt738,rt738,rt736,rt737],
quote90 12055 110083071808 4472529381 193465038 1338867 0 0 [rt0,rt0,rt0,rt2,rt0,rt42,rt2,rt36,rt1,rt6,rt247,rt2,rt1,rt10,rt637,rt0,rt0,rt0,rt4,rt230,(47890344,5812224),(264188881,943394),rt261,rt98,rt739] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt130,rt130,rt130,rt24,rt24,rt24,rt130,rt24,rt24,rt24,rt130,rt24,rt2,rt99,rt99,rt98,rt739],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt1,rt0,rt2,rt1,rt6,rt42,rt6,rt36,rt4,rt6,rt247,rt4,rt0,rt1,rt1,rt1,(176993870,1475287),rt0,rt1,rt230,rt314,rt476,rt261,rt98,rt144] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt50,rt50,rt50,rt24,rt24,rt24,rt50,rt24,rt24,rt24,rt50,rt24,rt380,rt99,rt99,rt98,rt144],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt4,rt2,rt10,rt37,rt1,rt1,rt0,rt36,rt1,rt1,rt247,rt1,rt37,rt0,rt4,rt0,rt0,rt0,rt4,rt230,rt314,rt6,rt261,rt98,rt144] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt50,rt50,rt50,rt24,rt24,rt24,rt50,rt24,rt24,rt24,rt50,rt24,rt4,rt99,rt99,rt98,rt144]]
private theorem success : checkAll pk2_12_12_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_12_12_0_0 lg mn ≤ 106121203102150803 := by decide +kernel
theorem cert : Cert pk2_12_12_0_0 vx1 106121203102150803 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_12_12_0_0 106121203102150803 ≤ 109267776208688974 := by decide +kernel
end pk2_12_12_0_0_v

namespace pk2_12_12_12_0_v
private def lg : Ledger := ⟨vx1,![343931239282,40709889848,5378091280,350476357],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![32096558840,123541411704,1886679773,0],
vx0,
vx0,
![0,0,0,2271037592],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3168467879911,461199682675,122165458278,178686502],
![16907999857001,270653930373,0,0],
vx0,
![17140560037766,583091733605,0,0],
![24124151304235,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1084449304248,96917869424,19167021099,511242021]
  | some i => match i.val with
    | 1 => ![635935335965,51513246026,12004901819,249721207]
    | 3 => ![585363813150,51513487354,11046669243,249721356]
    | 4 => ![585363813150,51513487354,11046669243,249721356]
    | 5 => ![1323144806247,96917869424,19167021195,511242021]
    | 7 => vx21
    | 9 => vx21
    | 10 => vx21
    | 12 => vx21
    | 13 => vx21
    | 15 => ![1836142588247,96917869424,19222675278,511240894]
    | 16 => ![2223130164500,152700245494,41068157612,423413356]
    | 17 => ![1351720515247,96917869424,19167021195,511242021]
    | 18 => vx21
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt0,rt1,rt1,rt2,rt477,rt2,rt478,rt4,rt0,rt613,rt0,rt614,rt2,rt0,rt0,rt615,rt616,(189081260,1375175),rt617,rt357,rt358,rt419,rt217,rt218] [rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt215,rt215,rt215,rt111,rt111,rt111,rt215,rt111,rt111,rt111,rt215,rt111,rt567,rt317,rt317,rt217,rt218],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt6,rt6,rt2,rt6,rt262,rt1,rt263,rt0,rt2,rt382,rt1,rt383,rt1,rt2,rt2,rt384,rt385,rt0,rt386,rt162,rt163,rt219,rt94,rt95] [rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt90,rt90,rt90,rt43,rt43,rt43,rt90,rt43,rt43,rt43,rt90,rt43,rt0,rt145,rt145,rt94,rt95],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt0,rt0,rt1,rt0,rt262,rt430,rt263,rt2,rt2,rt382,rt2,rt383,rt1,rt2,rt1,rt384,rt385,rt4,rt386,rt162,rt163,rt219,rt94,rt95] [rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt90,rt90,rt90,rt43,rt43,rt43,rt90,rt43,rt43,rt43,rt90,rt43,rt0,rt145,rt145,rt94,rt95],
quote90 12055 96917085979 4845071315 175844159 1484809 0 0 [rt1,rt0,rt0,rt0,rt0,rt401,rt0,rt41,rt0,rt0,rt276,rt0,rt740,rt0,rt0,rt2,rt373,rt2,rt1,rt231,(46636174,5975015),(86418180,3160067),rt248,rt100,rt741] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt213,rt213,rt213,rt25,rt25,rt25,rt213,rt25,rt25,rt25,rt213,rt25,(198530194,1296915),rt101,rt101,rt100,rt741],
quote90 12055 96917085979 5097892054 145563658 1818727 0 0 [rt0,rt0,rt2,rt6,rt2,rt62,rt1,rt41,rt0,rt0,rt276,rt2,rt402,rt1,rt0,rt1,rt373,rt374,rt0,rt231,rt318,rt319,rt248,rt100,rt146] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt46,rt46,rt46,rt25,rt25,rt25,rt46,rt25,rt25,rt25,rt46,rt25,rt0,rt101,rt101,rt100,rt146],
quote90 12055 96917085979 4808246378 145563658 1818727 0 0 [rt0,rt1,rt0,rt0,rt0,rt62,rt1,rt41,rt0,rt1,rt276,rt2,rt402,rt0,rt512,rt0,rt373,rt374,rt4,rt231,rt318,rt319,rt248,rt100,rt146] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt46,rt46,rt46,rt25,rt25,rt25,rt46,rt25,rt25,rt25,rt46,rt25,rt0,rt101,rt101,rt100,rt146],
quote90 12055 96917085979 5227065254 145563658 1818727 0 0 [rt0,rt0,rt2,rt0,rt0,rt2,rt0,rt41,rt1,rt2,rt276,rt1,rt402,rt0,rt512,rt0,rt2,rt374,rt2,rt231,rt318,rt319,rt248,rt100,rt146] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt46,rt46,rt46,rt25,rt25,rt25,rt46,rt25,rt25,rt25,rt46,rt25,(188054669,1383677),rt101,rt101,rt100,rt146],
quote90 12055 96917085979 4634974838 145563658 1818727 0 0 [rt37,rt19,rt37,rt4,rt37,rt4,rt19,rt41,rt1,rt10,rt276,rt1,rt10,rt4,rt4,rt1,rt2,rt4,rt10,rt231,rt318,rt319,rt248,rt100,rt146] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt46,rt46,rt46,rt25,rt25,rt25,rt46,rt25,rt25,rt25,rt46,rt25,rt0,rt101,rt101,rt100,rt146],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt0,rt6,rt1,rt1,rt1,rt62,rt6,rt41,rt2,rt1,rt276,rt0,rt402,rt0,rt512,rt0,rt2,rt374,rt1,rt231,rt318,rt319,rt248,rt100,rt146] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt46,rt46,rt46,rt25,rt25,rt25,rt46,rt25,rt25,rt25,rt46,rt25,(188054669,1383677),rt101,rt101,rt100,rt146],
quote90 12055 96917085979 4528785841 176354749 1480580 0 0 [rt2,rt0,rt0,rt0,rt1,rt0,rt2,rt581,rt2,rt0,(107700760,2512352),rt1,(201041417,1276117),rt0,rt0,rt0,rt2,rt2,rt4,(55550888,4992490),(51924813,5352376),(88486720,3085044),(162259059,1623044),rt742,rt743] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt403,rt403,rt403,rt320,rt320,rt320,rt403,rt320,rt320,rt320,rt403,rt320,rt0,rt744,rt744,rt742,rt743],
quote90 0 152699463548 0 170456489 1529432 0 0 [rt4,rt1,rt0,rt0,rt0,rt6,rt0,rt6,rt4,rt4,rt0,rt0,rt6,rt0,rt1,rt2,rt1,rt1,rt0,(113038999,2385071),(55914376,4960423),(90047154,3030998),(186999130,1392420),rt745,rt746] [rt264,rt264,rt264,rt264,rt264,rt264,rt264,rt264,rt2,rt0,rt2,rt321,rt321,rt321,rt0,rt321,rt321,rt321,rt0,rt321,rt0,rt747,rt747,rt745,rt746],
quote90 12055 96917085979 5039155560 175844159 1484809 0 0 [rt0,rt0,rt0,rt4,rt2,rt1,rt0,rt41,rt1,rt4,rt276,rt1,rt740,rt2,rt0,rt1,rt373,(160423949,1644000),rt2,rt231,(46930771,5936752),(86533405,3155367),rt248,rt100,rt748] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt213,rt213,rt213,rt25,rt25,rt25,rt213,rt25,rt25,rt25,rt213,rt25,rt0,rt101,rt101,rt100,rt748],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt1,rt0,rt2,rt2,rt6,rt62,rt6,rt41,rt0,rt2,rt276,rt2,rt402,rt0,rt2,rt1,rt373,rt374,rt1,rt231,rt318,rt319,rt248,rt100,rt146] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt46,rt46,rt46,rt25,rt25,rt25,rt46,rt25,rt25,rt25,rt46,rt25,rt0,rt101,rt101,rt100,rt146],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt2,rt10,rt10,rt19,rt6,rt62,rt1,rt41,rt4,rt2,(103720478,2608368),rt1,rt4,rt0,rt2,rt2,rt373,rt374,rt0,rt231,rt318,rt319,rt2,rt100,rt146] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt46,rt46,rt46,rt25,rt25,rt25,rt46,rt25,rt25,rt25,rt46,rt25,rt2,rt101,rt101,rt100,rt146]]
private theorem success : checkAll pk2_12_12_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_12_12_12_0 lg mn ≤ 93653014379147711 := by decide +kernel
theorem cert : Cert pk2_12_12_12_0 vx1 93653014379147711 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_12_12_12_0 93653014379147711 ≤ 96799587485685882 := by decide +kernel
end pk2_12_12_12_0_v

namespace pk2_12_4_4_0_v
private def lg : Ledger := ⟨vx1,vx13,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![180343853605,7469258375,3123058859,0],
vx59,
vx0,
![0,197878048164,0,2086834700],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2734783452027,1233139451818,40088979109,0],
vx60,
vx0,
vx0,
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx12
  | some i => match i.val with
    | 1 => ![635935335964,51513250421,12004901818,249721207]
    | 3 => ![585363914964,51513246534,11046669198,249721207]
    | 4 => ![585363808968,51513246534,11046669198,249721207]
    | 5 => vx61
    | 7 => vx3
    | 9 => vx3
    | 10 => vx12
    | 12 => vx3
    | 13 => vx12
    | 15 => vx62
    | 16 => ![2543544514247,140715501730,35435513385,341605854]
    | 17 => ![1351720515247,96917869424,19167020961,511241890]
    | 18 => vx3
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt2,rt2,rt0,rt477,rt0,rt478,rt4,rt1,(104622681,2585743),rt0,rt0,rt4,(183089712,1424799),rt0,(148594541,1779087),rt2,rt0,(53963247,5145884),rt508,rt509,rt510,rt307,rt308] [rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt277,rt277,rt277,rt190,rt190,rt190,rt277,rt190,rt190,rt190,rt277,rt190,rt511,rt309,rt309,rt307,rt308],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt6,rt6,rt2,rt6,rt262,rt1,rt263,rt0,rt1,rt582,rt0,rt2,rt2,(174534066,1495660),rt4,rt583,rt2,rt0,rt584,rt310,rt428,rt311,rt141,rt142] [rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt131,rt131,rt131,rt78,rt78,rt78,rt131,rt78,rt78,rt78,rt131,rt78,rt312,rt143,rt143,rt141,rt142],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt1,rt1,rt2,rt2,rt262,rt430,rt263,rt4,rt0,rt582,rt2,rt4,rt1,rt0,rt4,rt583,rt0,(193542711,1338224),rt584,rt310,rt6,rt311,rt141,rt142] [rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt131,rt131,rt131,rt78,rt78,rt78,rt131,rt78,rt78,rt78,rt131,rt78,rt312,rt143,rt143,rt141,rt142],
quote90 12055 96917085979 4845071315 175844159 1484809 0 0 [rt0,rt0,rt2,rt1,rt2,rt1,rt1,rt41,rt2,rt2,rt165,rt1,rt638,rt0,rt0,rt1,rt265,rt0,rt0,rt158,(49365802,5637067),(273993766,908942),rt159,rt57,rt585] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt26,rt26,rt26,rt79,rt79,rt79,rt26,rt79,rt79,rt79,rt26,rt79,(129938209,2054028),rt58,rt58,rt57,rt585],
quote90 12055 96917085979 5097892054 145563658 1818727 0 0 [rt0,rt1,rt0,rt2,rt0,rt62,rt0,rt41,rt2,rt2,rt165,rt0,rt1,rt0,rt0,rt1,rt265,rt2,rt1,rt158,rt191,rt322,rt159,rt57,rt80] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt26,rt26,rt26,rt21,rt21,rt21,rt26,rt21,rt21,rt21,rt26,rt21,rt192,rt58,rt58,rt57,rt80],
quote90 12055 96917085979 4808246378 145563658 1818727 0 0 [rt1,rt1,rt2,rt6,rt4,rt62,rt1,rt41,rt0,rt0,rt165,rt0,rt1,rt4,rt0,rt0,rt265,rt0,rt1,rt158,rt191,rt322,rt159,rt57,rt80] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt26,rt26,rt26,rt21,rt21,rt21,rt26,rt21,rt21,rt21,rt26,rt21,rt192,rt58,rt58,rt57,rt80],
quote90 12055 96917085979 5227065254 145563658 1818727 0 0 [rt2,rt0,rt4,rt1,rt1,rt62,rt6,rt41,rt2,rt1,rt165,rt0,rt0,rt0,rt2,rt2,rt2,rt1,rt1,rt158,rt191,rt322,rt159,rt57,rt80] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt26,rt26,rt26,rt21,rt21,rt21,rt26,rt21,rt21,rt21,rt26,rt21,rt192,rt58,rt58,rt57,rt80],
quote90 12055 96917085979 4634974838 145563658 1818727 0 0 [rt0,rt2,rt1,rt2,rt0,rt62,rt0,rt41,rt2,rt2,rt165,rt0,rt1,rt1,rt0,rt0,rt265,rt2,rt2,rt158,rt191,rt322,rt159,rt57,rt80] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt26,rt26,rt26,rt21,rt21,rt21,rt26,rt21,rt21,rt21,rt26,rt21,rt192,rt58,rt58,rt57,rt80],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt1,rt0,rt1,rt2,rt1,rt2,rt0,rt41,rt19,rt4,rt165,rt4,rt2,rt19,rt37,rt1,rt4,rt0,rt4,rt158,rt191,rt322,rt159,rt57,rt80] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt10,rt26,rt26,rt21,rt21,rt21,rt26,rt21,rt21,rt21,rt10,rt21,rt192,rt58,rt58,rt57,rt80],
quote90 12055 96917085979 4528785841 176354749 1480580 0 0 [rt2,rt0,rt2,rt0,rt2,rt749,rt1,rt581,rt0,rt0,(114008816,2361948),rt6,rt1,rt0,rt2,rt0,rt2,rt0,rt2,(58804517,4709386),(54654441,5078228),(276062306,901674),(183301373,1423046),rt586,rt587] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt278,rt278,rt278,rt193,rt193,rt193,rt278,rt193,rt193,rt193,rt278,rt193,(143858700,1844401),rt588,rt588,rt586,rt587],
quote90 0 140714714524 0 250671290 990891 0 0 [rt0,rt1,rt0,rt1,rt1,rt1,rt0,(242708944,1035855),rt2,rt0,rt0,rt1,rt2,rt1,rt2,rt2,rt1,rt4,rt1,(101469880,2673609),(61947245,4462550),(278914733,891651),(201662458,1270973),rt589,rt590] [rt172,rt172,rt172,rt172,rt172,rt172,rt172,rt172,rt2,rt2,rt2,rt194,rt194,rt194,rt0,rt194,rt194,rt194,rt1,rt194,(163054456,1613960),rt591,rt591,rt589,rt590],
quote90 12055 96917085979 5039155560 175844159 1484809 0 0 [rt2,rt1,rt0,rt4,rt2,rt401,rt1,rt41,rt0,rt0,rt165,rt1,rt2,rt2,rt0,rt0,rt2,rt0,rt2,rt158,(49660399,5602094),rt6,rt159,rt57,rt592] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt26,rt26,rt26,rt79,rt79,rt79,rt26,rt79,rt79,rt79,rt26,rt79,(130713632,2042351),rt58,rt58,rt57,rt592],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt2,rt0,rt1,rt2,rt6,rt62,rt6,rt41,rt4,rt2,rt165,rt4,rt2,rt2,rt0,rt2,rt265,rt1,rt1,rt158,rt191,rt6,rt159,rt57,rt80] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt26,rt26,rt26,rt21,rt21,rt21,rt26,rt21,rt21,rt21,rt26,rt21,rt192,rt58,rt58,rt57,rt80],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt19,rt4,rt19,rt2,rt1,rt62,rt0,rt41,rt0,rt0,rt19,rt0,rt2,rt2,rt0,rt2,rt2,rt0,rt0,rt158,rt191,rt6,rt159,rt57,rt80] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt26,rt26,rt26,rt21,rt21,rt21,rt26,rt21,rt21,rt21,rt26,rt21,rt192,rt58,rt58,rt57,rt80]]
private theorem success : checkAll pk2_12_4_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_12_4_4_0 lg mn ≤ 98474628959967770 := by decide +kernel
theorem cert : Cert pk2_12_4_4_0 vx1 98474628959967770 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_12_4_4_0 98474628959967770 ≤ 101621202066505941 := by decide +kernel
end pk2_12_4_4_0_v

namespace pk2_12_8_8_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,10613328139,5258220766,0],
vx0,
![0,71133794988,0,0],
vx63,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2270117629400,478926677293,55316118789,0],
![16907999857001,270653930373,59825782647,967754102],
![541352200867,0,0,0],
![16434594952769,607159027565,0,0],
![24288764188366,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx4
  | some i => match i.val with
    | 1 => ![635935335964,51513242366,12004901819,249721137]
    | 3 => vx45
    | 4 => vx45
    | 5 => vx46
    | 7 => vx4
    | 9 => vx4
    | 10 => vx4
    | 12 => ![2100982558883,120120187074,25034462904,545284144]
    | 13 => vx4
    | 15 => vx47
    | 16 => ![3460631021753,185662939652,58516041984,323131656]
    | 17 => vx64
    | 18 => vx4
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt1,rt2,rt0,rt0,rt394,rt0,rt273,rt1,rt0,(134149099,1990617),rt6,rt2,rt6,rt2,rt0,rt4,rt1,rt0,(69192663,3982102),rt357,rt358,rt419,rt217,rt218] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt166,rt166,rt166,rt195,rt195,rt195,rt166,rt195,rt195,rt195,rt166,rt195,rt567,rt317,rt317,rt217,rt218],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt1,rt6,rt0,rt1,rt1,rt6,rt127,rt6,rt4,rt4,rt6,rt2,rt6,rt0,rt4,rt750,rt0,rt0,rt593,rt162,rt163,rt219,rt94,rt95] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt81,rt81,rt81,rt8,rt81,rt81,rt81,rt8,rt81,rt0,rt145,rt145,rt94,rt95],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt1,rt0,rt1,rt1,rt249,rt1,rt127,rt6,rt2,rt751,rt6,rt2,rt1,rt0,rt2,rt750,rt0,rt4,rt593,rt162,rt163,rt219,rt94,rt95] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt81,rt81,rt81,rt8,rt81,rt81,rt81,rt8,rt81,rt0,rt145,rt145,rt94,rt95],
quote90 12055 120119401129 3802197733 208083213 1231389 0 0 [rt0,rt2,rt0,rt1,rt1,rt1,rt2,rt22,rt0,rt0,rt4,rt0,rt0,rt2,rt4,rt1,rt479,rt4,rt6,rt160,(48752973,5709818),(87246122,3128012),rt161,rt232,rt594] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt179,rt179,rt179,rt17,rt17,rt17,rt179,rt17,rt17,rt17,rt179,rt17,rt2,rt59,rt59,rt232,rt594],
quote90 12055 120119401129 4112741628 208083213 1231389 0 0 [rt2,rt1,rt0,rt0,rt2,rt6,rt2,rt22,rt1,rt0,rt177,rt2,rt2,rt1,rt0,rt0,rt479,rt1,rt1,rt160,rt196,rt197,rt161,rt82,rt83] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt17,rt17,rt17,rt3,rt17,rt17,rt17,rt3,rt17,rt2,rt59,rt59,rt82,rt83],
quote90 12055 120119401129 3756965054 208083213 1231389 0 0 [rt1,rt1,rt0,rt1,rt0,rt88,rt6,rt22,rt6,rt2,rt177,rt1,rt0,rt6,rt2,rt0,rt0,rt1,rt1,rt160,rt196,rt197,rt161,rt82,rt83] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt17,rt17,rt17,rt3,rt17,rt17,rt17,rt3,rt17,rt4,rt59,rt59,rt82,rt83],
quote90 12055 120119401129 4271407205 208083213 1231389 0 0 [rt1,rt6,rt1,rt1,rt2,rt6,rt4,rt22,rt6,rt1,rt177,rt6,rt0,rt6,rt1,rt4,rt0,rt0,rt1,rt160,rt196,rt197,rt161,rt82,rt83] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt17,rt17,rt17,rt3,rt17,rt17,rt17,rt3,rt17,rt431,rt59,rt59,rt82,rt83],
quote90 12055 120119401129 3544132756 229673898 1109465 0 0 [rt10,rt0,rt19,rt10,rt37,rt1,rt4,(171468869,1521047),rt0,rt19,rt19,rt1,rt4,rt0,rt10,rt0,rt19,rt19,rt10,(79717541,3437914),rt196,rt197,(164705007,1595112),rt82,rt83] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt10,rt37,rt3,rt198,rt198,rt198,rt19,rt198,rt198,rt198,rt10,rt198,rt0,rt595,rt595,rt82,rt83],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt0,rt1,rt0,rt2,rt1,rt88,rt6,rt22,rt0,rt1,rt177,rt1,rt1,rt6,rt1,rt1,rt0,rt0,rt1,rt160,rt196,rt197,rt161,rt82,rt83] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt17,rt17,rt17,rt3,rt17,rt17,rt17,rt3,rt17,rt431,rt59,rt59,rt82,rt83],
quote90 12055 120119401129 3413699054 208083213 1231389 0 0 [rt6,rt1,rt1,rt0,rt1,rt1,rt1,rt22,rt0,rt6,rt177,rt6,rt1,rt0,rt1,rt2,rt2,rt1,rt0,rt160,(53653778,5176175),(89162969,3061622),rt161,rt232,rt596] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt279,rt279,rt279,rt17,rt17,rt17,rt279,rt17,rt17,rt17,rt279,rt17,rt0,rt59,rt59,rt232,rt596],
quote90 0 185662157249 0 250671290 990891 0 0 [rt1,rt0,rt19,rt0,rt4,rt1,rt0,rt6,rt1,rt0,rt0,rt1,rt4,rt0,rt2,rt1,rt1,rt0,rt0,(167826961,1559460),(59079880,4687616),(91285275,2988115),(202622990,1263017),rt597,rt598] [rt147,rt147,rt147,rt147,rt147,rt147,rt147,rt147,rt147,rt0,rt0,rt2,rt2,rt2,rt147,rt2,rt2,rt2,rt2,rt2,rt1,(139233119,1914057),(142562550,1863920),rt597,rt598],
quote90 12055 120119401129 4040594620 208083213 1231389 0 0 [rt1,rt0,rt0,rt2,rt2,rt88,rt6,rt22,rt6,rt0,rt177,rt1,rt0,rt1,rt0,rt0,rt479,rt0,rt6,rt160,(46246465,6025631),(86265753,3166283),rt161,rt232,rt599] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt167,rt167,rt167,rt17,rt17,rt17,rt167,rt17,rt17,rt17,rt167,rt17,rt431,rt59,rt59,rt232,rt599],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt0,rt0,rt0,rt4,rt1,rt6,rt1,rt22,rt1,rt4,rt177,rt49,rt2,rt6,rt0,rt4,rt2,rt1,rt2,rt160,rt196,rt197,rt161,rt82,rt83] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt17,rt17,rt17,rt3,rt17,rt17,rt17,rt3,rt17,rt2,rt59,rt59,rt82,rt83],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt37,rt10,rt2,rt4,rt1,rt1,rt4,rt22,rt2,rt0,rt177,rt1,rt4,rt1,rt1,rt4,rt0,rt4,rt0,rt160,rt196,rt197,rt161,rt82,rt83] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt17,rt17,rt17,rt19,rt17,rt17,rt17,rt3,rt17,rt431,rt59,rt59,rt82,rt83]]
private theorem success : checkAll pk2_12_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_12_8_8_0 lg mn ≤ 112250805343601132 := by decide +kernel
theorem cert : Cert pk2_12_8_8_0 vx1 112250805343601132 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_12_8_8_0 112250805343601132 ≤ 115397378450139303 := by decide +kernel
end pk2_12_8_8_0_v

namespace pk2_13_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx58,
vx0,
vx0,
![0,145878305565,0,1688140894],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2355132335189,370566608360,37786592410,0],
![63161971163000,914267958444,97251760283,484408824],
vx0,
vx42,
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2100982432599,120120187074,22681078243,428172412]
  | some i => match i.val with
    | 1 => vx43
    | 3 => ![585363914966,51513296316,11046669346,249721296]
    | 4 => ![585363824751,51513296316,11046669346,249721296]
    | 5 => ![2458920941599,120120196095,22681078243,428172412]
    | 7 => vx7
    | 9 => vx7
    | 10 => vx7
    | 12 => ![2112098672599,120120187074,24859143293,494398724]
    | 13 => vx7
    | 15 => ![2934298960095,120120196095,22681078243,428172412]
    | 16 => ![4127813067599,177119938072,46787480938,247062983]
    | 17 => ![2215789611599,120120187074,22681078243,428172412]
    | 18 => vx7
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt0,rt0,rt1,rt2,rt394,rt2,rt273,rt6,rt0,(127434362,2098770),rt1,rt0,rt6,rt1,rt0,(180993739,1442159),rt0,rt1,(65729272,4197674),rt508,rt509,rt510,rt307,rt308] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt274,rt274,rt274,rt187,rt187,rt187,rt274,rt187,rt187,rt187,rt274,rt187,rt511,rt309,rt309,rt307,rt308],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt6,rt1,rt0,rt1,rt1,rt6,rt127,rt1,rt4,rt570,rt6,rt2,rt6,rt1,rt0,rt0,rt0,rt1,rt571,rt310,rt428,rt311,rt141,rt142] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt128,rt128,rt128,rt45,rt45,rt45,rt128,rt45,rt45,rt45,rt128,rt45,rt312,rt143,rt143,rt141,rt142],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt1,rt1,rt1,rt1,rt1,rt6,rt127,rt1,rt1,rt570,(324579782,731197),rt4,rt6,rt0,rt1,rt0,rt0,rt0,rt571,rt310,rt6,rt311,rt141,rt142] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt128,rt128,rt128,rt45,rt45,rt45,rt128,rt45,rt45,rt45,rt128,rt45,rt312,rt143,rt143,rt141,rt142],
quote90 12055 120119401129 3802197733 208083213 1231389 0 0 [rt0,rt1,rt0,rt1,rt1,rt6,rt0,rt22,rt0,rt0,rt155,rt0,rt1,rt2,rt2,rt1,rt364,rt0,rt6,rt156,(51482601,5400156),(274821707,906033),rt157,rt55,rt572] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt129,rt129,rt129,rt16,rt16,rt16,rt129,rt16,rt16,rt16,rt129,rt16,rt4,rt56,rt56,rt55,rt572],
quote90 12055 120119401129 4112741628 208083213 1231389 0 0 [rt6,rt0,rt1,rt1,rt0,rt88,rt1,rt22,rt1,rt0,rt155,rt2,rt1,rt2,rt1,rt0,rt364,rt0,rt0,rt156,rt228,rt365,rt157,rt55,rt97] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt38,rt4,rt4,rt16,rt16,rt16,rt4,rt16,rt16,rt16,rt38,rt16,rt229,rt56,rt56,rt55,rt97],
quote90 12055 120119401129 3756965054 208083213 1231389 0 0 [rt0,rt2,rt0,rt0,rt0,rt88,rt1,rt22,rt1,rt0,rt155,rt6,rt1,rt49,rt0,rt2,rt0,rt4,rt2,rt156,rt228,rt365,rt157,rt55,rt97] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt38,rt38,rt38,rt16,rt16,rt16,rt38,rt16,rt16,rt16,rt38,rt16,rt229,rt56,rt56,rt55,rt97],
quote90 12055 120119401129 4271407205 208083213 1231389 0 0 [rt2,rt0,rt0,rt2,rt4,rt1,rt1,rt22,rt1,rt6,rt155,rt6,rt0,rt6,rt1,rt1,rt4,rt2,rt0,rt156,rt228,rt365,rt157,rt55,rt97] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt38,rt38,rt38,rt16,rt16,rt16,rt38,rt16,rt16,rt16,rt38,rt16,rt229,rt56,rt56,rt55,rt97],
quote90 12055 120119401129 3544132756 228065464 1118548 0 0 [rt19,rt4,rt4,rt10,rt4,rt1,rt37,(170268052,1531584),rt0,rt37,rt2,rt2,rt4,rt2,rt19,rt1,rt2,rt10,rt4,(75792784,3624086),(47907114,5810233),rt1,rt0,rt573,rt574] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt19,rt19,rt4,rt188,rt188,rt188,rt10,rt188,rt188,rt188,rt4,rt188,(126098722,2124414),rt575,rt575,rt573,rt574],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt0,rt0,rt1,rt0,rt2,rt88,rt1,rt22,rt1,rt1,rt155,rt6,rt0,rt6,rt2,rt0,rt364,rt2,rt0,rt156,rt228,rt365,rt157,rt55,rt97] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt38,rt38,rt38,rt16,rt16,rt16,rt38,rt16,rt16,rt16,rt38,rt16,rt229,rt56,rt56,rt55,rt97],
quote90 12055 120119401129 3413699054 208083213 1231389 0 0 [rt2,rt1,rt1,rt1,rt0,rt6,rt0,rt22,rt0,rt1,rt155,rt6,rt0,rt0,(237707199,1064100),rt0,rt0,rt1,rt0,rt156,(56383406,4919046),(276738554,899298),rt157,rt55,rt576] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt129,rt129,rt129,rt16,rt16,rt16,rt129,rt16,rt16,rt16,rt129,rt16,(148409597,1781199),rt56,rt56,rt55,rt576],
quote90 0 177119145742 0 202924386 1260521 0 0 [rt4,rt0,rt0,rt0,rt0,rt6,rt1,(320462143,745665),rt6,rt1,rt1,rt6,rt1,rt6,rt4,rt0,rt1,rt0,rt2,(133498935,2000407),(68687674,4013534),(281551111,882388),(210382674,1218404),rt577,rt578] [rt171,rt171,rt171,rt171,rt171,rt171,rt171,rt171,rt366,rt366,rt366,rt189,rt189,rt189,rt366,rt189,rt189,rt189,rt366,rt189,(180796279,1443794),rt579,rt579,rt577,rt578],
quote90 12055 120119401129 4040594620 208083213 1231389 0 0 [rt1,rt1,rt0,rt0,rt1,rt1,rt2,rt22,rt0,rt0,rt155,rt2,rt0,rt1,rt0,rt2,rt364,rt0,rt1,rt156,(48976093,5683330),(273841339,909478),rt157,rt55,rt580] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt313,rt313,rt313,rt16,rt16,rt16,rt313,rt16,rt16,rt16,rt313,rt16,(128912435,2070391),rt56,rt56,rt55,rt580],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt0,rt0,rt2,rt2,rt1,rt6,rt6,rt22,rt49,rt1,rt155,rt1,rt1,rt1,rt2,rt10,rt2,rt2,rt0,rt156,rt228,rt365,rt157,rt55,rt97] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt38,rt38,rt38,rt16,rt16,rt16,rt38,rt16,rt16,rt16,rt38,rt16,rt229,rt56,rt56,rt55,rt97],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt10,rt10,rt2,rt10,rt2,rt6,rt1,rt22,rt0,rt6,rt155,rt2,rt2,rt1,rt2,rt1,rt0,rt0,rt1,rt156,rt228,rt6,rt157,rt55,rt97] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt38,rt38,rt38,rt16,rt16,rt16,rt38,rt16,rt16,rt16,rt38,rt16,rt229,rt56,rt56,rt55,rt97]]
private theorem success : checkAll pk2_13_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_0_0_0 lg mn ≤ 113673039868590103 := by decide +kernel
theorem cert : Cert pk2_13_0_0_0 vx1 113673039868590103 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_0_0_0 113673039868590103 ≤ 116668237281954730 := by decide +kernel
end pk2_13_0_0_0_v

namespace pk2_13_12_8_0_v
private def lg : Ledger := ⟨vx1,vx8,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,12056752479,5598054239,0],
vx0,
![0,81408496397,0,0],
![0,0,0,1641829722],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2724641329790,477503910081,116458003908,0],
![16907999857001,270653930373,0,858472308],
vx0,
![17072092740590,596863669028,0,4133],
![24192618601411,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx65
  | some i => match i.val with
    | 1 => vx35
    | 3 => ![585363810839,51513487353,11046669345,249721297]
    | 4 => ![585363810839,51513487353,11046669345,249721297]
    | 5 => ![1909628924210,110083855006,21087696749,462457480]
    | 7 => vx10
    | 9 => vx65
    | 10 => vx10
    | 12 => ![1608657269209,110083855006,22247152487,545284144]
    | 13 => vx10
    | 15 => ![2408055373210,110083864693,21087696757,462457480]
    | 16 => ![2900473757478,253387884295,49646663389,363294542]
    | 17 => ![1800332005209,110083855006,21087696757,462457480]
    | 18 => vx10
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt2,rt0,rt2,rt1,rt1,rt395,rt4,rt6,(127434290,2098771),rt0,rt1,rt2,rt1,rt1,rt4,(168767616,1548718),rt4,(65729235,4197677),rt357,rt358,rt419,rt217,rt218] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt404,rt404,rt404,rt323,rt323,rt323,rt404,rt323,rt323,rt323,rt404,rt323,rt2,rt317,rt317,rt217,rt218],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt1,rt1,rt0,rt6,rt275,rt6,rt209,rt1,rt6,rt752,rt1,rt4,rt0,(214454381,1195410),rt2,rt0,(162904956,1615668),rt1,rt753,rt162,rt163,rt219,rt94,rt95] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt45,rt45,rt45,rt12,rt45,rt45,rt45,rt12,rt45,rt618,rt145,rt145,rt94,rt95],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt49,rt1,rt0,rt0,rt2,rt275,rt1,rt209,rt0,rt1,rt752,rt1,rt1,rt0,(214454381,1195410),rt0,rt2,(162904956,1615668),rt2,rt753,rt162,rt163,rt219,rt94,rt95] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt45,rt45,rt45,rt12,rt45,rt45,rt45,rt12,rt45,rt618,rt145,rt145,rt94,rt95],
quote90 12055 110083071808 4253300247 193465038 1338867 0 0 [rt0,rt1,rt2,rt1,rt1,rt42,rt1,rt36,rt0,rt0,rt4,rt2,rt1,rt2,rt0,rt0,rt639,rt0,rt6,rt233,(47775981,5826974),(86863991,3141885),rt266,rt89,rt754] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt432,rt432,rt432,rt27,rt27,rt27,rt432,rt27,rt27,rt27,rt432,rt27,rt1,rt102,rt102,rt89,rt754],
quote90 12055 110083071808 4538875574 193465038 1338867 0 0 [rt1,rt2,rt0,rt2,rt0,rt42,rt1,rt36,rt2,rt0,rt324,rt0,rt0,rt0,rt0,rt2,rt639,rt4,(264215302,943301),rt233,rt325,rt326,rt266,rt89,rt148] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt27,rt27,rt27,rt5,rt27,rt27,rt27,rt5,rt27,rt0,rt102,rt102,rt89,rt148],
quote90 12055 110083071808 4211704398 193465038 1338867 0 0 [rt1,rt6,rt2,rt4,rt0,rt42,rt2,rt36,rt2,(303247124,806154),rt4,rt0,rt4,rt1,rt0,rt1,rt0,(186489355,1396642),rt4,rt233,rt325,rt326,rt266,rt89,rt148] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt27,rt27,rt27,rt5,rt27,rt27,rt27,rt5,rt27,rt4,rt102,rt102,rt89,rt148],
quote90 12055 110083071808 4684784010 193465038 1338867 0 0 [rt0,rt1,rt0,rt1,rt0,rt42,rt6,rt36,rt2,rt6,rt324,rt0,rt1,rt1,rt600,rt2,rt639,rt0,rt2,rt233,rt325,rt326,rt266,rt89,rt148] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt27,rt27,rt27,rt5,rt27,rt27,rt27,rt5,rt27,rt2,rt102,rt102,rt89,rt148],
quote90 12055 110083071808 4015984393 204102246 1253870 0 0 [rt10,rt10,rt10,rt2,rt4,rt0,rt2,rt400,rt2,rt10,rt10,rt0,rt4,rt2,rt10,rt2,rt2,rt4,rt10,(73276813,3754053),rt325,rt326,rt2,rt89,rt148] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt37,rt19,rt327,rt327,rt327,rt5,rt327,rt327,rt327,rt92,rt327,rt0,rt755,rt755,rt89,rt148],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt2,rt0,rt0,rt2,rt1,rt42,rt6,rt36,rt0,rt1,rt324,rt4,rt2,rt2,rt1,rt2,rt2,(186489355,1396642),rt2,rt233,rt325,rt326,rt266,rt89,rt148] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt27,rt27,rt27,rt5,rt27,rt27,rt27,rt5,rt27,rt2,rt102,rt102,rt89,rt148],
quote90 12055 110083071808 3896037913 193465038 1338867 0 0 [rt2,rt0,rt2,rt4,rt1,rt42,rt0,rt36,rt1,rt6,rt324,rt2,rt1,rt0,rt600,rt0,rt0,rt1,rt0,rt233,(52914398,5248548),(88873775,3071638),rt266,rt89,rt756] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt405,rt405,rt405,rt27,rt27,rt27,rt405,rt27,rt27,rt27,rt405,rt27,rt1,rt102,rt102,rt89,rt756],
quote90 0 253387103476 0 250671290 990891 0 0 [rt0,rt2,rt10,rt0,rt0,rt6,rt1,rt6,rt0,rt1,rt0,rt4,rt0,rt1,rt1,rt0,rt2,rt0,rt2,(145380788,1821480),(57990876,4777235),(90859333,3002868),(194453745,1330678),rt757,rt758] [rt234,rt234,rt234,rt234,rt234,rt234,rt234,rt234,rt234,rt2,rt0,rt328,rt328,rt328,rt2,rt328,rt328,rt328,rt234,rt328,(246867158,1012373),rt759,rt759,rt757,rt758],
quote90 12055 110083071808 4472529381 193465038 1338867 0 0 [rt2,rt0,rt0,rt1,rt0,rt42,rt6,rt36,rt0,rt1,rt324,rt2,rt0,rt1,rt1,rt2,rt639,rt0,rt0,rt233,(46649208,5973322),(86423278,3159859),rt266,rt89,rt760] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt406,rt406,rt406,rt27,rt27,rt27,rt406,rt27,rt27,rt27,rt406,rt27,(198585676,1296456),rt102,rt102,rt89,rt760],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt1,rt2,rt0,rt0,rt1,rt0,rt0,rt36,rt2,rt6,rt324,rt1,rt1,rt0,rt600,rt2,rt2,rt0,rt1,rt233,rt325,rt326,rt266,rt89,rt148] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt27,rt27,rt27,rt5,rt27,rt27,rt27,rt5,rt27,rt0,rt102,rt102,rt89,rt148],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt4,rt10,rt10,rt37,rt2,rt42,rt4,rt36,rt0,rt0,rt4,rt0,rt10,rt0,rt1,rt0,rt0,rt0,rt6,rt233,rt325,rt326,rt4,rt89,rt148] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt27,rt27,rt27,rt5,rt27,rt27,rt27,rt5,rt27,rt0,rt102,rt102,rt89,rt148]]
private theorem success : checkAll pk2_13_12_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_12_8_0 lg mn ≤ 100172035653887578 := by decide +kernel
theorem cert : Cert pk2_13_12_8_0 vx1 100172035653887578 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_12_8_0 100172035653887578 ≤ 103167233067252205 := by decide +kernel
end pk2_13_12_8_0_v

namespace pk2_13_13_0_0_v
private def lg : Ledger := ⟨vx1,vx8,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![118562779198,6669290916,3337462288,0],
vx0,
![0,133152771329,0,0],
![0,0,0,1874024548],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2726468742593,413834010806,43467304737,0],
![60873479347000,240271739122,85228164622,428225957],
vx42,
![0,644558946184,0,0],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1608657227209,110083855006,21087696722,462457892]
  | some i => match i.val with
    | 1 => ![635935335966,51513357326,12004901819,249721136]
    | 3 => vx44
    | 4 => vx44
    | 5 => ![1909628939209,110083864082,21087696885,462457892]
    | 7 => vx9
    | 9 => ![1608657227209,110083855006,21087696722,462457892]
    | 10 => vx9
    | 12 => ![1608657227209,110083855006,22247152706,462456684]
    | 13 => vx9
    | 15 => ![2408055373209,110083864082,21087696885,462457892]
    | 16 => ![3210435140209,166041182420,44197775092,392568034]
    | 17 => ![1800331943209,110083864082,21087696885,462457892]
    | 18 => vx9
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt2,rt0,rt0,rt1,rt601,rt0,rt395,rt2,rt1,rt676,rt1,rt0,rt4,rt0,rt0,rt2,rt2,rt0,rt677,rt452,rt635,rt636,rt396,rt397] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt251,rt251,rt251,rt134,rt134,rt134,rt251,rt134,rt134,rt134,rt251,rt134,rt453,rt398,rt398,rt396,rt397],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt6,rt49,rt1,rt6,rt275,rt6,rt209,rt1,rt623,rt454,rt1,rt0,rt0,rt455,rt0,rt622,rt0,rt4,rt456,rt252,rt429,rt399,rt210,rt211] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt123,rt123,rt123,rt29,rt29,rt29,rt123,rt29,rt29,rt29,rt123,rt29,rt360,rt212,rt212,rt210,rt211],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt1,rt2,rt0,rt1,rt275,rt1,rt209,rt2,rt623,rt454,rt1,rt2,rt0,rt455,rt0,rt2,(176649771,1478137),rt0,rt456,rt252,rt429,rt399,rt210,rt211] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt123,rt123,rt123,rt29,rt29,rt29,rt123,rt29,rt29,rt29,rt123,rt29,rt360,rt212,rt212,rt210,rt211],
quote90 12055 110083071808 4253300247 193465038 1338867 0 0 [rt2,rt0,rt0,rt0,rt2,rt1,rt1,rt36,rt1,rt0,rt247,rt0,rt0,rt0,rt4,rt0,rt0,rt0,rt1,rt230,(49017117,5678460),(264629595,941845),rt261,rt98,rt732] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt130,rt130,rt130,rt24,rt24,rt24,rt130,rt24,rt24,rt24,rt130,rt24,(156434177,1689561),rt99,rt99,rt98,rt732],
quote90 12055 110083071808 4538875574 193465038 1338867 0 0 [rt2,rt1,rt2,rt0,rt0,rt1,rt4,rt36,rt0,rt1,rt247,rt1,rt2,rt0,rt4,rt0,(176993870,1475287),rt0,rt0,rt230,rt314,rt476,rt261,rt98,rt144] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt50,rt50,rt50,rt24,rt24,rt24,rt50,rt24,rt24,rt24,rt50,rt24,rt380,rt99,rt99,rt98,rt144],
quote90 12055 110083071808 4211704398 193465038 1338867 0 0 [rt1,rt0,rt2,rt1,rt0,rt42,rt2,rt36,rt0,(277558580,896416),rt247,rt0,rt0,rt0,rt4,rt0,rt2,rt0,rt0,rt230,rt314,rt476,rt0,rt98,rt144] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt50,rt50,rt50,rt24,rt24,rt24,rt50,rt24,rt24,rt24,rt50,rt24,rt380,rt99,rt99,rt98,rt144],
quote90 12055 110083071808 4684784010 193465038 1338867 0 0 [rt1,rt4,rt1,rt1,rt2,rt42,rt4,rt36,rt2,rt6,rt247,rt1,rt1,rt2,rt0,rt0,rt0,rt0,rt0,rt230,rt314,rt6,rt261,rt98,rt144] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt50,rt50,rt50,rt24,rt24,rt24,rt50,rt24,rt24,rt24,rt50,rt24,rt380,rt99,rt99,rt98,rt144],
quote90 12055 110083071808 4015984393 204102246 1253870 0 0 [rt2,rt2,rt2,rt0,rt1,rt761,rt2,rt400,rt0,rt6,(130533718,2045060),rt2,rt2,rt1,(228434025,1116466),rt0,rt0,rt0,rt1,(67327887,4098171),rt314,rt476,(174722560,1494099),rt733,rt144] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt50,rt50,rt50,rt315,rt315,rt315,rt50,rt315,rt315,rt315,rt50,rt315,rt380,rt734,rt734,rt733,rt144],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt2,rt2,rt1,rt1,rt1,rt2,rt1,rt36,rt10,rt4,rt247,rt19,rt0,rt2,rt19,rt0,rt2,rt0,rt0,rt230,rt314,rt1,rt261,rt98,rt144] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt10,rt24,rt24,rt24,rt50,rt24,rt24,rt24,rt50,rt24,rt4,rt99,rt99,rt98,rt144],
quote90 12055 110083071808 3896037913 193465038 1338867 0 0 [rt4,rt1,rt2,rt1,rt0,rt1,rt0,rt36,rt2,rt6,rt247,rt1,rt0,rt0,rt637,rt2,rt0,rt0,rt2,rt230,(54155534,5127062),(266639379,934784),rt261,rt98,rt735] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt130,rt130,rt130,rt24,rt24,rt24,rt130,rt24,rt24,rt24,rt130,rt24,rt4,rt99,rt99,rt98,rt735],
quote90 0 166040392635 0 170456489 1529432 0 0 [rt1,rt1,rt2,rt2,rt0,rt1,rt0,rt1,rt6,rt0,rt2,rt2,rt2,rt0,rt0,rt0,rt4,rt1,rt0,(125092683,2143730),(62427490,4428741),(269874781,923415),(199581702,1288206),rt736,rt737] [rt381,rt381,rt381,rt381,rt1,rt1,rt381,rt0,rt1,rt4,rt0,rt316,rt316,rt316,rt0,rt316,rt316,rt316,rt2,rt316,(199232302,1291100),rt738,rt738,rt736,rt737],
quote90 12055 110083071808 4472529381 193465038 1338867 0 0 [rt1,rt0,rt1,rt1,rt4,rt42,rt0,rt36,rt0,rt6,rt247,rt2,rt1,rt2,rt1,rt1,rt4,rt1,rt0,rt230,(47890344,5812224),(264188881,943394),rt261,rt98,rt739] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt130,rt130,rt130,rt24,rt24,rt24,rt130,rt24,rt24,rt24,rt130,rt24,(152838172,1730626),rt99,rt99,rt98,rt739],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt1,rt0,rt4,rt2,(324426060,731737),rt42,rt6,rt36,rt0,rt1,rt247,rt2,rt2,rt0,rt637,rt2,rt2,rt2,rt0,rt230,rt314,rt476,rt261,rt98,rt144] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt50,rt50,rt50,rt24,rt24,rt24,rt50,rt24,rt24,rt24,rt50,rt24,rt380,rt99,rt99,rt98,rt144],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt19,rt4,rt10,rt92,rt2,rt42,rt2,rt36,rt0,rt0,rt10,rt1,rt2,rt0,rt0,rt2,rt0,rt0,rt1,rt230,rt314,rt1,rt4,rt98,rt144] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt50,rt50,rt50,rt24,rt24,rt24,rt50,rt24,rt24,rt24,rt50,rt24,rt380,rt99,rt99,rt98,rt144]]
private theorem success : checkAll pk2_13_13_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_13_0_0 lg mn ≤ 100624601626369445 := by decide +kernel
theorem cert : Cert pk2_13_13_0_0 vx1 100624601626369445 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_13_0_0 100624601626369445 ≤ 103523477191209688 := by decide +kernel
end pk2_13_13_0_0_v

namespace pk2_13_13_12_0_v
private def lg : Ledger := ⟨vx1,vx13,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![32096558840,4100793499,1886679773,0],
vx0,
![0,119440618206,0,0],
![0,0,0,2271037592],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3168467879911,731853613047,65652704684,178682370],
![16907999857001,0,56512753594,0],
![17140560037766,0,0,4133],
![0,583091733605,0,0],
![24124151304235,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx22
  | some i => match i.val with
    | 1 => ![635935335964,51513246026,12004901819,249721207]
    | 3 => ![585363813149,51513487354,11046669243,249721356]
    | 4 => ![585363813149,51513487354,11046669243,249721356]
    | 5 => ![1323144806247,96917869424,19167021195,511242020]
    | 7 => vx22
    | 9 => vx22
    | 10 => vx22
    | 12 => ![1084449304248,96917869424,19167021195,562503619]
    | 13 => vx22
    | 15 => ![1836142588247,96917872789,19222675278,511240894]
    | 16 => ![2223130164500,152700245494,41068157612,423413355]
    | 17 => ![1351720515247,96917869424,19167021195,511242020]
    | 18 => vx22
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt4,rt2,rt0,rt1,rt477,rt2,rt478,rt0,rt0,rt613,rt2,rt614,rt0,rt0,rt1,rt615,rt616,rt0,rt617,rt357,rt358,rt419,rt217,rt218] [rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt215,rt215,rt215,rt111,rt111,rt111,rt215,rt111,rt111,rt111,rt215,rt111,rt2,rt317,rt317,rt217,rt218],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt6,rt49,rt0,rt6,rt262,rt430,rt263,rt1,rt0,rt382,rt0,rt383,rt0,rt547,rt0,rt384,rt385,rt0,rt386,rt162,rt163,rt219,rt94,rt95] [rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt90,rt90,rt90,rt43,rt43,rt43,rt90,rt43,rt43,rt43,rt90,rt43,rt0,rt145,rt145,rt94,rt95],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt1,rt0,rt2,rt0,rt262,rt1,rt263,rt1,rt1,rt382,rt1,rt383,rt1,rt547,rt0,rt384,rt385,rt2,rt386,rt162,rt163,rt219,rt94,rt95] [rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt90,rt90,rt90,rt43,rt43,rt43,rt90,rt43,rt43,rt43,rt90,rt43,rt0,rt145,rt145,rt94,rt95],
quote90 12055 96917085979 4845071315 175844159 1484809 0 0 [rt0,rt1,rt1,rt1,rt4,rt401,rt1,rt41,rt4,rt0,rt276,rt4,rt740,rt0,rt512,rt4,rt373,rt2,rt2,rt231,(46636174,5975015),(86418180,3160067),rt248,rt100,rt741] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt213,rt213,rt213,rt25,rt25,rt25,rt213,rt25,rt25,rt25,rt213,rt25,rt0,rt101,rt101,rt100,rt741],
quote90 12055 96917085979 5097892054 145563658 1818727 0 0 [rt1,rt0,rt2,rt1,rt1,rt62,rt2,rt41,rt2,rt0,rt276,rt0,rt402,rt1,rt2,rt2,rt373,rt374,rt1,rt231,rt318,rt319,rt248,rt100,rt146] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt46,rt46,rt46,rt25,rt25,rt25,rt46,rt25,rt25,rt25,rt46,rt25,rt0,rt101,rt101,rt100,rt146],
quote90 12055 96917085979 4808246378 145563658 1818727 0 0 [rt4,rt1,rt0,rt0,rt0,rt62,rt1,rt41,rt0,rt4,rt276,rt0,rt402,rt0,rt2,rt0,rt373,rt374,rt2,rt231,rt318,rt319,rt248,rt100,rt146] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt46,rt46,rt46,rt25,rt25,rt25,rt46,rt25,rt25,rt25,rt46,rt25,rt4,rt101,rt101,rt100,rt146],
quote90 12055 96917085979 5227065254 145563658 1818727 0 0 [rt0,rt0,rt0,rt0,rt2,rt62,rt2,rt41,rt0,rt2,rt276,rt2,rt402,rt0,rt512,rt1,rt2,rt374,rt2,rt231,rt318,rt319,rt248,rt100,rt146] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt46,rt46,rt46,rt25,rt25,rt25,rt46,rt25,rt25,rt25,rt46,rt25,rt0,rt101,rt101,rt100,rt146],
quote90 12055 96917085979 4634974838 145563658 1818727 0 0 [rt2,rt2,rt19,rt10,rt4,rt2,rt19,rt41,rt1,rt4,rt37,rt0,rt4,rt0,rt37,rt4,rt19,rt19,rt2,rt231,rt318,rt319,rt248,rt100,rt146] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt46,rt46,rt46,rt25,rt25,rt25,rt46,rt25,rt25,rt25,rt46,rt25,rt4,rt101,rt101,rt100,rt146],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt10,rt0,rt0,rt4,rt0,rt62,rt0,rt41,rt2,rt2,rt276,rt2,rt402,rt1,rt0,rt1,rt4,rt374,rt0,rt231,rt318,rt319,rt248,rt100,rt146] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt46,rt46,rt46,rt25,rt25,rt25,rt46,rt25,rt25,rt25,rt46,rt25,(188054669,1383677),rt101,rt101,rt100,rt146],
quote90 12055 96917085979 4528785841 176354749 1480580 0 0 [rt2,rt0,rt1,rt2,rt1,rt749,rt0,rt581,rt2,rt1,(107700760,2512352),rt0,(201041417,1276117),rt0,(188476349,1380185),rt1,rt2,rt1,rt1,(55550888,4992490),(51924813,5352376),(88486720,3085044),(162259059,1623044),rt742,rt743] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt403,rt403,rt403,rt320,rt320,rt320,rt403,rt320,rt320,rt320,rt403,rt320,rt2,rt744,rt744,rt742,rt743],
quote90 0 152699463548 0 298406732 823162 0 0 [rt0,rt0,rt0,rt0,rt6,rt6,rt0,rt6,rt1,rt1,rt0,rt0,rt6,rt4,rt0,rt0,rt2,rt1,rt1,(113038999,2385071),(55914376,4960423),(90047154,3030998),(186999130,1392420),rt745,rt746] [rt264,rt264,rt264,rt264,rt264,rt264,rt264,rt264,rt1,rt2,rt0,rt321,rt321,rt321,rt0,rt321,rt321,rt321,rt1,rt321,rt0,rt747,rt747,rt745,rt746],
quote90 12055 96917085979 5039155560 175844159 1484809 0 0 [rt0,rt1,rt1,rt0,rt0,rt401,rt1,rt41,rt0,rt2,rt276,rt1,rt740,rt0,rt512,rt0,rt373,(160423949,1644000),rt1,rt231,(46930771,5936752),(86533405,3155367),rt248,rt100,rt748] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt213,rt213,rt213,rt25,rt25,rt25,rt213,rt25,rt25,rt25,rt213,rt25,(199784291,1286528),rt101,rt101,rt100,rt748],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt0,rt0,rt2,rt1,rt6,rt62,rt1,rt41,rt1,rt2,rt276,rt0,rt402,rt1,rt2,rt2,rt373,rt374,rt0,rt231,rt318,rt319,rt248,rt100,rt146] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt46,rt46,rt46,rt25,rt25,rt25,rt46,rt25,rt25,rt25,rt46,rt25,rt0,rt101,rt101,rt100,rt146],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt4,rt10,rt4,rt19,rt0,rt62,rt2,rt41,rt0,rt0,rt19,rt4,rt19,rt0,rt512,rt0,rt373,rt374,rt0,rt231,rt318,rt319,rt248,rt100,rt146] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt46,rt46,rt46,rt25,rt25,rt25,rt46,rt25,rt25,rt25,rt46,rt25,rt2,rt101,rt101,rt100,rt146]]
private theorem success : checkAll pk2_13_13_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_13_12_0 lg mn ≤ 88606811489360911 := by decide +kernel
theorem cert : Cert pk2_13_13_12_0 vx1 88606811489360911 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_13_12_0 88606811489360911 ≤ 91505687054201154 := by decide +kernel
end pk2_13_13_12_0_v

namespace pk2_13_13_5_0_v
private def lg : Ledger := ⟨vx1,vx13,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![117390019487,5126455427,2010386442,0],
![0,167855043855,0,0],
vx0,
![244367767577,0,0,2252021876],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2959196843688,634718248314,42596862971,0],
![60873479347000,0,89421762138,0],
vx0,
![0,387855505279,0,0],
![0,242931505483,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx48
  | some i => match i.val with
    | 1 => ![635935335965,51513357326,12004901819,249721207]
    | 3 => ![585363918965,51513318877,11046669198,249721362]
    | 4 => ![585363918965,51513318877,11046669198,249721362]
    | 5 => ![1323144806248,96917869424,19167021152,511241579]
    | 7 => vx66
    | 9 => vx48
    | 10 => vx66
    | 12 => vx48
    | 13 => vx66
    | 15 => ![1836142588248,96917869424,19222675373,511240894]
    | 16 => ![2416754507248,147577679224,37664390479,341605854]
    | 17 => ![1351720515248,96917869424,19167021152,511241579]
    | 18 => vx48
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt1,rt4,rt1,rt2,rt477,rt1,rt478,rt2,rt0,(98945781,2746778),rt0,(184698790,1411472),rt0,rt2,rt0,(140531697,1894502),rt2,(192013601,1350888),(51035162,5448500),rt452,rt635,rt636,rt396,rt397] [rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt640,rt640,rt640,rt513,rt513,rt513,rt640,rt513,rt513,rt513,rt640,rt513,rt453,rt398,rt398,rt396,rt397],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt49,rt6,rt1,rt0,rt1,rt262,rt430,rt263,rt2,rt0,(94056841,2892121),rt0,(175572768,1487057),rt0,(164599491,1596317),rt1,(133587985,1999066),rt2,rt0,(48513498,5738247),rt252,rt429,rt399,rt210,rt211] [rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt407,rt407,rt407,rt329,rt329,rt329,rt407,rt329,rt329,rt329,rt407,rt329,rt360,rt212,rt212,rt210,rt211],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt1,rt10,rt2,rt0,rt262,rt430,rt263,rt1,rt0,(94056841,2892121),rt1,rt4,rt2,rt2,rt1,(133587985,1999066),(149669931,1766807),rt2,(48513498,5738247),rt252,rt429,rt399,rt210,rt211] [rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt407,rt407,rt407,rt329,rt329,rt329,rt407,rt329,rt329,rt329,rt407,rt329,rt360,rt212,rt212,rt210,rt211],
quote90 12055 96917085979 4845071315 175844159 1484809 0 0 [rt2,rt0,rt0,rt2,rt0,rt401,rt1,rt41,rt0,rt0,rt480,rt1,rt762,rt0,rt2,rt1,(153459438,1723532),rt4,rt0,rt433,(47877310,5813813),(264183783,943412),rt481,rt235,(133437023,2001340)] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt73,rt73,rt73,rt330,rt330,rt330,rt73,rt330,rt330,rt330,rt73,rt330,rt2,rt236,rt236,rt235,(133437023,2001340)],
quote90 12055 96917085979 5097892054 145563658 1818727 0 0 [rt4,rt0,rt1,rt2,rt0,rt62,rt1,rt41,rt1,rt1,rt480,rt2,rt762,rt0,(189083960,1375153),rt0,(153459438,1723532),rt2,rt1,rt433,rt514,rt6,rt481,rt235,rt331] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt73,rt73,rt73,rt63,rt63,rt63,rt73,rt63,rt63,rt63,rt73,rt63,rt602,rt236,rt236,rt235,rt331],
quote90 12055 96917085979 4808246378 145563658 1818727 0 0 [rt1,rt0,rt0,rt2,rt2,rt62,rt1,rt41,rt1,rt1,rt480,rt0,rt0,rt2,rt0,rt1,rt2,rt641,rt1,rt433,rt514,rt763,rt481,rt235,rt331] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt73,rt73,rt73,rt63,rt63,rt63,rt73,rt63,rt63,rt63,rt73,rt63,rt602,rt236,rt236,rt235,rt331],
quote90 12055 96917085979 5227065254 145563658 1818727 0 0 [rt2,rt1,rt4,rt0,rt0,rt62,rt0,rt41,rt4,rt0,rt480,rt0,rt762,rt1,(189083960,1375153),rt2,(153459438,1723532),rt2,rt1,rt433,rt514,rt763,rt481,rt235,rt331] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt73,rt73,rt73,rt63,rt63,rt63,rt73,rt63,rt63,rt63,rt73,rt63,rt4,rt236,rt236,rt235,rt331],
quote90 12055 96917085979 4634974838 145563658 1818727 0 0 [rt1,rt2,rt0,rt1,rt0,rt62,rt1,rt41,rt0,rt2,rt480,rt1,rt0,rt0,rt0,rt0,rt2,rt641,rt4,rt433,rt514,rt763,rt481,rt235,rt331] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt73,rt73,rt73,rt63,rt63,rt63,rt73,rt63,rt63,rt63,rt73,rt63,rt602,rt236,rt236,rt235,rt331],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt2,rt2,rt1,rt0,rt0,rt62,rt2,rt41,rt37,rt4,rt480,rt10,rt762,rt10,rt0,rt1,rt19,rt641,rt1,rt433,rt514,rt1,rt481,rt235,rt331] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt73,rt19,rt63,rt63,rt63,rt73,rt63,rt63,rt63,rt73,rt63,rt602,rt236,rt236,rt235,rt331],
quote90 12055 96917085979 4528785841 176354749 1480580 0 0 [rt2,rt0,rt0,rt2,rt2,rt749,rt0,rt581,rt0,rt0,(108331916,2497303),rt2,rt0,rt0,(189580873,1371037),rt2,(153862730,1718926),rt2,rt2,(55876432,4963771),(53165949,5223925),rt6,(173557897,1503745),(122112629,2200947),(134481825,1985606)] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt642,rt642,rt642,rt515,rt515,rt515,rt642,rt515,rt515,rt515,rt642,rt515,rt2,(122112767,2200945),(122112767,2200945),(122112629,2200947),(134481825,1985606)],
quote90 0 147576894228 0 202924386 1260521 0 0 [rt0,rt2,rt0,rt0,rt0,rt6,rt0,rt0,rt0,rt1,rt0,rt1,rt2,rt2,rt2,rt1,rt1,rt10,rt1,(104407261,2590879),(59151637,4681943),(268593500,927917),(194443191,1330765),(136807223,1950588),(135664334,1967799)] [rt482,rt482,rt482,rt482,rt482,rt482,rt482,rt482,rt2,rt0,rt2,rt516,rt516,rt516,rt0,rt516,rt516,rt516,rt1,rt516,rt0,(136807361,1950586),(136807361,1950586),(136807223,1950588),(135664334,1967799)],
quote90 12055 96917085979 5039155560 175844159 1484809 0 0 [rt1,rt1,rt1,rt4,rt1,rt1,rt0,rt41,rt10,rt0,rt480,rt1,rt0,rt4,rt2,rt2,rt2,rt2,rt0,rt433,(48171907,5778799),(264299009,943007),rt481,rt235,(133495222,2000463)] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt73,rt73,rt73,rt330,rt330,rt330,rt73,rt330,rt330,rt330,rt73,rt330,rt2,rt236,rt236,rt235,(133495222,2000463)],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt0,rt0,rt4,rt1,rt6,rt62,rt1,rt41,rt0,rt4,rt480,rt1,rt2,rt0,rt0,rt1,rt2,rt641,rt1,rt433,rt514,rt763,rt481,rt235,rt331] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt73,rt73,rt73,rt63,rt63,rt63,rt73,rt63,rt63,rt63,rt73,rt63,rt602,rt236,rt236,rt235,rt331],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt10,rt19,rt37,rt19,rt0,rt62,rt1,rt41,rt2,rt0,rt19,rt0,rt4,rt0,rt0,rt1,rt2,rt641,rt1,rt433,rt514,rt1,rt0,rt235,rt331] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt73,rt73,rt73,rt63,rt63,rt63,rt73,rt63,rt63,rt63,rt73,rt63,rt602,rt236,rt236,rt235,rt331]]
private theorem success : checkAll pk2_13_13_5_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_13_5_0 lg mn ≤ 88895336876617283 := by decide +kernel
theorem cert : Cert pk2_13_13_5_0 vx1 88895336876617283 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_13_5_0 88895336876617283 ≤ 91729311567684126 := by decide +kernel
end pk2_13_13_5_0_v

namespace pk2_13_13_9_0_v
private def lg : Ledger := ⟨vx1,vx8,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,12056752479,5598054239,0],
![0,81408496397,0,0],
vx0,
![0,0,0,1641829722],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2724641329790,748157840453,61383455886,0],
![16907999857001,0,55074548023,858472308],
![17072092740590,361068772691,0,0],
![0,0,0,4133],
![24192618601411,235794896337,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx65
  | some i => match i.val with
    | 1 => ![635935335965,51513242147,12004901818,249721136]
    | 3 => ![585363810839,51513487354,11046669345,249721297]
    | 4 => ![585363808968,51513487354,11046669345,249721297]
    | 5 => ![1909628924210,110083855006,21087696757,462457480]
    | 7 => vx10
    | 9 => vx10
    | 10 => vx10
    | 12 => ![1608657269209,110083855006,22247152487,462457112]
    | 13 => vx10
    | 15 => ![2408055373210,110083864693,21087696757,462457480]
    | 16 => ![2900473757478,153485015390,49646663388,392568034]
    | 17 => ![1800332005209,110083855006,21087696757,462457480]
    | 18 => vx10
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt1,rt0,rt4,rt2,rt1,rt0,rt395,rt1,(283830942,874377),(127434290,2098771),rt0,rt2,rt0,rt1,rt6,rt0,rt2,rt2,(65729235,4197677),rt357,rt358,rt419,rt217,rt218] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt404,rt404,rt404,rt323,rt323,rt323,rt404,rt323,rt323,rt323,rt404,rt323,rt0,rt317,rt317,rt217,rt218],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt6,rt1,rt1,rt6,rt275,rt1,rt209,rt1,rt6,rt752,rt0,rt0,rt1,rt1,rt2,rt2,(162904956,1615668),rt0,rt753,rt162,rt163,rt219,rt94,rt95] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt45,rt45,rt45,rt12,rt45,rt45,rt45,rt12,rt45,rt2,rt145,rt145,rt94,rt95],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt1,rt0,rt0,rt0,rt1,rt1,rt209,rt2,rt6,rt752,rt4,rt2,rt1,rt1,rt0,rt0,rt4,rt2,rt753,rt162,rt163,rt219,rt94,rt95] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt45,rt45,rt45,rt12,rt45,rt45,rt45,rt12,rt45,rt2,rt145,rt145,rt94,rt95],
quote90 12055 110083071808 4253300247 193465038 1338867 0 0 [rt0,rt0,rt0,rt0,rt0,rt42,rt4,rt36,rt6,rt1,rt324,rt2,rt0,rt0,rt4,rt0,rt639,rt1,rt6,rt233,(47775981,5826974),(86863991,3141885),rt266,rt89,rt754] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt4,rt432,rt432,rt27,rt27,rt27,rt432,rt27,rt27,rt27,rt432,rt27,rt2,rt102,rt102,rt89,rt754],
quote90 12055 110083071808 4538875574 193465038 1338867 0 0 [rt1,rt0,rt2,rt4,rt1,rt42,rt2,rt36,rt0,rt2,rt324,rt1,rt0,rt2,rt0,rt6,rt0,rt2,rt0,rt233,rt325,rt326,rt266,rt89,rt148] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt27,rt27,rt27,rt5,rt27,rt27,rt27,rt5,rt27,rt0,rt102,rt102,rt89,rt148],
quote90 12055 110083071808 4211704398 193465038 1338867 0 0 [rt6,rt2,rt1,rt0,rt0,rt1,rt1,rt36,rt0,rt6,rt324,rt1,rt0,rt0,rt0,rt2,rt0,rt0,rt2,rt233,rt325,rt326,rt266,rt89,rt148] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt27,rt27,rt27,rt5,rt27,rt27,rt27,rt5,rt27,(190173725,1366127),rt102,rt102,rt89,rt148],
quote90 12055 110083071808 4684784010 193465038 1338867 0 0 [rt1,rt0,rt0,rt2,rt4,rt42,rt6,rt36,rt0,rt6,rt324,rt2,rt0,rt0,rt1,rt2,rt2,rt0,rt2,rt233,rt325,rt326,rt266,rt89,rt148] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt27,rt27,rt27,rt5,rt27,rt27,rt27,rt5,rt27,(190173725,1366127),rt102,rt102,rt89,rt148],
quote90 12055 110083071808 4015984393 204102246 1253870 0 0 [rt4,rt2,rt2,rt19,rt10,rt0,rt4,rt400,rt2,rt19,rt4,rt0,rt37,rt0,rt19,rt2,rt2,rt92,rt19,(73276813,3754053),rt325,rt326,rt4,rt89,rt148] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt327,rt327,rt327,rt5,rt327,rt327,rt327,rt5,rt327,rt2,rt755,rt755,rt89,rt148],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt0,rt4,rt1,rt1,rt1,rt42,rt6,rt36,rt2,rt1,rt324,rt1,rt1,rt0,rt600,rt1,rt2,rt2,rt0,rt233,rt325,rt326,rt266,rt89,rt148] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt27,rt27,rt27,rt5,rt27,rt27,rt27,rt5,rt27,rt2,rt102,rt102,rt89,rt148],
quote90 12055 110083071808 3896037913 193465038 1338867 0 0 [rt1,rt2,rt0,rt2,rt0,rt1,rt1,rt36,rt2,rt6,rt324,rt0,rt4,rt1,rt1,rt1,rt0,rt0,rt1,rt233,(52914398,5248548),(88873775,3071638),rt266,rt89,rt756] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt405,rt405,rt405,rt27,rt27,rt27,rt405,rt27,rt27,rt27,rt405,rt27,rt1,rt102,rt102,rt89,rt756],
quote90 0 153484231393 0 202924386 1260521 0 0 [rt2,rt0,rt19,rt0,rt2,rt6,rt2,(293414498,840703),rt2,rt0,rt0,rt0,rt2,rt2,rt0,rt4,rt2,rt1,rt2,(145380788,1821480),(57990876,4777235),(90859333,3002868),rt0,rt757,rt758] [rt234,rt234,rt234,rt234,rt234,rt234,rt234,rt234,rt0,rt4,rt0,rt328,rt328,rt328,rt2,rt328,rt328,rt328,rt0,rt328,(246867158,1012373),rt759,rt759,rt757,rt758],
quote90 12055 110083071808 4472529381 193465038 1338867 0 0 [rt2,rt0,rt2,rt1,rt0,rt42,rt6,rt36,rt0,rt1,rt324,rt0,rt2,rt0,rt600,rt2,rt0,rt0,rt0,rt233,(46649208,5973322),(86423278,3159859),rt266,rt89,rt760] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt406,rt406,rt406,rt27,rt27,rt27,rt406,rt27,rt27,rt27,rt406,rt27,(198585676,1296456),rt102,rt102,rt89,rt760],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt0,rt2,rt0,rt0,rt1,rt42,rt6,rt36,rt0,rt1,rt324,rt6,rt0,rt0,rt600,rt0,rt0,rt0,rt0,rt233,rt325,rt326,rt266,rt89,rt148] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt27,rt27,rt27,rt5,rt27,rt27,rt27,rt5,rt27,(190173725,1366127),rt102,rt102,rt89,rt148],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt10,rt19,rt37,rt10,rt0,rt42,rt2,rt36,rt0,rt0,rt10,rt0,rt92,rt0,rt1,rt0,rt2,rt2,rt1,rt233,rt325,rt326,rt2,rt89,rt148] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt27,rt27,rt27,rt5,rt27,rt27,rt27,rt5,rt27,rt4,rt102,rt102,rt89,rt148]]
private theorem success : checkAll pk2_13_13_9_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_13_9_0 lg mn ≤ 95589217374321948 := by decide +kernel
theorem cert : Cert pk2_13_13_9_0 vx1 95589217374321948 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_13_9_0 95589217374321948 ≤ 98423192065388791 := by decide +kernel
end pk2_13_13_9_0_v

namespace pk2_13_1_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx58,
![0,145878305565,0,0],
vx0,
![0,0,0,1688140894],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2355132335189,1284834566803,37786592410,484412152],
![63161971163000,0,97251760283,0],
vx0,
vx0,
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx67
  | some i => match i.val with
    | 1 => vx43
    | 3 => ![585363824751,51513256537,11046669346,249721296]
    | 4 => ![585363914966,51513256537,11046669346,249721296]
    | 5 => ![2458920941599,120120196095,22681078243,428171594]
    | 7 => vx68
    | 9 => vx68
    | 10 => vx67
    | 12 => ![2112098672599,120120187074,24859143293,545284144]
    | 13 => vx67
    | 15 => ![2934298960095,120120196095,22681078243,428171594]
    | 16 => ![4127813067599,177119938072,46787480938,299769539]
    | 17 => ![2215789611599,120120187074,22681078243,428171594]
    | 18 => vx68
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt1,rt1,rt1,rt0,rt1,rt4,rt273,rt6,rt2,(127434362,2098770),rt6,rt0,rt6,rt0,rt0,rt2,rt2,rt1,(65729272,4197674),rt508,rt509,rt510,rt307,rt308] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt274,rt274,rt274,rt187,rt187,rt187,rt274,rt187,rt187,rt187,rt274,rt187,rt511,rt309,rt309,rt307,rt308],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt49,rt1,rt0,rt6,rt249,rt1,rt127,rt6,rt4,rt570,rt6,rt2,rt6,rt2,rt0,rt0,rt0,rt0,rt571,rt310,rt6,rt311,rt141,rt142] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt128,rt128,rt128,rt45,rt45,rt45,rt128,rt45,rt45,rt45,rt128,rt45,rt312,rt143,rt143,rt141,rt142],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt0,rt2,rt0,rt1,rt1,rt6,rt127,rt6,rt2,rt570,rt6,rt2,rt6,rt2,rt2,rt2,rt0,rt4,rt571,rt310,rt428,rt311,rt141,rt142] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt128,rt128,rt128,rt45,rt45,rt45,rt128,rt45,rt45,rt45,rt128,rt45,rt312,rt143,rt143,rt141,rt142],
quote90 12055 120119401129 3802197733 208083213 1231389 0 0 [rt4,rt0,rt0,rt2,rt0,rt1,rt0,rt22,rt2,rt4,rt155,rt0,rt0,rt0,rt4,rt0,rt364,rt0,rt1,rt156,(51482601,5400156),(274821707,906033),rt157,rt55,rt572] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt129,rt129,rt129,rt16,rt16,rt16,rt129,rt16,rt16,rt16,rt129,rt16,(135509943,1970124),rt56,rt56,rt55,rt572],
quote90 12055 120119401129 4112741628 208083213 1231389 0 0 [rt1,rt2,rt4,rt1,rt4,rt6,rt4,rt22,rt0,rt1,rt155,rt2,rt0,rt4,rt1,rt1,rt364,rt1,rt1,rt156,rt228,rt365,rt157,rt55,rt97] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt38,rt38,rt38,rt16,rt16,rt16,rt38,rt16,rt16,rt16,rt38,rt16,rt229,rt56,rt56,rt55,rt97],
quote90 12055 120119401129 3756965054 208083213 1231389 0 0 [rt0,rt0,rt2,rt0,rt2,rt88,rt1,rt22,rt6,rt0,rt155,rt6,rt2,rt6,rt0,rt0,rt364,rt1,rt0,rt156,rt228,rt365,rt157,rt55,rt97] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt38,rt38,rt38,rt16,rt16,rt16,rt38,rt16,rt16,rt16,rt38,rt16,rt229,rt56,rt56,rt55,rt97],
quote90 12055 120119401129 4271407205 202924386 1260521 0 0 [rt4,rt1,rt6,rt0,rt2,rt2,rt0,rt22,rt1,rt6,rt155,rt49,rt0,rt49,rt1,rt1,rt0,rt6,rt2,rt156,rt228,rt6,rt157,rt55,rt97] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt38,rt38,rt38,rt16,rt16,rt16,rt38,rt16,rt16,rt16,rt38,rt16,rt229,rt56,rt56,rt55,rt97],
quote90 12055 120119401129 3544132756 228065464 1118548 0 0 [rt4,rt10,rt10,rt4,rt37,rt6,rt2,(170268052,1531584),rt0,rt10,rt2,rt0,rt4,rt2,rt10,rt0,rt10,rt10,rt10,(75792784,3624086),(47907114,5810233),rt6,rt4,rt573,rt574] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt4,rt37,rt10,rt188,rt188,rt188,rt19,rt188,rt188,rt188,rt4,rt188,(126098722,2124414),rt575,rt575,rt573,rt574],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt1,rt0,rt0,rt0,rt1,rt88,rt1,rt22,rt1,rt0,rt155,rt6,rt2,rt49,rt0,rt0,rt364,rt1,rt4,rt156,rt228,rt6,rt157,rt55,rt97] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt38,rt38,rt38,rt16,rt16,rt16,rt38,rt16,rt16,rt16,rt38,rt16,rt229,rt56,rt56,rt55,rt97],
quote90 12055 120119401129 3413699054 208083213 1231389 0 0 [rt2,rt4,rt0,rt0,rt2,rt6,rt1,rt22,rt0,rt6,rt155,rt1,rt4,rt2,(237707199,1064100),rt2,rt4,rt1,rt1,rt156,(56383406,4919046),rt6,rt157,rt55,rt576] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt129,rt129,rt129,rt16,rt16,rt16,rt129,rt16,rt16,rt16,rt129,rt16,(148409597,1781199),rt56,rt56,rt55,rt576],
quote90 0 177119145742 0 250671290 990891 0 0 [rt0,rt2,rt0,rt1,rt0,rt6,rt0,(320462143,745665),rt1,rt4,rt0,rt1,rt1,rt6,rt4,rt2,rt1,rt0,rt0,(133498935,2000407),(68687674,4013534),(281551111,882388),(210382674,1218404),rt577,rt578] [rt171,rt171,rt171,rt171,rt171,rt171,rt171,rt171,rt366,rt366,rt1,rt189,rt189,rt189,rt366,rt189,rt189,rt189,rt1,rt189,rt0,rt579,rt579,rt577,rt578],
quote90 12055 120119401129 4040594620 208083213 1231389 0 0 [rt2,rt4,rt2,rt2,rt0,rt6,rt1,rt22,rt0,rt2,rt155,rt0,rt1,rt0,rt1,rt0,rt2,rt4,rt0,rt156,(48976093,5683330),(273841339,909478),rt157,rt55,rt580] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt313,rt4,rt313,rt16,rt16,rt16,rt313,rt16,rt16,rt16,rt313,rt16,(128912435,2070391),rt56,rt56,rt55,rt580],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt6,rt2,rt0,rt0,rt6,rt1,rt6,rt22,rt6,rt2,rt155,rt1,rt1,rt6,rt1,rt0,rt364,rt0,rt1,rt156,rt228,rt365,rt157,rt55,rt97] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt38,rt38,rt38,rt16,rt16,rt16,rt38,rt16,rt16,rt16,rt38,rt16,rt229,rt56,rt56,rt55,rt97],
quote90 12055 120119401129 4366222676 202924386 1260521 0 0 [rt4,rt10,rt10,rt4,rt0,rt0,rt0,rt22,rt2,rt0,rt155,rt0,rt37,rt0,rt2,rt0,rt2,rt2,rt0,rt156,rt228,rt1,rt157,rt55,rt97] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt4,rt38,rt38,rt16,rt16,rt16,rt38,rt16,rt16,rt16,rt38,rt16,rt229,rt56,rt56,rt55,rt97]]
private theorem success : checkAll pk2_13_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_1_0_0 lg mn ≤ 111394736822376403 := by decide +kernel
theorem cert : Cert pk2_13_1_0_0 vx1 111394736822376403 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_1_0_0 111394736822376403 ≤ 114293612387216646 := by decide +kernel
end pk2_13_1_0_0_v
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

namespace pk2_13_4_4_0_v
private def lg : Ledger := ⟨vx1,vx13,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![180343853605,7469258375,3123058859,0],
vx59,
vx0,
![0,197878048164,0,2086834700],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2734783452027,1233139451818,40088979109,0],
vx60,
vx0,
vx0,
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx12
  | some i => match i.val with
    | 1 => ![635935335964,51513250421,12004901818,249721207]
    | 3 => ![585363914964,51513246534,11046669198,249721207]
    | 4 => ![585363808968,51513246534,11046669198,249721207]
    | 5 => vx61
    | 7 => vx3
    | 9 => vx3
    | 10 => vx12
    | 12 => vx3
    | 13 => vx12
    | 15 => vx62
    | 16 => ![2543544514247,140715501730,35435513385,341605854]
    | 17 => ![1351720515247,96917869424,19167020961,511241890]
    | 18 => vx3
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt2,rt2,rt0,rt477,rt0,rt478,rt4,rt1,(104622681,2585743),rt0,rt0,rt4,(183089712,1424799),rt0,(148594541,1779087),rt2,rt0,(53963247,5145884),rt508,rt509,rt510,rt307,rt308] [rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt277,rt277,rt277,rt190,rt190,rt190,rt277,rt190,rt190,rt190,rt277,rt190,rt511,rt309,rt309,rt307,rt308],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt6,rt6,rt2,rt6,rt262,rt1,rt263,rt0,rt1,rt582,rt0,rt2,rt2,(174534066,1495660),rt4,rt583,rt2,rt0,rt584,rt310,rt428,rt311,rt141,rt142] [rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt131,rt131,rt131,rt78,rt78,rt78,rt131,rt78,rt78,rt78,rt131,rt78,rt312,rt143,rt143,rt141,rt142],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt1,rt1,rt2,rt2,rt262,rt430,rt263,rt4,rt0,rt582,rt2,rt4,rt1,rt0,rt4,rt583,rt0,(193542711,1338224),rt584,rt310,rt6,rt311,rt141,rt142] [rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt131,rt131,rt131,rt78,rt78,rt78,rt131,rt78,rt78,rt78,rt131,rt78,rt312,rt143,rt143,rt141,rt142],
quote90 12055 96917085979 4845071315 175844159 1484809 0 0 [rt0,rt0,rt2,rt1,rt2,rt1,rt1,rt41,rt2,rt2,rt165,rt1,rt638,rt0,rt0,rt1,rt265,rt0,rt0,rt158,(49365802,5637067),(273993766,908942),rt159,rt57,rt585] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt26,rt26,rt26,rt79,rt79,rt79,rt26,rt79,rt79,rt79,rt26,rt79,(129938209,2054028),rt58,rt58,rt57,rt585],
quote90 12055 96917085979 5097892054 145563658 1818727 0 0 [rt0,rt1,rt0,rt2,rt0,rt62,rt0,rt41,rt2,rt2,rt165,rt0,rt1,rt0,rt0,rt1,rt265,rt2,rt1,rt158,rt191,rt322,rt159,rt57,rt80] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt26,rt26,rt26,rt21,rt21,rt21,rt26,rt21,rt21,rt21,rt26,rt21,rt192,rt58,rt58,rt57,rt80],
quote90 12055 96917085979 4808246378 145563658 1818727 0 0 [rt1,rt1,rt2,rt6,rt4,rt62,rt1,rt41,rt0,rt0,rt165,rt0,rt1,rt4,rt0,rt0,rt265,rt0,rt1,rt158,rt191,rt322,rt159,rt57,rt80] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt26,rt26,rt26,rt21,rt21,rt21,rt26,rt21,rt21,rt21,rt26,rt21,rt192,rt58,rt58,rt57,rt80],
quote90 12055 96917085979 5227065254 145563658 1818727 0 0 [rt2,rt0,rt4,rt1,rt1,rt62,rt6,rt41,rt2,rt1,rt165,rt0,rt0,rt0,rt2,rt2,rt2,rt1,rt1,rt158,rt191,rt322,rt159,rt57,rt80] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt26,rt26,rt26,rt21,rt21,rt21,rt26,rt21,rt21,rt21,rt26,rt21,rt192,rt58,rt58,rt57,rt80],
quote90 12055 96917085979 4634974838 145563658 1818727 0 0 [rt0,rt2,rt1,rt2,rt0,rt62,rt0,rt41,rt2,rt2,rt165,rt0,rt1,rt1,rt0,rt0,rt265,rt2,rt2,rt158,rt191,rt322,rt159,rt57,rt80] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt26,rt26,rt26,rt21,rt21,rt21,rt26,rt21,rt21,rt21,rt26,rt21,rt192,rt58,rt58,rt57,rt80],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt1,rt0,rt1,rt2,rt1,rt2,rt0,rt41,rt19,rt4,rt165,rt4,rt2,rt19,rt37,rt1,rt4,rt0,rt4,rt158,rt191,rt322,rt159,rt57,rt80] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt10,rt26,rt26,rt21,rt21,rt21,rt26,rt21,rt21,rt21,rt10,rt21,rt192,rt58,rt58,rt57,rt80],
quote90 12055 96917085979 4528785841 176354749 1480580 0 0 [rt2,rt0,rt2,rt0,rt2,rt749,rt1,rt581,rt0,rt0,(114008816,2361948),rt1,rt1,rt0,rt2,rt0,rt2,rt0,rt2,(58804517,4709386),(54654441,5078228),(276062306,901674),(183301373,1423046),rt586,rt587] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt278,rt278,rt278,rt193,rt193,rt193,rt278,rt193,rt193,rt193,rt278,rt193,(143858700,1844401),rt588,rt588,rt586,rt587],
quote90 0 140714714524 0 250671290 990891 0 0 [rt0,rt1,rt0,rt1,rt1,rt1,rt0,(242708944,1035855),rt2,rt0,rt0,rt1,rt2,rt1,rt2,rt2,rt1,rt4,rt1,(101469880,2673609),(61947245,4462550),(278914733,891651),(201662458,1270973),rt589,rt590] [rt172,rt172,rt172,rt172,rt172,rt172,rt172,rt172,rt2,rt0,rt2,rt194,rt194,rt194,rt0,rt194,rt194,rt194,rt1,rt194,(163054456,1613960),rt591,rt591,rt589,rt590],
quote90 12055 96917085979 5039155560 175844159 1484809 0 0 [rt2,rt1,rt0,rt4,rt2,rt401,rt1,rt41,rt0,rt0,rt165,rt1,rt2,rt2,rt0,rt0,rt2,rt0,rt2,rt158,(49660399,5602094),rt6,rt159,rt57,rt592] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt26,rt26,rt26,rt79,rt79,rt79,rt26,rt79,rt79,rt79,rt26,rt79,(130713632,2042351),rt58,rt58,rt57,rt592],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt2,rt0,rt1,rt2,rt6,rt62,rt6,rt41,rt4,rt2,rt165,rt4,rt2,rt2,rt0,rt2,rt265,rt1,rt1,rt158,rt191,rt6,rt159,rt57,rt80] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt26,rt26,rt26,rt21,rt21,rt21,rt26,rt21,rt21,rt21,rt26,rt21,rt192,rt58,rt58,rt57,rt80],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt19,rt4,rt19,rt2,rt1,rt62,rt0,rt41,rt0,rt0,rt19,rt0,rt2,rt2,rt0,rt2,rt2,rt0,rt0,rt158,rt191,rt6,rt159,rt57,rt80] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt26,rt26,rt26,rt21,rt21,rt21,rt26,rt21,rt21,rt21,rt26,rt21,rt192,rt58,rt58,rt57,rt80]]
private theorem success : checkAll pk2_13_4_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_4_4_0 lg mn ≤ 95390737082576516 := by decide +kernel
theorem cert : Cert pk2_13_4_4_0 vx1 95390737082576516 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_4_4_0 95390737082576516 ≤ 98385934495941143 := by decide +kernel
end pk2_13_4_4_0_v

namespace pk2_13_5_0_0_v
private def lg : Ledger := ⟨vx1,vx8,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![200264762277,188706009424,1465789527,0],
vx0,
![83136264637,0,0,0],
![0,0,0,2106201071],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2706014218878,1249780748932,41011682842,0],
![63161971163001,0,98158948629,30865586],
vx0,
vx0,
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx23
  | some i => match i.val with
    | 1 => ![635935335964,51513242147,12004901818,249721136]
    | 3 => ![585363914964,51513253584,11046669257,249721268]
    | 4 => ![585363914964,51513253584,11046669257,249721268]
    | 5 => ![1909628935207,110083855006,21087696842,462456948]
    | 7 => vx23
    | 9 => vx23
    | 10 => vx23
    | 12 => ![1608657227208,110083855006,22247152663,462456684]
    | 13 => vx23
    | 15 => ![2408055373208,110083855006,21087696842,462456948]
    | 16 => ![3364310879207,164194775848,41492755323,404964895]
    | 17 => ![1800331943208,110083855006,21087696842,462456948]
    | 18 => vx23
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt2,rt1,rt2,rt1,rt601,rt2,rt395,rt1,(236873389,1068809),(106351307,2544527),rt0,rt2,rt4,rt0,rt2,rt4,(200431283,1281170),rt1,(54854854,5058611),rt508,rt509,rt510,rt307,rt308] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt643,rt643,rt643,rt517,rt517,rt517,rt643,rt517,rt517,rt517,rt643,rt517,rt511,rt309,rt309,rt307,rt308],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt6,rt6,rt0,rt1,rt1,(259448410,960051),rt209,rt2,(225984385,1130300),(101462367,2673826),rt1,rt0,rt0,rt0,rt1,rt4,rt2,rt2,(52333190,5308252),rt310,rt428,rt311,rt141,rt142] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt408,rt408,rt408,rt332,rt332,rt332,rt408,rt332,rt332,rt332,rt408,rt332,rt312,rt143,rt143,rt141,rt142],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt2,rt4,rt0,rt0,rt1,rt1,rt209,rt0,(225984385,1130300),(101462367,2673826),rt1,(189396416,1372565),rt2,(177559161,1470605),rt1,(144105978,1840678),rt2,rt10,(52333190,5308252),rt310,rt428,rt311,rt141,rt142] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt408,rt408,rt408,rt332,rt332,rt332,rt408,rt332,rt332,rt332,rt408,rt332,rt312,rt143,rt143,rt141,rt142],
quote90 12055 110083071808 4253300247 193465038 1338867 0 0 [rt1,rt2,rt1,rt0,rt0,rt42,rt2,rt36,rt1,rt0,rt434,rt0,rt0,rt0,rt0,rt1,rt764,rt0,rt1,rt435,(50505609,5505717),(274439577,907376),rt436,rt237,(138617138,1923333)] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt74,rt74,rt74,rt199,rt199,rt199,rt74,rt199,rt199,rt199,rt74,rt199,(132938351,2008849),rt238,rt238,rt237,(138617138,1923333)],
quote90 12055 110083071808 4538875574 193465038 1338867 0 0 [rt0,rt2,rt2,rt2,rt1,rt42,rt1,rt36,rt2,rt4,rt434,rt1,rt0,rt0,rt0,rt0,rt764,rt0,rt2,rt435,rt518,rt765,rt436,rt237,rt333] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt74,rt74,rt74,rt64,rt64,rt64,rt74,rt64,rt64,rt64,rt74,rt64,rt519,rt238,rt238,rt237,rt333],
quote90 12055 110083071808 4211704398 170456489 1529432 0 0 [rt0,rt0,rt2,rt1,rt0,rt42,rt0,rt36,rt4,rt6,rt434,rt1,rt4,rt0,rt0,rt0,rt764,rt4,rt0,rt435,rt518,rt765,rt436,rt237,rt333] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt74,rt74,rt74,rt64,rt64,rt64,rt74,rt64,rt64,rt64,rt74,rt64,rt519,rt238,rt238,rt237,rt333],
quote90 12055 110083071808 4684784010 193465038 1338867 0 0 [rt1,rt0,rt2,rt0,rt0,rt42,rt1,rt36,rt1,rt1,rt434,rt0,rt2,rt0,rt766,rt2,rt764,rt1,rt0,rt435,rt518,rt765,rt436,rt237,rt333] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt74,rt74,rt74,rt64,rt64,rt64,rt74,rt64,rt64,rt64,rt74,rt64,rt519,rt238,rt238,rt237,rt333],
quote90 12055 110083071808 4015984393 204102246 1253870 0 0 [rt0,rt0,rt0,rt1,rt4,rt761,rt1,rt400,rt0,rt6,(120984367,2222610),rt1,rt0,rt1,rt0,rt4,(171832877,1518032),rt0,rt0,(62402433,4430505),rt518,rt765,(184466036,1413400),(129787439,2056298),rt333] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt644,rt644,rt644,rt64,rt64,rt64,rt644,rt64,rt64,rt64,rt644,rt64,rt519,(129787577,2056296),(129787577,2056296),(129787439,2056298),rt333],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt0,rt0,rt2,rt1,rt2,rt4,rt0,rt36,rt19,rt19,rt434,rt37,rt0,rt19,rt4,rt4,rt4,rt2,rt4,rt435,rt518,rt6,rt436,rt237,rt333] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt5,rt74,rt64,rt64,rt64,rt74,rt64,rt64,rt64,rt74,rt64,rt519,rt238,rt238,rt237,rt333],
quote90 12055 110083071808 3896037913 193465038 1338867 0 0 [rt4,rt0,rt0,rt2,rt1,rt42,rt2,rt36,rt1,rt6,rt434,rt2,rt0,rt0,rt766,rt0,rt2,rt0,rt2,rt435,(55644026,4984274),(276449361,900314),rt436,rt237,(139632263,1908047)] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt74,rt74,rt74,rt199,rt199,rt199,rt74,rt199,rt199,rt199,rt74,rt199,(146463437,1805177),rt238,rt238,rt237,(139632263,1908047)],
quote90 0 164193989755 0 250671290 990891 0 0 [rt1,rt1,rt0,rt1,rt0,rt6,rt1,(284196902,873091),rt0,rt6,rt4,rt4,rt0,rt4,rt6,rt0,rt0,rt2,rt4,(113048756,2384839),(65502329,4212272),(280305230,886765),(206261735,1241675),(145122581,1825369),(141579830,1878718)] [rt483,rt483,rt483,rt483,rt483,rt483,rt483,rt483,(226097526,1129661),rt1,(226097526,1129661),rt520,rt520,rt520,rt1,rt520,rt520,rt520,rt1,rt520,(172411972,1513236),(145122719,1825367),(145122719,1825367),(145122581,1825369),(141579830,1878718)],
quote90 12055 110083071808 4472529381 193465038 1338867 0 0 [rt1,rt1,rt0,rt0,rt0,rt42,rt6,rt36,rt2,rt4,rt434,rt0,rt4,rt1,rt2,rt2,rt2,rt0,rt0,rt435,(49378836,5635519),(273998863,908924),rt436,rt237,(138394537,1926685)] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt74,rt74,rt74,rt199,rt199,rt199,rt74,rt199,rt199,rt199,rt74,rt199,(129972515,2053511),rt238,rt238,rt237,(138394537,1926685)],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt1,rt0,rt2,rt0,rt1,rt1,rt6,rt36,rt0,rt6,rt434,rt2,rt0,rt2,rt766,rt4,rt4,rt1,rt2,rt435,rt518,rt6,rt436,rt237,rt333] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt74,rt74,rt74,rt64,rt64,rt64,rt74,rt64,rt64,rt64,rt74,rt64,rt519,rt238,rt238,rt237,rt333],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt4,rt4,rt4,rt4,rt0,rt42,rt0,rt36,rt1,rt0,rt434,rt1,rt10,rt2,rt766,rt0,rt2,rt1,rt0,rt435,rt518,rt6,rt436,rt237,rt333] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt74,rt74,rt74,rt64,rt64,rt64,rt74,rt64,rt64,rt64,rt74,rt64,rt519,rt238,rt238,rt237,rt333]]
private theorem success : checkAll pk2_13_5_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_5_0_0 lg mn ≤ 102983863204415204 := by decide +kernel
theorem cert : Cert pk2_13_5_0_0 vx1 102983863204415204 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_5_0_0 102983863204415204 ≤ 105882738769255447 := by decide +kernel
end pk2_13_5_0_0_v

namespace pk2_13_5_4_0_v
private def lg : Ledger := ⟨vx1,vx13,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![180343853605,205347306538,3123058859,0],
vx59,
vx0,
![0,0,0,2086834700],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2734783452027,611491700926,40088979109,0],
vx60,
vx0,
![0,621647750892,0,0],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx3
  | some i => match i.val with
    | 1 => ![635935335964,51513397500,12004901818,249721207]
    | 3 => ![585363914964,51513246535,11046669198,249721207]
    | 4 => ![585363914964,51513246535,11046669198,249721207]
    | 5 => vx61
    | 7 => vx3
    | 9 => vx3
    | 10 => vx12
    | 12 => vx3
    | 13 => ![1084449264248,96917869424,19167020954,511241890]
    | 15 => vx62
    | 16 => ![2543544507248,140715501730,35435513385,352393383]
    | 17 => ![1351720515247,96917869424,19167020973,511241890]
    | 18 => vx12
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt0,rt0,rt1,rt1,rt477,rt0,rt478,rt2,rt1,(104622681,2585743),rt2,(195295670,1323705),rt0,rt0,rt1,(148594541,1779087),rt0,rt0,(53963247,5145884),rt508,rt509,rt510,rt307,rt308] [rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt277,rt277,rt277,rt190,rt190,rt190,rt277,rt190,rt190,rt190,rt277,rt190,rt511,rt309,rt309,rt307,rt308],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt1,rt1,rt1,rt6,rt262,rt430,rt263,rt2,rt0,rt582,rt1,(186169648,1399290),rt2,rt0,rt0,rt583,(187959717,1384464),rt2,rt584,rt310,rt428,rt311,rt141,rt142] [rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt131,rt131,rt131,rt78,rt78,rt78,rt131,rt78,rt78,rt78,rt131,rt78,rt312,rt143,rt143,rt141,rt142],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt2,rt0,rt0,rt0,rt262,rt1,rt263,rt0,rt1,rt582,rt0,rt0,rt0,rt0,rt4,rt583,rt10,rt0,rt584,rt310,rt428,rt311,rt141,rt142] [rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt131,rt131,rt131,rt78,rt78,rt78,rt131,rt78,rt78,rt78,rt131,rt78,rt312,rt143,rt143,rt141,rt142],
quote90 12055 96917085979 4845071315 175844159 1484809 0 0 [rt0,rt2,rt2,rt0,rt1,rt1,rt0,rt41,rt0,rt2,rt165,rt1,rt638,rt2,rt4,rt2,rt265,rt4,rt1,rt158,(49365802,5637067),(273993766,908942),rt159,rt57,rt585] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt26,rt26,rt26,rt79,rt79,rt79,rt26,rt79,rt79,rt79,rt26,rt79,(129938209,2054028),rt58,rt58,rt57,rt585],
quote90 12055 96917085979 5097892054 145563658 1818727 0 0 [rt0,rt0,rt0,rt2,rt1,rt62,rt1,rt41,rt0,rt0,rt165,rt0,rt638,rt0,rt0,rt4,rt265,rt2,rt0,rt158,rt191,rt322,rt159,rt57,rt80] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt26,rt26,rt26,rt21,rt21,rt21,rt26,rt21,rt21,rt21,rt26,rt21,rt192,rt58,rt58,rt57,rt80],
quote90 12055 96917085979 4808246378 145563658 1818727 0 0 [rt2,rt1,rt4,rt1,rt1,rt62,rt1,rt41,rt2,rt2,rt165,rt1,rt638,rt1,rt2,rt4,rt265,rt0,rt0,rt158,rt191,rt322,rt159,rt57,rt80] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt26,rt26,rt26,rt21,rt21,rt21,rt26,rt21,rt21,rt21,rt26,rt21,rt192,rt58,rt58,rt57,rt80],
quote90 12055 96917085979 5227065254 145563658 1818727 0 0 [rt1,rt1,rt0,rt1,rt1,rt62,rt6,rt41,rt4,rt2,rt165,rt0,rt0,rt0,rt0,rt1,rt4,rt2,rt2,rt158,rt191,rt6,rt159,rt57,rt80] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt26,rt26,rt26,rt21,rt21,rt21,rt26,rt21,rt21,rt21,rt26,rt21,rt192,rt58,rt58,rt57,rt80],
quote90 12055 96917085979 4634974838 145563658 1818727 0 0 [rt0,rt2,rt2,rt1,rt1,rt62,rt1,rt41,rt0,rt0,rt165,rt2,rt2,rt0,(199018535,1292871),rt2,rt265,rt1,rt0,rt158,rt191,rt322,rt159,rt57,rt80] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt26,rt26,rt26,rt21,rt21,rt21,rt26,rt21,rt21,rt21,rt26,rt21,rt192,rt58,rt58,rt57,rt80],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt2,rt4,rt1,rt2,rt1,rt0,rt2,rt41,rt4,rt19,rt165,rt4,rt1,rt10,rt10,rt0,rt19,rt0,rt0,rt158,rt191,rt1,rt159,rt57,rt80] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt10,rt10,rt7,rt21,rt21,rt21,rt92,rt21,rt21,rt21,rt10,rt21,rt192,rt58,rt58,rt57,rt80],
quote90 12055 96917085979 4528785841 176354749 1480580 0 0 [rt4,rt0,rt0,rt0,rt1,rt1,rt2,rt581,rt4,rt1,(114008816,2361948),rt0,rt2,rt0,rt0,rt0,(161925574,1626852),rt0,rt2,(58804517,4709386),(54654441,5078228),(276062306,901674),(183301373,1423046),rt586,rt587] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt278,rt278,rt278,rt193,rt193,rt193,rt278,rt193,rt193,rt193,rt278,rt193,(143858700,1844401),rt588,rt588,rt586,rt587],
quote90 0 140714714524 0 250671290 990891 0 0 [rt0,rt0,rt2,rt2,rt0,rt6,rt0,(242708944,1035855),rt1,rt0,rt2,rt0,rt2,rt0,rt0,rt2,rt0,rt0,rt2,(101469880,2673609),(61947245,4462550),rt6,(201662458,1270973),rt589,rt590] [rt172,rt172,rt172,rt172,rt172,rt172,rt172,rt172,rt0,rt1,rt2,rt194,rt194,rt194,rt0,rt194,rt194,rt194,rt0,rt194,(163054456,1613960),rt591,rt591,rt589,rt590],
quote90 12055 96917085979 5039155560 175844159 1484809 0 0 [rt0,rt0,rt1,rt0,rt2,rt1,rt1,rt41,rt0,rt0,rt165,rt1,rt1,rt1,rt4,rt6,rt265,rt0,rt0,rt158,(49660399,5602094),(274108991,908537),rt159,rt57,rt592] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt26,rt26,rt26,rt79,rt79,rt79,rt26,rt79,rt79,rt79,rt26,rt79,(130713632,2042351),rt58,rt58,rt57,rt592],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt0,rt4,rt1,rt6,rt6,rt62,rt1,rt41,rt0,rt4,rt165,rt0,rt1,rt0,(199018535,1292871),rt2,rt2,rt2,rt1,rt158,rt191,rt322,rt159,rt57,rt80] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt26,rt26,rt26,rt21,rt21,rt21,rt26,rt21,rt21,rt21,rt26,rt21,rt192,rt58,rt58,rt57,rt80],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt4,rt19,rt37,rt4,rt2,rt62,rt1,rt41,rt2,rt0,rt165,rt10,rt19,rt4,rt0,rt1,rt265,rt0,rt2,rt158,rt191,rt1,rt159,rt57,rt80] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt26,rt26,rt26,rt21,rt21,rt21,rt26,rt21,rt21,rt21,rt26,rt21,rt192,rt58,rt58,rt57,rt80]]
private theorem success : checkAll pk2_13_5_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_5_4_0 lg mn ≤ 93428438397701000 := by decide +kernel
theorem cert : Cert pk2_13_5_4_0 vx1 93428438397701000 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_5_4_0 93428438397701000 ≤ 96327313962541243 := by decide +kernel
end pk2_13_5_4_0_v

namespace pk2_13_8_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,13651916129,6478757368,0],
vx0,
![0,101758299201,0,0],
![0,0,0,1475541057],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2390507821400,668222238305,46873825215,0],
![60873479347000,0,77024413118,862195836],
vx0,
![0,387855505279,0,3328],
![0,266998799443,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx69
  | some i => match i.val with
    | 1 => ![635935335967,51513357327,12004901820,249721137]
    | 3 => ![585363822991,51513318878,11046669361,249721459]
    | 4 => ![585363918967,51513318878,11046669361,249721459]
    | 5 => ![2458920941600,120120187074,22681078244,428172539]
    | 7 => vx11
    | 9 => vx11
    | 10 => vx69
    | 12 => ![2139620710600,120120187074,24425078262,457500735]
    | 13 => vx11
    | 15 => ![2934298980824,120120187847,22681078244,428172539]
    | 16 => ![3949668751028,171303804778,49919122599,392568034]
    | 17 => ![2215789572600,120120187074,22681078244,428172539]
    | 18 => vx11
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt1,rt2,rt0,rt0,rt394,rt0,rt273,rt6,rt1,(140376326,1896842),rt6,rt2,rt49,rt0,rt0,(199375080,1289918),rt2,rt0,(72404601,3801665),rt452,rt635,rt636,rt396,rt397] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt166,rt166,rt166,rt334,rt334,rt334,rt166,rt334,rt334,rt334,rt166,rt334,rt453,rt398,rt398,rt396,rt397],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt1,rt1,rt1,rt6,rt249,rt6,rt127,rt6,rt1,rt767,rt1,rt2,rt1,rt4,rt2,rt0,rt2,rt1,rt768,rt252,rt6,rt399,rt210,rt211] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt149,rt149,rt149,rt8,rt149,rt149,rt149,rt8,rt149,rt4,rt212,rt212,rt210,rt211],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt0,rt4,rt0,rt2,rt249,rt1,rt127,rt6,rt2,rt767,rt1,rt1,rt6,rt2,rt1,rt0,rt2,rt1,rt768,rt252,rt429,rt399,rt210,rt211] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt149,rt149,rt149,rt8,rt149,rt149,rt149,rt8,rt149,rt4,rt212,rt212,rt210,rt211],
quote90 12055 120119401129 3802197733 208083213 1231389 0 0 [rt2,rt0,rt0,rt0,rt0,rt1,rt0,rt22,rt0,rt4,rt2,rt1,rt2,rt1,rt2,rt0,rt0,rt2,rt6,rt239,(49994109,5562478),(265011725,940503),rt0,rt103,rt769] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt179,rt179,rt179,rt28,rt28,rt28,rt179,rt28,rt28,rt28,rt179,rt28,rt4,rt104,rt104,rt103,rt769],
quote90 12055 120119401129 4112741628 208083213 1231389 0 0 [rt0,rt1,rt0,rt6,rt0,rt6,rt1,rt22,rt0,rt1,rt2,rt2,rt0,rt0,rt6,rt1,rt770,rt2,rt0,rt239,rt375,rt437,rt280,rt103,rt173] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt28,rt28,rt28,rt3,rt28,rt28,rt28,rt3,rt28,rt409,rt104,rt104,rt103,rt173],
quote90 12055 120119401129 3756965054 208083213 1231389 0 0 [rt0,rt0,rt0,rt0,rt0,rt88,rt0,rt22,rt6,rt0,rt410,rt1,rt0,rt6,rt2,rt1,rt1,rt2,rt2,rt239,rt375,rt437,rt280,rt103,rt173] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt28,rt28,rt28,rt3,rt28,rt28,rt28,rt3,rt28,rt409,rt104,rt104,rt103,rt173],
quote90 12055 120119401129 4271407205 208083213 1231389 0 0 [rt4,rt6,rt0,rt0,rt1,rt4,rt0,rt22,rt6,rt6,rt410,rt6,rt2,rt6,rt6,rt0,rt0,rt2,rt0,rt239,rt375,rt6,rt280,rt103,rt173] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt28,rt28,rt28,rt3,rt28,rt28,rt28,rt3,rt28,rt2,rt104,rt104,rt103,rt173],
quote90 12055 120119401129 3544132756 224083216 1141036 0 0 [rt4,rt19,rt2,rt10,rt10,rt1,rt4,rt438,rt0,rt19,rt10,rt2,rt4,rt2,rt10,rt0,rt4,rt19,rt10,(81325837,3367755),(46702355,5966419),rt1,rt2,rt771,rt772] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt10,rt603,rt10,rt335,rt335,rt335,rt603,rt335,rt335,rt335,rt19,rt335,(149046801,1773923),rt773,rt773,rt771,rt772],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt1,rt1,rt0,rt0,rt1,rt88,rt6,rt22,rt6,rt2,rt410,rt6,rt2,rt1,rt0,rt4,rt1,rt1,rt1,rt239,rt375,rt437,rt280,rt103,rt173] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt28,rt28,rt28,rt3,rt28,rt28,rt28,rt3,rt28,rt409,rt104,rt104,rt103,rt173],
quote90 12055 120119401129 3413699054 170456489 1529432 0 0 [rt2,rt6,rt1,rt6,rt0,rt6,rt4,rt22,rt1,rt6,rt410,rt1,rt2,rt1,rt6,rt0,rt1,rt4,rt0,rt239,(54894914,5054690),(266928572,933767),rt280,rt103,rt774] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt411,rt411,rt411,rt28,rt28,rt28,rt411,rt28,rt28,rt28,rt411,rt28,(175192695,1490205),rt104,rt104,rt103,rt774],
quote90 0 171303023664 0 250671290 990891 0 0 [rt0,rt0,rt4,rt0,rt1,rt6,rt2,rt6,rt1,rt0,rt0,rt0,rt0,rt1,rt0,rt0,rt0,rt1,rt2,rt2,(65362644,4222106),(271022805,919381),rt1,rt775,rt776] [rt412,rt1,rt412,rt1,rt1,rt412,rt412,rt412,rt4,rt4,rt1,rt336,rt336,rt336,rt0,rt336,rt336,rt336,rt1,rt336,rt0,rt777,rt777,rt775,rt776],
quote90 12055 120119401129 4040594620 208083213 1231389 0 0 [rt0,rt0,rt0,rt2,rt1,rt88,rt1,rt22,rt6,rt0,rt410,rt6,rt0,rt6,rt4,rt0,rt2,rt0,rt4,rt239,(47487601,5864429),rt6,rt280,rt103,rt778] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt167,rt167,rt167,rt28,rt28,rt28,rt167,rt28,rt28,rt28,rt167,rt28,(151552851,1745304),rt104,rt104,rt103,rt778],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt0,rt1,rt1,rt2,rt1,rt1,rt6,rt22,rt6,rt2,rt410,rt49,rt0,rt1,rt1,rt0,rt0,rt2,rt2,rt239,rt375,rt437,rt280,rt103,rt173] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt28,rt28,rt28,rt3,rt28,rt28,rt28,rt3,rt28,rt409,rt104,rt104,rt103,rt173],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt2,rt10,rt19,rt19,rt1,rt1,rt0,rt22,rt0,rt2,rt521,rt1,rt2,rt2,rt0,rt1,rt1,rt1,rt1,rt239,rt375,rt1,rt2,rt103,rt173] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt28,rt28,rt28,rt3,rt28,rt28,rt28,rt3,rt28,rt2,rt104,rt104,rt103,rt173]]
private theorem success : checkAll pk2_13_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_8_0_0 lg mn ≤ 111271546543745228 := by decide +kernel
theorem cert : Cert pk2_13_8_0_0 vx1 111271546543745228 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_8_0_0 111271546543745228 ≤ 114266743957109855 := by decide +kernel
end pk2_13_8_0_0_v

namespace pk2_13_8_8_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,10613328139,5258220766,0],
vx0,
![0,71133794988,0,0],
vx63,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2270117629400,478926677293,55316118789,0],
![16907999857001,270653930373,59825782647,967754102],
![541352200867,0,0,0],
![16434594952769,607159027565,0,0],
![24288764188366,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx4
  | some i => match i.val with
    | 1 => ![635935335964,51513242366,12004901819,249721137]
    | 3 => vx45
    | 4 => vx45
    | 5 => vx46
    | 7 => vx4
    | 9 => vx4
    | 10 => vx4
    | 12 => ![2100982558883,120120187074,25034462904,545284144]
    | 13 => vx4
    | 15 => vx47
    | 16 => ![3460631021753,185662939652,58516041984,323131656]
    | 17 => vx64
    | 18 => vx4
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt1,rt2,rt0,rt0,rt394,rt0,rt273,rt1,rt0,(134149099,1990617),rt6,rt2,rt6,rt2,rt0,rt4,rt1,rt0,(69192663,3982102),rt357,rt358,rt419,rt217,rt218] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt166,rt166,rt166,rt195,rt195,rt195,rt166,rt195,rt195,rt195,rt166,rt195,rt567,rt317,rt317,rt217,rt218],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt1,rt6,rt0,rt1,rt1,rt6,rt127,rt6,rt4,rt4,rt6,rt2,rt6,rt0,rt4,rt750,rt0,rt0,rt593,rt162,rt163,rt219,rt94,rt95] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt81,rt81,rt81,rt8,rt81,rt81,rt81,rt8,rt81,rt0,rt145,rt145,rt94,rt95],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt1,rt0,rt1,rt1,rt249,rt1,rt127,rt6,rt2,rt751,rt6,rt2,rt1,rt0,rt2,rt750,rt0,rt4,rt593,rt162,rt163,rt219,rt94,rt95] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt81,rt81,rt81,rt8,rt81,rt81,rt81,rt8,rt81,rt0,rt145,rt145,rt94,rt95],
quote90 12055 120119401129 3802197733 208083213 1231389 0 0 [rt0,rt2,rt0,rt1,rt1,rt1,rt2,rt22,rt0,rt0,rt4,rt0,rt0,rt2,rt4,rt1,rt479,rt4,rt6,rt160,(48752973,5709818),(87246122,3128012),rt161,rt232,rt594] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt179,rt179,rt179,rt17,rt17,rt17,rt179,rt17,rt17,rt17,rt179,rt17,rt2,rt59,rt59,rt232,rt594],
quote90 12055 120119401129 4112741628 208083213 1231389 0 0 [rt2,rt1,rt0,rt0,rt2,rt6,rt2,rt22,rt1,rt0,rt177,rt2,rt2,rt1,rt0,rt0,rt479,rt1,rt1,rt160,rt196,rt197,rt161,rt82,rt83] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt17,rt17,rt17,rt3,rt17,rt17,rt17,rt3,rt17,rt2,rt59,rt59,rt82,rt83],
quote90 12055 120119401129 3756965054 208083213 1231389 0 0 [rt1,rt1,rt0,rt1,rt0,rt88,rt6,rt22,rt6,rt2,rt177,rt1,rt0,rt6,rt2,rt0,rt0,rt1,rt1,rt160,rt196,rt197,rt161,rt82,rt83] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt17,rt17,rt17,rt3,rt17,rt17,rt17,rt3,rt17,rt4,rt59,rt59,rt82,rt83],
quote90 12055 120119401129 4271407205 208083213 1231389 0 0 [rt1,rt6,rt1,rt1,rt2,rt6,rt4,rt22,rt6,rt1,rt177,rt6,rt0,rt6,rt1,rt4,rt0,rt0,rt1,rt160,rt196,rt197,rt161,rt82,rt83] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt17,rt17,rt17,rt3,rt17,rt17,rt17,rt3,rt17,rt431,rt59,rt59,rt82,rt83],
quote90 12055 120119401129 3544132756 229673898 1109465 0 0 [rt10,rt0,rt19,rt10,rt37,rt1,rt4,(171468869,1521047),rt0,rt19,rt19,rt1,rt4,rt0,rt10,rt0,rt19,rt19,rt10,(79717541,3437914),rt196,rt197,(164705007,1595112),rt82,rt83] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt10,rt37,rt3,rt198,rt198,rt198,rt19,rt198,rt198,rt198,rt10,rt198,rt0,rt595,rt595,rt82,rt83],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt0,rt1,rt0,rt2,rt1,rt88,rt6,rt22,rt0,rt1,rt177,rt1,rt1,rt6,rt1,rt1,rt0,rt0,rt1,rt160,rt196,rt197,rt161,rt82,rt83] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt17,rt17,rt17,rt3,rt17,rt17,rt17,rt3,rt17,rt431,rt59,rt59,rt82,rt83],
quote90 12055 120119401129 3413699054 208083213 1231389 0 0 [rt6,rt1,rt1,rt0,rt1,rt1,rt1,rt22,rt0,rt6,rt177,rt6,rt1,rt0,rt1,rt2,rt2,rt1,rt0,rt160,(53653778,5176175),(89162969,3061622),rt161,rt232,rt596] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt279,rt279,rt279,rt17,rt17,rt17,rt279,rt17,rt17,rt17,rt279,rt17,rt0,rt59,rt59,rt232,rt596],
quote90 0 185662157249 0 250671290 990891 0 0 [rt1,rt0,rt19,rt0,rt4,rt1,rt0,rt6,rt1,rt0,rt0,rt1,rt4,rt0,rt2,rt1,rt1,rt0,rt0,(167826961,1559460),(59079880,4687616),(91285275,2988115),(202622990,1263017),rt597,rt598] [rt147,rt147,rt147,rt147,rt147,rt147,rt147,rt147,rt147,rt0,rt0,rt2,rt2,rt2,rt147,rt2,rt2,rt2,rt2,rt2,rt1,(139233119,1914057),(142562550,1863920),rt597,rt598],
quote90 12055 120119401129 4040594620 208083213 1231389 0 0 [rt1,rt0,rt0,rt2,rt2,rt88,rt6,rt22,rt6,rt0,rt177,rt1,rt0,rt1,rt0,rt0,rt479,rt0,rt6,rt160,(46246465,6025631),(86265753,3166283),rt161,rt232,rt599] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt167,rt167,rt167,rt17,rt17,rt17,rt167,rt17,rt17,rt17,rt167,rt17,rt431,rt59,rt59,rt232,rt599],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt0,rt0,rt0,rt4,rt1,rt6,rt1,rt22,rt1,rt4,rt177,rt49,rt2,rt6,rt0,rt4,rt2,rt1,rt2,rt160,rt196,rt197,rt161,rt82,rt83] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt17,rt17,rt17,rt3,rt17,rt17,rt17,rt3,rt17,rt2,rt59,rt59,rt82,rt83],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt37,rt10,rt2,rt4,rt1,rt1,rt4,rt22,rt2,rt0,rt177,rt1,rt4,rt1,rt1,rt4,rt0,rt4,rt0,rt160,rt196,rt197,rt161,rt82,rt83] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt17,rt17,rt17,rt3,rt17,rt17,rt17,rt3,rt17,rt431,rt59,rt59,rt82,rt83]]
private theorem success : checkAll pk2_13_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_8_8_0 lg mn ≤ 108670321919338286 := by decide +kernel
theorem cert : Cert pk2_13_8_8_0 vx1 108670321919338286 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_8_8_0 108670321919338286 ≤ 111665519332702913 := by decide +kernel
end pk2_13_8_8_0_v

namespace pk2_13_9_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,115410215329,6478757368,0],
vx0,
vx0,
![0,0,0,1475541057],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2390507821400,1323076543027,44818311992,0],
![60873479347000,0,79079926341,862195836],
vx0,
vx42,
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx69
  | some i => match i.val with
    | 1 => ![635935335967,51513242366,12004901820,249721137]
    | 3 => ![585363918967,51513265497,11046669361,249721459]
    | 4 => ![585363918967,51513265497,11046669361,249721459]
    | 5 => ![2458920941600,120120187074,22681078244,428172539]
    | 7 => vx11
    | 9 => vx11
    | 10 => vx11
    | 12 => ![2139620710600,120120187074,24425078262,457500735]
    | 13 => vx11
    | 15 => ![2934298935600,120120187074,22681078244,428172539]
    | 16 => ![3949668751028,171303804778,49919122599,290592944]
    | 17 => ![2215789615600,120120187074,22681078244,428172539]
    | 18 => vx11
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt4,rt1,rt4,rt2,rt2,rt394,rt2,rt273,rt6,rt2,(140376326,1896842),rt6,rt4,rt6,rt4,rt4,(199375080,1289918),rt0,rt1,(72404601,3801665),rt452,rt635,rt636,rt396,rt397] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt166,rt166,rt166,rt334,rt334,rt334,rt166,rt334,rt334,rt334,rt166,rt334,rt453,rt398,rt398,rt396,rt397],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt6,rt6,rt0,rt6,rt249,rt0,rt127,rt6,rt0,rt767,rt6,rt0,rt6,rt0,rt2,(192431368,1347428),rt0,rt2,rt768,rt252,rt429,rt399,rt210,rt211] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt149,rt149,rt149,rt8,rt149,rt149,rt149,rt8,rt149,rt360,rt212,rt212,rt210,rt211],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt1,rt0,rt0,rt2,rt249,rt6,rt127,rt6,rt4,rt767,rt1,rt0,rt49,rt0,rt2,rt0,rt2,rt0,rt768,rt252,rt429,rt399,rt210,rt211] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt149,rt149,rt149,rt8,rt149,rt149,rt149,rt8,rt149,rt4,rt212,rt212,rt210,rt211],
quote90 12055 120119401129 3802197733 208083213 1231389 0 0 [rt6,rt0,rt1,rt0,rt1,rt1,rt2,rt22,rt1,rt0,rt4,rt0,rt2,rt1,rt2,rt6,rt770,rt2,rt6,rt239,(49994109,5562478),(265011725,940503),rt280,rt103,rt769] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt179,rt179,rt179,rt28,rt28,rt28,rt179,rt28,rt28,rt28,rt4,rt28,(159552171,1653955),rt104,rt104,rt103,rt769],
quote90 12055 120119401129 4112741628 208083213 1231389 0 0 [rt2,rt2,rt4,rt0,rt0,rt1,rt4,rt22,rt0,rt0,rt2,rt0,rt2,rt2,rt2,rt0,rt770,rt1,rt1,rt239,rt375,rt437,rt280,rt103,rt173] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt28,rt28,rt28,rt3,rt28,rt28,rt28,rt3,rt28,rt409,rt104,rt104,rt103,rt173],
quote90 12055 120119401129 3756965054 208083213 1231389 0 0 [rt0,rt2,rt1,rt1,rt0,rt88,rt6,rt22,rt1,rt0,rt2,rt6,rt0,rt6,rt1,rt4,rt1,rt1,rt1,rt239,rt375,rt437,rt280,rt103,rt173] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt28,rt28,rt28,rt3,rt28,rt28,rt28,rt3,rt28,rt409,rt104,rt104,rt103,rt173],
quote90 12055 120119401129 4271407205 208083213 1231389 0 0 [rt4,rt4,rt1,rt0,rt0,rt2,rt2,rt22,rt1,rt6,rt410,rt6,rt0,rt1,rt0,rt1,rt770,rt0,rt1,rt239,rt375,rt437,rt280,rt103,rt173] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt28,rt28,rt28,rt3,rt28,rt28,rt28,rt3,rt28,rt409,rt104,rt104,rt103,rt173],
quote90 12055 120119401129 3544132756 202924386 1260521 0 0 [rt4,rt92,rt4,rt19,rt92,rt2,rt37,rt438,rt6,rt10,rt10,rt4,rt4,rt0,rt19,rt1,rt10,rt19,rt4,(81325837,3367755),(46702355,5966419),rt6,rt2,rt771,rt772] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt603,rt603,rt603,rt335,rt335,rt335,rt10,rt335,rt335,rt335,rt603,rt335,(149046801,1773923),rt773,rt773,rt771,rt772],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt2,rt0,rt2,rt0,rt2,rt88,rt6,rt22,rt6,rt0,rt410,rt1,rt2,rt6,rt0,rt2,rt0,rt4,rt1,rt239,rt375,rt437,rt280,rt103,rt173] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt28,rt28,rt28,rt3,rt28,rt28,rt28,rt3,rt28,rt409,rt104,rt104,rt103,rt173],
quote90 12055 120119401129 3413699054 208083213 1231389 0 0 [rt2,rt2,rt2,rt2,rt0,rt6,rt2,rt22,rt2,rt1,rt410,rt1,rt4,rt1,rt6,rt0,rt1,rt1,rt2,rt239,(54894914,5054690),(266928572,933767),rt280,rt103,rt774] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt411,rt411,rt411,rt28,rt28,rt28,rt411,rt28,rt28,rt28,rt411,rt28,rt0,rt104,rt104,rt103,rt774],
quote90 0 171303023664 0 202924386 1260521 0 0 [rt0,rt0,rt10,rt2,rt0,rt1,rt0,rt1,rt1,rt0,rt1,rt0,rt2,rt0,rt2,rt2,rt0,rt2,rt0,(148415427,1781133),(65362644,4222106),(271022805,919381),(204185792,1253398),rt775,rt776] [rt1,rt1,rt412,rt412,rt412,rt412,rt1,rt412,rt1,rt1,rt0,rt336,rt336,rt336,rt0,rt336,rt336,rt336,rt1,rt336,rt1,rt777,rt777,rt775,rt776],
quote90 12055 120119401129 4040594620 208083213 1231389 0 0 [rt2,rt0,rt1,rt4,rt1,rt88,rt6,rt22,rt1,rt4,rt410,rt6,rt0,rt6,rt0,rt0,rt0,rt0,rt1,rt239,(47487601,5864429),(264031357,943947),rt280,rt103,rt778] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt167,rt167,rt167,rt28,rt28,rt28,rt167,rt28,rt28,rt28,rt167,rt28,(151552851,1745304),rt104,rt104,rt103,rt778],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt4,rt2,rt0,rt1,rt6,rt6,rt1,rt22,rt6,rt4,rt2,rt1,rt0,rt6,rt1,rt0,rt1,(243563924,1031027),rt1,rt239,rt375,rt437,rt280,rt103,rt173] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt28,rt28,rt28,rt3,rt28,rt28,rt28,rt3,rt28,rt409,rt104,rt104,rt103,rt173],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt4,rt4,rt4,rt37,rt0,rt6,rt2,rt22,rt1,rt0,rt521,rt0,rt4,rt1,rt0,rt1,rt4,rt0,rt2,rt239,rt375,rt6,rt2,rt103,rt173] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt28,rt28,rt28,rt3,rt28,rt28,rt28,rt3,rt28,rt409,rt104,rt104,rt103,rt173]]
private theorem success : checkAll pk2_13_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_9_0_0 lg mn ≤ 108993236347096138 := by decide +kernel
theorem cert : Cert pk2_13_9_0_0 vx1 108993236347096138 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_9_0_0 108993236347096138 ≤ 111892111911936381 := by decide +kernel
end pk2_13_9_0_0_v

namespace pk2_13_9_8_0_v
private def lg : Ledger := ⟨vx1,![1274378048632,64777183808,9030107129,236839137],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,81747123126,5258220766,0],
vx0,
vx0,
vx63,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2270117629400,749580607665,60129908253,967754102],
![16907999857001,0,55011993183,0],
![16975947153635,0,0,0],
![0,361068772691,0,0],
![24288764188366,246090254874,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2100982558884,120120187074,22681078119,428171491]
  | some i => match i.val with
    | 1 => vx43
    | 3 => ![585363808968,51513487355,11046669295,249721169]
    | 4 => ![585363808968,51513487355,11046669295,249721169]
    | 5 => vx46
    | 7 => vx36
    | 9 => vx36
    | 10 => vx36
    | 12 => ![2100982558884,120120187074,25034462904,562503619]
    | 13 => vx36
    | 15 => vx47
    | 16 => ![3460631021754,185662939653,58516041899,392568034]
    | 17 => vx64
    | 18 => vx36
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt4,rt1,rt0,rt1,rt2,rt394,rt0,rt273,rt6,rt0,(134149099,1990617),rt1,rt2,rt6,rt1,rt0,rt4,rt4,rt1,(69192663,3982102),rt357,rt358,rt419,rt217,rt218] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt166,rt166,rt166,rt195,rt195,rt195,rt166,rt195,rt195,rt195,rt166,rt195,rt567,rt317,rt317,rt217,rt218],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt6,rt1,rt0,rt6,rt249,(282771451,878100),rt127,rt6,rt0,rt751,rt6,rt0,rt1,rt1,rt0,rt0,rt1,rt0,rt593,rt162,rt163,rt219,rt94,rt95] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt81,rt81,rt81,rt8,rt81,rt81,rt81,rt8,rt81,rt618,rt145,rt145,rt94,rt95],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt2,rt0,rt2,rt1,rt1,rt6,rt127,rt49,rt2,rt751,rt1,rt0,rt1,rt1,rt2,rt0,rt1,rt0,rt593,rt162,rt163,rt219,rt94,rt95] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt81,rt81,rt81,rt8,rt81,rt81,rt81,rt8,rt81,rt0,rt145,rt145,rt94,rt95],
quote90 12055 120119401129 3802197733 208083213 1231389 0 0 [rt1,rt2,rt2,rt2,rt0,rt6,rt0,rt22,rt2,rt1,rt177,rt1,rt0,rt0,rt0,rt0,rt479,rt4,rt6,rt160,(48752973,5709818),(87246122,3128012),rt161,rt232,rt594] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt179,rt179,rt4,rt17,rt17,rt17,rt4,rt17,rt17,rt17,rt179,rt17,rt1,rt59,rt59,rt232,rt594],
quote90 12055 120119401129 4112741628 208083213 1231389 0 0 [rt2,rt2,rt0,rt2,rt2,rt6,rt1,rt22,rt0,rt2,rt177,rt2,rt2,rt1,rt1,rt2,rt0,rt2,rt1,rt160,rt196,rt197,rt161,rt82,rt83] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt17,rt17,rt17,rt3,rt17,rt17,rt17,rt3,rt17,rt4,rt59,rt59,rt82,rt83],
quote90 12055 120119401129 3756965054 208083213 1231389 0 0 [rt2,rt1,rt0,rt0,rt0,rt88,rt645,rt22,rt49,rt2,rt177,rt6,rt1,rt6,rt0,rt0,rt0,rt4,rt0,rt160,rt196,rt197,rt161,rt82,rt83] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt17,rt17,rt17,rt3,rt17,rt17,rt17,rt3,rt17,rt0,rt59,rt59,rt82,rt83],
quote90 12055 120119401129 4271407205 202924386 1260521 0 0 [rt4,rt0,rt2,rt1,rt4,rt1,rt1,rt22,rt49,rt1,rt177,rt1,rt0,rt49,(249457988,997743),rt1,rt2,rt4,rt0,rt160,rt196,rt197,rt161,rt82,rt83] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt17,rt17,rt17,rt3,rt17,rt17,rt17,rt3,rt17,rt0,rt59,rt59,rt82,rt83],
quote90 12055 120119401129 3544132756 229673898 1109465 0 0 [rt10,rt2,rt4,rt2,rt10,rt1,rt2,(171468869,1521047),rt0,rt2,rt37,rt2,rt10,rt0,rt4,rt0,rt10,rt2,rt37,(79717541,3437914),rt196,rt197,rt2,rt82,rt83] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt10,rt10,rt10,rt198,rt198,rt198,rt3,rt198,rt198,rt198,rt19,rt198,rt2,rt595,rt595,rt82,rt83],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt2,rt0,rt0,rt2,rt2,rt88,rt6,rt22,rt1,rt1,rt177,rt6,rt0,rt1,rt2,rt0,rt479,rt2,rt0,rt160,rt196,rt197,rt161,rt82,rt83] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt17,rt17,rt17,rt3,rt17,rt17,rt17,rt3,rt17,rt0,rt59,rt59,rt82,rt83],
quote90 12055 120119401129 3413699054 170456489 1529432 0 0 [rt2,rt0,rt2,rt4,rt1,rt1,rt1,rt22,rt2,rt6,rt177,rt1,rt0,rt0,(249457988,997743),rt0,rt0,rt0,rt2,rt160,(53653778,5176175),(89162969,3061622),rt161,rt232,rt596] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt279,rt279,rt279,rt17,rt17,rt17,rt279,rt17,rt17,rt17,rt279,rt17,rt2,rt59,rt59,rt232,rt596],
quote90 0 185662157249 0 202924386 1260521 0 0 [rt2,rt2,rt4,rt1,rt1,rt49,rt2,rt6,rt2,rt0,rt2,rt6,rt0,rt2,rt2,rt2,rt0,rt0,rt0,rt4,(59079880,4687616),(91285275,2988115),(202622990,1263017),rt597,rt598] [rt147,rt147,rt0,rt147,rt147,rt147,rt147,rt147,rt2,rt147,rt4,rt2,rt4,rt2,rt2,rt2,rt2,rt2,rt0,rt2,rt1,(139233119,1914057),(142562550,1863920),rt597,rt598],
quote90 12055 120119401129 4040594620 208083213 1231389 0 0 [rt4,rt0,rt0,rt0,rt0,rt88,rt6,rt22,rt1,rt0,rt177,rt6,rt1,rt1,rt1,rt10,rt0,rt0,rt0,rt160,(46246465,6025631),(86265753,3166283),rt161,rt232,rt599] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt167,rt167,rt167,rt17,rt17,rt17,rt167,rt17,rt17,rt17,rt167,rt17,rt2,rt59,rt59,rt232,rt599],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt0,rt4,rt1,rt0,rt1,rt6,rt6,rt22,rt6,rt2,rt4,rt6,rt1,rt1,rt0,rt1,rt2,rt1,rt1,rt160,rt196,rt197,rt161,rt82,rt83] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt17,rt17,rt17,rt3,rt17,rt17,rt17,rt3,rt17,rt0,rt59,rt59,rt82,rt83],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt2,rt10,rt2,rt19,rt0,rt6,rt4,rt22,rt1,rt2,rt521,rt0,rt10,rt0,rt1,rt1,rt0,rt0,rt2,rt160,rt196,rt197,rt161,rt82,rt83] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt17,rt17,rt17,rt3,rt17,rt17,rt17,rt3,rt17,rt431,rt59,rt59,rt82,rt83]]
private theorem success : checkAll pk2_13_9_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_9_8_0 lg mn ≤ 106392025201908643 := by decide +kernel
theorem cert : Cert pk2_13_9_8_0 vx1 106392025201908643 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_9_8_0 106392025201908643 ≤ 109290900766748886 := by decide +kernel
end pk2_13_9_8_0_v

namespace pk2_16_16_16_0_v
private def lg : Ledger := ⟨vx1,![2041572150103,78686179438,11466561500,181672945],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1379105109280,150154513461,11819123625,0],
vx0,
![0,0,3026878804,0],
![0,0,0,946043569],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1844675436650,222884872725,101489982455,0],
![24674403423000,252502669450,0,1687714241],
vx0,
![6864362115311,812944702721,0,6330],
![23285048027690,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx37
  | some i => match i.val with
    | 1 => ![635935335966,51513250886,12004901819,249721209]
    | 3 => ![585363813067,51513400549,11046669224,249721695]
    | 4 => ![585363813067,51513400549,11046669224,249721695]
    | 5 => ![3370576572069,133719825844,25025492826,385188054]
    | 7 => vx37
    | 9 => ![2920077238778,133719825844,26205347789,385189250]
    | 10 => vx37
    | 12 => ![3044274327070,135625334212,27459391023,374125170]
    | 13 => vx37
    | 15 => ![3823181845069,133719825844,25025492826,385188054]
    | 16 => ![5670828260070,282264399345,50899694453,247062983]
    | 17 => vx37
    | 18 => ![2920077238778,133719825844,25371485001,385189250]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt4,rt1,rt1,rt2,(269786864,923724),rt0,(160763393,1640123),rt1,rt1,rt2,rt4,rt0,rt1,rt2,rt1,rt0,rt2,rt4,(100835389,2692001),(60838018,4548620),(123289077,2178360),(158332258,1667886),(111400088,2424148),rt204] [rt71,rt71,rt71,rt71,rt71,rt71,rt71,rt71,rt393,rt393,rt393,rt298,rt298,rt298,rt393,rt298,rt298,rt298,rt393,rt298,(126805788,2110839),(111400300,2424143),(111400300,2424143),(111400088,2424148),rt204],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt1,rt49,rt1,rt6,(258772699,962425),rt0,rt723,rt2,rt0,rt2,rt2,rt2,rt1,rt1,rt1,rt2,rt4,rt2,rt724,rt725,rt726,(157247057,1680279),rt779,rt87] [rt71,rt71,rt71,rt71,rt71,rt71,rt71,rt71,rt208,rt208,rt208,rt139,rt139,rt139,rt208,rt139,rt139,rt139,rt208,rt139,rt729,rt780,rt780,rt779,rt87],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt0,rt2,rt1,rt0,rt6,(317087710,757522),rt723,rt1,rt0,rt0,rt0,rt0,rt1,rt1,rt2,rt1,rt0,rt2,rt724,rt725,rt726,(157247057,1680279),rt779,rt87] [rt71,rt71,rt71,rt71,rt71,rt71,rt71,rt71,rt208,rt208,rt208,rt139,rt139,rt139,rt208,rt139,rt139,rt139,rt208,rt139,rt729,rt780,rt780,rt779,rt87],
quote90 12055 133719044191 3190935090 229591604 1109930 0 0 [rt2,rt0,rt1,rt1,rt2,rt633,rt0,rt362,rt0,rt0,rt0,rt1,rt1,rt2,rt2,rt0,rt6,rt4,rt6,rt299,(67983060,4057391),(126083710,2124703),rt522,rt781,(125087923,2143822)] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt2,rt0,rt0,rt30,rt30,rt30,rt0,rt30,rt30,rt30,rt0,rt30,(141698330,1876934),rt337,rt337,rt781,(125087923,2143822)],
quote90 12055 133719044191 3535312433 229591604 1109930 0 0 [rt0,rt0,rt0,rt1,rt0,rt6,rt4,rt362,rt0,rt1,rt1,rt2,rt0,rt2,rt2,rt0,rt1,rt0,rt2,rt299,rt300,rt301,rt522,rt338,rt339] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt0,rt72,rt0,rt30,rt30,rt30,rt0,rt30,rt30,rt30,rt0,rt30,rt304,rt337,rt337,rt338,rt339],
quote90 12055 133719044191 3140774356 240415961 1048804 0 0 [rt0,rt1,rt4,rt0,rt0,(301210822,813309),rt1,(179488629,1454625),rt0,rt1,rt1,rt4,rt2,rt0,rt1,rt4,rt1,rt0,rt1,(108029822,2504506),rt300,rt301,(161428390,1632529),rt338,rt339] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt72,rt72,rt72,rt140,rt140,rt140,rt72,rt140,rt140,rt140,rt72,rt140,rt304,(113578694,2372203),(113578694,2372203),rt338,rt339],
quote90 12055 133719044191 3711264466 229591604 1109930 0 0 [rt4,rt1,rt2,rt0,rt2,rt2,rt0,rt362,rt6,rt0,rt2,rt0,rt2,rt1,rt6,rt0,rt0,rt0,rt0,rt299,rt300,rt301,rt522,rt338,rt339] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt72,rt72,rt72,rt30,rt30,rt30,rt72,rt30,rt30,rt30,rt72,rt30,rt304,rt337,rt337,rt338,rt339],
quote90 12055 135624550159 2815168041 251920946 986500 0 0 [rt1,rt2,rt0,rt1,rt0,(315625114,762661),rt0,(188077967,1383485),rt2,rt0,rt2,rt1,rt1,rt0,rt4,rt1,rt0,rt0,rt0,(111329936,2425821),(64619121,4274450),(124767976,2149965),(162848598,1616311),(112550445,2396720),(124423356,2156581)] [rt260,rt260,rt260,rt260,rt260,rt260,rt260,rt260,rt475,rt475,rt475,rt305,rt305,rt305,rt475,rt305,rt305,rt305,rt475,rt305,(134686810,1982519),(114577931,2348378),(114577931,2348378),(112550445,2396720),(124423356,2156581)],
quote90 12055 133719044191 3816409988 229591604 1109930 0 0 [rt0,rt2,rt2,rt0,rt0,rt1,rt2,rt362,rt92,rt37,rt2,rt10,rt1,rt10,rt4,rt0,rt10,rt1,rt0,rt299,rt300,rt301,rt522,rt338,rt339] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt72,rt72,rt72,rt30,rt30,rt30,rt0,rt30,rt30,rt30,rt0,rt30,rt304,rt337,rt337,rt338,rt339],
quote90 12055 133719044191 2760109868 202924386 1260521 0 0 [rt0,rt0,rt1,rt0,rt0,rt1,rt2,rt362,rt2,rt6,rt0,rt6,rt2,rt0,rt6,rt4,rt2,rt2,rt2,rt299,(72649095,3788319),(127908732,2089662),rt522,rt781,(126009726,2126123)] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt2,rt0,rt1,rt30,rt30,rt30,rt1,rt30,rt30,rt30,rt1,rt30,(151423831,1746778),rt337,rt337,rt781,(126009726,2126123)],
quote90 0 282263618526 0 327800896 719879 0 0 [rt0,rt4,rt10,rt1,rt2,rt1,rt1,rt6,rt1,rt0,rt1,rt1,rt0,rt2,rt2,rt2,rt1,rt2,rt1,(173014945,1508242),(91696997,2973855),(135358919,1972398),(189394808,1372578),(120369664,2234412),(129772753,2056519)] [rt363,rt363,rt363,rt363,rt363,rt363,rt363,rt363,rt6,rt6,rt1,rt306,rt306,rt306,rt1,rt306,rt306,rt306,rt1,rt306,(191125719,1358242),(133255464,2004074),(133255464,2004074),(120369664,2234412),(129772753,2056519)],
quote90 12055 133719044191 3455305080 229591604 1109930 0 0 [rt2,rt0,rt6,rt0,rt0,rt633,rt0,rt362,rt6,rt2,rt0,rt0,rt0,rt0,rt1,rt2,rt0,rt0,rt1,rt299,rt300,rt301,rt522,rt338,rt339] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt72,rt72,rt72,rt30,rt30,rt30,rt0,rt30,rt30,rt30,rt72,rt30,rt304,rt337,rt337,rt338,rt339],
quote90 12055 133719044191 3816409988 232765847 1092004 0 0 [rt0,rt0,rt0,rt4,rt1,rt1,rt1,(173777242,1501928),rt0,rt2,rt1,rt0,rt0,rt0,rt1,rt0,rt1,rt1,rt1,(105835447,2556827),rt300,rt301,(160484038,1643314),rt338,rt339] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt0,rt72,rt72,rt140,rt140,rt140,rt72,rt140,rt140,rt140,rt72,rt140,rt304,(112914261,2388045),(112914261,2388045),rt338,rt339],
quote90 12055 133719044191 3816409988 229591604 1109930 0 0 [rt4,rt19,rt10,rt4,rt0,rt633,rt1,rt362,rt2,rt0,rt2,rt2,rt4,rt0,rt1,rt0,rt1,rt1,rt0,rt299,rt300,rt301,rt522,rt338,rt339] [rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt20,rt2,rt72,rt0,rt30,rt30,rt30,rt72,rt30,rt30,rt30,rt0,rt30,rt304,rt337,rt337,rt338,rt339]]
private theorem success : checkAll pk2_16_16_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_16_16_16_0 lg mn ≤ 132589241583024153 := by decide +kernel
theorem cert : Cert pk2_16_16_16_0 vx1 132589241583024153 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_16_16_16_0 132589241583024153 ≤ 135735814689562324 := by decide +kernel
end pk2_16_16_16_0_v

namespace pk2_20_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx49,
vx0,
![0,166498832823,3606210349,0],
vx38,
vx0,
vx0,
vx0,
vx0,
![0,0,2859041281,0],
vx0,
vx0,
![0,0,113491529232,0],
vx24,
![24504346821001,295127750318,0,496219430],
vx0,
vx70,
vx71] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx25
  | some i => match i.val with
    | 1 => ![635935335965,51513320852,12004901481,249721137]
    | 3 => vx50
    | 4 => vx50
    | 5 => ![2458921017599,120120193797,22681077790,428171424]
    | 7 => ![2100982575518,120120193797,22681077851,428171424]
    | 9 => vx51
    | 10 => vx25
    | 12 => ![2139620769599,120120193797,24425078332,494398724]
    | 13 => vx51
    | 15 => ![2934299073599,120120193797,22681077790,428171424]
    | 16 => ![4335567273599,172806361734,43135316960,341605854]
    | 17 => ![2215789575744,120120193797,22681077790,428171424]
    | 18 => vx25
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt2,rt0,rt1,rt1,rt394,rt2,rt273,rt6,rt0,rt0,rt49,rt1,rt1,rt0,rt0,rt4,rt1,rt2,rt523,rt524,rt525,(177895724,1467818),rt604,rt413] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt114,rt114,rt114,rt65,rt65,rt65,rt114,rt65,rt65,rt65,rt114,rt65,rt526,rt240,rt240,rt604,rt413],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt1,rt1,rt2,rt6,rt1,rt6,rt127,rt1,rt2,rt0,rt6,rt0,rt49,rt0,rt1,rt0,rt2,rt1,rt340,rt341,rt342,rt605,rt376,rt214] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt47,rt47,rt47,rt31,rt31,rt31,rt47,rt31,rt31,rt31,rt47,rt31,rt343,rt240,rt240,rt376,rt214],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt0,rt0,rt0,rt4,rt2,rt1,rt1,rt127,rt6,rt0,rt1,rt49,rt1,rt49,rt4,rt0,rt0,rt1,rt0,rt340,rt341,rt342,rt605,rt376,rt214] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt47,rt47,rt47,rt31,rt31,rt31,rt47,rt31,rt31,rt31,rt47,rt31,rt343,rt240,rt240,rt376,rt214],
quote90 12055 120119401129 3802197733 208083213 1231389 0 0 [rt0,rt4,rt2,rt2,rt0,rt1,rt1,rt22,rt0,rt0,rt1,rt2,rt4,rt0,rt0,rt1,rt6,rt0,rt6,rt527,rt528,rt529,rt168,rt377,rt606] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt414,rt0,rt414,rt66,rt66,rt66,rt0,rt66,rt66,rt66,rt0,rt66,rt530,rt33,rt33,rt377,rt606],
quote90 12055 120119401129 4112741628 208083213 1231389 0 0 [rt2,rt2,rt0,rt0,rt4,rt1,rt2,rt22,rt0,rt1,rt0,rt0,rt0,rt2,rt1,rt0,rt49,rt1,rt2,rt93,rt84,rt85,rt168,rt33,rt105] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt18,rt9,rt9,rt9,rt18,rt9,rt9,rt9,rt18,rt9,rt86,rt33,rt33,rt33,rt105],
quote90 12055 120119401129 3756965054 208083213 1231389 0 0 [rt1,rt0,rt0,rt0,rt1,rt88,rt6,rt22,rt6,rt2,rt1,rt1,rt1,rt6,rt1,rt0,rt6,rt2,rt1,rt93,rt84,rt85,rt168,rt33,rt105] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt2,rt18,rt18,rt9,rt9,rt9,rt18,rt9,rt9,rt9,rt18,rt9,rt86,rt33,rt33,rt33,rt105],
quote90 12055 120119401129 4271407205 202924386 1260521 0 0 [rt2,rt0,rt0,rt1,rt2,rt0,rt0,rt22,rt1,rt6,rt1,rt1,rt2,rt6,rt1,rt1,rt0,rt2,rt0,rt93,rt84,rt85,rt168,rt33,rt105] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt18,rt9,rt9,rt9,rt18,rt9,rt9,rt9,rt18,rt9,rt86,rt33,rt33,rt33,rt105],
quote90 12055 120119401129 3544132756 224083216 1141036 0 0 [rt19,rt19,rt10,rt4,rt10,rt0,rt19,rt438,rt0,rt19,rt10,rt0,rt10,rt2,rt37,rt2,rt19,rt92,rt10,rt2,rt531,rt532,(181734988,1436019),rt607,rt608] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt19,rt19,rt4,rt67,rt67,rt67,rt2,rt67,rt67,rt67,rt10,rt67,rt533,rt33,rt33,rt607,rt608],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt1,rt1,rt1,rt0,rt2,rt88,rt645,rt22,rt6,rt0,rt2,rt1,rt0,rt6,rt0,rt4,rt1,rt0,rt0,rt93,rt84,rt85,rt168,rt33,rt105] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt18,rt9,rt9,rt9,rt18,rt9,rt9,rt9,rt18,rt9,rt86,rt33,rt33,rt33,rt105],
quote90 12055 120119401129 3413699054 208083213 1231389 0 0 [rt2,rt4,rt4,rt1,rt0,rt6,rt0,rt22,rt0,rt6,rt0,rt6,rt0,rt0,rt6,rt0,rt2,rt1,rt0,rt1,rt534,rt535,rt168,rt377,rt609] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt200,rt200,rt200,rt68,rt68,rt68,rt1,rt68,rt68,rt68,rt200,rt68,rt536,rt33,rt33,rt377,rt609],
quote90 0 172805572252 0 250671290 990891 0 0 [rt0,rt1,rt0,rt0,rt0,rt6,rt1,(295447325,833560),rt6,rt1,rt1,rt6,rt1,rt6,rt2,rt0,rt0,rt0,rt2,rt6,(85358671,3203278),(132194104,2020057),rt1,rt782,rt783] [rt267,rt267,rt267,rt267,rt267,rt267,rt267,rt267,rt2,rt6,(283676771,874919),rt344,rt344,rt344,rt6,rt344,rt344,rt344,rt1,rt344,(177914631,1467661),rt784,rt784,rt782,rt783],
quote90 12055 120119401129 4040594620 208083213 1231389 0 0 [rt0,rt0,rt0,rt1,rt0,rt0,rt0,rt22,rt0,rt4,rt0,rt1,rt2,rt2,rt0,rt0,rt1,rt0,rt0,rt537,rt538,rt539,rt168,rt610,rt611] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt132,rt2,rt132,rt69,rt69,rt69,rt4,rt69,rt69,rt69,rt132,rt69,rt540,rt33,rt33,rt610,rt611],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt0,rt0,rt0,rt1,rt6,rt1,rt1,rt22,rt1,rt0,rt1,rt6,rt0,rt1,rt0,rt2,rt4,rt0,rt2,rt93,rt84,rt85,rt168,rt33,rt105] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt18,rt9,rt9,rt9,rt18,rt9,rt9,rt9,rt18,rt9,rt86,rt33,rt33,rt33,rt105],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt92,rt92,rt92,rt19,rt0,rt1,rt0,rt22,rt2,rt0,rt4,rt0,rt10,rt2,rt4,rt0,rt0,rt2,rt4,rt2,rt84,rt85,rt0,rt33,rt105] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt4,rt3,rt9,rt9,rt9,rt10,rt9,rt9,rt9,rt10,rt9,rt86,rt33,rt33,rt33,rt105]]
private theorem success : checkAll pk2_20_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_0_0_0 lg mn ≤ 119514172104189809 := by decide +kernel
theorem cert : Cert pk2_20_0_0_0 vx1 119514172104189809 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_0_0_0 119514172104189809 ≤ 122660745210727980 := by decide +kernel
end pk2_20_0_0_0_v

namespace pk2_20_16_16_0_v
private def lg : Ledger := ⟨vx1,![1274378048633,64777183808,9030107130,236839137],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx49,
vx72,
vx0,
vx38,
vx0,
vx0,
vx0,
vx0,
![0,0,99911771196,0],
vx0,
vx0,
vx0,
vx24,
![24504346821001,251909195716,0,902954175],
![6528296095054,0,0,0],
![0,562762073018,0,6330],
![23837921351947,233634700002,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx26
  | some i => match i.val with
    | 1 => ![635935335965,51513242366,12004901819,249721137]
    | 3 => ![585363826943,51513425376,11046669186,249721877]
    | 4 => ![585363826943,51513425376,11046669176,249721877]
    | 5 => ![2458921017599,120120187074,22681078244,428171374]
    | 7 => vx26
    | 9 => vx26
    | 10 => vx26
    | 12 => ![2139620782485,120120187074,24425078508,457500735]
    | 13 => vx26
    | 15 => ![2934299073599,120120187074,22681078244,428171374]
    | 16 => ![4596082623144,158956206438,38555651570,392568034]
    | 17 => ![2215789575744,120120187074,22681078244,428171374]
    | 18 => vx26
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt0,rt0,rt0,rt2,rt1,rt1,rt273,rt6,rt1,rt0,rt1,rt2,rt1,rt2,rt1,rt0,rt0,rt0,rt523,rt524,rt525,(155194694,1703716),rt785,rt204] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt114,rt114,rt114,rt65,rt65,rt65,rt114,rt65,rt65,rt65,rt114,rt65,rt526,rt786,rt786,rt785,rt204],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt1,rt6,rt0,(308873439,786385),rt249,(282771451,878100),rt127,rt1,rt0,rt0,rt6,rt0,rt6,rt0,rt0,rt0,rt6,rt0,rt340,rt341,rt342,rt787,rt484,rt87] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt47,rt47,rt47,rt31,rt31,rt31,rt47,rt31,rt31,rt31,rt47,rt31,rt343,rt485,rt485,rt484,rt87],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt0,rt1,rt0,rt1,rt249,rt6,rt127,rt6,rt6,rt0,rt6,rt0,rt1,rt4,rt0,rt1,rt1,rt2,rt340,rt341,rt342,rt787,rt484,rt87] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt47,rt47,rt47,rt31,rt31,rt31,rt47,rt31,rt31,rt31,rt47,rt31,rt343,rt485,rt485,rt484,rt87],
quote90 12055 120119401129 3802197733 208083213 1231389 0 0 [rt2,rt0,rt1,rt0,rt0,rt6,rt0,rt22,rt0,rt1,(197812606,1302859),rt2,rt1,rt2,rt0,rt0,rt6,rt0,rt6,rt527,rt528,rt529,rt241,rt378,rt788] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt0,rt414,rt414,rt66,rt66,rt66,rt2,rt66,rt66,rt66,rt414,rt66,rt530,rt106,rt106,rt378,rt788],
quote90 12055 120119401129 4112741628 208083213 1231389 0 0 [rt4,rt1,rt2,rt4,rt4,rt6,rt0,rt22,rt0,rt2,rt0,rt4,rt2,rt0,rt1,rt2,rt6,rt1,rt2,rt93,rt84,rt85,rt241,rt174,rt175] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt2,rt9,rt9,rt9,rt18,rt9,rt9,rt9,rt2,rt9,rt86,rt106,rt106,rt174,rt175],
quote90 12055 120119401129 3756965054 208083213 1231389 0 0 [rt0,rt2,rt0,rt1,rt1,rt6,rt2,rt22,rt2,rt6,rt2,rt0,rt0,rt6,rt4,rt2,rt0,rt2,rt1,rt93,rt84,rt85,rt241,rt174,rt175] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt18,rt9,rt9,rt9,rt18,rt9,rt9,rt9,rt18,rt9,rt86,rt106,rt106,rt174,rt175],
quote90 12055 120119401129 4271407205 208083213 1231389 0 0 [rt0,rt0,rt2,rt2,rt0,rt88,rt645,rt22,rt49,rt0,rt0,rt1,rt0,rt6,rt0,rt4,rt1,rt2,rt0,rt93,rt84,rt85,rt241,rt174,rt175] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt2,rt18,rt18,rt9,rt9,rt9,rt18,rt9,rt9,rt9,rt18,rt9,rt86,rt106,rt106,rt174,rt175],
quote90 12055 120119401129 3544132756 202924386 1260521 0 0 [rt19,rt4,rt10,rt10,rt4,rt0,rt19,rt438,rt1,rt10,rt10,rt0,rt2,rt1,rt10,rt0,rt37,rt4,rt10,rt646,rt531,rt532,(159033958,1659873),rt789,rt790] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt4,rt4,rt4,rt67,rt67,rt67,rt10,rt67,rt67,rt67,rt10,rt67,rt533,rt791,rt791,rt789,rt790],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt0,rt1,rt1,rt1,rt1,rt88,rt6,rt22,rt1,rt1,rt2,rt6,rt1,rt6,rt1,rt0,rt2,rt0,rt0,rt93,rt84,rt85,rt241,rt174,rt175] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt18,rt9,rt9,rt9,rt18,rt9,rt9,rt9,rt18,rt9,rt86,rt106,rt106,rt174,rt175],
quote90 12055 120119401129 3413699054 208083213 1231389 0 0 [rt6,rt1,rt1,rt1,rt1,rt88,rt1,rt22,rt0,rt6,rt0,rt1,rt0,rt0,rt6,rt0,rt1,rt1,rt1,rt792,rt534,rt535,rt241,rt378,rt793] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt200,rt0,rt1,rt68,rt68,rt68,rt200,rt68,rt68,rt68,rt200,rt68,rt536,rt106,rt106,rt378,rt793],
quote90 0 158955418415 0 327800896 719879 0 0 [rt2,rt2,rt4,rt2,rt4,rt6,rt1,rt6,rt1,rt2,rt1,rt2,rt1,rt2,rt2,rt4,rt2,rt2,rt2,rt2,(88044396,3100364),(133244569,2004238),(175036872,1491496),(117808190,2283593),(129146375,2065952)] [rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt0,rt4,rt1,rt201,rt201,rt201,rt0,rt201,rt201,rt201,rt1,rt201,(183512538,1421297),(123153426,2180964),(123153426,2180964),(117808190,2283593),(129146375,2065952)],
quote90 12055 120119401129 4040594620 208083213 1231389 0 0 [rt2,rt0,rt0,rt1,rt1,rt88,rt1,rt22,rt1,rt4,rt0,rt1,rt0,rt6,rt4,rt0,rt1,rt0,rt2,rt537,rt538,rt539,rt241,rt378,rt794] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt132,rt132,rt132,rt69,rt69,rt69,rt132,rt69,rt69,rt69,rt132,rt69,rt540,rt106,rt106,rt378,rt794],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt0,rt2,rt0,rt0,rt6,rt6,rt1,rt22,rt6,rt0,rt2,rt0,rt2,rt1,rt1,rt4,rt2,rt0,rt2,rt93,rt84,rt85,rt241,rt174,rt175] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt18,rt9,rt9,rt9,rt18,rt9,rt9,rt9,rt18,rt9,rt86,rt106,rt106,rt174,rt175],
quote90 12055 120119401129 4366222676 202924386 1260521 0 0 [rt10,rt37,rt2,rt2,rt0,rt6,rt1,rt22,rt0,rt1,rt521,rt1,rt19,rt2,rt1,rt0,rt2,rt0,rt1,rt2,rt84,rt85,rt241,rt174,rt175] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt4,rt3,rt9,rt9,rt9,rt10,rt9,rt9,rt9,rt2,rt9,rt86,rt106,rt106,rt174,rt175]]
private theorem success : checkAll pk2_20_16_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_16_16_0 lg mn ≤ 116930993731520095 := by decide +kernel
theorem cert : Cert pk2_20_16_16_0 vx1 116930993731520095 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_16_16_0 116930993731520095 ≤ 120077566838058266 := by decide +kernel
end pk2_20_16_16_0_v

namespace pk2_20_20_0_0_v
private def lg : Ledger := ⟨vx1,vx8,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx73,
vx0,
![0,165116505421,0,0],
![0,0,97330210735,1846605013],
vx0,
vx0,
vx0,
vx0,
![0,0,0,694843802],
vx0,
vx0,
vx0,
![3304343439000,432929555888,0,0],
![23997922259001,0,0,0],
vx0,
![8468565287360,778242255548,3711932673,0],
![24732343923641,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx5
  | some i => match i.val with
    | 1 => vx35
    | 3 => ![585363815615,51513461115,11046669183,249721528]
    | 4 => ![585363815615,51513461115,11046669174,249721528]
    | 5 => ![1909629010959,110083855006,21087696843,462457125]
    | 7 => vx5
    | 9 => vx5
    | 10 => vx5
    | 12 => ![1608657345969,110083855006,22247152664,494398724]
    | 13 => vx5
    | 15 => ![2408055385950,110083855946,21087696843,462457125]
    | 16 => ![4328933140208,116982797182,24535419394,392568034]
    | 17 => ![1800332005209,110083855006,21087696843,462457125]
    | 18 => vx5
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt2,rt0,rt0,rt4,rt601,rt1,rt395,rt0,rt49,rt0,rt1,rt0,rt1,rt1,rt0,rt0,rt0,rt0,rt647,rt648,rt649,(158221146,1669155),rt391,rt293] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt180,rt180,rt180,rt115,rt115,rt115,rt180,rt115,rt115,rt115,rt180,rt115,rt650,rt795,rt795,rt391,rt293],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt1,rt6,rt0,rt1,rt275,(259448410,960051),rt209,rt0,rt6,rt2,rt2,rt1,rt1,rt1,rt0,rt4,rt0,rt1,rt415,rt416,rt417,rt796,rt207,rt137] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt70,rt70,rt70,rt48,rt48,rt48,rt70,rt48,rt48,rt48,rt70,rt48,rt418,rt486,rt486,rt207,rt137],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt0,rt1,rt2,rt1,rt1,rt6,rt209,rt0,rt6,rt1,rt2,rt0,rt0,rt6,rt1,rt0,rt4,rt4,rt415,rt416,rt417,rt796,rt207,rt137] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt70,rt70,rt70,rt48,rt48,rt48,rt70,rt48,rt48,rt48,rt70,rt48,rt418,rt486,rt486,rt207,rt137],
quote90 12055 110083071808 4253300247 193465038 1338867 0 0 [rt0,rt4,rt4,rt0,rt0,rt42,rt1,rt36,rt1,rt1,rt1,rt2,rt2,rt0,rt0,rt1,rt1,rt1,rt6,rt651,rt652,rt653,rt242,rt797,rt798] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt0,rt0,rt439,rt116,rt116,rt116,rt2,rt116,rt116,rt116,rt439,rt116,rt654,rt107,rt107,rt797,rt798],
quote90 12055 110083071808 4538875574 193465038 1338867 0 0 [rt1,rt0,rt4,rt2,rt1,rt1,rt1,rt36,rt0,rt2,rt1,rt0,rt0,rt1,rt4,rt1,rt1,rt4,rt2,rt133,rt117,rt118,rt242,rt150,rt151] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt2,rt4,rt0,rt13,rt13,rt13,rt2,rt13,rt13,rt13,rt0,rt13,rt119,rt107,rt107,rt150,rt151],
quote90 12055 110083071808 4211704398 193465038 1338867 0 0 [rt2,rt0,rt1,rt0,rt0,rt42,(297009767,828070),rt36,rt2,rt6,rt2,rt1,rt1,rt4,rt6,rt1,rt0,rt2,rt0,rt133,rt117,rt118,rt242,rt150,rt151] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt34,rt34,rt34,rt13,rt13,rt13,rt34,rt13,rt13,rt13,rt0,rt13,rt119,rt107,rt107,rt150,rt151],
quote90 12055 110083071808 4684784010 193465038 1338867 0 0 [rt2,rt1,rt0,rt0,rt0,rt2,rt0,rt36,rt1,rt6,rt1,rt0,rt1,rt4,rt1,rt2,rt1,rt0,rt1,rt133,rt117,rt118,rt242,rt150,rt151] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt34,rt34,rt34,rt13,rt13,rt13,rt34,rt13,rt13,rt13,rt34,rt13,rt119,rt107,rt107,rt150,rt151],
quote90 12055 110083071808 4015984393 204102246 1253870 0 0 [rt10,rt4,rt19,rt37,rt19,rt0,rt19,rt400,rt1,rt10,rt10,rt0,rt4,rt0,rt10,rt2,rt2,rt19,rt19,rt4,rt117,rt118,(161469255,1632063),rt150,rt151] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt2,rt4,rt19,rt13,rt13,rt13,rt10,rt13,rt13,rt13,rt19,rt13,rt119,rt799,rt799,rt150,rt151],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt2,rt1,rt6,rt1,rt0,rt42,rt0,rt36,rt2,rt6,rt0,rt1,rt1,rt0,rt0,rt2,rt1,rt2,rt0,rt133,rt117,rt118,rt242,rt150,rt151] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt34,rt34,rt34,rt13,rt13,rt13,rt34,rt13,rt13,rt13,rt34,rt13,rt119,rt107,rt107,rt150,rt151],
quote90 12055 110083071808 3896037913 193465038 1338867 0 0 [rt0,rt1,rt0,rt0,rt0,rt42,rt1,rt36,rt0,rt6,rt2,rt0,rt0,rt4,rt6,rt0,rt2,rt2,rt0,rt655,rt656,rt657,rt242,rt800,rt801] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt379,rt1,rt379,rt120,rt120,rt120,rt379,rt120,rt120,rt120,rt0,rt120,rt658,rt107,rt107,rt800,rt801],
quote90 7435 116982003063 137238573 202924386 1260521 0 0 [rt0,rt0,rt10,rt2,rt1,rt6,rt1,(168050766,1556904),rt0,rt0,rt0,rt2,rt2,rt2,rt1,rt0,rt0,rt0,rt1,rt2,(88540402,3083184),(131396537,2032067),(164060723,1602469),rt802,rt803] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt1,rt1,rt202,rt202,rt202,rt0,rt202,rt202,rt202,rt0,rt202,(184546372,1412734),rt804,rt804,rt802,rt803],
quote90 12055 110083071808 4472529381 193465038 1338867 0 0 [rt1,rt2,rt0,rt1,rt4,rt42,rt6,rt36,rt0,rt6,rt1,rt0,rt1,rt1,rt1,rt1,rt1,rt0,rt0,rt659,rt660,rt661,rt242,rt805,rt806] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt181,rt181,rt181,rt121,rt121,rt121,rt181,rt121,rt121,rt121,rt0,rt121,rt662,rt107,rt107,rt805,rt806],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt2,rt2,rt0,rt2,rt1,rt42,rt6,rt36,rt0,rt49,rt2,rt1,rt0,rt6,rt1,rt0,rt4,rt4,rt4,rt133,rt117,rt118,rt242,rt150,rt151] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt34,rt34,rt34,rt13,rt13,rt13,rt34,rt13,rt13,rt13,rt34,rt13,rt119,rt107,rt107,rt150,rt151],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt37,rt37,rt10,rt19,rt1,rt42,rt4,rt36,rt2,rt1,rt4,rt2,rt4,rt1,rt2,rt0,rt0,rt0,rt2,rt133,rt117,rt118,rt242,rt150,rt151] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt0,rt2,rt0,rt13,rt13,rt13,rt2,rt13,rt13,rt13,rt4,rt13,rt119,rt107,rt107,rt150,rt151]]
private theorem success : checkAll pk2_20_20_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_20_0_0 lg mn ≤ 108516783475440940 := by decide +kernel
theorem cert : Cert pk2_20_20_0_0 vx1 108516783475440940 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_20_0_0 108516783475440940 ≤ 111663356581979111 := by decide +kernel
end pk2_20_20_0_0_v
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

namespace pk2_20_20_16_0_v
private def lg : Ledger := ⟨vx1,vx8,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![955142664790,227314946920,23000052639,0],
vx0,
vx0,
![0,0,0,1846605013],
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,86387096111,0],
vx0,
![0,0,0,962479627],
vx74,
![23997922259001,250139620186,0,0],
![6396452386310,0,0,0],
![0,558746988654,6913385273,0],
![24615451164691,219495266894,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx6
  | some i => match i.val with
    | 1 => vx35
    | 3 => vx52
    | 4 => vx52
    | 5 => ![1909629010959,110083855006,21087697103,462456684]
    | 7 => vx6
    | 9 => vx6
    | 10 => vx6
    | 12 => ![1608657345969,110083855006,22247152440,462456684]
    | 13 => vx6
    | 15 => ![2408055385950,110083855006,21087697103,462456684]
    | 16 => ![4136422351208,183593916114,27919612915,392568034]
    | 17 => ![1800332005209,110083855006,21087697103,462456684]
    | 18 => vx6
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt0,rt2,rt1,rt2,rt601,rt0,rt395,rt1,rt49,rt4,rt0,rt1,rt0,rt6,rt0,rt2,rt1,rt1,rt647,rt648,rt649,(145828038,1814745),rt283,rt204] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt180,rt180,rt180,rt115,rt115,rt115,rt180,rt115,rt115,rt115,rt2,rt115,rt650,rt807,rt807,rt283,rt204],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt6,rt6,rt0,rt6,rt275,rt1,rt209,rt0,rt49,rt0,rt0,rt2,rt1,rt6,rt4,rt0,rt1,rt2,rt415,rt416,rt417,rt808,rt135,rt87] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt70,rt70,rt70,rt48,rt48,rt48,rt70,rt48,rt48,rt48,rt70,rt48,rt418,rt487,rt487,rt135,rt87],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt2,rt1,rt2,rt0,rt275,rt1,rt209,rt0,rt0,rt1,rt2,rt0,rt0,rt1,rt6,rt0,rt0,rt1,rt415,rt416,rt417,rt808,rt135,rt87] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt70,rt70,rt70,rt48,rt48,rt48,rt70,rt48,rt48,rt48,rt70,rt48,rt418,rt487,rt487,rt135,rt87],
quote90 12055 110083071808 4253300247 193465038 1338867 0 0 [rt1,rt2,rt1,rt0,rt2,rt0,rt0,rt36,rt1,rt1,rt0,rt0,rt0,rt1,rt1,rt1,rt6,rt0,rt6,rt651,rt652,rt653,rt243,rt809,rt810] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt0,rt0,rt4,rt116,rt116,rt116,rt439,rt116,rt116,rt116,rt439,rt116,rt654,rt108,rt108,rt809,rt810],
quote90 12055 110083071808 4538875574 193465038 1338867 0 0 [rt1,rt0,rt0,rt1,rt4,rt42,rt2,rt36,rt2,rt0,rt2,rt0,rt0,rt0,rt0,rt0,rt1,rt0,rt2,rt133,rt117,rt118,rt243,rt152,rt153] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt0,rt34,rt34,rt13,rt13,rt13,rt2,rt13,rt13,rt13,rt0,rt13,rt119,rt108,rt108,rt152,rt153],
quote90 12055 110083071808 4211704398 193465038 1338867 0 0 [rt0,rt0,rt1,rt2,rt0,rt42,rt2,rt36,rt0,rt1,rt2,rt2,rt2,rt2,rt1,rt0,rt1,rt1,rt0,rt133,rt117,rt118,rt243,rt152,rt153] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt34,rt34,rt34,rt13,rt13,rt13,rt2,rt13,rt13,rt13,rt0,rt13,rt119,rt108,rt108,rt152,rt153],
quote90 12055 110083071808 4684784010 193465038 1338867 0 0 [rt2,rt1,rt2,rt0,rt2,rt42,rt0,rt36,rt1,rt1,rt0,rt4,rt4,rt0,rt6,rt1,rt1,rt1,rt1,rt133,rt117,rt118,rt243,rt152,rt153] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt34,rt34,rt34,rt13,rt13,rt13,rt34,rt13,rt13,rt13,rt2,rt13,rt119,rt108,rt108,rt152,rt153],
quote90 12055 110083071808 4015984393 204102246 1253870 0 0 [rt1,rt1,rt0,rt0,rt1,rt761,rt0,rt400,rt1,rt6,rt0,rt0,rt2,rt0,rt49,rt2,rt0,rt1,rt0,rt133,rt117,rt118,(149076146,1773587),rt152,rt153] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt34,rt34,rt34,rt13,rt13,rt13,rt34,rt13,rt13,rt13,rt0,rt13,rt119,rt811,rt811,rt152,rt153],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt2,rt2,rt0,rt2,rt0,rt42,rt1,rt36,rt2,rt37,rt4,rt4,rt0,rt19,rt10,rt2,rt10,rt1,rt2,rt4,rt117,rt118,rt243,rt152,rt153] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt4,rt4,rt13,rt13,rt13,rt10,rt13,rt13,rt13,rt4,rt13,rt119,rt108,rt108,rt152,rt153],
quote90 12055 110083071808 3896037913 193465038 1338867 0 0 [rt0,rt0,rt0,rt2,rt0,rt42,rt1,rt36,rt0,rt1,rt1,rt2,rt4,rt1,rt1,rt0,rt4,rt2,rt0,rt655,rt656,rt657,rt243,rt812,rt813] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt379,rt1,rt1,rt120,rt120,rt120,rt379,rt120,rt120,rt120,rt1,rt120,rt658,rt108,rt108,rt812,rt813],
quote90 0 183593135295 0 250671290 990891 0 0 [rt2,rt0,rt10,rt2,rt0,rt1,rt2,(191230172,1357377),rt2,rt0,rt0,rt0,rt0,rt0,rt0,rt2,rt1,rt0,rt0,rt2,(86555756,3154456),(130620284,2043756),(155500224,1700227),rt814,rt815] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt1,rt4,rt1,rt345,rt345,rt345,rt0,rt345,rt345,rt345,rt1,rt345,(180409738,1446996),rt816,rt816,rt814,rt815],
quote90 12055 110083071808 4472529381 193465038 1338867 0 0 [rt0,rt1,rt1,rt0,rt2,rt42,rt0,rt36,rt0,rt49,rt4,rt1,rt6,rt0,rt1,rt2,rt0,rt2,rt2,rt659,rt660,rt661,rt243,rt817,rt818] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt181,rt181,rt181,rt121,rt121,rt121,rt181,rt121,rt121,rt121,rt181,rt121,rt662,rt108,rt108,rt817,rt818],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt4,rt0,rt0,rt2,rt6,rt42,rt6,rt36,rt1,rt0,rt1,rt4,rt2,rt0,rt1,rt2,rt0,rt2,rt1,rt133,rt117,rt118,rt243,rt152,rt153] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt34,rt34,rt34,rt13,rt13,rt13,rt34,rt13,rt13,rt13,rt0,rt13,rt119,rt108,rt108,rt152,rt153],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt10,rt4,rt10,rt10,rt2,rt42,rt0,rt36,rt4,rt2,rt4,rt0,rt4,rt0,rt2,rt1,rt2,rt2,rt4,rt133,rt117,rt118,rt243,rt152,rt153] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt34,rt34,rt2,rt13,rt13,rt13,rt0,rt13,rt13,rt13,rt0,rt13,rt119,rt108,rt108,rt152,rt153]]
private theorem success : checkAll pk2_20_20_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_20_16_0 lg mn ≤ 107283645459309542 := by decide +kernel
theorem cert : Cert pk2_20_20_16_0 vx1 107283645459309542 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_20_16_0 107283645459309542 ≤ 110430218565847713 := by decide +kernel
end pk2_20_20_16_0_v

namespace pk2_20_20_4_0_v
private def lg : Ledger := ⟨vx1,vx13,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1219068011228,56298764153,48332257604,0],
![0,203537750498,0,0],
vx0,
![0,0,0,2932747994],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3227673857522,431571233835,0,0],
![22948664819000,0,56788939274,0],
vx0,
![9806490071360,519431311559,20917079074,0],
![24732343923641,227647698312,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx14
  | some i => match i.val with
    | 1 => ![635935335966,51513246026,12004901819,249721207]
    | 3 => ![585363808968,51513481147,11046669198,249721207]
    | 4 => ![585363808968,51513481147,11046669198,249721207]
    | 5 => ![1323144806249,96917869424,19167020960,511241266]
    | 7 => vx14
    | 9 => vx14
    | 10 => vx14
    | 12 => vx14
    | 13 => vx14
    | 15 => ![1836467139249,97005635766,19213035710,509907201]
    | 16 => ![3187990302249,108191913946,24106641938,400800354]
    | 17 => ![1351720515249,96917869424,19167020960,511241266]
    | 18 => vx14
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt2,rt2,rt0,rt0,rt477,rt2,rt478,rt1,rt0,rt2,rt1,rt0,rt1,rt2,rt1,rt0,rt0,rt0,(127919392,2089458),(55944414,4957773),(114416423,2352229),(138736269,1921539),rt391,rt293] [rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt0,rt0,rt0,rt346,rt346,rt346,rt0,rt346,rt346,rt346,rt0,rt346,(116605960,2306676),(97612824,2785418),(97612824,2785418),rt391,rt293],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt1,rt6,rt0,rt1,rt262,rt430,rt263,rt0,rt2,rt0,rt1,rt0,rt0,rt4,rt0,rt1,rt0,rt1,rt819,rt820,rt821,(137651068,1937881),rt207,rt137] [rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,(199847725,1286003),(199847725,1286003),rt0,rt154,rt154,rt154,rt2,rt154,rt154,rt154,rt4,rt154,rt822,rt823,rt823,rt207,rt137],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt2,rt2,rt4,rt2,rt262,rt0,rt263,rt1,rt0,rt2,rt0,rt4,rt0,rt1,rt0,rt0,rt2,rt2,rt819,rt820,rt821,(137651068,1937881),rt207,rt137] [rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt2,rt0,rt2,rt154,rt154,rt154,rt0,rt154,rt154,rt154,rt2,rt154,rt822,rt823,rt823,rt207,rt137],
quote90 12055 96917085979 4845071315 175844159 1484809 0 0 [rt4,rt0,rt1,rt0,rt0,rt401,rt0,rt41,rt0,rt2,rt1,rt2,rt6,rt2,rt2,rt1,rt6,rt2,rt0,(147889038,1787144),(59483364,4655717),(115800609,2322138),rt440,(114688580,2345740),(128833778,2071901)] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt0,rt4,rt0,rt347,rt347,rt347,rt2,rt347,rt347,rt347,rt2,rt347,(123982260,2165051),rt244,rt244,(114688580,2345740),(128833778,2071901)],
quote90 12055 96917085979 5097892054 145563658 1818727 0 0 [rt1,rt1,rt1,rt4,rt0,rt62,rt0,rt41,rt4,rt0,rt0,rt2,rt1,rt2,rt4,rt1,rt49,rt0,rt2,rt367,rt348,rt349,rt440,rt350,rt351] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt0,rt0,rt2,rt32,rt32,rt32,rt0,rt32,rt32,rt32,rt2,rt32,rt352,rt244,rt244,rt350,rt351],
quote90 12055 96917085979 4808246378 145563658 1818727 0 0 [rt0,rt2,rt2,rt1,rt0,rt62,rt2,rt41,rt2,rt1,rt4,rt4,rt1,rt1,rt0,rt1,rt6,rt0,rt0,rt367,rt348,rt349,rt440,rt350,rt351] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt0,rt0,rt4,rt32,rt32,rt32,rt0,rt32,rt32,rt32,rt2,rt32,rt352,rt244,rt244,rt350,rt351],
quote90 12055 96917085979 5227065254 145563658 1818727 0 0 [rt1,rt0,rt2,rt2,rt0,rt62,rt6,rt41,rt4,rt0,rt0,rt1,rt0,rt6,rt1,rt0,rt0,rt0,rt2,rt367,rt348,rt349,rt440,rt350,rt351] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt1,rt4,rt0,rt32,rt32,rt32,rt0,rt32,rt32,rt32,rt1,rt32,rt352,rt244,rt244,rt350,rt351],
quote90 12055 96917085979 4634974838 145563658 1818727 0 0 [rt10,rt37,rt37,rt4,rt19,rt0,rt92,rt41,rt2,rt92,rt19,rt2,rt4,rt6,rt10,rt0,rt37,rt4,rt4,rt10,rt348,rt349,rt440,rt350,rt351] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt0,rt1,rt2,rt32,rt32,rt32,rt0,rt32,rt32,rt32,rt0,rt32,rt352,rt244,rt244,rt350,rt351],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt0,rt0,rt1,rt0,rt2,rt62,rt6,rt41,rt0,rt1,rt0,rt2,rt0,rt0,rt2,rt0,rt1,rt1,rt0,rt367,rt348,rt349,rt440,rt350,rt351] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt1,rt1,rt0,rt32,rt32,rt32,rt1,rt32,rt32,rt32,rt0,rt32,rt352,rt244,rt244,rt350,rt351],
quote90 12055 97004847189 4524568099 176266313 1481313 0 0 [rt1,rt4,rt4,rt0,rt4,(220839423,1159354),rt0,(131596083,2029062),rt2,rt4,rt2,rt1,rt0,rt1,rt1,rt1,rt2,rt1,rt2,(177750725,1469018),(64775348,4263452),(117870457,2282397),(140808798,1890329),(115737828,2323344),(129879241,2054916)] [rt488,rt488,rt488,rt488,rt488,rt488,rt488,rt488,rt0,rt1,rt4,rt541,rt541,rt541,rt1,rt541,rt541,rt541,rt1,rt541,(135012437,1977616),(99071025,2743147),(99071025,2743147),(115737828,2323344),(129879241,2054916)],
quote90 12055 108191131996 758135324 221161779 1157533 0 0 [rt1,rt0,rt10,rt1,rt4,rt6,rt0,(165113932,1590442),rt0,rt1,rt0,rt2,rt0,rt1,rt0,rt0,rt0,rt0,rt1,rt0,(78708577,3485774),(123320148,2177763),(146350821,1806873),(119637116,2248477),(132631834,2013465)] [rt489,rt489,rt489,rt489,rt489,rt489,rt489,rt489,rt2,rt2,rt0,rt37,rt37,rt37,rt4,rt37,rt37,rt37,rt0,rt37,(164053719,1602549),(102970313,2630114),(102970313,2630114),(119637116,2248477),(132631834,2013465)],
quote90 12055 96917085979 5039155560 175844159 1484809 0 0 [rt0,rt2,rt2,rt0,rt2,rt401,rt0,rt41,rt1,rt2,rt0,rt0,rt4,rt1,rt0,rt0,rt2,rt0,rt2,(149551392,1768160),(59777961,4632427),(115915834,2319926),rt440,(114773650,2343712),(128891977,2070784)] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt4,rt1,rt1,rt353,rt353,rt353,rt4,rt353,rt353,rt353,rt0,rt353,(124596292,2153261),rt244,rt244,(114773650,2343712),(128891977,2070784)],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt0,rt1,rt1,rt0,rt1,rt62,rt6,rt41,rt1,rt0,rt2,rt2,rt0,rt2,rt1,rt0,rt4,rt0,rt0,rt367,rt348,rt349,rt440,rt350,rt351] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt1,rt1,rt0,rt32,rt32,rt32,rt4,rt32,rt32,rt32,rt0,rt32,rt352,rt244,rt244,rt350,rt351],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt19,rt19,rt37,rt10,rt0,rt62,rt2,rt41,rt1,rt0,rt2,rt0,rt4,rt0,rt0,rt0,rt4,rt0,rt10,rt367,rt348,rt349,rt440,rt350,rt351] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt1,rt4,rt0,rt32,rt32,rt32,rt2,rt32,rt32,rt32,rt0,rt32,rt352,rt244,rt244,rt350,rt351]]
private theorem success : checkAll pk2_20_20_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_20_4_0 lg mn ≤ 96860989369693821 := by decide +kernel
theorem cert : Cert pk2_20_20_4_0 vx1 96860989369693821 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_20_4_0 96860989369693821 ≤ 100007562476231992 := by decide +kernel
end pk2_20_20_4_0_v

namespace pk2_20_4_0_0_v
private def lg : Ledger := ⟨vx1,vx8,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx73,
vx0,
![0,0,1742344269,0],
![0,165116505421,0,1846605013],
![0,0,104689761506,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,0,513051536],
vx74,
![23997922259001,270651779042,0,0],
![10317488275832,0,0,0],
![0,757730096693,1130302283,0],
![24727032645169,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx27
  | some i => match i.val with
    | 1 => ![635935335965,51513339025,12004901484,249721136]
    | 3 => ![585363815615,51513339025,11046669174,249721528]
    | 4 => ![585363815615,51513339025,11046669174,249721528]
    | 5 => ![1909628924210,110083941814,21087696929,462457621]
    | 7 => vx27
    | 9 => vx27
    | 10 => vx27
    | 12 => ![1608657269209,110083941814,22247152750,462457621]
    | 13 => vx27
    | 15 => ![2408055385950,110083941814,21087696929,462457621]
    | 16 => ![4328933140208,171721500250,24535419394,392568034]
    | 17 => ![1800332005209,110083941814,21087696929,462457621]
    | 18 => vx27
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt2,rt2,rt2,rt0,rt1,rt2,rt395,rt6,rt49,rt1,rt1,rt0,rt4,rt6,rt0,rt2,rt2,rt0,rt647,rt648,rt649,(168529068,1551442),(119170866,2257429),rt413] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt180,rt180,rt180,rt115,rt115,rt115,rt180,rt115,rt115,rt115,rt2,rt115,rt650,rt612,rt612,(119170866,2257429),rt413],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt0,rt6,rt49,rt0,rt6,rt275,rt6,rt209,rt0,rt49,rt2,rt0,rt0,rt0,rt6,rt1,rt1,rt0,rt2,rt415,rt416,rt417,(167443867,1563835),rt490,rt214] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt70,rt70,rt70,rt48,rt48,rt48,rt70,rt48,rt48,rt48,rt70,rt48,rt418,rt612,rt612,rt490,rt214],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt1,rt2,rt6,rt0,rt275,rt6,rt209,rt1,rt6,rt0,rt0,rt2,rt0,rt6,rt1,rt0,rt0,rt2,rt415,rt416,rt417,(167443867,1563835),rt490,rt214] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt70,rt70,rt70,rt48,rt48,rt48,rt70,rt48,rt48,rt48,rt2,rt48,rt418,rt612,rt612,rt490,rt214],
quote90 12055 110083071808 4253300247 193465038 1338867 0 0 [rt1,rt2,rt0,rt2,rt0,rt42,rt1,rt36,rt0,rt0,rt1,rt1,rt0,rt4,rt4,rt1,rt6,rt4,rt1,rt651,rt652,rt653,rt441,(120521941,2231489),(132813763,2010725)] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt439,rt2,rt0,rt116,rt116,rt116,rt0,rt116,rt116,rt116,rt0,rt116,rt654,rt122,rt122,(120521941,2231489),(132813763,2010725)],
quote90 12055 110083071808 4538875574 193465038 1338867 0 0 [rt1,rt2,rt1,rt1,rt2,rt42,rt0,rt36,rt2,rt1,rt0,rt2,rt4,rt0,rt2,rt1,rt49,rt0,rt0,rt133,rt117,rt118,rt441,rt122,rt354] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt2,rt0,rt0,rt13,rt13,rt13,rt0,rt13,rt13,rt13,rt0,rt13,rt119,rt122,rt122,rt122,rt354],
quote90 12055 110083071808 4211704398 193465038 1338867 0 0 [rt0,rt0,rt1,rt0,rt0,rt1,rt4,rt36,rt1,rt6,rt2,rt2,rt0,rt2,rt2,rt0,rt1,rt1,rt2,rt133,rt117,rt118,rt441,rt122,rt354] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt34,rt34,rt34,rt13,rt13,rt13,rt2,rt13,rt13,rt13,rt0,rt13,rt119,rt122,rt122,rt122,rt354],
quote90 12055 110083071808 4684784010 193465038 1338867 0 0 [rt0,rt0,rt1,rt1,rt2,rt42,rt1,rt36,rt1,rt1,rt0,rt1,rt0,rt2,rt6,rt2,rt0,rt0,rt1,rt133,rt117,rt118,rt441,rt122,rt354] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt34,rt34,rt34,rt13,rt13,rt13,rt34,rt13,rt13,rt13,rt2,rt13,rt119,rt122,rt122,rt122,rt354],
quote90 12055 110083071808 4015984393 204102246 1253870 0 0 [rt19,rt2,rt10,rt10,rt4,rt0,rt4,rt400,rt2,rt2,rt4,rt1,rt19,rt0,rt19,rt0,rt4,rt2,rt19,rt10,rt117,rt118,(171777177,1518494),rt122,rt354] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt10,rt4,rt2,rt13,rt13,rt13,rt19,rt13,rt13,rt13,rt0,rt13,rt119,rt122,rt122,rt122,rt354],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt4,rt4,rt0,rt2,rt0,rt42,rt6,rt36,rt0,rt6,rt0,rt0,rt4,rt0,rt6,rt0,rt0,rt0,rt4,rt133,rt117,rt118,rt441,rt122,rt354] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt34,rt34,rt34,rt13,rt13,rt13,rt34,rt13,rt13,rt13,rt2,rt13,rt119,rt122,rt122,rt122,rt354],
quote90 12055 110083071808 3896037913 193465038 1338867 0 0 [rt0,rt4,rt10,rt1,rt2,rt42,rt0,rt36,rt1,rt6,rt4,rt2,rt1,rt2,rt6,rt2,rt0,rt0,rt0,rt655,rt656,rt657,rt441,(120836510,2225449),(133828888,1995439)] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt379,rt1,rt1,rt120,rt120,rt120,rt379,rt120,rt120,rt120,rt0,rt120,rt658,rt122,rt122,(120836510,2225449),(133828888,1995439)],
quote90 0 171720719431 0 202924386 1260521 0 0 [rt0,rt0,rt2,rt2,rt0,rt6,rt2,(168050766,1556904),rt0,rt4,rt0,rt0,rt2,rt2,rt0,rt1,rt2,rt2,rt2,rt0,(88540402,3083184),(131396537,2032067),(174368645,1497030),(123583699,2172703),(137741063,1936526)] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt2,rt0,rt202,rt202,rt202,rt0,rt202,rt202,rt202,rt4,rt202,(184546372,1412734),(122683236,2189992),(122683236,2189992),(123583699,2172703),(137741063,1936526)],
quote90 12055 110083071808 4472529381 193465038 1338867 0 0 [rt0,rt1,rt6,rt2,rt0,rt42,(297009767,828070),rt36,rt1,rt49,rt1,rt0,rt1,rt1,rt6,rt0,rt0,rt1,rt0,rt659,rt660,rt661,rt441,(120196565,2237736),(132591162,2014077)] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt181,rt181,rt181,rt121,rt121,rt121,rt181,rt121,rt121,rt121,rt2,rt121,rt662,rt122,rt122,(120196565,2237736),(132591162,2014077)],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt0,rt0,rt1,rt0,rt1,rt42,rt6,rt36,rt1,rt6,rt0,rt2,rt2,rt0,rt49,rt0,rt1,rt4,rt1,rt133,rt117,rt118,rt441,rt122,rt354] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt34,rt34,rt34,rt13,rt13,rt13,rt34,rt13,rt13,rt13,rt34,rt13,rt119,rt122,rt122,rt122,rt354],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt0,rt2,rt19,rt19,rt2,rt1,rt0,rt36,rt0,rt0,(114112786,2359469),rt0,rt10,rt0,rt2,rt1,rt4,rt1,rt4,rt2,rt117,rt118,rt441,rt122,rt354] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt0,rt34,rt2,rt13,rt13,rt13,rt4,rt13,rt13,rt13,rt0,rt13,rt119,rt122,rt122,rt122,rt354]]
private theorem success : checkAll pk2_20_4_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_4_0_0 lg mn ≤ 109597022819969159 := by decide +kernel
theorem cert : Cert pk2_20_4_0_0 vx1 109597022819969159 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_4_0_0 109597022819969159 ≤ 112743595926507330 := by decide +kernel
end pk2_20_4_0_0_v

namespace pk2_20_4_4_0_v
private def lg : Ledger := ⟨vx1,vx13,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1096987901073,259836514650,21546318338,0],
![122080110156,0,0,0],
![0,0,28949766751,0],
![0,0,0,2019597497],
vx0,
vx0,
vx0,
vx0,
![0,0,0,664476869],
vx0,
vx0,
vx0,
![3227673857523,186622703412,0,0],
![22948664819001,244948530424,63727006829,0],
![11551686962660,0,0,0],
![0,747079009871,18335448683,0],
![24830758742341,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx15
  | some i => match i.val with
    | 1 => ![635935335963,51513246026,12004901819,249721207]
    | 3 => ![585363808968,51513329367,11046669198,249721381]
    | 4 => ![585363808968,51513329367,11046669198,249721381]
    | 5 => ![1323144806246,96917869424,19167020960,511241664]
    | 7 => vx15
    | 9 => vx15
    | 10 => vx15
    | 12 => vx15
    | 13 => vx15
    | 15 => ![1836515306991,97002897272,19211600070,510178679]
    | 16 => ![3314486141246,102719278190,21882939924,446484919]
    | 17 => ![1351720515246,96917869424,19167020960,511241664]
    | 18 => vx15
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt0,rt1,rt1,rt2,rt477,rt1,rt478,rt2,rt0,rt1,rt0,rt1,rt0,rt2,rt0,rt1,rt1,rt0,(127919392,2089458),(55944414,4957773),(114416423,2352229),(149044191,1773952),(118862075,2263358),rt413] [rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt0,rt2,rt1,rt346,rt346,rt346,rt2,rt346,rt346,rt346,rt2,rt346,(116605960,2306676),(104865314,2579958),(104865314,2579958),(118862075,2263358),rt413],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,(298631954,822370),rt1,rt0,rt6,rt262,rt1,rt263,rt0,rt1,rt2,rt1,rt0,rt0,rt0,rt1,rt1,rt2,rt1,rt819,rt820,rt821,(147958990,1786345),rt490,rt214] [rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt0,(199847725,1286003),rt0,rt154,rt154,rt154,rt0,rt154,rt154,rt154,rt0,rt154,rt822,rt824,rt824,rt490,rt214],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt2,rt2,rt1,rt1,rt262,rt430,rt263,rt0,rt1,rt2,rt2,rt2,rt2,rt4,rt2,rt0,rt2,rt1,rt819,rt820,rt821,(147958990,1786345),rt490,rt214] [rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt15,rt0,rt4,rt0,rt154,rt154,rt154,rt2,rt154,rt154,rt154,rt0,rt154,rt822,rt824,rt824,rt490,rt214],
quote90 12055 96917085979 4845071315 175844159 1484809 0 0 [rt2,rt0,rt4,rt0,rt1,rt401,rt2,rt41,rt10,rt0,rt1,rt0,rt6,rt2,rt2,rt2,rt6,rt1,rt1,(147889038,1787144),(59483364,4655717),(115800609,2322138),rt442,(119884010,2243737),(132588588,2014116)] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt0,rt2,rt0,rt347,rt347,rt347,rt2,rt347,rt347,rt347,rt1,rt347,(123982260,2165051),rt245,rt245,(119884010,2243737),(132588588,2014116)],
quote90 12055 96917085979 5097892054 145563658 1818727 0 0 [rt0,rt0,rt0,rt2,rt0,rt62,rt1,rt41,rt0,rt2,rt2,rt1,rt6,rt2,rt0,rt0,rt1,rt0,rt0,rt367,rt348,rt349,rt442,rt355,rt356] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt0,rt4,rt2,rt32,rt32,rt32,rt2,rt32,rt32,rt32,rt1,rt32,rt352,rt245,rt245,rt355,rt356],
quote90 12055 96917085979 4808246378 145563658 1818727 0 0 [rt0,rt0,rt1,rt0,rt6,rt62,rt0,rt41,rt0,rt0,rt1,rt2,rt1,rt0,rt0,rt6,rt6,rt1,rt2,rt367,rt348,rt349,rt442,rt355,rt356] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt1,rt1,rt1,rt32,rt32,rt32,rt1,rt32,rt32,rt32,rt4,rt32,rt352,rt245,rt245,rt355,rt356],
quote90 12055 96917085979 5227065254 145563658 1818727 0 0 [rt0,rt0,rt2,rt2,rt2,rt62,rt1,rt41,rt2,rt1,rt0,rt1,rt0,rt0,rt0,rt2,rt1,rt2,rt0,rt367,rt348,rt349,rt442,rt355,rt356] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt0,rt0,rt0,rt32,rt32,rt32,rt2,rt32,rt32,rt32,rt2,rt32,rt352,rt245,rt245,rt355,rt356],
quote90 12055 96917085979 4634974838 145563658 1818727 0 0 [rt4,rt1,rt2,rt1,rt0,rt62,rt6,rt41,rt1,rt4,rt4,rt1,rt1,rt0,rt1,rt0,rt1,rt2,rt2,rt367,rt348,rt349,rt442,rt355,rt356] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt1,rt4,rt0,rt32,rt32,rt32,rt2,rt32,rt32,rt32,rt0,rt32,rt352,rt245,rt245,rt355,rt356],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt0,rt0,rt1,rt0,rt0,rt62,rt2,rt41,rt4,rt10,rt0,rt4,rt0,rt2,rt2,rt0,rt37,rt1,rt1,rt367,rt348,rt349,rt442,rt355,rt356] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt4,rt19,rt10,rt32,rt32,rt32,rt10,rt32,rt32,rt32,rt10,rt32,rt352,rt245,rt245,rt355,rt356],
quote90 12055 97002109139 4524699688 176253142 1481422 0 0 [rt2,rt1,rt0,rt0,rt0,(220822922,1159447),rt0,(131586250,2029210),rt0,rt0,rt2,rt0,rt1,rt1,rt0,rt1,rt0,rt0,rt1,(177753537,1468995),(64775846,4263416),(117870652,2282394),(151115094,1750303),(120932114,2223613),(133634149,1998371)] [rt491,rt491,rt491,rt491,rt491,rt491,rt491,rt491,rt0,rt2,rt1,rt542,rt542,rt542,rt0,rt542,rt542,rt542,rt1,rt542,(135013475,1977600),(106322371,2545217),(106322371,2545217),(120932114,2223613),(133634149,1998371)],
quote90 12055 102718487359 1177662405 200760845 1278440 0 0 [rt1,rt0,rt10,rt0,rt0,(251527975,987881),rt0,(149883097,1764372),rt2,rt4,rt4,rt4,rt1,rt1,rt0,rt0,rt0,rt0,rt6,rt2,(80012657,3423915),(123830211,2167970),(154140394,1715756),(123060672,2182745),(136644273,1953042)] [rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt10,rt2,rt2,rt2,rt543,rt543,rt543,rt1,rt543,rt543,rt543,rt1,rt543,(166771838,1571509),(108450929,2494465),(108450929,2494465),(123060672,2182745),(136644273,1953042)],
quote90 12055 96917085979 5039155560 175844159 1484809 0 0 [rt4,rt0,rt0,rt1,rt0,rt401,rt6,rt41,rt0,rt1,rt0,rt0,rt0,rt0,rt1,rt0,rt0,rt0,rt1,(149551392,1768160),(59777961,4632427),(115915834,2319926),rt442,(119969080,2242104),(132646787,2013240)] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt0,rt4,rt4,rt353,rt353,rt353,rt0,rt353,rt353,rt353,rt0,rt353,(124596292,2153261),rt245,rt245,(119969080,2242104),(132646787,2013240)],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt1,rt0,rt0,rt0,rt1,rt62,rt6,rt41,rt1,rt0,rt0,rt1,rt0,rt0,rt0,rt4,rt0,rt2,rt0,rt367,rt348,rt349,rt442,rt355,rt356] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt0,rt0,rt0,rt32,rt32,rt32,rt1,rt32,rt32,rt32,rt1,rt32,rt352,rt245,rt245,rt355,rt356],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt19,rt10,rt2,rt2,rt2,rt62,rt2,rt41,rt2,rt1,rt19,rt0,rt2,rt0,rt2,rt1,rt0,rt0,rt2,rt367,rt348,rt349,rt442,rt355,rt356] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt1,rt2,rt0,rt32,rt32,rt32,rt2,rt32,rt32,rt32,rt2,rt32,rt352,rt245,rt245,rt355,rt356]]
private theorem success : checkAll pk2_20_4_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_4_4_0 lg mn ≤ 97839046875487734 := by decide +kernel
theorem cert : Cert pk2_20_4_4_0 vx1 97839046875487734 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_4_4_0 97839046875487734 ≤ 100985619982025905 := by decide +kernel
end pk2_20_4_4_0_v

namespace pk2_21_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx49,
vx0,
![0,166498832823,3606210349,0],
vx38,
vx0,
vx0,
vx0,
vx0,
![0,0,2859041281,0],
vx0,
vx0,
![0,0,113491529232,0],
vx24,
![24504346821001,295127750318,0,496219430],
vx0,
vx70,
vx71] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx25
  | some i => match i.val with
    | 1 => ![635935335965,51513320852,12004901481,249721137]
    | 3 => vx50
    | 4 => vx50
    | 5 => ![2458921017599,120120193797,22681077790,428171424]
    | 7 => ![2100982575518,120120193797,22681077851,428171424]
    | 9 => vx51
    | 10 => vx25
    | 12 => ![2139620769599,120120193797,24425078332,494398724]
    | 13 => vx51
    | 15 => ![2934299073599,120120193797,22681077790,428171424]
    | 16 => ![4335567273599,172806361734,43135316960,341605854]
    | 17 => ![2215789575744,120120193797,22681077790,428171424]
    | 18 => vx25
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt2,rt0,rt1,rt1,rt394,rt2,rt273,rt6,rt0,rt0,rt49,rt1,rt1,rt0,rt0,rt4,rt1,rt2,rt523,rt524,rt525,(177895724,1467818),rt604,rt413] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt114,rt114,rt114,rt65,rt65,rt65,rt114,rt65,rt65,rt65,rt114,rt65,rt526,rt240,rt240,rt604,rt413],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt1,rt1,rt2,rt6,rt1,rt6,rt127,rt1,rt2,rt0,rt6,rt0,rt49,rt0,rt1,rt0,rt2,rt1,rt340,rt341,rt342,rt605,rt376,rt214] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt47,rt47,rt47,rt31,rt31,rt31,rt47,rt31,rt31,rt31,rt47,rt31,rt343,rt240,rt240,rt376,rt214],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt0,rt0,rt0,rt4,rt2,rt1,rt1,rt127,rt6,rt0,rt1,rt49,rt1,rt49,rt4,rt0,rt0,rt1,rt0,rt340,rt341,rt342,rt605,rt376,rt214] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt47,rt47,rt47,rt31,rt31,rt31,rt47,rt31,rt31,rt31,rt47,rt31,rt343,rt240,rt240,rt376,rt214],
quote90 12055 120119401129 3802197733 208083213 1231389 0 0 [rt0,rt4,rt2,rt2,rt0,rt1,rt1,rt22,rt0,rt0,rt1,rt2,rt4,rt0,rt0,rt1,rt6,rt0,rt6,rt527,rt528,rt529,rt168,rt377,rt606] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt414,rt0,rt414,rt66,rt66,rt66,rt0,rt66,rt66,rt66,rt0,rt66,rt530,rt33,rt33,rt377,rt606],
quote90 12055 120119401129 4112741628 208083213 1231389 0 0 [rt2,rt2,rt0,rt0,rt4,rt1,rt2,rt22,rt0,rt1,rt0,rt0,rt0,rt2,rt1,rt0,rt49,rt1,rt2,rt93,rt84,rt85,rt168,rt33,rt105] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt18,rt9,rt9,rt9,rt18,rt9,rt9,rt9,rt18,rt9,rt86,rt33,rt33,rt33,rt105],
quote90 12055 120119401129 3756965054 208083213 1231389 0 0 [rt1,rt0,rt0,rt0,rt1,rt88,rt6,rt22,rt6,rt2,rt1,rt1,rt1,rt6,rt1,rt0,rt6,rt2,rt1,rt93,rt84,rt85,rt168,rt33,rt105] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt2,rt18,rt18,rt9,rt9,rt9,rt18,rt9,rt9,rt9,rt18,rt9,rt86,rt33,rt33,rt33,rt105],
quote90 12055 120119401129 4271407205 202924386 1260521 0 0 [rt2,rt0,rt0,rt1,rt2,rt0,rt0,rt22,rt1,rt6,rt1,rt1,rt2,rt6,rt1,rt1,rt0,rt2,rt0,rt93,rt84,rt85,rt168,rt33,rt105] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt18,rt9,rt9,rt9,rt18,rt9,rt9,rt9,rt18,rt9,rt86,rt33,rt33,rt33,rt105],
quote90 12055 120119401129 3544132756 224083216 1141036 0 0 [rt19,rt19,rt10,rt4,rt10,rt0,rt19,rt438,rt0,rt19,rt10,rt0,rt10,rt2,rt37,rt2,rt19,rt92,rt10,rt2,rt531,rt532,(181734988,1436019),rt607,rt608] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt19,rt10,rt4,rt67,rt67,rt67,rt2,rt67,rt67,rt67,rt10,rt67,rt533,rt33,rt33,rt607,rt608],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt1,rt1,rt1,rt0,rt2,rt88,rt645,rt22,rt6,rt0,rt2,rt1,rt0,rt6,rt0,rt4,rt1,rt0,rt0,rt93,rt84,rt85,rt168,rt33,rt105] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt18,rt9,rt9,rt9,rt18,rt9,rt9,rt9,rt18,rt9,rt86,rt33,rt33,rt33,rt105],
quote90 12055 120119401129 3413699054 208083213 1231389 0 0 [rt2,rt4,rt4,rt1,rt0,rt6,rt0,rt22,rt0,rt6,rt0,rt6,rt0,rt0,rt6,rt0,rt2,rt1,rt0,rt1,rt534,rt535,rt168,rt377,rt609] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt200,rt200,rt200,rt68,rt68,rt68,rt1,rt68,rt68,rt68,rt200,rt68,rt536,rt33,rt33,rt377,rt609],
quote90 0 172805572252 0 250671290 990891 0 0 [rt0,rt1,rt0,rt0,rt0,rt6,rt1,(295447325,833560),rt6,rt1,rt1,rt6,rt1,rt6,rt2,rt0,rt0,rt0,rt2,rt6,(85358671,3203278),(132194104,2020057),rt1,rt782,rt783] [rt267,rt267,rt267,rt267,rt267,rt267,rt267,rt267,rt2,rt6,(283676771,874919),rt344,rt344,rt344,rt6,rt344,rt344,rt344,rt1,rt344,(177914631,1467661),rt784,rt784,rt782,rt783],
quote90 12055 120119401129 4040594620 208083213 1231389 0 0 [rt0,rt0,rt0,rt1,rt0,rt0,rt0,rt22,rt0,rt4,rt0,rt1,rt2,rt2,rt0,rt0,rt1,rt0,rt0,rt537,rt538,rt539,rt168,rt610,rt611] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt132,rt2,rt132,rt69,rt69,rt69,rt4,rt69,rt69,rt69,rt132,rt69,rt540,rt33,rt33,rt610,rt611],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt0,rt0,rt0,rt1,rt6,rt1,rt1,rt22,rt1,rt0,rt1,rt6,rt0,rt1,rt0,rt2,rt4,rt0,rt2,rt93,rt84,rt85,rt168,rt33,rt105] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt18,rt9,rt9,rt9,rt18,rt9,rt9,rt9,rt18,rt9,rt86,rt33,rt33,rt33,rt105],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt92,rt92,rt92,rt19,rt0,rt1,rt0,rt22,rt2,rt0,rt4,rt0,rt10,rt2,rt4,rt0,rt0,rt2,rt4,rt2,rt84,rt85,rt0,rt33,rt105] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt2,rt9,rt9,rt9,rt2,rt9,rt9,rt9,rt18,rt9,rt86,rt33,rt33,rt33,rt105]]
private theorem success : checkAll pk2_21_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_0_0_0 lg mn ≤ 115933688585782229 := by decide +kernel
theorem cert : Cert pk2_21_0_0_0 vx1 115933688585782229 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_0_0_0 115933688585782229 ≤ 118928885999146856 := by decide +kernel
end pk2_21_0_0_0_v

namespace pk2_21_16_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx49,
![0,166498832823,1001908849,0],
vx0,
vx38,
vx0,
vx0,
vx0,
vx0,
![0,0,109852976972,0],
vx0,
vx0,
vx0,
vx24,
![24504346821001,251909195716,0,661934161],
![9498902174042,0,0,0],
![0,534852056486,0,4634],
![23056320932959,261544716533,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx28
  | some i => match i.val with
    | 1 => ![635935335965,51513242366,12004901889,249721137]
    | 3 => vx53
    | 4 => vx53
    | 5 => ![2458921017599,120120187074,22681078243,428172299]
    | 7 => vx28
    | 9 => vx28
    | 10 => vx28
    | 12 => ![2139620769599,120120187074,24425078247,457500735]
    | 13 => vx28
    | 15 => ![2934299073599,120120187074,22681078243,428172299]
    | 16 => ![4596082623144,158956206438,38555651309,392568034]
    | 17 => ![2215789575744,120120187074,22681078243,428172299]
    | 18 => vx28
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt0,rt0,rt0,rt2,rt1,rt1,rt273,rt6,rt1,rt0,rt1,rt2,rt1,rt2,rt1,rt0,rt0,rt0,rt523,rt524,rt525,(167587803,1562191),rt825,rt293] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt114,rt114,rt114,rt65,rt65,rt65,rt114,rt65,rt65,rt65,rt114,rt65,rt526,rt826,rt826,rt825,rt293],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt1,rt6,rt0,(308873439,786385),rt249,(282771451,878100),rt127,rt1,rt0,rt0,rt6,rt0,rt6,rt0,rt0,rt0,rt6,rt0,rt340,rt341,rt342,rt827,rt492,rt137] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt47,rt47,rt47,rt31,rt31,rt31,rt47,rt31,rt31,rt31,rt47,rt31,rt343,rt493,rt493,rt492,rt137],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt0,rt1,rt0,rt1,rt249,rt6,rt127,rt6,rt6,rt0,rt6,rt0,rt1,rt4,rt0,rt1,rt1,rt2,rt340,rt341,rt342,rt827,rt492,rt137] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt47,rt47,rt47,rt31,rt31,rt31,rt47,rt31,rt31,rt31,rt47,rt31,rt343,rt493,rt493,rt492,rt137],
quote90 12055 120119401129 3802197733 208083213 1231389 0 0 [rt2,rt0,rt1,rt0,rt0,rt6,rt0,rt22,rt0,rt1,rt1,rt2,rt1,rt2,rt0,rt0,rt6,rt0,rt6,rt527,rt528,rt529,rt246,rt109,rt828] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt0,rt414,rt414,rt66,rt66,rt66,rt2,rt66,rt66,rt66,rt414,rt66,rt530,rt110,rt110,rt109,rt828],
quote90 12055 120119401129 4112741628 208083213 1231389 0 0 [rt4,rt1,rt2,rt4,rt4,rt6,rt0,rt22,rt0,rt2,rt0,rt4,rt2,rt0,rt1,rt2,rt6,rt1,rt2,rt93,rt84,rt85,rt246,rt109,rt176] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt2,rt9,rt9,rt9,rt18,rt9,rt9,rt9,rt2,rt9,rt86,rt110,rt110,rt109,rt176],
quote90 12055 120119401129 3756965054 208083213 1231389 0 0 [rt0,rt2,rt0,rt1,rt1,rt6,rt2,rt22,rt2,rt6,rt2,rt0,rt0,rt6,rt4,rt2,rt0,rt2,rt1,rt93,rt84,rt85,rt246,rt109,rt176] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt18,rt9,rt9,rt9,rt18,rt9,rt9,rt9,rt18,rt9,rt86,rt110,rt110,rt109,rt176],
quote90 12055 120119401129 4271407205 208083213 1231389 0 0 [rt0,rt0,rt2,rt2,rt0,rt88,rt645,rt22,rt49,rt0,rt0,rt1,rt0,rt6,rt0,rt4,rt1,rt2,rt0,rt93,rt84,rt85,rt246,rt109,rt176] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt2,rt18,rt18,rt9,rt9,rt9,rt18,rt9,rt9,rt9,rt18,rt9,rt86,rt110,rt110,rt109,rt176],
quote90 12055 120119401129 3544132756 202924386 1260521 0 0 [rt19,rt4,rt10,rt10,rt4,rt0,rt19,rt438,rt1,rt10,rt10,rt0,rt2,rt1,rt10,rt0,rt37,rt4,rt10,rt646,rt531,rt532,(171427066,1521393),rt829,rt830] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt4,rt4,rt4,rt67,rt67,rt67,rt10,rt67,rt67,rt67,rt10,rt67,rt533,rt831,rt831,rt829,rt830],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt0,rt1,rt1,rt1,rt1,rt88,rt6,rt22,rt1,rt1,rt2,rt6,rt1,rt6,rt1,rt0,rt2,rt0,rt0,rt93,rt84,rt85,rt246,rt109,rt176] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt18,rt9,rt9,rt9,rt18,rt9,rt9,rt9,rt18,rt9,rt86,rt110,rt110,rt109,rt176],
quote90 12055 120119401129 3413699054 208083213 1231389 0 0 [rt6,rt1,rt1,rt1,rt1,rt88,rt1,rt22,rt0,rt6,rt0,rt1,rt0,rt0,rt6,rt0,rt1,rt1,rt1,rt792,rt534,rt535,rt246,rt109,rt832] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt200,rt0,rt1,rt68,rt68,rt68,rt200,rt68,rt68,rt68,rt200,rt68,rt536,rt110,rt110,rt109,rt832],
quote90 0 158955418415 0 327800896 719879 0 0 [rt2,rt2,rt4,rt2,rt4,rt6,rt1,rt6,rt1,rt2,rt1,rt2,rt1,rt2,rt2,rt4,rt2,rt2,rt2,rt2,(88044396,3100364),(133244569,2004238),(187429980,1388851),(126651648,2113798),(133604635,1998816)] [rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt0,rt4,rt1,rt201,rt201,rt201,rt0,rt201,rt201,rt201,rt1,rt201,(183512538,1421297),(131873020,2024892),(131873020,2024892),(126651648,2113798),(133604635,1998816)],
quote90 12055 120119401129 4040594620 208083213 1231389 0 0 [rt2,rt0,rt0,rt1,rt1,rt88,rt1,rt22,rt1,rt4,rt0,rt1,rt0,rt6,rt4,rt0,rt1,rt0,rt2,rt537,rt538,rt539,rt246,rt109,rt833] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt132,rt132,rt132,rt69,rt69,rt69,rt132,rt69,rt69,rt69,rt132,rt69,rt540,rt110,rt110,rt109,rt833],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt0,rt2,rt0,rt0,rt6,rt6,rt1,rt22,rt6,rt0,rt2,rt0,rt2,rt1,rt1,rt4,rt2,rt0,rt2,rt93,rt84,rt85,rt246,rt109,rt176] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt18,rt9,rt9,rt9,rt18,rt9,rt9,rt9,rt18,rt9,rt86,rt110,rt110,rt109,rt176],
quote90 12055 120119401129 4366222676 202924386 1260521 0 0 [rt10,rt37,rt2,rt2,rt0,rt6,rt1,rt22,rt0,rt1,rt521,rt1,rt19,rt2,rt1,rt0,rt2,rt0,rt1,rt2,rt84,rt85,rt246,rt109,rt176] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt2,rt9,rt9,rt9,rt18,rt9,rt9,rt9,rt18,rt9,rt86,rt110,rt110,rt109,rt176]]
private theorem success : checkAll pk2_21_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_16_0_0 lg mn ≤ 114675401658613468 := by decide +kernel
theorem cert : Cert pk2_21_16_0_0 vx1 114675401658613468 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_16_0_0 114675401658613468 ≤ 117670599071978095 := by decide +kernel
end pk2_21_16_0_0_v

namespace pk2_21_17_0_0_v
private def lg : Ledger := ⟨vx1,![1274378048633,64777183808,9030107130,236839137],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![657143989378,39488128049,18738177142,0],
vx0,
vx72,
![0,0,1137772167,1741694186],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,107069135594,0],
vx0,
vx24,
![24504346821001,251909195716,0,661934161],
![9498902174042,0,0,0],
![0,534852056486,0,4634],
![23056320932959,261544716533,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx29
  | some i => match i.val with
    | 1 => ![635935335965,51513242366,12004901889,249721137]
    | 3 => vx53
    | 4 => vx53
    | 5 => ![2458921017599,120120187074,22681078244,428172299]
    | 7 => vx29
    | 9 => vx29
    | 10 => vx29
    | 12 => ![2139620769599,120120187074,24425078094,510011291]
    | 13 => vx29
    | 15 => ![2934299073599,120120187074,22681078244,428172299]
    | 16 => ![4947002097599,209062823437,32386751264,341605854]
    | 17 => ![2215789575744,120120187074,22681078244,428172299]
    | 18 => vx29
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt4,rt1,rt1,rt1,rt1,rt1,rt0,rt273,rt1,rt2,rt1,rt1,rt1,rt1,rt4,rt0,rt2,rt2,rt0,rt523,rt524,rt525,(167587803,1562191),rt825,rt293] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt114,rt114,rt114,rt65,rt65,rt65,rt114,rt65,rt65,rt65,rt114,rt65,rt526,rt826,rt826,rt825,rt293],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt1,rt6,rt4,rt1,rt249,rt0,rt127,rt6,rt4,rt0,rt1,rt0,rt1,rt2,rt1,rt2,rt4,rt4,rt340,rt341,rt342,rt827,rt492,rt137] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt47,rt47,rt47,rt31,rt31,rt31,rt47,rt31,rt31,rt31,rt47,rt31,rt343,rt493,rt493,rt492,rt137],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt2,rt0,rt2,rt0,rt249,rt6,rt127,rt1,rt0,rt0,rt1,rt0,rt6,rt0,rt0,rt0,rt2,rt6,rt340,rt341,rt342,rt827,rt492,rt137] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt47,rt47,rt47,rt31,rt31,rt31,rt47,rt31,rt31,rt31,rt47,rt31,rt343,rt493,rt493,rt492,rt137],
quote90 12055 120119401129 3802197733 208083213 1231389 0 0 [rt0,rt2,rt0,rt0,rt2,rt1,rt4,rt22,rt2,rt2,rt0,rt4,rt1,rt1,rt1,rt0,rt6,rt0,rt6,rt527,rt528,rt529,rt246,rt109,rt828] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt2,rt2,rt0,rt66,rt66,rt66,rt0,rt66,rt66,rt66,rt2,rt66,rt530,rt110,rt110,rt109,rt828],
quote90 12055 120119401129 4112741628 208083213 1231389 0 0 [rt2,rt1,rt1,rt0,rt1,rt6,rt0,rt22,rt2,rt2,rt1,rt0,rt1,rt4,rt1,rt0,rt1,rt0,rt1,rt93,rt84,rt85,rt246,rt109,rt176] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt18,rt9,rt9,rt9,rt18,rt9,rt9,rt9,rt18,rt9,rt86,rt110,rt110,rt109,rt176],
quote90 12055 120119401129 3756965054 208083213 1231389 0 0 [rt0,rt1,rt2,rt2,rt6,rt6,rt0,rt22,rt0,rt6,rt1,rt6,rt1,rt6,rt2,rt2,rt0,rt0,rt0,rt93,rt84,rt85,rt246,rt109,rt176] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt18,rt9,rt9,rt9,rt18,rt9,rt9,rt9,rt18,rt9,rt86,rt110,rt110,rt109,rt176],
quote90 12055 120119401129 4271407205 208083213 1231389 0 0 [rt0,rt0,rt2,rt2,rt4,rt6,rt6,rt22,rt6,rt0,(211322698,1213095),rt1,rt0,rt6,rt0,rt2,rt6,rt4,rt0,rt93,rt84,rt85,rt246,rt109,rt176] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt18,rt9,rt9,rt9,rt18,rt9,rt9,rt9,rt18,rt9,rt86,rt110,rt110,rt109,rt176],
quote90 12055 120119401129 3544132756 202924386 1260521 0 0 [rt37,rt4,rt10,rt19,rt10,rt0,rt2,rt438,rt0,rt92,rt19,rt0,rt37,rt0,rt19,rt0,rt4,rt4,rt2,rt646,rt531,rt532,rt0,rt829,rt830] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt2,rt4,rt4,rt67,rt67,rt67,rt4,rt67,rt67,rt67,rt37,rt67,rt533,rt831,rt831,rt829,rt830],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt0,rt4,rt2,rt2,rt4,rt88,rt6,rt22,rt1,rt0,rt2,rt1,rt1,rt1,rt2,rt0,rt0,rt0,rt4,rt93,rt84,rt85,rt246,rt109,rt176] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt18,rt9,rt9,rt9,rt18,rt9,rt9,rt9,rt18,rt9,rt86,rt110,rt110,rt109,rt176],
quote90 12055 120119401129 3413699054 208083213 1231389 0 0 [rt2,rt0,rt2,rt2,rt2,rt1,rt2,rt22,rt0,rt6,rt1,rt6,rt0,rt0,rt6,rt4,rt2,rt0,rt4,rt792,rt534,rt535,rt246,rt109,rt832] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt200,rt200,rt200,rt68,rt68,rt68,rt1,rt68,rt68,rt68,rt1,rt68,rt536,rt110,rt110,rt109,rt832],
quote90 0 209062042618 0 202924386 1260521 0 0 [rt0,rt4,rt4,rt1,rt2,rt1,rt0,(221827008,1153777),rt1,rt0,rt0,rt0,rt0,rt0,rt0,rt1,rt6,rt0,rt0,rt0,(91662122,2975063),(134659567,1982930),(180443683,1446714),(126957369,2107928),(134319339,1988053)] [rt0,rt0,rt0,rt0,rt0,rt0,rt0,rt0,rt1,rt2,rt1,rt544,rt544,rt544,rt0,rt544,rt544,rt544,rt1,rt544,(191053030,1358844),(126957562,2107925),(126957562,2107925),(126957369,2107928),(134319339,1988053)],
quote90 12055 120119401129 4040594620 208083213 1231389 0 0 [rt0,rt2,rt0,rt0,rt2,rt88,rt6,rt22,rt6,rt2,rt1,rt6,rt0,rt6,rt2,rt0,rt0,rt0,rt1,rt537,rt538,rt539,rt246,rt109,rt833] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt132,rt132,rt132,rt69,rt69,rt69,rt132,rt69,rt69,rt69,rt132,rt69,rt540,rt110,rt110,rt109,rt833],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt1,rt2,rt0,rt0,rt6,rt6,rt6,rt22,rt6,rt2,rt1,rt49,rt2,rt1,rt1,rt0,rt2,rt0,rt1,rt93,rt84,rt85,rt246,rt109,rt176] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt18,rt9,rt9,rt9,rt18,rt9,rt9,rt9,rt18,rt9,rt86,rt110,rt110,rt109,rt176],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt4,rt10,rt10,rt10,rt2,rt6,rt0,rt22,rt0,rt0,rt521,rt1,rt2,rt4,rt0,rt1,rt2,rt1,rt2,rt93,rt84,rt85,rt246,rt109,rt176] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt2,rt18,rt2,rt9,rt9,rt9,rt18,rt9,rt9,rt9,rt18,rt9,rt86,rt110,rt110,rt109,rt176]]
private theorem success : checkAll pk2_21_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_17_0_0 lg mn ≤ 112397104223467078 := by decide +kernel
theorem cert : Cert pk2_21_17_0_0 vx1 112397104223467078 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_17_0_0 112397104223467078 ≤ 115295979788307321 := by decide +kernel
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
![657143989378,39488128049,18738177142,0],
vx0,
vx72,
![0,0,163364075,1741694186],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,97100429063,0],
vx0,
vx24,
![24504346821001,251909195716,0,902954175],
![6528296095054,0,0,0],
![0,562762073018,0,6330],
![23837921351947,233634700002,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx30
  | some i => match i.val with
    | 1 => ![635935335965,51513242366,12004901819,249721137]
    | 3 => ![585363826943,51513425376,11046669177,249721877]
    | 4 => ![585363826943,51513425376,11046669177,249721877]
    | 5 => vx46
    | 7 => vx30
    | 9 => vx30
    | 10 => vx30
    | 12 => ![2139620782485,120120187074,24425078507,510011291]
    | 13 => vx30
    | 15 => vx47
    | 16 => ![4910785417599,211296358533,33023412861,341605854]
    | 17 => ![2215789575744,120120187074,22681078243,428171374]
    | 18 => vx30
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt4,rt1,rt1,rt1,rt1,rt1,rt0,rt273,rt1,rt2,rt1,rt1,rt1,rt1,rt4,rt0,rt2,rt2,rt0,rt523,rt524,rt525,(155194694,1703716),rt785,rt204] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt114,rt114,rt114,rt65,rt65,rt65,rt114,rt65,rt65,rt65,rt114,rt65,rt526,rt786,rt786,rt785,rt204],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt1,rt6,rt4,rt1,rt249,rt0,rt127,rt6,rt4,rt0,rt1,rt0,rt1,rt2,rt1,rt2,rt4,rt4,rt340,rt341,rt342,rt787,rt484,rt87] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt47,rt47,rt47,rt31,rt31,rt31,rt47,rt31,rt31,rt31,rt47,rt31,rt343,rt485,rt485,rt484,rt87],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt2,rt0,rt2,rt0,rt249,rt6,rt127,rt1,rt0,rt0,rt1,rt0,rt6,rt0,rt0,rt0,rt2,rt6,rt340,rt341,rt342,rt787,rt484,rt87] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt47,rt47,rt47,rt31,rt31,rt31,rt47,rt31,rt31,rt31,rt47,rt31,rt343,rt485,rt485,rt484,rt87],
quote90 12055 120119401129 3802197733 208083213 1231389 0 0 [rt0,rt2,rt0,rt0,rt2,rt1,rt4,rt22,rt2,rt2,rt0,rt4,rt1,rt1,rt1,rt0,rt6,rt0,rt6,rt527,rt528,rt529,rt241,rt378,rt788] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt2,rt2,rt0,rt66,rt66,rt66,rt0,rt66,rt66,rt66,rt2,rt66,rt530,rt106,rt106,rt378,rt788],
quote90 12055 120119401129 4112741628 208083213 1231389 0 0 [rt2,rt1,rt1,rt0,rt1,rt6,rt0,rt22,rt2,rt2,rt1,rt0,rt1,rt4,rt1,rt0,rt1,rt0,rt1,rt93,rt84,rt85,rt241,rt174,rt175] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt18,rt9,rt9,rt9,rt18,rt9,rt9,rt9,rt18,rt9,rt86,rt106,rt106,rt174,rt175],
quote90 12055 120119401129 3756965054 208083213 1231389 0 0 [rt0,rt1,rt2,rt2,rt6,rt6,rt0,rt22,rt0,rt6,rt1,rt6,rt1,rt6,rt2,rt2,rt0,rt0,rt0,rt93,rt84,rt85,rt241,rt174,rt175] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt18,rt9,rt9,rt9,rt18,rt9,rt9,rt9,rt18,rt9,rt86,rt106,rt106,rt174,rt175],
quote90 12055 120119401129 4271407205 208083213 1231389 0 0 [rt0,rt0,rt2,rt2,rt4,rt6,rt6,rt22,rt6,rt0,(211322698,1213095),rt1,rt0,rt6,rt0,rt2,rt6,rt4,rt0,rt93,rt84,rt85,rt241,rt174,rt175] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt18,rt9,rt9,rt9,rt18,rt9,rt9,rt9,rt18,rt9,rt86,rt106,rt106,rt174,rt175],
quote90 12055 120119401129 3544132756 202924386 1260521 0 0 [rt37,rt4,rt10,rt19,rt10,rt0,rt2,rt438,rt0,rt92,rt19,rt0,rt37,rt0,rt19,rt0,rt4,rt4,rt2,rt646,rt531,rt532,(159033958,1659873),rt789,rt790] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt2,rt4,rt4,rt67,rt67,rt67,rt4,rt67,rt67,rt67,rt37,rt67,rt533,rt791,rt791,rt789,rt790],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt0,rt4,rt2,rt2,rt4,rt88,rt6,rt22,rt1,rt0,rt2,rt1,rt1,rt1,rt2,rt0,rt0,rt0,rt4,rt93,rt84,rt85,rt241,rt174,rt175] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt18,rt9,rt9,rt9,rt18,rt9,rt9,rt9,rt18,rt9,rt86,rt106,rt106,rt174,rt175],
quote90 12055 120119401129 3413699054 208083213 1231389 0 0 [rt2,rt0,rt2,rt2,rt2,rt1,rt2,rt22,rt0,rt6,rt1,rt6,rt0,rt0,rt6,rt4,rt2,rt0,rt4,rt792,rt534,rt535,rt241,rt378,rt793] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt200,rt200,rt200,rt68,rt68,rt68,rt1,rt68,rt68,rt68,rt1,rt68,rt536,rt106,rt106,rt378,rt793],
quote90 0 211295577714 0 202924386 1260521 0 0 [rt0,rt4,rt4,rt1,rt2,rt1,rt0,(226187706,1129152),rt1,rt0,rt0,rt0,rt0,rt0,rt0,rt1,rt6,rt0,rt0,rt0,(91288755,2987994),(134513532,1985129),(168771596,1548673),(118745056,2265605),(129787318,2056300)] [rt545,rt545,rt545,rt545,rt545,rt545,rt0,rt545,rt1,rt2,rt1,rt546,rt546,rt546,rt0,rt546,rt546,rt546,rt1,rt546,(190274813,1365289),(118745268,2265601),(118745268,2265601),(118745056,2265605),(129787318,2056300)],
quote90 12055 120119401129 4040594620 208083213 1231389 0 0 [rt0,rt2,rt0,rt0,rt2,rt88,rt6,rt22,rt6,rt2,rt1,rt6,rt0,rt6,rt2,rt0,rt0,rt0,rt1,rt537,rt538,rt539,rt241,rt378,rt794] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt132,rt132,rt132,rt69,rt69,rt69,rt132,rt69,rt69,rt69,rt132,rt69,rt540,rt106,rt106,rt378,rt794],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt1,rt2,rt0,rt0,rt6,rt6,rt6,rt22,rt6,rt2,rt1,rt49,rt2,rt1,rt1,rt0,rt2,rt0,rt1,rt93,rt84,rt85,rt241,rt174,rt175] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt18,rt9,rt9,rt9,rt18,rt9,rt9,rt9,rt18,rt9,rt86,rt106,rt106,rt174,rt175],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt4,rt10,rt10,rt10,rt2,rt6,rt0,rt22,rt0,rt0,rt521,rt1,rt2,rt4,rt0,rt1,rt2,rt1,rt2,rt93,rt84,rt85,rt241,rt174,rt175] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt2,rt18,rt2,rt9,rt9,rt9,rt18,rt9,rt9,rt9,rt18,rt9,rt86,rt106,rt106,rt174,rt175]]
private theorem success : checkAll pk2_21_17_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_17_16_0 lg mn ≤ 111072212415196471 := by decide +kernel
theorem cert : Cert pk2_21_17_16_0 vx1 111072212415196471 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_17_16_0 111072212415196471 ≤ 113971087980036714 := by decide +kernel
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
![657143989378,38836017287,17092107931,0],
vx0,
![0,167150943586,0,0],
vx38,
vx0,
vx0,
vx0,
vx0,
![0,0,39607348693,0],
vx0,
vx0,
vx0,
![3287079956022,184193828750,0,496219430],
![24504346821001,295127750318,79347523319,0],
vx0,
vx70,
vx71] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx39
  | some i => match i.val with
    | 1 => ![635935335965,51513320851,12004901481,249721137]
    | 3 => ![585363826943,51513320851,11046669498,249721434]
    | 4 => ![585363826943,51513320851,11046669498,249721434]
    | 5 => ![2458921017599,120120193796,22681077790,428171424]
    | 7 => vx39
    | 9 => ![2100982575518,120120193796,22681077806,428171424]
    | 10 => vx39
    | 12 => ![2139620769599,120120193796,24425078334,545284144]
    | 13 => vx39
    | 15 => ![2934299073599,120120193796,22681077790,428171424]
    | 16 => ![4596082754048,158956206438,38555651396,299769539]
    | 17 => ![2215789575744,120120193796,22681077790,428171424]
    | 18 => vx39
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt0,rt0,rt0,rt0,rt394,rt1,rt273,rt6,rt0,rt4,rt1,rt0,rt6,rt1,rt0,rt2,rt6,rt2,rt523,rt524,rt525,(177895724,1467818),rt604,rt413] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt114,rt114,rt114,rt65,rt65,rt65,rt114,rt65,rt65,rt65,rt114,rt65,rt526,rt240,rt240,rt604,rt413],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt1,rt1,rt0,rt1,rt1,rt1,rt127,rt1,rt2,rt0,rt1,rt4,rt6,rt2,rt2,rt0,rt0,rt6,rt340,rt341,rt342,rt605,rt376,rt214] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt47,rt47,rt47,rt31,rt31,rt31,rt47,rt31,rt31,rt31,rt47,rt31,rt343,rt240,rt240,rt376,rt214],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt1,rt1,rt0,rt1,rt249,rt6,rt127,rt6,rt4,rt2,rt6,rt4,rt6,rt0,rt4,rt0,rt2,rt0,rt340,rt341,rt342,rt605,rt376,rt214] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt47,rt47,rt47,rt31,rt31,rt31,rt47,rt31,rt31,rt31,rt47,rt31,rt343,rt240,rt240,rt376,rt214],
quote90 12055 120119401129 3802197733 208083213 1231389 0 0 [rt0,rt1,rt1,rt2,rt0,rt6,rt0,rt22,rt0,rt0,rt2,rt0,rt0,rt0,rt4,rt2,rt6,rt0,rt6,rt527,rt528,rt529,rt168,rt377,rt606] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt0,rt2,rt0,rt66,rt66,rt66,rt4,rt66,rt66,rt66,rt0,rt66,rt530,rt33,rt33,rt377,rt606],
quote90 12055 120119401129 4112741628 208083213 1231389 0 0 [rt6,rt1,rt0,rt0,rt0,rt6,rt0,rt22,rt2,rt0,rt0,rt2,rt2,rt4,rt2,rt2,rt1,rt0,rt4,rt93,rt84,rt85,rt168,rt33,rt105] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt2,rt2,rt18,rt9,rt9,rt9,rt18,rt9,rt9,rt9,rt18,rt9,rt86,rt33,rt33,rt33,rt105],
quote90 12055 120119401129 3756965054 208083213 1231389 0 0 [rt0,rt1,rt2,rt4,rt2,rt88,rt6,rt22,rt6,rt0,rt1,rt1,rt2,rt1,rt0,rt0,rt1,rt0,rt6,rt93,rt84,rt85,rt168,rt33,rt105] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt18,rt9,rt9,rt9,rt18,rt9,rt9,rt9,rt18,rt9,rt86,rt33,rt33,rt33,rt105],
quote90 12055 120119401129 4271407205 208083213 1231389 0 0 [rt1,rt0,rt4,rt1,rt1,rt2,rt0,rt22,rt6,rt0,rt0,rt6,rt0,rt6,rt6,rt4,rt1,rt1,rt2,rt93,rt84,rt85,rt168,rt33,rt105] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt2,rt18,rt18,rt9,rt9,rt9,rt18,rt9,rt9,rt9,rt18,rt9,rt86,rt33,rt33,rt33,rt105],
quote90 12055 120119401129 3544132756 224083216 1141036 0 0 [rt2,rt19,rt10,rt4,rt37,rt0,rt10,rt438,rt6,rt2,rt4,rt1,rt4,rt0,rt10,rt0,rt4,rt4,rt4,rt646,rt531,rt532,(181734988,1436019),rt607,rt608] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt19,rt10,rt37,rt67,rt67,rt67,rt4,rt67,rt67,rt67,rt4,rt67,rt533,rt33,rt33,rt607,rt608],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt2,rt2,rt2,rt0,rt6,rt6,rt1,rt22,rt6,rt0,rt0,rt6,rt2,rt1,rt1,rt2,rt0,rt0,rt1,rt93,rt84,rt85,rt168,rt33,rt105] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt18,rt9,rt9,rt9,rt18,rt9,rt9,rt9,rt18,rt9,rt86,rt33,rt33,rt33,rt105],
quote90 12055 120119401129 3413699054 208083213 1231389 0 0 [rt0,rt0,rt2,rt4,rt1,rt1,rt1,rt22,rt0,rt1,rt1,rt1,rt2,rt6,rt6,rt0,rt2,rt0,rt1,rt1,rt534,rt535,rt168,rt377,rt609] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt1,rt1,rt1,rt68,rt68,rt68,rt1,rt68,rt68,rt68,rt200,rt68,rt536,rt33,rt33,rt377,rt609],
quote90 0 158955418415 0 250671290 990891 0 0 [rt4,rt0,rt1,rt2,rt1,rt6,rt4,(264079751,943777),rt6,rt2,rt0,rt1,rt2,rt1,rt0,rt0,rt1,rt1,rt0,rt6,(88044396,3100364),(133244569,2004238),(197737902,1303477),(133529105,1999953),(137359445,1942273)] [rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt0,rt1,rt1,rt201,rt201,rt201,rt0,rt201,rt201,rt201,rt6,rt201,(183512538,1421297),(139125510,1915678),(139125510,1915678),(133529105,1999953),(137359445,1942273)],
quote90 12055 120119401129 4040594620 208083213 1231389 0 0 [rt0,rt2,rt0,rt2,rt0,rt6,rt1,rt22,rt0,rt1,rt2,rt1,rt0,rt0,rt0,rt0,rt4,rt1,rt4,rt537,rt538,rt539,rt168,rt610,rt611] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt132,rt2,rt4,rt69,rt69,rt69,rt132,rt69,rt69,rt69,rt132,rt69,rt540,rt33,rt33,rt610,rt611],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt1,rt2,rt2,rt0,rt49,rt1,rt6,rt22,rt1,rt0,rt0,rt1,rt0,rt6,rt1,rt0,rt2,rt1,rt0,rt93,rt84,rt85,rt168,rt33,rt105] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt18,rt18,rt18,rt9,rt9,rt9,rt18,rt9,rt9,rt9,rt18,rt9,rt86,rt33,rt33,rt33,rt105],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt2,rt10,rt10,rt2,rt0,rt6,rt0,rt22,rt2,rt0,rt4,rt0,rt10,rt1,rt1,rt0,rt2,rt1,rt1,rt2,rt84,rt85,rt168,rt33,rt105] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt2,rt18,rt18,rt9,rt9,rt9,rt4,rt9,rt9,rt9,rt18,rt9,rt86,rt33,rt33,rt33,rt105]]
private theorem success : checkAll pk2_21_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_1_0_0 lg mn ≤ 113655391560583117 := by decide +kernel
theorem cert : Cert pk2_21_1_0_0 vx1 113655391560583117 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_1_0_0 113655391560583117 ≤ 116554267125423360 := by decide +kernel
end pk2_21_1_0_0_v

namespace pk2_21_20_0_0_v
private def lg : Ledger := ⟨vx1,vx8,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx73,
vx0,
![0,165116505421,0,0],
![0,0,97330210735,1846605013],
vx0,
vx0,
vx0,
vx0,
![0,0,0,694843802],
vx0,
vx0,
vx0,
![3304343439000,432929555888,0,0],
![23997922259001,0,0,0],
vx0,
![8468565287360,778242255548,3711932673,0],
![24732343923641,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx5
  | some i => match i.val with
    | 1 => vx35
    | 3 => ![585363815615,51513461115,11046669183,249721528]
    | 4 => ![585363815615,51513461115,11046669174,249721528]
    | 5 => ![1909629010959,110083855006,21087696843,462457125]
    | 7 => vx5
    | 9 => vx5
    | 10 => vx5
    | 12 => ![1608657345969,110083855006,22247152664,494398724]
    | 13 => vx5
    | 15 => ![2408055385950,110083855946,21087696843,462457125]
    | 16 => ![4328933140208,116982797182,24535419394,392568034]
    | 17 => ![1800332005209,110083855006,21087696843,462457125]
    | 18 => vx5
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt2,rt0,rt0,rt4,rt601,rt1,rt395,rt0,rt49,rt0,rt1,rt0,rt1,rt1,rt0,rt0,rt0,rt0,rt647,rt648,rt649,(158221146,1669155),rt391,rt293] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt180,rt180,rt180,rt115,rt115,rt115,rt180,rt115,rt115,rt115,rt180,rt115,rt650,rt795,rt795,rt391,rt293],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt1,rt6,rt0,rt1,rt275,(259448410,960051),rt209,rt0,rt6,rt2,rt2,rt1,rt1,rt1,rt0,rt4,rt0,rt1,rt415,rt416,rt417,rt796,rt207,rt137] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt70,rt70,rt70,rt48,rt48,rt48,rt70,rt48,rt48,rt48,rt70,rt48,rt418,rt486,rt486,rt207,rt137],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt0,rt1,rt2,rt1,rt1,rt6,rt209,rt0,rt6,rt1,rt2,rt0,rt0,rt6,rt1,rt0,rt4,rt4,rt415,rt416,rt417,rt796,rt207,rt137] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt70,rt70,rt70,rt48,rt48,rt48,rt70,rt48,rt48,rt48,rt70,rt48,rt418,rt486,rt486,rt207,rt137],
quote90 12055 110083071808 4253300247 193465038 1338867 0 0 [rt0,rt4,rt4,rt0,rt0,rt42,rt1,rt36,rt1,rt1,rt1,rt2,rt2,rt0,rt0,rt1,rt1,rt1,rt6,rt651,rt652,rt653,rt242,rt797,rt798] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt0,rt0,rt439,rt116,rt116,rt116,rt2,rt116,rt116,rt116,rt439,rt116,rt654,rt107,rt107,rt797,rt798],
quote90 12055 110083071808 4538875574 193465038 1338867 0 0 [rt1,rt0,rt4,rt2,rt1,rt1,rt1,rt36,rt0,rt2,rt1,rt0,rt0,rt1,rt4,rt1,rt1,rt4,rt2,rt133,rt117,rt118,rt242,rt150,rt151] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt2,rt4,rt0,rt13,rt13,rt13,rt2,rt13,rt13,rt13,rt0,rt13,rt119,rt107,rt107,rt150,rt151],
quote90 12055 110083071808 4211704398 193465038 1338867 0 0 [rt2,rt0,rt1,rt0,rt0,rt42,(297009767,828070),rt36,rt2,rt6,rt2,rt1,rt1,rt4,rt6,rt1,rt0,rt2,rt0,rt133,rt117,rt118,rt242,rt150,rt151] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt34,rt34,rt34,rt13,rt13,rt13,rt34,rt13,rt13,rt13,rt0,rt13,rt119,rt107,rt107,rt150,rt151],
quote90 12055 110083071808 4684784010 193465038 1338867 0 0 [rt2,rt1,rt0,rt0,rt0,rt2,rt0,rt36,rt1,rt6,rt1,rt0,rt1,rt4,rt1,rt2,rt1,rt0,rt1,rt133,rt117,rt118,rt242,rt150,rt151] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt34,rt34,rt34,rt13,rt13,rt13,rt34,rt13,rt13,rt13,rt34,rt13,rt119,rt107,rt107,rt150,rt151],
quote90 12055 110083071808 4015984393 204102246 1253870 0 0 [rt10,rt4,rt19,rt37,rt19,rt0,rt19,rt400,rt1,rt10,rt10,rt0,rt4,rt0,rt10,rt2,rt2,rt19,rt19,rt4,rt117,rt118,(161469255,1632063),rt150,rt151] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt2,rt4,rt19,rt13,rt13,rt13,rt10,rt13,rt13,rt13,rt19,rt13,rt119,rt799,rt799,rt150,rt151],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt2,rt1,rt6,rt1,rt0,rt42,rt0,rt36,rt2,rt6,rt0,rt1,rt1,rt0,rt0,rt2,rt1,rt2,rt0,rt133,rt117,rt118,rt242,rt150,rt151] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt34,rt34,rt34,rt13,rt13,rt13,rt34,rt13,rt13,rt13,rt34,rt13,rt119,rt107,rt107,rt150,rt151],
quote90 12055 110083071808 3896037913 193465038 1338867 0 0 [rt0,rt1,rt0,rt0,rt0,rt42,rt1,rt36,rt0,rt6,rt2,rt0,rt0,rt4,rt6,rt0,rt2,rt2,rt0,rt655,rt656,rt657,rt242,rt800,rt801] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt379,rt1,rt379,rt120,rt120,rt120,rt379,rt120,rt120,rt120,rt0,rt120,rt658,rt107,rt107,rt800,rt801],
quote90 7435 116982003063 137238573 202924386 1260521 0 0 [rt0,rt0,rt10,rt2,rt1,rt6,rt1,(168050766,1556904),rt0,rt0,rt0,rt2,rt2,rt2,rt1,rt0,rt0,rt0,rt1,rt2,(88540402,3083184),(131396537,2032067),(164060723,1602469),rt802,rt803] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt1,rt1,rt202,rt202,rt202,rt0,rt202,rt202,rt202,rt0,rt202,(184546372,1412734),rt804,rt804,rt802,rt803],
quote90 12055 110083071808 4472529381 193465038 1338867 0 0 [rt1,rt2,rt0,rt1,rt4,rt42,rt6,rt36,rt0,rt6,rt1,rt0,rt1,rt1,rt1,rt1,rt1,rt0,rt0,rt659,rt660,rt661,rt242,rt805,rt806] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt181,rt181,rt181,rt121,rt121,rt121,rt181,rt121,rt121,rt121,rt0,rt121,rt662,rt107,rt107,rt805,rt806],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt2,rt2,rt0,rt2,rt1,rt42,rt6,rt36,rt0,rt49,rt2,rt1,rt0,rt6,rt1,rt0,rt4,rt4,rt4,rt133,rt117,rt118,rt242,rt150,rt151] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt34,rt34,rt34,rt13,rt13,rt13,rt34,rt13,rt13,rt13,rt34,rt13,rt119,rt107,rt107,rt150,rt151],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt37,rt37,rt10,rt19,rt1,rt42,rt4,rt36,rt2,rt1,rt4,rt2,rt4,rt1,rt2,rt0,rt0,rt0,rt2,rt133,rt117,rt118,rt242,rt150,rt151] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt0,rt2,rt0,rt13,rt13,rt13,rt2,rt13,rt13,rt13,rt4,rt13,rt119,rt107,rt107,rt150,rt151]]
private theorem success : checkAll pk2_21_20_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_20_0_0 lg mn ≤ 105157639540509726 := by decide +kernel
theorem cert : Cert pk2_21_20_0_0 vx1 105157639540509726 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_20_0_0 105157639540509726 ≤ 108152836953874353 := by decide +kernel
end pk2_21_20_0_0_v

namespace pk2_21_20_16_0_v
private def lg : Ledger := ⟨vx1,vx8,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![955142664790,227314946920,23000052639,0],
vx0,
vx0,
![0,0,0,1846605013],
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,86387096111,0],
vx0,
![0,0,0,962479627],
vx74,
![23997922259001,250139620186,0,0],
![6396452386310,0,0,0],
![0,558746988654,6913385273,0],
![24615451164691,219495266894,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx6
  | some i => match i.val with
    | 1 => vx35
    | 3 => vx52
    | 4 => vx52
    | 5 => ![1909629010959,110083855006,21087697103,462456684]
    | 7 => vx6
    | 9 => vx6
    | 10 => vx6
    | 12 => ![1608657345969,110083855006,22247152440,462456684]
    | 13 => vx6
    | 15 => ![2408055385950,110083855006,21087697103,462456684]
    | 16 => ![4136422351208,183593916114,27919612915,392568034]
    | 17 => ![1800332005209,110083855006,21087697103,462456684]
    | 18 => vx6
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt0,rt2,rt1,rt2,rt601,rt0,rt395,rt1,rt49,rt4,rt0,rt1,rt0,rt6,rt0,rt2,rt1,rt1,rt647,rt648,rt649,(145828038,1814745),rt283,rt204] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt180,rt180,rt180,rt115,rt115,rt115,rt180,rt115,rt115,rt115,rt2,rt115,rt650,rt807,rt807,rt283,rt204],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt6,rt6,rt0,rt6,rt275,rt1,rt209,rt0,rt49,rt0,rt0,rt2,rt1,rt6,rt4,rt0,rt1,rt2,rt415,rt416,rt417,rt808,rt135,rt87] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt70,rt70,rt70,rt48,rt48,rt48,rt70,rt48,rt48,rt48,rt70,rt48,rt418,rt487,rt487,rt135,rt87],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt2,rt1,rt2,rt0,rt275,rt1,rt209,rt0,rt0,rt1,rt2,rt0,rt0,rt1,rt6,rt0,rt0,rt1,rt415,rt416,rt417,rt808,rt135,rt87] [rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt12,rt70,rt70,rt70,rt48,rt48,rt48,rt70,rt48,rt48,rt48,rt70,rt48,rt418,rt487,rt487,rt135,rt87],
quote90 12055 110083071808 4253300247 193465038 1338867 0 0 [rt1,rt2,rt1,rt0,rt2,rt0,rt0,rt36,rt1,rt1,rt0,rt0,rt0,rt1,rt1,rt1,rt6,rt0,rt6,rt651,rt652,rt653,rt243,rt809,rt810] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt0,rt0,rt4,rt116,rt116,rt116,rt439,rt116,rt116,rt116,rt439,rt116,rt654,rt108,rt108,rt809,rt810],
quote90 12055 110083071808 4538875574 193465038 1338867 0 0 [rt1,rt0,rt0,rt1,rt4,rt42,rt2,rt36,rt2,rt0,rt2,rt0,rt0,rt0,rt0,rt0,rt1,rt0,rt2,rt133,rt117,rt118,rt243,rt152,rt153] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt0,rt34,rt34,rt13,rt13,rt13,rt2,rt13,rt13,rt13,rt0,rt13,rt119,rt108,rt108,rt152,rt153],
quote90 12055 110083071808 4211704398 193465038 1338867 0 0 [rt0,rt0,rt1,rt2,rt0,rt42,rt2,rt36,rt0,rt1,rt2,rt2,rt2,rt2,rt1,rt0,rt1,rt1,rt0,rt133,rt117,rt118,rt243,rt152,rt153] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt34,rt34,rt34,rt13,rt13,rt13,rt2,rt13,rt13,rt13,rt0,rt13,rt119,rt108,rt108,rt152,rt153],
quote90 12055 110083071808 4684784010 193465038 1338867 0 0 [rt2,rt1,rt2,rt0,rt2,rt42,rt0,rt36,rt1,rt1,rt0,rt4,rt4,rt0,rt6,rt1,rt1,rt1,rt1,rt133,rt117,rt118,rt243,rt152,rt153] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt34,rt34,rt34,rt13,rt13,rt13,rt34,rt13,rt13,rt13,rt2,rt13,rt119,rt108,rt108,rt152,rt153],
quote90 12055 110083071808 4015984393 204102246 1253870 0 0 [rt1,rt1,rt0,rt0,rt1,rt761,rt0,rt400,rt1,rt6,rt0,rt0,rt2,rt0,rt49,rt2,rt0,rt1,rt0,rt133,rt117,rt118,(149076146,1773587),rt152,rt153] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt34,rt34,rt34,rt13,rt13,rt13,rt34,rt13,rt13,rt13,rt0,rt13,rt119,rt811,rt811,rt152,rt153],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt2,rt2,rt0,rt2,rt0,rt42,rt1,rt36,rt2,rt37,rt4,rt4,rt0,rt19,rt10,rt2,rt10,rt1,rt2,rt4,rt117,rt118,rt243,rt152,rt153] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt4,rt4,rt13,rt13,rt13,rt10,rt13,rt13,rt13,rt4,rt13,rt119,rt108,rt108,rt152,rt153],
quote90 12055 110083071808 3896037913 193465038 1338867 0 0 [rt0,rt0,rt0,rt2,rt0,rt42,rt1,rt36,rt0,rt1,rt1,rt2,rt4,rt1,rt1,rt0,rt4,rt2,rt0,rt655,rt656,rt657,rt243,rt812,rt813] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt379,rt1,rt1,rt120,rt120,rt120,rt379,rt120,rt120,rt120,rt1,rt120,rt658,rt108,rt108,rt812,rt813],
quote90 0 183593135295 0 250671290 990891 0 0 [rt2,rt0,rt10,rt2,rt0,rt1,rt2,(191230172,1357377),rt2,rt0,rt0,rt0,rt0,rt0,rt0,rt2,rt1,rt0,rt0,rt2,(86555756,3154456),(130620284,2043756),(155500224,1700227),rt814,rt815] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt1,rt4,rt1,rt345,rt345,rt345,rt0,rt345,rt345,rt345,rt1,rt345,(180409738,1446996),rt816,rt816,rt814,rt815],
quote90 12055 110083071808 4472529381 193465038 1338867 0 0 [rt0,rt1,rt1,rt0,rt2,rt42,rt0,rt36,rt0,rt49,rt4,rt1,rt6,rt0,rt1,rt2,rt0,rt2,rt2,rt659,rt660,rt661,rt243,rt817,rt818] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt181,rt181,rt181,rt121,rt121,rt121,rt181,rt121,rt121,rt121,rt181,rt121,rt662,rt108,rt108,rt817,rt818],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt4,rt0,rt0,rt2,rt6,rt42,rt6,rt36,rt1,rt0,rt1,rt4,rt2,rt0,rt1,rt2,rt0,rt2,rt1,rt133,rt117,rt118,rt243,rt152,rt153] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt34,rt34,rt34,rt13,rt13,rt13,rt34,rt13,rt13,rt13,rt0,rt13,rt119,rt108,rt108,rt152,rt153],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt10,rt4,rt10,rt10,rt2,rt42,rt0,rt36,rt4,rt2,rt4,rt0,rt4,rt0,rt2,rt1,rt2,rt2,rt4,rt133,rt117,rt118,rt243,rt152,rt153] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt34,rt34,rt2,rt13,rt13,rt13,rt0,rt13,rt13,rt13,rt0,rt13,rt119,rt108,rt108,rt152,rt153]]
private theorem success : checkAll pk2_21_20_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_20_16_0 lg mn ≤ 103924501860880564 := by decide +kernel
theorem cert : Cert pk2_21_20_16_0 vx1 103924501860880564 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_20_16_0 103924501860880564 ≤ 106919699274245191 := by decide +kernel
end pk2_21_20_16_0_v
end
end Band78A1.Early80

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

section Prof_pk2_29_1_1_0
def pk2_29_1_1_0 : Profile := ⟨HS308, ML592, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def pk2_29_1_1_0_seedTab (i : ℕ) : Mass := ML535.getD i (fun _ => 0)
private theorem pk2_29_1_1_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_1_1_0.cutWeight 0) i k = pk2_29_1_1_0_seedTab i k := running_eq_table_fast 25 (pk2_29_1_1_0.cutWeight 0) pk2_29_1_1_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_1_1_0_seedLimit_eq : pk2_29_1_1_0.seedLimit = (12340656463 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_1_1_0.cutWeight 0) pk2_29_1_1_0.history pk2_29_1_1_0_seedTab pk2_29_1_1_0_seedRun]; decide +kernel
private def pk2_29_1_1_0_pointTab (i : ℕ) : Mass := ML536.getD i (fun _ => 0)
private theorem pk2_29_1_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_1_1_0.cutWeight 2) i k = pk2_29_1_1_0_pointTab i k := running_eq_table_fast 25 (pk2_29_1_1_0.cutWeight 2) pk2_29_1_1_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_1_1_0_pointLimit_eq : pk2_29_1_1_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_1_1_0.cutWeight 2) (fun _ => pk2_29_1_1_0.initialMass) pk2_29_1_1_0_pointTab pk2_29_1_1_0_pointRun]; decide +kernel
theorem pk2_29_1_1_0_valid : pk2_29_1_1_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_1_1_0 W75 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_1_1_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_1_1_0

section Prof_pk2_29_21_0_0
def pk2_29_21_0_0 : Profile := ⟨HS309, ML593, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk2_29_21_0_0_seedTab (i : ℕ) : Mass := ML594.getD i (fun _ => 0)
private theorem pk2_29_21_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_21_0_0.cutWeight 0) i k = pk2_29_21_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_21_0_0.cutWeight 0) pk2_29_21_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_21_0_0_seedLimit_eq : pk2_29_21_0_0.seedLimit = (11115385673 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_21_0_0.cutWeight 0) pk2_29_21_0_0.history pk2_29_21_0_0_seedTab pk2_29_21_0_0_seedRun]; decide +kernel
private def pk2_29_21_0_0_pointTab (i : ℕ) : Mass := ML595.getD i (fun _ => 0)
private theorem pk2_29_21_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_21_0_0.cutWeight 2) i k = pk2_29_21_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_21_0_0.cutWeight 2) pk2_29_21_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_21_0_0_pointLimit_eq : pk2_29_21_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_21_0_0.cutWeight 2) (fun _ => pk2_29_21_0_0.initialMass) pk2_29_21_0_0_pointTab pk2_29_21_0_0_pointRun]; decide +kernel
theorem pk2_29_21_0_0_valid : pk2_29_21_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_21_0_0 W78 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_21_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_21_0_0

section Prof_pk2_29_21_5_0
def pk2_29_21_5_0 : Profile := ⟨HS310, ML596, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk2_29_21_5_0_seedTab (i : ℕ) : Mass := ML550.getD i (fun _ => 0)
private theorem pk2_29_21_5_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_21_5_0.cutWeight 0) i k = pk2_29_21_5_0_seedTab i k := running_eq_table_fast 25 (pk2_29_21_5_0.cutWeight 0) pk2_29_21_5_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_21_5_0_seedLimit_eq : pk2_29_21_5_0.seedLimit = (46999626341455 / 15177 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_21_5_0.cutWeight 0) pk2_29_21_5_0.history pk2_29_21_5_0_seedTab pk2_29_21_5_0_seedRun]; decide +kernel
private def pk2_29_21_5_0_pointTab (i : ℕ) : Mass := ML551.getD i (fun _ => 0)
private theorem pk2_29_21_5_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_21_5_0.cutWeight 2) i k = pk2_29_21_5_0_pointTab i k := running_eq_table_fast 25 (pk2_29_21_5_0.cutWeight 2) pk2_29_21_5_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_21_5_0_pointLimit_eq : pk2_29_21_5_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_21_5_0.cutWeight 2) (fun _ => pk2_29_21_5_0.initialMass) pk2_29_21_5_0_pointTab pk2_29_21_5_0_pointRun]; decide +kernel
theorem pk2_29_21_5_0_valid : pk2_29_21_5_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_21_5_0 W73 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_21_5_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_21_5_0

section Prof_pk2_29_24_0_0
def pk2_29_24_0_0 : Profile := ⟨HS311, ML597, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk2_29_24_0_0_seedTab (i : ℕ) : Mass := ML553.getD i (fun _ => 0)
private theorem pk2_29_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_0_0.cutWeight 0) i k = pk2_29_24_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_24_0_0.cutWeight 0) pk2_29_24_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_24_0_0_seedLimit_eq : pk2_29_24_0_0.seedLimit = (12520422151 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_0_0.cutWeight 0) pk2_29_24_0_0.history pk2_29_24_0_0_seedTab pk2_29_24_0_0_seedRun]; decide +kernel
private def pk2_29_24_0_0_pointTab (i : ℕ) : Mass := ML554.getD i (fun _ => 0)
private theorem pk2_29_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_0_0.cutWeight 2) i k = pk2_29_24_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_24_0_0.cutWeight 2) pk2_29_24_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_24_0_0_pointLimit_eq : pk2_29_24_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_0_0.cutWeight 2) (fun _ => pk2_29_24_0_0.initialMass) pk2_29_24_0_0_pointTab pk2_29_24_0_0_pointRun]; decide +kernel
theorem pk2_29_24_0_0_valid : pk2_29_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_24_0_0 W75 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_24_0_0

section Prof_pk2_29_24_16_0
def pk2_29_24_16_0 : Profile := ⟨HS312, ML598, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def pk2_29_24_16_0_seedTab (i : ℕ) : Mass := ML556.getD i (fun _ => 0)
private theorem pk2_29_24_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_16_0.cutWeight 0) i k = pk2_29_24_16_0_seedTab i k := running_eq_table_fast 25 (pk2_29_24_16_0.cutWeight 0) pk2_29_24_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_24_16_0_seedLimit_eq : pk2_29_24_16_0.seedLimit = (12520887421 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_16_0.cutWeight 0) pk2_29_24_16_0.history pk2_29_24_16_0_seedTab pk2_29_24_16_0_seedRun]; decide +kernel
private def pk2_29_24_16_0_pointTab (i : ℕ) : Mass := ML557.getD i (fun _ => 0)
private theorem pk2_29_24_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_16_0.cutWeight 2) i k = pk2_29_24_16_0_pointTab i k := running_eq_table_fast 25 (pk2_29_24_16_0.cutWeight 2) pk2_29_24_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_24_16_0_pointLimit_eq : pk2_29_24_16_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_16_0.cutWeight 2) (fun _ => pk2_29_24_16_0.initialMass) pk2_29_24_16_0_pointTab pk2_29_24_16_0_pointRun]; decide +kernel
theorem pk2_29_24_16_0_valid : pk2_29_24_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_24_16_0 W77 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_24_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_24_16_0

section Prof_pk2_29_24_24_0
def pk2_29_24_24_0 : Profile := ⟨HS313, ML599, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def pk2_29_24_24_0_seedTab (i : ℕ) : Mass := ML556.getD i (fun _ => 0)
private theorem pk2_29_24_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_24_0.cutWeight 0) i k = pk2_29_24_24_0_seedTab i k := running_eq_table_fast 25 (pk2_29_24_24_0.cutWeight 0) pk2_29_24_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_24_24_0_seedLimit_eq : pk2_29_24_24_0.seedLimit = (12483941929 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_24_0.cutWeight 0) pk2_29_24_24_0.history pk2_29_24_24_0_seedTab pk2_29_24_24_0_seedRun]; decide +kernel
private def pk2_29_24_24_0_pointTab (i : ℕ) : Mass := ML557.getD i (fun _ => 0)
private theorem pk2_29_24_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_24_0.cutWeight 2) i k = pk2_29_24_24_0_pointTab i k := running_eq_table_fast 25 (pk2_29_24_24_0.cutWeight 2) pk2_29_24_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_24_24_0_pointLimit_eq : pk2_29_24_24_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_24_0.cutWeight 2) (fun _ => pk2_29_24_24_0.initialMass) pk2_29_24_24_0_pointTab pk2_29_24_24_0_pointRun]; decide +kernel
theorem pk2_29_24_24_0_valid : pk2_29_24_24_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_24_24_0 W75 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_24_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_24_24_0

section Prof_pk2_29_24_8_0
def pk2_29_24_8_0 : Profile := ⟨HS314, ML600, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk2_29_24_8_0_seedTab (i : ℕ) : Mass := ML553.getD i (fun _ => 0)
private theorem pk2_29_24_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_8_0.cutWeight 0) i k = pk2_29_24_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_24_8_0.cutWeight 0) pk2_29_24_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_24_8_0_seedLimit_eq : pk2_29_24_8_0.seedLimit = (12483476659 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_8_0.cutWeight 0) pk2_29_24_8_0.history pk2_29_24_8_0_seedTab pk2_29_24_8_0_seedRun]; decide +kernel
private def pk2_29_24_8_0_pointTab (i : ℕ) : Mass := ML554.getD i (fun _ => 0)
private theorem pk2_29_24_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_8_0.cutWeight 2) i k = pk2_29_24_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_24_8_0.cutWeight 2) pk2_29_24_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_24_8_0_pointLimit_eq : pk2_29_24_8_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_8_0.cutWeight 2) (fun _ => pk2_29_24_8_0.initialMass) pk2_29_24_8_0_pointTab pk2_29_24_8_0_pointRun]; decide +kernel
theorem pk2_29_24_8_0_valid : pk2_29_24_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_24_8_0 W55 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_24_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_24_8_0

section Prof_pk2_29_25_0_0
def pk2_29_25_0_0 : Profile := ⟨HS315, ML601, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk2_29_25_0_0_seedTab (i : ℕ) : Mass := ML553.getD i (fun _ => 0)
private theorem pk2_29_25_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_0_0.cutWeight 0) i k = pk2_29_25_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_25_0_0.cutWeight 0) pk2_29_25_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_25_0_0_seedLimit_eq : pk2_29_25_0_0.seedLimit = (12390927703 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_0_0.cutWeight 0) pk2_29_25_0_0.history pk2_29_25_0_0_seedTab pk2_29_25_0_0_seedRun]; decide +kernel
private def pk2_29_25_0_0_pointTab (i : ℕ) : Mass := ML554.getD i (fun _ => 0)
private theorem pk2_29_25_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_0_0.cutWeight 2) i k = pk2_29_25_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_25_0_0.cutWeight 2) pk2_29_25_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_25_0_0_pointLimit_eq : pk2_29_25_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_0_0.cutWeight 2) (fun _ => pk2_29_25_0_0.initialMass) pk2_29_25_0_0_pointTab pk2_29_25_0_0_pointRun]; decide +kernel
theorem pk2_29_25_0_0_valid : pk2_29_25_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_25_0_0 W75 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_25_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_25_0_0

section Prof_pk2_29_25_16_0
def pk2_29_25_16_0 : Profile := ⟨HS316, ML602, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def pk2_29_25_16_0_seedTab (i : ℕ) : Mass := ML556.getD i (fun _ => 0)
private theorem pk2_29_25_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_16_0.cutWeight 0) i k = pk2_29_25_16_0_seedTab i k := running_eq_table_fast 25 (pk2_29_25_16_0.cutWeight 0) pk2_29_25_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_25_16_0_seedLimit_eq : pk2_29_25_16_0.seedLimit = (12391392973 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_16_0.cutWeight 0) pk2_29_25_16_0.history pk2_29_25_16_0_seedTab pk2_29_25_16_0_seedRun]; decide +kernel
private def pk2_29_25_16_0_pointTab (i : ℕ) : Mass := ML557.getD i (fun _ => 0)
private theorem pk2_29_25_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_16_0.cutWeight 2) i k = pk2_29_25_16_0_pointTab i k := running_eq_table_fast 25 (pk2_29_25_16_0.cutWeight 2) pk2_29_25_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_25_16_0_pointLimit_eq : pk2_29_25_16_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_16_0.cutWeight 2) (fun _ => pk2_29_25_16_0.initialMass) pk2_29_25_16_0_pointTab pk2_29_25_16_0_pointRun]; decide +kernel
theorem pk2_29_25_16_0_valid : pk2_29_25_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_25_16_0 W77 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_25_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_25_16_0

section Prof_pk2_29_25_1_0
def pk2_29_25_1_0 : Profile := ⟨HS317, ML603, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk2_29_25_1_0_seedTab (i : ℕ) : Mass := ML553.getD i (fun _ => 0)
private theorem pk2_29_25_1_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_1_0.cutWeight 0) i k = pk2_29_25_1_0_seedTab i k := running_eq_table_fast 25 (pk2_29_25_1_0.cutWeight 0) pk2_29_25_1_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_25_1_0_seedLimit_eq : pk2_29_25_1_0.seedLimit = (12303675403 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_1_0.cutWeight 0) pk2_29_25_1_0.history pk2_29_25_1_0_seedTab pk2_29_25_1_0_seedRun]; decide +kernel
private def pk2_29_25_1_0_pointTab (i : ℕ) : Mass := ML554.getD i (fun _ => 0)
private theorem pk2_29_25_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_1_0.cutWeight 2) i k = pk2_29_25_1_0_pointTab i k := running_eq_table_fast 25 (pk2_29_25_1_0.cutWeight 2) pk2_29_25_1_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_25_1_0_pointLimit_eq : pk2_29_25_1_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_1_0.cutWeight 2) (fun _ => pk2_29_25_1_0.initialMass) pk2_29_25_1_0_pointTab pk2_29_25_1_0_pointRun]; decide +kernel
theorem pk2_29_25_1_0_valid : pk2_29_25_1_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_25_1_0 W75 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_25_1_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_25_1_0

section Prof_pk2_29_25_24_0
def pk2_29_25_24_0 : Profile := ⟨HS318, ML604, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def pk2_29_25_24_0_seedTab (i : ℕ) : Mass := ML556.getD i (fun _ => 0)
private theorem pk2_29_25_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_24_0.cutWeight 0) i k = pk2_29_25_24_0_seedTab i k := running_eq_table_fast 25 (pk2_29_25_24_0.cutWeight 0) pk2_29_25_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_25_24_0_seedLimit_eq : pk2_29_25_24_0.seedLimit = (12354447481 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_24_0.cutWeight 0) pk2_29_25_24_0.history pk2_29_25_24_0_seedTab pk2_29_25_24_0_seedRun]; decide +kernel
private def pk2_29_25_24_0_pointTab (i : ℕ) : Mass := ML557.getD i (fun _ => 0)
private theorem pk2_29_25_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_24_0.cutWeight 2) i k = pk2_29_25_24_0_pointTab i k := running_eq_table_fast 25 (pk2_29_25_24_0.cutWeight 2) pk2_29_25_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_25_24_0_pointLimit_eq : pk2_29_25_24_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_24_0.cutWeight 2) (fun _ => pk2_29_25_24_0.initialMass) pk2_29_25_24_0_pointTab pk2_29_25_24_0_pointRun]; decide +kernel
theorem pk2_29_25_24_0_valid : pk2_29_25_24_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_25_24_0 W75 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_25_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_25_24_0

section Prof_pk2_29_25_25_0
def pk2_29_25_25_0 : Profile := ⟨HS319, ML605, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def pk2_29_25_25_0_seedTab (i : ℕ) : Mass := ML556.getD i (fun _ => 0)
private theorem pk2_29_25_25_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_25_0.cutWeight 0) i k = pk2_29_25_25_0_seedTab i k := running_eq_table_fast 25 (pk2_29_25_25_0.cutWeight 0) pk2_29_25_25_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_25_25_0_seedLimit_eq : pk2_29_25_25_0.seedLimit = (12267195181 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_25_0.cutWeight 0) pk2_29_25_25_0.history pk2_29_25_25_0_seedTab pk2_29_25_25_0_seedRun]; decide +kernel
private def pk2_29_25_25_0_pointTab (i : ℕ) : Mass := ML557.getD i (fun _ => 0)
private theorem pk2_29_25_25_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_25_0.cutWeight 2) i k = pk2_29_25_25_0_pointTab i k := running_eq_table_fast 25 (pk2_29_25_25_0.cutWeight 2) pk2_29_25_25_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_25_25_0_pointLimit_eq : pk2_29_25_25_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_25_0.cutWeight 2) (fun _ => pk2_29_25_25_0.initialMass) pk2_29_25_25_0_pointTab pk2_29_25_25_0_pointRun]; decide +kernel
theorem pk2_29_25_25_0_valid : pk2_29_25_25_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_25_25_0 W75 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_25_25_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_25_25_0

section Prof_pk2_29_25_8_0
def pk2_29_25_8_0 : Profile := ⟨HS320, ML606, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk2_29_25_8_0_seedTab (i : ℕ) : Mass := ML553.getD i (fun _ => 0)
private theorem pk2_29_25_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_8_0.cutWeight 0) i k = pk2_29_25_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_25_8_0.cutWeight 0) pk2_29_25_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_25_8_0_seedLimit_eq : pk2_29_25_8_0.seedLimit = (12353982211 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_8_0.cutWeight 0) pk2_29_25_8_0.history pk2_29_25_8_0_seedTab pk2_29_25_8_0_seedRun]; decide +kernel
private def pk2_29_25_8_0_pointTab (i : ℕ) : Mass := ML554.getD i (fun _ => 0)
private theorem pk2_29_25_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_8_0.cutWeight 2) i k = pk2_29_25_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_25_8_0.cutWeight 2) pk2_29_25_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_25_8_0_pointLimit_eq : pk2_29_25_8_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_8_0.cutWeight 2) (fun _ => pk2_29_25_8_0.initialMass) pk2_29_25_8_0_pointTab pk2_29_25_8_0_pointRun]; decide +kernel
theorem pk2_29_25_8_0_valid : pk2_29_25_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_25_8_0 W55 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_25_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_25_8_0

section Prof_pk2_29_28_12_0
def pk2_29_28_12_0 : Profile := ⟨HS321, ML607, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk2_29_28_12_0_seedTab (i : ℕ) : Mass := ML560.getD i (fun _ => 0)
private theorem pk2_29_28_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_28_12_0.cutWeight 0) i k = pk2_29_28_12_0_seedTab i k := running_eq_table_fast 25 (pk2_29_28_12_0.cutWeight 0) pk2_29_28_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_28_12_0_seedLimit_eq : pk2_29_28_12_0.seedLimit = (46804924038457 / 15177 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_28_12_0.cutWeight 0) pk2_29_28_12_0.history pk2_29_28_12_0_seedTab pk2_29_28_12_0_seedRun]; decide +kernel
private def pk2_29_28_12_0_pointTab (i : ℕ) : Mass := ML561.getD i (fun _ => 0)
private theorem pk2_29_28_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_28_12_0.cutWeight 2) i k = pk2_29_28_12_0_pointTab i k := running_eq_table_fast 25 (pk2_29_28_12_0.cutWeight 2) pk2_29_28_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_28_12_0_pointLimit_eq : pk2_29_28_12_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_28_12_0.cutWeight 2) (fun _ => pk2_29_28_12_0.initialMass) pk2_29_28_12_0_pointTab pk2_29_28_12_0_pointRun]; decide +kernel
theorem pk2_29_28_12_0_valid : pk2_29_28_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_28_12_0 W48 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_28_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_28_12_0

section Prof_pk2_29_28_4_0
def pk2_29_28_4_0 : Profile := ⟨HS322, ML608, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk2_29_28_4_0_seedTab (i : ℕ) : Mass := ML609.getD i (fun _ => 0)
private theorem pk2_29_28_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_28_4_0.cutWeight 0) i k = pk2_29_28_4_0_seedTab i k := running_eq_table_fast 25 (pk2_29_28_4_0.cutWeight 0) pk2_29_28_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_28_4_0_seedLimit_eq : pk2_29_28_4_0.seedLimit = (47098143253501 / 15177 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_28_4_0.cutWeight 0) pk2_29_28_4_0.history pk2_29_28_4_0_seedTab pk2_29_28_4_0_seedRun]; decide +kernel
private def pk2_29_28_4_0_pointTab (i : ℕ) : Mass := ML610.getD i (fun _ => 0)
private theorem pk2_29_28_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_28_4_0.cutWeight 2) i k = pk2_29_28_4_0_pointTab i k := running_eq_table_fast 25 (pk2_29_28_4_0.cutWeight 2) pk2_29_28_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_28_4_0_pointLimit_eq : pk2_29_28_4_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_28_4_0.cutWeight 2) (fun _ => pk2_29_28_4_0.initialMass) pk2_29_28_4_0_pointTab pk2_29_28_4_0_pointRun]; decide +kernel
theorem pk2_29_28_4_0_valid : pk2_29_28_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_28_4_0 W74 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_28_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_28_4_0

section Prof_pk2_29_28_8_0
def pk2_29_28_8_0 : Profile := ⟨HS323, ML611, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk2_29_28_8_0_seedTab (i : ℕ) : Mass := ML612.getD i (fun _ => 0)
private theorem pk2_29_28_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_28_8_0.cutWeight 0) i k = pk2_29_28_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_28_8_0.cutWeight 0) pk2_29_28_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_28_8_0_seedLimit_eq : pk2_29_28_8_0.seedLimit = (11065328123 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_28_8_0.cutWeight 0) pk2_29_28_8_0.history pk2_29_28_8_0_seedTab pk2_29_28_8_0_seedRun]; decide +kernel
private def pk2_29_28_8_0_pointTab (i : ℕ) : Mass := ML613.getD i (fun _ => 0)
private theorem pk2_29_28_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_28_8_0.cutWeight 2) i k = pk2_29_28_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_28_8_0.cutWeight 2) pk2_29_28_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_28_8_0_pointLimit_eq : pk2_29_28_8_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_28_8_0.cutWeight 2) (fun _ => pk2_29_28_8_0.initialMass) pk2_29_28_8_0_pointTab pk2_29_28_8_0_pointRun]; decide +kernel
theorem pk2_29_28_8_0_valid : pk2_29_28_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_28_8_0 W52 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_28_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_28_8_0

section Prof_pk2_29_29_0_0
def pk2_29_29_0_0 : Profile := ⟨HS324, ML614, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk2_29_29_0_0_seedTab (i : ℕ) : Mass := ML615.getD i (fun _ => 0)
private theorem pk2_29_29_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_0_0.cutWeight 0) i k = pk2_29_29_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_0_0.cutWeight 0) pk2_29_29_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_0_0_seedLimit_eq : pk2_29_29_0_0.seedLimit = (11062920335 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_0_0.cutWeight 0) pk2_29_29_0_0.history pk2_29_29_0_0_seedTab pk2_29_29_0_0_seedRun]; decide +kernel
private def pk2_29_29_0_0_pointTab (i : ℕ) : Mass := ML616.getD i (fun _ => 0)
private theorem pk2_29_29_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_0_0.cutWeight 2) i k = pk2_29_29_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_0_0.cutWeight 2) pk2_29_29_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_0_0_pointLimit_eq : pk2_29_29_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_0_0.cutWeight 2) (fun _ => pk2_29_29_0_0.initialMass) pk2_29_29_0_0_pointTab pk2_29_29_0_0_pointRun]; decide +kernel
theorem pk2_29_29_0_0_valid : pk2_29_29_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_0_0 W76 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_0_0

section Prof_pk2_29_29_12_0
def pk2_29_29_12_0 : Profile := ⟨HS325, ML617, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk2_29_29_12_0_seedTab (i : ℕ) : Mass := ML560.getD i (fun _ => 0)
private theorem pk2_29_29_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_12_0.cutWeight 0) i k = pk2_29_29_12_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_12_0.cutWeight 0) pk2_29_29_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_12_0_seedLimit_eq : pk2_29_29_12_0.seedLimit = (46586553234313 / 15177 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_12_0.cutWeight 0) pk2_29_29_12_0.history pk2_29_29_12_0_seedTab pk2_29_29_12_0_seedRun]; decide +kernel
private def pk2_29_29_12_0_pointTab (i : ℕ) : Mass := ML561.getD i (fun _ => 0)
private theorem pk2_29_29_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_12_0.cutWeight 2) i k = pk2_29_29_12_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_12_0.cutWeight 2) pk2_29_29_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_12_0_pointLimit_eq : pk2_29_29_12_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_12_0.cutWeight 2) (fun _ => pk2_29_29_12_0.initialMass) pk2_29_29_12_0_pointTab pk2_29_29_12_0_pointRun]; decide +kernel
theorem pk2_29_29_12_0_valid : pk2_29_29_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_12_0 W48 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_12_0

section Prof_pk2_29_29_13_0
def pk2_29_29_13_0 : Profile := ⟨HS326, ML618, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk2_29_29_13_0_seedTab (i : ℕ) : Mass := ML560.getD i (fun _ => 0)
private theorem pk2_29_29_13_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_13_0.cutWeight 0) i k = pk2_29_29_13_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_13_0.cutWeight 0) pk2_29_29_13_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_13_0_seedLimit_eq : pk2_29_29_13_0.seedLimit = (46439416772413 / 15177 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_13_0.cutWeight 0) pk2_29_29_13_0.history pk2_29_29_13_0_seedTab pk2_29_29_13_0_seedRun]; decide +kernel
private def pk2_29_29_13_0_pointTab (i : ℕ) : Mass := ML561.getD i (fun _ => 0)
private theorem pk2_29_29_13_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_13_0.cutWeight 2) i k = pk2_29_29_13_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_13_0.cutWeight 2) pk2_29_29_13_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_13_0_pointLimit_eq : pk2_29_29_13_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_13_0.cutWeight 2) (fun _ => pk2_29_29_13_0.initialMass) pk2_29_29_13_0_pointTab pk2_29_29_13_0_pointRun]; decide +kernel
theorem pk2_29_29_13_0_valid : pk2_29_29_13_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_13_0 W48 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_13_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_13_0

section Prof_pk2_29_29_16_0
def pk2_29_29_16_0 : Profile := ⟨HS327, ML619, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def pk2_29_29_16_0_seedTab (i : ℕ) : Mass := ML620.getD i (fun _ => 0)
private theorem pk2_29_29_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_16_0.cutWeight 0) i k = pk2_29_29_16_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_16_0.cutWeight 0) pk2_29_29_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_16_0_seedLimit_eq : pk2_29_29_16_0.seedLimit = (11063385605 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_16_0.cutWeight 0) pk2_29_29_16_0.history pk2_29_29_16_0_seedTab pk2_29_29_16_0_seedRun]; decide +kernel
private def pk2_29_29_16_0_pointTab (i : ℕ) : Mass := ML621.getD i (fun _ => 0)
private theorem pk2_29_29_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_16_0.cutWeight 2) i k = pk2_29_29_16_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_16_0.cutWeight 2) pk2_29_29_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_16_0_pointLimit_eq : pk2_29_29_16_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_16_0.cutWeight 2) (fun _ => pk2_29_29_16_0.initialMass) pk2_29_29_16_0_pointTab pk2_29_29_16_0_pointRun]; decide +kernel
theorem pk2_29_29_16_0_valid : pk2_29_29_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_16_0 W78 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_16_0

section Prof_pk2_29_29_17_0
def pk2_29_29_17_0 : Profile := ⟨HS328, ML622, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def pk2_29_29_17_0_seedTab (i : ℕ) : Mass := ML620.getD i (fun _ => 0)
private theorem pk2_29_29_17_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_17_0.cutWeight 0) i k = pk2_29_29_17_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_17_0.cutWeight 0) pk2_29_29_17_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_17_0_seedLimit_eq : pk2_29_29_17_0.seedLimit = (11034301505 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_17_0.cutWeight 0) pk2_29_29_17_0.history pk2_29_29_17_0_seedTab pk2_29_29_17_0_seedRun]; decide +kernel
private def pk2_29_29_17_0_pointTab (i : ℕ) : Mass := ML621.getD i (fun _ => 0)
private theorem pk2_29_29_17_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_17_0.cutWeight 2) i k = pk2_29_29_17_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_17_0.cutWeight 2) pk2_29_29_17_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_17_0_pointLimit_eq : pk2_29_29_17_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_17_0.cutWeight 2) (fun _ => pk2_29_29_17_0.initialMass) pk2_29_29_17_0_pointTab pk2_29_29_17_0_pointRun]; decide +kernel
theorem pk2_29_29_17_0_valid : pk2_29_29_17_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_17_0 W78 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_17_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_17_0

section Prof_pk2_29_29_1_0
def pk2_29_29_1_0 : Profile := ⟨HS329, ML623, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk2_29_29_1_0_seedTab (i : ℕ) : Mass := ML615.getD i (fun _ => 0)
private theorem pk2_29_29_1_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_1_0.cutWeight 0) i k = pk2_29_29_1_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_1_0.cutWeight 0) pk2_29_29_1_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_1_0_seedLimit_eq : pk2_29_29_1_0.seedLimit = (11033836235 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_1_0.cutWeight 0) pk2_29_29_1_0.history pk2_29_29_1_0_seedTab pk2_29_29_1_0_seedRun]; decide +kernel
private def pk2_29_29_1_0_pointTab (i : ℕ) : Mass := ML616.getD i (fun _ => 0)
private theorem pk2_29_29_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_1_0.cutWeight 2) i k = pk2_29_29_1_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_1_0.cutWeight 2) pk2_29_29_1_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_1_0_pointLimit_eq : pk2_29_29_1_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_1_0.cutWeight 2) (fun _ => pk2_29_29_1_0.initialMass) pk2_29_29_1_0_pointTab pk2_29_29_1_0_pointRun]; decide +kernel
theorem pk2_29_29_1_0_valid : pk2_29_29_1_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_1_0 W76 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_1_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_1_0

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

section Prof_pk2_29_29_20_0
def pk2_29_29_20_0 : Profile := ⟨HS330, ML624, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def pk2_29_29_20_0_seedTab (i : ℕ) : Mass := ML625.getD i (fun _ => 0)
private theorem pk2_29_29_20_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_20_0.cutWeight 0) i k = pk2_29_29_20_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_20_0.cutWeight 0) pk2_29_29_20_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_20_0_seedLimit_eq : pk2_29_29_20_0.seedLimit = (46882126250287 / 15177 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_20_0.cutWeight 0) pk2_29_29_20_0.history pk2_29_29_20_0_seedTab pk2_29_29_20_0_seedRun]; decide +kernel
private def pk2_29_29_20_0_pointTab (i : ℕ) : Mass := ML626.getD i (fun _ => 0)
private theorem pk2_29_29_20_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_20_0.cutWeight 2) i k = pk2_29_29_20_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_20_0.cutWeight 2) pk2_29_29_20_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_20_0_pointLimit_eq : pk2_29_29_20_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_20_0.cutWeight 2) (fun _ => pk2_29_29_20_0.initialMass) pk2_29_29_20_0_pointTab pk2_29_29_20_0_pointRun]; decide +kernel
theorem pk2_29_29_20_0_valid : pk2_29_29_20_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_20_0 W79 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_20_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_20_0

section Prof_pk2_29_29_21_0
def pk2_29_29_21_0 : Profile := ⟨HS331, ML627, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def pk2_29_29_21_0_seedTab (i : ℕ) : Mass := ML625.getD i (fun _ => 0)
private theorem pk2_29_29_21_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_21_0.cutWeight 0) i k = pk2_29_29_21_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_21_0.cutWeight 0) pk2_29_29_21_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_21_0_seedLimit_eq : pk2_29_29_21_0.seedLimit = (46734989788387 / 15177 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_21_0.cutWeight 0) pk2_29_29_21_0.history pk2_29_29_21_0_seedTab pk2_29_29_21_0_seedRun]; decide +kernel
private def pk2_29_29_21_0_pointTab (i : ℕ) : Mass := ML626.getD i (fun _ => 0)
private theorem pk2_29_29_21_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_21_0.cutWeight 2) i k = pk2_29_29_21_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_21_0.cutWeight 2) pk2_29_29_21_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_21_0_pointLimit_eq : pk2_29_29_21_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_21_0.cutWeight 2) (fun _ => pk2_29_29_21_0.initialMass) pk2_29_29_21_0_pointTab pk2_29_29_21_0_pointRun]; decide +kernel
theorem pk2_29_29_21_0_valid : pk2_29_29_21_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_21_0 W79 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_21_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_21_0

section Prof_pk2_29_29_24_0
def pk2_29_29_24_0 : Profile := ⟨HS332, ML628, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def pk2_29_29_24_0_seedTab (i : ℕ) : Mass := ML563.getD i (fun _ => 0)
private theorem pk2_29_29_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_24_0.cutWeight 0) i k = pk2_29_29_24_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_24_0.cutWeight 0) pk2_29_29_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_24_0_seedLimit_eq : pk2_29_29_24_0.seedLimit = (11022628577 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_24_0.cutWeight 0) pk2_29_29_24_0.history pk2_29_29_24_0_seedTab pk2_29_29_24_0_seedRun]; decide +kernel
private def pk2_29_29_24_0_pointTab (i : ℕ) : Mass := ML564.getD i (fun _ => 0)
private theorem pk2_29_29_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_24_0.cutWeight 2) i k = pk2_29_29_24_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_24_0.cutWeight 2) pk2_29_29_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_24_0_pointLimit_eq : pk2_29_29_24_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_24_0.cutWeight 2) (fun _ => pk2_29_29_24_0.initialMass) pk2_29_29_24_0_pointTab pk2_29_29_24_0_pointRun]; decide +kernel
theorem pk2_29_29_24_0_valid : pk2_29_29_24_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_24_0 W76 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_24_0

section Prof_pk2_29_29_25_0
def pk2_29_29_25_0 : Profile := ⟨HS333, ML629, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def pk2_29_29_25_0_seedTab (i : ℕ) : Mass := ML563.getD i (fun _ => 0)
private theorem pk2_29_29_25_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_25_0.cutWeight 0) i k = pk2_29_29_25_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_25_0.cutWeight 0) pk2_29_29_25_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_25_0_seedLimit_eq : pk2_29_29_25_0.seedLimit = (10993544477 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_25_0.cutWeight 0) pk2_29_29_25_0.history pk2_29_29_25_0_seedTab pk2_29_29_25_0_seedRun]; decide +kernel
private def pk2_29_29_25_0_pointTab (i : ℕ) : Mass := ML564.getD i (fun _ => 0)
private theorem pk2_29_29_25_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_25_0.cutWeight 2) i k = pk2_29_29_25_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_25_0.cutWeight 2) pk2_29_29_25_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_25_0_pointLimit_eq : pk2_29_29_25_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_25_0.cutWeight 2) (fun _ => pk2_29_29_25_0.initialMass) pk2_29_29_25_0_pointTab pk2_29_29_25_0_pointRun]; decide +kernel
theorem pk2_29_29_25_0_valid : pk2_29_29_25_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_25_0 W76 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_25_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_25_0

section Prof_pk2_29_29_28_0
def pk2_29_29_28_0 : Profile := ⟨HS334, ML630, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def pk2_29_29_28_0_seedTab (i : ℕ) : Mass := ML566.getD i (fun _ => 0)
private theorem pk2_29_29_28_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_28_0.cutWeight 0) i k = pk2_29_29_28_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_28_0.cutWeight 0) pk2_29_29_28_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_28_0_seedLimit_eq : pk2_29_29_28_0.seedLimit = (46588907035243 / 15177 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_28_0.cutWeight 0) pk2_29_29_28_0.history pk2_29_29_28_0_seedTab pk2_29_29_28_0_seedRun]; decide +kernel
private def pk2_29_29_28_0_pointTab (i : ℕ) : Mass := ML567.getD i (fun _ => 0)
private theorem pk2_29_29_28_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_28_0.cutWeight 2) i k = pk2_29_29_28_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_28_0.cutWeight 2) pk2_29_29_28_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_28_0_pointLimit_eq : pk2_29_29_28_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_28_0.cutWeight 2) (fun _ => pk2_29_29_28_0.initialMass) pk2_29_29_28_0_pointTab pk2_29_29_28_0_pointRun]; decide +kernel
theorem pk2_29_29_28_0_valid : pk2_29_29_28_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_28_0 W74 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_28_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_28_0

section Prof_pk2_29_29_29_0
def pk2_29_29_29_0 : Profile := ⟨HS335, ML631, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def pk2_29_29_29_0_seedTab (i : ℕ) : Mass := ML566.getD i (fun _ => 0)
private theorem pk2_29_29_29_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_29_0.cutWeight 0) i k = pk2_29_29_29_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_29_0.cutWeight 0) pk2_29_29_29_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_29_0_seedLimit_eq : pk2_29_29_29_0.seedLimit = (46441770573343 / 15177 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_29_0.cutWeight 0) pk2_29_29_29_0.history pk2_29_29_29_0_seedTab pk2_29_29_29_0_seedRun]; decide +kernel
private def pk2_29_29_29_0_pointTab (i : ℕ) : Mass := ML567.getD i (fun _ => 0)
private theorem pk2_29_29_29_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_29_0.cutWeight 2) i k = pk2_29_29_29_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_29_0.cutWeight 2) pk2_29_29_29_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_29_0_pointLimit_eq : pk2_29_29_29_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_29_0.cutWeight 2) (fun _ => pk2_29_29_29_0.initialMass) pk2_29_29_29_0_pointTab pk2_29_29_29_0_pointRun]; decide +kernel
theorem pk2_29_29_29_0_valid : pk2_29_29_29_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_29_0 W74 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_29_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_29_0

section Prof_pk2_29_29_4_0
def pk2_29_29_4_0 : Profile := ⟨HS336, ML632, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk2_29_29_4_0_seedTab (i : ℕ) : Mass := ML609.getD i (fun _ => 0)
private theorem pk2_29_29_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_4_0.cutWeight 0) i k = pk2_29_29_4_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_4_0.cutWeight 0) pk2_29_29_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_4_0_seedLimit_eq : pk2_29_29_4_0.seedLimit = (46879772449357 / 15177 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_4_0.cutWeight 0) pk2_29_29_4_0.history pk2_29_29_4_0_seedTab pk2_29_29_4_0_seedRun]; decide +kernel
private def pk2_29_29_4_0_pointTab (i : ℕ) : Mass := ML610.getD i (fun _ => 0)
private theorem pk2_29_29_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_4_0.cutWeight 2) i k = pk2_29_29_4_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_4_0.cutWeight 2) pk2_29_29_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_4_0_pointLimit_eq : pk2_29_29_4_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_4_0.cutWeight 2) (fun _ => pk2_29_29_4_0.initialMass) pk2_29_29_4_0_pointTab pk2_29_29_4_0_pointRun]; decide +kernel
theorem pk2_29_29_4_0_valid : pk2_29_29_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_4_0 W74 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_4_0

section Prof_pk2_29_29_5_0
def pk2_29_29_5_0 : Profile := ⟨HS337, ML633, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk2_29_29_5_0_seedTab (i : ℕ) : Mass := ML609.getD i (fun _ => 0)
private theorem pk2_29_29_5_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_5_0.cutWeight 0) i k = pk2_29_29_5_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_5_0.cutWeight 0) pk2_29_29_5_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_5_0_seedLimit_eq : pk2_29_29_5_0.seedLimit = (46732635987457 / 15177 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_5_0.cutWeight 0) pk2_29_29_5_0.history pk2_29_29_5_0_seedTab pk2_29_29_5_0_seedRun]; decide +kernel
private def pk2_29_29_5_0_pointTab (i : ℕ) : Mass := ML610.getD i (fun _ => 0)
private theorem pk2_29_29_5_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_5_0.cutWeight 2) i k = pk2_29_29_5_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_5_0.cutWeight 2) pk2_29_29_5_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_5_0_pointLimit_eq : pk2_29_29_5_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_5_0.cutWeight 2) (fun _ => pk2_29_29_5_0.initialMass) pk2_29_29_5_0_pointTab pk2_29_29_5_0_pointRun]; decide +kernel
theorem pk2_29_29_5_0_valid : pk2_29_29_5_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_5_0 W74 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_5_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_5_0

section Prof_pk2_29_29_8_0
def pk2_29_29_8_0 : Profile := ⟨HS338, ML634, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk2_29_29_8_0_seedTab (i : ℕ) : Mass := ML612.getD i (fun _ => 0)
private theorem pk2_29_29_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_8_0.cutWeight 0) i k = pk2_29_29_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_8_0.cutWeight 0) pk2_29_29_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_8_0_seedLimit_eq : pk2_29_29_8_0.seedLimit = (11022163307 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_8_0.cutWeight 0) pk2_29_29_8_0.history pk2_29_29_8_0_seedTab pk2_29_29_8_0_seedRun]; decide +kernel
private def pk2_29_29_8_0_pointTab (i : ℕ) : Mass := ML613.getD i (fun _ => 0)
private theorem pk2_29_29_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_8_0.cutWeight 2) i k = pk2_29_29_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_8_0.cutWeight 2) pk2_29_29_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_8_0_pointLimit_eq : pk2_29_29_8_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_8_0.cutWeight 2) (fun _ => pk2_29_29_8_0.initialMass) pk2_29_29_8_0_pointTab pk2_29_29_8_0_pointRun]; decide +kernel
theorem pk2_29_29_8_0_valid : pk2_29_29_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_8_0 W52 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_8_0

section Prof_pk2_29_29_9_0
def pk2_29_29_9_0 : Profile := ⟨HS339, ML635, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk2_29_29_9_0_seedTab (i : ℕ) : Mass := ML612.getD i (fun _ => 0)
private theorem pk2_29_29_9_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_9_0.cutWeight 0) i k = pk2_29_29_9_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_9_0.cutWeight 0) pk2_29_29_9_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_9_0_seedLimit_eq : pk2_29_29_9_0.seedLimit = (10993079207 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_9_0.cutWeight 0) pk2_29_29_9_0.history pk2_29_29_9_0_seedTab pk2_29_29_9_0_seedRun]; decide +kernel
private def pk2_29_29_9_0_pointTab (i : ℕ) : Mass := ML613.getD i (fun _ => 0)
private theorem pk2_29_29_9_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_9_0.cutWeight 2) i k = pk2_29_29_9_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_9_0.cutWeight 2) pk2_29_29_9_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_9_0_pointLimit_eq : pk2_29_29_9_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_9_0.cutWeight 2) (fun _ => pk2_29_29_9_0.initialMass) pk2_29_29_9_0_pointTab pk2_29_29_9_0_pointRun]; decide +kernel
theorem pk2_29_29_9_0_valid : pk2_29_29_9_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_9_0 W52 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_9_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_9_0

section Prof_pk2_29_4_0_0
def pk2_29_4_0_0 : Profile := ⟨HS340, ML636, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def pk2_29_4_0_0_seedTab (i : ℕ) : Mass := ML637.getD i (fun _ => 0)
private theorem pk2_29_4_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_4_0_0.cutWeight 0) i k = pk2_29_4_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_4_0_0.cutWeight 0) pk2_29_4_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_4_0_0_seedLimit_eq : pk2_29_4_0_0.seedLimit = (11157606755 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_4_0_0.cutWeight 0) pk2_29_4_0_0.history pk2_29_4_0_0_seedTab pk2_29_4_0_0_seedRun]; decide +kernel
private def pk2_29_4_0_0_pointTab (i : ℕ) : Mass := ML638.getD i (fun _ => 0)
private theorem pk2_29_4_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_4_0_0.cutWeight 2) i k = pk2_29_4_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_4_0_0.cutWeight 2) pk2_29_4_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_4_0_0_pointLimit_eq : pk2_29_4_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_4_0_0.cutWeight 2) (fun _ => pk2_29_4_0_0.initialMass) pk2_29_4_0_0_pointTab pk2_29_4_0_0_pointRun]; decide +kernel
theorem pk2_29_4_0_0_valid : pk2_29_4_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_4_0_0 W76 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_4_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_4_0_0

section Prof_pk2_29_4_4_0
def pk2_29_4_4_0 : Profile := ⟨HS341, ML639, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def pk2_29_4_4_0_seedTab (i : ℕ) : Mass := ML640.getD i (fun _ => 0)
private theorem pk2_29_4_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_4_4_0.cutWeight 0) i k = pk2_29_4_4_0_seedTab i k := running_eq_table_fast 25 (pk2_29_4_4_0.cutWeight 0) pk2_29_4_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_4_4_0_seedLimit_eq : pk2_29_4_4_0.seedLimit = (47360359257193 / 15177 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_4_4_0.cutWeight 0) pk2_29_4_4_0.history pk2_29_4_4_0_seedTab pk2_29_4_4_0_seedRun]; decide +kernel
private def pk2_29_4_4_0_pointTab (i : ℕ) : Mass := ML641.getD i (fun _ => 0)
private theorem pk2_29_4_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_4_4_0.cutWeight 2) i k = pk2_29_4_4_0_pointTab i k := running_eq_table_fast 25 (pk2_29_4_4_0.cutWeight 2) pk2_29_4_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_4_4_0_pointLimit_eq : pk2_29_4_4_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_4_4_0.cutWeight 2) (fun _ => pk2_29_4_4_0.initialMass) pk2_29_4_4_0_pointTab pk2_29_4_4_0_pointRun]; decide +kernel
theorem pk2_29_4_4_0_valid : pk2_29_4_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_4_4_0 W73 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_4_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_4_4_0

section Prof_pk2_29_5_0_0
def pk2_29_5_0_0 : Profile := ⟨HS342, ML642, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def pk2_29_5_0_0_seedTab (i : ℕ) : Mass := ML637.getD i (fun _ => 0)
private theorem pk2_29_5_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_5_0_0.cutWeight 0) i k = pk2_29_5_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_5_0_0.cutWeight 0) pk2_29_5_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_5_0_0_seedLimit_eq : pk2_29_5_0_0.seedLimit = (11114441939 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_5_0_0.cutWeight 0) pk2_29_5_0_0.history pk2_29_5_0_0_seedTab pk2_29_5_0_0_seedRun]; decide +kernel
private def pk2_29_5_0_0_pointTab (i : ℕ) : Mass := ML638.getD i (fun _ => 0)
private theorem pk2_29_5_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_5_0_0.cutWeight 2) i k = pk2_29_5_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_5_0_0.cutWeight 2) pk2_29_5_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_5_0_0_pointLimit_eq : pk2_29_5_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_5_0_0.cutWeight 2) (fun _ => pk2_29_5_0_0.initialMass) pk2_29_5_0_0_pointTab pk2_29_5_0_0_pointRun]; decide +kernel
theorem pk2_29_5_0_0_valid : pk2_29_5_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_5_0_0 W76 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_5_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_5_0_0

section Prof_pk2_29_5_4_0
def pk2_29_5_4_0 : Profile := ⟨HS343, ML643, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def pk2_29_5_4_0_seedTab (i : ℕ) : Mass := ML640.getD i (fun _ => 0)
private theorem pk2_29_5_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_5_4_0.cutWeight 0) i k = pk2_29_5_4_0_seedTab i k := running_eq_table_fast 25 (pk2_29_5_4_0.cutWeight 0) pk2_29_5_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_5_4_0_seedLimit_eq : pk2_29_5_4_0.seedLimit = (47141988453049 / 15177 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_5_4_0.cutWeight 0) pk2_29_5_4_0.history pk2_29_5_4_0_seedTab pk2_29_5_4_0_seedRun]; decide +kernel
private def pk2_29_5_4_0_pointTab (i : ℕ) : Mass := ML641.getD i (fun _ => 0)
private theorem pk2_29_5_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_5_4_0.cutWeight 2) i k = pk2_29_5_4_0_pointTab i k := running_eq_table_fast 25 (pk2_29_5_4_0.cutWeight 2) pk2_29_5_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_5_4_0_pointLimit_eq : pk2_29_5_4_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_5_4_0.cutWeight 2) (fun _ => pk2_29_5_4_0.initialMass) pk2_29_5_4_0_pointTab pk2_29_5_4_0_pointRun]; decide +kernel
theorem pk2_29_5_4_0_valid : pk2_29_5_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_5_4_0 W73 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_5_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_5_4_0

section Prof_pk2_29_8_0_0
def pk2_29_8_0_0 : Profile := ⟨HS344, ML644, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def pk2_29_8_0_0_seedTab (i : ℕ) : Mass := ML569.getD i (fun _ => 0)
private theorem pk2_29_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_8_0_0.cutWeight 0) i k = pk2_29_8_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_8_0_0.cutWeight 0) pk2_29_8_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_8_0_0_seedLimit_eq : pk2_29_8_0_0.seedLimit = (12519478417 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_8_0_0.cutWeight 0) pk2_29_8_0_0.history pk2_29_8_0_0_seedTab pk2_29_8_0_0_seedRun]; decide +kernel
private def pk2_29_8_0_0_pointTab (i : ℕ) : Mass := ML570.getD i (fun _ => 0)
private theorem pk2_29_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_8_0_0.cutWeight 2) i k = pk2_29_8_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_8_0_0.cutWeight 2) pk2_29_8_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_8_0_0_pointLimit_eq : pk2_29_8_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_8_0_0.cutWeight 2) (fun _ => pk2_29_8_0_0.initialMass) pk2_29_8_0_0_pointTab pk2_29_8_0_0_pointRun]; decide +kernel
theorem pk2_29_8_0_0_valid : pk2_29_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_8_0_0 W75 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_8_0_0

section Prof_pk2_29_8_8_0
def pk2_29_8_8_0 : Profile := ⟨HS345, ML645, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def pk2_29_8_8_0_seedTab (i : ℕ) : Mass := ML569.getD i (fun _ => 0)
private theorem pk2_29_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_8_8_0.cutWeight 0) i k = pk2_29_8_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_8_8_0.cutWeight 0) pk2_29_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_8_8_0_seedLimit_eq : pk2_29_8_8_0.seedLimit = (12482532925 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_8_8_0.cutWeight 0) pk2_29_8_8_0.history pk2_29_8_8_0_seedTab pk2_29_8_8_0_seedRun]; decide +kernel
private def pk2_29_8_8_0_pointTab (i : ℕ) : Mass := ML570.getD i (fun _ => 0)
private theorem pk2_29_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_8_8_0.cutWeight 2) i k = pk2_29_8_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_8_8_0.cutWeight 2) pk2_29_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_8_8_0_pointLimit_eq : pk2_29_8_8_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_8_8_0.cutWeight 2) (fun _ => pk2_29_8_8_0.initialMass) pk2_29_8_8_0_pointTab pk2_29_8_8_0_pointRun]; decide +kernel
theorem pk2_29_8_8_0_valid : pk2_29_8_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_8_8_0 W55 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_8_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_8_8_0

section Prof_pk2_29_9_0_0
def pk2_29_9_0_0 : Profile := ⟨HS346, ML646, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def pk2_29_9_0_0_seedTab (i : ℕ) : Mass := ML569.getD i (fun _ => 0)
private theorem pk2_29_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_9_0_0.cutWeight 0) i k = pk2_29_9_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_9_0_0.cutWeight 0) pk2_29_9_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_9_0_0_seedLimit_eq : pk2_29_9_0_0.seedLimit = (12389983969 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_9_0_0.cutWeight 0) pk2_29_9_0_0.history pk2_29_9_0_0_seedTab pk2_29_9_0_0_seedRun]; decide +kernel
private def pk2_29_9_0_0_pointTab (i : ℕ) : Mass := ML570.getD i (fun _ => 0)
private theorem pk2_29_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_9_0_0.cutWeight 2) i k = pk2_29_9_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_9_0_0.cutWeight 2) pk2_29_9_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_9_0_0_pointLimit_eq : pk2_29_9_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_9_0_0.cutWeight 2) (fun _ => pk2_29_9_0_0.initialMass) pk2_29_9_0_0_pointTab pk2_29_9_0_0_pointRun]; decide +kernel
theorem pk2_29_9_0_0_valid : pk2_29_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_9_0_0 W75 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_9_0_0

section Prof_pk2_29_9_1_0
def pk2_29_9_1_0 : Profile := ⟨HS347, ML647, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def pk2_29_9_1_0_seedTab (i : ℕ) : Mass := ML569.getD i (fun _ => 0)
private theorem pk2_29_9_1_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_9_1_0.cutWeight 0) i k = pk2_29_9_1_0_seedTab i k := running_eq_table_fast 25 (pk2_29_9_1_0.cutWeight 0) pk2_29_9_1_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_9_1_0_seedLimit_eq : pk2_29_9_1_0.seedLimit = (12302731669 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_9_1_0.cutWeight 0) pk2_29_9_1_0.history pk2_29_9_1_0_seedTab pk2_29_9_1_0_seedRun]; decide +kernel
private def pk2_29_9_1_0_pointTab (i : ℕ) : Mass := ML570.getD i (fun _ => 0)
private theorem pk2_29_9_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_9_1_0.cutWeight 2) i k = pk2_29_9_1_0_pointTab i k := running_eq_table_fast 25 (pk2_29_9_1_0.cutWeight 2) pk2_29_9_1_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_9_1_0_pointLimit_eq : pk2_29_9_1_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_9_1_0.cutWeight 2) (fun _ => pk2_29_9_1_0.initialMass) pk2_29_9_1_0_pointTab pk2_29_9_1_0_pointRun]; decide +kernel
theorem pk2_29_9_1_0_valid : pk2_29_9_1_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_9_1_0 W75 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_9_1_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_9_1_0

section Prof_pk2_29_9_8_0
def pk2_29_9_8_0 : Profile := ⟨HS348, ML648, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def pk2_29_9_8_0_seedTab (i : ℕ) : Mass := ML569.getD i (fun _ => 0)
private theorem pk2_29_9_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_9_8_0.cutWeight 0) i k = pk2_29_9_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_9_8_0.cutWeight 0) pk2_29_9_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_9_8_0_seedLimit_eq : pk2_29_9_8_0.seedLimit = (12353038477 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_9_8_0.cutWeight 0) pk2_29_9_8_0.history pk2_29_9_8_0_seedTab pk2_29_9_8_0_seedRun]; decide +kernel
private def pk2_29_9_8_0_pointTab (i : ℕ) : Mass := ML570.getD i (fun _ => 0)
private theorem pk2_29_9_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_9_8_0.cutWeight 2) i k = pk2_29_9_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_9_8_0.cutWeight 2) pk2_29_9_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_9_8_0_pointLimit_eq : pk2_29_9_8_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_9_8_0.cutWeight 2) (fun _ => pk2_29_9_8_0.initialMass) pk2_29_9_8_0_pointTab pk2_29_9_8_0_pointRun]; decide +kernel
theorem pk2_29_9_8_0_valid : pk2_29_9_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_9_8_0 W55 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_9_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_9_8_0

section Prof_pk2_4_0_0_0
def pk2_4_0_0_0 : Profile := ⟨HS349, ML649, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def pk2_4_0_0_0_seedTab (i : ℕ) : Mass := ML650.getD i (fun _ => 0)
private theorem pk2_4_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_4_0_0_0.cutWeight 0) i k = pk2_4_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_4_0_0_0.cutWeight 0) pk2_4_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_4_0_0_0_seedLimit_eq : pk2_4_0_0_0.seedLimit = (12967428619 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_4_0_0_0.cutWeight 0) pk2_4_0_0_0.history pk2_4_0_0_0_seedTab pk2_4_0_0_0_seedRun]; decide +kernel
private def pk2_4_0_0_0_pointTab (i : ℕ) : Mass := ML651.getD i (fun _ => 0)
private theorem pk2_4_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_4_0_0_0.cutWeight 2) i k = pk2_4_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_4_0_0_0.cutWeight 2) pk2_4_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_4_0_0_0_pointLimit_eq : pk2_4_0_0_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_4_0_0_0.cutWeight 2) (fun _ => pk2_4_0_0_0.initialMass) pk2_4_0_0_0_pointTab pk2_4_0_0_0_pointRun]; decide +kernel
theorem pk2_4_0_0_0_valid : pk2_4_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_4_0_0_0 W80 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_4_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_4_0_0_0

section Prof_pk2_4_4_0_0
def pk2_4_4_0_0 : Profile := ⟨HS350, ML652, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def pk2_4_4_0_0_seedTab (i : ℕ) : Mass := ML653.getD i (fun _ => 0)
private theorem pk2_4_4_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_4_4_0_0.cutWeight 0) i k = pk2_4_4_0_0_seedTab i k := running_eq_table_fast 25 (pk2_4_4_0_0.cutWeight 0) pk2_4_4_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_4_4_0_0_seedLimit_eq : pk2_4_4_0_0.seedLimit = (11441581562 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_4_4_0_0.cutWeight 0) pk2_4_4_0_0.history pk2_4_4_0_0_seedTab pk2_4_4_0_0_seedRun]; decide +kernel
private def pk2_4_4_0_0_pointTab (i : ℕ) : Mass := ML654.getD i (fun _ => 0)
private theorem pk2_4_4_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_4_4_0_0.cutWeight 2) i k = pk2_4_4_0_0_pointTab i k := running_eq_table_fast 25 (pk2_4_4_0_0.cutWeight 2) pk2_4_4_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_4_4_0_0_pointLimit_eq : pk2_4_4_0_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_4_4_0_0.cutWeight 2) (fun _ => pk2_4_4_0_0.initialMass) pk2_4_4_0_0_pointTab pk2_4_4_0_0_pointRun]; decide +kernel
theorem pk2_4_4_0_0_valid : pk2_4_4_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_4_4_0_0 W81 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_4_4_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_4_4_0_0

section Prof_pk2_5_0_0_0
def pk2_5_0_0_0 : Profile := ⟨HS351, ML655, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def pk2_5_0_0_0_seedTab (i : ℕ) : Mass := ML650.getD i (fun _ => 0)
private theorem pk2_5_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_5_0_0_0.cutWeight 0) i k = pk2_5_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_5_0_0_0.cutWeight 0) pk2_5_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_5_0_0_0_seedLimit_eq : pk2_5_0_0_0.seedLimit = (12804109711 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_5_0_0_0.cutWeight 0) pk2_5_0_0_0.history pk2_5_0_0_0_seedTab pk2_5_0_0_0_seedRun]; decide +kernel
private def pk2_5_0_0_0_pointTab (i : ℕ) : Mass := ML651.getD i (fun _ => 0)
private theorem pk2_5_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_5_0_0_0.cutWeight 2) i k = pk2_5_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_5_0_0_0.cutWeight 2) pk2_5_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_5_0_0_0_pointLimit_eq : pk2_5_0_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_5_0_0_0.cutWeight 2) (fun _ => pk2_5_0_0_0.initialMass) pk2_5_0_0_0_pointTab pk2_5_0_0_0_pointRun]; decide +kernel
theorem pk2_5_0_0_0_valid : pk2_5_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_5_0_0_0 W82 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_5_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_5_0_0_0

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
private def vx2:Vec:=![1084449304248,96917869424,19167021195,511241705]
private def vx3:Vec:=![2100982432599,120120187074,22681078041,428172470]
private def vx4:Vec:=![1274378048633,64777183808,9030107129,236839137]
private def vx5:Vec:=![1084449304248,96917869424,19167021301,511240894]
private def vx6:Vec:=![1084449304248,96917869424,19167021124,511242024]
private def vx7:Vec:=![1084449304248,96917869424,19167021195,511242021]
private def vx8:Vec:=![1608657345968,110083855006,21087697274,462457881]
private def vx9:Vec:=![1608657345969,110083855006,21087697273,462457575]
private def vx10:Vec:=![1608657345968,110083855006,21087697273,462457872]
private def vx11:Vec:=![2100982539383,120120187074,22681078244,428171946]
private def vx12:Vec:=![2100982432599,120120238504,22681078243,428171741]
private def vx13:Vec:=![819854348243,54481825271,7374171184,283150308]
private def vx14:Vec:=![2100982432599,120120187074,22681078353,428171374]
private def vx15:Vec:=![2100982558884,120120187074,22681078007,428171391]
private def vx16:Vec:=![1084449304248,96917869424,19167021099,511241399]
private def vx17:Vec:=![2100982558884,120120187074,22681078008,428171391]
private def vx18:Vec:=![1608657269209,110083855006,21087696757,462457846]
private def vx19:Vec:=![343931239283,40709889848,5378091280,350476357]
private def vx20:Vec:=![1084449304248,96917869424,19167021067,511240894]
private def vx21:Vec:=![2100982432600,120120187074,22681077790,428171521]
private def vx22:Vec:=![0,0,0,1572034737]
private def vx23:Vec:=![1084449304248,96917869424,19167021195,511242020]
private def vx24:Vec:=![1608657345968,110083855006,21087696737,462456684]
private def vx25:Vec:=![0,13651916129,6478757368,0]
private def vx26:Vec:=![0,0,0,1475541057]
private def vx27:Vec:=![14552685066310,0,0,0]
private def vx28:Vec:=![585363813150,51513487353,11046669243,249721356]
private def vx29:Vec:=![1608657345969,110083855006,21087696722,462456684]
private def vx30:Vec:=![1608657345968,110083855006,21087696722,462456684]
private def vx31:Vec:=![2100982539384,120120187074,22681078244,428171946]
private def vx32:Vec:=![16624797967360,0,0,0]
private def vx33:Vec:=![2934299073599,120120187074,22681078243,428171374]
private def vx34:Vec:=![0,10613328139,5258220766,0]
private def vx35:Vec:=![0,71133794988,0,0]
private def vx36:Vec:=![343931239282,40709889848,5378091280,350476357]
private def vx37:Vec:=![0,12056752479,5598054239,0]
private def vx38:Vec:=![24615451164691,0,0,0]
private def vx39:Vec:=![0,101758299201,0,0]
private def vx40:Vec:=![24615451164690,229790625432,0,0]
private def vx41:Vec:=![635935335965,51513242366,12004901820,249721137]
private def vx42:Vec:=![585363808968,51513487353,11046669295,249721863]
private def vx43:Vec:=![2100982432599,120120187074,22681077790,428171521]
private def vx44:Vec:=![585363822991,51513468655,11046669605,249721459]
private def vx45:Vec:=![585363808968,51513487354,11046669605,249722208]
private def vx46:Vec:=![32096558840,4100793499,1886679773,0]
private def vx47:Vec:=![1608657269209,110083855006,21087696757,462457113]
private def vx48:Vec:=![0,0,0,2271037592]
private def vx49:Vec:=![585363814151,51513468655,11046669328,249721890]
private def vx50:Vec:=![585363808968,51513496085,11046669287,249721453]
private def vx51:Vec:=![585363822991,51513496085,11046669361,249721459]
private def vx52:Vec:=![1608657345968,110083972066,21087697116,462457558]
private def vx53:Vec:=![17700784218660,0,0,0]
private def vx54:Vec:=![2100982432598,120120187074,22681077790,428172121]
private def vx55:Vec:=![200264762277,5185949404,1465789527,0]
private def vx56:Vec:=![24732343923641,0,0,0]
private def vx57:Vec:=![82805968191,3960647502,1399133443,0]
private def vx58:Vec:=![24732343923641,227647698312,0,0]
private def vx59:Vec:=![24732343923640,0,0,0]
private def vx60:Vec:=![2100982432600,120120187074,22681077806,428171521]
private def vx61:Vec:=![635935335966,51513242366,12004901738,249721137]
private def vx62:Vec:=![2458921017599,120120187074,22681078041,428171374]
private def vx63:Vec:=![2215789662099,120120187074,22681078041,428171374]
private def vx64:Vec:=![16907999857001,270653930373,0,0]
private def vx65:Vec:=![24288764188366,246090254874,0,0]
private def vx66:Vec:=![1836142588247,96917872789,19222675278,511240894]
private def vx67:Vec:=![1323144806247,96917869424,19167021195,511241705]
private def vx68:Vec:=![1836142588247,96917869424,19222675421,511240894]
private def vx69:Vec:=![1351720515247,96917869424,19167021195,511241705]
private def vx70:Vec:=![0,81408496397,0,0]
private def vx71:Vec:=![0,0,0,1641829722]
private def vx72:Vec:=![585363810839,51513487353,11046669345,249721297]
private def vx73:Vec:=![118562779198,6669290916,3337462288,0]
private def vx74:Vec:=![0,0,0,1874024548]
private def vx75:Vec:=![0,119440618206,0,0]
private def vx76:Vec:=![585363810839,51513487354,11046669345,249721297]
private def vx77:Vec:=![1084449304248,96917869424,19167021151,511241399]
private def vx78:Vec:=![18825814790186,358313050300,221218,0]
private def vx79:Vec:=![24374938810815,264661888331,0,0]
private def vx80:Vec:=![2215789572600,120120187074,22681078244,428171946]
private def rt0:Nat×Nat:=(170456489,1529432)
private def rt1:Nat×Nat:=(202924386,1260521)
private def rt2:Nat×Nat:=(146945252,1797921)
private def rt3:Nat×Nat:=(119374000,2253529)
private def rt4:Nat×Nat:=(110987800,2433978)
private def rt5:Nat×Nat:=(100879000,2690737)
private def rt6:Nat×Nat:=(129133709,2066143)
private def rt7:Nat×Nat:=(250671290,990891)
private def rt8:Nat×Nat:=(105667150,2560839)
private def rt9:Nat×Nat:=(67188489,4106848)
private def rt10:Nat×Nat:=(64376210,4291551)
private def rt11:Nat×Nat:=(96951714,2804582)
private def rt12:Nat×Nat:=(48510778,5738570)
private def rt13:Nat×Nat:=(61487852,4497245)
private def rt14:Nat×Nat:=(86446050,3158930)
private def rt15:Nat×Nat:=(115173309,2334183)
private def rt16:Nat×Nat:=(56279097,4928248)
private def rt17:Nat×Nat:=(103864726,2604186)
private def rt18:Nat×Nat:=(155349796,1701945)
private def rt19:Nat×Nat:=(51342076,5415339)
private def rt20:Nat×Nat:=(45278992,6157622)
private def rt21:Nat×Nat:=(44832325,6220849)
private def rt22:Nat×Nat:=(108242860,2499426)
private def rt23:Nat×Nat:=(118702482,2266422)
private def rt24:Nat×Nat:=(103936890,2602094)
private def rt25:Nat×Nat:=(105179166,2572475)
private def rt26:Nat×Nat:=(119167928,2257486)
private def rt27:Nat×Nat:=(144436227,1835704)
private def rt28:Nat×Nat:=(131280914,2033808)
private def rt29:Nat×Nat:=(61187795,4520967)
private def rt30:Nat×Nat:=(120786666,2226406)
private def rt31:Nat×Nat:=(113977987,2362683)
private def rt32:Nat×Nat:=(58375516,4743302)
private def rt33:Nat×Nat:=(44200294,6310315)
private def rt34:Nat×Nat:=(107809332,2509763)
private def rt35:Nat×Nat:=(107953076,2506336)
private def rt36:Nat×Nat:=(103735475,2607933)
private def rt37:Nat×Nat:=(327800896,719879)
private def rt38:Nat×Nat:=(55343022,5010828)
private def rt39:Nat×Nat:=(59266113,4672893)
private def rt40:Nat×Nat:=(242387251,1037672)
private def rt41:Nat×Nat:=(114121731,2359256)
private def rt42:Nat×Nat:=(189589031,1370969)
private def rt43:Nat×Nat:=(108540520,2492329)
private def rt44:Nat×Nat:=(125897133,2128285)
private def rt45:Nat×Nat:=(76736362,3579327)
private def rt46:Nat×Nat:=(139711414,1906855)
private def rt47:Nat×Nat:=(94698056,2869912)
private def rt48:Nat×Nat:=(224412996,1139173)
private def rt49:Nat×Nat:=(42192205,6615745)
private def rt50:Nat×Nat:=(108065610,2503653)
private def rt51:Nat×Nat:=(124064705,2163468)
private def rt52:Nat×Nat:=(119317161,2254621)
private def rt53:Nat×Nat:=(61343716,4508640)
private def rt54:Nat×Nat:=(51966472,5347875)
private def rt55:Nat×Nat:=(73524424,3740536)
private def rt56:Nat×Nat:=(114058500,2360763)
private def rt57:Nat×Nat:=(128553391,2077285)
private def rt58:Nat×Nat:=(128347636,2081235)
private def rt59:Nat×Nat:=(62851653,4398880)
private def rt60:Nat×Nat:=(113884811,2364904)
private def rt61:Nat×Nat:=(127380470,2099805)
private def rt62:Nat×Nat:=(50134267,5545839)
private def rt63:Nat×Nat:=(123987716,2164946)
private def rt64:Nat×Nat:=(123889376,2166834)
private def rt65:Nat×Nat:=(129948961,2053866)
private def rt66:Nat×Nat:=(89152671,3061978)
private def rt67:Nat×Nat:=(114358110,2353619)
private def rt68:Nat×Nat:=(108189455,2500700)
private def rt69:Nat×Nat:=(114118583,2359331)
private def rt70:Nat×Nat:=(114118775,2359326)
private def rt71:Nat×Nat:=(114058692,2360759)
private def rt72:Nat×Nat:=(142547411,1864148)
private def rt73:Nat×Nat:=(107347440,2520776)
private def rt74:Nat×Nat:=(123573380,2172901)
private def rt75:Nat×Nat:=(156711727,1686392)
private def rt76:Nat×Nat:=(89431776,3052311)
private def rt77:Nat×Nat:=(110808894,2438244)
private def rt78:Nat×Nat:=(200115478,1283785)
private def rt79:Nat×Nat:=(60583424,4568748)
private def rt80:Nat×Nat:=(45062886,6188212)
private def rt81:Nat×Nat:=(85802821,3185164)
private def rt82:Nat×Nat:=(69798756,3944377)
private def rt83:Nat×Nat:=(55790989,4971309)
private def rt84:Nat×Nat:=(132277775,2018797)
private def rt85:Nat×Nat:=(46304022,6018155)
private def rt86:Nat×Nat:=(87692073,3112567)
private def rt87:Nat×Nat:=(148774638,1777031)
private def rt88:Nat×Nat:=(260701977,955646)
private def rt89:Nat×Nat:=(86967603,3137659)
private def rt90:Nat×Nat:=(107416810,2519122)
private def rt91:Nat×Nat:=(55404429,5005411)
private def rt92:Nat×Nat:=(70225614,3920612)
private def rt93:Nat×Nat:=(118711525,2266249)
private def rt94:Nat×Nat:=(45821642,6080808)
private def rt95:Nat×Nat:=(128445976,2079347)
private def rt96:Nat×Nat:=(41068794,6802681)
private def rt97:Nat×Nat:=(47387367,5877448)
private def rt98:Nat×Nat:=(127205141,2103171)
private def rt99:Nat×Nat:=(39727560,7037159)
private def rt100:Nat×Nat:=(46046133,6051651)
private def rt101:Nat×Nat:=(127303481,2101283)
private def rt102:Nat×Nat:=(113516095,2373696)
private def rt103:Nat×Nat:=(128031640,2087302)
private def rt104:Nat×Nat:=(153472723,1723380)
private def rt105:Nat×Nat:=(111933515,2411429)
private def rt106:Nat×Nat:=(126889145,2109238)
private def rt107:Nat×Nat:=(105131842,2573603)
private def rt108:Nat×Nat:=(143769792,1845740)
private def rt109:Nat×Nat:=(120998558,2222338)
private def rt110:Nat×Nat:=(136151760,1960459)
private def rt111:Nat×Nat:=(137512115,1939974)
private def rt112:Nat×Nat:=(114234265,2356572)
private def rt113:Nat×Nat:=(128522965,2077869)
private def rt114:Nat×Nat:=(89042744,3065786)
private def rt115:Nat×Nat:=(162039792,1625547)
private def rt116:Nat×Nat:=(114008848,2361947)
private def rt117:Nat×Nat:=(124618127,2152842)
private def rt118:Nat×Nat:=(64276688,4298557)
private def rt119:Nat×Nat:=(89092588,3064059)
private def rt120:Nat×Nat:=(114008832,2361947)
private def rt121:Nat×Nat:=(147775555,1788440)
private def rt122:Nat×Nat:=(70396152,3911303)
private def rt123:Nat×Nat:=(147048846,1796738)
private def rt124:Nat×Nat:=(44400114,6282030)
private def rt125:Nat×Nat:=(44175398,6313839)
private def rt126:Nat×Nat:=(85455699,3199321)
private def rt127:Nat×Nat:=(48639013,5723347)
private def rt128:Nat×Nat:=(98974225,2745953)
private def rt129:Nat×Nat:=(45416534,6138152)
private def rt130:Nat×Nat:=(87344951,3124589)
private def rt131:Nat×Nat:=(57550930,4816047)
private def rt132:Nat×Nat:=(44673180,6243376)
private def rt133:Nat×Nat:=(85650396,3191380)
private def rt134:Nat×Nat:=(64159409,4306814)
private def rt135:Nat×Nat:=(127291922,2101505)
private def rt136:Nat×Nat:=(43817006,6365971)
private def rt137:Nat×Nat:=(86719329,3147785)
private def rt138:Nat×Nat:=(42575870,6556766)
private def rt139:Nat×Nat:=(84830077,3224837)
private def rt140:Nat×Nat:=(144943208,1828070)
private def rt141:Nat×Nat:=(145896741,1813711)
private def rt142:Nat×Nat:=(139838443,1904942)
private def rt143:Nat×Nat:=(131786450,2026195)
private def rt144:Nat×Nat:=(111933707,2411425)
private def rt145:Nat×Nat:=(221500971,1155618)
private def rt146:Nat×Nat:=(152563013,1733769)
private def rt147:Nat×Nat:=(129439579,2061537)
private def rt148:Nat×Nat:=(206802805,1238619)
private def rt149:Nat×Nat:=(119429695,2252460)
private def rt150:Nat×Nat:=(104666396,2584701)
private def rt151:Nat×Nat:=(93809910,2900673)
private def rt152:Nat×Nat:=(90746216,3006785)
private def rt153:Nat×Nat:=(129587591,2059308)
private def rt154:Nat×Nat:=(202458650,1264378)
private def rt155:Nat×Nat:=(51798125,5366064)
private def rt156:Nat×Nat:=(45914316,6068771)
private def rt157:Nat×Nat:=(87539648,3117846)
private def rt158:Nat×Nat:=(56827661,4879854)
private def rt159:Nat×Nat:=(109528125,2468782)
private def rt160:Nat×Nat:=(39095530,7150657)
private def rt161:Nat×Nat:=(45414102,6138497)
private def rt162:Nat×Nat:=(132200786,2019956)
private def rt163:Nat×Nat:=(119173417,2257380)
private def rt164:Nat×Nat:=(132102446,2021437)
private def rt165:Nat×Nat:=(54082380,5134223)
private def rt166:Nat×Nat:=(59351233,4666163)
private def rt167:Nat×Nat:=(104929328,2578431)
private def rt168:Nat×Nat:=(54121413,5130402)
private def rt169:Nat×Nat:=(162536195,1619879)
private def rt170:Nat×Nat:=(153768714,1720000)
private def rt171:Nat×Nat:=(101959421,2659418)
private def rt172:Nat×Nat:=(52589566,5280551)
private def rt173:Nat×Nat:=(126170088,2123044)
private def rt174:Nat×Nat:=(115068776,2336675)
private def rt175:Nat×Nat:=(162464168,1620701)
private def rt176:Nat×Nat:=(112498308,2397963)
private def rt177:Nat×Nat:=(107497990,2517186)
private def rt178:Nat×Nat:=(123676377,2170923)
private def rt179:Nat×Nat:=(162196031,1623763)
private def rt180:Nat×Nat:=(182263437,1431643)
private def rt181:Nat×Nat:=(161995930,1626048)
private def rt182:Nat×Nat:=(162110635,1624738)
private def rt183:Nat×Nat:=(146531838,1804147)
private def rt184:Nat×Nat:=(94136084,2889376)
private def rt185:Nat×Nat:=(111101811,2431260)
private def rt186:Nat×Nat:=(100440834,2703439)
private def rt187:Nat×Nat:=(131753062,2026698)
private def rt188:Nat×Nat:=(140451243,1895714)
private def rt189:Nat×Nat:=(124212219,2160635)
private def rt190:Nat×Nat:=(230767477,1103289)
private def rt191:Nat×Nat:=(114008656,2361952)
private def rt192:Nat×Nat:=(148180425,1783816)
private def rt193:Nat×Nat:=(153034825,1728381)
private def rt194:Nat×Nat:=(186502644,1396532)
private def rt195:Nat×Nat:=(144811939,1830047)
private def rt196:Nat×Nat:=(198233575,1299372)
private def rt197:Nat×Nat:=(171673066,1519356)
private def rt198:Nat×Nat:=(47193923,5902573)
private def rt199:Nat×Nat:=(47402808,5875442)
private def rt200:Nat×Nat:=(90238078,3024385)
private def rt201:Nat×Nat:=(124771312,2149901)
private def rt202:Nat×Nat:=(98982736,2745707)
private def rt203:Nat×Nat:=(42441075,6577487)
private def rt204:Nat×Nat:=(46905026,5940096)
private def rt205:Nat×Nat:=(90043381,3031128)
private def rt206:Nat×Nat:=(123461076,2175057)
private def rt207:Nat×Nat:=(47515602,5860792)
private def rt208:Nat×Nat:=(84872372,3223112)
private def rt209:Nat×Nat:=(142455724,1865528)
private def rt210:Nat×Nat:=(41391418,6748996)
private def rt211:Nat×Nat:=(46174369,6034995)
private def rt212:Nat×Nat:=(70065625,3929346)
private def rt213:Nat×Nat:=(113666645,2370106)
private def rt214:Nat×Nat:=(128134637,2085325)
private def rt215:Nat×Nat:=(149030069,1774114)
private def rt216:Nat×Nat:=(220310519,1162340)
private def rt217:Nat×Nat:=(112697047,2393224)
private def rt218:Nat×Nat:=(126992142,2107261)
private def rt219:Nat×Nat:=(159090413,1659228)
private def rt220:Nat×Nat:=(108620962,2490411)
private def rt221:Nat×Nat:=(89302525,3056788)
private def rt222:Nat×Nat:=(143004877,1857259)
private def rt223:Nat×Nat:=(191832705,1352386)
private def rt224:Nat×Nat:=(193307508,1340172)
private def rt225:Nat×Nat:=(211733730,1210774)
private def rt226:Nat×Nat:=(179136269,1457543)
private def rt227:Nat×Nat:=(144075350,1841139)
private def rt228:Nat×Nat:=(201370378,1273392)
private def rt229:Nat×Nat:=(163431024,1609660)
private def rt230:Nat×Nat:=(96823041,2808312)
private def rt231:Nat×Nat:=(126555664,2115641)
private def rt232:Nat×Nat:=(162200231,1623715)
private def rt233:Nat×Nat:=(126626507,2114281)
private def rt234:Nat×Nat:=(100559924,2699987)
private def rt235:Nat×Nat:=(51867720,5358545)
private def rt236:Nat×Nat:=(126711903,2112641)
private def rt237:Nat×Nat:=(153228448,1726170)
private def rt238:Nat×Nat:=(169584472,1539390)
private def rt239:Nat×Nat:=(163694853,1606647)
private def rt240:Nat×Nat:=(218382845,1173226)
private def rt241:Nat×Nat:=(44338360,6290771)
private def rt242:Nat×Nat:=(86923246,3139468)
private def rt243:Nat×Nat:=(43097224,6476620)
private def rt244:Nat×Nat:=(85033994,3216520)
private def rt245:Nat×Nat:=(176993870,1475287)
private def rt246:Nat×Nat:=(131889447,2024644)
private def rt247:Nat×Nat:=(69882937,3939318)
private def rt248:Nat×Nat:=(121569356,2211378)
private def rt249:Nat×Nat:=(112697239,2393220)
private def rt250:Nat×Nat:=(142824248,1859979)
private def rt251:Nat×Nat:=(153432749,1723837)
private def rt252:Nat×Nat:=(109709724,2464452)
private def rt253:Nat×Nat:=(98853238,2749461)
private def rt254:Nat×Nat:=(231334608,1100087)
private def rt255:Nat×Nat:=(108535777,2492442)
private def rt256:Nat×Nat:=(95789544,2838272)
private def rt257:Nat×Nat:=(105472083,2565490)
private def rt258:Nat×Nat:=(193374971,1339613)
private def rt259:Nat×Nat:=(45305498,6153870)
private def rt260:Nat×Nat:=(89417759,3052797)
private def rt261:Nat×Nat:=(119250878,2255893)
private def rt262:Nat×Nat:=(87731135,3111214)
private def rt263:Nat×Nat:=(135487386,1970464)
private def rt264:Nat×Nat:=(129260158,2064238)
private def rt265:Nat×Nat:=(66670999,4139058)
private def rt266:Nat×Nat:=(190324250,1364880)
private def rt267:Nat×Nat:=(157968201,1672044)
private def rt268:Nat×Nat:=(88666800,3078807)
private def rt269:Nat×Nat:=(40759388,6854166)
private def rt270:Nat×Nat:=(45542338,6120345)
private def rt271:Nat×Nat:=(55169047,5027857)
private def rt272:Nat×Nat:=(66957429,4121230)
private def rt273:Nat×Nat:=(60096365,4607254)
private def rt274:Nat×Nat:=(77172266,3558650)
private def rt275:Nat×Nat:=(120420860,2233429)
private def rt276:Nat×Nat:=(61733068,4477858)
private def rt277:Nat×Nat:=(51419528,5406970)
private def rt278:Nat×Nat:=(151400836,1747040)
private def rt279:Nat×Nat:=(132733323,2011937)
private def rt280:Nat×Nat:=(152377705,1735885)
private def rt281:Nat×Nat:=(171305305,1522402)
private def rt282:Nat×Nat:=(119061543,2259528)
private def rt283:Nat×Nat:=(131662108,2028068)
private def rt284:Nat×Nat:=(141502302,1879886)
private def rt285:Nat×Nat:=(211303118,1213206)
private def rt286:Nat×Nat:=(124804880,2149256)
private def rt287:Nat×Nat:=(112282970,2403097)
private def rt288:Nat×Nat:=(123606285,2172269)
private def rt289:Nat×Nat:=(106114315,2550178)
private def rt290:Nat×Nat:=(149311513,1770900)
private def rt291:Nat×Nat:=(111792919,2414782)
private def rt292:Nat×Nat:=(238265599,1060947)
private def rt293:Nat×Nat:=(119475057,2251589)
private def rt294:Nat×Nat:=(160449470,1643708)
private def rt295:Nat×Nat:=(62321714,4436188)
private def rt296:Nat×Nat:=(123183681,2180383)
private def rt297:Nat×Nat:=(129898283,2054629)
private def rt298:Nat×Nat:=(122966995,2184544)
private def rt299:Nat×Nat:=(195868078,1318964)
private def rt300:Nat×Nat:=(220950223,1158728)
private def rt301:Nat×Nat:=(229681099,1109424)
private def rt302:Nat×Nat:=(118862075,2263358)
private def rt303:Nat×Nat:=(115880741,2320600)
private def rt304:Nat×Nat:=(140122065,1900671)
private def rt305:Nat×Nat:=(241781641,1041092)
private def rt306:Nat×Nat:=(109131189,2478246)
private def rt307:Nat×Nat:=(124793704,2149471)
private def rt308:Nat×Nat:=(109422581,2471298)
private def rt309:Nat×Nat:=(125761887,2130882)
private def rt310:Nat×Nat:=(108407390,2495503)
private def rt311:Nat×Nat:=(124298528,2158978)
private def rt312:Nat×Nat:=(160175614,1646836)
private def rt313:Nat×Nat:=(93425685,2913981)
private def rt314:Nat×Nat:=(156936272,1683828)
private def rt315:Nat×Nat:=(132691560,2012565)
private def rt316:Nat×Nat:=(111452771,2422892)
private def rt317:Nat×Nat:=(48187954,5776893)
private def rt318:Nat×Nat:=(122545350,2192639)
private def rt319:Nat×Nat:=(63207571,4373823)
private def rt320:Nat×Nat:=(94345853,2882111)
private def rt321:Nat×Nat:=(104028392,2599913)
private def rt322:Nat×Nat:=(145878246,1813989)
private def rt323:Nat×Nat:=(163234860,1611900)
private def rt324:Nat×Nat:=(165100183,1590599)
private def rt325:Nat×Nat:=(70061033,3929597)
private def rt326:Nat×Nat:=(169744416,1537564)
private def rt327:Nat×Nat:=(137613758,1938443)
private def rt328:Nat×Nat:=(126711930,2112641)
private def rt329:Nat×Nat:=(200511376,1280507)
private def rt330:Nat×Nat:=(222747895,1148576)
private def rt331:Nat×Nat:=(135832674,1965264)
private def rt332:Nat×Nat:=(133006774,2007819)
private def rt333:Nat×Nat:=(133974957,1993239)
private def rt334:Nat×Nat:=(132511598,2015276)
private def rt335:Nat×Nat:=(114688580,2345740)
private def rt336:Nat×Nat:=(128833778,2071901)
private def rt337:Nat×Nat:=(115745509,2323196)
private def rt338:Nat×Nat:=(129878580,2054926)
private def rt339:Nat×Nat:=(114773650,2343712)
private def rt340:Nat×Nat:=(128891977,2070784)
private def rt341:Nat×Nat:=(72404601,3801665)
private def rt342:Nat×Nat:=(49994109,5562478)
private def rt343:Nat×Nat:=(89135374,3062577)
private def rt344:Nat×Nat:=(54894914,5054690)
private def rt345:Nat×Nat:=(91052221,2996187)
private def rt346:Nat×Nat:=(65362644,4222106)
private def rt347:Nat×Nat:=(95146454,2856914)
private def rt348:Nat×Nat:=(47487601,5864429)
private def rt349:Nat×Nat:=(88155005,3096533)
private def rt350:Nat×Nat:=(151552851,1745304)
private def rt351:Nat×Nat:=(181245478,1440074)
private def rt352:Nat×Nat:=(128109469,2085808)
private def rt353:Nat×Nat:=(129077652,2067219)
private def rt354:Nat×Nat:=(127614293,2095315)
private def rt355:Nat×Nat:=(193397155,1339429)
private def rt356:Nat×Nat:=(187979436,1384301)
private def rt357:Nat×Nat:=(186489355,1396642)
private def rt358:Nat×Nat:=(111011717,2433408)
private def rt359:Nat×Nat:=(194270525,1332196)
private def rt360:Nat×Nat:=(57258645,4841832)
private def rt361:Nat×Nat:=(111996745,2409922)
private def rt362:Nat×Nat:=(108849065,2484973)
private def rt363:Nat×Nat:=(124600693,2153177)
private def rt364:Nat×Nat:=(109472425,2470110)
private def rt365:Nat×Nat:=(125615818,2133686)
private def rt366:Nat×Nat:=(108523689,2492731)
private def rt367:Nat×Nat:=(124378092,2157451)
private def rt368:Nat×Nat:=(108519925,2492820)
private def rt369:Nat×Nat:=(124375518,2157500)
private def rt370:Nat×Nat:=(109576854,2467620)
private def rt371:Nat×Nat:=(125420320,2137440)
private def rt372:Nat×Nat:=(200067911,1284179)
private def rt373:Nat×Nat:=(124433717,2156383)
private def rt374:Nat×Nat:=(105828090,2557002)
private def rt375:Nat×Nat:=(105624264,2561862)
private def rt376:Nat×Nat:=(198624220,1296137)
private def rt377:Nat×Nat:=(117192175,2295420)
private def rt378:Nat×Nat:=(112988241,2386281)
private def rt379:Nat×Nat:=(111933691,2411425)
private def rt380:Nat×Nat:=(196626753,1312680)
private def rt381:Nat×Nat:=(147462255,1792017)
private def rt382:Nat×Nat:=(152543500,1733992)
private def rt383:Nat×Nat:=(141694651,1876989)
private def rt384:Nat×Nat:=(192621059,1345857)
private def rt385:Nat×Nat:=(45826852,6080131)
private def rt386:Nat×Nat:=(89621676,3045734)
private def rt387:Nat×Nat:=(56715303,4889766)
private def rt388:Nat×Nat:=(120623159,2229545)
private def rt389:Nat×Nat:=(62865044,4397937)
private def rt390:Nat×Nat:=(116888423,2301252)
private def rt391:Nat×Nat:=(140376326,1896842)
private def rt392:Nat×Nat:=(167295004,1565535)
private def rt393:Nat×Nat:=(148415427,1781133)
private def rt394:Nat×Nat:=(69192663,3982102)
private def rt395:Nat×Nat:=(48752973,5709818)
private def rt396:Nat×Nat:=(87246122,3128012)
private def rt397:Nat×Nat:=(171468869,1521047)
private def rt398:Nat×Nat:=(79717541,3437914)
private def rt399:Nat×Nat:=(53653778,5176175)
private def rt400:Nat×Nat:=(89162969,3061622)
private def rt401:Nat×Nat:=(46246465,6025631)
private def rt402:Nat×Nat:=(86265753,3166283)
private def rt403:Nat×Nat:=(163494967,1608930)
private def rt404:Nat×Nat:=(188054669,1383677)
private def rt405:Nat×Nat:=(197861852,1302451)
private def rt406:Nat×Nat:=(214454381,1195410)
private def rt407:Nat×Nat:=(162904956,1615668)
private def rt408:Nat×Nat:=(241833203,1040800)
private def rt409:Nat×Nat:=(218081742,1174926)
private def rt410:Nat×Nat:=(155741220,1697475)
private def rt411:Nat×Nat:=(87382474,3123290)
private def rt412:Nat×Nat:=(88034769,3100697)
private def rt413:Nat×Nat:=(88527885,3083618)
private def rt414:Nat×Nat:=(52506195,5289559)
private def rt415:Nat×Nat:=(209521480,1223267)
private def rt416:Nat×Nat:=(62258214,4440658)
private def rt417:Nat×Nat:=(60496322,4575634)
private def rt418:Nat×Nat:=(120427683,2233298)
private def rt419:Nat×Nat:=(126093585,2124513)
private def rt420:Nat×Nat:=(72968311,3770893)
private def rt421:Nat×Nat:=(99499186,2730736)
private def rt422:Nat×Nat:=(59909660,4622015)
private def rt423:Nat×Nat:=(282771451,878100)
private def rt424:Nat×Nat:=(47792514,5824826)
private def rt425:Nat×Nat:=(90390503,3019106)
private def rt426:Nat×Nat:=(125797078,2130206)
private def rt427:Nat×Nat:=(319451754,749215)
private def rt428:Nat×Nat:=(225984385,1130300)
private def rt429:Nat×Nat:=(101462367,2673826)
private def rt430:Nat×Nat:=(177559161,1470605)
private def rt431:Nat×Nat:=(144105978,1840678)
private def rt432:Nat×Nat:=(52333190,5308252)
private def rt433:Nat×Nat:=(115017720,2337892)
private def rt434:Nat×Nat:=(129058953,2067578)
private def rt435:Nat×Nat:=(115641080,2325201)
private def rt436:Nat×Nat:=(130074078,2051982)
private def rt437:Nat×Nat:=(114692344,2345650)
private def rt438:Nat×Nat:=(128836352,2071852)
private def rt439:Nat×Nat:=(90938203,3000136)
private def rt440:Nat×Nat:=(46904938,5940107)
private def rt441:Nat×Nat:=(89197017,3060442)
private def rt442:Nat×Nat:=(113046501,2384892)
private def rt443:Nat×Nat:=(192431368,1347428)
private def rt444:Nat×Nat:=(159586816,1653560)
private def rt445:Nat×Nat:=(115299844,2331753)
private def rt446:Nat×Nat:=(129251964,2064362)
private def rt447:Nat×Nat:=(114349291,2353830)
private def rt448:Nat×Nat:=(128601658,2076358)
private def rt449:Nat×Nat:=(115747752,2323153)
private def rt450:Nat×Nat:=(115591236,2326158)
private def rt451:Nat×Nat:=(130220147,2049782)
private def rt452:Nat×Nat:=(119737782,2246545)
private def rt453:Nat×Nat:=(132288110,2018641)
private def rt454:Nat×Nat:=(136061732,1961815)
private def rt455:Nat×Nat:=(114576045,2348423)
private def rt456:Nat×Nat:=(128756788,2073379)
private def rt457:Nat×Nat:=(124691486,2151433)
private def rt458:Nat×Nat:=(159552171,1653955)
private def rt459:Nat×Nat:=(106877846,2531973)
private def rt460:Nat×Nat:=(150819335,1753681)
private def rt461:Nat×Nat:=(110064662,2455989)
private def rt462:Nat×Nat:=(134149099,1990617)
private def rt463:Nat×Nat:=(127691283,2093837)
private def rt464:Nat×Nat:=(114162929,2358273)
private def rt465:Nat×Nat:=(128736085,2073777)
private def rt466:Nat×Nat:=(114163121,2358269)
private def rt467:Nat×Nat:=(117508422,2289348)
private def rt468:Nat×Nat:=(129524247,2060262)
private def rt469:Nat×Nat:=(131569880,2029457)
private def rt470:Nat×Nat:=(127749482,2092720)
private def rt471:Nat×Nat:=(112556451,2396577)
private def rt472:Nat×Nat:=(87968296,3103000)
private def rt473:Nat×Nat:=(124940486,2146653)
private def rt474:Nat×Nat:=(139981392,1902789)
private def rt475:Nat×Nat:=(45373091,6144302)
private def rt476:Nat×Nat:=(158890312,1661513)
private def rt477:Nat×Nat:=(114022333,2361625)
private def rt478:Nat×Nat:=(127916458,2089514)
private def rt479:Nat×Nat:=(190173725,1366127)
private def rt480:Nat×Nat:=(114982562,2338731)
private def rt481:Nat×Nat:=(128931583,2070023)
private def rt482:Nat×Nat:=(117904222,2281749)
private def rt483:Nat×Nat:=(129934472,2054084)
private def rt484:Nat×Nat:=(136814841,1950474)
private def rt485:Nat×Nat:=(127693857,2093788)
private def rt486:Nat×Nat:=(157668824,1675462)
private def rt487:Nat×Nat:=(195145997,1324945)
private def rt488:Nat×Nat:=(108604995,2490792)
private def rt489:Nat×Nat:=(168723687,1549220)
private def rt490:Nat×Nat:=(120871784,2224772)
private def rt491:Nat×Nat:=(132336008,2017920)
private def rt492:Nat×Nat:=(122302556,2197301)
private def rt493:Nat×Nat:=(126290182,2120738)
private def rt494:Nat×Nat:=(136042920,1962098)
private def rt495:Nat×Nat:=(142490287,1865008)
private def rt496:Nat×Nat:=(204338832,1252534)
private def rt497:Nat×Nat:=(204059258,1254112)
private def rt498:Nat×Nat:=(143858963,1844397)
private def rt499:Nat×Nat:=(118754111,2265431)
private def rt500:Nat×Nat:=(234534827,1082015)
private def rt501:Nat×Nat:=(136110724,1961077)
private def rt502:Nat×Nat:=(129158616,2065768)
private def rt503:Nat×Nat:=(183626344,1420354)
private def rt504:Nat×Nat:=(193866504,1335542)
private def rt505:Nat×Nat:=(81325837,3367755)
private def rt506:Nat×Nat:=(46702355,5966419)
private def rt507:Nat×Nat:=(87847873,3107170)
private def rt508:Nat×Nat:=(249457988,997743)
private def rt509:Nat×Nat:=(149247604,1771629)
private def rt510:Nat×Nat:=(98314625,2765074)
private def rt511:Nat×Nat:=(165191463,1589557)
private def rt512:Nat×Nat:=(139635272,1908001)
private def rt513:Nat×Nat:=(117315430,2293054)
private def rt514:Nat×Nat:=(50709618,5483674)
private def rt515:Nat×Nat:=(46636174,5975015)
private def rt516:Nat×Nat:=(86418180,3160067)
private def rt517:Nat×Nat:=(107700760,2512352)
private def rt518:Nat×Nat:=(55550888,4992490)
private def rt519:Nat×Nat:=(51924813,5352376)
private def rt520:Nat×Nat:=(88486720,3085044)
private def rt521:Nat×Nat:=(113038999,2385071)
private def rt522:Nat×Nat:=(55914376,4960423)
private def rt523:Nat×Nat:=(90047154,3030998)
private def rt524:Nat×Nat:=(46930771,5936752)
private def rt525:Nat×Nat:=(86533405,3155367)
private def rt526:Nat×Nat:=(153944537,1717992)
private def rt527:Nat×Nat:=(47877310,5813813)
private def rt528:Nat×Nat:=(88307432,3091253)
private def rt529:Nat×Nat:=(53165949,5223925)
private def rt530:Nat×Nat:=(90375972,3019609)
private def rt531:Nat×Nat:=(48171907,5778799)
private def rt532:Nat×Nat:=(88422657,3087263)
private def rt533:Nat×Nat:=(127434290,2098771)
private def rt534:Nat×Nat:=(223010027,1147096)
private def rt535:Nat×Nat:=(168767616,1548718)
private def rt536:Nat×Nat:=(65729235,4197677)
private def rt537:Nat×Nat:=(47775981,5826974)
private def rt538:Nat×Nat:=(86863991,3141885)
private def rt539:Nat×Nat:=(73276813,3754053)
private def rt540:Nat×Nat:=(52914398,5248548)
private def rt541:Nat×Nat:=(88873775,3071638)
private def rt542:Nat×Nat:=(57990876,4777235)
private def rt543:Nat×Nat:=(90859333,3002868)
private def rt544:Nat×Nat:=(46649208,5973322)
private def rt545:Nat×Nat:=(86423278,3159859)
private def rt546:Nat×Nat:=(255714329,973171)
private def rt547:Nat×Nat:=(187711856,1386517)
private def rt548:Nat×Nat:=(175979886,1483685)
private def rt549:Nat×Nat:=(178429005,1463401)
private def rt550:Nat×Nat:=(151041366,1751145)
private def rt551:Nat×Nat:=(117354555,2292303)
private def rt552:Nat×Nat:=(169751311,1537485)
private def rt553:Nat×Nat:=(193440927,1339067)
private def rt554:Nat×Nat:=(269957996,923123)
private def rt555:Nat×Nat:=(108180636,2500910)
private def rt556:Nat×Nat:=(124143398,2161957)
private def rt557:Nat×Nat:=(90432385,3017655)
private def rt558:Nat×Nat:=(113569127,2372431)
private def rt559:Nat×Nat:=(127829850,2091177)
private def rt560:Nat×Nat:=(110746365,2439735)
private def rt561:Nat×Nat:=(115884055,2320536)
private def rt562:Nat×Nat:=(118262432,2274871)
private def rt563:Nat×Nat:=(130375351,2047445)
private def rt564:Nat×Nat:=(141010050,1887299)
private def rt565:Nat×Nat:=(201041417,1276117)
private def rt566:Nat×Nat:=(152966305,1729163)
private def rt567:Nat×Nat:=(152796577,1731101)
private def rt568:Nat×Nat:=(169674841,1538358)
private def rt569:Nat×Nat:=(117944243,2280981)
private def rt570:Nat×Nat:=(131061089,2037118)
private def rt571:Nat×Nat:=(128716927,2074145)
private def rt572:Nat×Nat:=(145380788,1821480)
private def rt573:Nat×Nat:=(246867158,1012373)
private def rt574:Nat×Nat:=(115900658,2320217)
private def rt575:Nat×Nat:=(202826170,1261335)
private def rt576:Nat×Nat:=(59780309,4632241)
private def rt577:Nat×Nat:=(112760277,2391717)
private def rt578:Nat×Nat:=(159180008,1658205)
private def rt579:Nat×Nat:=(259448410,960051)
private def rt580:Nat×Nat:=(247253394,1010192)
private def rt581:Nat×Nat:=(49017117,5678460)
private def rt582:Nat×Nat:=(88753243,3075813)
private def rt583:Nat×Nat:=(67327887,4098171)
private def rt584:Nat×Nat:=(115045600,2337228)
private def rt585:Nat×Nat:=(54155534,5127062)
private def rt586:Nat×Nat:=(90763027,3006203)
private def rt587:Nat×Nat:=(125092683,2143730)
private def rt588:Nat×Nat:=(62427490,4428741)
private def rt589:Nat×Nat:=(93998430,2894144)
private def rt590:Nat×Nat:=(118890204,2262818)
private def rt591:Nat×Nat:=(131708253,2027373)
private def rt592:Nat×Nat:=(132536135,2014906)
private def rt593:Nat×Nat:=(47890344,5812224)
private def rt594:Nat×Nat:=(88312530,3091077)
private def rt595:Nat×Nat:=(200234171,1282802)
private def rt596:Nat×Nat:=(90016457,3032061)
private def rt597:Nat×Nat:=(112721549,2392640)
private def rt598:Nat×Nat:=(127249993,2102310)
private def rt599:Nat×Nat:=(107506993,2516972)
private def rt600:Nat×Nat:=(86568799,3153924)
private def rt601:Nat×Nat:=(122952795,2184816)
private def rt602:Nat×Nat:=(137754411,1936325)
private def rt603:Nat×Nat:=(44651245,6246481)
private def rt604:Nat×Nat:=(106591622,2538797)
private def rt605:Nat×Nat:=(150412527,1758326)
private def rt606:Nat×Nat:=(108876945,2484308)
private def rt607:Nat×Nat:=(111798798,2414642)
private def rt608:Nat×Nat:=(126618707,2114431)
private def rt609:Nat×Nat:=(130709224,2042417)
private def rt610:Nat×Nat:=(106387796,2543657)
private def rt611:Nat×Nat:=(150122830,1761635)
private def rt612:Nat×Nat:=(107853678,2508706)
private def rt613:Nat×Nat:=(111199171,2428939)
private def rt614:Nat×Nat:=(126208482,2122307)
private def rt615:Nat×Nat:=(125260437,2140509)
private def rt616:Nat×Nat:=(117955707,2280760)
private def rt617:Nat×Nat:=(166564249,1573880)
private def rt618:Nat×Nat:=(120213150,2237418)
private def rt619:Nat×Nat:=(132813763,2010725)
private def rt620:Nat×Nat:=(120241030,2236882)
private def rt621:Nat×Nat:=(120836510,2225449)
private def rt622:Nat×Nat:=(133828888,1995439)
private def rt623:Nat×Nat:=(124543720,2154270)
private def rt624:Nat×Nat:=(135776455,1966111)
private def rt625:Nat×Nat:=(135576171,1969127)
private def rt626:Nat×Nat:=(119887774,2243665)
private def rt627:Nat×Nat:=(132591162,2014077)
private def rt628:Nat×Nat:=(113751773,2368076)
private def rt629:Nat×Nat:=(160589235,1642112)
private def rt630:Nat×Nat:=(119884010,2243737)
private def rt631:Nat×Nat:=(132588588,2014116)
private def rt632:Nat×Nat:=(120940939,2223444)
private def rt633:Nat×Nat:=(133633390,1998383)
private def rt634:Nat×Nat:=(115217655,2333331)
private def rt635:Nat×Nat:=(123517126,2173981)
private def rt636:Nat×Nat:=(135074127,1976687)
private def rt637:Nat×Nat:=(128136251,2085294)
private def rt638:Nat×Nat:=(119969080,2242104)
private def rt639:Nat×Nat:=(132646787,2013240)
private def rt640:Nat×Nat:=(112697223,2393220)
private def rt641:Nat×Nat:=(115884039,2320537)
private def rt642:Nat×Nat:=(147612805,1790298)
private def rt643:Nat×Nat:=(152646497,1732815)
private def rt644:Nat×Nat:=(141861110,1874483)
private def rt645:Nat×Nat:=(146415697,1805896)
private def rt646:Nat×Nat:=(59834698,4627941)
private def rt647:Nat×Nat:=(122210937,2199060)
private def rt648:Nat×Nat:=(201389453,1273234)
private def rt649:Nat×Nat:=(124714551,2150991)
private def rt650:Nat×Nat:=(149246004,1771648)
private def rt651:Nat×Nat:=(153763824,1720056)
private def rt652:Nat×Nat:=(177049140,1474829)
private def rt653:Nat×Nat:=(148295451,1782503)
private def rt654:Nat×Nat:=(153113518,1727482)
private def rt655:Nat×Nat:=(149537396,1768320)
private def rt656:Nat×Nat:=(154732007,1709000)
private def rt657:Nat×Nat:=(156652991,1687063)
private def rt658:Nat×Nat:=(158831199,1662188)
private def rt659:Nat×Nat:=(151503396,1745869)
private def rt660:Nat×Nat:=(148522205,1779913)
private def rt661:Nat×Nat:=(153268648,1725711)
private def rt662:Nat×Nat:=(168589303,1550755)
private def rt663:Nat×Nat:=(145291105,1822831)
private def rt664:Nat×Nat:=(150986500,1751772)

namespace pk2_29_1_1_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![179759210212,153652191553,3942132359,0],
vx0,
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
![2355132335189,643006053091,32188142220,0],
![17780971077000,0,91073031086,710529995],
vx53,
![0,641828513713,1703219087,0],
![24830758742341,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx54
  | some i => match i.val with
    | 1 => ![635935335965,51513242366,12004901500,249721137]
    | 3 => ![585363824751,51513383228,11046669678,249721296]
    | 4 => ![585363824751,51513383228,11046669678,249721296]
    | 5 => ![2458921017599,120120187074,22681077969,428172121]
    | 7 => vx54
    | 9 => ![2100982432598,120120187074,22681077791,428172121]
    | 10 => ![2100982432598,120120187074,22681077811,428172121]
    | 12 => ![2136943523259,120120187074,24467302692,457500735]
    | 13 => ![2100982432598,120120187074,22681077806,428172121]
    | 15 => ![2934299073599,120120187074,22681078243,428172121]
    | 16 => ![4127812991036,177119938072,46787480511,443495634]
    | 17 => ![2215789662099,120120187074,22681077806,428172121]
    | 18 => vx54
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt2,rt1,rt2,rt6,rt1,rt0,rt227,rt37,rt1,(127434362,2098770),rt1,rt0,rt7,rt0,rt0,(180993739,1442159),rt2,rt6,(65729272,4197674),rt385,rt386,(167880238,1558852),rt302,rt246] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt499,rt499,rt499,rt387,rt387,rt387,rt499,rt387,rt387,rt387,rt499,rt387,rt388,(118118086,2277643),(118118086,2277643),rt302,rt246],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt1,rt7,rt6,rt1,rt190,rt423,rt111,rt1,rt1,(122545421,2192638),rt7,rt0,rt7,rt2,rt1,(174050027,1499669),rt6,rt1,(63207608,4373821),rt259,rt260,(166795037,1571244),rt93,rt143] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt303,rt303,rt303,rt38,rt38,rt38,rt303,rt38,rt38,rt38,rt303,rt38,rt261,rt551,rt551,rt93,rt143],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt1,rt1,rt1,rt1,rt190,rt7,rt111,rt7,rt2,(122545421,2192638),rt7,rt0,rt7,rt0,rt2,rt0,rt0,rt0,(63207608,4373821),rt259,rt260,(166795037,1571244),rt93,rt143] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt303,rt303,rt303,rt38,rt38,rt38,rt303,rt38,rt38,rt38,rt303,rt38,rt261,rt551,rt551,rt93,rt143],
quote90 12055 120119401129 3802197733 208083213 1231389 0 0 [rt2,rt0,rt1,rt2,rt0,rt88,rt2,rt18,rt1,rt2,rt331,rt2,rt0,rt2,rt6,rt0,(192921777,1343366),rt2,rt1,rt325,(51482601,5400156),(91833804,2969116),rt326,(120495274,2232001),rt332] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt304,rt304,rt304,rt53,rt53,rt53,rt304,rt53,rt53,rt53,rt304,rt53,(135509943,1970124),rt149,rt149,(120495274,2232001),rt332],
quote90 12055 120119401129 4112741628 208083213 1231389 0 0 [rt1,rt6,rt0,rt1,rt1,rt7,rt2,rt18,rt2,rt6,rt331,rt6,rt0,rt0,rt2,rt0,(192921777,1343366),rt0,rt2,rt325,rt424,rt425,rt326,rt149,rt84] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt153,rt153,rt153,rt53,rt53,rt53,rt153,rt53,rt53,rt53,rt6,rt53,rt426,rt149,rt149,rt149,rt84],
quote90 12055 120119401129 3756965054 208083213 1231389 0 0 [rt1,rt1,rt6,rt0,rt0,rt7,rt427,rt18,rt7,rt2,rt331,rt37,rt1,rt7,rt0,rt0,rt0,rt2,rt0,rt325,rt424,rt425,rt326,rt149,rt84] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt153,rt153,rt153,rt53,rt53,rt53,rt153,rt53,rt53,rt53,rt153,rt53,rt426,rt149,rt149,rt149,rt84],
quote90 12055 120119401129 4271407205 208083213 1231389 0 0 [rt2,rt2,rt0,rt1,rt1,rt1,rt1,rt18,rt37,rt7,rt331,rt7,rt0,rt7,(237707199,1064100),rt1,(192921777,1343366),rt2,rt1,rt325,rt424,rt425,rt326,rt149,rt84] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt153,rt153,rt153,rt53,rt53,rt53,rt153,rt53,rt53,rt53,rt153,rt53,rt426,rt149,rt149,rt149,rt84],
quote90 12055 120119401129 3544132756 224470595 1138848 0 0 [rt6,rt6,rt15,rt2,rt15,rt2,rt15,(167584212,1562232),rt0,rt15,rt15,rt0,rt15,rt1,rt6,rt2,rt6,rt15,rt0,(74761624,3672999),(48163246,5779827),(90535507,3014083),rt6,(119536751,2250404),(132351015,2017694)] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt15,rt6,rt389,rt389,rt389,rt15,rt389,rt389,rt389,rt6,rt389,(126772901,2111470),(120852982,2225133),(120852982,2225133),(119536751,2250404),(132351015,2017694)],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt0,rt0,rt2,rt0,rt2,rt88,rt7,rt18,rt1,rt15,rt331,rt37,rt2,rt7,rt0,rt6,rt6,rt0,rt0,rt325,rt424,rt425,rt326,rt149,rt84] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt153,rt153,rt153,rt53,rt53,rt53,rt153,rt53,rt53,rt53,rt153,rt53,rt426,rt149,rt149,rt149,rt84],
quote90 12055 120119401129 3413699054 202924386 1260521 0 0 [rt0,rt0,rt1,rt0,rt0,rt1,rt2,rt18,rt1,rt7,rt331,rt7,rt2,rt6,(237707199,1064100),rt2,rt6,rt0,rt2,rt325,(56383406,4919046),(93750651,2902726),rt326,rt30,rt333] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt304,rt304,rt304,rt53,rt53,rt53,rt304,rt53,rt53,rt53,rt304,rt53,rt6,rt149,rt149,rt30,rt333],
quote90 0 177119145742 0 202924386 1260521 0 0 [rt1,rt1,rt6,rt1,rt2,rt7,rt0,rt7,rt1,rt0,rt0,rt0,rt6,rt6,rt0,rt0,rt1,rt0,rt0,(133498935,2000407),(68687674,4013534),(98563207,2757868),(197044985,1309216),(125463545,2136610),(136405739,1956634)] [rt500,rt500,rt1,rt500,rt500,rt1,rt1,rt500,rt2,rt2,rt15,rt390,rt390,rt390,rt0,rt390,rt390,rt390,rt2,rt390,(180796279,1443794),(138637984,1923019),(138637984,1923019),(125463545,2136610),(136405739,1956634)],
quote90 12055 120119401129 4040594620 208083213 1231389 0 0 [rt0,rt6,rt0,rt0,rt2,rt88,rt7,rt18,rt1,rt0,rt331,rt7,rt2,rt1,rt0,rt2,rt0,rt2,rt1,rt325,(48976093,5683330),(90853435,3003072),rt326,(119771475,2245898),rt334] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt501,rt501,rt501,rt53,rt53,rt53,rt501,rt53,rt53,rt53,rt501,rt53,(128912435,2070391),rt149,rt149,(119771475,2245898),rt334],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt0,rt1,rt0,rt1,rt7,rt1,rt7,rt18,rt7,rt1,rt331,rt7,rt2,rt1,rt0,rt1,rt0,rt6,rt0,rt325,rt424,rt425,rt326,rt149,rt84] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt153,rt153,rt153,rt53,rt53,rt53,rt153,rt53,rt53,rt53,rt153,rt53,rt426,rt149,rt149,rt149,rt84],
quote90 12055 120119401129 4366222676 202924386 1260521 0 0 [rt47,rt89,rt6,rt2,rt1,rt1,rt0,rt18,rt0,rt0,rt298,rt0,rt6,rt2,rt2,rt0,rt6,rt1,rt1,rt325,rt424,rt425,rt326,rt149,rt84] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt153,rt6,rt153,rt53,rt53,rt53,rt153,rt53,rt53,rt53,rt153,rt53,rt426,rt149,rt149,rt149,rt84]]
private theorem success : checkAll pk2_29_1_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_1_1_0 lg mn ≤ 104652177010111655 := by decide +kernel
theorem cert : Cert pk2_29_1_1_0 vx1 104652177010111655 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_1_1_0 104652177010111655 ≤ 107486151701178498 := by decide +kernel
end pk2_29_1_1_0_v

namespace pk2_29_21_0_0_v
private def lg : Ledger := ⟨vx1,vx13,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx55,
![0,183520060020,0,0],
vx0,
![83136264637,0,0,2106201071],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2706014218878,345808149027,41011682842,962672268],
![17780971077000,272439444732,57947843254,0],
![15955587327360,0,0,0],
![0,631533155175,23616880425,0],
vx56] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx24
  | some i => match i.val with
    | 1 => ![635935335964,51513242147,12004901990,249721136]
    | 3 => ![585363812679,51513383226,11046669354,249721623]
    | 4 => ![585363812679,51513383226,11046669354,249721623]
    | 5 => ![1909629010958,110083855006,21087696737,462456684]
    | 7 => vx24
    | 9 => vx24
    | 10 => vx24
    | 12 => ![1608657345968,110083856854,22247152583,494398724]
    | 13 => vx24
    | 15 => ![2408055373208,110083855006,21087696737,462456684]
    | 16 => ![3364310797010,231211170315,41492755494,341605854]
    | 17 => ![1800332005208,110083855006,21087696737,462456684]
    | 18 => vx24
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt0,rt0,rt7,rt1,rt1,rt1,rt279,rt2,(236873389,1068809),(106351307,2544527),rt0,(198522437,1296980),rt6,(186114806,1399744),rt1,(151049690,1751050),rt0,rt1,(54854854,5058611),rt385,rt386,(135678737,1967582),rt213,rt214] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt252,rt252,rt252,rt198,rt198,rt198,rt252,rt198,rt198,rt198,rt252,rt198,rt388,(95461588,2847779),(95461588,2847779),rt213,rt214],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt0,rt7,rt0,(283397501,875900),rt1,rt7,rt173,rt0,rt428,rt429,rt1,rt2,rt1,rt430,rt1,rt431,rt0,rt2,rt432,rt259,rt260,(134593536,1983924),rt102,rt103] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt150,rt150,rt150,rt94,rt94,rt94,rt150,rt94,rt94,rt94,rt150,rt94,rt261,rt47,rt47,rt102,rt103],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt37,rt0,rt0,rt2,rt1,rt1,rt1,rt173,rt0,rt428,rt429,rt6,rt0,rt0,rt430,rt2,rt431,rt2,rt2,rt432,rt259,rt260,(134593536,1983924),rt102,rt103] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt150,rt150,rt150,rt94,rt94,rt94,rt150,rt94,rt94,rt94,rt150,rt94,rt261,rt47,rt47,rt102,rt103],
quote90 12055 110083071808 4253300247 193465038 1338867 0 0 [rt0,rt1,rt2,rt0,rt6,rt40,rt0,rt27,rt6,rt0,rt174,rt1,rt2,rt0,rt228,rt1,rt229,rt0,(223301790,1145449),rt166,(50505609,5505717),(91451673,2982352),rt327,rt433,rt434] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt23,rt23,rt23,rt54,rt54,rt54,rt23,rt54,rt54,rt54,rt23,rt54,(132938351,2008849),rt230,rt230,rt433,rt434],
quote90 12055 110083071808 4538875574 193465038 1338867 0 0 [rt0,rt2,rt1,rt6,rt1,rt1,rt1,rt27,rt0,rt1,rt174,rt1,rt6,rt6,rt228,rt1,rt229,rt1,rt0,rt166,rt199,rt200,rt327,rt41,rt95] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt23,rt23,rt23,rt19,rt19,rt19,rt23,rt19,rt19,rt19,rt23,rt19,rt201,rt230,rt230,rt41,rt95],
quote90 12055 110083071808 4211704398 193465038 1338867 0 0 [rt0,rt1,rt7,rt0,rt1,rt1,rt1,rt27,rt0,rt7,rt174,rt2,rt0,rt2,rt0,rt2,rt229,rt2,rt0,rt166,rt199,rt200,rt327,rt41,rt95] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt23,rt23,rt23,rt19,rt19,rt19,rt23,rt19,rt19,rt19,rt23,rt19,rt201,rt230,rt230,rt41,rt95],
quote90 12055 110083071808 4684784010 193465038 1338867 0 0 [rt2,rt2,rt1,rt0,rt1,rt40,rt7,rt27,rt1,rt7,rt174,rt1,rt0,rt2,rt228,rt1,rt2,rt2,rt0,rt166,rt199,rt200,rt327,rt41,rt95] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt23,rt23,rt23,rt19,rt19,rt19,rt23,rt19,rt19,rt19,rt23,rt19,rt201,rt230,rt230,rt41,rt95],
quote90 12055 110083071808 4015984393 202924386 1260521 0 0 [rt2,rt6,rt2,rt0,rt2,rt2,rt47,rt280,rt2,rt6,(120984367,2222610),rt2,rt47,rt2,rt24,rt0,rt24,rt47,rt6,(62402433,4430505),rt199,rt200,(138926845,1918669),rt41,rt95] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt286,rt286,rt24,rt19,rt19,rt19,rt89,rt19,rt19,rt19,rt15,rt19,rt201,(97746910,2781531),(97746910,2781531),rt41,rt95],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt0,rt1,rt0,rt7,rt2,rt40,rt7,rt27,rt2,rt7,rt174,rt0,rt6,rt1,rt228,rt1,rt229,rt2,rt0,rt166,rt199,rt200,rt327,rt41,rt95] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt23,rt23,rt23,rt19,rt19,rt19,rt23,rt19,rt19,rt19,rt23,rt19,rt201,rt230,rt230,rt41,rt95],
quote90 12055 110083071808 3896037913 193465038 1338867 0 0 [rt2,rt2,rt0,rt2,rt0,rt0,rt6,rt27,rt2,rt7,rt174,rt6,rt1,rt0,rt228,rt2,rt229,rt2,rt1,rt166,(55644026,4984274),(93461457,2912742),rt327,rt435,rt436] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt23,rt23,rt23,rt54,rt54,rt54,rt23,rt54,rt54,rt54,rt23,rt54,(146463437,1805177),rt230,rt230,rt435,rt436],
quote90 0 231210389496 0 250671290 990891 0 0 [rt6,rt2,rt6,rt0,rt0,rt7,rt1,rt1,rt0,rt1,rt1,rt1,rt2,rt0,rt0,rt1,rt1,rt2,rt0,(113048756,2384839),(65502329,4212272),(97317326,2793984),(160722545,1640590),(119348290,2254023),(132021645,2022654)] [rt1,rt240,rt1,rt240,rt240,rt240,rt1,rt1,rt2,rt0,rt2,rt202,rt202,rt202,rt1,rt202,rt202,rt202,rt0,rt202,(172411972,1513236),(113082052,2384045),(113082052,2384045),(119348290,2254023),(132021645,2022654)],
quote90 12055 110083071808 4472529381 193465038 1338867 0 0 [rt2,rt2,rt0,rt0,rt0,rt40,rt1,rt27,rt0,rt7,rt174,rt0,rt0,rt0,rt228,rt6,rt229,rt15,rt0,rt166,(49378836,5635519),(91010960,2997616),rt327,rt437,rt438] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt23,rt23,rt23,rt54,rt54,rt54,rt23,rt54,rt54,rt54,rt23,rt54,(129972515,2053511),rt230,rt230,rt437,rt438],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt0,rt1,rt2,rt0,rt1,rt40,rt7,rt27,rt1,(256289571,971150),rt174,rt2,rt6,rt0,rt228,rt1,rt6,rt0,rt2,rt166,rt199,rt200,rt327,rt41,rt95] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt23,rt23,rt23,rt19,rt19,rt19,rt23,rt19,rt19,rt19,rt23,rt19,rt201,rt230,rt230,rt41,rt95],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt24,rt15,rt6,rt6,rt6,rt40,rt2,rt27,rt0,rt2,rt174,rt0,rt24,rt1,rt0,rt0,rt229,rt1,rt6,rt166,rt199,rt200,rt327,rt41,rt95] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt23,rt23,rt23,rt19,rt19,rt19,rt23,rt19,rt19,rt19,rt23,rt19,rt201,rt230,rt230,rt41,rt95]]
private theorem success : checkAll pk2_29_21_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_21_0_0 lg mn ≤ 98005640592979155 := by decide +kernel
theorem cert : Cert pk2_29_21_0_0 vx1 98005640592979155 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_21_0_0 98005640592979155 ≤ 100904516157819398 := by decide +kernel
end pk2_29_21_0_0_v

namespace pk2_29_21_5_0_v
private def lg : Ledger := ⟨vx1,vx19,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx57,
![501366216900,0,0,0],
vx0,
![0,217795606768,0,2352167719],
vx0,
vx0,
vx0,
vx0,
![0,0,0,985401789],
vx0,
vx0,
vx0,
![2881166169661,326529839603,41812904525,0],
![17780971077000,272439444732,49507639107,0],
![15955587327360,0,0,0],
![0,390113521440,33318598877,0],
vx58] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx20
  | some i => match i.val with
    | 1 => ![635935335964,51513251486,12004901927,249721207]
    | 3 => ![585363808968,51513481147,11046669287,249721890]
    | 4 => ![585363808968,51513481147,11046669287,249721890]
    | 5 => ![1323144806247,96917869424,19167021121,511240894]
    | 7 => vx20
    | 9 => vx20
    | 10 => vx20
    | 12 => vx20
    | 13 => vx20
    | 15 => ![1836142588247,96917869424,19222675595,511240894]
    | 16 => ![2543544507248,195319576992,35435513650,392568034]
    | 17 => ![1351720515247,96917869424,19167021121,511240894]
    | 18 => vx20
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt1,rt0,rt0,rt0,rt281,rt1,rt282,rt0,rt0,(95827144,2837182),rt1,rt0,rt2,rt6,rt2,(136102328,1961203),rt0,rt0,(49426602,5629849),rt385,rt386,(124691513,2151433),rt213,rt214] [rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt253,rt253,rt253,rt203,rt203,rt203,rt253,rt203,rt203,rt203,rt253,rt203,rt388,rt262,rt262,rt213,rt214],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt7,rt1,rt1,rt7,rt175,rt254,rt176,rt6,(202544204,1263670),rt439,rt6,rt552,rt1,(159141875,1658641),rt0,rt502,(171383511,1521754),(176474143,1479592),rt440,rt259,rt260,(123606312,2172269),rt102,rt103] [rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt151,rt151,rt151,rt96,rt96,rt96,rt151,rt96,rt96,rt96,rt151,rt96,rt261,rt89,rt89,rt102,rt103],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt2,rt6,rt0,rt0,rt175,rt254,rt176,rt0,rt2,rt439,rt0,rt552,rt1,rt2,rt0,rt6,(171383511,1521754),(176474143,1479592),rt440,rt259,rt260,(123606312,2172269),rt102,rt103] [rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt151,rt151,rt151,rt96,rt96,rt96,rt151,rt96,rt96,rt96,rt151,rt96,rt261,rt89,rt89,rt102,rt103],
quote90 12055 96917085979 4845071315 175844159 1484809 0 0 [rt0,rt0,rt0,rt2,rt2,rt1,rt1,rt28,rt0,rt1,rt167,rt1,rt299,rt1,rt0,rt1,rt215,rt0,rt0,rt168,(49365802,5637067),(91005862,2997792),rt328,rt335,rt336] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt22,rt22,rt22,rt97,rt97,rt97,rt22,rt97,rt97,rt97,rt22,rt97,(129938209,2054028),rt66,rt66,rt335,rt336],
quote90 12055 96917085979 5097892054 145563658 1818727 0 0 [rt2,rt0,rt2,rt1,rt2,rt42,rt1,rt28,rt0,rt1,rt167,rt6,rt0,rt0,rt6,rt0,rt215,rt0,rt0,rt168,rt204,rt205,rt328,rt31,rt58] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt22,rt22,rt22,rt20,rt20,rt20,rt22,rt20,rt20,rt20,rt22,rt20,rt206,rt66,rt66,rt31,rt58],
quote90 12055 96917085979 4808246378 145563658 1818727 0 0 [rt0,rt0,rt1,rt0,rt0,rt42,rt2,rt28,rt0,rt2,rt167,rt2,rt299,rt1,rt503,rt6,rt215,rt0,rt0,rt168,rt204,rt205,rt328,rt31,rt58] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt22,rt22,rt22,rt20,rt20,rt20,rt22,rt20,rt20,rt20,rt22,rt20,rt206,rt66,rt66,rt31,rt58],
quote90 12055 96917085979 5227065254 145563658 1818727 0 0 [rt6,rt0,rt2,rt0,rt0,rt42,rt7,rt28,rt2,rt2,rt167,rt1,rt0,rt0,rt0,rt1,rt215,rt553,rt1,rt168,rt204,rt205,rt328,rt31,rt58] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt22,rt22,rt22,rt20,rt20,rt20,rt22,rt20,rt20,rt20,rt22,rt20,rt206,rt66,rt66,rt31,rt58],
quote90 12055 96917085979 4634974838 145563658 1818727 0 0 [rt2,rt15,rt2,rt47,rt24,rt42,rt47,rt28,rt0,rt15,rt167,rt0,rt6,rt0,rt47,rt2,rt15,rt24,rt2,rt168,rt204,rt205,rt328,rt31,rt58] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt22,rt22,rt22,rt20,rt20,rt20,rt22,rt20,rt20,rt20,rt22,rt20,rt206,rt66,rt66,rt31,rt58],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt6,rt0,rt1,rt2,rt1,rt42,rt7,rt28,rt6,rt0,rt167,rt2,rt0,rt1,rt0,rt1,rt2,rt6,rt1,rt168,rt204,rt205,rt328,rt31,rt58] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt22,rt22,rt22,rt20,rt20,rt20,rt22,rt20,rt20,rt20,rt22,rt20,rt206,rt66,rt66,rt31,rt58],
quote90 12055 96917085979 4528785841 176354749 1480580 0 0 [rt1,rt6,rt0,rt6,rt0,rt300,rt0,rt283,rt0,rt2,(105213279,2571661),rt1,(196398118,1314574),rt2,(184123257,1416239),rt2,(149433360,1769508),(198286538,1298933),rt0,(54267871,5116066),(54654441,5078228),(93074402,2926148),(126774959,2111431),rt337,rt338] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt255,rt255,rt255,rt207,rt207,rt207,rt255,rt207,rt207,rt207,rt255,rt207,(143858700,1844401),rt441,rt441,rt337,rt338],
quote90 0 195318796173 0 325096383 729381 0 0 [rt1,rt2,rt15,rt2,rt2,rt7,rt0,(242708944,1035855),rt2,rt0,(187931840,1384695),rt0,rt2,rt0,rt2,rt0,rt2,rt2,rt0,(96933235,2805118),(61947245,4462550),(95926829,2834292),(145136044,1825166),(118321696,2273733),(131319317,2033230)] [rt194,rt194,rt194,rt194,rt194,rt194,rt194,rt194,rt6,rt504,rt504,rt208,rt208,rt208,rt2,rt208,rt208,rt208,rt6,rt208,(163054456,1613960),(102115613,2654890),(102115613,2654890),(118321696,2273733),(131319317,2033230)],
quote90 12055 96917085979 5039155560 175844159 1484809 0 0 [rt2,rt7,rt2,rt0,rt2,rt216,rt554,rt28,rt2,rt2,rt167,rt0,rt2,rt1,rt2,rt6,rt215,rt2,rt2,rt168,(49660399,5602094),(91121087,2993802),rt328,rt339,rt340] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt22,rt22,rt22,rt97,rt97,rt97,rt22,rt97,rt97,rt97,rt22,rt97,(130713632,2042351),rt66,rt66,rt339,rt340],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt1,rt1,rt0,rt0,rt7,rt42,rt7,rt28,rt2,rt0,rt167,rt2,rt0,rt1,rt2,rt1,rt215,rt0,rt1,rt168,rt204,rt205,rt328,rt31,rt58] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt22,rt22,rt22,rt20,rt20,rt20,rt22,rt20,rt20,rt20,rt22,rt20,rt206,rt66,rt66,rt31,rt58],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt15,rt89,rt2,rt2,rt0,rt42,rt0,rt28,rt6,rt1,rt167,rt6,rt2,rt1,rt503,rt2,rt215,rt0,rt2,rt168,rt204,rt205,rt328,rt31,rt58] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt22,rt22,rt22,rt20,rt20,rt20,rt22,rt20,rt20,rt20,rt22,rt20,rt206,rt66,rt66,rt31,rt58]]
private theorem success : checkAll pk2_29_21_5_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_21_5_0 lg mn ≤ 86171217914204360 := by decide +kernel
theorem cert : Cert pk2_29_21_5_0 vx1 86171217914204360 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_21_5_0 86171217914204360 ≤ 89005192605271203 := by decide +kernel
end pk2_29_21_5_0_v

namespace pk2_29_24_0_0_v
private def lg : Ledger := ⟨vx1,![1274378048633,64777183808,9030107130,236839137],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx25,
vx0,
vx39,
vx26,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2390507821400,700101604397,36614132919,0],
![17256144161000,0,77745556186,1053790992],
vx32,
![0,622974938631,1547813629,0],
vx59] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx21
  | some i => match i.val with
    | 1 => ![635935335967,51513242366,12004901480,249721137]
    | 3 => ![585363822991,51513468655,11046669604,249721459]
    | 4 => ![585363822991,51513468655,11046669604,249721459]
    | 5 => ![2458921017600,120120187074,22681077832,428171374]
    | 7 => ![2100982432600,120120187074,22681077832,428171521]
    | 9 => vx21
    | 10 => vx60
    | 12 => ![2139620769600,120120187074,24425078262,494398724]
    | 13 => vx60
    | 15 => ![2934299073600,120120187847,22681078243,428171374]
    | 16 => ![3949668857600,171303804778,49919123044,290087636]
    | 17 => ![2215789662100,120120187074,22681077875,428171374]
    | 18 => vx21
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt2,rt2,rt0,rt0,rt305,rt0,rt227,rt7,rt1,rt391,rt0,rt2,rt37,rt2,rt1,rt2,rt0,rt6,rt341,rt241,rt242,(160672017,1641167),rt213,rt214] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt43,rt43,rt43,rt59,rt59,rt59,rt43,rt59,rt59,rt59,rt43,rt59,rt284,rt442,rt442,rt213,rt214],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt37,rt7,rt7,rt1,rt7,rt190,rt7,rt111,rt37,rt0,rt263,rt7,rt2,rt1,rt0,rt0,rt443,rt1,rt1,rt247,rt136,rt137,rt444,rt102,rt103] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt29,rt29,rt29,rt8,rt29,rt29,rt29,rt8,rt29,rt142,rt287,rt287,rt102,rt103],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt37,rt0,rt0,rt0,rt0,rt190,rt7,rt111,rt7,rt0,rt263,rt7,rt2,rt7,rt0,rt2,rt443,rt1,rt2,rt247,rt136,rt137,rt444,rt102,rt103] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt29,rt29,rt29,rt8,rt29,rt29,rt29,rt8,rt29,rt142,rt287,rt287,rt102,rt103],
quote90 12055 120119401129 3802197733 208083213 1231389 0 0 [rt0,rt6,rt7,rt0,rt0,rt7,rt6,rt18,rt2,rt0,rt87,rt0,rt0,rt2,rt0,rt1,rt285,rt0,rt1,rt45,rt342,rt343,rt169,rt445,rt446] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt46,rt46,rt46,rt9,rt9,rt9,rt46,rt9,rt9,rt9,rt46,rt9,rt2,rt67,rt67,rt445,rt446],
quote90 12055 120119401129 4112741628 208083213 1231389 0 0 [rt0,rt2,rt1,rt0,rt2,rt7,rt1,rt18,rt0,rt6,rt87,rt0,rt1,rt2,rt2,rt0,rt285,rt0,rt2,rt45,rt85,rt86,rt169,rt112,rt113] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt3,rt9,rt121,rt67,rt67,rt112,rt113],
quote90 12055 120119401129 3756965054 202924386 1260521 0 0 [rt0,rt0,rt2,rt0,rt2,rt7,rt2,rt18,rt0,rt1,rt87,rt7,rt0,rt1,rt2,rt0,rt0,rt2,rt0,rt45,rt85,rt86,rt169,rt112,rt113] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt3,rt9,rt121,rt67,rt67,rt112,rt113],
quote90 12055 120119401129 4271407205 208083213 1231389 0 0 [rt7,rt1,rt2,rt2,rt2,rt88,rt7,rt18,rt1,rt2,rt2,rt1,rt0,rt1,rt6,rt1,rt1,rt0,rt1,rt45,rt85,rt86,rt169,rt112,rt113] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt3,rt9,rt2,rt67,rt67,rt112,rt113],
quote90 12055 120119401129 3544132756 170456489 1529432 0 0 [rt0,rt15,rt6,rt6,rt15,rt2,rt15,rt392,rt0,rt47,rt6,rt0,rt6,rt0,rt24,rt0,rt24,rt24,rt15,rt505,rt506,rt507,rt2,rt447,rt448] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt24,rt248,rt248,rt122,rt122,rt122,rt248,rt122,rt122,rt122,rt248,rt122,(149046801,1773923),rt449,rt449,rt447,rt448],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt1,rt0,rt0,rt0,rt2,rt88,rt7,rt18,rt7,rt0,rt87,rt7,rt0,rt1,rt0,rt6,rt0,rt2,rt0,rt45,rt85,rt86,rt169,rt112,rt113] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt3,rt9,rt2,rt67,rt67,rt112,rt113],
quote90 12055 120119401129 3413699054 202924386 1260521 0 0 [rt0,rt0,rt0,rt1,rt6,rt7,rt1,rt18,rt1,rt1,rt87,rt7,rt1,rt1,rt1,rt0,rt2,rt0,rt2,rt45,rt344,rt345,rt169,rt450,rt451] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt104,rt104,rt104,rt9,rt9,rt9,rt104,rt9,rt9,rt9,rt104,rt9,rt2,rt67,rt67,rt450,rt451],
quote90 0 171303023664 0 250671290 990891 0 0 [rt0,rt0,rt2,rt2,rt1,rt7,rt1,rt37,rt7,rt0,(176421309,1480029),rt7,rt6,rt7,rt15,rt0,rt2,rt0,rt0,rt393,rt346,rt347,(193383358,1339543),rt452,rt453] [rt48,rt48,rt48,rt48,rt48,rt48,rt48,rt48,rt48,rt1,rt1,rt65,rt65,rt65,rt48,rt65,rt65,rt65,rt48,rt65,rt6,rt454,rt454,rt452,rt453],
quote90 12055 120119401129 4040594620 208083213 1231389 0 0 [rt2,rt0,rt0,rt2,rt6,rt7,rt0,rt18,rt0,rt1,rt2,rt0,rt6,rt0,rt0,rt0,rt6,rt0,rt2,rt45,rt348,rt349,rt169,rt455,rt456] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt44,rt44,rt44,rt9,rt9,rt9,rt44,rt9,rt9,rt9,rt44,rt9,rt350,rt67,rt67,rt455,rt456],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt2,rt1,rt0,rt1,rt1,rt7,rt7,rt18,rt7,rt0,rt87,rt7,rt6,rt7,rt2,rt0,rt0,rt1,rt0,rt45,rt85,rt86,rt169,rt112,rt113] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt3,rt9,rt6,rt67,rt67,rt112,rt113],
quote90 12055 120119401129 4366222676 170456489 1529432 0 0 [rt89,rt2,rt2,rt6,rt1,rt7,rt0,rt18,rt0,rt0,rt6,rt1,rt24,rt2,rt2,rt2,rt0,rt2,rt1,rt45,rt85,rt86,rt169,rt112,rt113] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt3,rt9,rt121,rt67,rt67,rt112,rt113]]
private theorem success : checkAll pk2_29_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_24_0_0 lg mn ≤ 107620804277554253 := by decide +kernel
theorem cert : Cert pk2_29_24_0_0 vx1 107620804277554253 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_24_0_0 107620804277554253 ≤ 110616001690918880 := by decide +kernel
end pk2_29_24_0_0_v

namespace pk2_29_24_16_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx25,
vx39,
vx0,
vx26,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2390507821400,427950499184,82588879702,1975665671],
![17256144161001,272151105213,0,0],
vx27,
![0,622974938631,25576961006,0],
![24615451164690,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2100982432599,120120187074,22681078353,428171491]
  | some i => match i.val with
    | 1 => ![635935335966,51513242366,12004901929,249721137]
    | 3 => ![585363822991,51513468655,11046669361,249721890]
    | 4 => ![585363822991,51513468655,11046669361,249721890]
    | 5 => ![2458921017599,120120187074,22681078353,428171374]
    | 7 => vx14
    | 9 => vx14
    | 10 => vx14
    | 12 => ![2139620769599,120120187074,24425078262,545284144]
    | 13 => vx14
    | 15 => ![2934299073599,120120187847,22681078353,428171374]
    | 16 => ![3949668857599,171303804778,49919122708,299769539]
    | 17 => ![2215789662099,120120187074,22681078353,428171374]
    | 18 => vx14
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt2,rt6,rt7,rt305,rt0,rt227,rt7,rt7,rt391,rt7,rt1,rt7,rt0,rt1,rt2,rt2,rt0,rt341,rt241,rt242,rt457,rt177,rt178] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt43,rt43,rt43,rt59,rt59,rt59,rt43,rt59,rt59,rt59,rt43,rt59,rt284,rt262,rt262,rt177,rt178],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt7,rt1,rt2,(308873439,786385),rt190,rt7,rt111,rt1,rt2,rt263,rt1,rt6,rt1,rt1,rt0,rt443,rt0,rt0,rt247,rt136,rt137,rt288,rt73,rt74] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt29,rt29,rt29,rt8,rt29,rt29,rt29,rt8,rt29,rt142,rt89,rt89,rt73,rt74],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt0,rt0,rt2,rt0,rt0,rt423,rt111,rt7,rt1,rt6,rt7,rt2,rt7,rt1,rt0,rt0,rt2,rt0,rt247,rt136,rt137,rt288,rt73,rt74] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt29,rt29,rt29,rt8,rt29,rt29,rt29,rt8,rt29,rt142,rt89,rt89,rt73,rt74],
quote90 12055 120119401129 3802197733 208083213 1231389 0 0 [rt0,rt6,rt1,rt0,rt0,rt1,rt1,rt18,rt2,rt0,rt87,rt2,rt0,rt6,rt0,rt0,rt285,rt2,rt1,rt45,rt342,rt343,rt231,rt306,rt307] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt46,rt6,rt46,rt9,rt9,rt9,rt46,rt9,rt9,rt9,rt46,rt9,rt458,rt114,rt114,rt306,rt307],
quote90 12055 120119401129 4112741628 208083213 1231389 0 0 [rt0,rt2,rt2,rt1,rt0,rt7,rt1,rt18,rt0,rt1,rt87,rt0,rt1,rt0,rt2,rt1,rt285,rt2,rt2,rt45,rt85,rt86,rt231,rt50,rt51] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt3,rt9,rt121,rt114,rt114,rt50,rt51],
quote90 12055 120119401129 3756965054 208083213 1231389 0 0 [rt1,rt1,rt0,rt1,rt7,rt88,rt1,rt18,rt1,rt2,rt87,rt7,rt2,rt1,rt2,rt2,rt0,rt2,rt6,rt45,rt85,rt86,rt231,rt50,rt51] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt3,rt9,rt121,rt114,rt114,rt50,rt51],
quote90 12055 120119401129 4271407205 202924386 1260521 0 0 [rt0,rt0,rt1,rt0,rt7,rt2,rt0,rt18,rt7,rt1,rt87,rt1,rt0,rt1,rt7,rt0,rt1,rt0,rt2,rt45,rt85,rt86,rt231,rt50,rt51] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt3,rt9,rt121,rt114,rt114,rt50,rt51],
quote90 12055 120119401129 3544132756 202924386 1260521 0 0 [rt24,rt15,rt6,rt2,rt2,rt0,rt6,rt392,rt2,rt2,rt15,rt2,rt6,rt0,rt15,rt1,rt15,rt15,rt15,rt505,rt506,rt507,(128530749,2077719),rt555,rt556] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt248,rt248,rt47,rt122,rt122,rt122,rt248,rt122,rt122,rt122,rt248,rt122,(149046801,1773923),rt557,rt557,rt555,rt556],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt2,rt6,rt2,rt1,rt0,rt88,rt7,rt18,rt1,rt0,rt87,rt7,rt1,rt1,rt0,rt0,rt1,rt1,rt2,rt45,rt85,rt86,rt231,rt50,rt51] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt3,rt9,rt121,rt114,rt114,rt50,rt51],
quote90 12055 120119401129 3413699054 202924386 1260521 0 0 [rt0,rt6,rt2,rt0,rt1,rt7,rt2,rt18,rt1,rt1,rt87,rt7,rt0,rt6,rt1,rt1,rt1,rt2,rt0,rt45,rt344,rt345,rt231,rt308,rt309] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt104,rt104,rt104,rt9,rt9,rt9,rt104,rt9,rt9,rt9,rt104,rt9,rt0,rt114,rt114,rt308,rt309],
quote90 0 171303023664 0 202924386 1260521 0 0 [rt2,rt0,rt2,rt2,rt0,rt7,rt2,rt37,rt1,rt0,rt0,rt1,rt1,rt37,rt2,rt6,rt2,rt1,rt6,rt393,rt346,rt347,(157402826,1678500),rt558,rt559] [rt48,rt48,rt48,rt48,rt48,rt48,rt48,rt48,rt48,rt48,rt48,rt65,rt65,rt65,rt48,rt65,rt65,rt65,rt48,rt65,rt0,rt560,rt560,rt558,rt559],
quote90 12055 120119401129 4040594620 208083213 1231389 0 0 [rt0,rt1,rt0,rt2,rt0,rt1,rt0,rt18,rt2,rt2,rt87,rt0,rt2,rt0,rt0,rt1,rt1,rt2,rt1,rt45,rt348,rt349,rt231,rt310,rt311] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt44,rt44,rt44,rt9,rt9,rt9,rt44,rt9,rt9,rt9,rt44,rt9,rt350,rt114,rt114,rt310,rt311],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt0,rt2,rt1,rt6,rt7,rt88,rt1,rt18,rt1,rt2,rt2,rt7,rt1,rt7,rt1,rt2,rt6,rt0,rt0,rt45,rt85,rt86,rt231,rt50,rt51] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt3,rt9,rt2,rt114,rt114,rt50,rt51],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt15,rt6,rt6,rt0,rt0,rt1,rt2,rt18,rt0,rt0,rt298,rt0,rt15,rt0,rt0,rt2,rt6,rt1,rt2,rt45,rt85,rt86,rt231,rt50,rt51] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt3,rt9,rt121,rt114,rt114,rt50,rt51]]
private theorem success : checkAll pk2_29_24_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_24_16_0 lg mn ≤ 106586315728456605 := by decide +kernel
theorem cert : Cert pk2_29_24_16_0 vx1 106586315728456605 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_24_16_0 106586315728456605 ≤ 109581513141821232 := by decide +kernel
end pk2_29_24_16_0_v

namespace pk2_29_24_24_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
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
vx22,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2270117629400,749580607665,107838539528,1141883018],
![16907999857001,0,0,0],
vx0,
![15021219562310,377368402134,1547837783,0],
vx40] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx3
  | some i => match i.val with
    | 1 => vx61
    | 3 => ![585363808968,51513487355,11046669605,249722208]
    | 4 => ![585363808968,51513487355,11046669605,249722208]
    | 5 => vx62
    | 7 => vx3
    | 9 => vx3
    | 10 => vx3
    | 12 => ![2100982432599,120120187074,25034462886,545284144]
    | 13 => vx3
    | 15 => vx33
    | 16 => ![3571469348319,180285070559,56567587199,352393383]
    | 17 => vx63
    | 18 => vx3
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt0,rt2,rt1,rt0,rt305,rt1,rt227,rt1,rt2,rt6,rt7,rt1,rt37,rt6,rt0,rt2,rt1,rt1,rt394,rt243,rt244,(151904536,1741288),rt177,rt178] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt43,rt43,rt43,rt79,rt79,rt79,rt43,rt79,rt79,rt79,rt43,rt79,rt2,rt459,rt459,rt177,rt178],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt7,rt1,rt0,rt1,rt1,rt1,rt111,rt7,rt2,rt264,rt7,rt1,rt37,rt2,rt1,rt0,rt0,rt2,rt265,rt138,rt139,rt460,rt73,rt74] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt32,rt32,rt32,rt8,rt32,rt32,rt32,rt8,rt32,rt351,rt289,rt289,rt73,rt74],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt2,rt0,rt2,rt1,rt190,rt423,rt111,rt1,rt0,rt264,rt7,rt1,rt7,rt0,rt1,(183586900,1420681),rt1,rt0,rt265,rt138,rt139,rt460,rt73,rt74] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt32,rt32,rt32,rt8,rt32,rt32,rt32,rt8,rt32,rt351,rt289,rt289,rt73,rt74],
quote90 12055 120119401129 3802197733 208083213 1231389 0 0 [rt2,rt0,rt1,rt0,rt2,rt88,rt0,rt18,rt0,rt2,rt72,rt1,rt0,rt0,rt0,rt0,rt154,rt0,rt7,rt55,rt395,rt396,rt170,rt306,rt307] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt46,rt46,rt46,rt10,rt10,rt10,rt46,rt10,rt10,rt10,rt46,rt10,rt1,rt68,rt68,rt306,rt307],
quote90 12055 120119401129 4112741628 208083213 1231389 0 0 [rt1,rt1,rt1,rt2,rt1,rt7,rt0,rt18,rt2,rt2,rt72,rt1,rt2,rt0,rt1,rt0,rt154,rt2,rt0,rt55,rt80,rt81,rt170,rt50,rt51] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt3,rt10,rt0,rt68,rt68,rt50,rt51],
quote90 12055 120119401129 3756965054 208083213 1231389 0 0 [rt0,rt0,rt0,rt0,rt1,rt7,rt0,rt18,rt6,rt7,rt72,rt7,rt6,rt7,rt1,rt0,rt2,rt1,rt0,rt55,rt80,rt81,rt170,rt50,rt51] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt3,rt10,rt223,rt68,rt68,rt50,rt51],
quote90 12055 120119401129 4271407205 208083213 1231389 0 0 [rt1,rt2,rt0,rt2,rt0,rt88,rt427,rt18,rt1,rt2,rt72,rt7,rt0,rt7,rt6,rt1,rt0,rt1,rt0,rt55,rt80,rt81,rt170,rt50,rt51] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt3,rt10,rt0,rt68,rt68,rt50,rt51],
quote90 12055 120119401129 3544132756 229673898 1109465 0 0 [rt6,rt15,rt15,rt15,rt6,rt6,rt15,rt397,rt0,rt15,rt2,rt0,rt0,rt0,rt6,rt1,rt6,rt6,rt15,rt398,rt80,rt81,(156433929,1689564),rt50,rt51] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt15,rt3,rt47,rt82,rt82,rt82,rt3,rt82,rt82,rt82,rt15,rt82,rt0,rt461,rt461,rt50,rt51],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt0,rt2,rt2,rt1,rt1,rt88,rt7,rt18,rt7,rt1,rt72,rt1,rt7,rt7,rt0,rt0,rt6,rt0,rt0,rt55,rt80,rt81,rt170,rt50,rt51] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt3,rt10,rt223,rt68,rt68,rt50,rt51],
quote90 12055 120119401129 3413699054 202924386 1260521 0 0 [rt0,rt2,rt0,rt1,rt6,rt1,rt0,rt18,rt2,rt1,rt72,rt1,rt0,rt1,rt508,rt2,rt2,rt6,rt1,rt55,rt399,rt400,rt170,rt308,rt309] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt123,rt123,rt123,rt10,rt10,rt10,rt123,rt10,rt10,rt10,rt123,rt10,rt2,rt68,rt68,rt308,rt309],
quote90 0 180284289740 0 250671290 990891 0 0 [rt1,rt0,rt24,rt2,rt1,rt7,rt2,rt37,rt0,rt0,rt2,rt1,rt0,rt1,rt0,rt0,rt6,rt1,rt1,rt2,(60222544,4597278),(91732203,2972635),(192145281,1349798),(112443232,2399276),(127059586,2105966)] [rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt2,rt0,rt2,rt209,rt209,rt209,rt0,rt209,rt209,rt209,rt0,rt209,rt7,(135190658,1974932),(135190658,1974932),(112443232,2399276),(127059586,2105966)],
quote90 12055 120119401129 4040594620 208083213 1231389 0 0 [rt2,rt0,rt1,rt0,rt2,rt88,rt7,rt18,rt7,rt6,rt72,rt37,rt0,rt7,rt0,rt2,rt2,rt6,rt2,rt55,rt401,rt402,rt170,rt310,rt311] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt44,rt44,rt44,rt10,rt10,rt10,rt44,rt10,rt10,rt10,rt44,rt10,(196871200,1310656),rt68,rt68,rt310,rt311],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt2,rt2,rt0,rt2,rt1,rt1,rt7,rt18,rt1,rt1,rt72,rt7,rt0,rt7,rt0,rt1,rt154,rt2,rt2,rt55,rt80,rt81,rt170,rt50,rt51] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt3,rt10,rt223,rt68,rt68,rt50,rt51],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt6,rt2,rt2,rt24,rt0,rt7,rt1,rt18,rt0,rt0,rt6,rt2,rt15,rt0,rt0,rt1,rt2,rt0,rt0,rt55,rt80,rt81,rt170,rt50,rt51] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt3,rt10,rt223,rt68,rt68,rt50,rt51]]
private theorem success : checkAll pk2_29_24_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_24_24_0 lg mn ≤ 105472577055382578 := by decide +kernel
theorem cert : Cert pk2_29_24_24_0 vx1 105472577055382578 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_24_24_0 105472577055382578 ≤ 108467774468747205 := by decide +kernel
end pk2_29_24_24_0_v

namespace pk2_29_24_8_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx34,
vx35,
vx0,
vx22,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2270117629400,478926677293,115141901435,967748348],
vx64,
![16975947153635,0,0,0],
![0,361068772691,0,5754],
vx65] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2100982558884,120120187074,22681078008,428171491]
  | some i => match i.val with
    | 1 => vx41
    | 3 => vx42
    | 4 => vx42
    | 5 => ![2458921017599,120120187074,22681078244,428171374]
    | 7 => vx17
    | 9 => vx17
    | 10 => vx17
    | 12 => ![2100982558884,120120187074,25034462853,428171391]
    | 13 => vx17
    | 15 => ![2934299073599,120120187074,22681078244,428171374]
    | 16 => ![3571469235600,180285070559,56567587044,352393383]
    | 17 => ![2215789572600,120120187074,22681078244,428171374]
    | 18 => vx17
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt0,rt0,rt2,rt0,rt305,rt1,rt227,rt1,rt0,rt462,rt7,rt6,rt7,rt0,rt2,rt6,rt1,rt0,rt394,rt243,rt244,rt312,rt217,rt218] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt43,rt43,rt43,rt79,rt79,rt79,rt43,rt79,rt79,rt79,rt43,rt79,rt0,rt249,rt249,rt217,rt218],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt7,rt1,rt1,rt7,rt190,rt1,rt111,rt1,rt2,rt264,rt7,rt2,rt1,rt2,rt1,rt0,rt0,rt0,rt265,rt138,rt139,rt219,rt105,rt106] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt32,rt32,rt32,rt8,rt32,rt32,rt32,rt8,rt32,rt6,rt144,rt144,rt105,rt106],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt1,rt1,rt0,rt1,rt190,rt1,rt111,rt1,rt0,rt264,rt1,rt2,rt7,rt0,rt2,rt0,rt0,rt1,rt265,rt138,rt139,rt219,rt105,rt106] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt32,rt32,rt32,rt8,rt32,rt32,rt32,rt8,rt32,rt351,rt144,rt144,rt105,rt106],
quote90 12055 120119401129 3802197733 208083213 1231389 0 0 [rt1,rt1,rt7,rt1,rt1,rt1,rt7,rt18,rt6,rt1,rt72,rt0,rt0,rt0,rt0,rt2,rt154,rt0,rt7,rt55,rt395,rt396,rt115,rt191,rt352] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt46,rt46,rt46,rt10,rt10,rt10,rt46,rt10,rt10,rt10,rt46,rt10,rt0,rt116,rt116,rt191,rt352],
quote90 12055 120119401129 4112741628 208083213 1231389 0 0 [rt0,rt0,rt7,rt2,rt0,rt0,rt1,rt18,rt2,rt0,rt72,rt2,rt1,rt0,rt0,rt0,rt154,rt2,rt2,rt55,rt80,rt81,rt115,rt60,rt61] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt3,rt10,rt0,rt116,rt116,rt60,rt61],
quote90 12055 120119401129 3756965054 208083213 1231389 0 0 [rt0,rt2,rt2,rt0,rt0,rt1,rt2,rt18,rt1,rt7,rt72,rt7,rt0,rt7,rt0,rt2,rt2,rt0,rt1,rt55,rt80,rt81,rt115,rt60,rt61] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt3,rt10,rt223,rt116,rt116,rt60,rt61],
quote90 12055 120119401129 4271407205 208083213 1231389 0 0 [rt0,rt6,rt2,rt0,rt2,rt7,rt1,rt18,rt37,rt0,rt72,rt7,rt1,rt1,rt0,rt0,rt154,rt0,rt0,rt55,rt80,rt81,rt115,rt60,rt61] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt3,rt10,rt223,rt116,rt116,rt60,rt61],
quote90 12055 120119401129 3544132756 229673898 1109465 0 0 [rt2,rt2,rt1,rt1,rt6,(287752375,860598),rt0,rt397,rt7,rt2,rt2,rt7,rt6,rt7,rt6,rt0,rt2,rt0,rt0,rt398,rt80,rt81,(164705007,1595112),rt60,rt61] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt82,rt82,rt82,rt3,rt82,rt82,rt82,rt3,rt82,rt6,rt561,rt561,rt60,rt61],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt2,rt0,rt0,rt2,rt0,rt0,rt2,rt18,rt6,rt6,rt72,rt6,rt1,rt15,rt47,rt0,rt24,rt0,rt0,rt55,rt80,rt81,rt115,rt60,rt61] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt10,rt10,rt10,rt15,rt10,rt10,rt10,rt15,rt10,rt0,rt116,rt116,rt60,rt61],
quote90 12055 120119401129 3413699054 208083213 1231389 0 0 [rt6,rt0,rt6,rt1,rt0,rt1,rt1,rt18,rt0,rt7,rt72,rt0,rt0,rt1,rt1,rt0,rt154,rt2,rt1,rt55,rt399,rt400,rt115,rt191,rt353] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt123,rt123,rt123,rt10,rt10,rt10,rt123,rt10,rt10,rt10,rt123,rt10,rt0,rt116,rt116,rt191,rt353],
quote90 0 180284289740 0 250671290 990891 0 0 [rt1,rt1,rt0,rt1,rt2,rt7,rt0,rt7,rt1,rt1,rt2,rt7,rt0,rt7,rt0,rt1,rt1,rt0,rt0,(162699448,1618014),(60222544,4597278),(91732203,2972635),(200416359,1281293),rt562,rt563] [rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt209,rt209,rt209,rt1,rt209,rt209,rt209,rt1,rt209,rt2,rt564,rt564,rt562,rt563],
quote90 12055 120119401129 4040594620 208083213 1231389 0 0 [rt2,rt0,rt0,rt1,rt0,rt1,rt0,rt18,rt0,rt0,rt72,rt0,rt2,rt0,rt6,rt1,rt154,rt1,rt0,rt55,rt401,rt402,rt115,rt191,rt354] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt44,rt44,rt44,rt10,rt10,rt10,rt15,rt10,rt10,rt10,rt44,rt10,rt0,rt116,rt116,rt191,rt354],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt1,rt0,rt2,rt0,rt1,rt7,rt1,rt18,rt7,rt1,rt72,rt1,rt2,rt7,rt0,rt0,rt6,(243563924,1031027),rt1,rt55,rt80,rt81,rt115,rt60,rt61] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt3,rt10,rt223,rt116,rt116,rt60,rt61],
quote90 12055 120119401129 4366222676 202924386 1260521 0 0 [rt6,rt6,rt24,rt2,rt2,rt1,rt0,rt18,rt2,rt0,rt298,rt2,rt15,rt1,rt0,rt2,rt154,rt0,rt1,rt55,rt80,rt81,rt115,rt60,rt61] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt3,rt10,rt0,rt116,rt116,rt60,rt61]]
private theorem success : checkAll pk2_29_24_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_24_8_0 lg mn ≤ 106211416589212365 := by decide +kernel
theorem cert : Cert pk2_29_24_8_0 vx1 106211416589212365 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_24_8_0 106211416589212365 ≤ 109206614002576992 := by decide +kernel
end pk2_29_24_8_0_v

namespace pk2_29_25_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx25,
vx0,
vx0,
![0,101758299201,0,1475541057],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2390507821400,427950499184,40085837902,1053790992],
![17256144161001,272151105213,74273851203,0],
vx0,
![16624797967360,622974938631,1547813629,0],
vx59] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx43
  | some i => match i.val with
    | 1 => ![635935335966,51513242366,12004901481,249721137]
    | 3 => vx44
    | 4 => vx44
    | 5 => ![2458921017599,120120187074,22681077832,428171374]
    | 7 => ![2100982432599,120120187074,22681077832,428171521]
    | 9 => vx43
    | 10 => vx43
    | 12 => ![2139620769599,120120187074,24425078523,562503619]
    | 13 => ![2100982432599,120120187074,22681077806,428171521]
    | 15 => ![2934299073599,120120187847,22681078243,428171374]
    | 16 => ![3949668857599,171303804778,49919123044,290087636]
    | 17 => ![2215789662099,120120187074,22681077790,428171374]
    | 18 => vx43
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt0,rt7,rt0,rt1,rt305,rt1,rt227,rt1,rt0,rt391,rt7,rt6,rt7,rt2,rt1,rt2,(221459906,1155850),rt0,rt341,rt241,rt242,(160672017,1641167),rt213,rt214] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt43,rt43,rt43,rt59,rt59,rt59,rt43,rt59,rt59,rt59,rt43,rt59,rt6,rt442,rt442,rt213,rt214],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt7,rt1,rt2,rt0,rt190,rt7,rt111,rt1,rt0,rt263,rt7,rt2,rt7,rt2,rt2,rt2,rt0,rt0,rt247,rt136,rt137,rt444,rt102,rt103] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt29,rt29,rt29,rt8,rt29,rt29,rt29,rt8,rt29,rt142,rt287,rt287,rt102,rt103],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt0,rt2,rt1,rt1,rt190,rt423,rt111,rt7,rt2,rt263,rt1,rt0,rt7,rt0,rt1,rt6,rt1,rt1,rt247,rt136,rt137,rt444,rt102,rt103] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt29,rt29,rt29,rt8,rt29,rt29,rt29,rt8,rt29,rt142,rt287,rt287,rt102,rt103],
quote90 12055 120119401129 3802197733 208083213 1231389 0 0 [rt1,rt6,rt6,rt1,rt0,rt7,rt2,rt18,rt1,rt6,rt87,rt0,rt0,rt0,rt2,rt6,rt285,rt7,rt7,rt45,rt342,rt343,rt169,rt445,rt446] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt46,rt9,rt9,rt9,rt46,rt9,rt9,rt9,rt46,rt9,rt458,rt67,rt67,rt445,rt446],
quote90 12055 120119401129 4112741628 208083213 1231389 0 0 [rt1,rt2,rt1,rt0,rt0,rt7,rt0,rt18,rt0,rt2,rt87,rt2,rt0,rt2,rt0,rt0,rt285,rt2,rt0,rt45,rt85,rt86,rt169,rt112,rt113] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt3,rt9,rt121,rt67,rt67,rt112,rt113],
quote90 12055 120119401129 3756965054 208083213 1231389 0 0 [rt2,rt1,rt0,rt0,rt1,rt7,rt0,rt18,rt0,rt7,rt2,rt7,rt1,rt7,rt0,rt1,rt0,rt0,rt1,rt45,rt85,rt86,rt169,rt112,rt113] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt3,rt9,rt121,rt67,rt67,rt112,rt113],
quote90 12055 120119401129 4271407205 208083213 1231389 0 0 [rt6,rt0,rt0,rt0,rt2,rt7,rt1,rt18,rt7,rt1,rt87,rt37,rt2,rt7,rt2,rt2,rt6,rt0,rt6,rt45,rt85,rt86,rt169,rt112,rt113] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt3,rt9,rt121,rt67,rt67,rt112,rt113],
quote90 12055 120119401129 3544132756 170456489 1529432 0 0 [rt6,rt15,rt15,rt2,rt24,rt2,rt15,rt392,rt0,rt89,rt47,rt1,rt24,rt2,rt6,rt0,rt6,rt24,rt15,rt505,rt506,rt507,(164511281,1597324),rt447,rt448] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt248,rt248,rt15,rt122,rt122,rt122,rt15,rt122,rt122,rt122,rt15,rt122,rt2,rt449,rt449,rt447,rt448],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt1,rt2,rt0,rt1,rt6,rt88,rt427,rt18,rt7,rt2,rt6,rt7,rt0,rt7,rt0,rt0,rt0,rt0,rt0,rt45,rt85,rt86,rt169,rt112,rt113] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt3,rt9,rt121,rt67,rt67,rt112,rt113],
quote90 12055 120119401129 3413699054 202924386 1260521 0 0 [rt1,rt0,rt2,rt1,rt0,rt1,rt2,rt18,rt2,rt37,rt87,rt0,rt0,rt0,rt1,rt2,rt1,rt0,rt0,rt45,rt344,rt345,rt169,rt450,rt451] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt104,rt104,rt104,rt9,rt9,rt9,rt104,rt9,rt9,rt9,rt104,rt9,rt458,rt67,rt67,rt450,rt451],
quote90 0 171303023664 0 202924386 1260521 0 0 [rt0,rt2,rt1,rt0,rt2,rt7,rt0,rt37,rt37,rt1,rt1,rt7,rt0,rt7,rt2,rt2,rt0,rt0,rt1,rt393,rt346,rt347,(193383358,1339543),rt452,rt453] [rt48,rt48,rt48,rt48,rt48,rt48,rt48,rt48,rt48,rt48,rt1,rt65,rt65,rt65,rt48,rt65,rt65,rt65,rt1,rt65,rt0,rt454,rt454,rt452,rt453],
quote90 12055 120119401129 4040594620 208083213 1231389 0 0 [rt2,rt2,rt1,rt0,rt2,rt1,rt2,rt18,rt0,rt0,rt87,rt1,rt1,rt0,rt0,rt0,rt2,rt1,rt0,rt45,rt348,rt349,rt169,rt455,rt456] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt44,rt44,rt44,rt9,rt9,rt9,rt44,rt9,rt9,rt9,rt44,rt9,rt350,rt67,rt67,rt455,rt456],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt6,rt1,rt2,rt1,rt7,rt1,rt7,rt18,rt1,rt1,rt87,rt7,rt0,rt37,rt6,rt1,rt0,rt6,rt0,rt45,rt85,rt86,rt169,rt112,rt113] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt3,rt9,rt121,rt67,rt67,rt112,rt113],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt47,rt47,rt6,rt47,rt0,rt7,rt0,rt18,rt2,rt6,rt298,rt0,rt2,rt0,rt1,rt0,rt2,rt2,rt0,rt45,rt85,rt86,rt169,rt112,rt113] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt3,rt9,rt6,rt67,rt67,rt112,rt113]]
private theorem success : checkAll pk2_29_25_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_0_0 lg mn ≤ 105342507263459706 := by decide +kernel
theorem cert : Cert pk2_29_25_0_0 vx1 105342507263459706 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_0_0 105342507263459706 ≤ 108241382828299949 := by decide +kernel
end pk2_29_25_0_0_v

namespace pk2_29_25_16_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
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
vx26,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2390507821400,700101604397,44818311992,0],
![17256144161001,0,37770567710,1975665671],
vx27,
![0,393184313199,25576961006,0],
vx40] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx14
  | some i => match i.val with
    | 1 => ![635935335966,51513242366,12004901929,249721137]
    | 3 => ![585363822991,51513468656,11046669361,249721890]
    | 4 => ![585363822991,51513468656,11046669361,249721890]
    | 5 => ![2458921017599,120120187074,22681078353,428171374]
    | 7 => vx14
    | 9 => vx14
    | 10 => vx14
    | 12 => ![2139620769599,120120187074,24425078262,545284144]
    | 13 => vx14
    | 15 => ![2934299073599,120120187074,22681078353,428171374]
    | 16 => ![3949668857599,171303806390,49919122708,299769539]
    | 17 => ![2215789662099,120120187074,22681078353,428171374]
    | 18 => vx14
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt1,rt0,rt0,rt2,rt305,rt2,rt227,rt0,rt0,rt391,rt1,rt6,rt7,rt0,rt0,rt2,rt0,rt2,rt341,rt241,rt242,rt457,rt177,rt178] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt43,rt43,rt43,rt59,rt59,rt59,rt43,rt59,rt59,rt59,rt43,rt59,rt284,rt262,rt262,rt177,rt178],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt7,rt7,rt2,rt7,rt1,rt423,rt111,rt1,rt6,rt263,rt37,rt1,rt1,rt0,rt1,rt443,rt6,rt0,rt247,rt136,rt137,rt288,rt73,rt74] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt29,rt29,rt29,rt8,rt29,rt29,rt29,rt8,rt29,rt6,rt89,rt89,rt73,rt74],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt0,rt1,rt0,rt1,rt0,rt1,rt111,rt7,rt0,rt263,rt1,rt1,rt1,rt0,rt0,rt0,rt0,rt2,rt247,rt136,rt137,rt288,rt73,rt74] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt29,rt29,rt29,rt8,rt29,rt29,rt29,rt8,rt29,rt142,rt89,rt89,rt73,rt74],
quote90 12055 120119401129 3802197733 208083213 1231389 0 0 [rt0,rt1,rt7,rt0,rt1,rt1,rt1,rt18,rt0,rt1,rt87,rt2,rt0,rt2,rt0,rt2,rt285,rt2,rt7,rt45,rt342,rt343,rt231,rt306,rt307] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt46,rt46,rt46,rt9,rt9,rt9,rt46,rt9,rt9,rt9,rt46,rt9,rt458,rt114,rt114,rt306,rt307],
quote90 12055 120119401129 4112741628 208083213 1231389 0 0 [rt1,rt1,rt2,rt0,rt0,rt1,rt0,rt18,rt0,rt2,rt2,rt0,rt2,rt1,rt0,rt0,rt1,rt2,rt0,rt45,rt85,rt86,rt231,rt50,rt51] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt3,rt9,rt6,rt114,rt114,rt50,rt51],
quote90 12055 120119401129 3756965054 208083213 1231389 0 0 [rt1,rt6,rt6,rt0,rt6,rt88,rt7,rt18,rt1,rt6,rt2,rt37,rt0,rt37,rt1,rt1,rt2,rt1,rt2,rt45,rt85,rt86,rt231,rt50,rt51] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt3,rt9,rt121,rt114,rt114,rt50,rt51],
quote90 12055 120119401129 4271407205 208083213 1231389 0 0 [rt1,rt2,rt0,rt0,rt1,rt0,rt0,rt18,rt1,rt1,rt87,rt7,rt0,rt0,rt0,rt0,rt2,rt2,rt0,rt45,rt85,rt86,rt231,rt50,rt51] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt3,rt9,rt121,rt114,rt114,rt50,rt51],
quote90 12055 120119401129 3544132756 224083216 1141036 0 0 [rt15,rt2,rt6,rt24,rt2,rt2,rt15,rt392,rt6,rt2,rt2,rt1,rt15,rt2,rt47,rt0,rt6,rt6,rt6,rt505,rt506,rt507,(128530749,2077719),rt555,rt556] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt47,rt248,rt15,rt122,rt122,rt122,rt248,rt122,rt122,rt122,rt248,rt122,(149046801,1773923),rt557,rt557,rt555,rt556],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt1,rt1,rt0,rt2,rt1,rt88,rt1,rt18,rt7,rt2,rt2,rt7,rt2,rt37,rt0,rt6,rt0,rt0,rt2,rt45,rt85,rt86,rt231,rt50,rt51] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt3,rt9,rt121,rt114,rt114,rt50,rt51],
quote90 12055 120119401129 3413699054 208083213 1231389 0 0 [rt1,rt1,rt2,rt2,rt0,rt7,rt0,rt18,rt0,rt7,rt2,rt1,rt1,rt0,rt1,rt0,rt0,rt1,rt0,rt45,rt344,rt345,rt231,rt308,rt309] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt104,rt104,rt104,rt9,rt9,rt9,rt104,rt9,rt9,rt9,rt104,rt9,rt0,rt114,rt114,rt308,rt309],
quote90 0 171303023664 0 250671290 990891 0 0 [rt0,rt1,rt2,rt0,rt2,rt7,rt0,(330764344,714300),rt7,rt1,rt0,rt1,rt6,rt7,rt0,rt1,rt6,rt0,rt2,rt393,rt346,rt347,(157402826,1678500),rt558,rt559] [rt48,rt48,rt48,rt48,rt48,rt48,rt48,rt48,rt1,rt1,rt48,rt65,rt65,rt65,rt48,rt65,rt65,rt65,rt48,rt65,rt1,rt560,rt560,rt558,rt559],
quote90 12055 120119401129 4040594620 208083213 1231389 0 0 [rt0,rt0,rt0,rt2,rt1,rt7,rt1,rt18,rt0,rt0,rt87,rt0,rt0,rt0,rt0,rt6,rt0,rt2,rt0,rt45,rt348,rt349,rt231,rt310,rt311] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt44,rt44,rt44,rt9,rt9,rt9,rt44,rt9,rt9,rt9,rt44,rt9,rt350,rt114,rt114,rt310,rt311],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt0,rt2,rt1,rt1,rt1,rt7,rt1,rt18,rt7,rt1,rt87,rt1,rt0,rt7,rt0,rt1,rt0,rt0,rt1,rt45,rt85,rt86,rt231,rt50,rt51] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt3,rt9,rt2,rt114,rt114,rt50,rt51],
quote90 12055 120119401129 4366222676 202924386 1260521 0 0 [rt24,rt15,rt47,rt6,rt1,rt1,rt0,rt18,rt2,rt1,rt6,rt0,rt15,rt0,rt2,rt2,rt2,rt1,rt1,rt45,rt85,rt86,rt231,rt50,rt51] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt3,rt9,rt121,rt114,rt114,rt50,rt51]]
private theorem success : checkAll pk2_29_25_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_16_0 lg mn ≤ 104308018411886539 := by decide +kernel
theorem cert : Cert pk2_29_25_16_0 vx1 104308018411886539 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_16_0 104308018411886539 ≤ 107206893976726782 := by decide +kernel
end pk2_29_25_16_0_v

namespace pk2_29_25_1_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx25,
vx39,
vx0,
vx26,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2390507821400,700101604397,36614132919,0],
![17256144161000,0,77745556186,1053790992],
vx0,
![16624797967360,622974938631,1547813629,0],
vx59] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx21
  | some i => match i.val with
    | 1 => ![635935335967,51513242366,12004901481,249721137]
    | 3 => vx44
    | 4 => vx44
    | 5 => ![2458921017600,120120187074,22681077790,428171374]
    | 7 => ![2100982432600,120120187074,22681077832,428171521]
    | 9 => vx21
    | 10 => vx60
    | 12 => ![2139620769600,120120187074,24425078523,443495634]
    | 13 => vx21
    | 15 => ![2934299073600,120120187847,22681078243,428171374]
    | 16 => ![3949668857600,171303804778,49919123044,290087636]
    | 17 => ![2215789662100,120120187074,22681077875,428171374]
    | 18 => vx21
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt0,rt2,rt0,rt1,rt1,rt227,rt7,rt2,rt391,rt7,rt0,rt1,rt0,rt0,rt2,rt0,rt0,rt341,rt241,rt242,(160672017,1641167),rt213,rt214] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt43,rt43,rt43,rt59,rt59,rt59,rt43,rt59,rt59,rt59,rt43,rt59,rt284,rt442,rt442,rt213,rt214],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt1,rt7,rt1,(308873439,786385),rt1,rt7,rt111,rt37,rt1,rt263,rt1,rt0,rt7,rt1,rt0,rt2,rt0,rt6,rt247,rt136,rt137,rt444,rt102,rt103] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt29,rt29,rt29,rt8,rt29,rt29,rt29,rt8,rt29,rt142,rt287,rt287,rt102,rt103],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt2,rt2,rt2,rt1,rt1,rt1,rt111,rt7,rt0,rt263,rt7,rt0,rt7,rt2,rt1,rt2,rt0,rt0,rt247,rt136,rt137,rt444,rt102,rt103] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt29,rt29,rt29,rt8,rt29,rt29,rt29,rt8,rt29,rt142,rt287,rt287,rt102,rt103],
quote90 12055 120119401129 3802197733 208083213 1231389 0 0 [rt0,rt1,rt2,rt6,rt0,rt7,rt1,rt18,rt7,rt1,rt87,rt0,rt0,rt2,rt1,rt2,rt1,rt0,rt1,rt45,rt342,rt343,rt169,rt445,rt446] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt46,rt46,rt46,rt9,rt9,rt9,rt46,rt9,rt9,rt9,rt46,rt9,rt6,rt67,rt67,rt445,rt446],
quote90 12055 120119401129 4112741628 208083213 1231389 0 0 [rt0,rt6,rt1,rt2,rt6,rt1,rt2,rt18,rt7,rt0,rt87,rt6,rt0,rt0,rt2,rt1,rt285,rt2,rt0,rt45,rt85,rt86,rt169,rt112,rt113] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt3,rt9,rt121,rt67,rt67,rt112,rt113],
quote90 12055 120119401129 3756965054 208083213 1231389 0 0 [rt6,rt0,rt1,rt2,rt2,rt7,rt0,rt18,rt0,rt7,rt6,rt1,rt1,rt37,rt2,rt1,rt6,rt2,rt6,rt45,rt85,rt86,rt169,rt112,rt113] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt3,rt9,rt121,rt67,rt67,rt112,rt113],
quote90 12055 120119401129 4271407205 208083213 1231389 0 0 [rt0,rt0,rt0,rt0,rt1,rt88,rt1,rt18,rt1,rt6,rt6,rt7,rt1,rt7,rt0,rt0,rt0,(243563924,1031027),rt2,rt45,rt85,rt86,rt169,rt112,rt113] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt3,rt9,rt121,rt67,rt67,rt112,rt113],
quote90 12055 120119401129 3544132756 202924386 1260521 0 0 [rt24,rt24,rt24,rt15,rt15,rt1,rt15,rt392,rt1,rt2,rt6,rt0,rt2,rt0,rt15,rt0,rt6,rt6,rt15,rt505,rt506,rt507,(164511281,1597324),rt447,rt448] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt248,rt15,rt248,rt122,rt122,rt122,rt24,rt122,rt122,rt122,rt248,rt122,rt2,rt449,rt449,rt447,rt448],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt0,rt1,rt0,rt1,rt1,rt7,rt7,rt18,rt7,rt0,rt87,rt7,rt0,rt7,rt6,rt0,rt0,rt1,rt2,rt45,rt85,rt86,rt169,rt112,rt113] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt3,rt9,rt6,rt67,rt67,rt112,rt113],
quote90 12055 120119401129 3413699054 208083213 1231389 0 0 [rt1,rt1,rt2,rt2,rt2,rt7,rt2,rt18,rt2,rt7,rt87,rt7,rt2,rt1,rt7,rt0,rt2,rt2,rt1,rt45,rt344,rt345,rt169,rt450,rt451] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt104,rt104,rt104,rt9,rt9,rt9,rt104,rt9,rt9,rt9,rt104,rt9,rt2,rt67,rt67,rt450,rt451],
quote90 0 171303023664 0 250671290 990891 0 0 [rt0,rt2,rt2,rt1,rt6,rt7,rt1,rt37,rt1,rt2,rt1,rt37,rt2,rt7,rt1,rt1,rt1,rt1,rt1,rt393,rt346,rt347,(193383358,1339543),rt452,rt453] [rt48,rt48,rt48,rt48,rt48,rt48,rt48,rt48,rt48,rt48,rt1,rt65,rt65,rt65,rt1,rt65,rt65,rt65,rt1,rt65,rt0,rt454,rt454,rt452,rt453],
quote90 12055 120119401129 4040594620 208083213 1231389 0 0 [rt1,rt2,rt0,rt2,rt0,rt1,rt2,rt18,rt1,rt2,rt6,rt2,rt1,rt6,rt1,rt2,rt2,rt0,rt0,rt45,rt348,rt349,rt169,rt455,rt456] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt44,rt44,rt44,rt9,rt9,rt9,rt44,rt9,rt9,rt9,rt44,rt9,rt350,rt67,rt67,rt455,rt456],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt2,rt0,rt0,rt1,rt37,rt1,rt1,rt18,rt1,rt2,rt87,rt1,rt0,rt7,rt0,rt2,rt1,rt0,rt2,rt45,rt85,rt86,rt169,rt112,rt113] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt3,rt9,rt2,rt67,rt67,rt112,rt113],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt2,rt47,rt2,rt47,rt2,rt1,rt0,rt18,rt1,rt1,rt298,rt6,rt15,rt0,rt0,rt0,rt0,rt2,rt2,rt45,rt85,rt86,rt169,rt112,rt113] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt3,rt9,rt121,rt67,rt67,rt112,rt113]]
private theorem success : checkAll pk2_29_25_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_1_0 lg mn ≤ 102736016907221254 := by decide +kernel
theorem cert : Cert pk2_29_25_1_0 vx1 102736016907221254 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_1_0 102736016907221254 ≤ 105569991598288097 := by decide +kernel
end pk2_29_25_1_0_v

namespace pk2_29_25_24_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx34,
vx0,
vx35,
vx22,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2270117629400,749580607665,55316118789,0],
![16907999857001,0,52522420739,1141883018],
vx0,
![15021219562310,377368402134,1547837783,0],
vx40] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx3
  | some i => match i.val with
    | 1 => vx61
    | 3 => vx45
    | 4 => vx45
    | 5 => vx62
    | 7 => vx3
    | 9 => vx3
    | 10 => vx3
    | 12 => ![2100982432599,120120187074,25034462886,494398724]
    | 13 => vx3
    | 15 => vx33
    | 16 => ![3403790048599,243317094774,59515262624,392568034]
    | 17 => vx63
    | 18 => vx3
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt0,rt0,rt2,rt6,rt305,rt0,rt227,rt7,rt1,rt462,rt7,rt6,rt7,rt0,rt0,rt6,rt0,rt2,rt394,rt243,rt244,(151904536,1741288),rt177,rt178] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt43,rt43,rt43,rt79,rt79,rt79,rt43,rt79,rt79,rt79,rt43,rt79,rt0,rt459,rt459,rt177,rt178],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt37,rt7,rt1,rt1,rt190,rt7,rt111,rt7,rt0,rt264,rt7,rt6,rt7,rt2,rt0,rt0,rt1,rt0,rt265,rt138,rt139,rt460,rt73,rt74] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt32,rt32,rt32,rt8,rt32,rt32,rt32,rt8,rt32,rt6,rt289,rt289,rt73,rt74],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt37,rt1,rt0,rt1,rt1,rt190,rt7,rt111,rt7,rt0,rt264,rt1,rt2,rt1,rt2,rt0,rt2,rt1,rt1,rt265,rt138,rt139,rt460,rt73,rt74] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt32,rt32,rt32,rt8,rt32,rt32,rt32,rt8,rt32,rt351,rt289,rt289,rt73,rt74],
quote90 12055 120119401129 3802197733 208083213 1231389 0 0 [rt2,rt2,rt1,rt0,rt0,rt7,rt0,rt18,rt0,rt0,rt72,rt6,rt1,rt2,rt0,rt2,rt154,rt2,rt1,rt55,rt395,rt396,rt170,rt306,rt307] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt46,rt46,rt46,rt10,rt10,rt10,rt46,rt10,rt10,rt10,rt46,rt10,rt0,rt68,rt68,rt306,rt307],
quote90 12055 120119401129 4112741628 208083213 1231389 0 0 [rt1,rt1,rt0,rt2,rt1,rt0,rt1,rt18,rt0,rt0,rt6,rt1,rt2,rt6,rt1,rt2,rt154,rt2,rt1,rt55,rt80,rt81,rt170,rt50,rt51] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt3,rt10,rt223,rt68,rt68,rt50,rt51],
quote90 12055 120119401129 3756965054 202924386 1260521 0 0 [rt1,rt2,rt0,rt0,rt2,rt7,rt1,rt18,rt2,rt1,rt72,rt7,rt0,rt7,rt6,rt1,rt0,rt1,rt1,rt55,rt80,rt81,rt170,rt50,rt51] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt3,rt10,rt2,rt68,rt68,rt50,rt51],
quote90 12055 120119401129 4271407205 208083213 1231389 0 0 [rt2,rt0,rt1,rt0,rt0,rt88,rt7,rt18,rt37,rt0,rt72,rt7,rt2,rt7,rt2,rt1,rt0,rt1,rt2,rt55,rt80,rt81,rt170,rt50,rt51] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt3,rt10,rt2,rt68,rt68,rt50,rt51],
quote90 12055 120119401129 3544132756 202924386 1260521 0 0 [rt6,rt6,rt24,rt6,rt2,rt0,rt6,rt397,rt1,rt89,rt6,rt0,rt15,rt0,rt47,rt0,rt2,rt15,rt2,rt398,rt80,rt81,(156433929,1689564),rt50,rt51] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt24,rt15,rt15,rt82,rt82,rt82,rt24,rt82,rt82,rt82,rt3,rt82,rt223,rt461,rt461,rt50,rt51],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt1,rt2,rt6,rt2,rt1,rt88,rt7,rt18,rt1,rt2,rt72,rt1,rt0,rt7,rt0,rt1,rt0,rt0,rt0,rt55,rt80,rt81,rt170,rt50,rt51] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt3,rt10,rt223,rt68,rt68,rt50,rt51],
quote90 12055 120119401129 3413699054 170456489 1529432 0 0 [rt1,rt0,rt2,rt0,rt0,rt1,rt0,rt18,rt1,rt7,rt72,rt1,rt2,rt2,rt508,rt2,rt0,rt2,rt0,rt55,rt399,rt400,rt170,rt308,rt309] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt123,rt123,rt123,rt10,rt10,rt10,rt123,rt10,rt10,rt10,rt123,rt10,rt0,rt68,rt68,rt308,rt309],
quote90 0 243316313955 0 202924386 1260521 0 0 [rt0,rt0,rt6,rt0,rt2,rt7,rt6,rt37,rt1,rt1,rt0,rt0,rt0,rt2,rt1,rt7,rt2,rt6,rt0,rt0,(58493892,4733944),(91056077,2996053),(195483532,1322149),(111944052,2411178),(126718081,2112523)] [rt355,rt355,rt355,rt355,rt355,rt355,rt0,rt355,rt6,rt0,rt355,rt509,rt509,rt2,rt2,rt509,rt2,rt509,rt0,rt509,rt1,(137539403,1939563),(137539403,1939563),(111944052,2411178),(126718081,2112523)],
quote90 12055 120119401129 4040594620 208083213 1231389 0 0 [rt0,rt1,rt1,rt0,rt0,rt88,rt1,rt18,rt7,rt2,rt6,rt7,rt6,rt7,rt1,rt1,rt154,rt0,rt0,rt55,rt401,rt402,rt170,rt310,rt311] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt44,rt44,rt44,rt10,rt10,rt10,rt44,rt10,rt10,rt10,rt44,rt10,rt0,rt68,rt68,rt310,rt311],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt0,rt0,rt1,rt1,rt7,rt1,rt427,rt18,rt1,rt0,rt72,rt37,rt1,rt1,rt2,rt0,rt0,rt0,rt1,rt55,rt80,rt81,rt170,rt50,rt51] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt3,rt10,rt0,rt68,rt68,rt50,rt51],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt47,rt24,rt6,rt15,rt6,rt7,rt2,rt18,rt1,rt15,rt298,rt0,rt2,rt1,rt6,rt1,rt0,rt2,rt1,rt55,rt80,rt81,rt170,rt50,rt51] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt3,rt10,rt0,rt68,rt68,rt50,rt51]]
private theorem success : checkAll pk2_29_25_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_24_0 lg mn ≤ 103194279543167704 := by decide +kernel
theorem cert : Cert pk2_29_25_24_0 vx1 103194279543167704 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_24_0 103194279543167704 ≤ 106093155108007947 := by decide +kernel
end pk2_29_25_24_0_v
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

namespace pk2_29_25_25_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx34,
vx35,
vx0,
vx22,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2270117629400,749580607665,55316118789,1141883018],
![16907999857001,0,52522420739,0],
![15021219562310,0,0,0],
![0,377368402134,1547837783,0],
vx40] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx3
  | some i => match i.val with
    | 1 => vx61
    | 3 => vx45
    | 4 => vx45
    | 5 => vx62
    | 7 => vx3
    | 9 => vx3
    | 10 => vx3
    | 12 => ![2100982432599,120120187074,25034462886,510011291]
    | 13 => vx3
    | 15 => vx33
    | 16 => ![3402212189600,188693647347,59542999131,352393383]
    | 17 => vx63
    | 18 => vx3
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt2,rt1,rt0,rt2,rt1,rt2,rt227,rt7,rt0,rt462,rt37,rt1,rt7,rt0,rt0,rt2,rt1,rt0,rt394,rt243,rt244,(151904536,1741288),rt177,rt178] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt43,rt43,rt43,rt79,rt79,rt79,rt43,rt79,rt79,rt79,rt43,rt79,rt0,rt459,rt459,rt177,rt178],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt37,rt1,rt1,rt7,rt1,rt7,rt111,rt1,rt1,rt264,rt7,rt0,rt37,rt6,rt1,rt0,rt6,rt0,rt265,rt138,rt139,rt460,rt73,rt74] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt32,rt32,rt32,rt8,rt32,rt32,rt32,rt8,rt32,rt351,rt289,rt289,rt73,rt74],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt1,rt2,rt0,rt0,rt190,rt7,rt111,rt1,rt0,rt264,rt37,rt0,rt7,rt0,rt2,rt2,rt0,rt0,rt265,rt138,rt139,rt460,rt73,rt74] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt32,rt32,rt32,rt8,rt32,rt32,rt32,rt8,rt32,rt2,rt289,rt289,rt73,rt74],
quote90 12055 120119401129 3802197733 208083213 1231389 0 0 [rt2,rt0,rt2,rt2,rt1,rt7,rt0,rt18,rt0,rt2,rt72,rt2,rt1,rt1,rt0,rt1,rt154,rt1,(276626664,899691),rt55,rt395,rt396,rt170,rt306,rt307] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt46,rt46,rt46,rt10,rt10,rt10,rt46,rt10,rt10,rt10,rt46,rt10,rt0,rt68,rt68,rt306,rt307],
quote90 12055 120119401129 4112741628 208083213 1231389 0 0 [rt0,rt1,rt0,rt2,rt1,rt1,rt0,rt18,rt2,rt1,rt72,rt0,rt1,rt2,rt0,rt1,rt154,rt6,rt15,rt55,rt80,rt81,rt170,rt50,rt51] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt3,rt10,rt2,rt68,rt68,rt50,rt51],
quote90 12055 120119401129 3756965054 208083213 1231389 0 0 [rt1,rt0,rt2,rt0,rt1,rt1,rt0,rt18,rt1,rt7,rt72,rt7,rt2,rt7,rt0,rt2,rt0,rt2,rt2,rt55,rt80,rt81,rt170,rt50,rt51] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt3,rt10,rt0,rt68,rt68,rt50,rt51],
quote90 12055 120119401129 4271407205 208083213 1231389 0 0 [rt1,rt2,rt2,rt1,rt6,rt88,rt1,rt18,rt1,rt0,rt72,rt7,rt0,rt7,rt2,rt2,rt0,rt1,rt0,rt55,rt80,rt81,rt170,rt50,rt51] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt3,rt10,rt2,rt68,rt68,rt50,rt51],
quote90 12055 120119401129 3544132756 229673898 1109465 0 0 [rt47,rt6,rt15,rt24,rt15,rt0,rt2,rt397,rt1,rt47,rt24,rt1,rt47,rt1,rt15,rt0,rt2,rt15,rt6,rt398,rt80,rt81,(156433929,1689564),rt50,rt51] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt82,rt82,rt82,rt3,rt82,rt82,rt82,rt15,rt82,rt223,rt461,rt461,rt50,rt51],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt0,rt1,rt2,rt6,rt0,rt88,rt1,rt18,rt7,rt2,rt72,rt7,rt0,rt7,rt6,rt0,rt0,rt2,rt0,rt55,rt80,rt81,rt170,rt50,rt51] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt3,rt10,rt0,rt68,rt68,rt50,rt51],
quote90 12055 120119401129 3413699054 202924386 1260521 0 0 [rt2,rt0,rt1,rt1,rt1,rt88,rt1,rt18,rt0,rt1,rt72,rt7,rt0,rt6,rt508,rt2,rt0,rt1,rt1,rt55,rt399,rt400,rt170,rt308,rt309] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt123,rt123,rt123,rt10,rt10,rt10,rt123,rt10,rt10,rt10,rt123,rt10,rt223,rt68,rt68,rt308,rt309],
quote90 0 188692846140 0 250671290 990891 0 0 [rt0,rt0,rt15,rt0,rt2,rt7,rt1,rt1,rt0,rt2,rt2,rt0,rt0,rt0,rt2,rt0,rt1,rt0,rt2,rt0,(58477626,4735230),(91049715,2996274),(195514944,1321889),(111939355,2411290),(126714867,2112584)] [rt224,rt224,rt224,rt224,rt224,rt224,rt224,rt224,rt2,rt224,rt0,rt290,rt290,rt290,rt6,rt290,rt290,rt2,rt224,rt290,rt1,(137561504,1939230),(137561504,1939230),(111939355,2411290),(126714867,2112584)],
quote90 12055 120119401129 4040594620 208083213 1231389 0 0 [rt6,rt0,rt0,rt1,rt2,rt88,rt1,rt18,rt1,rt0,rt72,rt7,rt1,rt7,rt2,rt2,rt154,rt0,rt2,rt55,rt401,rt402,rt170,rt310,rt311] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt44,rt44,rt44,rt10,rt10,rt10,rt44,rt10,rt10,rt10,rt44,rt10,rt0,rt68,rt68,rt310,rt311],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt2,rt2,rt0,rt2,rt7,rt7,rt427,rt18,rt7,rt0,rt72,rt7,rt0,rt1,rt2,rt0,rt2,rt2,rt0,rt55,rt80,rt81,rt170,rt50,rt51] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt3,rt10,rt6,rt68,rt68,rt50,rt51],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt15,rt6,rt15,rt2,rt2,rt7,rt0,rt18,rt1,rt1,rt298,rt0,rt15,rt1,rt6,rt1,rt0,rt2,rt1,rt55,rt80,rt81,rt170,rt50,rt51] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt3,rt10,rt223,rt68,rt68,rt50,rt51]]
private theorem success : checkAll pk2_29_25_25_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_25_0 lg mn ≤ 100587788616155850 := by decide +kernel
theorem cert : Cert pk2_29_25_25_0 vx1 100587788616155850 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_25_0 100587788616155850 ≤ 103421763307222693 := by decide +kernel
end pk2_29_25_25_0_v

namespace pk2_29_25_8_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx34,
vx35,
vx0,
vx22,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2270117629400,478926677293,55316118789,0],
![16907999857001,270653930373,59825782647,967748348],
![0,0,0,5754],
![16975947153635,607159027565,0,0],
![24288764188366,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx15
  | some i => match i.val with
    | 1 => ![635935335965,51513242366,12004901819,249721137]
    | 3 => vx42
    | 4 => vx42
    | 5 => ![2458921017599,120120187074,22681078243,428171374]
    | 7 => vx15
    | 9 => vx15
    | 10 => vx15
    | 12 => ![2100982558884,120120187074,25034462852,428171391]
    | 13 => vx15
    | 15 => vx33
    | 16 => ![3571469235600,180285070559,56567587044,352393383]
    | 17 => ![2215789572600,120120187074,22681078243,428171374]
    | 18 => vx15
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt2,rt1,rt2,rt2,rt1,rt0,rt227,rt7,rt2,rt462,rt37,rt0,rt7,rt0,rt0,rt0,rt0,rt0,rt394,rt243,rt244,rt312,rt217,rt218] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt43,rt43,rt43,rt79,rt79,rt79,rt43,rt79,rt79,rt79,rt43,rt79,rt2,rt249,rt249,rt217,rt218],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt1,rt1,rt2,rt7,rt1,rt1,rt111,rt7,rt2,rt264,rt1,rt0,rt1,rt2,rt1,(183586900,1420681),rt2,rt6,rt265,rt138,rt139,rt219,rt105,rt106] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt32,rt32,rt32,rt8,rt32,rt32,rt32,rt8,rt32,rt0,rt144,rt144,rt105,rt106],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt2,rt1,rt0,rt0,rt190,rt1,rt111,rt7,rt1,rt264,rt7,rt0,rt37,rt0,rt0,rt0,rt0,rt6,rt265,rt138,rt139,rt219,rt105,rt106] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt32,rt32,rt32,rt8,rt32,rt32,rt32,rt8,rt32,rt0,rt144,rt144,rt105,rt106],
quote90 12055 120119401129 3802197733 208083213 1231389 0 0 [rt0,rt6,rt0,rt2,rt1,rt0,rt1,rt18,rt6,rt1,rt6,rt2,rt2,rt0,rt1,rt1,rt154,rt2,rt0,rt55,rt395,rt396,rt115,rt191,rt352] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt46,rt46,rt46,rt10,rt10,rt10,rt46,rt10,rt10,rt10,rt46,rt10,rt2,rt116,rt116,rt191,rt352],
quote90 12055 120119401129 4112741628 208083213 1231389 0 0 [rt2,rt0,rt1,rt1,rt1,rt7,rt1,rt18,rt6,rt0,rt72,rt6,rt2,rt0,rt0,rt0,rt154,rt0,rt1,rt55,rt80,rt81,rt115,rt60,rt61] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt3,rt10,rt0,rt116,rt116,rt60,rt61],
quote90 12055 120119401129 3756965054 202924386 1260521 0 0 [rt0,rt2,rt0,rt2,rt2,rt7,rt0,rt18,rt1,rt7,rt72,rt7,rt6,rt7,rt0,rt0,rt0,rt6,rt1,rt55,rt80,rt81,rt115,rt60,rt61] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt3,rt10,rt2,rt116,rt116,rt60,rt61],
quote90 12055 120119401129 4271407205 208083213 1231389 0 0 [rt1,rt7,rt15,rt7,rt0,rt88,rt2,rt18,rt1,rt1,rt72,rt7,rt0,rt7,rt1,rt0,rt154,rt0,rt7,rt55,rt80,rt81,rt115,rt60,rt61] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt3,rt10,rt6,rt116,rt116,rt60,rt61],
quote90 12055 120119401129 3544132756 229673898 1109465 0 0 [rt1,rt0,rt2,rt0,rt6,(287752375,860598),rt0,rt397,rt7,rt0,(154554475,1711027),rt7,rt6,rt7,rt2,rt1,rt1,rt0,rt0,rt398,rt80,rt81,(164705007,1595112),rt60,rt61] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt82,rt82,rt82,rt3,rt82,rt82,rt82,rt3,rt82,rt2,rt561,rt561,rt60,rt61],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt1,rt0,rt0,rt2,rt2,rt1,rt0,rt18,rt15,rt15,rt72,rt47,rt0,rt15,rt15,rt0,rt2,rt0,rt7,rt55,rt80,rt81,rt115,rt60,rt61] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt10,rt10,rt10,rt15,rt10,rt10,rt10,rt3,rt10,rt223,rt116,rt116,rt60,rt61],
quote90 12055 120119401129 3413699054 208083213 1231389 0 0 [rt2,rt0,rt2,rt1,rt0,rt1,rt2,rt18,rt1,rt7,rt72,rt7,rt2,rt1,rt1,rt2,rt0,rt0,rt2,rt55,rt399,rt400,rt115,rt191,rt353] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt123,rt123,rt123,rt10,rt10,rt10,rt123,rt10,rt10,rt10,rt123,rt10,rt0,rt116,rt116,rt191,rt353],
quote90 0 180284289740 0 202924386 1260521 0 0 [rt2,rt6,rt2,rt0,rt1,rt1,rt0,rt37,rt7,rt1,rt2,rt1,rt0,rt1,rt2,rt2,rt0,rt2,rt0,(162699448,1618014),(60222544,4597278),(91732203,2972635),(200416359,1281293),rt562,rt563] [rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt1,rt209,rt209,rt209,rt0,rt209,rt209,rt209,rt1,rt209,rt6,rt564,rt564,rt562,rt563],
quote90 12055 120119401129 4040594620 208083213 1231389 0 0 [rt1,rt1,rt2,rt1,rt2,rt88,rt1,rt18,rt0,rt0,rt72,rt0,rt2,rt0,rt1,rt2,rt0,rt2,rt2,rt55,rt401,rt402,rt115,rt191,rt354] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt44,rt44,rt44,rt10,rt10,rt10,rt44,rt10,rt10,rt10,rt44,rt10,rt0,rt116,rt116,rt191,rt354],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt1,rt0,rt0,rt2,rt7,rt7,rt7,rt18,rt7,rt1,rt72,rt7,rt0,rt1,rt0,rt0,rt2,rt6,rt0,rt55,rt80,rt81,rt115,rt60,rt61] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt3,rt10,rt2,rt116,rt116,rt60,rt61],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt2,rt6,rt15,rt6,rt1,rt1,rt1,rt18,rt0,rt1,rt72,rt1,rt24,rt1,rt0,rt2,rt0,rt2,rt1,rt55,rt80,rt81,rt115,rt60,rt61] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt3,rt10,rt223,rt116,rt116,rt60,rt61]]
private theorem success : checkAll pk2_29_25_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_8_0 lg mn ≤ 103933119333535363 := by decide +kernel
theorem cert : Cert pk2_29_25_8_0 vx1 103933119333535363 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_8_0 103933119333535363 ≤ 106831994898375606 := by decide +kernel
end pk2_29_25_8_0_v

namespace pk2_29_28_12_0_v
private def lg : Ledger := ⟨vx1,vx36,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx46,
vx0,
vx0,
![0,119440618206,0,2271037592],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3168467879911,461199682675,122165458278,178680749],
vx64,
![17140560037766,0,0,0],
![0,361068772691,0,5754],
![24124151304235,222022960914,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx23
  | some i => match i.val with
    | 1 => ![635935335965,51513246026,12004901819,249721207]
    | 3 => vx28
    | 4 => vx28
    | 5 => ![1323144806247,96917869424,19167021195,511242020]
    | 7 => vx23
    | 9 => vx23
    | 10 => vx23
    | 12 => vx23
    | 13 => vx23
    | 15 => vx66
    | 16 => ![2223130164500,152700245494,41068157612,423413355]
    | 17 => ![1351720515247,96917869424,19167021195,511242020]
    | 18 => vx23
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt2,rt1,rt0,rt0,rt281,rt0,rt282,rt0,rt6,rt510,rt0,rt511,rt0,rt2,rt0,rt512,rt513,(189081260,1375175),rt514,rt243,rt244,rt312,rt217,rt218] [rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt184,rt184,rt184,rt124,rt124,rt124,rt184,rt124,rt124,rt124,rt184,rt124,rt0,rt249,rt249,rt217,rt218],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt7,rt7,rt0,rt1,rt175,rt1,rt176,rt1,rt1,rt313,rt0,rt314,rt2,rt403,rt1,rt315,rt316,rt0,rt317,rt138,rt139,rt219,rt105,rt106] [rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt76,rt76,rt76,rt49,rt49,rt49,rt76,rt49,rt49,rt49,rt76,rt49,rt2,rt144,rt144,rt105,rt106],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt0,rt1,rt0,rt0,rt175,rt254,rt176,rt0,rt0,rt313,rt1,rt314,rt0,rt403,rt1,rt315,rt316,rt2,rt317,rt138,rt139,rt219,rt105,rt106] [rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt76,rt76,rt76,rt49,rt49,rt49,rt76,rt49,rt49,rt49,rt76,rt49,rt0,rt144,rt144,rt105,rt106],
quote90 12055 96917085979 4845071315 175844159 1484809 0 0 [rt6,rt0,rt0,rt2,rt0,rt216,rt2,rt28,rt0,rt1,rt90,rt1,rt329,rt1,rt0,rt1,rt146,rt2,rt1,rt91,rt515,rt516,rt179,rt69,rt463] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt77,rt77,rt77,rt12,rt12,rt12,rt77,rt12,rt12,rt12,rt77,rt12,(198530194,1296915),rt70,rt70,rt69,rt463],
quote90 12055 96917085979 5097892054 145563658 1818727 0 0 [rt1,rt1,rt1,rt0,rt2,rt42,rt1,rt28,rt2,rt0,rt90,rt2,rt180,rt2,rt0,rt2,rt146,rt147,rt0,rt91,rt125,rt126,rt179,rt69,rt98] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt17,rt17,rt12,rt12,rt12,rt17,rt12,rt12,rt12,rt17,rt12,rt0,rt70,rt70,rt69,rt98],
quote90 12055 96917085979 4808246378 145563658 1818727 0 0 [rt1,rt1,rt15,rt0,rt0,rt42,rt0,rt28,rt6,rt0,rt90,rt2,rt180,rt2,rt0,rt1,rt146,rt147,rt6,rt91,rt125,rt126,rt179,rt69,rt98] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt17,rt17,rt12,rt12,rt12,rt17,rt12,rt12,rt12,rt17,rt12,rt0,rt70,rt70,rt69,rt98],
quote90 12055 96917085979 5227065254 145563658 1818727 0 0 [rt0,rt0,rt2,rt0,rt1,rt42,rt7,rt28,rt0,rt0,rt90,rt1,rt180,rt0,rt2,rt0,rt146,rt147,rt2,rt91,rt125,rt126,rt179,rt69,rt98] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt17,rt17,rt12,rt12,rt12,rt17,rt12,rt12,rt12,rt17,rt12,rt0,rt70,rt70,rt69,rt98],
quote90 12055 96917085979 4634974838 145563658 1818727 0 0 [rt6,rt2,rt15,rt6,rt6,rt42,rt15,rt28,rt0,rt6,rt90,rt2,rt15,rt0,rt2,rt0,rt15,rt24,rt6,rt91,rt125,rt126,rt179,rt69,rt98] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt17,rt17,rt12,rt12,rt12,rt17,rt12,rt12,rt12,rt17,rt12,rt404,rt70,rt70,rt69,rt98],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt1,rt2,rt2,rt0,rt0,rt42,rt7,rt28,rt0,rt0,rt90,rt0,rt180,rt6,rt356,rt0,rt146,rt147,rt1,rt91,rt125,rt126,rt179,rt69,rt98] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt17,rt17,rt12,rt12,rt12,rt17,rt12,rt12,rt12,rt17,rt12,rt2,rt70,rt70,rt69,rt98],
quote90 12055 96917085979 4528785841 176354749 1480580 0 0 [rt1,rt0,rt2,rt2,rt0,rt300,rt0,rt283,rt0,rt2,rt517,rt2,rt565,rt0,rt2,rt1,rt566,rt1,rt1,rt518,rt519,rt520,(162259059,1623044),rt464,rt465] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt185,rt185,rt185,rt127,rt127,rt127,rt185,rt127,rt127,rt127,rt185,rt127,rt1,rt466,rt466,rt464,rt465],
quote90 0 152699463548 0 202924386 1260521 0 0 [rt1,rt0,rt15,rt2,rt7,rt7,rt1,rt7,rt6,rt2,rt6,rt1,rt0,rt0,rt2,rt2,rt0,rt1,rt0,rt521,rt522,rt523,(186999130,1392420),rt467,rt468] [rt148,rt148,rt1,rt1,rt148,rt1,rt148,rt148,rt0,rt0,rt0,rt128,rt128,rt128,rt1,rt128,rt128,rt128,rt6,rt128,rt1,rt469,rt469,rt467,rt468],
quote90 12055 96917085979 5039155560 175844159 1484809 0 0 [rt2,rt1,rt0,rt6,rt0,rt216,rt7,rt28,rt1,rt2,rt90,rt2,rt329,rt6,rt356,rt1,rt146,(160423949,1644000),rt2,rt91,rt524,rt525,rt179,rt69,rt470] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt77,rt77,rt77,rt12,rt12,rt12,rt77,rt12,rt12,rt12,rt77,rt12,rt0,rt70,rt70,rt69,rt470],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt2,rt0,rt0,rt2,rt7,rt42,rt7,rt28,rt0,rt0,rt90,rt1,rt180,rt1,rt356,rt2,rt2,rt147,rt2,rt91,rt125,rt126,rt179,rt69,rt98] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt17,rt17,rt12,rt12,rt12,rt17,rt12,rt12,rt12,rt17,rt12,rt6,rt70,rt70,rt69,rt98],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt47,rt2,rt15,rt15,rt2,rt42,rt0,rt28,rt1,rt0,rt90,rt0,rt24,rt1,rt356,rt0,rt146,rt6,rt1,rt91,rt125,rt126,rt179,rt69,rt98] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt17,rt17,rt12,rt12,rt12,rt17,rt12,rt12,rt12,rt17,rt12,rt2,rt70,rt70,rt69,rt98]]
private theorem success : checkAll pk2_29_28_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_28_12_0 lg mn ≤ 88110380303505459 := by decide +kernel
theorem cert : Cert pk2_29_28_12_0 vx1 88110380303505459 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_28_12_0 88110380303505459 ≤ 91105577716870086 := by decide +kernel
end pk2_29_28_12_0_v

namespace pk2_29_28_4_0_v
private def lg : Ledger := ⟨vx1,vx36,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![49871256058,2850437826,817031554,10005798],
![228313193491,0,0,0],
vx0,
![0,180033990474,0,2443925372],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3042770181203,656694685386,53599204847,0],
![17256144161000,0,69459212467,0],
vx32,
![0,371259946359,2162827084,0],
vx58] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx2
  | some i => match i.val with
    | 1 => ![635935335965,51513249656,12004901714,249721207]
    | 3 => ![585363808968,51513481147,11046669316,249721454]
    | 4 => ![585363808968,51513481147,11046669316,249721454]
    | 5 => vx67
    | 7 => vx2
    | 9 => vx2
    | 10 => vx2
    | 12 => vx2
    | 13 => vx2
    | 15 => vx68
    | 16 => ![2416754507247,147577679224,37664390474,408705695]
    | 17 => vx69
    | 18 => vx2
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt0,rt2,rt2,rt0,rt281,rt1,rt282,rt1,rt2,(92857236,2933670),rt0,rt0,rt0,(162500182,1620290),rt7,(131884198,2024723),(145844052,1814504),rt0,(47894755,5811700),rt241,rt242,(159975513,1649121),rt213,rt214] [rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt256,rt256,rt256,rt210,rt210,rt210,rt256,rt210,rt210,rt210,rt256,rt210,rt6,rt471,rt471,rt213,rt214],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt1,rt7,rt2,rt7,rt175,rt1,rt176,rt0,rt0,rt472,rt0,rt6,rt1,rt526,rt0,rt473,rt474,rt6,rt475,rt136,rt137,rt476,rt102,rt103] [rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt152,rt152,rt152,rt99,rt99,rt99,rt152,rt99,rt99,rt99,rt152,rt99,rt142,rt291,rt291,rt102,rt103],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt0,rt0,rt1,rt0,rt175,rt254,rt176,rt1,(195929409,1318456),rt472,rt0,rt2,rt0,rt526,rt2,rt473,rt474,rt0,rt475,rt136,rt137,rt476,rt102,rt103] [rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt152,rt152,rt152,rt99,rt99,rt99,rt152,rt99,rt99,rt99,rt152,rt99,rt142,rt291,rt291,rt102,rt103],
quote90 12055 96917085979 4845071315 175844159 1484809 0 0 [rt0,rt2,rt1,rt1,rt0,rt1,rt6,rt28,rt0,(227091460,1124048),rt171,rt1,rt266,rt0,rt0,rt0,rt195,rt2,rt405,rt172,rt527,rt528,rt181,rt335,rt336] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt25,rt25,rt25,rt100,rt100,rt100,rt25,rt100,rt100,rt100,rt25,rt100,rt567,rt31,rt31,rt335,rt336],
quote90 12055 96917085979 5097892054 145563658 1818727 0 0 [rt1,rt0,rt2,rt2,rt0,rt42,rt0,rt28,rt2,rt6,rt171,rt0,rt266,rt1,rt0,rt0,rt195,rt267,rt405,rt172,rt129,rt130,rt181,rt31,rt58] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt25,rt25,rt25,rt21,rt21,rt21,rt25,rt21,rt21,rt21,rt25,rt21,rt6,rt31,rt31,rt31,rt58],
quote90 12055 96917085979 4808246378 145563658 1818727 0 0 [rt1,rt2,rt2,rt0,rt0,rt42,rt1,rt28,rt2,rt0,rt171,rt1,rt266,rt1,rt0,rt2,rt195,rt2,rt0,rt172,rt129,rt130,rt181,rt31,rt58] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt25,rt25,rt25,rt21,rt21,rt21,rt25,rt21,rt21,rt21,rt25,rt21,rt140,rt31,rt31,rt31,rt58],
quote90 12055 96917085979 5227065254 145563658 1818727 0 0 [rt0,rt1,rt6,rt0,rt0,rt42,rt554,rt28,rt6,rt1,rt171,rt6,rt0,rt0,rt0,rt1,rt195,rt2,rt0,rt172,rt129,rt130,rt181,rt31,rt58] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt25,rt25,rt25,rt21,rt21,rt21,rt25,rt21,rt21,rt21,rt25,rt21,rt140,rt31,rt31,rt31,rt58],
quote90 12055 96917085979 4634974838 145563658 1818727 0 0 [rt2,rt1,rt2,rt2,rt6,rt42,rt7,rt28,rt7,rt0,rt171,rt2,rt0,rt2,rt0,rt1,rt195,rt267,rt6,rt172,rt129,rt130,rt181,rt31,rt58] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt25,rt25,rt25,rt21,rt21,rt21,rt25,rt21,rt21,rt21,rt25,rt21,rt140,rt31,rt31,rt31,rt58],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt2,rt0,rt2,rt2,rt2,rt42,rt2,rt28,rt2,rt6,rt171,rt2,rt0,rt2,rt6,rt1,rt6,rt267,rt405,rt172,rt129,rt130,rt181,rt31,rt58] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,(99062331,2743399),(99062331,2743399),rt25,rt21,rt21,rt21,rt47,rt21,rt21,rt21,rt25,rt21,rt140,rt31,rt31,rt31,rt58],
quote90 12055 96917085979 4528785841 176354749 1480580 0 0 [rt1,rt2,rt0,rt0,rt6,rt300,rt0,rt283,rt2,rt6,(102243371,2651187),rt6,rt2,rt1,rt2,rt0,(145215231,1823974),(192689404,1345291),rt2,(52736024,5266007),rt529,rt530,(162058958,1625329),rt337,rt338] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt257,rt257,rt257,rt211,rt211,rt211,rt257,rt211,rt211,rt211,rt257,rt211,rt568,rt477,rt477,rt337,rt338],
quote90 0 147576894228 0 250671290 990891 0 0 [rt6,rt0,rt15,rt0,rt1,rt1,rt0,rt7,rt0,rt2,(196333754,1315107),rt1,rt0,rt0,rt0,rt2,rt0,rt0,rt0,(101266853,2679494),(59151637,4681943),(92717149,2938521),(182944253,1426004),rt569,rt570] [rt196,rt196,rt196,rt196,rt196,rt196,rt196,rt196,rt2,rt2,rt2,rt268,rt268,rt268,rt2,rt268,rt268,rt268,(202533742,1263757),rt268,rt2,rt571,rt571,rt569,rt570],
quote90 12055 96917085979 5039155560 175844159 1484809 0 0 [rt2,rt0,rt1,rt0,rt2,rt216,rt7,rt28,rt2,rt2,rt171,rt0,rt266,rt0,rt2,rt2,rt195,rt2,rt2,rt172,rt531,rt532,rt181,rt339,rt340] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt25,rt25,rt25,rt100,rt100,rt100,rt25,rt100,rt100,rt100,rt25,rt100,rt2,rt31,rt31,rt339,rt340],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt2,rt7,rt1,rt1,rt1,rt42,rt1,rt28,rt0,rt0,rt171,rt0,rt2,rt0,rt2,rt0,rt6,rt267,rt2,rt172,rt129,rt130,rt181,rt31,rt58] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt25,rt25,rt25,rt21,rt21,rt21,rt25,rt21,rt21,rt21,rt25,rt21,rt140,rt31,rt31,rt31,rt58],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt15,rt6,rt2,rt15,rt6,rt42,rt7,rt28,rt0,rt0,rt171,rt2,rt6,rt0,rt2,rt0,rt195,rt6,rt2,rt172,rt129,rt130,rt181,rt31,rt58] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt25,rt25,rt25,rt21,rt21,rt21,rt25,rt21,rt21,rt21,rt25,rt21,rt140,rt31,rt31,rt31,rt58]]
private theorem success : checkAll pk2_29_28_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_28_4_0 lg mn ≤ 89465463349073883 := by decide +kernel
theorem cert : Cert pk2_29_28_4_0 vx1 89465463349073883 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_28_4_0 89465463349073883 ≤ 92460660762438510 := by decide +kernel
end pk2_29_28_4_0_v

namespace pk2_29_28_8_0_v
private def lg : Ledger := ⟨vx1,vx13,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx37,
vx70,
vx0,
vx71,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2724641329790,477503910081,116458003908,0],
![16907999857001,270653930373,0,858476440],
vx0,
![17072092740590,361068772691,0,0],
![24192618601411,235794896337,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1608657269209,110083855006,21087696749,462457113]
  | some i => match i.val with
    | 1 => ![635935335965,51513242147,12004901819,249721136]
    | 3 => vx72
    | 4 => vx72
    | 5 => ![1909628924210,110083855006,21087696757,462457113]
    | 7 => vx47
    | 9 => vx47
    | 10 => ![1608657269209,110083855006,21087696749,462457113]
    | 12 => ![1608657269209,110083855006,22247153020,545284144]
    | 13 => vx47
    | 15 => ![2408055373210,110083864693,21087696757,462457113]
    | 16 => ![2900473757478,153485012636,49646663165,363294543]
    | 17 => ![1800332005209,110083855006,21087696757,462457113]
    | 18 => vx47
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt2,rt0,rt1,rt2,rt330,rt1,rt279,rt1,rt1,rt533,rt0,rt6,rt2,rt534,rt2,rt0,rt535,rt0,rt536,rt243,rt244,rt312,rt217,rt218] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt186,rt186,rt186,rt131,rt131,rt131,rt186,rt131,rt131,rt131,rt186,rt131,(183464881,1421692),rt249,rt249,rt217,rt218],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt7,rt7,rt1,rt7,rt1,rt1,rt173,rt0,rt1,rt318,rt0,rt2,rt0,rt406,rt0,rt2,rt407,(237810783,1063515),rt319,rt138,rt139,rt219,rt105,rt106] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt38,rt38,rt38,rt11,rt38,rt38,rt38,rt11,rt38,rt351,rt144,rt144,rt105,rt106],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt1,rt7,rt2,rt6,rt225,rt7,rt173,rt1,rt1,rt318,rt6,rt0,rt6,rt406,rt0,(174049925,1499670),rt407,rt1,rt319,rt138,rt139,rt219,rt105,rt106] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt38,rt38,rt38,rt11,rt38,rt38,rt38,rt11,rt38,rt2,rt144,rt144,rt105,rt106],
quote90 12055 110083071808 4253300247 193465038 1338867 0 0 [rt2,rt0,rt1,rt0,rt1,rt40,rt2,rt27,rt1,rt2,rt110,rt0,rt0,rt1,rt1,rt1,rt258,rt1,rt7,rt92,rt537,rt538,rt182,rt56,rt478] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt187,rt187,rt187,rt13,rt13,rt13,rt187,rt13,rt13,rt13,rt187,rt13,rt2,rt71,rt71,rt56,rt478],
quote90 12055 110083071808 4538875574 193465038 1338867 0 0 [rt1,rt0,rt0,rt1,rt1,rt40,rt2,rt27,rt0,rt0,rt110,rt2,rt2,rt0,rt0,rt6,rt258,rt2,rt1,rt92,rt132,rt133,rt182,rt56,rt101] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt13,rt13,rt13,rt4,rt13,rt13,rt13,rt4,rt13,rt0,rt71,rt71,rt56,rt101],
quote90 12055 110083071808 4211704398 193465038 1338867 0 0 [rt6,rt1,rt0,rt2,rt1,rt1,rt2,rt27,rt1,rt1,rt110,rt2,rt1,rt1,rt0,rt0,rt258,rt0,rt2,rt92,rt132,rt133,rt182,rt56,rt101] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt13,rt13,rt13,rt4,rt13,rt13,rt13,rt4,rt13,rt479,rt71,rt71,rt56,rt101],
quote90 12055 110083071808 4684784010 193465038 1338867 0 0 [rt0,rt0,rt0,rt0,rt1,rt40,rt7,rt27,rt1,rt1,rt6,rt0,rt0,rt2,rt1,rt1,rt6,rt357,rt6,rt92,rt132,rt133,rt182,rt56,rt101] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt13,rt13,rt13,rt4,rt13,rt13,rt13,rt4,rt13,rt6,rt71,rt71,rt56,rt101],
quote90 12055 110083071808 4015984393 202924386 1260521 0 0 [rt6,rt6,rt2,rt2,rt24,rt0,rt15,rt280,rt0,rt2,rt24,rt1,rt6,rt0,rt24,rt2,rt15,rt15,rt2,rt539,rt132,rt133,rt2,rt56,rt101] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt47,rt24,rt134,rt134,rt134,rt4,rt134,rt134,rt134,rt4,rt134,rt2,rt480,rt480,rt56,rt101],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt6,rt2,rt0,rt0,rt1,rt40,rt7,rt27,rt2,rt7,rt110,rt0,rt2,rt0,rt292,rt2,rt2,rt357,rt0,rt92,rt132,rt133,rt182,rt56,rt101] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt13,rt13,rt13,rt4,rt13,rt13,rt13,rt4,rt13,rt0,rt71,rt71,rt56,rt101],
quote90 12055 110083071808 3896037913 193465038 1338867 0 0 [rt1,rt0,rt0,rt2,rt0,rt40,rt2,rt27,rt1,rt7,rt110,rt2,rt0,rt7,rt292,rt0,rt0,rt0,rt0,rt92,rt540,rt541,rt182,rt56,rt481] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt188,rt188,rt188,rt13,rt13,rt13,rt188,rt13,rt13,rt13,rt188,rt13,rt6,rt71,rt71,rt56,rt481],
quote90 0 153484231393 0 327800896 719879 0 0 [rt0,rt1,rt15,rt2,rt2,rt7,rt0,rt7,rt2,rt2,rt0,rt0,rt0,rt0,rt6,rt0,rt1,rt0,rt2,rt572,rt542,rt543,(194453745,1330678),rt482,rt483] [rt78,rt78,rt78,rt78,rt78,rt78,rt0,rt78,rt0,rt0,rt78,rt135,rt135,rt135,rt78,rt135,rt135,rt135,rt78,rt135,rt573,rt484,rt484,rt482,rt483],
quote90 12055 110083071808 4472529381 193465038 1338867 0 0 [rt2,rt6,rt0,rt6,rt0,rt40,rt7,rt27,rt1,rt1,rt110,rt1,rt0,rt1,rt1,rt0,rt2,rt1,rt2,rt92,rt544,rt545,rt182,rt56,rt485] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt189,rt189,rt189,rt13,rt13,rt13,rt189,rt13,rt13,rt13,rt189,rt13,(198585676,1296456),rt71,rt71,rt56,rt485],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt0,rt1,rt1,rt6,rt1,rt40,rt0,rt27,rt0,rt7,rt110,rt2,rt0,rt2,rt1,rt2,rt0,rt6,rt0,rt92,rt132,rt133,rt182,rt56,rt101] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt13,rt13,rt13,rt4,rt13,rt13,rt13,rt4,rt13,rt479,rt71,rt71,rt56,rt101],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt6,rt15,rt24,rt6,rt2,rt40,rt1,rt27,rt0,rt6,rt6,rt1,rt6,rt0,rt0,rt0,rt2,rt0,rt2,rt92,rt132,rt133,rt2,rt56,rt101] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt13,rt13,rt13,rt4,rt13,rt13,rt13,rt4,rt13,rt0,rt71,rt71,rt56,rt101]]
private theorem success : checkAll pk2_29_28_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_28_8_0 lg mn ≤ 97713223622524314 := by decide +kernel
theorem cert : Cert pk2_29_28_8_0 vx1 97713223622524314 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_28_8_0 97713223622524314 ≤ 100708421035888941 := by decide +kernel
end pk2_29_28_8_0_v

namespace pk2_29_29_0_0_v
private def lg : Ledger := ⟨vx1,vx13,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx73,
![0,133152771329,0,0],
vx0,
vx74,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2726468742593,685985116019,49552988178,0],
![17256144161001,0,69244720522,624389561],
vx32,
![0,612679580093,1907025060,0],
vx56] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx8
  | some i => match i.val with
    | 1 => ![635935335964,51513242147,12004901532,249721136]
    | 3 => ![585363814151,51513468655,11046669234,249721245]
    | 4 => ![585363814151,51513468655,11046669234,249721245]
    | 5 => ![1909629010958,110083864082,21087697274,462457881]
    | 7 => vx8
    | 9 => vx8
    | 10 => vx8
    | 12 => ![1608657345968,110083855006,22247152869,462457881]
    | 13 => vx8
    | 15 => ![2408055373209,110083864082,21087697274,462457881]
    | 16 => ![3210435205208,166041182420,44197775065,352393383]
    | 17 => ![1800332005208,110083864082,21087697274,462457881]
    | 18 => vx8
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt2,rt2,rt0,rt0,rt330,rt2,rt279,rt1,rt7,rt574,rt0,rt0,rt0,rt575,rt0,rt6,rt0,rt15,rt576,rt241,rt242,(160265209,1645813),rt213,rt214] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt220,rt220,rt220,rt155,rt155,rt155,rt220,rt155,rt155,rt155,rt220,rt155,rt284,rt577,rt577,rt213,rt214],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt7,rt1,rt2,rt7,rt225,rt1,rt173,rt2,rt1,rt358,rt2,rt1,rt1,rt359,rt6,rt2,(176649771,1478137),rt6,rt360,rt136,rt137,rt578,rt102,rt103] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt107,rt107,rt107,rt62,rt62,rt62,rt107,rt62,rt62,rt62,rt107,rt62,rt142,rt361,rt361,rt102,rt103],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt0,rt0,rt2,rt1,rt225,rt579,rt173,rt0,rt580,rt358,rt0,rt0,rt0,rt359,rt6,rt486,rt2,rt0,rt360,rt136,rt137,rt578,rt102,rt103] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt107,rt107,rt107,rt62,rt62,rt62,rt107,rt62,rt62,rt62,rt107,rt62,rt142,rt361,rt361,rt102,rt103],
quote90 12055 110083071808 4253300247 193465038 1338867 0 0 [rt2,rt1,rt6,rt1,rt1,rt1,rt1,rt27,rt2,rt2,rt117,rt1,rt1,rt1,rt2,rt6,rt245,rt0,rt408,rt118,rt581,rt582,rt232,rt433,rt434] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt57,rt57,rt57,rt16,rt16,rt16,rt57,rt16,rt16,rt16,rt57,rt16,(156434177,1689561),rt41,rt41,rt433,rt434],
quote90 12055 110083071808 4538875574 193465038 1338867 0 0 [rt2,rt2,rt2,rt2,rt0,rt40,rt0,rt27,rt1,rt0,rt117,rt0,rt2,rt2,rt1,rt0,rt245,rt0,rt408,rt118,rt156,rt157,rt232,rt41,rt95] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt26,rt26,rt26,rt16,rt16,rt16,rt26,rt16,rt16,rt16,rt26,rt16,rt183,rt41,rt41,rt41,rt95],
quote90 12055 110083071808 4211704398 193465038 1338867 0 0 [rt2,rt2,rt1,rt0,rt1,rt40,rt0,rt27,rt1,rt0,rt117,rt0,rt0,rt0,rt1,rt1,rt2,rt6,rt1,rt118,rt156,rt157,rt232,rt41,rt95] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt26,rt26,rt26,rt16,rt16,rt16,rt26,rt16,rt16,rt16,rt26,rt16,rt183,rt41,rt41,rt41,rt95],
quote90 12055 110083071808 4684784010 193465038 1338867 0 0 [rt7,rt0,rt1,rt2,rt2,rt6,rt1,rt27,rt0,rt7,rt117,rt1,rt0,rt1,rt409,rt1,rt2,rt0,rt0,rt118,rt156,rt157,rt232,rt41,rt95] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt26,rt26,rt26,rt16,rt16,rt16,rt26,rt16,rt16,rt16,rt26,rt16,rt183,rt41,rt41,rt41,rt95],
quote90 12055 110083071808 4015984393 204102246 1253870 0 0 [rt0,rt1,rt1,rt1,rt2,rt546,rt2,rt280,rt2,(290734213,850121),(130533718,2045060),rt2,rt2,rt2,(228434025,1116466),rt0,rt0,rt6,rt1,rt583,rt156,rt157,(163513318,1608720),rt41,rt95] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt26,rt26,rt26,rt158,rt158,rt158,rt26,rt158,rt158,rt158,rt26,rt158,rt183,rt584,rt584,rt41,rt95],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt2,rt2,rt1,rt0,rt0,rt0,rt0,rt27,rt47,rt15,rt117,rt15,rt0,rt2,rt6,rt7,rt6,rt0,rt1,rt118,rt156,rt157,rt232,rt41,rt95] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt26,rt26,rt16,rt16,rt16,rt24,rt16,rt16,rt16,rt15,rt16,rt183,rt41,rt41,rt41,rt95],
quote90 12055 110083071808 3896037913 193465038 1338867 0 0 [rt1,rt0,rt6,rt2,rt1,rt40,rt0,rt27,rt0,rt1,rt117,rt2,rt2,rt0,rt409,rt2,rt2,rt2,rt0,rt118,rt585,rt586,rt232,rt435,rt436] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt57,rt57,rt57,rt16,rt16,rt16,rt57,rt16,rt16,rt16,rt57,rt16,rt0,rt41,rt41,rt435,rt436],
quote90 0 166040392635 0 250671290 990891 0 0 [rt0,rt1,rt2,rt0,rt2,rt7,rt1,rt7,rt2,rt7,rt2,rt2,rt2,rt0,rt1,rt0,rt1,rt1,rt2,rt587,rt588,rt589,(188372460,1381045),rt590,rt591] [rt145,rt145,rt145,rt145,rt145,rt145,rt145,rt145,rt301,rt301,rt301,rt159,rt159,rt159,rt0,rt159,rt159,rt159,rt0,rt159,rt0,rt592,rt592,rt590,rt591],
quote90 12055 110083071808 4472529381 193465038 1338867 0 0 [rt1,rt2,rt1,rt1,rt0,rt40,rt2,rt27,rt0,rt2,rt117,rt1,rt2,rt0,rt2,rt2,rt0,rt0,rt0,rt118,rt593,rt594,rt232,rt437,rt438] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt57,rt57,rt57,rt16,rt16,rt16,rt57,rt16,rt16,rt16,rt57,rt16,(152838172,1730626),rt41,rt41,rt437,rt438],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt2,rt1,rt0,rt0,rt7,rt40,rt7,rt27,rt0,rt7,rt117,rt0,rt0,rt2,rt1,rt0,rt6,rt0,rt1,rt118,rt156,rt157,rt232,rt41,rt95] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt26,rt26,rt26,rt16,rt16,rt16,rt26,rt16,rt16,rt16,rt26,rt16,rt183,rt41,rt41,rt41,rt95],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt6,rt2,rt47,rt2,rt0,rt40,rt1,rt27,rt1,rt2,rt117,rt0,rt24,rt0,rt2,rt1,rt245,rt2,rt2,rt118,rt156,rt157,rt232,rt41,rt95] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt26,rt26,rt26,rt16,rt16,rt16,rt26,rt16,rt16,rt16,rt26,rt16,rt183,rt41,rt41,rt41,rt95]]
private theorem success : checkAll pk2_29_29_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_0_0 lg mn ≤ 96981218935616806 := by decide +kernel
theorem cert : Cert pk2_29_29_0_0 vx1 96981218935616806 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_0_0 96981218935616806 ≤ 99880094500457049 := by decide +kernel
end pk2_29_29_0_0_v

namespace pk2_29_29_12_0_v
private def lg : Ledger := ⟨vx1,vx19,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx46,
vx75,
vx0,
vx48,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3168467879911,461199682675,122165458278,0],
![16907999857001,270653930373,0,178686502],
vx0,
![17140560037766,583091733605,0,0],
![24124151304235,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx7
  | some i => match i.val with
    | 1 => ![635935335964,51513246026,12004901819,249721207]
    | 3 => ![585363813149,51513487353,11046669243,249721356]
    | 4 => ![585363813149,51513487353,11046669243,249721356]
    | 5 => ![1323144806247,96917869424,19167021195,511242021]
    | 7 => vx7
    | 9 => vx7
    | 10 => vx7
    | 12 => ![1084449304248,96917869424,19167021099,511242021]
    | 13 => vx7
    | 15 => vx66
    | 16 => ![2223130164500,215080000208,41068157612,423413356]
    | 17 => ![1351720515247,96917869424,19167021195,511242021]
    | 18 => vx7
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt2,rt0,rt1,rt1,rt281,rt6,rt282,rt1,rt6,rt510,rt0,rt511,rt6,rt2,rt0,rt512,rt513,rt0,rt514,rt243,rt244,rt312,rt217,rt218] [rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt184,rt184,rt184,rt124,rt124,rt124,rt184,rt124,rt124,rt124,rt184,rt124,rt0,rt249,rt249,rt217,rt218],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt7,rt37,rt0,rt1,rt175,rt254,rt176,rt2,rt1,rt313,rt0,rt314,rt0,rt2,rt1,rt315,rt316,(179632213,1453435),rt317,rt138,rt139,rt219,rt105,rt106] [rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt76,rt76,rt76,rt49,rt49,rt49,rt76,rt49,rt49,rt49,rt76,rt49,rt351,rt144,rt144,rt105,rt106],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt37,rt6,rt1,rt0,rt0,rt175,rt1,rt176,rt0,rt0,rt313,rt1,rt314,rt2,rt403,rt2,rt315,rt316,rt0,rt317,rt138,rt139,rt219,rt105,rt106] [rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt76,rt76,rt76,rt49,rt49,rt49,rt76,rt49,rt49,rt49,rt76,rt49,rt2,rt144,rt144,rt105,rt106],
quote90 12055 96917085979 4845071315 175844159 1484809 0 0 [rt1,rt0,rt0,rt0,rt0,rt1,rt1,rt28,rt2,rt0,rt90,rt6,rt329,rt0,rt0,rt1,rt146,rt2,rt1,rt91,rt515,rt516,rt179,rt69,rt463] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt77,rt77,rt77,rt12,rt12,rt12,rt77,rt12,rt12,rt12,rt77,rt12,rt0,rt70,rt70,rt69,rt463],
quote90 12055 96917085979 5097892054 145563658 1818727 0 0 [rt6,rt2,rt6,rt1,rt6,rt0,rt2,rt28,rt1,rt0,rt90,rt1,rt180,rt6,rt0,rt1,rt146,rt147,rt0,rt91,rt125,rt126,rt179,rt69,rt98] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt17,rt17,rt12,rt12,rt12,rt17,rt12,rt12,rt12,rt17,rt12,rt0,rt70,rt70,rt69,rt98],
quote90 12055 96917085979 4808246378 145563658 1818727 0 0 [rt0,rt1,rt2,rt2,rt0,rt42,rt0,rt28,rt0,rt1,rt90,(237967991,1062628),rt180,rt1,rt2,rt1,rt146,rt147,rt2,rt91,rt125,rt126,rt179,rt69,rt98] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt17,rt17,rt12,rt12,rt12,rt17,rt12,rt12,rt12,rt17,rt12,rt0,rt70,rt70,rt69,rt98],
quote90 12055 96917085979 5227065254 145563658 1818727 0 0 [rt0,rt0,rt2,rt0,rt1,rt42,rt7,rt28,rt0,rt1,rt90,rt0,rt180,rt1,rt0,rt2,rt2,rt147,rt0,rt91,rt125,rt126,rt179,rt69,rt98] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt17,rt17,rt12,rt12,rt12,rt17,rt12,rt12,rt12,rt17,rt12,rt2,rt70,rt70,rt69,rt98],
quote90 12055 96917085979 4634974838 145563658 1818727 0 0 [rt47,rt6,rt15,rt6,rt15,rt0,rt6,rt28,rt6,rt89,rt90,rt0,rt15,rt0,rt2,rt2,rt6,rt147,rt15,rt91,rt125,rt126,rt2,rt69,rt98] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt17,rt17,rt12,rt12,rt12,rt17,rt12,rt12,rt12,rt17,rt12,rt0,rt70,rt70,rt69,rt98],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt0,rt2,rt2,rt0,rt1,rt42,rt7,rt28,rt0,rt1,rt90,rt2,rt180,rt0,rt2,rt6,rt146,rt147,rt0,rt91,rt125,rt126,rt179,rt69,rt98] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt17,rt17,rt12,rt12,rt12,rt17,rt12,rt12,rt12,rt17,rt12,rt2,rt70,rt70,rt69,rt98],
quote90 12055 96917085979 4528785841 176354749 1480580 0 0 [rt0,rt0,rt2,rt1,rt0,rt300,rt2,rt283,rt1,rt2,rt517,rt0,rt565,rt1,rt2,rt2,rt566,rt2,rt0,rt518,rt519,rt520,(162259059,1623044),rt464,rt465] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt185,rt185,rt185,rt127,rt127,rt127,rt185,rt127,rt127,rt127,rt185,rt127,rt0,rt466,rt466,rt464,rt465],
quote90 0 215079219389 0 202924386 1260521 0 0 [rt0,rt2,rt6,rt2,rt0,rt7,rt2,rt7,rt0,rt0,rt2,rt6,rt2,rt0,rt1,rt0,rt0,rt0,rt0,rt521,rt522,rt523,(186999130,1392420),rt467,rt468] [rt148,rt148,rt148,rt1,rt148,rt148,rt1,rt148,rt1,rt1,rt0,rt128,rt128,rt128,rt0,rt128,rt128,rt128,rt0,rt128,rt1,rt469,rt469,rt467,rt468],
quote90 12055 96917085979 5039155560 175844159 1484809 0 0 [rt2,rt0,rt1,rt1,rt0,rt216,rt7,rt28,rt1,rt1,rt90,rt0,rt329,rt0,rt6,rt1,rt146,rt2,rt0,rt91,rt524,rt525,rt179,rt69,rt470] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt77,rt77,rt77,rt12,rt12,rt12,rt77,rt12,rt12,rt12,rt77,rt12,rt0,rt70,rt70,rt69,rt470],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt0,rt0,rt0,rt2,rt7,rt42,rt1,rt28,rt1,rt0,rt90,rt0,rt180,rt2,rt2,rt0,rt146,rt147,rt0,rt91,rt125,rt126,rt179,rt69,rt98] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt17,rt17,rt12,rt12,rt12,rt17,rt12,rt12,rt12,rt17,rt12,rt6,rt70,rt70,rt69,rt98],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt24,rt15,rt6,rt6,rt2,rt42,rt7,rt28,rt1,rt6,rt90,rt0,rt6,rt2,rt0,rt0,rt146,rt147,rt2,rt91,rt125,rt126,rt179,rt69,rt98] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt17,rt17,rt12,rt12,rt12,rt17,rt12,rt12,rt12,rt17,rt12,rt0,rt70,rt70,rt69,rt98]]
private theorem success : checkAll pk2_29_29_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_12_0 lg mn ≤ 86148069370927128 := by decide +kernel
theorem cert : Cert pk2_29_29_12_0 vx1 86148069370927128 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_12_0 86148069370927128 ≤ 89046944935767371 := by decide +kernel
end pk2_29_29_12_0_v

namespace pk2_29_29_13_0_v
private def lg : Ledger := ⟨vx1,vx36,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx46,
vx75,
vx0,
vx48,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3168467879911,461199682675,122165458278,178686502],
vx64,
vx0,
![17140560037766,583091733605,0,0],
![24124151304235,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx7
  | some i => match i.val with
    | 1 => ![635935335965,51513246026,12004901819,249721207]
    | 3 => vx28
    | 4 => vx28
    | 5 => ![1323144806247,96917869424,19167021195,511242021]
    | 7 => vx7
    | 9 => vx7
    | 10 => vx7
    | 12 => vx7
    | 13 => vx7
    | 15 => vx66
    | 16 => ![2223130164500,215080000208,41068157612,423413356]
    | 17 => ![1351720515247,96917869424,19167021195,511242021]
    | 18 => vx7
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt1,rt0,rt2,rt0,rt281,rt0,rt282,rt1,rt0,rt510,rt1,rt511,rt6,rt0,rt2,rt512,rt513,(189081260,1375175),rt514,rt243,rt244,rt312,rt217,rt218] [rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt184,rt184,rt184,rt124,rt124,rt124,rt184,rt124,rt124,rt124,rt184,rt124,rt2,rt249,rt249,rt217,rt218],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt7,rt7,rt2,rt1,rt175,rt1,rt176,rt0,rt0,rt313,rt0,rt314,rt0,rt2,rt2,rt315,rt316,rt2,rt317,rt138,rt139,rt219,rt105,rt106] [rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt76,rt76,rt76,rt49,rt49,rt49,rt76,rt49,rt49,rt49,rt76,rt49,rt2,rt144,rt144,rt105,rt106],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt0,rt2,rt0,rt2,rt175,rt254,rt176,rt2,rt0,rt313,rt1,rt314,rt2,rt403,rt1,rt315,rt316,rt0,rt317,rt138,rt139,rt219,rt105,rt106] [rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt76,rt76,rt76,rt49,rt49,rt49,rt76,rt49,rt49,rt49,rt76,rt49,rt0,rt144,rt144,rt105,rt106],
quote90 12055 96917085979 4845071315 175844159 1484809 0 0 [rt7,rt0,rt1,rt1,rt0,rt1,rt1,rt28,rt0,rt2,rt90,rt1,rt329,rt2,rt2,rt0,rt146,rt2,rt1,rt91,rt515,rt516,rt179,rt69,rt463] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt77,rt77,rt77,rt12,rt12,rt12,rt77,rt12,rt12,rt12,rt77,rt12,(198530194,1296915),rt70,rt70,rt69,rt463],
quote90 12055 96917085979 5097892054 145563658 1818727 0 0 [rt1,rt1,rt2,rt0,rt1,rt42,rt2,rt28,rt1,rt0,rt90,rt0,rt180,rt0,rt6,rt6,rt146,rt147,rt1,rt91,rt125,rt126,rt179,rt69,rt98] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt17,rt17,rt12,rt12,rt12,rt17,rt12,rt12,rt12,rt17,rt12,rt6,rt70,rt70,rt69,rt98],
quote90 12055 96917085979 4808246378 145563658 1818727 0 0 [rt6,rt2,rt2,rt1,rt1,rt42,rt6,rt28,rt2,rt2,rt90,rt0,rt0,rt2,rt2,rt2,rt146,rt147,rt0,rt91,rt125,rt126,rt179,rt69,rt98] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt17,rt17,rt12,rt12,rt12,rt17,rt12,rt12,rt12,rt17,rt12,rt2,rt70,rt70,rt69,rt98],
quote90 12055 96917085979 5227065254 145563658 1818727 0 0 [rt1,rt0,rt6,rt2,rt0,rt42,rt1,rt28,rt0,rt0,rt90,rt0,rt180,rt0,rt0,rt0,rt2,rt147,rt0,rt91,rt125,rt126,rt179,rt69,rt98] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt17,rt17,rt12,rt12,rt12,rt17,rt12,rt12,rt12,rt17,rt12,rt404,rt70,rt70,rt69,rt98],
quote90 12055 96917085979 4634974838 145563658 1818727 0 0 [rt15,rt6,rt15,rt15,rt0,rt0,rt15,rt28,rt1,rt6,rt90,rt0,rt15,rt6,rt15,rt0,rt24,rt6,rt2,rt91,rt125,rt126,rt179,rt69,rt98] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt17,rt17,rt12,rt12,rt12,rt17,rt12,rt12,rt12,rt17,rt12,rt0,rt70,rt70,rt69,rt98],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt0,rt0,rt6,rt2,rt2,rt42,rt1,rt28,rt6,rt2,rt90,rt2,rt180,rt0,rt356,rt0,rt146,rt147,rt0,rt91,rt125,rt126,rt179,rt69,rt98] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt17,rt17,rt12,rt12,rt12,rt17,rt12,rt12,rt12,rt17,rt12,rt0,rt70,rt70,rt69,rt98],
quote90 12055 96917085979 4528785841 176354749 1480580 0 0 [rt0,rt0,rt2,rt0,rt6,rt300,rt0,rt283,rt1,rt0,rt517,rt1,rt0,rt1,(188476349,1380185),rt0,rt2,rt1,rt0,rt518,rt519,rt520,(162259059,1623044),rt464,rt465] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt185,rt185,rt185,rt127,rt127,rt127,rt185,rt127,rt127,rt127,rt185,rt127,rt6,rt466,rt466,rt464,rt465],
quote90 0 215079219389 0 250671290 990891 0 0 [rt0,rt2,rt24,rt1,rt2,rt7,rt1,rt7,rt0,rt0,rt0,rt0,rt0,rt1,rt1,rt0,rt6,rt6,rt0,rt521,rt522,rt523,(186999130,1392420),rt467,rt468] [rt148,rt1,rt148,rt148,rt148,rt148,rt1,rt1,rt6,rt1,rt0,rt128,rt128,rt128,rt0,rt128,rt128,rt128,rt0,rt128,rt1,rt469,rt469,rt467,rt468],
quote90 12055 96917085979 5039155560 175844159 1484809 0 0 [rt1,rt6,rt2,rt1,rt1,rt216,rt7,rt28,rt0,rt6,rt90,rt2,rt329,rt2,rt0,rt0,rt146,rt6,rt2,rt91,rt524,rt525,rt179,rt69,rt470] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt77,rt77,rt77,rt12,rt12,rt12,rt77,rt12,rt12,rt12,rt77,rt12,rt0,rt70,rt70,rt69,rt470],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt2,rt1,rt1,rt0,rt7,rt42,rt7,rt28,rt0,rt0,rt90,rt0,rt180,rt0,rt2,rt2,rt146,rt6,rt0,rt91,rt125,rt126,rt179,rt69,rt98] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt17,rt17,rt12,rt12,rt12,rt17,rt12,rt12,rt12,rt17,rt12,rt404,rt70,rt70,rt69,rt98],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt15,rt15,rt24,rt6,rt0,rt42,rt0,rt28,rt1,rt2,rt90,rt2,rt24,rt6,rt2,rt1,rt2,rt147,rt0,rt91,rt125,rt126,rt179,rt69,rt98] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt17,rt17,rt12,rt12,rt12,rt17,rt12,rt12,rt12,rt17,rt12,rt404,rt70,rt70,rt69,rt98]]
private theorem success : checkAll pk2_29_29_13_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_13_0 lg mn ≤ 83903083534718895 := by decide +kernel
theorem cert : Cert pk2_29_29_13_0 vx1 83903083534718895 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_13_0 83903083534718895 ≤ 86737058225785738 := by decide +kernel
end pk2_29_29_13_0_v

namespace pk2_29_29_16_0_v
private def lg : Ledger := ⟨vx1,vx13,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx73,
vx0,
vx0,
![0,133152771329,0,1874024548],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2726468742593,413834010806,39349111381,1530871009],
![17256144161000,272151105213,48036999347,0],
vx27,
![0,612679580093,25576961006,0],
vx38] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx29
  | some i => match i.val with
    | 1 => ![635935335965,51513242147,12004901928,249721136]
    | 3 => vx49
    | 4 => vx49
    | 5 => ![1909629010959,110083864082,21087696722,462456684]
    | 7 => vx29
    | 9 => vx29
    | 10 => vx29
    | 12 => ![1608657345969,110083855006,22247152440,494398724]
    | 13 => vx29
    | 15 => ![2408055373209,110083864082,21087696722,462456684]
    | 16 => ![3210435205209,166041182420,44197774902,247062983]
    | 17 => ![1800332005209,110083864082,21087696722,462456684]
    | 18 => vx29
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt0,rt2,rt2,rt330,rt2,rt279,rt0,rt7,rt574,rt0,rt2,rt0,rt575,rt2,(164612536,1596168),(182512431,1429580),rt2,rt576,rt241,rt242,rt457,rt177,rt178] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt220,rt220,rt220,rt155,rt155,rt155,rt220,rt155,rt155,rt155,rt220,rt155,rt284,rt262,rt262,rt177,rt178],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt7,rt7,rt0,rt7,rt225,rt1,rt173,rt1,rt1,rt358,rt0,rt1,rt1,rt359,rt2,rt486,rt2,rt2,rt360,rt136,rt137,rt288,rt73,rt74] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt107,rt107,rt107,rt62,rt62,rt62,rt107,rt62,rt62,rt62,rt107,rt62,rt142,rt89,rt89,rt73,rt74],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt0,rt6,rt0,rt2,rt225,rt0,rt173,rt1,rt1,rt358,rt6,rt2,rt2,rt359,rt1,rt486,(176649771,1478137),rt2,rt360,rt136,rt137,rt288,rt73,rt74] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt107,rt107,rt107,rt62,rt62,rt62,rt107,rt62,rt62,rt62,rt107,rt62,rt142,rt89,rt89,rt73,rt74],
quote90 12055 110083071808 4253300247 193465038 1338867 0 0 [rt2,rt2,rt0,rt1,rt1,rt40,rt0,rt27,rt1,rt6,rt117,rt1,rt6,rt2,rt0,rt0,rt245,rt0,rt408,rt118,rt581,rt582,rt233,rt362,rt363] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt57,rt57,rt57,rt16,rt16,rt16,rt57,rt16,rt16,rt16,rt57,rt16,rt2,rt119,rt119,rt362,rt363],
quote90 12055 110083071808 4538875574 193465038 1338867 0 0 [rt2,rt0,rt1,rt0,rt2,rt40,rt2,rt27,rt6,rt6,rt117,rt2,rt2,rt1,rt0,rt1,rt245,rt0,rt408,rt118,rt156,rt157,rt233,rt35,rt63] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt26,rt26,rt26,rt16,rt16,rt16,rt26,rt16,rt16,rt16,rt26,rt16,rt6,rt119,rt119,rt35,rt63],
quote90 12055 110083071808 4211704398 193465038 1338867 0 0 [rt2,rt1,rt7,rt15,rt7,rt40,rt1,rt27,rt2,rt1,rt117,rt1,rt0,rt0,rt0,rt1,rt0,rt595,rt0,rt118,rt156,rt157,rt233,rt35,rt63] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt26,rt26,rt26,rt16,rt16,rt16,rt26,rt16,rt16,rt16,rt26,rt16,rt183,rt119,rt119,rt35,rt63],
quote90 12055 110083071808 4684784010 193465038 1338867 0 0 [rt0,rt1,rt0,rt2,rt0,rt40,rt1,rt27,rt0,rt7,rt117,rt0,rt1,rt6,rt409,rt2,rt245,rt595,rt0,rt118,rt156,rt157,rt233,rt35,rt63] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt26,rt26,rt26,rt16,rt16,rt16,rt26,rt16,rt16,rt16,rt26,rt16,rt183,rt119,rt119,rt35,rt63],
quote90 12055 110083071808 4015984393 204102246 1253870 0 0 [rt24,rt6,rt15,rt24,rt6,rt0,rt24,rt280,rt0,rt6,rt6,rt0,rt2,rt0,rt47,rt0,rt24,rt15,rt15,rt583,rt156,rt157,(127939594,2089070),rt35,rt63] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt26,rt24,rt26,rt158,rt158,rt158,rt15,rt158,rt158,rt158,rt15,rt158,rt183,rt596,rt596,rt35,rt63],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt0,rt2,rt0,rt2,rt1,rt40,rt1,rt27,rt1,rt7,rt117,rt0,rt0,rt2,rt409,rt2,rt2,rt0,rt0,rt118,rt156,rt157,rt233,rt35,rt63] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt26,rt26,rt26,rt16,rt16,rt16,rt26,rt16,rt16,rt16,rt26,rt16,rt183,rt119,rt119,rt35,rt63],
quote90 12055 110083071808 3896037913 193465038 1338867 0 0 [rt1,rt1,rt0,rt1,rt2,rt40,rt0,rt27,rt2,rt7,rt117,rt0,rt0,rt0,rt409,rt1,rt245,rt0,rt0,rt118,rt585,rt586,rt233,rt364,rt365] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt57,rt57,rt57,rt16,rt16,rt16,rt57,rt16,rt16,rt16,rt57,rt16,rt2,rt119,rt119,rt364,rt365],
quote90 0 166040392635 0 202924386 1260521 0 0 [rt2,rt6,rt1,rt0,rt2,rt1,rt0,(302724434,807990),rt0,rt37,rt1,rt2,rt0,rt7,rt0,rt2,rt6,rt0,rt1,rt587,rt588,rt589,(152798736,1731077),rt597,rt598] [rt145,rt145,rt145,rt145,rt145,rt145,rt145,rt145,rt301,rt301,rt301,rt159,rt159,rt159,rt1,rt159,rt159,rt159,rt0,rt159,rt2,rt599,rt599,rt597,rt598],
quote90 12055 110083071808 4472529381 193465038 1338867 0 0 [rt6,rt0,rt0,rt2,rt1,rt1,rt1,rt27,rt0,rt6,rt117,rt0,rt1,rt0,rt1,rt6,rt245,rt2,rt0,rt118,rt593,rt594,rt233,rt366,rt367] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt57,rt57,rt57,rt16,rt16,rt16,rt57,rt16,rt16,rt16,rt57,rt16,rt2,rt119,rt119,rt366,rt367],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt0,rt0,rt2,rt6,rt1,rt40,rt7,rt27,rt1,(277558580,896416),rt117,rt0,rt0,rt2,rt1,rt2,rt0,rt2,rt2,rt118,rt156,rt157,rt233,rt35,rt63] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt26,rt26,rt26,rt16,rt16,rt16,rt26,rt16,rt16,rt16,rt26,rt16,rt183,rt119,rt119,rt35,rt63],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt15,rt2,rt6,rt6,rt1,rt40,rt2,rt27,rt0,rt0,rt117,rt2,rt15,rt2,rt1,rt0,rt0,rt0,rt0,rt118,rt156,rt157,rt233,rt35,rt63] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt26,rt26,rt26,rt16,rt16,rt16,rt26,rt16,rt16,rt16,rt26,rt16,rt183,rt119,rt119,rt35,rt63]]
private theorem success : checkAll pk2_29_29_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_16_0 lg mn ≤ 95952671194043236 := by decide +kernel
theorem cert : Cert pk2_29_29_16_0 vx1 95952671194043236 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_16_0 95952671194043236 ≤ 98851546758883479 := by decide +kernel
end pk2_29_29_16_0_v

namespace pk2_29_29_17_0_v
private def lg : Ledger := ⟨vx1,vx13,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx73,
vx0,
![0,133152771329,0,0],
vx74,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2726468742593,413834010806,43467304737,1530871009],
![17256144161001,272151105213,43918805991,0],
vx27,
![0,393184313199,25576961006,0],
![24615451164691,219495266894,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx30
  | some i => match i.val with
    | 1 => ![635935335964,51513242147,12004901928,249721136]
    | 3 => vx49
    | 4 => vx49
    | 5 => ![1909629010958,110083864082,21087696722,462456684]
    | 7 => vx30
    | 9 => vx30
    | 10 => vx30
    | 12 => ![1608657345968,110083855006,22247152440,494398724]
    | 13 => vx30
    | 15 => ![2408055373209,110083864082,21087696722,462456684]
    | 16 => ![3210435205208,166041182420,44197774902,247062983]
    | 17 => ![1800332005208,110083864082,21087696722,462456684]
    | 18 => vx30
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt1,rt2,rt1,rt0,rt330,rt2,rt279,rt2,rt7,rt574,rt1,rt1,rt1,rt575,rt2,rt6,rt0,rt0,rt576,rt241,rt242,rt457,rt177,rt178] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt220,rt220,rt220,rt155,rt155,rt155,rt220,rt155,rt155,rt155,rt220,rt155,rt284,rt262,rt262,rt177,rt178],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt7,rt37,rt0,rt7,rt225,rt1,rt173,rt2,rt580,rt358,rt2,rt2,rt0,rt359,rt2,rt486,rt0,rt1,rt360,rt136,rt137,rt288,rt73,rt74] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt107,rt107,rt107,rt62,rt62,rt62,rt107,rt62,rt62,rt62,rt107,rt62,rt142,rt89,rt89,rt73,rt74],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt1,rt0,rt0,rt2,rt225,rt7,rt173,rt0,rt1,rt358,rt0,rt1,rt0,rt359,rt0,rt486,rt0,rt1,rt360,rt136,rt137,rt288,rt73,rt74] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt107,rt107,rt107,rt62,rt62,rt62,rt107,rt62,rt62,rt62,rt107,rt62,rt142,rt89,rt89,rt73,rt74],
quote90 12055 110083071808 4253300247 193465038 1338867 0 0 [rt0,rt6,rt6,rt2,rt2,rt1,rt2,rt27,rt1,rt0,rt117,rt1,rt0,rt1,rt0,rt2,rt245,rt1,rt408,rt118,rt581,rt582,rt233,rt362,rt363] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt57,rt57,rt57,rt16,rt16,rt16,rt57,rt16,rt16,rt16,rt57,rt16,(156434177,1689561),rt119,rt119,rt362,rt363],
quote90 12055 110083071808 4538875574 193465038 1338867 0 0 [rt2,rt2,rt0,rt0,rt2,rt1,rt1,rt27,rt1,rt2,rt117,rt0,rt0,rt0,rt2,rt2,rt245,rt595,rt1,rt118,rt156,rt157,rt233,rt35,rt63] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt26,rt26,rt26,rt16,rt16,rt16,rt26,rt16,rt16,rt16,rt26,rt16,rt183,rt119,rt119,rt35,rt63],
quote90 12055 110083071808 4211704398 193465038 1338867 0 0 [rt6,rt15,rt0,rt6,rt0,rt1,rt0,rt27,rt0,rt1,rt117,rt0,rt0,rt0,rt6,rt0,rt0,rt0,rt6,rt118,rt156,rt157,rt233,rt35,rt63] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt26,rt26,rt26,rt16,rt16,rt16,rt26,rt16,rt16,rt16,rt26,rt16,rt183,rt119,rt119,rt35,rt63],
quote90 12055 110083071808 4684784010 193465038 1338867 0 0 [rt6,rt2,rt2,rt0,rt1,rt40,(297009767,828070),rt27,rt0,rt1,rt117,rt2,(232620502,1092825),rt0,rt1,rt2,rt2,rt0,rt0,rt118,rt156,rt157,rt233,rt35,rt63] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt26,rt26,rt26,rt16,rt16,rt16,rt26,rt16,rt16,rt16,rt26,rt16,rt183,rt119,rt119,rt35,rt63],
quote90 12055 110083071808 4015984393 204102246 1253870 0 0 [rt2,rt15,rt6,rt24,rt24,rt1,rt6,rt280,rt0,rt15,rt6,rt6,rt15,rt2,rt15,rt0,rt2,rt6,rt0,rt583,rt156,rt157,(127939594,2089070),rt35,rt63] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt26,rt15,rt24,rt158,rt158,rt158,rt15,rt158,rt158,rt158,rt26,rt158,rt183,rt596,rt596,rt35,rt63],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt1,rt0,rt1,rt0,rt0,rt40,rt7,rt27,rt2,(277558580,896416),rt117,rt0,rt0,rt2,rt409,rt1,rt245,rt6,rt408,rt118,rt156,rt157,rt233,rt35,rt63] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt26,rt26,rt26,rt16,rt16,rt16,rt26,rt16,rt16,rt16,rt26,rt16,rt183,rt119,rt119,rt35,rt63],
quote90 12055 110083071808 3896037913 193465038 1338867 0 0 [rt2,rt6,rt2,rt0,rt1,rt1,rt0,rt27,rt0,rt7,rt117,rt2,rt0,rt6,rt1,rt2,rt0,rt2,rt0,rt118,rt585,rt586,rt233,rt364,rt365] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt57,rt57,rt57,rt16,rt16,rt16,rt57,rt16,rt16,rt16,rt57,rt16,rt6,rt119,rt119,rt364,rt365],
quote90 0 166040392635 0 327800896 719879 0 0 [rt0,rt2,rt2,rt1,rt7,rt1,rt1,(302724434,807990),rt2,rt1,rt1,rt0,rt2,rt7,rt7,rt0,rt2,rt1,rt0,rt587,rt588,rt589,(152798736,1731077),rt597,rt598] [rt145,rt145,rt145,rt145,rt145,rt145,rt145,rt145,rt1,rt301,rt301,rt159,rt159,rt159,rt2,rt159,rt159,rt159,rt0,rt159,rt0,rt599,rt599,rt597,rt598],
quote90 12055 110083071808 4472529381 193465038 1338867 0 0 [rt0,rt2,rt0,rt2,rt0,rt1,rt2,rt27,rt1,rt0,rt117,rt2,rt1,rt0,rt0,rt6,rt245,rt1,rt0,rt118,rt593,rt594,rt233,rt366,rt367] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt57,rt57,rt57,rt16,rt16,rt16,rt57,rt16,rt16,rt16,rt57,rt16,(152838172,1730626),rt119,rt119,rt366,rt367],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt0,rt2,rt1,rt2,rt1,rt40,rt1,rt27,rt0,rt1,rt117,rt0,rt1,rt0,rt1,rt1,rt0,rt595,rt0,rt118,rt156,rt157,rt233,rt35,rt63] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt26,rt26,rt26,rt16,rt16,rt16,rt26,rt16,rt16,rt16,rt26,rt16,rt183,rt119,rt119,rt35,rt63],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt47,rt15,rt2,rt15,rt1,rt40,rt0,rt27,rt1,rt2,rt117,rt1,rt2,rt0,rt0,rt0,rt0,rt2,rt0,rt118,rt156,rt157,rt233,rt35,rt63] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt26,rt26,rt26,rt16,rt16,rt16,rt26,rt16,rt16,rt16,rt26,rt16,rt183,rt119,rt119,rt35,rt63]]
private theorem success : checkAll pk2_29_29_17_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_17_0 lg mn ≤ 93507310025278435 := by decide +kernel
theorem cert : Cert pk2_29_29_17_0 vx1 93507310025278435 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_17_0 93507310025278435 ≤ 96341284716345278 := by decide +kernel
end pk2_29_29_17_0_v

namespace pk2_29_29_1_0_v
private def lg : Ledger := ⟨vx1,vx13,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![118562779198,139822062245,3337462288,0],
vx0,
vx0,
vx74,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2726468742593,413834010806,39349111381,624389561],
![17256144161001,272151105213,79448597319,0],
vx0,
![16624797967360,371259946359,1907025060,0],
![24732343923641,241419633735,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx8
  | some i => match i.val with
    | 1 => ![635935335964,51513242147,12004901532,249721136]
    | 3 => ![585363814151,51513481146,11046669234,249721245]
    | 4 => ![585363814151,51513481146,11046669234,249721245]
    | 5 => ![1909629010958,110083855006,21087697274,462457881]
    | 7 => vx8
    | 9 => vx8
    | 10 => vx8
    | 12 => ![1608657345968,110083855006,22247152869,462457881]
    | 13 => vx8
    | 15 => ![2408055373209,110083855006,21087697274,462457881]
    | 16 => ![3210435205208,166041182420,44197775065,341428191]
    | 17 => ![1800332005208,110083855006,21087697274,462457881]
    | 18 => vx8
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt1,rt1,rt2,rt0,rt1,rt1,rt279,rt2,rt7,rt574,rt0,rt1,rt1,rt575,rt0,(164612536,1596168),(182512431,1429580),rt2,rt576,rt241,rt242,(160265209,1645813),rt213,rt214] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt220,rt220,rt220,rt155,rt155,rt155,rt220,rt155,rt155,rt155,rt220,rt155,rt6,rt577,rt577,rt213,rt214],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt37,rt1,rt0,rt1,rt225,rt7,rt173,rt1,rt580,rt358,rt2,rt6,rt0,rt359,rt1,rt6,rt0,rt2,rt360,rt136,rt137,rt578,rt102,rt103] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt107,rt107,rt107,rt62,rt62,rt62,rt107,rt62,rt62,rt62,rt107,rt62,rt142,rt361,rt361,rt102,rt103],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt0,rt0,rt6,rt1,rt1,rt579,rt173,rt2,rt580,rt358,rt2,rt1,rt0,rt359,rt0,rt486,rt6,rt1,rt360,rt136,rt137,rt578,rt102,rt103] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt107,rt107,rt107,rt62,rt62,rt62,rt107,rt62,rt62,rt62,rt107,rt62,rt142,rt361,rt361,rt102,rt103],
quote90 12055 110083071808 4253300247 193465038 1338867 0 0 [rt2,rt1,rt1,rt2,rt0,rt1,rt1,rt27,rt1,rt0,rt117,rt0,rt0,rt0,rt1,rt0,rt245,rt1,rt408,rt118,rt581,rt582,rt232,rt433,rt434] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt57,rt57,rt57,rt16,rt16,rt16,rt57,rt16,rt16,rt16,rt57,rt16,rt2,rt41,rt41,rt433,rt434],
quote90 12055 110083071808 4538875574 193465038 1338867 0 0 [rt0,rt7,rt0,rt2,rt2,rt40,rt0,rt27,rt0,rt0,rt117,rt0,rt0,rt2,rt6,rt1,rt245,rt0,rt1,rt118,rt156,rt157,rt232,rt41,rt95] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt26,rt26,rt26,rt16,rt16,rt16,rt26,rt16,rt16,rt16,rt26,rt16,rt183,rt41,rt41,rt41,rt95],
quote90 12055 110083071808 4211704398 193465038 1338867 0 0 [rt1,rt0,rt0,rt0,rt0,rt40,rt0,rt27,rt1,rt1,rt117,rt0,rt2,rt1,rt1,rt0,rt245,rt2,rt0,rt118,rt156,rt157,rt232,rt41,rt95] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt26,rt26,rt26,rt16,rt16,rt16,rt26,rt16,rt16,rt16,rt26,rt16,rt183,rt41,rt41,rt41,rt95],
quote90 12055 110083071808 4684784010 193465038 1338867 0 0 [rt0,rt6,rt0,rt0,rt0,rt0,rt1,rt27,rt0,rt7,rt117,rt0,rt0,rt0,rt0,rt0,rt245,rt0,rt2,rt118,rt156,rt157,rt232,rt41,rt95] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt26,rt26,rt26,rt16,rt16,rt16,rt26,rt16,rt16,rt16,rt26,rt16,rt183,rt41,rt41,rt41,rt95],
quote90 12055 110083071808 4015984393 204102246 1253870 0 0 [rt0,rt2,rt0,rt2,rt0,rt546,rt0,rt280,rt0,rt7,(130533718,2045060),rt1,rt0,rt2,(228434025,1116466),rt2,rt0,rt2,rt1,rt583,rt156,rt157,(163513318,1608720),rt41,rt95] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt26,rt26,rt26,rt158,rt158,rt158,rt26,rt158,rt158,rt158,rt26,rt158,rt183,rt584,rt584,rt41,rt95],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt0,rt0,rt2,rt0,rt0,rt2,rt0,rt27,rt15,rt6,rt117,rt2,rt15,rt6,rt15,rt0,rt6,rt6,rt0,rt118,rt156,rt157,rt232,rt41,rt95] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt4,rt26,rt16,rt16,rt16,rt24,rt16,rt16,rt16,rt47,rt16,rt6,rt41,rt41,rt41,rt95],
quote90 12055 110083071808 3896037913 193465038 1338867 0 0 [rt0,rt1,rt0,rt2,rt2,rt40,rt1,rt27,rt0,rt1,rt117,rt1,rt1,rt6,rt409,rt0,rt0,rt0,rt6,rt118,rt585,rt586,rt232,rt435,rt436] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt57,rt57,rt57,rt16,rt16,rt16,rt57,rt16,rt16,rt16,rt57,rt16,rt2,rt41,rt41,rt435,rt436],
quote90 0 166040392635 0 202924386 1260521 0 0 [rt6,rt1,rt7,rt1,rt0,rt1,rt0,(302724434,807990),rt6,rt7,rt0,rt1,rt0,rt1,rt1,rt2,rt2,rt1,rt2,rt587,rt588,rt589,(188372460,1381045),rt590,rt591] [rt145,rt145,rt145,rt145,rt145,rt145,rt145,rt145,rt301,rt301,rt301,rt159,rt159,rt159,rt2,rt159,rt159,rt159,rt1,rt159,rt2,rt592,rt592,rt590,rt591],
quote90 12055 110083071808 4472529381 193465038 1338867 0 0 [rt2,rt6,rt0,rt2,rt0,rt40,rt0,rt27,rt0,rt7,rt117,rt2,rt6,rt0,rt1,rt1,rt0,rt2,rt2,rt118,rt593,rt594,rt232,rt437,rt438] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt57,rt57,rt57,rt16,rt16,rt16,rt57,rt16,rt16,rt16,rt57,rt16,rt6,rt41,rt41,rt437,rt438],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt2,rt0,rt0,rt1,rt1,rt40,rt7,rt27,rt2,rt1,rt117,rt7,rt2,rt0,rt1,rt0,rt245,rt0,rt2,rt118,rt156,rt157,rt232,rt41,rt95] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt26,rt26,rt26,rt16,rt16,rt16,rt26,rt16,rt16,rt16,rt26,rt16,rt183,rt41,rt41,rt41,rt95],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt15,rt6,rt6,rt6,rt2,rt1,rt0,rt27,rt1,rt0,rt117,rt1,rt15,rt0,rt0,rt0,rt0,rt2,rt2,rt118,rt156,rt157,rt232,rt41,rt95] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt26,rt26,rt26,rt16,rt16,rt16,rt26,rt16,rt16,rt16,rt26,rt16,rt183,rt41,rt41,rt41,rt95]]
private theorem success : checkAll pk2_29_29_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_1_0 lg mn ≤ 94535857759821022 := by decide +kernel
theorem cert : Cert pk2_29_29_1_0 vx1 94535857759821022 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_1_0 94535857759821022 ≤ 97369832450887865 := by decide +kernel
end pk2_29_29_1_0_v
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

namespace pk2_29_29_20_0_v
private def lg : Ledger := ⟨vx1,vx36,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![34351575142,2348659384,542730217,17972358],
vx0,
![224622932378,0,0,0],
![0,183011466384,0,2485216924],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3061980123231,654218987919,53873506185,834380226],
![17256144161001,0,38303416519,0],
vx27,
![0,598907644671,25576961006,0],
vx38] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx5
  | some i => match i.val with
    | 1 => ![635935335965,51513249614,12004901927,249721207]
    | 3 => ![585363822412,51513468655,11046669351,249721890]
    | 4 => ![585363822412,51513468655,11046669351,249721890]
    | 5 => ![1323144806247,96917869424,19167021301,511240894]
    | 7 => vx5
    | 9 => vx5
    | 10 => vx5
    | 12 => vx5
    | 13 => vx5
    | 15 => ![1836142588247,96917869424,19222675420,511240894]
    | 16 => ![2396928544248,148650696938,38012914233,323633496]
    | 17 => ![1351720515247,96917869424,19167021301,511240894]
    | 18 => vx5
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt2,rt1,rt0,rt0,rt281,rt0,rt282,rt0,rt0,(91457739,2982142),rt2,(170721112,1527240),rt0,rt6,rt0,(129896507,2054656),(143617071,1848040),rt0,(47172909,5905302),rt241,rt242,rt457,rt177,rt178] [rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt320,rt320,rt320,rt269,rt269,rt269,rt320,rt269,rt269,rt269,rt320,rt269,rt284,rt262,rt262,rt177,rt178],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt1,rt7,rt1,rt7,rt175,rt1,rt176,rt2,rt0,rt600,rt1,(161595090,1630626),rt2,rt2,rt0,rt601,rt602,rt2,rt603,rt136,rt137,rt288,rt73,rt74] [rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt221,rt221,rt221,rt160,rt160,rt160,rt221,rt160,rt160,rt160,rt221,rt160,rt142,rt89,rt89,rt73,rt74],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt0,rt1,rt2,rt2,rt175,rt254,rt176,rt1,(192812349,1344273),rt600,rt1,(161595090,1630626),rt1,(151495418,1745960),rt0,rt601,rt602,(167994903,1557542),rt603,rt136,rt137,rt288,rt73,rt74] [rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt221,rt221,rt221,rt160,rt160,rt160,rt221,rt160,rt160,rt160,rt221,rt160,rt142,rt89,rt89,rt73,rt74],
quote90 12055 96917085979 4845071315 175844159 1484809 0 0 [rt0,rt7,rt0,rt0,rt0,rt216,rt0,rt28,rt0,rt0,rt234,rt2,rt547,rt1,rt0,rt2,rt250,rt2,rt0,rt235,rt527,rt528,rt236,rt368,rt369] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt36,rt36,rt36,rt161,rt161,rt161,rt36,rt161,rt161,rt161,rt36,rt161,rt2,rt66,rt66,rt368,rt369],
quote90 12055 96917085979 5097892054 145563658 1818727 0 0 [rt0,rt0,rt6,rt0,rt1,rt42,rt2,rt28,rt1,rt0,rt234,rt7,rt547,rt2,rt6,rt0,rt250,rt410,rt487,rt235,rt129,rt130,rt236,rt34,rt64] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt36,rt36,rt36,rt33,rt33,rt33,rt36,rt33,rt33,rt33,rt36,rt33,rt140,rt66,rt66,rt34,rt64],
quote90 12055 96917085979 4808246378 145563658 1818727 0 0 [rt0,rt1,rt2,rt0,rt2,rt42,rt1,rt28,rt0,rt2,rt234,rt1,rt0,rt1,rt0,rt0,rt250,rt2,rt0,rt235,rt129,rt130,rt236,rt34,rt64] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt36,rt36,rt36,rt33,rt33,rt33,rt36,rt33,rt33,rt33,rt36,rt33,rt140,rt66,rt66,rt34,rt64],
quote90 12055 96917085979 5227065254 145563658 1818727 0 0 [rt0,rt2,rt6,rt2,rt1,rt2,rt2,rt28,rt1,rt1,rt234,rt7,rt0,rt0,rt2,rt0,rt250,rt410,rt487,rt235,rt129,rt130,rt236,rt34,rt64] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt36,rt36,rt36,rt33,rt33,rt33,rt36,rt33,rt33,rt33,rt36,rt33,rt140,rt66,rt66,rt34,rt64],
quote90 12055 96917085979 4634974838 145563658 1818727 0 0 [rt6,rt15,rt15,rt15,rt15,rt0,rt24,rt28,rt1,rt24,rt234,rt1,rt6,rt0,rt2,rt0,rt250,rt6,rt2,rt235,rt129,rt130,rt236,rt34,rt64] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt36,rt36,rt36,rt33,rt33,rt33,rt36,rt33,rt33,rt33,rt36,rt33,rt140,rt66,rt66,rt34,rt64],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt0,rt2,rt0,rt2,rt0,rt42,rt1,rt28,rt0,rt1,rt234,rt1,rt547,rt0,rt0,rt1,rt6,rt410,rt487,rt235,rt129,rt130,rt236,rt34,rt64] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt36,rt36,rt36,rt33,rt33,rt33,rt36,rt33,rt33,rt33,rt36,rt33,rt140,rt66,rt66,rt34,rt64],
quote90 12055 96917085979 4528785841 176354749 1480580 0 0 [rt6,rt2,rt1,rt6,rt0,rt300,rt0,rt283,rt2,rt0,(100843874,2691755),rt0,rt2,rt1,(176476799,1479570),rt0,(143227540,1853906),rt0,rt2,(52014179,5342720),rt529,rt530,(126774931,2111431),rt370,rt371] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt321,rt321,rt321,rt270,rt270,rt270,rt321,rt270,rt270,rt270,rt321,rt270,rt568,rt441,rt441,rt370,rt371],
quote90 0 148649915761 0 250671290 990891 0 0 [rt0,rt1,rt24,rt2,rt0,rt7,rt0,rt1,rt0,rt1,(196712440,1311971),rt2,rt2,rt0,rt0,rt1,rt0,rt2,rt2,(101462176,2673832),(58947247,4698102),(92637206,2941290),(148054930,1785249),(111716567,2416602),(126562450,2115511)] [rt372,rt372,rt372,rt372,rt372,rt372,rt372,rt372,rt1,rt2,rt2,rt411,rt411,rt411,rt2,rt411,rt411,rt411,rt1,rt411,rt0,(104169319,2596552),(104169319,2596552),(111716567,2416602),(126562450,2115511)],
quote90 12055 96917085979 5039155560 175844159 1484809 0 0 [rt1,rt0,rt1,rt0,rt6,rt216,rt7,rt28,rt6,rt0,rt234,rt2,rt2,rt6,rt548,rt1,rt250,rt0,rt0,rt235,rt531,rt532,rt236,rt488,rt373] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt36,rt36,rt36,rt161,rt161,rt161,rt36,rt161,rt161,rt161,rt36,rt161,rt2,rt66,rt66,rt488,rt373],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt0,rt0,rt0,rt2,rt7,rt42,rt7,rt28,rt7,rt6,rt234,rt2,rt0,rt0,rt548,rt0,rt250,rt410,rt0,rt235,rt129,rt130,rt236,rt34,rt64] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt36,rt36,rt36,rt33,rt33,rt33,rt36,rt33,rt33,rt33,rt36,rt33,rt140,rt66,rt66,rt34,rt64],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt0,rt24,rt15,rt2,rt1,rt42,rt0,rt28,rt2,rt0,rt234,rt0,rt6,rt0,rt0,rt0,rt250,rt2,rt487,rt235,rt129,rt130,rt236,rt34,rt64] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt36,rt36,rt36,rt33,rt33,rt33,rt36,rt33,rt33,rt33,rt36,rt33,rt140,rt66,rt66,rt34,rt64]]
private theorem success : checkAll pk2_29_29_20_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_20_0 lg mn ≤ 86481259315575682 := by decide +kernel
theorem cert : Cert pk2_29_29_20_0 vx1 86481259315575682 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_20_0 86481259315575682 ≤ 89380134880415925 := by decide +kernel
end pk2_29_29_20_0_v

namespace pk2_29_29_21_0_v
private def lg : Ledger := ⟨vx1,vx19,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![34351575142,2348659384,542730217,17972358],
![224622932378,183011466384,0,0],
vx0,
![0,0,0,2485216924],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3061980123231,654218987919,46603994286,834380226],
![17256144161001,0,45572928418,0],
vx27,
![0,598907644671,25576961006,0],
vx38] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx5
  | some i => match i.val with
    | 1 => ![635935335964,51513249614,12004901927,249721207]
    | 3 => ![585363822411,51513468655,11046669351,249721890]
    | 4 => ![585363822411,51513468655,11046669351,249721890]
    | 5 => ![1323144806247,96917869424,19167021301,511240894]
    | 7 => vx5
    | 9 => vx5
    | 10 => vx5
    | 12 => vx5
    | 13 => vx5
    | 15 => ![1836142588247,96917869424,19222675373,511240894]
    | 16 => ![2416754507247,147577679224,37664390587,272620586]
    | 17 => ![1351720515247,96917869424,19167021301,511240894]
    | 18 => vx5
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt2,rt2,rt1,rt6,rt281,rt6,rt282,rt1,rt2,(91457739,2982142),rt2,(170721112,1527240),rt1,(160051063,1648258),rt1,(129896507,2054656),(143617071,1848040),rt0,(47172909,5905302),rt241,rt242,rt457,rt177,rt178] [rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt320,rt320,rt320,rt269,rt269,rt269,rt320,rt269,rt269,rt269,rt320,rt269,rt6,rt262,rt262,rt177,rt178],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt7,rt1,rt2,rt7,rt175,rt254,rt176,rt0,(192812349,1344273),rt600,rt1,(161595090,1630626),rt1,(151495418,1745960),rt2,rt601,rt602,rt2,rt603,rt136,rt137,rt288,rt73,rt74] [rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt221,rt221,rt221,rt160,rt160,rt160,rt221,rt160,rt160,rt160,rt221,rt160,rt142,rt89,rt89,rt73,rt74],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt1,rt7,rt0,rt0,rt175,rt254,rt176,rt0,rt0,rt600,rt0,rt2,rt6,(151495418,1745960),rt1,rt601,rt602,(167994903,1557542),rt603,rt136,rt137,rt288,rt73,rt74] [rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt221,rt221,rt221,rt160,rt160,rt160,rt221,rt160,rt160,rt160,rt221,rt160,rt142,rt89,rt89,rt73,rt74],
quote90 12055 96917085979 4845071315 175844159 1484809 0 0 [rt2,rt1,rt2,rt1,rt0,rt216,rt2,rt28,rt1,rt0,rt234,rt2,rt547,rt0,rt2,rt0,rt250,rt0,rt0,rt235,rt527,rt528,rt236,rt368,rt369] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt36,rt36,rt36,rt161,rt161,rt161,rt36,rt161,rt161,rt161,rt36,rt161,rt567,rt66,rt66,rt368,rt369],
quote90 12055 96917085979 5097892054 145563658 1818727 0 0 [rt0,rt0,rt2,rt2,rt1,rt42,rt0,rt28,rt6,rt1,rt234,rt1,rt547,rt1,rt2,rt0,rt250,rt2,rt487,rt235,rt129,rt130,rt236,rt34,rt64] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt36,rt36,rt36,rt33,rt33,rt33,rt36,rt33,rt33,rt33,rt36,rt33,rt140,rt66,rt66,rt34,rt64],
quote90 12055 96917085979 4808246378 145563658 1818727 0 0 [rt0,rt0,rt2,rt1,rt0,rt42,rt1,rt28,rt2,rt1,rt234,rt6,rt2,rt0,rt0,rt0,rt250,rt410,rt0,rt235,rt129,rt130,rt236,rt34,rt64] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt36,rt36,rt36,rt33,rt33,rt33,rt36,rt33,rt33,rt33,rt36,rt33,rt140,rt66,rt66,rt34,rt64],
quote90 12055 96917085979 5227065254 145563658 1818727 0 0 [rt1,rt1,rt1,rt6,rt1,rt0,rt1,rt28,rt2,rt1,rt234,rt0,rt0,rt0,rt6,rt0,rt250,rt2,rt487,rt235,rt129,rt130,rt236,rt34,rt64] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt36,rt36,rt36,rt33,rt33,rt33,rt36,rt33,rt33,rt33,rt36,rt33,rt140,rt66,rt66,rt34,rt64],
quote90 12055 96917085979 4634974838 145563658 1818727 0 0 [rt0,rt15,rt15,rt24,rt6,rt0,rt2,rt28,rt0,rt0,rt234,rt0,rt2,rt0,rt6,rt0,rt15,rt15,rt15,rt235,rt129,rt130,rt236,rt34,rt64] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt36,rt36,rt36,rt33,rt33,rt33,rt36,rt33,rt33,rt33,rt36,rt33,rt140,rt66,rt66,rt34,rt64],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt1,rt2,rt0,rt1,rt0,rt42,rt7,rt28,rt2,rt0,rt234,rt0,rt6,rt1,rt548,rt0,rt250,rt410,rt0,rt235,rt129,rt130,rt236,rt34,rt64] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt36,rt36,rt36,rt33,rt33,rt33,rt36,rt33,rt33,rt33,rt36,rt33,rt140,rt66,rt66,rt34,rt64],
quote90 12055 96917085979 4528785841 176354749 1480580 0 0 [rt1,rt2,rt1,rt0,rt0,rt1,rt2,rt283,rt0,rt0,(100843874,2691755),rt1,rt2,rt0,rt2,rt0,(143227540,1853906),rt0,rt0,(52014179,5342720),rt529,rt530,(126774931,2111431),rt370,rt371] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt321,rt321,rt321,rt270,rt270,rt270,rt321,rt270,rt270,rt270,rt321,rt270,rt2,rt441,rt441,rt370,rt371],
quote90 0 147576894228 0 250671290 990891 0 0 [rt0,rt1,rt6,rt2,rt0,rt37,rt0,rt1,rt0,rt2,(194934257,1326698),rt2,rt1,rt2,rt0,rt1,rt0,rt1,rt2,(100545008,2700419),(59151637,4681943),(92717149,2938521),(147660226,1789757),(111775588,2415195),(126602829,2114736)] [rt196,rt196,rt196,rt196,rt196,rt196,rt196,rt196,rt0,rt0,rt0,rt412,rt412,rt412,rt2,rt412,rt412,rt412,rt0,rt412,rt0,(103891611,2603407),(103891611,2603407),(111775588,2415195),(126602829,2114736)],
quote90 12055 96917085979 5039155560 175844159 1484809 0 0 [rt2,rt0,rt0,rt0,rt0,rt216,rt7,rt28,rt0,rt2,rt234,rt0,rt0,rt6,rt548,rt0,rt250,rt0,rt0,rt235,rt531,rt532,rt236,rt488,rt373] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt36,rt36,rt36,rt161,rt161,rt161,rt36,rt161,rt161,rt161,rt36,rt161,rt2,rt66,rt66,rt488,rt373],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt0,rt0,rt0,rt1,rt7,rt42,rt1,rt28,rt7,rt0,rt234,rt0,rt0,rt2,rt0,rt0,rt250,rt410,rt0,rt235,rt129,rt130,rt236,rt34,rt64] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt36,rt36,rt36,rt33,rt33,rt33,rt36,rt33,rt33,rt33,rt36,rt33,rt140,rt66,rt66,rt34,rt64],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt6,rt2,rt15,rt24,rt1,rt42,rt0,rt28,rt0,rt2,rt234,rt2,rt24,rt1,rt548,rt1,rt250,rt6,rt0,rt235,rt129,rt130,rt236,rt34,rt64] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt36,rt36,rt36,rt33,rt33,rt33,rt36,rt33,rt33,rt33,rt36,rt33,rt140,rt66,rt66,rt34,rt64]]
private theorem success : checkAll pk2_29_29_21_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_21_0 lg mn ≤ 84236274137086254 := by decide +kernel
theorem cert : Cert pk2_29_29_21_0 vx1 84236274137086254 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_21_0 84236274137086254 ≤ 87070248828153097 := by decide +kernel
end pk2_29_29_21_0_v

namespace pk2_29_29_24_0_v
private def lg : Ledger := ⟨vx1,vx13,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx37,
vx0,
vx70,
vx71,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2724641329790,748157840453,61383455886,0],
![16907999857001,0,47411974685,1041170093],
vx0,
![15021219562310,596863669028,1907049214,0],
vx38] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx9
  | some i => match i.val with
    | 1 => ![635935335965,51513242147,12004901703,249721136]
    | 3 => vx76
    | 4 => vx76
    | 5 => ![1909629010959,110083855006,21087697273,462457575]
    | 7 => vx9
    | 9 => vx9
    | 10 => vx9
    | 12 => ![1608657345969,110083855006,22247152868,462457575]
    | 13 => vx9
    | 15 => ![2408055373210,110083864693,21087697273,462457575]
    | 16 => ![2900473822989,153485012636,49646663129,404964895]
    | 17 => ![1800332005209,110083855006,21087697273,462457575]
    | 18 => vx9
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt1,rt2,rt1,rt1,rt330,rt0,rt279,rt0,rt7,rt533,rt0,rt1,rt2,rt534,rt2,rt2,rt535,rt0,rt536,rt243,rt244,(151497728,1745934),rt177,rt178] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt186,rt186,rt186,rt131,rt131,rt131,rt186,rt131,rt131,rt131,rt186,rt131,rt6,rt604,rt604,rt177,rt178],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt1,rt7,rt2,rt1,rt225,rt7,rt173,rt2,rt1,rt318,rt0,rt0,rt6,rt406,rt1,rt0,rt407,rt0,rt319,rt138,rt139,rt605,rt73,rt74] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt38,rt38,rt38,rt11,rt38,rt38,rt38,rt11,rt38,rt2,rt374,rt374,rt73,rt74],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt6,rt0,rt2,rt2,rt225,rt1,rt173,rt0,rt7,rt318,rt2,rt1,rt0,rt406,rt0,(174049925,1499670),rt407,rt1,rt319,rt138,rt139,rt605,rt73,rt74] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt38,rt38,rt38,rt11,rt38,rt38,rt38,rt11,rt38,rt2,rt374,rt374,rt73,rt74],
quote90 12055 110083071808 4253300247 193465038 1338867 0 0 [rt6,rt2,rt0,rt0,rt0,rt40,rt0,rt27,rt2,rt0,rt110,rt6,rt1,rt1,rt0,rt0,rt258,rt1,rt1,rt92,rt537,rt538,rt251,rt362,rt363] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt187,rt187,rt187,rt13,rt13,rt13,rt187,rt13,rt13,rt13,rt187,rt13,rt0,rt35,rt35,rt362,rt363],
quote90 12055 110083071808 4538875574 193465038 1338867 0 0 [rt1,rt2,rt0,rt2,rt0,rt1,rt2,rt27,rt6,rt2,rt110,rt1,rt2,rt0,rt0,rt2,rt258,rt2,rt1,rt92,rt132,rt133,rt251,rt35,rt63] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt13,rt13,rt13,rt4,rt13,rt13,rt13,rt4,rt13,rt479,rt35,rt35,rt35,rt63],
quote90 12055 110083071808 4211704398 193465038 1338867 0 0 [rt0,rt2,rt1,rt0,rt2,rt40,rt1,rt27,rt0,rt7,rt110,rt1,rt0,rt0,rt292,rt2,rt258,rt0,rt6,rt92,rt132,rt133,rt251,rt35,rt63] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt13,rt13,rt13,rt4,rt13,rt13,rt13,rt4,rt13,rt2,rt35,rt35,rt35,rt63],
quote90 12055 110083071808 4684784010 193465038 1338867 0 0 [rt1,rt0,rt0,rt1,rt0,rt6,rt0,rt27,rt1,rt7,rt110,rt0,rt2,rt0,rt292,rt1,rt0,rt2,rt2,rt92,rt132,rt133,rt251,rt35,rt63] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt13,rt13,rt13,rt4,rt13,rt13,rt13,rt4,rt13,rt0,rt35,rt35,rt35,rt63],
quote90 12055 110083071808 4015984393 204102246 1253870 0 0 [rt2,rt1,rt0,rt0,rt2,rt546,rt0,rt280,rt0,rt7,(142067350,1871377),rt0,rt0,rt0,(248617882,1002487),rt2,rt6,rt2,rt1,rt539,rt132,rt133,(154745836,1708842),rt35,rt63] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt134,rt134,rt134,rt4,rt134,rt134,rt134,rt4,rt134,rt2,rt606,rt606,rt35,rt63],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt2,rt1,rt2,rt1,rt2,rt0,rt6,rt27,rt2,rt6,rt110,rt15,rt0,rt6,rt6,rt6,rt24,rt6,rt2,rt92,rt132,rt133,rt251,rt35,rt63] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt13,rt13,rt13,rt4,rt13,rt13,rt13,rt4,rt13,rt0,rt35,rt35,rt35,rt63],
quote90 12055 110083071808 3896037913 193465038 1338867 0 0 [rt0,rt1,rt0,rt0,rt1,rt40,rt0,rt27,rt2,rt7,rt110,rt0,rt1,rt6,rt292,rt0,rt258,rt1,rt1,rt92,rt540,rt541,rt251,rt364,rt365] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt188,rt188,rt188,rt13,rt13,rt13,rt188,rt13,rt13,rt13,rt188,rt13,rt1,rt35,rt35,rt364,rt365],
quote90 0 153484231393 0 202924386 1260521 0 0 [rt2,rt0,rt6,rt0,rt6,rt1,rt6,rt7,rt0,rt1,rt6,rt0,rt0,rt6,rt1,rt0,rt6,rt1,rt2,rt6,rt542,rt543,(185775859,1402551),rt607,rt608] [rt78,rt78,rt78,rt78,rt78,rt78,rt78,rt78,rt78,rt0,rt78,rt135,rt135,rt135,rt78,rt135,rt135,rt135,rt0,rt135,rt573,rt609,rt609,rt607,rt608],
quote90 12055 110083071808 4472529381 193465038 1338867 0 0 [rt2,rt1,rt6,rt1,rt1,rt40,rt1,rt27,rt1,rt0,rt110,rt0,rt1,rt0,rt1,rt1,rt2,rt0,rt0,rt92,rt544,rt545,rt251,rt366,rt367] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt189,rt189,rt189,rt13,rt13,rt13,rt189,rt13,rt13,rt13,rt189,rt13,(198585676,1296456),rt35,rt35,rt366,rt367],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt0,rt0,rt0,rt0,rt7,rt40,(297009767,828070),rt27,rt0,rt1,rt110,rt0,rt1,rt6,rt292,rt7,rt0,rt0,rt1,rt92,rt132,rt133,rt251,rt35,rt63] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt13,rt13,rt13,rt4,rt13,rt13,rt13,rt4,rt13,rt2,rt35,rt35,rt35,rt63],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt24,rt24,rt24,rt24,rt0,rt40,rt0,rt27,rt0,rt6,rt15,rt0,rt47,rt0,rt2,rt6,rt2,rt2,rt7,rt92,rt132,rt133,rt6,rt35,rt63] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt13,rt13,rt13,rt4,rt13,rt13,rt13,rt4,rt13,rt479,rt35,rt35,rt35,rt63]]
private theorem success : checkAll pk2_29_29_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_24_0 lg mn ≤ 94842339236608386 := by decide +kernel
theorem cert : Cert pk2_29_29_24_0 vx1 94842339236608386 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_24_0 94842339236608386 ≤ 97741214801448629 := by decide +kernel
end pk2_29_29_24_0_v

namespace pk2_29_29_25_0_v
private def lg : Ledger := ⟨vx1,vx13,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx37,
vx0,
vx0,
![0,81408496397,0,1641829722],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2724641329790,477503910081,61383455886,1041170093],
![16907999857001,270653930373,47411974685,0],
![15021219562310,0,0,0],
![0,377368402134,1907049214,0],
![24615451164691,219495266894,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx9
  | some i => match i.val with
    | 1 => ![635935335965,51513242147,12004901703,249721136]
    | 3 => vx72
    | 4 => ![585363808968,51513487353,11046669345,249721297]
    | 5 => ![1909629010959,110083855006,21087697273,462457575]
    | 7 => vx9
    | 9 => vx9
    | 10 => vx9
    | 12 => ![1608657345969,110083855006,22247152868,462457575]
    | 13 => vx9
    | 15 => ![2408055373210,110083864693,21087697273,462457575]
    | 16 => ![2900473822989,153485012636,49646663129,392568034]
    | 17 => ![1800332005209,110083855006,21087697273,462457575]
    | 18 => vx9
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt2,rt6,rt0,rt2,rt330,rt1,rt279,rt2,rt7,rt533,rt6,rt2,rt6,rt534,rt1,(180993637,1442160),rt535,rt2,rt536,rt243,rt244,(151497728,1745934),rt177,rt178] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt186,rt186,rt186,rt131,rt131,rt131,rt186,rt131,rt131,rt131,rt186,rt131,rt2,rt604,rt604,rt177,rt178],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt7,rt7,rt0,rt7,rt225,rt7,rt173,rt0,rt7,rt318,rt0,rt0,rt2,rt1,rt0,rt6,rt407,rt1,rt319,rt138,rt139,rt605,rt73,rt74] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt38,rt38,rt38,rt11,rt38,rt38,rt38,rt11,rt38,rt0,rt374,rt374,rt73,rt74],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt37,rt2,rt1,rt0,rt0,rt225,rt579,rt173,rt2,(272941939,912638),rt318,rt2,rt0,rt2,rt406,rt1,rt2,rt2,rt0,rt319,rt138,rt139,rt605,rt73,rt74] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt38,rt38,rt38,rt11,rt38,rt38,rt38,rt11,rt38,rt351,rt374,rt374,rt73,rt74],
quote90 12055 110083071808 4253300247 193465038 1338867 0 0 [rt1,rt2,rt0,rt0,rt0,rt40,rt2,rt27,rt2,rt1,rt110,rt0,rt0,rt0,rt1,rt2,rt258,rt0,rt7,rt92,rt537,rt538,rt251,rt362,rt363] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt187,rt187,rt187,rt13,rt13,rt13,rt187,rt13,rt13,rt13,rt187,rt13,rt1,rt35,rt35,rt362,rt363],
quote90 12055 110083071808 4538875574 193465038 1338867 0 0 [rt1,rt2,rt0,rt2,rt1,rt40,rt0,rt27,rt1,rt0,rt110,rt0,rt0,rt2,rt0,rt0,rt258,rt0,rt7,rt92,rt132,rt133,rt251,rt35,rt63] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt13,rt13,rt13,rt4,rt13,rt13,rt13,rt4,rt13,rt479,rt35,rt35,rt35,rt63],
quote90 12055 110083071808 4211704398 193465038 1338867 0 0 [rt1,rt2,rt6,rt0,rt0,rt40,rt0,rt27,rt6,(303247124,806154),rt6,rt0,rt1,rt2,rt292,rt2,rt258,rt357,rt1,rt92,rt132,rt133,rt251,rt35,rt63] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt13,rt13,rt13,rt4,rt13,rt13,rt13,rt4,rt13,rt0,rt35,rt35,rt35,rt63],
quote90 12055 110083071808 4684784010 170456489 1529432 0 0 [rt0,rt1,rt2,rt1,rt0,rt0,rt2,rt27,rt0,rt1,rt110,rt0,rt0,rt1,rt1,rt1,rt258,rt357,rt0,rt92,rt132,rt133,rt251,rt35,rt63] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt13,rt13,rt13,rt4,rt13,rt13,rt13,rt4,rt13,rt0,rt35,rt35,rt35,rt63],
quote90 12055 110083071808 4015984393 204102246 1253870 0 0 [rt0,rt1,rt2,rt0,rt1,rt546,rt2,rt280,rt2,rt7,(142067350,1871377),rt0,rt2,rt6,(248617882,1002487),rt0,(201776824,1270026),rt2,rt1,rt539,rt132,rt133,(154745836,1708842),rt35,rt63] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt134,rt134,rt134,rt4,rt134,rt134,rt134,rt4,rt134,rt0,rt606,rt606,rt35,rt63],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt1,rt0,rt0,rt2,rt0,rt40,rt0,rt27,rt6,rt15,rt110,rt6,rt0,rt15,rt6,rt2,rt0,rt357,rt0,rt92,rt132,rt133,rt251,rt35,rt63] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt13,rt13,rt13,rt4,rt13,rt13,rt13,rt4,rt13,rt2,rt35,rt35,rt35,rt63],
quote90 12055 110083071808 3896037913 193465038 1338867 0 0 [rt0,rt0,rt1,rt0,rt0,rt40,rt1,rt27,rt0,rt7,rt110,rt2,rt1,rt2,rt1,rt2,rt2,rt2,rt2,rt92,rt540,rt541,rt251,rt364,rt365] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt188,rt188,rt188,rt13,rt13,rt13,rt188,rt13,rt13,rt13,rt188,rt13,rt0,rt35,rt35,rt364,rt365],
quote90 0 153484231393 0 250671290 990891 0 0 [rt1,rt2,rt6,rt1,rt0,rt7,rt2,rt7,rt2,rt1,rt2,rt0,rt0,rt2,rt2,rt1,rt0,rt1,rt0,rt572,rt542,rt543,(185775859,1402551),rt607,rt608] [rt78,rt78,rt78,rt78,rt78,rt78,rt78,rt78,rt6,rt0,rt78,rt135,rt135,rt135,rt0,rt135,rt135,rt135,rt78,rt135,rt1,rt609,rt609,rt607,rt608],
quote90 12055 110083071808 4472529381 193465038 1338867 0 0 [rt0,rt0,rt0,rt2,rt0,rt40,rt2,rt27,rt0,rt1,rt110,rt2,rt0,rt0,rt292,rt0,rt0,rt6,rt0,rt92,rt544,rt545,rt251,rt366,rt367] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt189,rt189,rt189,rt13,rt13,rt13,rt189,rt13,rt13,rt13,rt189,rt13,rt2,rt35,rt35,rt366,rt367],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt1,rt1,rt15,rt1,rt7,rt1,rt1,rt27,rt2,rt7,rt110,rt6,rt0,rt0,rt1,rt1,rt6,rt6,rt0,rt92,rt132,rt133,rt251,rt35,rt63] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt13,rt13,rt13,rt4,rt13,rt13,rt13,rt4,rt13,rt479,rt35,rt35,rt35,rt63],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt6,rt6,rt6,rt24,rt0,rt40,rt0,rt27,rt1,rt2,rt6,rt0,rt47,rt1,rt0,rt0,rt2,rt6,rt0,rt92,rt132,rt133,rt2,rt35,rt63] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt13,rt13,rt13,rt4,rt13,rt13,rt13,rt4,rt13,rt0,rt35,rt35,rt35,rt63]]
private theorem success : checkAll pk2_29_29_25_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_25_0 lg mn ≤ 92396977511893316 := by decide +kernel
theorem cert : Cert pk2_29_29_25_0 vx1 92396977511893316 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_25_0 92396977511893316 ≤ 95230952202960159 := by decide +kernel
end pk2_29_29_25_0_v

namespace pk2_29_29_28_0_v
private def lg : Ledger := ⟨vx1,vx36,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx46,
vx75,
vx0,
vx48,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3168467879911,461199682675,66959851829,367479284],
![16907999857001,270653930373,47287231087,0],
vx0,
![15021219562310,583091733605,2162851238,0],
vx38] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx16
  | some i => match i.val with
    | 1 => ![635935335965,51513246026,12004901714,249721207]
    | 3 => vx28
    | 4 => vx28
    | 5 => ![1323144806247,96917869424,19167021099,511241399]
    | 7 => vx16
    | 9 => vx16
    | 10 => vx16
    | 12 => vx16
    | 13 => vx16
    | 15 => ![1836142588247,96917872789,19222675375,511240894]
    | 16 => ![2223130164500,152700245494,41068157449,409807279]
    | 17 => ![1351720515247,96917869424,19167021099,511241399]
    | 18 => vx16
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt2,rt2,rt0,rt1,rt281,rt1,rt282,rt2,rt0,rt510,rt1,rt511,rt0,(172050613,1516229),rt1,rt512,rt513,rt0,rt514,rt243,rt244,(151208031,1749242),rt177,rt178] [rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt184,rt184,rt184,rt124,rt124,rt124,rt184,rt124,rt124,rt124,rt184,rt124,rt0,rt610,rt610,rt177,rt178],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt1,rt7,rt0,rt0,rt175,rt254,rt176,rt0,rt2,rt313,rt0,rt314,rt2,rt6,rt1,rt315,rt316,(179632213,1453435),rt317,rt138,rt139,rt611,rt73,rt74] [rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt76,rt76,rt76,rt49,rt49,rt49,rt76,rt49,rt49,rt49,rt76,rt49,rt2,rt375,rt375,rt73,rt74],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt0,rt6,rt7,rt2,rt175,rt0,rt176,rt0,rt6,rt313,rt0,rt314,rt6,rt403,rt0,rt315,rt316,rt0,rt317,rt138,rt139,rt611,rt73,rt74] [rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt76,rt76,rt76,rt49,rt49,rt49,rt76,rt49,rt49,rt49,rt76,rt49,rt6,rt375,rt375,rt73,rt74],
quote90 12055 96917085979 4845071315 175844159 1484809 0 0 [rt1,rt1,rt6,rt1,rt1,rt216,rt2,rt28,rt1,rt0,rt90,rt0,rt329,rt0,rt0,rt1,rt146,rt2,rt0,rt91,rt515,rt516,rt237,rt368,rt369] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt77,rt77,rt77,rt12,rt12,rt12,rt77,rt12,rt12,rt12,rt77,rt12,(198530194,1296915),rt34,rt34,rt368,rt369],
quote90 12055 96917085979 5097892054 145563658 1818727 0 0 [rt7,rt0,rt1,rt1,rt7,rt42,rt1,rt28,rt1,rt0,rt90,rt2,rt180,rt1,rt356,rt6,rt146,rt147,rt0,rt91,rt125,rt126,rt237,rt34,rt64] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt17,rt17,rt12,rt12,rt12,rt17,rt12,rt12,rt12,rt17,rt12,rt0,rt34,rt34,rt34,rt64],
quote90 12055 96917085979 4808246378 145563658 1818727 0 0 [rt2,rt0,rt2,rt0,rt0,rt42,rt1,rt28,rt0,rt0,rt90,rt2,rt180,rt0,rt2,rt2,rt146,rt147,rt6,rt91,rt125,rt126,rt237,rt34,rt64] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt17,rt17,rt12,rt12,rt12,rt17,rt12,rt12,rt12,rt17,rt12,rt0,rt34,rt34,rt34,rt64],
quote90 12055 96917085979 5227065254 145563658 1818727 0 0 [rt0,rt0,rt2,rt0,rt2,rt0,rt2,rt28,rt0,rt0,rt90,rt2,rt180,rt6,rt0,rt1,rt2,rt147,rt0,rt91,rt125,rt126,rt237,rt34,rt64] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt17,rt17,rt12,rt12,rt12,rt17,rt12,rt12,rt12,rt17,rt12,rt0,rt34,rt34,rt34,rt64],
quote90 12055 96917085979 4634974838 145563658 1818727 0 0 [rt2,rt1,rt6,rt2,rt1,rt42,rt1,rt28,rt1,rt0,rt90,rt2,rt180,rt2,rt2,rt1,rt146,rt147,rt1,rt91,rt125,rt126,rt237,rt34,rt64] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt17,rt17,rt12,rt12,rt12,rt17,rt12,rt12,rt12,rt17,rt12,rt2,rt34,rt34,rt34,rt64],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt1,rt0,rt2,rt0,rt1,rt6,rt0,rt28,rt47,rt24,rt90,rt47,rt180,rt89,rt15,rt0,rt24,rt147,rt6,rt91,rt125,rt126,rt237,rt34,rt64] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt17,rt17,rt12,rt12,rt12,rt17,rt12,rt12,rt12,rt17,rt12,rt0,rt34,rt34,rt34,rt64],
quote90 12055 96917085979 4528785841 176354749 1480580 0 0 [rt2,rt1,rt1,rt1,rt0,rt300,rt1,rt283,rt0,rt6,rt517,rt1,rt565,rt1,rt2,rt0,rt566,rt1,rt2,rt518,rt519,rt520,(153291477,1725450),rt370,rt371] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt185,rt185,rt185,rt127,rt127,rt127,rt185,rt127,rt127,rt127,rt185,rt127,rt1,rt612,rt612,rt370,rt371],
quote90 0 152699463548 0 202924386 1260521 0 0 [rt0,rt1,rt1,rt7,rt0,rt37,rt0,rt1,rt1,rt0,rt2,rt0,rt7,rt1,rt0,rt0,rt0,rt0,rt0,rt521,rt522,rt523,(178031547,1466693),rt613,rt614] [rt148,rt148,rt148,rt148,rt148,rt148,rt148,rt1,rt2,rt0,(209788531,1221759),rt128,rt128,rt128,rt6,rt128,rt128,rt128,rt0,rt128,rt2,rt615,rt615,rt613,rt614],
quote90 12055 96917085979 5039155560 175844159 1484809 0 0 [rt2,rt1,rt0,rt6,rt0,rt216,rt2,rt28,rt0,rt0,rt90,rt0,rt329,rt1,rt2,rt1,rt146,(160423949,1644000),rt6,rt91,rt524,rt525,rt237,rt34,rt373] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt77,rt77,rt77,rt12,rt12,rt12,rt77,rt12,rt12,rt12,rt77,rt12,(199784291,1286528),rt34,rt34,rt34,rt373],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt0,rt1,rt6,rt0,rt1,rt42,rt1,rt28,rt0,rt0,rt90,rt2,rt180,rt1,rt6,rt1,rt146,rt147,rt2,rt91,rt125,rt126,rt237,rt34,rt64] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt17,rt17,rt12,rt12,rt12,rt17,rt12,rt12,rt12,rt17,rt12,rt6,rt34,rt34,rt34,rt64],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt0,rt24,rt2,rt6,rt0,rt42,rt2,rt28,rt1,rt0,rt90,rt2,rt6,rt0,rt0,rt0,rt2,rt147,rt1,rt91,rt125,rt126,rt237,rt34,rt64] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt17,rt17,rt12,rt12,rt12,rt17,rt12,rt12,rt12,rt17,rt12,rt0,rt34,rt34,rt34,rt64]]
private theorem success : checkAll pk2_29_29_28_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_28_0 lg mn ≤ 85421949163668291 := by decide +kernel
theorem cert : Cert pk2_29_29_28_0 vx1 85421949163668291 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_28_0 85421949163668291 ≤ 88320824728508534 := by decide +kernel
end pk2_29_29_28_0_v

namespace pk2_29_29_29_0_v
private def lg : Ledger := ⟨vx1,vx19,fun i => ([vx0,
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
vx48,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3168467879911,731853613047,60562048642,367479284],
![16907999857001,0,53685034274,0],
vx0,
![15021219562310,377368402134,2162851238,0],
![24615451164691,205723331472,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx16
  | some i => match i.val with
    | 1 => ![635935335964,51513246026,12004901714,249721207]
    | 3 => ![585363813149,51513487355,11046669243,249721356]
    | 4 => ![585363813149,51513487355,11046669243,249721356]
    | 5 => ![1323144806247,96917869424,19167021099,511241399]
    | 7 => vx77
    | 9 => vx16
    | 10 => vx16
    | 12 => vx77
    | 13 => vx16
    | 15 => ![1836142588247,96917869424,19222675375,511240894]
    | 16 => ![2223130164500,152700245494,41068157449,409807279]
    | 17 => ![1351720515247,96917869424,19167021099,511241399]
    | 18 => vx77
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt1,rt0,rt0,rt0,rt281,rt0,rt282,rt0,rt1,rt510,rt0,rt511,rt2,rt2,rt1,rt512,rt513,rt2,rt514,rt243,rt244,(151208031,1749242),rt177,rt178] [rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt184,rt184,rt184,rt124,rt124,rt124,rt184,rt124,rt124,rt124,rt184,rt124,rt0,rt610,rt610,rt177,rt178],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt7,rt1,rt0,rt7,rt175,rt1,rt176,rt1,rt1,rt313,rt1,rt314,rt0,rt403,rt0,rt315,rt316,rt0,rt317,rt138,rt139,rt611,rt73,rt74] [rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt76,rt76,rt76,rt49,rt49,rt49,rt76,rt49,rt49,rt49,rt76,rt49,rt2,rt375,rt375,rt73,rt74],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt1,rt2,rt1,rt1,rt175,rt254,rt176,rt0,rt2,rt313,rt2,rt314,rt2,rt403,rt7,rt315,rt316,(179632213,1453435),rt317,rt138,rt139,rt611,rt73,rt74] [rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt76,rt76,rt76,rt49,rt49,rt49,rt76,rt49,rt49,rt49,rt76,rt49,rt2,rt375,rt375,rt73,rt74],
quote90 12055 96917085979 4845071315 175844159 1484809 0 0 [rt2,rt0,rt2,rt2,rt1,rt1,rt0,rt28,rt1,rt0,rt90,rt1,rt329,rt1,rt6,rt2,rt146,rt2,rt6,rt91,rt515,rt516,rt237,rt368,rt369] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt77,rt77,rt77,rt12,rt12,rt12,rt77,rt12,rt12,rt12,rt77,rt12,rt0,rt34,rt34,rt368,rt369],
quote90 12055 96917085979 5097892054 145563658 1818727 0 0 [rt1,rt2,rt2,rt2,rt0,rt0,rt2,rt28,rt2,rt0,rt90,rt0,rt180,rt6,rt356,rt2,rt146,rt147,rt1,rt91,rt125,rt126,rt237,rt34,rt64] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt17,rt17,rt12,rt12,rt12,rt17,rt12,rt12,rt12,rt17,rt12,rt404,rt34,rt34,rt34,rt64],
quote90 12055 96917085979 4808246378 145563658 1818727 0 0 [rt0,rt0,rt2,rt1,rt2,rt42,rt1,rt28,rt1,rt1,rt90,rt1,rt180,rt1,rt356,rt6,rt2,rt147,rt1,rt91,rt125,rt126,rt237,rt34,rt64] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt17,rt17,rt12,rt12,rt12,rt17,rt12,rt12,rt12,rt17,rt12,rt0,rt34,rt34,rt34,rt64],
quote90 12055 96917085979 5227065254 145563658 1818727 0 0 [rt0,rt1,rt1,rt2,rt0,rt0,rt1,rt28,rt0,rt2,rt90,rt0,rt180,rt0,rt0,rt1,rt146,rt147,rt0,rt91,rt125,rt126,rt237,rt34,rt64] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt17,rt17,rt12,rt12,rt12,rt17,rt12,rt12,rt12,rt17,rt12,rt0,rt34,rt34,rt34,rt64],
quote90 12055 96917085979 4634974838 145563658 1818727 0 0 [rt6,rt0,rt2,rt2,rt1,rt42,rt7,rt28,rt0,rt0,rt90,rt1,rt180,rt2,rt6,rt2,rt146,rt147,rt0,rt91,rt125,rt126,rt237,rt34,rt64] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt17,rt17,rt12,rt12,rt12,rt17,rt12,rt12,rt12,rt17,rt12,rt404,rt34,rt34,rt34,rt64],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt0,rt2,rt1,rt2,rt2,rt0,rt2,rt28,rt2,rt6,rt90,rt24,rt180,rt15,rt47,rt1,rt15,rt147,rt0,rt91,rt125,rt126,rt237,rt34,rt64] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt17,rt17,rt12,rt12,rt12,rt17,rt12,rt12,rt12,rt17,rt12,rt2,rt34,rt34,rt34,rt64],
quote90 12055 96917085979 4528785841 176354749 1480580 0 0 [rt6,rt2,rt6,rt1,rt0,rt300,rt2,rt283,rt0,rt1,rt517,rt1,rt565,rt1,rt2,rt0,rt566,rt2,rt1,rt518,rt519,rt520,(153291477,1725450),rt370,rt371] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt185,rt185,rt185,rt127,rt127,rt127,rt185,rt127,rt127,rt127,rt185,rt127,rt0,rt612,rt612,rt370,rt371],
quote90 0 152699463548 0 250671290 990891 0 0 [rt2,rt0,rt6,rt2,rt2,rt1,rt2,rt1,rt0,rt1,rt6,rt2,rt7,rt0,rt1,rt0,rt2,rt0,rt0,rt521,rt522,rt523,(178031547,1466693),rt613,rt614] [rt148,rt148,rt148,rt148,rt148,rt148,rt148,rt148,rt0,rt2,rt1,rt128,rt128,rt128,rt2,rt128,rt128,rt128,rt1,rt128,rt0,rt615,rt615,rt613,rt614],
quote90 12055 96917085979 5039155560 175844159 1484809 0 0 [rt2,rt0,rt0,rt0,rt0,rt216,rt0,rt28,rt2,rt0,rt90,rt0,rt0,rt1,rt0,rt1,rt6,(160423949,1644000),rt0,rt91,rt524,rt525,rt237,rt488,rt373] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt77,rt77,rt77,rt12,rt12,rt12,rt77,rt12,rt12,rt12,rt77,rt12,rt0,rt34,rt34,rt488,rt373],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt2,rt1,rt2,rt1,rt1,rt42,rt1,rt28,rt1,rt2,rt90,rt0,rt180,rt0,rt0,rt0,rt146,rt147,rt0,rt91,rt125,rt126,rt237,rt34,rt64] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt17,rt17,rt12,rt12,rt12,rt17,rt12,rt12,rt12,rt17,rt12,rt404,rt34,rt34,rt34,rt64],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt6,rt24,rt47,rt47,rt1,rt42,rt1,rt28,rt0,rt0,rt90,rt0,rt24,rt0,rt0,rt1,rt2,rt147,rt2,rt91,rt125,rt126,rt237,rt34,rt64] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt17,rt17,rt17,rt12,rt12,rt12,rt17,rt12,rt12,rt12,rt17,rt12,rt0,rt34,rt34,rt34,rt64]]
private theorem success : checkAll pk2_29_29_29_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_29_0 lg mn ≤ 83176963697272509 := by decide +kernel
theorem cert : Cert pk2_29_29_29_0 vx1 83176963697272509 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_29_0 83176963697272509 ≤ 86010938388339352 := by decide +kernel
end pk2_29_29_29_0_v

namespace pk2_29_29_4_0_v
private def lg : Ledger := ⟨vx1,vx19,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![49871256058,182884428300,817031554,10005798],
vx0,
vx0,
![228313193491,0,0,2443925372],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3042770181203,384543580174,53599204847,0],
![17256144161000,272151105213,69459212467,0],
vx32,
![0,598907644671,2162827084,0],
vx56] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1084449304248,96917869424,19167021096,511241705]
  | some i => match i.val with
    | 1 => ![635935335964,51513246026,12004901714,249721207]
    | 3 => ![585363808968,51513468655,11046669316,249721454]
    | 4 => ![585363808968,51513468655,11046669316,249721454]
    | 5 => vx67
    | 7 => vx2
    | 9 => vx2
    | 10 => vx2
    | 12 => vx2
    | 13 => vx2
    | 15 => vx68
    | 16 => ![2416754507247,147577679224,37664390474,408705695]
    | 17 => vx69
    | 18 => vx2
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt6,rt2,rt2,rt7,rt2,rt281,rt0,rt282,rt2,rt2,(92857236,2933670),rt2,rt0,rt2,rt6,rt1,(131884198,2024723),(145844052,1814504),rt2,(47894755,5811700),rt241,rt242,(159975513,1649121),rt213,rt214] [rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt256,rt256,rt256,rt210,rt210,rt210,rt256,rt210,rt210,rt210,rt256,rt210,rt284,rt471,rt471,rt213,rt214],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt7,rt7,rt1,rt7,rt175,rt254,rt176,rt1,rt0,rt472,rt0,rt2,rt2,rt526,rt0,rt473,rt474,rt0,rt475,rt136,rt137,rt476,rt102,rt103] [rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt152,rt152,rt152,rt99,rt99,rt99,rt152,rt99,rt99,rt99,rt152,rt99,rt142,rt291,rt291,rt102,rt103],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt0,rt6,rt2,rt1,rt175,rt254,rt176,rt0,rt6,rt472,rt0,(164207483,1600793),rt1,rt526,rt0,rt473,rt474,rt0,rt475,rt136,rt137,rt476,rt102,rt103] [rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt152,rt152,rt152,rt99,rt99,rt99,rt152,rt99,rt99,rt99,rt152,rt99,rt142,rt291,rt291,rt102,rt103],
quote90 12055 96917085979 4845071315 175844159 1484809 0 0 [rt2,rt1,rt0,rt0,rt1,rt216,rt2,rt28,rt0,rt1,rt171,rt0,rt266,rt0,rt0,rt2,rt195,(185639812,1403678),rt0,rt172,rt527,rt528,rt181,rt335,rt336] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt25,rt25,rt25,rt100,rt100,rt100,rt25,rt100,rt100,rt100,rt25,rt100,rt567,rt31,rt31,rt335,rt336],
quote90 12055 96917085979 5097892054 145563658 1818727 0 0 [rt0,rt0,rt0,rt0,rt0,rt42,rt0,rt28,rt1,rt1,rt171,rt2,rt266,rt2,rt0,rt6,rt195,rt267,rt0,rt172,rt129,rt130,rt181,rt31,rt58] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt25,rt25,rt25,rt21,rt21,rt21,rt25,rt21,rt21,rt21,rt25,rt21,rt140,rt31,rt31,rt31,rt58],
quote90 12055 96917085979 4808246378 145563658 1818727 0 0 [rt1,rt0,rt2,rt2,rt1,rt42,rt0,rt28,rt2,rt2,rt171,rt0,rt0,rt0,rt549,rt0,rt195,rt267,rt2,rt172,rt129,rt130,rt181,rt31,rt58] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt25,rt25,rt25,rt21,rt21,rt21,rt25,rt21,rt21,rt21,rt25,rt21,rt140,rt31,rt31,rt31,rt58],
quote90 12055 96917085979 5227065254 145563658 1818727 0 0 [rt2,rt1,rt2,rt0,rt0,rt42,rt1,rt28,rt0,rt1,rt171,rt0,rt266,rt2,rt0,rt0,rt195,rt2,rt0,rt172,rt129,rt130,rt181,rt31,rt58] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt25,rt25,rt25,rt21,rt21,rt21,rt25,rt21,rt21,rt21,rt25,rt21,rt140,rt31,rt31,rt31,rt58],
quote90 12055 96917085979 4634974838 145563658 1818727 0 0 [rt6,rt1,rt0,rt1,rt0,rt42,rt554,rt28,rt0,rt0,rt171,rt6,rt0,rt0,rt2,rt1,rt195,rt267,rt0,rt172,rt129,rt130,rt181,rt31,rt58] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt25,rt25,rt25,rt21,rt21,rt21,rt25,rt21,rt21,rt21,rt25,rt21,rt140,rt31,rt31,rt31,rt58],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt2,rt0,rt0,rt1,rt6,rt0,rt7,rt28,rt6,rt2,rt171,rt6,rt0,rt15,rt15,rt0,rt6,rt267,rt2,rt172,rt129,rt130,rt181,rt31,rt58] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt25,(99062331,2743399),rt25,rt21,rt21,rt21,rt89,rt21,rt21,rt21,rt24,rt21,rt140,rt31,rt31,rt31,rt58],
quote90 12055 96917085979 4528785841 170456489 1529432 0 0 [rt0,rt1,rt2,rt1,rt0,rt300,rt1,rt283,rt1,rt0,(102243371,2651187),rt1,rt6,rt1,(178925919,1459285),rt6,(145215231,1823974),rt0,(198412884,1297887),(52736024,5266007),rt529,rt530,(162058958,1625329),rt337,rt338] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt257,rt257,rt257,rt211,rt211,rt211,rt257,rt211,rt211,rt211,rt257,rt211,rt568,rt477,rt477,rt337,rt338],
quote90 0 147576894228 0 250671290 990891 0 0 [rt0,rt0,rt24,rt2,rt2,rt7,rt0,rt7,rt1,rt2,rt0,rt2,rt0,rt0,rt0,rt0,rt1,rt2,rt0,(101266853,2679494),(59151637,4681943),(92717149,2938521),(182944253,1426004),rt569,rt570] [rt196,rt0,rt196,rt196,rt196,rt196,rt196,rt196,(202533742,1263757),rt0,rt2,rt268,rt268,rt268,(202533742,1263757),rt268,rt268,rt268,rt2,rt268,rt2,rt571,rt571,rt569,rt570],
quote90 12055 96917085979 5039155560 175844159 1484809 0 0 [rt2,rt0,rt1,rt0,rt2,rt216,rt1,rt28,rt2,rt1,rt171,rt0,rt266,rt0,rt549,rt2,rt195,rt2,rt0,rt172,rt531,rt532,rt181,rt339,rt340] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt25,rt25,rt25,rt100,rt100,rt100,rt25,rt100,rt100,rt100,rt25,rt100,rt2,rt31,rt31,rt339,rt340],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt6,rt0,rt0,rt0,rt0,rt42,rt554,rt28,rt2,rt6,rt171,rt1,rt266,rt0,rt0,rt0,rt195,rt267,rt405,rt172,rt129,rt130,rt181,rt31,rt58] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt25,rt25,rt25,rt21,rt21,rt21,rt25,rt21,rt21,rt21,rt25,rt21,rt140,rt31,rt31,rt31,rt58],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt47,rt6,rt6,rt2,rt0,rt42,rt0,rt28,rt2,rt1,rt171,rt1,rt2,rt2,rt0,rt0,rt195,rt267,rt0,rt172,rt129,rt130,rt2,rt31,rt58] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt25,rt25,rt25,rt21,rt21,rt21,rt25,rt21,rt21,rt21,rt25,rt21,rt140,rt31,rt31,rt31,rt58]]
private theorem success : checkAll pk2_29_29_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_4_0 lg mn ≤ 87503151394068514 := by decide +kernel
theorem cert : Cert pk2_29_29_4_0 vx1 87503151394068514 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_4_0 87503151394068514 ≤ 90402026958908757 := by decide +kernel
end pk2_29_29_4_0_v

namespace pk2_29_29_5_0_v
private def lg : Ledger := ⟨vx1,vx19,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![278184449548,2850437826,817031554,10005798],
vx0,
![0,180033990474,0,0],
![0,0,0,2443925372],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3042770181203,384543580174,53599204847,0],
![17256144161001,272151105213,69459212467,0],
vx32,
![0,371259946359,2162827084,0],
vx58] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx2
  | some i => match i.val with
    | 1 => ![635935335964,51513249656,12004901714,249721207]
    | 3 => ![585363808968,51513481146,11046669316,249721454]
    | 4 => ![585363808968,51513481146,11046669316,249721454]
    | 5 => vx67
    | 7 => vx2
    | 9 => vx2
    | 10 => vx2
    | 12 => vx2
    | 13 => vx2
    | 15 => vx68
    | 16 => ![2412532208248,147806197704,37738612896,409008150]
    | 17 => vx69
    | 18 => vx2
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt0,rt2,rt0,rt0,rt281,rt0,rt282,rt1,rt0,(92857236,2933670),rt0,rt0,rt1,rt6,rt0,(131884198,2024723),(145844052,1814504),rt2,(47894755,5811700),rt241,rt242,(159975513,1649121),rt213,rt214] [rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt256,rt256,rt256,rt210,rt210,rt210,rt256,rt210,rt210,rt210,rt256,rt210,rt284,rt471,rt471,rt213,rt214],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,(298631954,822370),rt1,rt0,(252688579,983803),rt175,rt254,rt176,rt1,(195929409,1318456),rt472,rt1,(164207483,1600793),rt2,rt526,rt0,rt473,rt474,(170710758,1527326),rt475,rt136,rt137,rt476,rt102,rt103] [rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt152,rt152,rt152,rt99,rt99,rt99,rt152,rt99,rt99,rt99,rt152,rt99,rt142,rt291,rt291,rt102,rt103],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt1,rt0,rt0,rt2,rt175,rt1,rt176,rt0,(195929409,1318456),rt472,rt0,(164207483,1600793),rt0,rt2,rt0,rt473,rt474,rt0,rt475,rt136,rt137,rt476,rt102,rt103] [rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt152,rt152,rt152,rt99,rt99,rt99,rt152,rt99,rt99,rt99,rt152,rt99,rt142,rt291,rt291,rt102,rt103],
quote90 12055 96917085979 4845071315 175844159 1484809 0 0 [rt0,rt2,rt1,rt6,rt0,rt216,rt1,rt28,rt2,rt6,rt171,rt1,rt266,rt1,rt549,rt1,rt195,rt0,rt2,rt172,rt527,rt528,rt181,rt335,rt336] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt25,rt25,rt25,rt100,rt100,rt100,rt25,rt100,rt100,rt100,rt25,rt100,rt567,rt31,rt31,rt335,rt336],
quote90 12055 96917085979 5097892054 145563658 1818727 0 0 [rt0,rt1,rt2,rt0,rt1,rt42,rt2,rt28,rt1,rt0,rt171,rt0,rt266,rt0,rt0,rt0,rt195,rt2,rt0,rt172,rt129,rt130,rt181,rt31,rt58] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt25,rt25,rt25,rt21,rt21,rt21,rt25,rt21,rt21,rt21,rt25,rt21,rt140,rt31,rt31,rt31,rt58],
quote90 12055 96917085979 4808246378 145563658 1818727 0 0 [rt1,rt0,rt0,rt1,rt6,rt42,rt0,rt28,rt1,rt1,rt171,rt0,rt266,rt2,rt549,rt2,rt195,rt267,rt2,rt172,rt129,rt130,rt181,rt31,rt58] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt25,rt25,rt25,rt21,rt21,rt21,rt25,rt21,rt21,rt21,rt25,rt21,rt140,rt31,rt31,rt31,rt58],
quote90 12055 96917085979 5227065254 145563658 1818727 0 0 [rt0,rt1,rt6,rt0,rt2,rt42,rt1,rt28,rt2,rt0,rt171,rt0,rt266,rt0,rt0,rt2,rt195,rt6,rt405,rt172,rt129,rt130,rt181,rt31,rt58] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt25,rt25,rt25,rt21,rt21,rt21,rt25,rt21,rt21,rt21,rt25,rt21,rt140,rt31,rt31,rt31,rt58],
quote90 12055 96917085979 4634974838 145563658 1818727 0 0 [rt6,rt0,rt2,rt0,rt0,rt42,rt7,rt28,rt6,rt0,rt171,rt0,rt266,rt2,rt2,rt2,rt195,rt267,rt15,rt172,rt129,rt130,rt181,rt31,rt58] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt25,rt25,rt25,rt21,rt21,rt21,rt25,rt21,rt21,rt21,rt25,rt21,rt140,rt31,rt31,rt31,rt58],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt0,rt0,rt6,rt0,rt0,rt6,rt1,rt28,rt47,rt6,rt171,rt24,rt0,rt47,rt2,rt0,rt6,rt267,rt405,rt172,rt129,rt130,rt181,rt31,rt58] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt25,rt25,rt25,rt21,rt21,rt21,rt25,rt21,rt21,rt21,rt24,rt21,rt140,rt31,rt31,rt31,rt58],
quote90 12055 96917085979 4528785841 176354749 1480580 0 0 [rt0,rt0,rt0,rt1,rt2,rt300,rt0,rt283,rt6,rt1,(102243371,2651187),rt0,(190854291,1360490),rt0,rt0,rt6,(145215231,1823974),rt6,rt2,(52736024,5266007),rt529,rt530,(162058958,1625329),rt337,rt338] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt257,rt257,rt257,rt211,rt211,rt211,rt257,rt211,rt211,rt211,rt257,rt211,rt568,rt477,rt477,rt337,rt338],
quote90 0 147805407489 0 250671290 990891 0 0 [rt1,rt7,rt6,rt1,rt1,rt7,rt2,rt1,rt2,rt2,(196712440,1311971),rt1,rt0,rt2,rt6,rt6,rt1,rt1,rt0,(101462176,2673832),(59108110,4685384),(92700124,2939111),(183028310,1425308),(117931674,2281222),(131052489,2037248)] [rt376,rt376,rt376,rt376,rt376,rt376,rt376,rt376,rt1,rt1,rt0,rt413,rt413,rt413,rt0,rt413,rt413,rt413,rt2,rt413,rt0,(128776068,2073009),(128776068,2073009),(117931674,2281222),(131052489,2037248)],
quote90 12055 96917085979 5039155560 175844159 1484809 0 0 [rt2,rt6,rt1,rt1,rt1,rt216,rt1,rt28,rt0,rt0,rt171,rt2,rt0,rt0,rt549,rt2,rt195,rt2,rt2,rt172,rt531,rt532,rt181,rt339,rt340] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt25,rt25,rt25,rt100,rt100,rt100,rt25,rt100,rt100,rt100,rt25,rt100,(153736758,1720365),rt31,rt31,rt339,rt340],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt0,rt2,rt0,rt1,rt7,rt42,rt7,rt28,rt0,rt6,rt171,rt0,rt0,rt0,rt0,rt1,rt195,rt6,rt2,rt172,rt129,rt130,rt181,rt31,rt58] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt25,rt25,rt25,rt21,rt21,rt21,rt25,rt21,rt21,rt21,rt25,rt21,rt140,rt31,rt31,rt31,rt58],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt47,rt47,rt15,rt89,rt6,rt42,rt0,rt28,rt6,rt0,rt171,rt2,rt6,rt2,rt0,rt1,rt195,rt267,rt405,rt172,rt129,rt130,rt181,rt31,rt58] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt25,rt25,rt25,rt21,rt21,rt21,rt25,rt21,rt21,rt21,rt25,rt21,rt140,rt31,rt31,rt31,rt58]]
private theorem success : checkAll pk2_29_29_5_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_5_0 lg mn ≤ 85258166918715127 := by decide +kernel
theorem cert : Cert pk2_29_29_5_0 vx1 85258166918715127 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_5_0 85258166918715127 ≤ 88092141609781970 := by decide +kernel
end pk2_29_29_5_0_v

namespace pk2_29_29_8_0_v
private def lg : Ledger := ⟨vx1,![819854348243,54481825271,7374171183,283150308],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx37,
vx70,
vx0,
vx71,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2724641329790,477503910081,61383455886,0],
![16907999857001,270653930373,55074548023,858470687],
![17072092740590,0,0,5754],
![0,596863669028,0,0],
![24192618601411,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1608657269209,110083855006,21087696749,462457846]
  | some i => match i.val with
    | 1 => ![635935335965,51513242147,12004901819,249721136]
    | 3 => ![585363808968,51513487353,11046669346,249721297]
    | 4 => ![585363810839,51513487353,11046669346,249721297]
    | 5 => ![1909628924210,110083855006,21087696757,462457846]
    | 7 => vx18
    | 9 => vx18
    | 10 => vx18
    | 12 => ![1608657269209,110083855006,22247153019,510011291]
    | 13 => vx18
    | 15 => ![2408055373210,110083864693,21087696757,462457846]
    | 16 => ![2900473757478,153485012636,49646663164,392568034]
    | 17 => ![1800332005209,110083855006,21087696757,462457846]
    | 18 => vx18
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt6,rt0,rt0,rt1,rt6,rt279,rt0,rt7,rt533,rt0,rt2,rt0,rt534,rt6,rt2,rt535,rt6,rt536,rt243,rt244,rt312,rt217,rt218] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt186,rt186,rt186,rt131,rt131,rt131,rt186,rt131,rt131,rt131,rt186,rt131,rt0,rt249,rt249,rt217,rt218],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt1,rt7,rt6,(283397501,875900),rt225,rt1,rt173,rt1,(272941939,912638),rt318,rt1,rt0,rt2,rt1,rt1,rt0,rt2,(237810783,1063515),rt319,rt138,rt139,rt219,rt105,rt106] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt38,rt38,rt38,rt11,rt38,rt38,rt38,rt11,rt38,rt0,rt144,rt144,rt105,rt106],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt2,rt0,rt1,rt0,rt1,rt7,rt173,rt0,rt1,rt318,rt0,rt1,rt0,rt1,rt2,(174049925,1499670),rt407,rt0,rt319,rt138,rt139,rt219,rt105,rt106] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt38,rt38,rt38,rt11,rt38,rt38,rt38,rt11,rt38,rt0,rt144,rt144,rt105,rt106],
quote90 12055 110083071808 4253300247 193465038 1338867 0 0 [rt2,rt2,rt6,rt2,rt2,rt40,rt7,rt27,rt1,rt0,rt110,rt2,rt2,rt0,rt2,rt1,rt258,rt1,rt7,rt92,rt537,rt538,rt182,rt56,rt478] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt187,rt187,rt187,rt13,rt13,rt13,rt187,rt13,rt13,rt13,rt187,rt13,rt1,rt71,rt71,rt56,rt478],
quote90 12055 110083071808 4538875574 193465038 1338867 0 0 [rt1,rt1,rt2,rt2,rt6,rt1,rt2,rt27,rt2,rt0,rt110,rt0,rt0,rt0,rt1,rt2,rt258,rt0,rt0,rt92,rt132,rt133,rt182,rt56,rt101] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt13,rt13,rt13,rt4,rt13,rt13,rt13,rt4,rt13,rt2,rt71,rt71,rt56,rt101],
quote90 12055 110083071808 4211704398 193465038 1338867 0 0 [rt6,rt1,rt0,rt2,rt1,rt40,rt1,rt27,rt0,rt7,rt110,rt2,rt0,rt1,rt1,rt0,rt0,rt357,rt2,rt92,rt132,rt133,rt182,rt56,rt101] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt13,rt13,rt13,rt4,rt13,rt13,rt13,rt4,rt13,rt0,rt71,rt71,rt56,rt101],
quote90 12055 110083071808 4684784010 193465038 1338867 0 0 [rt0,rt2,rt1,rt2,rt0,rt40,rt7,rt27,rt1,rt7,rt110,rt1,rt0,rt0,rt0,rt1,rt2,rt357,rt0,rt92,rt132,rt133,rt182,rt56,rt101] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt13,rt13,rt13,rt4,rt13,rt13,rt13,rt4,rt13,rt0,rt71,rt71,rt56,rt101],
quote90 12055 110083071808 4015984393 202924386 1260521 0 0 [rt6,rt6,rt24,rt6,rt24,rt0,rt24,rt280,rt2,rt2,rt24,rt0,rt15,rt0,rt24,rt2,rt6,rt89,rt15,rt539,rt132,rt133,rt2,rt56,rt101] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt134,rt134,rt134,rt4,rt134,rt134,rt134,rt24,rt134,rt0,rt480,rt480,rt56,rt101],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt1,rt1,rt0,rt0,rt0,rt40,rt7,rt27,rt2,rt7,rt110,rt0,rt1,rt1,rt292,rt0,rt0,rt2,rt1,rt92,rt132,rt133,rt182,rt56,rt101] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt13,rt13,rt13,rt4,rt13,rt13,rt13,rt4,rt13,rt6,rt71,rt71,rt56,rt101],
quote90 12055 110083071808 3896037913 193465038 1338867 0 0 [rt6,rt0,rt1,rt0,rt1,rt40,rt1,rt27,rt0,rt1,rt110,rt2,rt2,rt1,rt1,rt1,rt0,rt1,rt2,rt92,rt540,rt541,rt182,rt56,rt481] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt188,rt188,rt188,rt13,rt13,rt13,rt188,rt13,rt13,rt13,rt188,rt13,rt0,rt71,rt71,rt56,rt481],
quote90 0 153484231393 0 327800896 719879 0 0 [rt2,rt0,rt2,rt1,rt0,rt7,rt1,rt7,rt1,rt0,rt0,rt1,rt0,rt0,rt2,rt2,rt1,rt0,rt0,rt572,rt542,rt543,(194453745,1330678),rt482,rt483] [rt78,rt78,rt78,rt78,rt78,rt78,rt78,rt78,rt2,rt0,rt6,rt135,rt135,rt135,rt78,rt135,rt135,rt135,rt0,rt135,rt573,rt484,rt484,rt482,rt483],
quote90 12055 110083071808 4472529381 193465038 1338867 0 0 [rt1,rt2,rt0,rt2,rt2,rt40,rt1,rt27,rt0,rt1,rt110,rt0,rt0,rt0,rt1,rt1,rt0,rt1,rt6,rt92,rt544,rt545,rt182,rt56,rt485] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt189,rt189,rt189,rt13,rt13,rt13,rt189,rt13,rt13,rt13,rt189,rt13,(198585676,1296456),rt71,rt71,rt56,rt485],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt2,rt6,rt0,rt0,rt7,rt40,rt7,rt27,rt0,rt7,rt110,rt2,rt0,rt1,rt292,rt1,rt0,rt357,rt1,rt92,rt132,rt133,rt182,rt56,rt101] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt13,rt13,rt13,rt4,rt13,rt13,rt13,rt4,rt13,rt2,rt71,rt71,rt56,rt101],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt15,rt15,rt47,rt6,rt0,rt1,rt1,rt27,rt0,rt0,rt6,rt0,rt6,rt7,rt2,rt0,rt2,rt0,rt0,rt92,rt132,rt133,rt182,rt56,rt101] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt13,rt13,rt13,rt4,rt13,rt13,rt13,rt4,rt13,rt6,rt71,rt71,rt56,rt101]]
private theorem success : checkAll pk2_29_29_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_8_0 lg mn ≤ 95575769684488369 := by decide +kernel
theorem cert : Cert pk2_29_29_8_0 vx1 95575769684488369 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_8_0 95575769684488369 ≤ 98474645249328612 := by decide +kernel
end pk2_29_29_8_0_v

namespace pk2_29_29_9_0_v
private def lg : Ledger := ⟨vx1,vx13,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx37,
vx0,
vx0,
![0,81408496397,0,1641829722],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2724641329790,748157840453,61383455886,858470687],
![16907999857001,0,55074548023,0],
![17072092740590,0,0,5754],
![0,596863669028,0,0],
![24192618601411,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1608657269209,110083855006,21087696749,462457846]
  | some i => match i.val with
    | 1 => ![635935335965,51513242147,12004901818,249721136]
    | 3 => ![585363808968,51513487354,11046669345,249721297]
    | 4 => vx76
    | 5 => ![1909628924210,110083855006,21087696757,462457846]
    | 7 => vx18
    | 9 => vx18
    | 10 => vx18
    | 12 => ![1608657269209,110083855006,22247153019,494398724]
    | 13 => vx18
    | 15 => ![2408055373210,110083864693,21087696757,462457846]
    | 16 => ![2900473757478,253387884295,49646663164,363294542]
    | 17 => ![1800332005209,110083855006,21087696757,462457846]
    | 18 => vx18
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt1,rt0,rt0,rt0,rt330,rt0,rt279,rt6,(283830942,874377),rt533,rt1,rt0,rt2,rt534,rt0,rt6,rt535,rt0,rt536,rt243,rt244,rt312,rt217,rt218] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt186,rt186,rt186,rt131,rt131,rt131,rt186,rt131,rt131,rt131,rt186,rt131,rt0,rt249,rt249,rt217,rt218],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt37,rt1,rt7,rt2,rt7,rt225,rt7,rt173,rt2,rt7,rt318,rt0,rt0,rt0,rt406,rt2,rt0,rt6,rt1,rt319,rt138,rt139,rt219,rt105,rt106] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt38,rt38,rt38,rt11,rt38,rt38,rt38,rt11,rt38,rt0,rt144,rt144,rt105,rt106],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt7,rt2,rt1,rt0,rt225,rt1,rt173,rt0,rt7,rt318,rt1,rt1,rt0,rt406,rt0,rt2,rt407,rt0,rt319,rt138,rt139,rt219,rt105,rt106] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt38,rt38,rt38,rt11,rt38,rt38,rt38,rt11,rt38,rt0,rt144,rt144,rt105,rt106],
quote90 12055 110083071808 4253300247 193465038 1338867 0 0 [rt1,rt1,rt0,rt0,rt2,rt0,rt2,rt27,rt0,rt0,rt110,rt1,rt2,rt0,rt0,rt2,rt258,rt2,rt7,rt92,rt537,rt538,rt182,rt56,rt478] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt187,rt187,rt187,rt13,rt13,rt13,rt187,rt13,rt13,rt13,rt187,rt13,rt1,rt71,rt71,rt56,rt478],
quote90 12055 110083071808 4538875574 193465038 1338867 0 0 [rt0,rt0,rt0,rt1,rt0,rt40,rt1,rt27,rt2,rt0,rt110,rt0,rt0,rt2,rt0,rt2,rt258,rt0,rt7,rt92,rt132,rt133,rt182,rt56,rt101] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt13,rt13,rt13,rt4,rt13,rt13,rt13,rt4,rt13,rt0,rt71,rt71,rt56,rt101],
quote90 12055 110083071808 4211704398 193465038 1338867 0 0 [rt0,rt0,rt1,rt2,rt6,rt40,rt0,rt27,rt0,(303247124,806154),rt110,rt0,rt0,rt2,rt0,rt2,rt2,rt0,rt0,rt92,rt132,rt133,rt182,rt56,rt101] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt13,rt13,rt13,rt4,rt13,rt13,rt13,rt4,rt13,rt0,rt71,rt71,rt56,rt101],
quote90 12055 110083071808 4684784010 193465038 1338867 0 0 [rt0,rt0,rt1,rt7,rt0,rt40,rt7,rt27,rt1,(303247124,806154),rt110,rt0,rt2,rt1,rt1,rt0,rt2,rt0,rt6,rt92,rt132,rt133,rt182,rt56,rt101] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt13,rt13,rt13,rt4,rt13,rt13,rt13,rt4,rt13,rt0,rt71,rt71,rt56,rt101],
quote90 12055 110083071808 4015984393 204102246 1253870 0 0 [rt47,rt2,rt6,rt6,rt24,rt2,rt89,rt280,rt6,rt24,rt15,rt1,rt6,rt0,rt2,rt1,rt2,rt6,rt6,rt539,rt132,rt133,rt2,rt56,rt101] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt24,rt4,rt4,rt134,rt134,rt134,rt4,rt134,rt134,rt134,rt4,rt134,rt2,rt480,rt480,rt56,rt101],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt0,rt2,rt0,rt2,rt1,rt40,rt1,rt27,rt0,rt7,rt110,rt2,rt0,rt2,rt292,rt0,rt2,rt0,rt0,rt92,rt132,rt133,rt182,rt56,rt101] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt13,rt13,rt13,rt4,rt13,rt13,rt13,rt4,rt13,rt2,rt71,rt71,rt56,rt101],
quote90 12055 110083071808 3896037913 193465038 1338867 0 0 [rt2,rt0,rt0,rt2,rt6,rt0,rt0,rt27,rt1,rt1,rt110,rt1,rt0,rt1,rt1,rt2,rt0,rt1,rt0,rt92,rt540,rt541,rt182,rt56,rt481] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt188,rt188,rt188,rt13,rt13,rt13,rt188,rt13,rt13,rt13,rt188,rt13,rt0,rt71,rt71,rt56,rt481],
quote90 0 253387103476 0 250671290 990891 0 0 [rt0,rt0,rt47,rt2,rt0,rt0,rt2,rt7,rt0,rt1,rt0,rt0,rt0,rt1,rt0,rt0,rt0,rt7,rt2,rt572,rt542,rt543,(194453745,1330678),rt482,rt483] [rt78,rt78,rt78,rt78,rt78,rt78,rt78,rt78,rt0,rt0,rt0,rt135,rt135,rt135,rt78,rt135,rt135,rt135,rt78,rt135,rt573,rt484,rt484,rt482,rt483],
quote90 12055 110083071808 4472529381 193465038 1338867 0 0 [rt2,rt1,rt2,rt1,rt2,rt40,rt7,rt27,rt2,rt7,rt110,rt0,rt1,rt1,rt1,rt6,rt0,rt1,rt1,rt92,rt544,rt545,rt182,rt56,rt485] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt189,rt189,rt189,rt13,rt13,rt13,rt189,rt13,rt13,rt13,rt189,rt13,rt2,rt71,rt71,rt56,rt485],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt0,rt0,rt1,rt2,rt7,rt40,(297009767,828070),rt27,rt0,rt1,rt110,rt0,rt2,rt6,rt1,rt1,rt2,rt2,rt6,rt92,rt132,rt133,rt182,rt56,rt101] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt13,rt13,rt13,rt4,rt13,rt13,rt13,rt4,rt13,rt0,rt71,rt71,rt56,rt101],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt6,rt2,rt15,rt2,rt2,rt1,rt2,rt27,rt1,rt15,rt6,rt0,rt24,rt2,rt292,rt2,rt0,rt0,rt6,rt92,rt132,rt133,rt182,rt56,rt101] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt13,rt13,rt13,rt4,rt13,rt13,rt13,rt4,rt13,rt2,rt71,rt71,rt56,rt101]]
private theorem success : checkAll pk2_29_29_9_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_9_0 lg mn ≤ 93130407833022575 := by decide +kernel
theorem cert : Cert pk2_29_29_9_0 vx1 93130407833022575 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_9_0 93130407833022575 ≤ 95964382524089418 := by decide +kernel
end pk2_29_29_9_0_v

namespace pk2_29_4_0_0_v
private def lg : Ledger := ⟨vx1,![819854348242,54481825271,7374171184,283150308],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx55,
vx0,
![0,183520060020,0,0],
![83136264637,0,0,2106201071],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2706014218878,345808149027,41011682842,260896122],
![17780971077000,272439444732,86177983360,0],
vx0,
![17700784218660,377166625382,1907004970,0],
![24830758742341,254366529794,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx10
  | some i => match i.val with
    | 1 => ![635935335965,51513242147,12004901533,249721136]
    | 3 => ![585363812680,51513496084,11046669257,249721268]
    | 4 => ![585363812680,51513496084,11046669257,249721268]
    | 5 => ![1909629010958,110083855006,21087697273,462457872]
    | 7 => vx10
    | 9 => vx10
    | 10 => vx10
    | 12 => ![1608657345968,110083856854,22247152868,462457872]
    | 13 => vx10
    | 15 => ![2408055373208,110083855006,21087697273,462457872]
    | 16 => ![3364310797010,231211170315,41492755323,352393383]
    | 17 => ![1800332005208,110083855006,21087697273,462457872]
    | 18 => vx10
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt1,rt1,rt2,rt1,rt330,rt0,rt279,rt2,(236873389,1068809),(106351307,2544527),rt2,(198522437,1296980),rt1,(186114806,1399744),rt0,rt2,rt0,rt1,(54854854,5058611),rt385,rt386,(167649450,1561487),rt302,rt246] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt252,rt252,rt252,rt198,rt198,rt198,rt252,rt198,rt198,rt198,rt252,rt198,rt388,rt616,rt616,rt302,rt246],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt37,rt1,rt7,rt0,rt7,rt225,rt7,rt173,rt0,rt428,rt429,rt0,(189396416,1372565),rt0,rt430,rt0,rt431,rt0,rt2,rt432,rt259,rt260,rt617,rt93,rt143] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt150,rt150,rt150,rt94,rt94,rt94,rt150,rt94,rt94,rt94,rt150,rt94,rt261,rt377,rt377,rt93,rt143],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt2,rt1,rt1,rt1,rt1,rt1,rt173,rt0,rt428,rt429,rt0,rt0,rt0,rt430,rt0,rt431,(191217511,1357482),rt2,rt432,rt259,rt260,rt617,rt93,rt143] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt150,rt150,rt150,rt94,rt94,rt94,rt150,rt94,rt94,rt94,rt150,rt94,rt261,rt377,rt377,rt93,rt143],
quote90 12055 110083071808 4253300247 193465038 1338867 0 0 [rt0,rt0,rt2,rt0,rt0,rt40,rt0,rt27,rt0,rt2,rt174,rt2,rt2,rt1,rt228,rt1,rt229,rt0,(223301790,1145449),rt166,(50505609,5505717),(91451673,2982352),rt238,rt618,rt619] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt23,rt23,rt23,rt54,rt54,rt54,rt23,rt54,rt54,rt54,rt23,rt54,(132938351,2008849),rt52,rt52,rt618,rt619],
quote90 12055 110083071808 4538875574 193465038 1338867 0 0 [rt1,rt0,rt2,rt0,rt6,rt40,rt1,rt27,rt0,rt2,rt174,rt0,rt0,rt0,rt0,rt0,rt229,rt6,rt0,rt166,rt199,rt200,rt238,rt52,rt162] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt23,rt23,rt23,rt19,rt19,rt19,rt23,rt19,rt19,rt19,rt23,rt19,rt201,rt52,rt52,rt52,rt162],
quote90 12055 110083071808 4211704398 193465038 1338867 0 0 [rt0,rt2,rt1,rt2,rt0,rt40,rt2,rt27,rt0,rt1,rt174,rt0,rt0,rt1,rt2,rt6,rt229,rt0,rt1,rt166,rt199,rt200,rt238,rt52,rt162] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt23,rt23,rt23,rt19,rt19,rt19,rt23,rt19,rt19,rt19,rt23,rt19,rt201,rt52,rt52,rt52,rt162],
quote90 12055 110083071808 4684784010 193465038 1338867 0 0 [rt2,rt1,rt2,rt6,rt0,rt40,rt2,rt27,rt6,rt0,rt174,rt2,rt0,rt6,rt228,rt2,rt6,rt2,rt2,rt166,rt199,rt200,rt238,rt52,rt162] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt23,rt23,rt23,rt19,rt19,rt19,rt23,rt19,rt19,rt19,rt23,rt19,rt201,rt52,rt52,rt52,rt162],
quote90 12055 110083071808 4015984393 204102246 1253870 0 0 [rt1,rt0,rt6,rt1,rt1,rt7,rt2,rt280,rt0,rt7,(120984367,2222610),rt6,rt1,rt0,(211722661,1210837),rt0,(171832877,1518032),rt0,rt2,(62402433,4430505),rt199,rt200,(170897559,1525779),rt52,rt162] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt286,rt286,rt286,rt19,rt19,rt19,rt286,rt19,rt19,rt19,rt286,rt19,rt201,rt620,rt620,rt52,rt162],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt0,rt1,rt0,rt0,rt1,rt1,rt0,rt27,rt89,rt47,rt174,rt47,rt0,rt15,rt15,rt2,rt89,rt2,rt1,rt166,rt199,rt200,rt238,rt52,rt162] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt15,rt23,rt4,rt19,rt19,rt19,rt23,rt19,rt19,rt19,rt23,rt19,rt201,rt52,rt52,rt52,rt162],
quote90 12055 110083071808 3896037913 193465038 1338867 0 0 [rt2,rt2,rt6,rt0,rt6,rt40,rt0,rt27,rt2,rt7,rt174,rt1,rt0,rt0,rt228,rt2,rt2,rt0,rt1,rt166,(55644026,4984274),(93461457,2912742),rt238,rt621,rt622] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt23,rt23,rt23,rt54,rt54,rt54,rt23,rt54,rt54,rt54,rt23,rt54,(146463437,1805177),rt52,rt52,rt621,rt622],
quote90 0 231210389496 0 202924386 1260521 0 0 [rt1,rt0,rt15,rt0,rt1,rt1,rt2,rt1,rt0,rt6,rt2,rt2,rt0,rt1,rt0,rt1,rt1,rt2,rt0,(113048756,2384839),(65502329,4212272),(97317326,2793984),(192693258,1345259),rt623,rt624] [rt240,rt240,rt240,rt1,rt1,rt240,rt1,rt240,rt0,rt1,rt1,rt202,rt202,rt202,rt2,rt202,rt202,rt202,rt1,rt202,(172411972,1513236),rt625,rt625,rt623,rt624],
quote90 12055 110083071808 4472529381 193465038 1338867 0 0 [rt0,rt6,rt0,rt2,rt0,rt40,rt2,rt27,rt6,rt1,rt174,rt0,rt0,rt0,rt228,rt6,rt229,rt1,rt1,rt166,(49378836,5635519),(91010960,2997616),rt238,rt626,rt627] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt23,rt23,rt23,rt54,rt54,rt54,rt23,rt54,rt54,rt54,rt23,rt54,(129972515,2053511),rt52,rt52,rt626,rt627],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt2,rt0,rt2,rt0,rt1,rt1,rt7,rt27,rt2,rt1,rt174,rt1,rt0,rt2,rt228,rt1,rt6,rt0,rt1,rt166,rt199,rt200,rt238,rt52,rt162] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt23,rt23,rt23,rt19,rt19,rt19,rt23,rt19,rt19,rt19,rt23,rt19,rt201,rt52,rt52,rt52,rt162],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt89,rt15,rt24,rt6,rt0,rt1,rt2,rt27,rt0,rt2,(114112786,2359469),rt0,rt2,rt2,rt0,rt2,rt229,rt2,rt2,rt166,rt199,rt200,rt238,rt52,rt162] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt23,rt23,rt23,rt19,rt19,rt19,rt23,rt19,rt19,rt19,rt23,rt19,rt201,rt52,rt52,rt52,rt162]]
private theorem success : checkAll pk2_29_4_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_4_0_0 lg mn ≤ 100994911968166904 := by decide +kernel
theorem cert : Cert pk2_29_4_0_0 vx1 100994911968166904 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_4_0_0 100994911968166904 ≤ 103990109381531531 := by decide +kernel
end pk2_29_4_0_0_v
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

namespace pk2_29_4_4_0_v
private def lg : Ledger := ⟨vx1,vx19,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx57,
![0,217795606768,0,0],
vx0,
![501366216900,0,0,2352167719],
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,0,65995632],
vx0,
vx0,
![2881166169661,326529839603,41812904525,0],
![17780971077000,272439444732,82163559980,0],
vx53,
![0,377166625382,7182942654,0],
![24830758742341,240594594371,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx6
  | some i => match i.val with
    | 1 => ![635935335964,51513251486,12004901834,249721207]
    | 3 => vx50
    | 4 => vx50
    | 5 => ![1323144806247,96917869424,19167021124,511242024]
    | 7 => vx6
    | 9 => vx6
    | 10 => vx6
    | 12 => vx6
    | 13 => vx6
    | 15 => ![1836142588247,96917869424,19222675278,511240894]
    | 16 => ![2543544507248,141062453368,35435513427,392568034]
    | 17 => ![1351720515247,96917869424,19167021124,511242024]
    | 18 => vx6
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt2,rt2,rt0,rt0,rt281,rt6,rt282,rt0,rt2,(95827144,2837182),rt1,rt0,rt6,(167697520,1560938),rt0,(136102328,1961203),rt0,rt0,(49426602,5629849),rt385,rt386,(161674436,1629720),rt302,rt246] [rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt253,rt253,rt253,rt203,rt203,rt203,rt253,rt203,rt203,rt203,rt253,rt203,rt388,rt628,rt628,rt302,rt246],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt7,rt1,rt2,(252688579,983803),rt175,rt1,rt176,rt2,(202544204,1263670),rt439,rt0,rt552,rt1,(159141875,1658641),rt0,rt502,rt0,rt2,rt440,rt259,rt260,rt629,rt93,rt143] [rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt151,rt151,rt151,rt96,rt96,rt96,rt151,rt96,rt96,rt96,rt151,rt96,rt261,rt378,rt378,rt93,rt143],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt0,rt2,rt0,rt2,rt175,rt1,rt176,rt0,rt2,rt439,rt0,rt552,rt1,rt2,rt1,rt502,rt0,rt2,rt440,rt259,rt260,rt629,rt93,rt143] [rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt151,rt151,rt151,rt96,rt96,rt96,rt151,rt96,rt96,rt96,rt151,rt96,rt261,rt378,rt378,rt93,rt143],
quote90 12055 96917085979 4845071315 175844159 1484809 0 0 [rt7,rt6,rt6,rt1,rt2,rt216,rt0,rt28,rt0,rt2,rt167,rt0,rt299,rt1,rt0,rt1,rt215,rt2,rt2,rt168,(49365802,5637067),(91005862,2997792),rt239,rt630,rt631] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt22,rt22,rt22,rt97,rt97,rt97,rt22,rt97,rt97,rt97,rt22,rt97,(129938209,2054028),rt15,rt15,rt630,rt631],
quote90 12055 96917085979 5097892054 145563658 1818727 0 0 [rt1,rt1,rt2,rt0,rt2,rt42,rt1,rt28,rt0,rt0,rt167,rt2,rt299,rt2,rt503,rt1,rt215,rt553,rt1,rt168,rt204,rt205,rt239,rt163,rt164] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt22,rt22,rt22,rt20,rt20,rt20,rt22,rt20,rt20,rt20,rt22,rt20,rt206,rt15,rt15,rt163,rt164],
quote90 12055 96917085979 4808246378 145563658 1818727 0 0 [rt2,rt1,rt1,rt1,rt2,rt42,rt0,rt28,rt0,rt2,rt167,rt0,rt299,rt2,rt0,rt1,rt215,rt0,rt2,rt168,rt204,rt205,rt239,rt163,rt164] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt22,rt22,rt22,rt20,rt20,rt20,rt22,rt20,rt20,rt20,rt22,rt20,rt206,rt15,rt15,rt163,rt164],
quote90 12055 96917085979 5227065254 145563658 1818727 0 0 [rt1,rt2,rt1,rt0,rt2,rt42,rt7,rt28,rt0,rt0,rt167,rt0,rt0,rt0,rt2,rt0,rt215,rt2,rt0,rt168,rt204,rt205,rt239,rt163,rt164] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt22,rt22,rt22,rt20,rt20,rt20,rt22,rt20,rt20,rt20,rt22,rt20,rt206,rt15,rt15,rt163,rt164],
quote90 12055 96917085979 4634974838 145563658 1818727 0 0 [rt0,rt0,rt1,rt2,rt2,rt42,rt0,rt28,rt6,rt0,rt167,rt0,rt0,rt0,rt0,rt0,rt2,rt2,rt0,rt168,rt204,rt205,rt239,rt163,rt164] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt22,rt22,rt22,rt20,rt20,rt20,rt22,rt20,rt20,rt20,rt22,rt20,rt206,rt15,rt15,rt163,rt164],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt2,rt2,rt0,rt0,rt0,rt0,rt1,rt28,rt47,rt6,rt167,rt15,rt0,rt24,rt15,rt0,rt24,rt6,rt2,rt168,rt204,rt205,rt239,rt163,rt164] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt22,rt22,rt5,rt20,rt20,rt20,rt22,rt20,rt20,rt20,rt22,rt20,rt206,rt15,rt15,rt163,rt164],
quote90 12055 96917085979 4528785841 176354749 1480580 0 0 [rt1,rt0,rt0,rt1,rt2,rt0,rt0,rt283,rt6,rt0,(105213279,2571661),rt2,(196398118,1314574),rt1,rt0,rt1,rt6,rt0,rt0,(54267871,5116066),(54654441,5078228),(93074402,2926148),(163757881,1605928),rt632,rt633] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt255,rt255,rt255,rt207,rt207,rt207,rt255,rt207,rt207,rt207,rt255,rt207,(143858700,1844401),rt634,rt634,rt632,rt633],
quote90 0 141061664559 0 202924386 1260521 0 0 [rt2,rt0,rt15,rt0,rt1,rt1,rt2,(242708944,1035855),rt6,rt2,rt2,rt0,rt2,rt0,rt1,rt1,rt2,rt2,rt6,(96933235,2805118),(61947245,4462550),(95926829,2834292),(182118966,1432839),rt635,rt636] [rt194,rt194,rt194,rt194,rt194,rt194,rt194,rt194,rt504,rt6,rt0,rt208,rt208,rt208,rt0,rt208,rt208,rt208,rt0,rt208,(163054456,1613960),rt637,rt637,rt635,rt636],
quote90 12055 96917085979 5039155560 175844159 1484809 0 0 [rt1,rt1,rt0,rt0,rt2,rt216,rt7,rt28,rt0,rt1,rt167,rt0,rt2,rt2,rt0,rt0,rt215,rt2,rt0,rt168,(49660399,5602094),(91121087,2993802),rt239,rt638,rt639] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt22,rt22,rt22,rt97,rt97,rt97,rt22,rt97,rt97,rt97,rt22,rt97,(130713632,2042351),rt15,rt15,rt638,rt639],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt2,rt2,rt0,rt1,rt7,rt42,rt1,rt28,rt0,rt0,rt167,rt7,rt299,rt0,rt0,rt0,rt2,rt2,rt6,rt168,rt204,rt205,rt239,rt163,rt164] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt22,rt22,rt22,rt20,rt20,rt20,rt22,rt20,rt20,rt20,rt22,rt20,rt206,rt15,rt15,rt163,rt164],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt6,rt24,rt24,rt6,rt2,rt42,rt0,rt28,rt0,rt2,rt167,rt0,rt6,rt0,rt503,rt0,rt215,rt553,rt2,rt168,rt204,rt205,rt239,rt163,rt164] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt22,rt22,rt22,rt20,rt20,rt20,rt22,rt20,rt20,rt20,rt22,rt20,rt206,rt15,rt15,rt163,rt164]]
private theorem success : checkAll pk2_29_4_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_4_4_0 lg mn ≤ 91250891672451293 := by decide +kernel
theorem cert : Cert pk2_29_4_4_0 vx1 91250891672451293 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_4_4_0 91250891672451293 ≤ 94246089085815920 := by decide +kernel
end pk2_29_4_4_0_v

namespace pk2_29_5_0_0_v
private def lg : Ledger := ⟨vx1,vx13,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx55,
vx0,
![83136264637,183520060020,0,0],
![0,0,0,2106201071],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2706014218878,618247593758,41011682842,0],
![17780971077000,0,86177983360,260896122],
vx53,
![0,631533155175,1907004970,0],
![24830758742341,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx10
  | some i => match i.val with
    | 1 => ![635935335964,51513242147,12004901533,249721136]
    | 3 => ![585363812679,51513383227,11046669257,249721268]
    | 4 => ![585363812679,51513383227,11046669257,249721268]
    | 5 => ![1909629010958,110083855006,21087697273,462457872]
    | 7 => vx10
    | 9 => vx10
    | 10 => vx10
    | 12 => ![1608657345968,110083856854,22247152868,462457872]
    | 13 => vx10
    | 15 => ![2408055373208,110083855006,21087697273,462457872]
    | 16 => ![3364310797010,164194775848,41492755323,352393383]
    | 17 => ![1800332005208,110083855006,21087697273,462457872]
    | 18 => vx10
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt6,rt0,rt0,rt2,rt2,rt1,rt0,rt279,rt2,(236873389,1068809),(106351307,2544527),rt2,rt2,rt1,(186114806,1399744),rt2,rt15,rt2,rt2,(54854854,5058611),rt385,rt386,(167649450,1561487),rt302,rt246] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt252,rt252,rt252,rt198,rt198,rt198,rt252,rt198,rt198,rt198,rt252,rt198,rt388,rt616,rt616,rt302,rt246],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt7,rt7,rt0,rt1,rt225,rt579,rt173,rt1,rt428,rt429,rt0,rt0,rt1,rt430,rt0,rt431,(191217511,1357482),rt0,rt432,rt259,rt260,rt617,rt93,rt143] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt150,rt150,rt150,rt94,rt94,rt94,rt150,rt94,rt94,rt94,rt150,rt94,rt261,rt377,rt377,rt93,rt143],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt2,rt6,rt0,rt2,rt225,rt7,rt173,rt0,rt428,rt429,rt6,rt0,rt0,rt430,rt0,rt431,(191217511,1357482),rt2,rt432,rt259,rt260,rt617,rt93,rt143] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt150,rt150,rt150,rt94,rt94,rt94,rt150,rt94,rt94,rt94,rt150,rt94,rt261,rt377,rt377,rt93,rt143],
quote90 12055 110083071808 4253300247 193465038 1338867 0 0 [rt1,rt0,rt1,rt0,rt6,rt0,rt1,rt27,rt1,rt6,rt174,rt0,rt0,rt0,rt6,rt0,rt229,rt2,rt1,rt166,(50505609,5505717),(91451673,2982352),rt238,rt618,rt619] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt23,rt23,rt23,rt54,rt54,rt54,rt23,rt54,rt54,rt54,rt23,rt54,(132938351,2008849),rt52,rt52,rt618,rt619],
quote90 12055 110083071808 4538875574 193465038 1338867 0 0 [rt0,rt0,rt0,rt1,rt0,rt40,rt2,rt27,rt0,rt2,rt174,rt0,rt2,rt1,rt228,rt0,rt229,rt1,rt1,rt166,rt199,rt200,rt238,rt52,rt162] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt23,rt23,rt23,rt19,rt19,rt19,rt23,rt19,rt19,rt19,rt23,rt19,rt201,rt52,rt52,rt52,rt162],
quote90 12055 110083071808 4211704398 193465038 1338867 0 0 [rt1,rt6,rt2,rt0,rt2,rt40,rt0,rt27,rt2,rt7,rt174,rt1,rt2,rt1,rt0,rt0,rt229,rt0,rt1,rt166,rt199,rt200,rt238,rt52,rt162] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt23,rt23,rt23,rt19,rt19,rt19,rt23,rt19,rt19,rt19,rt23,rt19,rt201,rt52,rt52,rt52,rt162],
quote90 12055 110083071808 4684784010 193465038 1338867 0 0 [rt0,rt1,rt2,rt2,rt1,rt40,rt0,rt27,rt0,rt1,rt174,rt0,rt1,rt0,rt228,rt1,rt2,(216860360,1181824),rt0,rt166,rt199,rt200,rt238,rt52,rt162] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt23,rt23,rt23,rt19,rt19,rt19,rt23,rt19,rt19,rt19,rt23,rt19,rt201,rt52,rt52,rt52,rt162],
quote90 12055 110083071808 4015984393 204102246 1253870 0 0 [rt0,rt0,rt0,rt2,rt0,rt546,rt6,rt280,rt2,rt1,(120984367,2222610),rt6,rt0,rt1,rt1,rt2,rt0,rt0,rt0,(62402433,4430505),rt199,rt200,(170897559,1525779),rt52,rt162] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt286,rt286,rt286,rt19,rt19,rt19,rt286,rt19,rt19,rt19,rt286,rt19,rt201,rt620,rt620,rt52,rt162],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt2,rt1,rt6,rt2,rt6,rt0,rt6,rt27,rt2,rt89,rt174,rt15,rt0,rt15,rt15,rt1,rt6,rt2,rt2,rt166,rt199,rt200,rt238,rt52,rt162] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt23,rt23,rt23,rt19,rt19,rt19,rt24,rt19,rt19,rt19,rt47,rt19,rt201,rt52,rt52,rt52,rt162],
quote90 12055 110083071808 3896037913 193465038 1338867 0 0 [rt0,rt0,rt0,rt7,rt2,rt1,rt6,rt27,rt0,rt0,rt174,rt2,rt2,rt2,rt228,rt0,rt229,rt0,rt2,rt166,(55644026,4984274),(93461457,2912742),rt238,rt621,rt622] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt23,rt23,rt23,rt54,rt54,rt54,rt23,rt54,rt54,rt54,rt23,rt54,(146463437,1805177),rt52,rt52,rt621,rt622],
quote90 0 164193989755 0 250671290 990891 0 0 [rt0,rt2,rt24,rt0,rt2,rt7,rt0,rt1,rt2,rt0,rt2,rt0,rt6,rt6,rt1,rt2,rt0,rt0,rt6,(113048756,2384839),(65502329,4212272),(97317326,2793984),(192693258,1345259),rt623,rt624] [rt240,rt240,rt240,rt240,rt240,rt240,rt240,rt240,rt0,rt2,rt1,rt202,rt202,rt202,rt6,rt202,rt202,rt202,rt0,rt202,(172411972,1513236),rt625,rt625,rt623,rt624],
quote90 12055 110083071808 4472529381 193465038 1338867 0 0 [rt0,rt0,rt0,rt0,rt0,rt40,rt0,rt27,rt1,rt7,rt174,rt1,rt0,rt2,rt228,rt0,rt2,rt2,rt0,rt166,(49378836,5635519),(91010960,2997616),rt238,rt626,rt627] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt23,rt23,rt23,rt54,rt54,rt54,rt23,rt54,rt54,rt54,rt23,rt54,rt6,rt52,rt52,rt626,rt627],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt2,rt2,rt1,rt0,rt7,rt1,rt7,rt27,rt1,rt1,rt174,rt0,rt0,rt0,rt228,rt0,rt229,rt2,rt6,rt166,rt199,rt200,rt238,rt52,rt162] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt23,rt23,rt23,rt19,rt19,rt19,rt23,rt19,rt19,rt19,rt23,rt19,rt201,rt52,rt52,rt52,rt162],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt15,rt24,rt15,rt15,rt1,rt1,rt1,rt27,rt1,rt2,rt174,rt2,rt6,rt0,rt228,rt1,rt229,rt2,rt2,rt166,rt199,rt200,rt238,rt52,rt162] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt23,rt23,rt23,rt19,rt19,rt19,rt23,rt19,rt19,rt19,rt23,rt19,rt201,rt52,rt52,rt52,rt162]]
private theorem success : checkAll pk2_29_5_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_5_0_0 lg mn ≤ 98857447422740064 := by decide +kernel
theorem cert : Cert pk2_29_5_0_0 vx1 98857447422740064 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_5_0_0 98857447422740064 ≤ 101756322987580307 := by decide +kernel
end pk2_29_5_0_0_v

namespace pk2_29_5_4_0_v
private def lg : Ledger := ⟨vx1,vx19,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx57,
vx0,
![0,217795606768,0,0],
![501366216900,0,0,2352167719],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2881166169661,598969284335,41812904525,65995632],
![17780971077000,0,82163559980,0],
vx0,
![17700784218660,377166625382,7182942654,0],
![24830758742341,240594594371,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx6
  | some i => match i.val with
    | 1 => ![635935335964,51513251486,12004901834,249721207]
    | 3 => vx50
    | 4 => vx50
    | 5 => ![1323144806247,96917869424,19167021124,511242024]
    | 7 => vx6
    | 9 => vx6
    | 10 => vx6
    | 12 => vx6
    | 13 => vx6
    | 15 => ![1836142588247,96917869424,19222675278,511240894]
    | 16 => ![2543544507248,195319576992,35435513427,310188514]
    | 17 => ![1351720515247,96917869424,19167021124,511242024]
    | 18 => vx6
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt0,rt2,rt2,rt281,rt0,rt282,rt0,rt0,(95827144,2837182),rt0,rt0,rt6,(167697520,1560938),rt6,(136102328,1961203),rt2,rt0,(49426602,5629849),rt385,rt386,(161674436,1629720),rt302,rt246] [rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt253,rt253,rt253,rt203,rt203,rt203,rt253,rt203,rt203,rt203,rt253,rt203,rt388,rt628,rt628,rt302,rt246],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt7,rt7,rt2,rt7,rt175,rt1,rt176,rt2,(202544204,1263670),rt439,rt2,rt6,rt2,(159141875,1658641),rt6,rt502,rt2,rt2,rt440,rt259,rt260,rt629,rt93,rt143] [rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt151,rt151,rt151,rt96,rt96,rt96,rt151,rt96,rt96,rt96,rt151,rt96,rt261,rt378,rt378,rt93,rt143],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt1,rt0,rt1,rt2,rt175,rt254,rt176,rt0,rt0,rt439,rt0,rt6,rt0,rt2,rt0,rt502,(171383511,1521754),rt0,rt440,rt259,rt260,rt629,rt93,rt143] [rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt14,rt151,rt151,rt151,rt96,rt96,rt96,rt151,rt96,rt96,rt96,rt151,rt96,rt261,rt378,rt378,rt93,rt143],
quote90 12055 96917085979 4845071315 175844159 1484809 0 0 [rt1,rt1,rt2,rt1,rt6,rt1,rt2,rt28,rt1,rt1,rt167,rt2,rt0,rt0,rt0,rt0,rt215,rt0,rt2,rt168,(49365802,5637067),(91005862,2997792),rt239,rt630,rt631] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt22,rt22,rt22,rt97,rt97,rt97,rt22,rt97,rt97,rt97,rt22,rt97,(129938209,2054028),rt15,rt15,rt630,rt631],
quote90 12055 96917085979 5097892054 145563658 1818727 0 0 [rt1,rt1,rt6,rt0,rt1,rt42,rt2,rt28,rt0,rt0,rt167,rt0,rt299,rt6,rt2,rt2,rt215,rt2,rt2,rt168,rt204,rt205,rt239,rt163,rt164] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt22,rt22,rt22,rt20,rt20,rt20,rt22,rt20,rt20,rt20,rt22,rt20,rt206,rt15,rt15,rt163,rt164],
quote90 12055 96917085979 4808246378 145563658 1818727 0 0 [rt0,rt1,rt1,rt0,rt2,rt42,rt6,rt28,rt0,rt0,rt167,rt6,rt299,rt2,rt6,rt1,rt215,rt0,rt2,rt168,rt204,rt205,rt239,rt163,rt164] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt22,rt22,rt22,rt20,rt20,rt20,rt22,rt20,rt20,rt20,rt22,rt20,rt206,rt15,rt15,rt163,rt164],
quote90 12055 96917085979 5227065254 145563658 1818727 0 0 [rt2,rt2,rt6,rt1,rt1,rt42,rt7,rt28,rt1,rt0,rt167,rt0,rt299,rt2,rt0,rt0,rt215,rt2,rt0,rt168,rt204,rt205,rt239,rt163,rt164] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt22,rt22,rt22,rt20,rt20,rt20,rt22,rt20,rt20,rt20,rt22,rt20,rt206,rt15,rt15,rt163,rt164],
quote90 12055 96917085979 4634974838 145563658 1818727 0 0 [rt0,rt0,rt1,rt0,rt0,rt42,rt1,rt28,rt2,rt1,rt167,rt0,rt0,rt0,rt503,rt0,rt215,rt2,rt2,rt168,rt204,rt205,rt239,rt163,rt164] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt22,rt22,rt22,rt20,rt20,rt20,rt22,rt20,rt20,rt20,rt22,rt20,rt206,rt15,rt15,rt163,rt164],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt0,rt0,rt0,rt0,rt1,rt6,rt0,rt28,rt15,rt15,rt167,rt6,rt299,rt6,rt6,rt1,rt6,rt0,rt0,rt168,rt204,rt205,rt239,rt163,rt164] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt22,rt22,rt5,rt20,rt20,rt20,rt22,rt20,rt20,rt20,rt22,rt20,rt206,rt15,rt15,rt163,rt164],
quote90 12055 96917085979 4528785841 176354749 1480580 0 0 [rt2,rt1,rt1,rt0,rt0,rt300,rt2,rt283,rt2,rt2,(105213279,2571661),rt0,rt2,rt2,rt2,rt0,(149433360,1769508),rt2,rt1,(54267871,5116066),(54654441,5078228),(93074402,2926148),(163757881,1605928),rt632,rt633] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt255,rt255,rt255,rt207,rt207,rt207,rt255,rt207,rt207,rt207,rt255,rt207,(143858700,1844401),rt634,rt634,rt632,rt633],
quote90 0 195318796173 0 250671290 990891 0 0 [rt7,rt1,rt6,rt2,rt0,rt7,rt6,(242708944,1035855),rt0,rt1,rt0,rt1,rt2,rt2,rt2,rt1,rt2,rt0,rt2,(96933235,2805118),(61947245,4462550),(95926829,2834292),(182118966,1432839),rt635,rt636] [rt0,rt194,rt194,rt194,rt194,rt194,rt194,rt194,rt504,rt504,rt0,rt208,rt208,rt208,rt0,rt208,rt208,rt208,rt2,rt208,(163054456,1613960),rt637,rt637,rt635,rt636],
quote90 12055 96917085979 5039155560 175844159 1484809 0 0 [rt0,rt2,rt0,rt1,rt0,rt216,rt7,rt28,rt15,rt2,rt167,rt0,rt299,rt1,rt0,rt2,rt2,(197751401,1303366),rt2,rt168,(49660399,5602094),(91121087,2993802),rt239,rt638,rt639] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt22,rt22,rt22,rt97,rt97,rt97,rt22,rt97,rt97,rt97,rt22,rt97,(130713632,2042351),rt15,rt15,rt638,rt639],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt0,rt0,rt1,rt1,rt7,rt42,rt7,rt28,rt0,rt0,rt167,rt6,rt0,rt6,rt0,rt1,rt215,rt553,rt0,rt168,rt204,rt205,rt239,rt163,rt164] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt22,rt22,rt22,rt20,rt20,rt20,rt22,rt20,rt20,rt20,rt22,rt20,rt206,rt15,rt15,rt163,rt164],
quote90 12055 96917085979 5304256652 145563658 1818727 0 0 [rt2,rt15,rt15,rt2,rt1,rt42,rt2,rt28,rt0,rt2,rt167,rt2,rt2,rt1,rt2,rt2,rt215,rt0,rt0,rt168,rt204,rt205,rt239,rt163,rt164] [rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt5,rt22,rt22,rt22,rt20,rt20,rt20,rt22,rt20,rt20,rt20,rt22,rt20,rt206,rt15,rt15,rt163,rt164]]
private theorem success : checkAll pk2_29_5_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_5_4_0 lg mn ≤ 89288580738929469 := by decide +kernel
theorem cert : Cert pk2_29_5_4_0 vx1 89288580738929469 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_5_4_0 89288580738929469 ≤ 92187456303769712 := by decide +kernel
end pk2_29_5_4_0_v

namespace pk2_29_8_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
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
vx26,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2390507821400,427950499184,44818311992,0],
![17256144161001,272151105213,77609234173,890432237],
vx0,
vx78,
vx79] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx11
  | some i => match i.val with
    | 1 => vx41
    | 3 => ![585363822991,51513496086,11046669361,249721459]
    | 4 => ![585363822991,51513496086,11046669361,249721459]
    | 5 => ![2458921017599,120120187074,22681078244,428171946]
    | 7 => vx11
    | 9 => vx11
    | 10 => vx11
    | 12 => ![2129574835598,120666177566,24583520194,426121276]
    | 13 => vx11
    | 15 => ![2934299073599,120120187074,22681078244,428171946]
    | 16 => ![3949668857599,171303804778,49919122599,341605854]
    | 17 => vx80
    | 18 => vx11
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt1,rt0,rt2,rt6,rt1,rt2,rt227,rt1,rt0,rt6,rt7,rt1,rt7,rt2,rt0,rt6,rt0,rt1,rt341,rt241,rt242,(169808888,1536827),rt293,rt246] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt43,rt43,rt43,rt59,rt59,rt59,rt43,rt59,rt59,rt59,rt43,rt59,rt284,rt293,rt293,rt293,rt246],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt37,rt7,rt1,rt2,rt1,rt190,rt7,rt111,rt7,rt0,rt263,rt1,rt0,rt1,rt1,rt2,rt0,rt2,rt2,rt247,rt136,rt137,rt489,rt93,rt143] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt29,rt29,rt29,rt8,rt29,rt29,rt29,rt8,rt29,rt142,rt93,rt93,rt93,rt143],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt1,rt0,rt0,rt2,rt0,rt423,rt111,rt7,rt1,rt263,rt37,rt0,rt7,rt1,rt0,rt0,rt1,rt2,rt247,rt136,rt137,rt489,rt93,rt143] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt29,rt29,rt29,rt8,rt29,rt29,rt29,rt8,rt29,rt142,rt93,rt93,rt93,rt143],
quote90 12055 120119401129 3802197733 208083213 1231389 0 0 [rt2,rt0,rt6,rt0,rt2,rt1,rt1,rt18,rt0,rt2,rt2,rt2,rt1,rt6,rt6,rt2,rt285,rt0,rt7,rt45,rt342,rt343,rt197,rt30,rt332] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt46,rt46,rt46,rt9,rt9,rt9,rt46,rt9,rt9,rt9,rt46,rt9,rt458,rt30,rt30,rt30,rt332],
quote90 12055 120119401129 4112741628 208083213 1231389 0 0 [rt0,rt0,rt2,rt1,rt0,rt1,rt2,rt18,rt0,rt1,rt2,rt6,rt0,rt0,rt1,rt0,rt285,rt1,rt0,rt45,rt85,rt86,rt197,rt30,rt84] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt3,rt9,rt121,rt30,rt30,rt30,rt84],
quote90 12055 120119401129 3756965054 202924386 1260521 0 0 [rt2,rt0,rt0,rt0,rt6,rt7,rt0,rt18,rt2,rt7,rt87,rt1,rt0,rt7,rt2,rt0,rt6,rt0,rt0,rt45,rt85,rt86,rt197,rt30,rt84] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt3,rt9,rt121,rt30,rt30,rt30,rt84],
quote90 12055 120119401129 4271407205 208083213 1231389 0 0 [rt2,rt0,rt0,rt6,rt0,rt7,rt2,rt18,rt0,rt0,rt87,rt1,rt2,rt7,rt0,rt0,rt0,rt0,rt6,rt45,rt85,rt86,rt197,rt30,rt84] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt3,rt9,rt2,rt30,rt30,rt30,rt84],
quote90 12055 120665381843 3518463820 225536808 1132827 0 0 [rt2,rt6,rt0,rt6,rt0,(282569124,878811),rt6,(168380220,1553142),rt7,rt0,(158480974,1666188),rt7,rt1,rt7,rt2,rt2,rt6,rt6,rt6,(81742788,3350750),(46598787,5979871),(87807364,3108573),(173827587,1501511),rt490,rt491] [rt109,rt109,rt109,rt109,rt109,rt109,rt109,rt109,rt109,rt109,rt109,rt212,rt212,rt212,rt109,rt212,rt212,rt212,rt109,rt212,rt6,rt492,rt492,rt490,rt491],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt6,rt0,rt1,rt1,rt0,rt0,rt1,rt18,rt6,rt6,rt87,rt6,rt1,rt15,rt24,rt0,rt2,rt0,rt0,rt45,rt85,rt86,rt197,rt30,rt84] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt3,rt9,rt2,rt30,rt30,rt30,rt84],
quote90 12055 120119401129 3413699054 202924386 1260521 0 0 [rt1,rt2,rt2,rt2,rt0,rt1,rt2,rt18,rt0,rt37,rt87,rt37,rt1,rt2,rt7,rt0,rt0,rt0,rt0,rt45,rt344,rt345,rt0,rt30,rt333] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt104,rt104,rt104,rt9,rt9,rt9,rt104,rt9,rt9,rt9,rt104,rt9,rt0,rt30,rt30,rt30,rt333],
quote90 0 171303023664 0 250671290 990891 0 0 [rt6,rt1,rt6,rt0,rt0,rt1,rt0,rt1,rt6,rt2,rt0,rt1,rt1,rt0,rt2,rt2,rt1,rt6,rt2,rt2,rt346,rt347,(202520229,1263868),rt493,rt494] [rt48,rt48,rt48,rt48,rt48,rt48,rt1,rt48,rt0,rt2,rt1,rt65,rt65,rt65,rt0,rt65,rt65,rt65,rt6,rt65,rt0,rt495,rt495,rt493,rt494],
quote90 12055 120119401129 4040594620 208083213 1231389 0 0 [rt0,rt0,rt2,rt0,rt1,rt88,rt2,rt18,rt7,rt0,rt87,rt1,rt0,rt7,rt2,rt6,rt1,rt0,rt6,rt45,rt348,rt349,rt197,rt30,rt334] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt44,rt44,rt44,rt9,rt9,rt9,rt44,rt9,rt9,rt9,rt44,rt9,rt350,rt30,rt30,rt30,rt334],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt0,rt0,rt2,rt2,rt7,rt1,rt1,rt18,rt7,rt2,rt87,rt1,rt0,rt1,rt2,rt1,rt1,rt2,rt6,rt45,rt85,rt86,rt197,rt30,rt84] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt3,rt9,rt121,rt30,rt30,rt30,rt84],
quote90 12055 120119401129 4366222676 202924386 1260521 0 0 [rt47,rt6,rt24,rt6,rt0,rt7,rt0,rt18,rt1,rt0,rt2,rt2,rt15,rt0,rt1,rt0,rt0,rt0,rt0,rt45,rt85,rt86,rt0,rt30,rt84] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt3,rt9,rt121,rt30,rt30,rt30,rt84]]
private theorem success : checkAll pk2_29_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_8_0_0 lg mn ≤ 108432596797246513 := by decide +kernel
theorem cert : Cert pk2_29_8_0_0 vx1 108432596797246513 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_8_0_0 108432596797246513 ≤ 111427794210611140 := by decide +kernel
end pk2_29_8_0_0_v

namespace pk2_29_8_8_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx34,
vx35,
vx0,
vx22,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2270117629400,478926677293,57502825460,967754102],
![16907999857001,270653930373,57639075976,0],
vx0,
![16975947153635,361068772691,0,0],
vx65] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2100982558884,120120187074,22681078007,428171491]
  | some i => match i.val with
    | 1 => ![635935335965,51513242366,12004901819,249721137]
    | 3 => ![585363808968,51513487353,11046669295,249721169]
    | 4 => ![585363808968,51513487353,11046669295,249721169]
    | 5 => ![2458921017599,120120187074,22681078243,428171374]
    | 7 => vx15
    | 9 => vx15
    | 10 => vx15
    | 12 => ![2100982558884,120120187074,25034462852,562503619]
    | 13 => vx15
    | 15 => vx33
    | 16 => ![3402212241834,246903626832,59542999400,327322101]
    | 17 => ![2215789572600,120120187074,22681078243,428171374]
    | 18 => vx15
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt2,rt0,rt2,rt305,rt0,rt227,rt0,rt1,rt462,rt7,rt0,rt1,rt0,rt2,rt6,rt2,rt0,rt394,rt243,rt244,rt312,rt217,rt218] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt43,rt43,rt43,rt79,rt79,rt79,rt43,rt79,rt79,rt79,rt43,rt79,rt2,rt640,rt640,rt217,rt218],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt1,rt1,rt0,rt7,rt190,rt7,rt111,rt37,rt1,rt264,rt7,rt1,rt37,rt2,rt0,rt2,rt1,rt0,rt265,rt138,rt139,rt219,rt105,rt106] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt32,rt32,rt32,rt8,rt32,rt32,rt32,rt8,rt32,rt0,rt379,rt379,rt105,rt106],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt0,rt0,rt1,rt0,rt190,rt1,rt111,rt1,rt1,rt264,rt7,rt2,rt7,rt2,rt2,(183586900,1420681),rt0,rt2,rt265,rt138,rt139,rt219,rt105,rt106] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt32,rt32,rt32,rt8,rt32,rt32,rt32,rt8,rt32,rt2,rt379,rt379,rt105,rt106],
quote90 12055 120119401129 3802197733 208083213 1231389 0 0 [rt1,rt1,rt0,rt0,rt0,rt1,rt1,rt18,rt2,rt6,rt72,rt2,rt0,rt0,rt6,rt1,rt154,rt1,rt7,rt55,rt395,rt396,rt115,rt191,rt352] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt46,rt46,rt46,rt10,rt10,rt10,rt46,rt10,rt10,rt10,rt46,rt10,rt0,rt120,rt120,rt191,rt352],
quote90 12055 120119401129 4112741628 208083213 1231389 0 0 [rt0,rt0,rt1,rt6,rt1,rt7,rt6,rt18,rt1,rt0,rt72,rt2,rt1,rt1,rt2,rt0,rt154,rt1,rt0,rt55,rt80,rt81,rt115,rt60,rt61] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt3,rt10,rt0,rt120,rt120,rt60,rt61],
quote90 12055 120119401129 3756965054 208083213 1231389 0 0 [rt0,rt1,rt0,rt1,rt0,rt7,rt1,rt18,rt7,rt7,rt72,rt7,rt6,rt7,rt1,rt2,rt0,rt2,rt2,rt55,rt80,rt81,rt115,rt60,rt61] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt3,rt10,rt223,rt120,rt120,rt60,rt61],
quote90 12055 120119401129 4271407205 208083213 1231389 0 0 [rt2,rt2,rt1,rt1,rt0,rt1,rt1,rt18,rt37,rt7,rt72,rt7,rt0,rt7,rt508,rt0,rt154,rt0,rt2,rt55,rt80,rt81,rt115,rt60,rt61] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt3,rt10,rt0,rt120,rt120,rt60,rt61],
quote90 12055 120119401129 3544132756 229673898 1109465 0 0 [rt24,rt6,rt2,rt24,rt15,rt1,rt0,rt397,rt15,rt6,rt47,rt0,rt47,rt0,rt15,rt0,rt15,rt2,rt15,rt398,rt80,rt81,(164705007,1595112),rt60,rt61] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt47,rt3,rt24,rt82,rt82,rt82,rt3,rt82,rt82,rt82,rt3,rt82,rt0,rt641,rt641,rt60,rt61],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt1,rt0,rt0,rt6,rt1,rt88,rt427,rt18,rt37,rt0,rt72,rt7,rt2,rt7,rt2,rt0,rt154,rt0,rt0,rt55,rt80,rt81,rt115,rt60,rt61] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt3,rt10,rt0,rt120,rt120,rt60,rt61],
quote90 12055 120119401129 3413699054 208083213 1231389 0 0 [rt0,rt2,rt0,rt2,rt1,rt7,rt1,rt18,rt6,rt7,rt72,rt7,rt0,rt2,rt508,rt0,rt2,rt0,rt1,rt55,rt399,rt400,rt115,rt191,rt353] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt123,rt123,rt123,rt10,rt10,rt10,rt123,rt10,rt10,rt10,rt123,rt10,rt6,rt120,rt120,rt191,rt353],
quote90 0 246902846013 0 250671290 990891 0 0 [rt0,rt2,rt15,rt0,rt2,rt0,rt2,rt1,rt0,rt6,rt1,rt0,rt2,rt1,rt0,rt0,rt1,rt2,rt6,rt0,(58477626,4735230),(91049715,2996274),(203786022,1255655),(117758556,2284546),(130030632,2052636)] [rt224,rt224,rt224,rt224,rt224,rt224,rt224,rt224,rt0,rt224,rt0,rt290,rt290,rt290,rt2,rt2,rt290,rt290,rt0,rt290,rt1,(143380881,1851597),(143380881,1851597),(117758556,2284546),(130030632,2052636)],
quote90 12055 120119401129 4040594620 208083213 1231389 0 0 [rt6,rt7,rt0,rt0,rt0,rt7,rt7,rt18,rt1,rt6,rt72,rt7,rt1,rt1,rt0,rt2,rt0,rt1,rt6,rt55,rt401,rt402,rt115,rt191,rt354] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt44,rt44,rt44,rt10,rt10,rt10,rt44,rt10,rt10,rt10,rt44,rt10,(196871200,1310656),rt120,rt120,rt191,rt354],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt6,rt0,rt0,rt0,rt1,rt7,rt1,rt18,rt37,rt1,rt72,rt7,rt2,rt37,rt1,rt0,rt0,rt2,rt0,rt55,rt80,rt81,rt115,rt60,rt61] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt3,rt10,rt2,rt120,rt120,rt60,rt61],
quote90 12055 120119401129 4366222676 202924386 1260521 0 0 [rt24,rt24,rt15,rt15,rt0,rt1,rt0,rt18,rt0,rt2,rt298,rt2,rt15,rt2,rt2,rt0,rt154,rt0,rt2,rt55,rt80,rt81,rt115,rt60,rt61] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt3,rt10,rt2,rt120,rt120,rt60,rt61]]
private theorem success : checkAll pk2_29_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_8_8_0 lg mn ≤ 106153174820029118 := by decide +kernel
theorem cert : Cert pk2_29_8_8_0 vx1 106153174820029118 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_8_8_0 106153174820029118 ≤ 109148372233393745 := by decide +kernel
end pk2_29_8_8_0_v

namespace pk2_29_9_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx25,
vx0,
vx0,
![0,101758299201,0,1475541057],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2390507821400,700101604397,44818311992,0],
![17256144161000,0,77609234173,890432237],
vx0,
vx78,
vx79] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx31
  | some i => match i.val with
    | 1 => ![635935335966,51513242366,12004901820,249721137]
    | 3 => vx51
    | 4 => vx51
    | 5 => ![2458921017600,120120187074,22681078244,428171946]
    | 7 => vx31
    | 9 => vx31
    | 10 => vx31
    | 12 => ![2129574835599,120666177566,24583520194,426121276]
    | 13 => vx31
    | 15 => ![2934299073600,120120187847,22681078244,428171946]
    | 16 => ![3949668857600,171303804778,49919122599,352393383]
    | 17 => vx80
    | 18 => vx31
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt2,rt0,rt1,rt0,rt305,rt7,rt227,rt1,rt1,rt391,rt1,rt1,rt7,rt0,rt1,rt6,rt0,rt1,rt341,rt241,rt242,(169808888,1536827),rt293,rt246] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt43,rt43,rt43,rt59,rt59,rt59,rt43,rt59,rt59,rt59,rt43,rt59,rt284,rt293,rt293,rt293,rt246],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt1,rt7,rt0,rt0,rt190,rt7,rt111,rt1,rt0,rt263,rt7,rt0,rt7,rt1,rt2,rt443,rt1,rt1,rt247,rt136,rt137,rt489,rt93,rt143] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt29,rt29,rt29,rt8,rt29,rt29,rt29,rt8,rt29,rt142,rt93,rt93,rt93,rt143],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt0,rt1,rt1,rt0,rt190,rt1,rt111,rt1,rt2,rt6,rt7,rt0,rt1,rt6,rt0,rt0,rt0,rt2,rt247,rt136,rt137,rt489,rt93,rt143] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt29,rt29,rt29,rt8,rt29,rt29,rt29,rt8,rt29,rt142,rt93,rt93,rt93,rt143],
quote90 12055 120119401129 3802197733 208083213 1231389 0 0 [rt1,rt1,rt0,rt0,rt1,rt1,rt0,rt18,rt1,rt0,rt87,rt6,rt0,rt1,rt1,rt2,rt285,rt1,(288711185,857229),rt45,rt342,rt343,rt197,rt30,rt332] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt46,rt46,rt46,rt9,rt9,rt9,rt46,rt9,rt9,rt9,rt46,rt9,rt458,rt30,rt30,rt30,rt332],
quote90 12055 120119401129 4112741628 208083213 1231389 0 0 [rt2,rt0,rt0,rt0,rt2,rt7,rt6,rt18,rt2,rt1,rt87,rt0,rt1,rt0,rt1,rt6,rt1,rt1,rt1,rt45,rt85,rt86,rt197,rt30,rt84] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt3,rt9,rt2,rt30,rt30,rt30,rt84],
quote90 12055 120119401129 3756965054 202924386 1260521 0 0 [rt0,rt1,rt1,rt0,rt1,rt88,rt0,rt18,rt2,rt37,rt87,rt7,rt1,rt7,rt2,rt0,rt2,rt0,rt2,rt45,rt85,rt86,rt197,rt30,rt84] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt3,rt9,rt121,rt30,rt30,rt30,rt84],
quote90 12055 120119401129 4271407205 208083213 1231389 0 0 [rt0,rt0,rt0,rt2,rt2,rt88,rt0,rt18,rt7,rt0,rt87,rt7,rt1,rt7,rt1,rt0,rt2,rt1,rt1,rt45,rt85,rt86,rt0,rt30,rt84] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt3,rt9,rt121,rt30,rt30,rt30,rt84],
quote90 12055 120665381843 3518463820 225536808 1132827 0 0 [rt1,rt2,rt0,rt2,rt0,(282569124,878811),rt6,(168380220,1553142),rt37,rt1,(158480974,1666188),rt7,rt1,rt1,rt1,rt1,rt1,rt1,rt2,(81742788,3350750),(46598787,5979871),(87807364,3108573),(173827587,1501511),rt490,rt491] [rt109,rt109,rt109,rt109,rt109,rt109,rt109,rt109,rt109,rt109,rt109,rt212,rt212,rt212,rt109,rt212,rt212,rt212,rt109,rt212,rt2,rt492,rt492,rt490,rt491],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt1,rt2,rt0,rt0,rt1,rt0,rt7,rt18,rt6,rt6,rt87,rt24,rt0,rt24,rt15,rt6,rt6,rt0,rt1,rt45,rt85,rt86,rt197,rt30,rt84] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt9,rt9,rt9,rt24,rt9,rt9,rt9,rt15,rt9,rt121,rt30,rt30,rt30,rt84],
quote90 12055 120119401129 3413699054 208083213 1231389 0 0 [rt2,rt0,rt0,rt2,rt2,rt7,rt2,rt18,rt6,rt0,rt87,rt1,rt0,rt0,rt0,rt1,rt0,rt0,rt2,rt45,rt344,rt345,rt197,rt30,rt333] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt104,rt104,rt104,rt9,rt9,rt9,rt104,rt9,rt9,rt9,rt104,rt9,rt0,rt30,rt30,rt30,rt333],
quote90 0 171303023664 0 327800896 719879 0 0 [rt6,rt2,rt15,rt6,rt2,rt7,rt0,rt7,rt0,rt1,rt2,rt0,rt1,rt1,rt1,rt2,rt0,rt0,rt1,rt393,rt346,rt347,(202520229,1263868),rt493,rt494] [rt1,rt1,rt1,rt1,rt48,rt1,rt48,rt48,rt1,rt2,rt2,rt65,rt65,rt65,rt1,rt65,rt65,rt65,rt0,rt65,rt1,rt495,rt495,rt493,rt494],
quote90 12055 120119401129 4040594620 208083213 1231389 0 0 [rt2,rt1,rt2,rt2,rt2,rt88,rt0,rt18,rt1,rt2,rt87,rt7,rt1,rt7,rt0,rt0,rt0,rt0,rt6,rt45,rt348,rt349,rt197,rt30,rt334] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt44,rt44,rt44,rt9,rt9,rt9,rt44,rt9,rt9,rt9,rt44,rt9,rt350,rt30,rt30,rt30,rt334],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt1,rt2,rt1,rt0,rt37,rt1,rt7,rt18,rt7,rt0,rt87,rt7,rt1,rt1,rt2,rt6,rt0,rt1,rt1,rt45,rt85,rt86,rt197,rt30,rt84] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt3,rt9,rt121,rt30,rt30,rt30,rt84],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt15,rt24,rt47,rt24,rt2,rt7,rt0,rt18,rt1,rt2,rt2,rt0,rt15,rt0,rt0,rt2,rt1,rt0,rt0,rt45,rt85,rt86,rt197,rt30,rt84] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt3,rt9,rt121,rt30,rt30,rt30,rt84]]
private theorem success : checkAll pk2_29_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_9_0_0 lg mn ≤ 106154299548841338 := by decide +kernel
theorem cert : Cert pk2_29_9_0_0 vx1 106154299548841338 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_9_0_0 106154299548841338 ≤ 109053175113681581 := by decide +kernel
end pk2_29_9_0_0_v

namespace pk2_29_9_1_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx25,
vx0,
vx39,
vx26,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2390507821400,427950499184,36614132919,0],
![17256144161001,272151105213,85813413246,890432237],
vx0,
vx78,
vx79] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx11
  | some i => match i.val with
    | 1 => vx41
    | 3 => vx51
    | 4 => vx51
    | 5 => ![2458921017599,120120187074,22681078244,428171946]
    | 7 => vx11
    | 9 => vx11
    | 10 => vx11
    | 12 => ![2129574835598,120666177566,24583520194,426121276]
    | 13 => vx11
    | 15 => ![2934299073599,120120187847,22681078244,428171946]
    | 16 => ![3949668857599,171303804778,49919122599,299769539]
    | 17 => vx80
    | 18 => vx11
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt6,rt0,rt0,rt1,rt0,rt227,rt7,rt6,rt391,rt1,rt0,rt1,rt2,rt0,rt2,rt0,rt2,rt341,rt241,rt242,(169808888,1536827),rt293,rt246] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt43,rt43,rt43,rt59,rt59,rt59,rt43,rt59,rt59,rt59,rt43,rt59,rt284,rt293,rt293,rt293,rt246],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt37,rt1,rt1,rt1,rt190,rt1,rt111,rt7,rt0,rt263,rt7,rt6,rt7,rt1,rt0,rt6,rt2,rt1,rt247,rt136,rt137,rt489,rt93,rt143] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt29,rt29,rt29,rt8,rt29,rt29,rt29,rt8,rt29,rt142,rt93,rt93,rt93,rt143],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt0,rt6,rt0,rt2,rt190,rt1,rt111,rt7,rt1,rt263,rt1,rt0,rt37,rt1,rt1,rt443,rt2,rt0,rt247,rt136,rt137,rt489,rt93,rt143] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt29,rt29,rt29,rt8,rt29,rt29,rt29,rt8,rt29,rt142,rt93,rt93,rt93,rt143],
quote90 12055 120119401129 3802197733 208083213 1231389 0 0 [rt0,rt1,rt1,rt0,rt2,rt88,rt0,rt18,rt0,rt0,rt87,rt0,rt6,rt0,rt0,rt0,rt285,rt2,rt7,rt45,rt342,rt343,rt197,rt30,rt332] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt46,rt46,rt46,rt9,rt9,rt9,rt46,rt9,rt9,rt9,rt46,rt9,rt2,rt30,rt30,rt30,rt332],
quote90 12055 120119401129 4112741628 208083213 1231389 0 0 [rt0,rt0,rt0,rt0,rt2,rt7,rt6,rt18,rt0,rt0,rt87,rt6,rt0,rt2,rt0,rt1,rt285,rt0,rt2,rt45,rt85,rt86,rt197,rt30,rt84] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt3,rt9,rt121,rt30,rt30,rt30,rt84],
quote90 12055 120119401129 3756965054 208083213 1231389 0 0 [rt6,rt2,rt2,rt6,rt6,rt7,rt2,rt18,rt6,rt7,rt2,rt0,rt2,rt1,rt1,rt7,rt0,rt0,rt6,rt45,rt85,rt86,rt197,rt30,rt84] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt3,rt9,rt121,rt30,rt30,rt30,rt84],
quote90 12055 120119401129 4271407205 208083213 1231389 0 0 [rt0,rt1,rt1,rt1,rt2,rt88,rt0,rt18,rt7,rt2,rt87,rt1,rt2,rt7,rt2,rt1,rt0,rt0,rt0,rt45,rt85,rt86,rt197,rt30,rt84] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt3,rt9,rt2,rt30,rt30,rt30,rt84],
quote90 12055 120665381843 3518463820 225536808 1132827 0 0 [rt1,rt1,rt1,rt0,rt1,(282569124,878811),rt1,(168380220,1553142),rt1,rt2,rt2,rt7,rt1,rt1,rt2,rt2,rt2,rt0,rt2,(81742788,3350750),(46598787,5979871),(87807364,3108573),(173827587,1501511),rt490,rt491] [rt109,rt109,rt109,rt109,rt109,rt109,rt109,rt109,rt109,rt109,rt109,rt212,rt212,rt212,rt109,rt212,rt212,rt212,rt109,rt212,(148716274,1777697),rt492,rt492,rt490,rt491],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt1,rt0,rt1,rt2,rt0,rt0,rt1,rt18,rt15,rt2,rt2,rt24,rt0,rt2,rt6,rt6,rt47,rt1,rt2,rt45,rt85,rt86,rt197,rt30,rt84] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt3,rt9,rt121,rt30,rt30,rt30,rt84],
quote90 12055 120119401129 3413699054 202924386 1260521 0 0 [rt1,rt2,rt0,rt0,rt1,rt88,rt0,rt18,rt0,rt1,rt87,rt7,rt2,rt1,rt7,rt0,rt1,rt0,rt0,rt45,rt344,rt345,rt197,rt30,rt333] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt104,rt104,rt104,rt9,rt9,rt9,rt104,rt9,rt9,rt9,rt104,rt9,rt6,rt30,rt30,rt30,rt333],
quote90 0 171303023664 0 327800896 719879 0 0 [rt1,rt0,rt2,rt1,rt0,rt1,rt1,rt7,rt2,rt1,rt0,rt2,rt2,rt0,rt2,rt1,rt0,rt6,rt0,rt393,rt346,rt347,(202520229,1263868),rt493,rt494] [rt48,rt48,rt48,rt1,rt48,rt1,rt1,rt1,rt0,rt1,rt1,rt65,rt65,rt65,rt1,rt6,rt65,rt65,rt0,rt65,rt1,rt495,rt495,rt493,rt494],
quote90 12055 120119401129 4040594620 208083213 1231389 0 0 [rt1,rt2,rt0,rt1,rt1,rt88,rt0,rt18,rt37,rt0,rt2,rt7,rt0,rt1,rt1,rt1,rt1,rt0,rt0,rt45,rt348,rt349,rt197,rt30,rt334] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt44,rt44,rt44,rt9,rt9,rt9,rt44,rt9,rt9,rt9,rt44,rt9,rt350,rt30,rt30,rt30,rt334],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt1,rt6,rt0,rt2,rt37,rt1,rt7,rt18,rt1,rt6,rt87,rt7,rt1,rt7,rt1,rt2,rt0,rt6,rt0,rt45,rt85,rt86,rt197,rt30,rt84] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt3,rt9,rt121,rt30,rt30,rt30,rt84],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt6,rt15,rt15,rt6,rt0,rt1,rt1,rt18,rt0,rt0,rt2,rt1,rt47,rt2,rt7,rt2,rt2,rt0,rt2,rt45,rt85,rt86,rt2,rt30,rt84] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt9,rt9,rt9,rt3,rt9,rt9,rt9,rt3,rt9,rt121,rt30,rt30,rt30,rt84]]
private theorem success : checkAll pk2_29_9_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_9_1_0 lg mn ≤ 103547808918359999 := by decide +kernel
theorem cert : Cert pk2_29_9_1_0 vx1 103547808918359999 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_9_1_0 103547808918359999 ≤ 106381783609426842 := by decide +kernel
end pk2_29_9_1_0_v

namespace pk2_29_9_8_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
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
vx22,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2270117629400,749580607665,115141901435,0],
![16907999857001,0,0,967748827],
vx0,
![16975947153635,361068772691,0,5275],
vx65] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2100982558884,120120187074,22681078008,428171491]
  | some i => match i.val with
    | 1 => vx41
    | 3 => ![585363808968,51513487355,11046669295,249721384]
    | 4 => ![585363808968,51513487355,11046669295,249721384]
    | 5 => ![2458921017599,120120187074,22681078244,428171374]
    | 7 => vx17
    | 9 => vx17
    | 10 => vx17
    | 12 => ![2100982558884,120120187074,25034462691,596156074]
    | 13 => vx17
    | 15 => ![2934299073599,120120187074,22681078244,428171374]
    | 16 => ![3460631021754,247821778390,58516041842,392568034]
    | 17 => ![2215789572600,120120187074,22681078244,428171374]
    | 18 => vx17
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt0,rt0,rt0,rt6,rt305,rt2,rt227,rt0,rt2,rt462,rt1,rt2,rt7,rt0,rt0,rt0,rt1,rt6,rt394,rt243,rt244,rt312,rt217,rt218] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt43,rt43,rt43,rt79,rt79,rt79,rt43,rt79,rt79,rt79,rt43,rt79,rt0,rt640,rt640,rt217,rt218],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt7,rt7,rt2,rt7,rt1,rt7,rt111,rt1,rt1,rt264,rt1,rt2,rt7,rt1,rt0,rt2,rt2,rt1,rt265,rt138,rt139,rt219,rt105,rt106] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt32,rt32,rt32,rt8,rt32,rt32,rt32,rt8,rt32,rt0,rt379,rt379,rt105,rt106],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt0,rt15,rt0,rt2,rt190,rt7,rt111,rt1,rt2,rt264,rt1,rt2,rt7,rt1,rt2,rt0,rt2,rt0,rt265,rt138,rt139,rt219,rt105,rt106] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt32,rt32,rt32,rt8,rt32,rt32,rt32,rt8,rt32,rt0,rt379,rt379,rt105,rt106],
quote90 12055 120119401129 3802197733 208083213 1231389 0 0 [rt2,rt1,rt6,rt1,rt2,rt1,rt0,rt18,rt0,rt0,rt72,rt0,rt2,rt1,rt2,rt0,rt154,rt1,(276626664,899691),rt55,rt395,rt396,rt115,rt191,rt352] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt46,rt46,rt46,rt10,rt10,rt10,rt46,rt10,rt10,rt10,rt46,rt10,rt0,rt120,rt120,rt191,rt352],
quote90 12055 120119401129 4112741628 208083213 1231389 0 0 [rt2,rt0,rt0,rt0,rt2,rt88,rt0,rt18,rt6,rt0,rt72,rt2,rt15,rt1,rt1,rt0,rt154,rt1,rt0,rt55,rt80,rt81,rt115,rt60,rt61] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt3,rt10,rt223,rt120,rt120,rt60,rt61],
quote90 12055 120119401129 3756965054 208083213 1231389 0 0 [rt6,rt0,rt0,rt0,rt0,rt88,rt1,rt18,rt7,rt1,rt72,rt7,rt0,rt7,rt1,rt6,rt0,rt1,rt6,rt55,rt80,rt81,rt115,rt60,rt61] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt3,rt10,rt0,rt120,rt120,rt60,rt61],
quote90 12055 120119401129 4271407205 202924386 1260521 0 0 [rt1,rt6,rt2,rt2,rt0,rt2,rt2,rt18,rt7,rt7,rt72,rt7,rt2,rt7,rt1,rt6,rt154,rt2,rt2,rt55,rt80,rt81,rt115,rt60,rt61] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt3,rt10,rt0,rt120,rt120,rt60,rt61],
quote90 12055 120119401129 3544132756 229673898 1109465 0 0 [rt2,rt24,rt15,rt24,rt15,rt2,rt6,rt397,rt1,rt2,rt6,rt1,rt24,rt1,rt15,rt0,rt15,rt24,rt6,rt398,rt80,rt81,rt2,rt60,rt61] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt89,rt3,rt3,rt82,rt82,rt82,rt47,rt82,rt82,rt82,rt3,rt82,rt223,rt641,rt641,rt60,rt61],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt0,rt2,rt0,rt0,rt2,rt88,rt1,rt18,rt37,rt1,rt6,rt7,rt0,rt7,rt1,rt2,rt2,rt1,rt6,rt55,rt80,rt81,rt115,rt60,rt61] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt3,rt10,rt2,rt120,rt120,rt60,rt61],
quote90 12055 120119401129 3413699054 208083213 1231389 0 0 [rt0,rt0,rt0,rt2,rt2,rt7,rt1,rt18,rt0,rt7,rt72,rt7,rt1,rt1,rt1,rt0,rt0,rt2,rt0,rt55,rt399,rt400,rt115,rt191,rt353] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt123,rt123,rt123,rt10,rt10,rt10,rt123,rt10,rt10,rt10,rt123,rt10,rt0,rt120,rt120,rt191,rt353],
quote90 0 247820997571 0 202924386 1260521 0 0 [rt7,rt0,rt6,rt1,rt1,rt7,rt0,rt1,rt0,rt2,rt1,rt0,rt6,rt2,rt1,rt1,rt0,rt0,rt0,rt2,(59079880,4687616),(91285275,2988115),(202622990,1263017),(117932468,2281207),(130149611,2050844)] [rt380,rt380,rt380,rt380,rt380,rt380,rt380,rt380,rt0,rt6,rt2,rt2,rt2,rt2,rt2,rt6,rt2,rt2,rt2,rt2,rt7,(142562588,1863919),(142562588,1863919),(117932468,2281207),(130149611,2050844)],
quote90 12055 120119401129 4040594620 208083213 1231389 0 0 [rt2,rt0,rt0,rt0,rt1,rt88,rt7,rt18,rt7,rt0,rt72,rt0,rt1,rt37,rt1,rt0,rt2,rt0,rt0,rt55,rt401,rt402,rt115,rt191,rt354] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt44,rt44,rt44,rt10,rt10,rt10,rt44,rt10,rt10,rt10,rt44,rt10,rt0,rt120,rt120,rt191,rt354],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt0,rt2,rt0,rt0,rt7,rt88,rt7,rt18,rt1,rt1,rt72,rt1,rt6,rt7,rt2,rt0,rt154,rt0,rt2,rt55,rt80,rt81,rt115,rt60,rt61] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt3,rt10,rt6,rt120,rt120,rt60,rt61],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt2,rt2,rt15,rt15,rt2,rt88,rt2,rt18,rt0,rt0,rt298,rt1,rt6,rt0,rt0,rt1,rt154,rt0,rt0,rt55,rt80,rt81,rt115,rt60,rt61] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt10,rt10,rt10,rt3,rt10,rt10,rt10,rt3,rt10,rt223,rt120,rt120,rt60,rt61]]
private theorem success : checkAll pk2_29_9_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_9_8_0 lg mn ≤ 103874878112861870 := by decide +kernel
theorem cert : Cert pk2_29_9_8_0 vx1 103874878112861870 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_9_8_0 103874878112861870 ≤ 106773753677702113 := by decide +kernel
end pk2_29_9_8_0_v

namespace pk2_4_0_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![657143989378,39488128049,16090199083,0],
vx0,
![0,0,3606210349,0],
![0,166498832823,179539878,1741694186],
vx0,
vx0,
vx0,
vx0,
![0,0,137874225258,0],
vx0,
vx0,
vx0,
![3287079956022,184193828750,0,146543483],
![24504346821001,430303340729,0,0],
vx0,
![19225733788960,322219398085,7238516335,0],
![25364812578040,295783229922,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx12
  | some i => match i.val with
    | 1 => ![635935335966,51513373214,12004901658,249721137]
    | 3 => ![585363826943,51513284008,11046669177,249721434]
    | 4 => ![585363826943,51513284008,11046669175,249721434]
    | 5 => ![2458921017599,120120238504,22681078243,428171741]
    | 7 => vx12
    | 9 => vx12
    | 10 => vx12
    | 12 => ![2139620769599,120120238504,24425078103,545284144]
    | 13 => vx12
    | 15 => ![2934299073599,120120238504,22681078243,428171741]
    | 16 => ![4947002097599,141805677460,32386751263,352393383]
    | 17 => ![2215789662099,120120238504,22681078243,428171741]
    | 18 => vx12
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt0,rt0,rt2,rt1,rt1,rt0,rt227,rt1,rt2,rt2,rt1,rt1,rt7,rt6,rt0,rt0,rt2,rt2,(149357599,1770373),(60356052,4586723),(122414854,2195145),(202474654,1264246),rt642,rt643] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt322,rt322,rt322,rt271,rt271,rt271,rt322,rt271,rt271,rt271,rt322,rt271,(125801217,2130127),rt644,rt644,rt642,rt643],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt1,rt7,rt2,rt1,rt190,rt1,rt111,rt1,rt2,rt2,rt1,rt1,rt0,rt0,rt1,rt1,rt0,rt2,rt645,rt646,rt647,rt648,rt381,rt382] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt222,rt222,rt222,rt165,rt165,rt165,rt222,rt165,rt165,rt165,rt222,rt165,rt649,rt383,rt383,rt381,rt382],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt0,rt0,rt1,rt0,rt1,rt0,rt111,rt7,rt2,rt1,rt7,rt1,rt1,rt0,rt1,rt0,rt2,rt1,rt645,rt646,rt647,rt648,rt381,rt382] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt222,rt222,rt222,rt165,rt165,rt165,rt222,rt165,rt165,rt165,rt222,rt165,rt649,rt383,rt383,rt381,rt382],
quote90 12055 120119401129 3802197733 208083213 1231389 0 0 [rt0,rt0,rt2,rt2,rt1,rt7,rt0,rt18,rt0,rt2,rt2,rt6,rt2,rt1,rt0,rt0,rt7,rt6,rt7,(181271953,1439854),(66011801,4180089),(124626982,2152672),rt1,rt650,rt651] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt2,rt652,rt6,rt272,rt272,rt272,rt652,rt272,rt272,rt272,rt0,rt272,(137589600,1938807),rt108,rt108,rt650,rt651],
quote90 12055 120119401129 4112741628 208083213 1231389 0 0 [rt2,rt1,rt6,rt2,rt0,rt0,rt1,rt18,rt6,rt0,rt2,rt0,rt6,rt2,rt1,rt2,rt1,rt6,rt0,rt294,rt295,rt296,rt496,rt192,rt193] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt75,rt2,rt2,rt39,rt39,rt39,rt75,rt39,rt39,rt39,rt75,rt39,rt297,rt108,rt108,rt192,rt193],
quote90 12055 120119401129 3756965054 208083213 1231389 0 0 [rt0,rt1,rt0,rt1,rt1,rt88,rt0,rt18,rt37,rt0,rt0,rt1,rt6,rt1,rt0,rt1,rt1,rt2,rt2,rt294,rt295,rt296,rt1,rt192,rt193] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt75,rt75,rt75,rt39,rt39,rt39,rt75,rt39,rt39,rt39,rt75,rt39,rt297,rt108,rt108,rt192,rt193],
quote90 12055 120119401129 4271407205 208083213 1231389 0 0 [rt0,rt1,rt0,rt0,rt0,rt2,rt7,rt18,rt37,rt37,rt2,rt7,rt2,rt7,rt7,rt0,rt0,rt1,rt0,rt294,rt295,rt296,rt496,rt192,rt193] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt75,rt75,rt75,rt39,rt39,rt39,rt75,rt39,rt39,rt39,rt75,rt39,rt297,rt108,rt108,rt192,rt193],
quote90 12055 120119401129 3544132756 224083216 1141036 0 0 [rt6,rt15,rt2,rt24,rt2,rt1,rt2,rt392,rt7,rt24,rt6,rt6,rt15,rt0,rt15,rt0,rt24,rt24,rt15,(162697187,1618040),(62720047,4408145),(123339481,2177392),(206313917,1241380),rt653,rt654] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt15,rt47,rt15,rt273,rt273,rt273,rt6,rt273,rt273,rt273,rt2,rt273,(130728535,2042126),rt108,rt108,rt653,rt654],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt1,rt0,rt6,rt0,rt0,rt88,rt7,rt18,rt0,rt1,rt1,rt1,rt0,rt7,rt0,rt1,rt0,rt0,rt1,rt294,rt295,rt296,rt1,rt192,rt193] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt75,rt75,rt75,rt39,rt39,rt39,rt75,rt39,rt39,rt39,rt75,rt39,rt297,rt108,rt108,rt192,rt193],
quote90 12055 120119401129 3413699054 208083213 1231389 0 0 [rt0,rt7,rt1,rt0,rt1,rt7,rt0,rt18,rt0,rt7,rt1,rt7,rt0,rt2,rt7,rt2,rt1,rt1,rt1,(208926291,1226628),(70912606,3883111),(126543829,2115868),rt1,rt655,rt656] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt497,rt497,rt1,rt274,rt274,rt274,rt1,rt274,rt274,rt274,rt497,rt274,(147804437,1788110),rt108,rt108,rt655,rt656],
quote90 0 141804887835 0 202924386 1260521 0 0 [rt6,rt0,rt15,rt2,rt0,rt7,rt1,(221827008,1153777),rt0,rt6,rt2,rt0,rt6,rt0,rt2,rt0,rt0,rt0,rt1,rt1,(91662122,2975063),(134659567,1982930),(215330534,1190463),rt657,rt658] [rt0,rt0,rt0,rt0,rt0,rt0,rt0,rt0,rt1,rt0,rt0,rt275,rt275,rt275,rt0,rt275,rt275,rt275,rt6,rt275,(191053030,1358844),rt659,rt659,rt657,rt658],
quote90 12055 120119401129 4040594620 208083213 1231389 0 0 [rt6,rt0,rt0,rt0,rt0,rt88,rt7,rt18,rt7,rt2,rt1,rt7,rt2,rt7,rt0,rt0,rt2,rt0,rt0,(167128187,1567440),(63505293,4352863),(123646613,2171495),rt496,rt660,rt661] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt323,rt323,rt323,rt276,rt276,rt276,rt323,rt276,rt276,rt276,rt323,rt276,(132365238,2017480),rt108,rt108,rt660,rt661],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt0,rt6,rt0,rt1,rt7,rt7,rt7,rt18,rt37,rt6,rt2,rt1,rt2,rt7,rt0,rt1,rt0,rt0,rt0,rt294,rt295,rt296,rt0,rt192,rt193] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt75,rt75,rt75,rt39,rt39,rt39,rt75,rt39,rt39,rt39,rt75,rt39,rt297,rt108,rt108,rt192,rt193],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt24,rt2,rt24,rt15,rt0,rt7,rt0,rt18,rt2,rt1,rt298,rt1,rt6,rt0,rt1,rt0,rt0,rt0,rt1,rt294,rt295,rt296,rt1,rt192,rt193] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt6,rt6,rt6,rt39,rt39,rt39,rt15,rt39,rt39,rt39,rt6,rt39,rt297,rt108,rt108,rt192,rt193]]
private theorem success : checkAll pk2_4_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_4_0_0_0 lg mn ≤ 127558101424075764 := by decide +kernel
theorem cert : Cert pk2_4_0_0_0 vx1 127558101424075764 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_4_0_0_0 127558101424075764 ≤ 130704674530613935 := by decide +kernel
end pk2_4_0_0_0_v

namespace pk2_4_4_0_0_v
private def lg : Ledger := ⟨vx1,vx13,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![987743905315,63530363055,30710738538,0],
vx0,
![0,346574519568,0,0],
![0,0,0,1813755457],
vx0,
![0,0,133209095059,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3271742198476,0,0,0],
![23997922259001,424683284677,0,0],
vx0,
![19142108896460,603698591058,0,0],
![25329636574541,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1608657345968,110083972066,21087696701,462457558]
  | some i => match i.val with
    | 1 => ![635935335964,51513266661,12004901506,249721136]
    | 3 => ![585363813338,51513307612,11046669174,249721190]
    | 4 => ![585363813338,51513307612,11046669174,249721190]
    | 5 => ![1909629010958,110083972066,21087697116,462457558]
    | 7 => vx52
    | 9 => vx52
    | 10 => vx52
    | 12 => ![1608657345968,110083972066,22247152440,545284144]
    | 13 => vx52
    | 15 => ![2408055398541,110083972066,21087697116,462457558]
    | 16 => ![3642749347207,149333445798,36598015956,370883973]
    | 17 => ![1800332005208,110083972066,21087697116,462457558]
    | 18 => ![1608657345968,110083972066,21087696701,462457558]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt1,rt0,rt1,rt0,rt330,rt2,rt279,rt1,rt7,rt0,rt0,rt0,rt1,rt7,rt2,rt2,rt2,rt0,(142148537,1870154),(58920366,4700227),(119811281,2245133),(207586458,1234194),(145441655,1820564),(151089497,1750596)] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt662,rt662,rt662,rt414,rt414,rt414,rt662,rt414,rt414,rt414,rt2,rt414,(122808791,2187581),rt498,rt498,(145441655,1820564),(151089497,1750596)],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt37,rt7,rt1,rt0,rt1,rt225,rt1,rt173,rt2,rt7,rt0,rt1,rt1,rt0,rt37,rt2,rt1,rt0,rt0,(139206634,1914456),(58399012,4741445),(119607364,2249049),(206501257,1240322),rt663,rt664] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt324,rt324,rt324,rt277,rt277,rt277,rt324,rt277,rt277,rt277,rt324,rt277,(121722124,2208445),rt498,rt498,rt663,rt664],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt6,rt0,rt2,rt2,rt1,rt7,rt173,rt2,rt7,rt7,rt1,rt1,rt1,rt7,rt6,rt1,rt0,rt0,(139206634,1914456),(58399012,4741445),(119607364,2249049),rt1,rt663,rt664] [rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt11,rt324,rt324,rt324,rt277,rt277,rt277,rt324,rt277,rt277,rt277,rt324,rt277,(121722124,2208445),rt498,rt498,rt663,rt664],
quote90 12055 110083071808 4253300247 193465038 1338867 0 0 [rt0,rt0,rt6,rt1,rt1,rt40,rt0,rt27,rt0,rt1,rt0,rt1,rt2,rt0,rt0,rt0,rt7,rt1,rt7,(168549900,1551205),(63599123,4346258),(121641278,2209997),rt415,(146792730,1800218),(152013813,1740040)] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,(199901530,1285557),rt0,rt2,rt416,rt416,rt416,rt0,rt416,rt416,rt416,rt6,rt416,(132560809,2014534),rt141,rt141,(146792730,1800218),(152013813,1740040)],
quote90 12055 110083071808 4538875574 193465038 1338867 0 0 [rt1,rt0,rt2,rt0,rt1,rt40,rt0,rt27,rt2,rt2,rt1,rt1,rt2,rt0,rt6,rt0,rt7,rt2,rt2,rt550,rt417,rt418,rt415,rt141,rt278] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt0,rt226,rt83,rt83,rt83,rt2,rt83,rt83,rt83,rt0,rt83,rt419,rt141,rt141,rt141,rt278],
quote90 12055 110083071808 4211704398 193465038 1338867 0 0 [rt0,rt1,rt2,rt1,rt2,rt40,rt2,rt27,rt1,rt37,rt2,rt0,rt0,rt1,rt1,rt0,rt6,rt6,rt1,rt550,rt417,rt418,rt415,rt141,rt278] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt226,rt226,rt226,rt83,rt83,rt83,rt0,rt83,rt83,rt83,rt6,rt83,rt419,rt141,rt141,rt141,rt278],
quote90 12055 110083071808 4684784010 193465038 1338867 0 0 [rt6,rt6,rt0,rt0,rt0,rt40,rt1,rt27,rt1,rt37,rt2,rt2,rt0,rt0,rt7,rt2,rt1,rt0,rt0,rt550,rt417,rt418,rt415,rt141,rt278] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt226,rt226,rt226,rt83,rt83,rt83,rt0,rt83,rt83,rt83,rt226,rt83,rt419,rt141,rt141,rt141,rt278],
quote90 12055 110083071808 4015984393 204102246 1253870 0 0 [rt6,rt47,rt24,rt6,rt15,rt1,rt2,rt280,rt2,rt6,rt15,rt0,rt2,rt6,rt6,rt2,rt89,rt24,rt6,rt24,rt417,rt418,(210834566,1215852),rt141,rt278] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt47,rt6,rt6,rt83,rt83,rt83,rt15,rt83,rt83,rt83,rt2,rt83,rt419,rt141,rt141,rt141,rt278],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt1,rt0,rt1,rt1,rt0,rt40,rt7,rt27,rt0,rt7,rt2,rt0,rt1,rt0,rt7,rt0,rt0,rt0,rt1,rt550,rt417,rt418,rt415,rt141,rt278] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt226,rt226,rt226,rt83,rt83,rt83,rt226,rt83,rt83,rt83,rt0,rt83,rt419,rt141,rt141,rt141,rt278],
quote90 12055 110083071808 3896037913 170456489 1529432 0 0 [rt2,rt0,rt0,rt1,rt2,rt40,rt0,rt27,rt0,rt7,rt1,rt0,rt0,rt1,rt7,rt0,rt6,rt2,rt1,(197545042,1305075),(68737540,4010430),(123651062,2171410),rt415,(147416090,1792545),(153028938,1728448)] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,(234290001,1083397),rt1,rt1,rt420,rt420,rt420,rt1,rt420,rt420,rt420,rt0,rt420,(143270906,1853253),rt141,rt141,(147416090,1792545),(153028938,1728448)],
quote90 0 149332657326 0 202924386 1260521 0 0 [rt2,rt0,rt0,rt6,rt6,rt7,rt2,rt7,rt2,rt7,rt0,rt0,rt0,rt0,rt7,rt6,rt0,rt0,rt0,rt7,(81466343,3362024),(128629667,2075820),(227086960,1124073),(151952208,1740744),(155543590,1699732)] [rt384,rt384,rt384,rt384,rt384,rt384,rt384,rt384,rt7,rt7,rt7,rt421,rt421,rt421,(319476552,749128),rt421,rt421,rt421,rt0,rt421,(169801781,1536909),(159775048,1651410),(159775048,1651410),(151952208,1740744),(155543590,1699732)],
quote90 12055 110083071808 4472529381 193465038 1338867 0 0 [rt2,rt0,rt1,rt0,rt2,rt40,rt0,rt27,rt1,rt2,rt2,rt2,rt0,rt2,rt0,rt7,rt1,rt1,rt1,(162191728,1623812),(62472350,4425583),(121200565,2218459),rt415,(146467354,1805118),(151791212,1742582)] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt0,rt0,(192360688,1348013),rt422,rt422,rt422,rt2,rt422,rt422,rt422,rt2,rt422,(130212256,2049901),rt141,rt141,(146467354,1805118),(151791212,1742582)],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt2,rt0,rt1,rt2,rt1,rt40,rt7,rt27,rt0,rt1,rt0,rt0,rt0,rt2,rt7,rt1,rt1,rt0,rt0,rt550,rt417,rt418,rt1,rt141,rt278] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt226,rt226,rt226,rt83,rt83,rt83,rt226,rt83,rt83,rt83,rt226,rt83,rt419,rt141,rt141,rt141,rt278],
quote90 12055 110083071808 4771976060 193465038 1338867 0 0 [rt15,rt15,rt15,rt24,rt1,rt40,rt1,rt27,rt0,rt0,rt15,rt2,rt47,rt2,rt1,rt0,rt0,rt0,rt1,rt2,rt417,rt418,rt1,rt141,rt278] [rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt4,rt6,rt226,rt226,rt83,rt83,rt83,rt0,rt83,rt83,rt83,rt0,rt83,rt419,rt141,rt141,rt141,rt278]]
private theorem success : checkAll pk2_4_4_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_4_4_0_0 lg mn ≤ 117491948999055607 := by decide +kernel
theorem cert : Cert pk2_4_4_0_0 vx1 117491948999055607 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_4_4_0_0 117491948999055607 ≤ 120638522105593778 := by decide +kernel
end pk2_4_4_0_0_v

namespace pk2_5_0_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![657143989378,39488128049,16090199083,0],
vx0,
![0,0,3606210349,0],
![0,166498832823,179539878,1741694186],
vx0,
vx0,
vx0,
vx0,
![0,0,137874225258,0],
vx0,
vx0,
vx0,
![3287079956022,184193828750,0,146543483],
![24504346821001,430303340729,0,0],
vx0,
![19225733788960,322219398085,7238516335,0],
![25364812578040,295783229922,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx12
  | some i => match i.val with
    | 1 => ![635935335966,51513373214,12004901658,249721137]
    | 3 => ![585363826943,51513284008,11046669177,249721434]
    | 4 => ![585363826943,51513284008,11046669175,249721434]
    | 5 => ![2458921017599,120120238504,22681078243,428171741]
    | 7 => vx12
    | 9 => vx12
    | 10 => vx12
    | 12 => ![2139620769599,120120238504,24425078103,545284144]
    | 13 => vx12
    | 15 => ![2934299073599,120120238504,22681078243,428171741]
    | 16 => ![4947002097599,141805677460,32386751263,352393383]
    | 17 => ![2215789662099,120120238504,22681078243,428171741]
    | 18 => vx12
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt0,rt0,rt2,rt1,rt1,rt0,rt227,rt1,rt2,rt2,rt1,rt1,rt7,rt6,rt0,rt0,rt2,rt2,(149357599,1770373),(60356052,4586723),(122414854,2195145),(202474654,1264246),rt642,rt643] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt322,rt322,rt322,rt271,rt271,rt271,rt322,rt271,rt271,rt271,rt322,rt271,(125801217,2130127),rt644,rt644,rt642,rt643],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt1,rt7,rt2,rt1,rt190,rt1,rt111,rt1,rt2,rt2,rt1,rt1,rt0,rt0,rt1,rt1,rt0,rt2,rt645,rt646,rt647,rt648,rt381,rt382] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt222,rt222,rt222,rt165,rt165,rt165,rt222,rt165,rt165,rt165,rt222,rt165,rt649,rt383,rt383,rt381,rt382],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt7,rt0,rt0,rt1,rt0,rt1,rt0,rt111,rt7,rt2,rt1,rt7,rt1,rt1,rt0,rt1,rt0,rt2,rt1,rt645,rt646,rt647,rt648,rt381,rt382] [rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt8,rt222,rt222,rt222,rt165,rt165,rt165,rt222,rt165,rt165,rt165,rt222,rt165,rt649,rt383,rt383,rt381,rt382],
quote90 12055 120119401129 3802197733 208083213 1231389 0 0 [rt0,rt0,rt2,rt2,rt1,rt7,rt0,rt18,rt0,rt2,rt2,rt6,rt2,rt1,rt0,rt0,rt7,rt6,rt7,(181271953,1439854),(66011801,4180089),(124626982,2152672),rt1,rt650,rt651] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt2,rt652,rt6,rt272,rt272,rt272,rt652,rt272,rt272,rt272,rt0,rt272,(137589600,1938807),rt108,rt108,rt650,rt651],
quote90 12055 120119401129 4112741628 208083213 1231389 0 0 [rt2,rt1,rt6,rt2,rt0,rt0,rt1,rt18,rt6,rt0,rt2,rt0,rt6,rt2,rt1,rt2,rt1,rt6,rt0,rt294,rt295,rt296,rt496,rt192,rt193] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt75,rt2,rt2,rt39,rt39,rt39,rt75,rt39,rt39,rt39,rt75,rt39,rt297,rt108,rt108,rt192,rt193],
quote90 12055 120119401129 3756965054 208083213 1231389 0 0 [rt0,rt1,rt0,rt1,rt1,rt88,rt0,rt18,rt37,rt0,rt0,rt1,rt6,rt1,rt0,rt1,rt1,rt2,rt2,rt294,rt295,rt296,rt1,rt192,rt193] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt75,rt75,rt75,rt39,rt39,rt39,rt75,rt39,rt39,rt39,rt75,rt39,rt297,rt108,rt108,rt192,rt193],
quote90 12055 120119401129 4271407205 208083213 1231389 0 0 [rt0,rt1,rt0,rt0,rt0,rt2,rt7,rt18,rt37,rt37,rt2,rt7,rt2,rt7,rt7,rt0,rt0,rt1,rt0,rt294,rt295,rt296,rt496,rt192,rt193] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt75,rt75,rt75,rt39,rt39,rt39,rt75,rt39,rt39,rt39,rt75,rt39,rt297,rt108,rt108,rt192,rt193],
quote90 12055 120119401129 3544132756 224083216 1141036 0 0 [rt6,rt15,rt2,rt24,rt2,rt1,rt2,rt392,rt7,rt24,rt6,rt6,rt15,rt0,rt15,rt0,rt24,rt24,rt15,(162697187,1618040),(62720047,4408145),(123339481,2177392),(206313917,1241380),rt653,rt654] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt15,rt47,rt15,rt273,rt273,rt273,rt6,rt273,rt273,rt273,rt2,rt273,(130728535,2042126),rt108,rt108,rt653,rt654],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt1,rt0,rt6,rt0,rt0,rt88,rt7,rt18,rt0,rt1,rt1,rt1,rt0,rt7,rt0,rt1,rt0,rt0,rt1,rt294,rt295,rt296,rt1,rt192,rt193] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt75,rt75,rt75,rt39,rt39,rt39,rt75,rt39,rt39,rt39,rt75,rt39,rt297,rt108,rt108,rt192,rt193],
quote90 12055 120119401129 3413699054 208083213 1231389 0 0 [rt0,rt7,rt1,rt0,rt1,rt7,rt0,rt18,rt0,rt7,rt1,rt7,rt0,rt2,rt7,rt2,rt1,rt1,rt1,(208926291,1226628),(70912606,3883111),(126543829,2115868),rt1,rt655,rt656] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt497,rt497,rt1,rt274,rt274,rt274,rt1,rt274,rt274,rt274,rt497,rt274,(147804437,1788110),rt108,rt108,rt655,rt656],
quote90 0 141804887835 0 202924386 1260521 0 0 [rt6,rt0,rt15,rt2,rt0,rt7,rt1,(221827008,1153777),rt0,rt6,rt2,rt0,rt6,rt0,rt2,rt0,rt0,rt0,rt1,rt1,(91662122,2975063),(134659567,1982930),(215330534,1190463),rt657,rt658] [rt0,rt0,rt0,rt0,rt0,rt0,rt0,rt0,rt1,rt0,rt0,rt275,rt275,rt275,rt0,rt275,rt275,rt275,rt6,rt275,(191053030,1358844),rt659,rt659,rt657,rt658],
quote90 12055 120119401129 4040594620 208083213 1231389 0 0 [rt6,rt0,rt0,rt0,rt0,rt88,rt7,rt18,rt7,rt2,rt1,rt7,rt2,rt7,rt0,rt0,rt2,rt0,rt0,(167128187,1567440),(63505293,4352863),(123646613,2171495),rt496,rt660,rt661] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt323,rt323,rt323,rt276,rt276,rt276,rt323,rt276,rt276,rt276,rt323,rt276,(132365238,2017480),rt108,rt108,rt660,rt661],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt0,rt6,rt0,rt1,rt7,rt7,rt7,rt18,rt37,rt6,rt2,rt1,rt2,rt7,rt0,rt1,rt0,rt0,rt0,rt294,rt295,rt296,rt0,rt192,rt193] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt75,rt75,rt75,rt39,rt39,rt39,rt75,rt39,rt39,rt39,rt75,rt39,rt297,rt108,rt108,rt192,rt193],
quote90 12055 120119401129 4366222676 208083213 1231389 0 0 [rt24,rt2,rt24,rt15,rt0,rt7,rt0,rt18,rt2,rt1,rt298,rt1,rt6,rt0,rt1,rt0,rt0,rt0,rt1,rt294,rt295,rt296,rt1,rt192,rt193] [rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt3,rt75,rt75,rt75,rt39,rt39,rt39,rt75,rt39,rt39,rt39,rt75,rt39,rt297,rt108,rt108,rt192,rt193]]
private theorem success : checkAll pk2_5_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_5_0_0_0 lg mn ≤ 123977617013540550 := by decide +kernel
theorem cert : Cert pk2_5_0_0_0 vx1 123977617013540550 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_5_0_0_0 123977617013540550 ≤ 126972814426905177 := by decide +kernel
end pk2_5_0_0_0_v
end
end Band78A1.Early80

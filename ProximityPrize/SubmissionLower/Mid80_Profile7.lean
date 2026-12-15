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
def pk2_29_1_1_0 : Profile := ⟨HS311, ML657, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_29_1_1_0_seedTab (i : ℕ) : Mass := ML596.getD i (fun _ => 0)
private theorem pk2_29_1_1_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_1_1_0.cutWeight 0) i k = pk2_29_1_1_0_seedTab i k := running_eq_table_fast 25 (pk2_29_1_1_0.cutWeight 0) pk2_29_1_1_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_1_1_0_seedLimit_eq : pk2_29_1_1_0.seedLimit = (2697530045276530367 / 2328314625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_1_1_0.cutWeight 0) pk2_29_1_1_0.history pk2_29_1_1_0_seedTab pk2_29_1_1_0_seedRun]; decide +kernel
private def pk2_29_1_1_0_pointTab (i : ℕ) : Mass := ML597.getD i (fun _ => 0)
private theorem pk2_29_1_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_1_1_0.cutWeight 2) i k = pk2_29_1_1_0_pointTab i k := running_eq_table_fast 25 (pk2_29_1_1_0.cutWeight 2) pk2_29_1_1_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_1_1_0_pointLimit_eq : pk2_29_1_1_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_1_1_0.cutWeight 2) (fun _ => pk2_29_1_1_0.initialMass) pk2_29_1_1_0_pointTab pk2_29_1_1_0_pointRun]; decide +kernel
theorem pk2_29_1_1_0_valid : pk2_29_1_1_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_1_1_0 W212 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_1_1_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_1_1_0

section Prof_pk2_29_21_0_0
def pk2_29_21_0_0 : Profile := ⟨HS312, ML658, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_29_21_0_0_seedTab (i : ℕ) : Mass := ML659.getD i (fun _ => 0)
private theorem pk2_29_21_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_21_0_0.cutWeight 0) i k = pk2_29_21_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_21_0_0.cutWeight 0) pk2_29_21_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_21_0_0_seedLimit_eq : pk2_29_21_0_0.seedLimit = (2539117580228022662 / 2328314625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_21_0_0.cutWeight 0) pk2_29_21_0_0.history pk2_29_21_0_0_seedTab pk2_29_21_0_0_seedRun]; decide +kernel
private def pk2_29_21_0_0_pointTab (i : ℕ) : Mass := ML660.getD i (fun _ => 0)
private theorem pk2_29_21_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_21_0_0.cutWeight 2) i k = pk2_29_21_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_21_0_0.cutWeight 2) pk2_29_21_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_21_0_0_pointLimit_eq : pk2_29_21_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_21_0_0.cutWeight 2) (fun _ => pk2_29_21_0_0.initialMass) pk2_29_21_0_0_pointTab pk2_29_21_0_0_pointRun]; decide +kernel
theorem pk2_29_21_0_0_valid : pk2_29_21_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_21_0_0 W219 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_21_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_21_0_0

section Prof_pk2_29_21_5_0
def pk2_29_21_5_0 : Profile := ⟨HS313, ML661, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_29_21_5_0_seedTab (i : ℕ) : Mass := ML611.getD i (fun _ => 0)
private theorem pk2_29_21_5_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_21_5_0.cutWeight 0) i k = pk2_29_21_5_0_seedTab i k := running_eq_table_fast 25 (pk2_29_21_5_0.cutWeight 0) pk2_29_21_5_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_21_5_0_seedLimit_eq : pk2_29_21_5_0.seedLimit = (466278193132966744 / 465662925 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_21_5_0.cutWeight 0) pk2_29_21_5_0.history pk2_29_21_5_0_seedTab pk2_29_21_5_0_seedRun]; decide +kernel
private def pk2_29_21_5_0_pointTab (i : ℕ) : Mass := ML612.getD i (fun _ => 0)
private theorem pk2_29_21_5_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_21_5_0.cutWeight 2) i k = pk2_29_21_5_0_pointTab i k := running_eq_table_fast 25 (pk2_29_21_5_0.cutWeight 2) pk2_29_21_5_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_21_5_0_pointLimit_eq : pk2_29_21_5_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_21_5_0.cutWeight 2) (fun _ => pk2_29_21_5_0.initialMass) pk2_29_21_5_0_pointTab pk2_29_21_5_0_pointRun]; decide +kernel
theorem pk2_29_21_5_0_valid : pk2_29_21_5_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_21_5_0 W220 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_21_5_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_21_5_0

section Prof_pk2_29_24_0_0
def pk2_29_24_0_0 : Profile := ⟨HS314, ML662, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_29_24_0_0_seedTab (i : ℕ) : Mass := ML614.getD i (fun _ => 0)
private theorem pk2_29_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_0_0.cutWeight 0) i k = pk2_29_24_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_24_0_0.cutWeight 0) pk2_29_24_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_24_0_0_seedLimit_eq : pk2_29_24_0_0.seedLimit = (56265987460102662457 / 48894607125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_0_0.cutWeight 0) pk2_29_24_0_0.history pk2_29_24_0_0_seedTab pk2_29_24_0_0_seedRun]; decide +kernel
private def pk2_29_24_0_0_pointTab (i : ℕ) : Mass := ML615.getD i (fun _ => 0)
private theorem pk2_29_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_0_0.cutWeight 2) i k = pk2_29_24_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_24_0_0.cutWeight 2) pk2_29_24_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_24_0_0_pointLimit_eq : pk2_29_24_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_0_0.cutWeight 2) (fun _ => pk2_29_24_0_0.initialMass) pk2_29_24_0_0_pointTab pk2_29_24_0_0_pointRun]; decide +kernel
theorem pk2_29_24_0_0_valid : pk2_29_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_24_0_0 W221 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_24_0_0

section Prof_pk2_29_24_16_0
def pk2_29_24_16_0 : Profile := ⟨HS315, ML663, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_29_24_16_0_seedTab (i : ℕ) : Mass := ML664.getD i (fun _ => 0)
private theorem pk2_29_24_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_16_0.cutWeight 0) i k = pk2_29_24_16_0_seedTab i k := running_eq_table_fast 25 (pk2_29_24_16_0.cutWeight 0) pk2_29_24_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_24_16_0_seedLimit_eq : pk2_29_24_16_0.seedLimit = (56265987460102662457 / 48894607125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_16_0.cutWeight 0) pk2_29_24_16_0.history pk2_29_24_16_0_seedTab pk2_29_24_16_0_seedRun]; decide +kernel
private def pk2_29_24_16_0_pointTab (i : ℕ) : Mass := ML665.getD i (fun _ => 0)
private theorem pk2_29_24_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_16_0.cutWeight 2) i k = pk2_29_24_16_0_pointTab i k := running_eq_table_fast 25 (pk2_29_24_16_0.cutWeight 2) pk2_29_24_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_24_16_0_pointLimit_eq : pk2_29_24_16_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_16_0.cutWeight 2) (fun _ => pk2_29_24_16_0.initialMass) pk2_29_24_16_0_pointTab pk2_29_24_16_0_pointRun]; decide +kernel
theorem pk2_29_24_16_0_valid : pk2_29_24_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_24_16_0 W222 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_24_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_24_16_0

section Prof_pk2_29_24_24_0
def pk2_29_24_24_0 : Profile := ⟨HS316, ML666, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_29_24_24_0_seedTab (i : ℕ) : Mass := ML617.getD i (fun _ => 0)
private theorem pk2_29_24_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_24_0.cutWeight 0) i k = pk2_29_24_24_0_seedTab i k := running_eq_table_fast 25 (pk2_29_24_24_0.cutWeight 0) pk2_29_24_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_24_24_0_seedLimit_eq : pk2_29_24_24_0.seedLimit = (7864805221929127226 / 6984943875 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_24_0.cutWeight 0) pk2_29_24_24_0.history pk2_29_24_24_0_seedTab pk2_29_24_24_0_seedRun]; decide +kernel
private def pk2_29_24_24_0_pointTab (i : ℕ) : Mass := ML618.getD i (fun _ => 0)
private theorem pk2_29_24_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_24_0.cutWeight 2) i k = pk2_29_24_24_0_pointTab i k := running_eq_table_fast 25 (pk2_29_24_24_0.cutWeight 2) pk2_29_24_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_24_24_0_pointLimit_eq : pk2_29_24_24_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_24_0.cutWeight 2) (fun _ => pk2_29_24_24_0.initialMass) pk2_29_24_24_0_pointTab pk2_29_24_24_0_pointRun]; decide +kernel
theorem pk2_29_24_24_0_valid : pk2_29_24_24_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_24_24_0 W223 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_24_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_24_24_0

section Prof_pk2_29_24_8_0
def pk2_29_24_8_0 : Profile := ⟨HS317, ML667, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_29_24_8_0_seedTab (i : ℕ) : Mass := ML620.getD i (fun _ => 0)
private theorem pk2_29_24_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_8_0.cutWeight 0) i k = pk2_29_24_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_24_8_0.cutWeight 0) pk2_29_24_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_24_8_0_seedLimit_eq : pk2_29_24_8_0.seedLimit = (23594852298283681678 / 20954831625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_8_0.cutWeight 0) pk2_29_24_8_0.history pk2_29_24_8_0_seedTab pk2_29_24_8_0_seedRun]; decide +kernel
private def pk2_29_24_8_0_pointTab (i : ℕ) : Mass := ML621.getD i (fun _ => 0)
private theorem pk2_29_24_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_8_0.cutWeight 2) i k = pk2_29_24_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_24_8_0.cutWeight 2) pk2_29_24_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_24_8_0_pointLimit_eq : pk2_29_24_8_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_8_0.cutWeight 2) (fun _ => pk2_29_24_8_0.initialMass) pk2_29_24_8_0_pointTab pk2_29_24_8_0_pointRun]; decide +kernel
theorem pk2_29_24_8_0_valid : pk2_29_24_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_24_8_0 W224 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_24_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_24_8_0

section Prof_pk2_29_25_0_0
def pk2_29_25_0_0 : Profile := ⟨HS318, ML668, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_29_25_0_0_seedTab (i : ℕ) : Mass := ML614.getD i (fun _ => 0)
private theorem pk2_29_25_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_0_0.cutWeight 0) i k = pk2_29_25_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_25_0_0.cutWeight 0) pk2_29_25_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_25_0_0_seedLimit_eq : pk2_29_25_0_0.seedLimit = (55841652874070350957 / 48894607125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_0_0.cutWeight 0) pk2_29_25_0_0.history pk2_29_25_0_0_seedTab pk2_29_25_0_0_seedRun]; decide +kernel
private def pk2_29_25_0_0_pointTab (i : ℕ) : Mass := ML615.getD i (fun _ => 0)
private theorem pk2_29_25_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_0_0.cutWeight 2) i k = pk2_29_25_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_25_0_0.cutWeight 2) pk2_29_25_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_25_0_0_pointLimit_eq : pk2_29_25_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_0_0.cutWeight 2) (fun _ => pk2_29_25_0_0.initialMass) pk2_29_25_0_0_pointTab pk2_29_25_0_0_pointRun]; decide +kernel
theorem pk2_29_25_0_0_valid : pk2_29_25_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_25_0_0 W221 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_25_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_25_0_0

section Prof_pk2_29_25_16_0
def pk2_29_25_16_0 : Profile := ⟨HS319, ML669, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_29_25_16_0_seedTab (i : ℕ) : Mass := ML664.getD i (fun _ => 0)
private theorem pk2_29_25_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_16_0.cutWeight 0) i k = pk2_29_25_16_0_seedTab i k := running_eq_table_fast 25 (pk2_29_25_16_0.cutWeight 0) pk2_29_25_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_25_16_0_seedLimit_eq : pk2_29_25_16_0.seedLimit = (55841652874070350957 / 48894607125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_16_0.cutWeight 0) pk2_29_25_16_0.history pk2_29_25_16_0_seedTab pk2_29_25_16_0_seedRun]; decide +kernel
private def pk2_29_25_16_0_pointTab (i : ℕ) : Mass := ML665.getD i (fun _ => 0)
private theorem pk2_29_25_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_16_0.cutWeight 2) i k = pk2_29_25_16_0_pointTab i k := running_eq_table_fast 25 (pk2_29_25_16_0.cutWeight 2) pk2_29_25_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_25_16_0_pointLimit_eq : pk2_29_25_16_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_16_0.cutWeight 2) (fun _ => pk2_29_25_16_0.initialMass) pk2_29_25_16_0_pointTab pk2_29_25_16_0_pointRun]; decide +kernel
theorem pk2_29_25_16_0_valid : pk2_29_25_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_25_16_0 W222 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_25_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_25_16_0

section Prof_pk2_29_25_1_0
def pk2_29_25_1_0 : Profile := ⟨HS320, ML670, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_29_25_1_0_seedTab (i : ℕ) : Mass := ML614.getD i (fun _ => 0)
private theorem pk2_29_25_1_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_1_0.cutWeight 0) i k = pk2_29_25_1_0_seedTab i k := running_eq_table_fast 25 (pk2_29_25_1_0.cutWeight 0) pk2_29_25_1_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_25_1_0_seedLimit_eq : pk2_29_25_1_0.seedLimit = (55551229468982989957 / 48894607125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_1_0.cutWeight 0) pk2_29_25_1_0.history pk2_29_25_1_0_seedTab pk2_29_25_1_0_seedRun]; decide +kernel
private def pk2_29_25_1_0_pointTab (i : ℕ) : Mass := ML615.getD i (fun _ => 0)
private theorem pk2_29_25_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_1_0.cutWeight 2) i k = pk2_29_25_1_0_pointTab i k := running_eq_table_fast 25 (pk2_29_25_1_0.cutWeight 2) pk2_29_25_1_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_25_1_0_pointLimit_eq : pk2_29_25_1_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_1_0.cutWeight 2) (fun _ => pk2_29_25_1_0.initialMass) pk2_29_25_1_0_pointTab pk2_29_25_1_0_pointRun]; decide +kernel
theorem pk2_29_25_1_0_valid : pk2_29_25_1_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_25_1_0 W221 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_25_1_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_25_1_0

section Prof_pk2_29_25_24_0
def pk2_29_25_24_0 : Profile := ⟨HS321, ML671, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_29_25_24_0_seedTab (i : ℕ) : Mass := ML617.getD i (fun _ => 0)
private theorem pk2_29_25_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_24_0.cutWeight 0) i k = pk2_29_25_24_0_seedTab i k := running_eq_table_fast 25 (pk2_29_25_24_0.cutWeight 0) pk2_29_25_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_25_24_0_seedLimit_eq : pk2_29_25_24_0.seedLimit = (7804185995353082726 / 6984943875 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_24_0.cutWeight 0) pk2_29_25_24_0.history pk2_29_25_24_0_seedTab pk2_29_25_24_0_seedRun]; decide +kernel
private def pk2_29_25_24_0_pointTab (i : ℕ) : Mass := ML618.getD i (fun _ => 0)
private theorem pk2_29_25_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_24_0.cutWeight 2) i k = pk2_29_25_24_0_pointTab i k := running_eq_table_fast 25 (pk2_29_25_24_0.cutWeight 2) pk2_29_25_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_25_24_0_pointLimit_eq : pk2_29_25_24_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_24_0.cutWeight 2) (fun _ => pk2_29_25_24_0.initialMass) pk2_29_25_24_0_pointTab pk2_29_25_24_0_pointRun]; decide +kernel
theorem pk2_29_25_24_0_valid : pk2_29_25_24_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_25_24_0 W223 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_25_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_25_24_0

section Prof_pk2_29_25_25_0
def pk2_29_25_25_0 : Profile := ⟨HS322, ML672, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_29_25_25_0_seedTab (i : ℕ) : Mass := ML617.getD i (fun _ => 0)
private theorem pk2_29_25_25_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_25_0.cutWeight 0) i k = pk2_29_25_25_0_seedTab i k := running_eq_table_fast 25 (pk2_29_25_25_0.cutWeight 0) pk2_29_25_25_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_25_25_0_seedLimit_eq : pk2_29_25_25_0.seedLimit = (7762696937483459726 / 6984943875 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_25_0.cutWeight 0) pk2_29_25_25_0.history pk2_29_25_25_0_seedTab pk2_29_25_25_0_seedRun]; decide +kernel
private def pk2_29_25_25_0_pointTab (i : ℕ) : Mass := ML618.getD i (fun _ => 0)
private theorem pk2_29_25_25_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_25_0.cutWeight 2) i k = pk2_29_25_25_0_pointTab i k := running_eq_table_fast 25 (pk2_29_25_25_0.cutWeight 2) pk2_29_25_25_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_25_25_0_pointLimit_eq : pk2_29_25_25_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_25_0.cutWeight 2) (fun _ => pk2_29_25_25_0.initialMass) pk2_29_25_25_0_pointTab pk2_29_25_25_0_pointRun]; decide +kernel
theorem pk2_29_25_25_0_valid : pk2_29_25_25_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_25_25_0 W223 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_25_25_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_25_25_0

section Prof_pk2_29_25_8_0
def pk2_29_25_8_0 : Profile := ⟨HS323, ML673, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_29_25_8_0_seedTab (i : ℕ) : Mass := ML620.getD i (fun _ => 0)
private theorem pk2_29_25_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_8_0.cutWeight 0) i k = pk2_29_25_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_25_8_0.cutWeight 0) pk2_29_25_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_25_8_0_seedLimit_eq : pk2_29_25_8_0.seedLimit = (23412994618555548178 / 20954831625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_8_0.cutWeight 0) pk2_29_25_8_0.history pk2_29_25_8_0_seedTab pk2_29_25_8_0_seedRun]; decide +kernel
private def pk2_29_25_8_0_pointTab (i : ℕ) : Mass := ML621.getD i (fun _ => 0)
private theorem pk2_29_25_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_8_0.cutWeight 2) i k = pk2_29_25_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_25_8_0.cutWeight 2) pk2_29_25_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_25_8_0_pointLimit_eq : pk2_29_25_8_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_8_0.cutWeight 2) (fun _ => pk2_29_25_8_0.initialMass) pk2_29_25_8_0_pointTab pk2_29_25_8_0_pointRun]; decide +kernel
theorem pk2_29_25_8_0_valid : pk2_29_25_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_25_8_0 W224 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_25_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_25_8_0

section Prof_pk2_29_28_12_0
def pk2_29_28_12_0 : Profile := ⟨HS324, ML674, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_29_28_12_0_seedTab (i : ℕ) : Mass := ML623.getD i (fun _ => 0)
private theorem pk2_29_28_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_28_12_0.cutWeight 0) i k = pk2_29_28_12_0_seedTab i k := running_eq_table_fast 25 (pk2_29_28_12_0.cutWeight 0) pk2_29_28_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_28_12_0_seedLimit_eq : pk2_29_28_12_0.seedLimit = (312301547411975567 / 322382025 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_28_12_0.cutWeight 0) pk2_29_28_12_0.history pk2_29_28_12_0_seedTab pk2_29_28_12_0_seedRun]; decide +kernel
private def pk2_29_28_12_0_pointTab (i : ℕ) : Mass := ML624.getD i (fun _ => 0)
private theorem pk2_29_28_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_28_12_0.cutWeight 2) i k = pk2_29_28_12_0_pointTab i k := running_eq_table_fast 25 (pk2_29_28_12_0.cutWeight 2) pk2_29_28_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_28_12_0_pointLimit_eq : pk2_29_28_12_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_28_12_0.cutWeight 2) (fun _ => pk2_29_28_12_0.initialMass) pk2_29_28_12_0_pointTab pk2_29_28_12_0_pointRun]; decide +kernel
theorem pk2_29_28_12_0_valid : pk2_29_28_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_28_12_0 W207 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_28_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_28_12_0

section Prof_pk2_29_28_4_0
def pk2_29_28_4_0 : Profile := ⟨HS325, ML675, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_29_28_4_0_seedTab (i : ℕ) : Mass := ML676.getD i (fun _ => 0)
private theorem pk2_29_28_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_28_4_0.cutWeight 0) i k = pk2_29_28_4_0_seedTab i k := running_eq_table_fast 25 (pk2_29_28_4_0.cutWeight 0) pk2_29_28_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_28_4_0_seedLimit_eq : pk2_29_28_4_0.seedLimit = (747339489050108198 / 752224725 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_28_4_0.cutWeight 0) pk2_29_28_4_0.history pk2_29_28_4_0_seedTab pk2_29_28_4_0_seedRun]; decide +kernel
private def pk2_29_28_4_0_pointTab (i : ℕ) : Mass := ML677.getD i (fun _ => 0)
private theorem pk2_29_28_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_28_4_0.cutWeight 2) i k = pk2_29_28_4_0_pointTab i k := running_eq_table_fast 25 (pk2_29_28_4_0.cutWeight 2) pk2_29_28_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_28_4_0_pointLimit_eq : pk2_29_28_4_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_28_4_0.cutWeight 2) (fun _ => pk2_29_28_4_0.initialMass) pk2_29_28_4_0_pointTab pk2_29_28_4_0_pointRun]; decide +kernel
theorem pk2_29_28_4_0_valid : pk2_29_28_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_28_4_0 W225 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_28_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_28_4_0

section Prof_pk2_29_28_8_0
def pk2_29_28_8_0 : Profile := ⟨HS326, ML678, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_29_28_8_0_seedTab (i : ℕ) : Mass := ML679.getD i (fun _ => 0)
private theorem pk2_29_28_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_28_8_0.cutWeight 0) i k = pk2_29_28_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_28_8_0.cutWeight 0) pk2_29_28_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_28_8_0_seedLimit_eq : pk2_29_28_8_0.seedLimit = (1695744072249095641 / 1611910125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_28_8_0.cutWeight 0) pk2_29_28_8_0.history pk2_29_28_8_0_seedTab pk2_29_28_8_0_seedRun]; decide +kernel
private def pk2_29_28_8_0_pointTab (i : ℕ) : Mass := ML680.getD i (fun _ => 0)
private theorem pk2_29_28_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_28_8_0.cutWeight 2) i k = pk2_29_28_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_28_8_0.cutWeight 2) pk2_29_28_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_28_8_0_pointLimit_eq : pk2_29_28_8_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_28_8_0.cutWeight 2) (fun _ => pk2_29_28_8_0.initialMass) pk2_29_28_8_0_pointTab pk2_29_28_8_0_pointRun]; decide +kernel
theorem pk2_29_28_8_0_valid : pk2_29_28_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_28_8_0 W226 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_28_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_28_8_0

section Prof_pk2_29_29_0_0
def pk2_29_29_0_0 : Profile := ⟨HS327, ML681, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_29_29_0_0_seedTab (i : ℕ) : Mass := ML682.getD i (fun _ => 0)
private theorem pk2_29_29_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_0_0.cutWeight 0) i k = pk2_29_29_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_0_0.cutWeight 0) pk2_29_29_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_0_0_seedLimit_eq : pk2_29_29_0_0.seedLimit = (4017274438689563704 / 3761123625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_0_0.cutWeight 0) pk2_29_29_0_0.history pk2_29_29_0_0_seedTab pk2_29_29_0_0_seedRun]; decide +kernel
private def pk2_29_29_0_0_pointTab (i : ℕ) : Mass := ML683.getD i (fun _ => 0)
private theorem pk2_29_29_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_0_0.cutWeight 2) i k = pk2_29_29_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_0_0.cutWeight 2) pk2_29_29_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_0_0_pointLimit_eq : pk2_29_29_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_0_0.cutWeight 2) (fun _ => pk2_29_29_0_0.initialMass) pk2_29_29_0_0_pointTab pk2_29_29_0_0_pointRun]; decide +kernel
theorem pk2_29_29_0_0_valid : pk2_29_29_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_0_0 W227 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_0_0

section Prof_pk2_29_29_12_0
def pk2_29_29_12_0 : Profile := ⟨HS328, ML684, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_29_29_12_0_seedTab (i : ℕ) : Mass := ML623.getD i (fun _ => 0)
private theorem pk2_29_29_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_12_0.cutWeight 0) i k = pk2_29_29_12_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_12_0.cutWeight 0) pk2_29_29_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_12_0_seedLimit_eq : pk2_29_29_12_0.seedLimit = (309503736954619667 / 322382025 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_12_0.cutWeight 0) pk2_29_29_12_0.history pk2_29_29_12_0_seedTab pk2_29_29_12_0_seedRun]; decide +kernel
private def pk2_29_29_12_0_pointTab (i : ℕ) : Mass := ML624.getD i (fun _ => 0)
private theorem pk2_29_29_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_12_0.cutWeight 2) i k = pk2_29_29_12_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_12_0.cutWeight 2) pk2_29_29_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_12_0_pointLimit_eq : pk2_29_29_12_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_12_0.cutWeight 2) (fun _ => pk2_29_29_12_0.initialMass) pk2_29_29_12_0_pointTab pk2_29_29_12_0_pointRun]; decide +kernel
theorem pk2_29_29_12_0_valid : pk2_29_29_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_12_0 W228 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_12_0

section Prof_pk2_29_29_13_0
def pk2_29_29_13_0 : Profile := ⟨HS329, ML685, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_29_29_13_0_seedTab (i : ℕ) : Mass := ML623.getD i (fun _ => 0)
private theorem pk2_29_29_13_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_13_0.cutWeight 0) i k = pk2_29_29_13_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_13_0.cutWeight 0) pk2_29_29_13_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_13_0_seedLimit_eq : pk2_29_29_13_0.seedLimit = (307588857360637067 / 322382025 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_13_0.cutWeight 0) pk2_29_29_13_0.history pk2_29_29_13_0_seedTab pk2_29_29_13_0_seedRun]; decide +kernel
private def pk2_29_29_13_0_pointTab (i : ℕ) : Mass := ML624.getD i (fun _ => 0)
private theorem pk2_29_29_13_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_13_0.cutWeight 2) i k = pk2_29_29_13_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_13_0.cutWeight 2) pk2_29_29_13_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_13_0_pointLimit_eq : pk2_29_29_13_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_13_0.cutWeight 2) (fun _ => pk2_29_29_13_0.initialMass) pk2_29_29_13_0_pointTab pk2_29_29_13_0_pointRun]; decide +kernel
theorem pk2_29_29_13_0_valid : pk2_29_29_13_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_13_0 W228 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_13_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_13_0

section Prof_pk2_29_29_16_0
def pk2_29_29_16_0 : Profile := ⟨HS330, ML686, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_29_29_16_0_seedTab (i : ℕ) : Mass := ML687.getD i (fun _ => 0)
private theorem pk2_29_29_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_16_0.cutWeight 0) i k = pk2_29_29_16_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_16_0.cutWeight 0) pk2_29_29_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_16_0_seedLimit_eq : pk2_29_29_16_0.seedLimit = (4017274438689563704 / 3761123625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_16_0.cutWeight 0) pk2_29_29_16_0.history pk2_29_29_16_0_seedTab pk2_29_29_16_0_seedRun]; decide +kernel
private def pk2_29_29_16_0_pointTab (i : ℕ) : Mass := ML688.getD i (fun _ => 0)
private theorem pk2_29_29_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_16_0.cutWeight 2) i k = pk2_29_29_16_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_16_0.cutWeight 2) pk2_29_29_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_16_0_pointLimit_eq : pk2_29_29_16_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_16_0.cutWeight 2) (fun _ => pk2_29_29_16_0.initialMass) pk2_29_29_16_0_pointTab pk2_29_29_16_0_pointRun]; decide +kernel
theorem pk2_29_29_16_0_valid : pk2_29_29_16_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_16_0 W229 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_16_0

section Prof_pk2_29_29_17_0
def pk2_29_29_17_0 : Profile := ⟨HS331, ML689, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_29_29_17_0_seedTab (i : ℕ) : Mass := ML687.getD i (fun _ => 0)
private theorem pk2_29_29_17_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_17_0.cutWeight 0) i k = pk2_29_29_17_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_17_0.cutWeight 0) pk2_29_29_17_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_17_0_seedLimit_eq : pk2_29_29_17_0.seedLimit = (3994934176759766704 / 3761123625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_17_0.cutWeight 0) pk2_29_29_17_0.history pk2_29_29_17_0_seedTab pk2_29_29_17_0_seedRun]; decide +kernel
private def pk2_29_29_17_0_pointTab (i : ℕ) : Mass := ML688.getD i (fun _ => 0)
private theorem pk2_29_29_17_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_17_0.cutWeight 2) i k = pk2_29_29_17_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_17_0.cutWeight 2) pk2_29_29_17_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_17_0_pointLimit_eq : pk2_29_29_17_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_17_0.cutWeight 2) (fun _ => pk2_29_29_17_0.initialMass) pk2_29_29_17_0_pointTab pk2_29_29_17_0_pointRun]; decide +kernel
theorem pk2_29_29_17_0_valid : pk2_29_29_17_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_17_0 W229 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_17_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_17_0

section Prof_pk2_29_29_1_0
def pk2_29_29_1_0 : Profile := ⟨HS332, ML690, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_29_29_1_0_seedTab (i : ℕ) : Mass := ML682.getD i (fun _ => 0)
private theorem pk2_29_29_1_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_1_0.cutWeight 0) i k = pk2_29_29_1_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_1_0.cutWeight 0) pk2_29_29_1_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_1_0_seedLimit_eq : pk2_29_29_1_0.seedLimit = (3994934176759766704 / 3761123625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_1_0.cutWeight 0) pk2_29_29_1_0.history pk2_29_29_1_0_seedTab pk2_29_29_1_0_seedRun]; decide +kernel
private def pk2_29_29_1_0_pointTab (i : ℕ) : Mass := ML683.getD i (fun _ => 0)
private theorem pk2_29_29_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_1_0.cutWeight 2) i k = pk2_29_29_1_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_1_0.cutWeight 2) pk2_29_29_1_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_1_0_pointLimit_eq : pk2_29_29_1_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_1_0.cutWeight 2) (fun _ => pk2_29_29_1_0.initialMass) pk2_29_29_1_0_pointTab pk2_29_29_1_0_pointRun]; decide +kernel
theorem pk2_29_29_1_0_valid : pk2_29_29_1_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_1_0 W227 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_1_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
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
def pk2_29_29_20_0 : Profile := ⟨HS333, ML691, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_29_29_20_0_seedTab (i : ℕ) : Mass := ML692.getD i (fun _ => 0)
private theorem pk2_29_29_20_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_20_0.cutWeight 0) i k = pk2_29_29_20_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_20_0.cutWeight 0) pk2_29_29_20_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_20_0_seedLimit_eq : pk2_29_29_20_0.seedLimit = (740811264649611098 / 752224725 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_20_0.cutWeight 0) pk2_29_29_20_0.history pk2_29_29_20_0_seedTab pk2_29_29_20_0_seedRun]; decide +kernel
private def pk2_29_29_20_0_pointTab (i : ℕ) : Mass := ML693.getD i (fun _ => 0)
private theorem pk2_29_29_20_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_20_0.cutWeight 2) i k = pk2_29_29_20_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_20_0.cutWeight 2) pk2_29_29_20_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_20_0_pointLimit_eq : pk2_29_29_20_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_20_0.cutWeight 2) (fun _ => pk2_29_29_20_0.initialMass) pk2_29_29_20_0_pointTab pk2_29_29_20_0_pointRun]; decide +kernel
theorem pk2_29_29_20_0_valid : pk2_29_29_20_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_20_0 W230 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_20_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_20_0

section Prof_pk2_29_29_21_0
def pk2_29_29_21_0 : Profile := ⟨HS334, ML694, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_29_29_21_0_seedTab (i : ℕ) : Mass := ML692.getD i (fun _ => 0)
private theorem pk2_29_29_21_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_21_0.cutWeight 0) i k = pk2_29_29_21_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_21_0.cutWeight 0) pk2_29_29_21_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_21_0_seedLimit_eq : pk2_29_29_21_0.seedLimit = (736343212263651698 / 752224725 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_21_0.cutWeight 0) pk2_29_29_21_0.history pk2_29_29_21_0_seedTab pk2_29_29_21_0_seedRun]; decide +kernel
private def pk2_29_29_21_0_pointTab (i : ℕ) : Mass := ML693.getD i (fun _ => 0)
private theorem pk2_29_29_21_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_21_0.cutWeight 2) i k = pk2_29_29_21_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_21_0.cutWeight 2) pk2_29_29_21_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_21_0_pointLimit_eq : pk2_29_29_21_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_21_0.cutWeight 2) (fun _ => pk2_29_29_21_0.initialMass) pk2_29_29_21_0_pointTab pk2_29_29_21_0_pointRun]; decide +kernel
theorem pk2_29_29_21_0_valid : pk2_29_29_21_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_21_0 W230 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_21_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_21_0

section Prof_pk2_29_29_24_0
def pk2_29_29_24_0 : Profile := ⟨HS335, ML695, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_29_29_24_0_seedTab (i : ℕ) : Mass := ML626.getD i (fun _ => 0)
private theorem pk2_29_29_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_24_0.cutWeight 0) i k = pk2_29_29_24_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_24_0.cutWeight 0) pk2_29_29_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_24_0_seedLimit_eq : pk2_29_29_24_0.seedLimit = (560573810949072047 / 537303375 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_24_0.cutWeight 0) pk2_29_29_24_0.history pk2_29_29_24_0_seedTab pk2_29_29_24_0_seedRun]; decide +kernel
private def pk2_29_29_24_0_pointTab (i : ℕ) : Mass := ML627.getD i (fun _ => 0)
private theorem pk2_29_29_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_24_0.cutWeight 2) i k = pk2_29_29_24_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_24_0.cutWeight 2) pk2_29_29_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_24_0_pointLimit_eq : pk2_29_29_24_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_24_0.cutWeight 2) (fun _ => pk2_29_29_24_0.initialMass) pk2_29_29_24_0_pointTab pk2_29_29_24_0_pointRun]; decide +kernel
theorem pk2_29_29_24_0_valid : pk2_29_29_24_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_24_0 W208 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_24_0

section Prof_pk2_29_29_25_0
def pk2_29_29_25_0 : Profile := ⟨HS336, ML696, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_29_29_25_0_seedTab (i : ℕ) : Mass := ML626.getD i (fun _ => 0)
private theorem pk2_29_29_25_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_25_0.cutWeight 0) i k = pk2_29_29_25_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_25_0.cutWeight 0) pk2_29_29_25_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_25_0_seedLimit_eq : pk2_29_29_25_0.seedLimit = (557382344959101047 / 537303375 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_25_0.cutWeight 0) pk2_29_29_25_0.history pk2_29_29_25_0_seedTab pk2_29_29_25_0_seedRun]; decide +kernel
private def pk2_29_29_25_0_pointTab (i : ℕ) : Mass := ML627.getD i (fun _ => 0)
private theorem pk2_29_29_25_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_25_0.cutWeight 2) i k = pk2_29_29_25_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_25_0.cutWeight 2) pk2_29_29_25_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_25_0_pointLimit_eq : pk2_29_29_25_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_25_0.cutWeight 2) (fun _ => pk2_29_29_25_0.initialMass) pk2_29_29_25_0_pointTab pk2_29_29_25_0_pointRun]; decide +kernel
theorem pk2_29_29_25_0_valid : pk2_29_29_25_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_25_0 W208 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_25_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_25_0

section Prof_pk2_29_29_28_0
def pk2_29_29_28_0 : Profile := ⟨HS337, ML697, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_29_29_28_0_seedTab (i : ℕ) : Mass := ML629.getD i (fun _ => 0)
private theorem pk2_29_29_28_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_28_0.cutWeight 0) i k = pk2_29_29_28_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_28_0.cutWeight 0) pk2_29_29_28_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_28_0_seedLimit_eq : pk2_29_29_28_0.seedLimit = (103165673177199889 / 107460675 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_28_0.cutWeight 0) pk2_29_29_28_0.history pk2_29_29_28_0_seedTab pk2_29_29_28_0_seedRun]; decide +kernel
private def pk2_29_29_28_0_pointTab (i : ℕ) : Mass := ML630.getD i (fun _ => 0)
private theorem pk2_29_29_28_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_28_0.cutWeight 2) i k = pk2_29_29_28_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_28_0.cutWeight 2) pk2_29_29_28_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_28_0_pointLimit_eq : pk2_29_29_28_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_28_0.cutWeight 2) (fun _ => pk2_29_29_28_0.initialMass) pk2_29_29_28_0_pointTab pk2_29_29_28_0_pointRun]; decide +kernel
theorem pk2_29_29_28_0_valid : pk2_29_29_28_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_28_0 W231 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_28_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_28_0

section Prof_pk2_29_29_29_0
def pk2_29_29_29_0 : Profile := ⟨HS338, ML698, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_29_29_29_0_seedTab (i : ℕ) : Mass := ML629.getD i (fun _ => 0)
private theorem pk2_29_29_29_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_29_0.cutWeight 0) i k = pk2_29_29_29_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_29_0.cutWeight 0) pk2_29_29_29_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_29_0_seedLimit_eq : pk2_29_29_29_0.seedLimit = (102527379979205689 / 107460675 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_29_0.cutWeight 0) pk2_29_29_29_0.history pk2_29_29_29_0_seedTab pk2_29_29_29_0_seedRun]; decide +kernel
private def pk2_29_29_29_0_pointTab (i : ℕ) : Mass := ML630.getD i (fun _ => 0)
private theorem pk2_29_29_29_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_29_0.cutWeight 2) i k = pk2_29_29_29_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_29_0.cutWeight 2) pk2_29_29_29_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_29_0_pointLimit_eq : pk2_29_29_29_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_29_0.cutWeight 2) (fun _ => pk2_29_29_29_0.initialMass) pk2_29_29_29_0_pointTab pk2_29_29_29_0_pointRun]; decide +kernel
theorem pk2_29_29_29_0_valid : pk2_29_29_29_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_29_0 W231 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_29_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_29_0

section Prof_pk2_29_29_4_0
def pk2_29_29_4_0 : Profile := ⟨HS339, ML699, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_29_29_4_0_seedTab (i : ℕ) : Mass := ML676.getD i (fun _ => 0)
private theorem pk2_29_29_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_4_0.cutWeight 0) i k = pk2_29_29_4_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_4_0.cutWeight 0) pk2_29_29_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_4_0_seedLimit_eq : pk2_29_29_4_0.seedLimit = (740811264649611098 / 752224725 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_4_0.cutWeight 0) pk2_29_29_4_0.history pk2_29_29_4_0_seedTab pk2_29_29_4_0_seedRun]; decide +kernel
private def pk2_29_29_4_0_pointTab (i : ℕ) : Mass := ML677.getD i (fun _ => 0)
private theorem pk2_29_29_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_4_0.cutWeight 2) i k = pk2_29_29_4_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_4_0.cutWeight 2) pk2_29_29_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_4_0_pointLimit_eq : pk2_29_29_4_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_4_0.cutWeight 2) (fun _ => pk2_29_29_4_0.initialMass) pk2_29_29_4_0_pointTab pk2_29_29_4_0_pointRun]; decide +kernel
theorem pk2_29_29_4_0_valid : pk2_29_29_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_4_0 W232 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_4_0

section Prof_pk2_29_29_5_0
def pk2_29_29_5_0 : Profile := ⟨HS340, ML700, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_29_29_5_0_seedTab (i : ℕ) : Mass := ML676.getD i (fun _ => 0)
private theorem pk2_29_29_5_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_5_0.cutWeight 0) i k = pk2_29_29_5_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_5_0.cutWeight 0) pk2_29_29_5_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_5_0_seedLimit_eq : pk2_29_29_5_0.seedLimit = (736343212263651698 / 752224725 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_5_0.cutWeight 0) pk2_29_29_5_0.history pk2_29_29_5_0_seedTab pk2_29_29_5_0_seedRun]; decide +kernel
private def pk2_29_29_5_0_pointTab (i : ℕ) : Mass := ML677.getD i (fun _ => 0)
private theorem pk2_29_29_5_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_5_0.cutWeight 2) i k = pk2_29_29_5_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_5_0.cutWeight 2) pk2_29_29_5_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_5_0_pointLimit_eq : pk2_29_29_5_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_5_0.cutWeight 2) (fun _ => pk2_29_29_5_0.initialMass) pk2_29_29_5_0_pointTab pk2_29_29_5_0_pointRun]; decide +kernel
theorem pk2_29_29_5_0_valid : pk2_29_29_5_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_5_0 W232 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_5_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_5_0

section Prof_pk2_29_29_8_0
def pk2_29_29_8_0 : Profile := ⟨HS341, ML701, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_29_29_8_0_seedTab (i : ℕ) : Mass := ML679.getD i (fun _ => 0)
private theorem pk2_29_29_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_8_0.cutWeight 0) i k = pk2_29_29_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_8_0.cutWeight 0) pk2_29_29_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_8_0_seedLimit_eq : pk2_29_29_8_0.seedLimit = (1681755019962316141 / 1611910125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_8_0.cutWeight 0) pk2_29_29_8_0.history pk2_29_29_8_0_seedTab pk2_29_29_8_0_seedRun]; decide +kernel
private def pk2_29_29_8_0_pointTab (i : ℕ) : Mass := ML680.getD i (fun _ => 0)
private theorem pk2_29_29_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_8_0.cutWeight 2) i k = pk2_29_29_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_8_0.cutWeight 2) pk2_29_29_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_8_0_pointLimit_eq : pk2_29_29_8_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_8_0.cutWeight 2) (fun _ => pk2_29_29_8_0.initialMass) pk2_29_29_8_0_pointTab pk2_29_29_8_0_pointRun]; decide +kernel
theorem pk2_29_29_8_0_valid : pk2_29_29_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_8_0 W226 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_8_0

section Prof_pk2_29_29_9_0
def pk2_29_29_9_0 : Profile := ⟨HS342, ML702, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_29_29_9_0_seedTab (i : ℕ) : Mass := ML679.getD i (fun _ => 0)
private theorem pk2_29_29_9_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_9_0.cutWeight 0) i k = pk2_29_29_9_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_9_0.cutWeight 0) pk2_29_29_9_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_9_0_seedLimit_eq : pk2_29_29_9_0.seedLimit = (1672180621992403141 / 1611910125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_9_0.cutWeight 0) pk2_29_29_9_0.history pk2_29_29_9_0_seedTab pk2_29_29_9_0_seedRun]; decide +kernel
private def pk2_29_29_9_0_pointTab (i : ℕ) : Mass := ML680.getD i (fun _ => 0)
private theorem pk2_29_29_9_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_9_0.cutWeight 2) i k = pk2_29_29_9_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_9_0.cutWeight 2) pk2_29_29_9_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_9_0_pointLimit_eq : pk2_29_29_9_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_9_0.cutWeight 2) (fun _ => pk2_29_29_9_0.initialMass) pk2_29_29_9_0_pointTab pk2_29_29_9_0_pointRun]; decide +kernel
theorem pk2_29_29_9_0_valid : pk2_29_29_9_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_9_0 W226 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_9_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_9_0

section Prof_pk2_29_4_0_0
def pk2_29_4_0_0 : Profile := ⟨HS343, ML703, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_29_4_0_0_seedTab (i : ℕ) : Mass := ML704.getD i (fun _ => 0)
private theorem pk2_29_4_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_4_0_0.cutWeight 0) i k = pk2_29_4_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_4_0_0.cutWeight 0) pk2_29_4_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_4_0_0_seedLimit_eq : pk2_29_4_0_0.seedLimit = (2559323989086704162 / 2328314625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_4_0_0.cutWeight 0) pk2_29_4_0_0.history pk2_29_4_0_0_seedTab pk2_29_4_0_0_seedRun]; decide +kernel
private def pk2_29_4_0_0_pointTab (i : ℕ) : Mass := ML705.getD i (fun _ => 0)
private theorem pk2_29_4_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_4_0_0.cutWeight 2) i k = pk2_29_4_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_4_0_0.cutWeight 2) pk2_29_4_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_4_0_0_pointLimit_eq : pk2_29_4_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_4_0_0.cutWeight 2) (fun _ => pk2_29_4_0_0.initialMass) pk2_29_4_0_0_pointTab pk2_29_4_0_0_pointRun]; decide +kernel
theorem pk2_29_4_0_0_valid : pk2_29_4_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_4_0_0 W233 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_4_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_4_0_0

section Prof_pk2_29_4_4_0
def pk2_29_4_4_0 : Profile := ⟨HS344, ML706, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_29_4_4_0_seedTab (i : ℕ) : Mass := ML707.getD i (fun _ => 0)
private theorem pk2_29_4_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_4_4_0.cutWeight 0) i k = pk2_29_4_4_0_seedTab i k := running_eq_table_fast 25 (pk2_29_4_4_0.cutWeight 0) pk2_29_4_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_4_4_0_seedLimit_eq : pk2_29_4_4_0.seedLimit = (473085412096011244 / 465662925 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_4_4_0.cutWeight 0) pk2_29_4_4_0.history pk2_29_4_4_0_seedTab pk2_29_4_4_0_seedRun]; decide +kernel
private def pk2_29_4_4_0_pointTab (i : ℕ) : Mass := ML708.getD i (fun _ => 0)
private theorem pk2_29_4_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_4_4_0.cutWeight 2) i k = pk2_29_4_4_0_pointTab i k := running_eq_table_fast 25 (pk2_29_4_4_0.cutWeight 2) pk2_29_4_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_4_4_0_pointLimit_eq : pk2_29_4_4_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_4_4_0.cutWeight 2) (fun _ => pk2_29_4_4_0.initialMass) pk2_29_4_4_0_pointTab pk2_29_4_4_0_pointRun]; decide +kernel
theorem pk2_29_4_4_0_valid : pk2_29_4_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_4_4_0 W234 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_4_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_4_4_0

section Prof_pk2_29_5_0_0
def pk2_29_5_0_0 : Profile := ⟨HS345, ML709, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_29_5_0_0_seedTab (i : ℕ) : Mass := ML704.getD i (fun _ => 0)
private theorem pk2_29_5_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_5_0_0.cutWeight 0) i k = pk2_29_5_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_5_0_0.cutWeight 0) pk2_29_5_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_5_0_0_seedLimit_eq : pk2_29_5_0_0.seedLimit = (2539117580228022662 / 2328314625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_5_0_0.cutWeight 0) pk2_29_5_0_0.history pk2_29_5_0_0_seedTab pk2_29_5_0_0_seedRun]; decide +kernel
private def pk2_29_5_0_0_pointTab (i : ℕ) : Mass := ML705.getD i (fun _ => 0)
private theorem pk2_29_5_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_5_0_0.cutWeight 2) i k = pk2_29_5_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_5_0_0.cutWeight 2) pk2_29_5_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_5_0_0_pointLimit_eq : pk2_29_5_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_5_0_0.cutWeight 2) (fun _ => pk2_29_5_0_0.initialMass) pk2_29_5_0_0_pointTab pk2_29_5_0_0_pointRun]; decide +kernel
theorem pk2_29_5_0_0_valid : pk2_29_5_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_5_0_0 W233 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_5_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_5_0_0

section Prof_pk2_29_5_4_0
def pk2_29_5_4_0 : Profile := ⟨HS346, ML710, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_29_5_4_0_seedTab (i : ℕ) : Mass := ML707.getD i (fun _ => 0)
private theorem pk2_29_5_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_5_4_0.cutWeight 0) i k = pk2_29_5_4_0_seedTab i k := running_eq_table_fast 25 (pk2_29_5_4_0.cutWeight 0) pk2_29_5_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_5_4_0_seedLimit_eq : pk2_29_5_4_0.seedLimit = (469044130324274944 / 465662925 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_5_4_0.cutWeight 0) pk2_29_5_4_0.history pk2_29_5_4_0_seedTab pk2_29_5_4_0_seedRun]; decide +kernel
private def pk2_29_5_4_0_pointTab (i : ℕ) : Mass := ML708.getD i (fun _ => 0)
private theorem pk2_29_5_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_5_4_0.cutWeight 2) i k = pk2_29_5_4_0_pointTab i k := running_eq_table_fast 25 (pk2_29_5_4_0.cutWeight 2) pk2_29_5_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_5_4_0_pointLimit_eq : pk2_29_5_4_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_5_4_0.cutWeight 2) (fun _ => pk2_29_5_4_0.initialMass) pk2_29_5_4_0_pointTab pk2_29_5_4_0_pointRun]; decide +kernel
theorem pk2_29_5_4_0_valid : pk2_29_5_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_5_4_0 W235 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_5_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_5_4_0

section Prof_pk2_29_8_0_0
def pk2_29_8_0_0 : Profile := ⟨HS347, ML711, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_29_8_0_0_seedTab (i : ℕ) : Mass := ML632.getD i (fun _ => 0)
private theorem pk2_29_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_8_0_0.cutWeight 0) i k = pk2_29_8_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_8_0_0.cutWeight 0) pk2_29_8_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_8_0_0_seedLimit_eq : pk2_29_8_0_0.seedLimit = (56265987460102662457 / 48894607125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_8_0_0.cutWeight 0) pk2_29_8_0_0.history pk2_29_8_0_0_seedTab pk2_29_8_0_0_seedRun]; decide +kernel
private def pk2_29_8_0_0_pointTab (i : ℕ) : Mass := ML633.getD i (fun _ => 0)
private theorem pk2_29_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_8_0_0.cutWeight 2) i k = pk2_29_8_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_8_0_0.cutWeight 2) pk2_29_8_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_8_0_0_pointLimit_eq : pk2_29_8_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_8_0_0.cutWeight 2) (fun _ => pk2_29_8_0_0.initialMass) pk2_29_8_0_0_pointTab pk2_29_8_0_0_pointRun]; decide +kernel
theorem pk2_29_8_0_0_valid : pk2_29_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_8_0_0 W236 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_8_0_0

section Prof_pk2_29_8_8_0
def pk2_29_8_8_0 : Profile := ⟨HS348, ML712, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_29_8_8_0_seedTab (i : ℕ) : Mass := ML635.getD i (fun _ => 0)
private theorem pk2_29_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_8_8_0.cutWeight 0) i k = pk2_29_8_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_8_8_0.cutWeight 0) pk2_29_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_8_8_0_seedLimit_eq : pk2_29_8_8_0.seedLimit = (23620956683955331678 / 20954831625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_8_8_0.cutWeight 0) pk2_29_8_8_0.history pk2_29_8_8_0_seedTab pk2_29_8_8_0_seedRun]; decide +kernel
private def pk2_29_8_8_0_pointTab (i : ℕ) : Mass := ML636.getD i (fun _ => 0)
private theorem pk2_29_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_8_8_0.cutWeight 2) i k = pk2_29_8_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_8_8_0.cutWeight 2) pk2_29_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_8_8_0_pointLimit_eq : pk2_29_8_8_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_8_8_0.cutWeight 2) (fun _ => pk2_29_8_8_0.initialMass) pk2_29_8_8_0_pointTab pk2_29_8_8_0_pointRun]; decide +kernel
theorem pk2_29_8_8_0_valid : pk2_29_8_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_8_8_0 W237 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_8_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_8_8_0

section Prof_pk2_29_9_0_0
def pk2_29_9_0_0 : Profile := ⟨HS349, ML713, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_29_9_0_0_seedTab (i : ℕ) : Mass := ML632.getD i (fun _ => 0)
private theorem pk2_29_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_9_0_0.cutWeight 0) i k = pk2_29_9_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_9_0_0.cutWeight 0) pk2_29_9_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_9_0_0_seedLimit_eq : pk2_29_9_0_0.seedLimit = (55841652874070350957 / 48894607125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_9_0_0.cutWeight 0) pk2_29_9_0_0.history pk2_29_9_0_0_seedTab pk2_29_9_0_0_seedRun]; decide +kernel
private def pk2_29_9_0_0_pointTab (i : ℕ) : Mass := ML633.getD i (fun _ => 0)
private theorem pk2_29_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_9_0_0.cutWeight 2) i k = pk2_29_9_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_9_0_0.cutWeight 2) pk2_29_9_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_9_0_0_pointLimit_eq : pk2_29_9_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_9_0_0.cutWeight 2) (fun _ => pk2_29_9_0_0.initialMass) pk2_29_9_0_0_pointTab pk2_29_9_0_0_pointRun]; decide +kernel
theorem pk2_29_9_0_0_valid : pk2_29_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_9_0_0 W236 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_9_0_0

section Prof_pk2_29_9_1_0
def pk2_29_9_1_0 : Profile := ⟨HS350, ML714, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_29_9_1_0_seedTab (i : ℕ) : Mass := ML632.getD i (fun _ => 0)
private theorem pk2_29_9_1_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_9_1_0.cutWeight 0) i k = pk2_29_9_1_0_seedTab i k := running_eq_table_fast 25 (pk2_29_9_1_0.cutWeight 0) pk2_29_9_1_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_9_1_0_seedLimit_eq : pk2_29_9_1_0.seedLimit = (55551229468982989957 / 48894607125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_9_1_0.cutWeight 0) pk2_29_9_1_0.history pk2_29_9_1_0_seedTab pk2_29_9_1_0_seedRun]; decide +kernel
private def pk2_29_9_1_0_pointTab (i : ℕ) : Mass := ML633.getD i (fun _ => 0)
private theorem pk2_29_9_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_9_1_0.cutWeight 2) i k = pk2_29_9_1_0_pointTab i k := running_eq_table_fast 25 (pk2_29_9_1_0.cutWeight 2) pk2_29_9_1_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_9_1_0_pointLimit_eq : pk2_29_9_1_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_9_1_0.cutWeight 2) (fun _ => pk2_29_9_1_0.initialMass) pk2_29_9_1_0_pointTab pk2_29_9_1_0_pointRun]; decide +kernel
theorem pk2_29_9_1_0_valid : pk2_29_9_1_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_9_1_0 W236 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_9_1_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_9_1_0

section Prof_pk2_29_9_8_0
def pk2_29_9_8_0 : Profile := ⟨HS351, ML715, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_29_9_8_0_seedTab (i : ℕ) : Mass := ML635.getD i (fun _ => 0)
private theorem pk2_29_9_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_9_8_0.cutWeight 0) i k = pk2_29_9_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_9_8_0.cutWeight 0) pk2_29_9_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_9_8_0_seedLimit_eq : pk2_29_9_8_0.seedLimit = (23439099004227198178 / 20954831625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_9_8_0.cutWeight 0) pk2_29_9_8_0.history pk2_29_9_8_0_seedTab pk2_29_9_8_0_seedRun]; decide +kernel
private def pk2_29_9_8_0_pointTab (i : ℕ) : Mass := ML636.getD i (fun _ => 0)
private theorem pk2_29_9_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_9_8_0.cutWeight 2) i k = pk2_29_9_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_9_8_0.cutWeight 2) pk2_29_9_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_9_8_0_pointLimit_eq : pk2_29_9_8_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_9_8_0.cutWeight 2) (fun _ => pk2_29_9_8_0.initialMass) pk2_29_9_8_0_pointTab pk2_29_9_8_0_pointRun]; decide +kernel
theorem pk2_29_9_8_0_valid : pk2_29_9_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_29_9_8_0 W237 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_9_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_9_8_0

section Prof_pk2_4_0_0_0
def pk2_4_0_0_0 : Profile := ⟨HS352, ML716, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk2_4_0_0_0_seedTab (i : ℕ) : Mass := ML717.getD i (fun _ => 0)
private theorem pk2_4_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_4_0_0_0.cutWeight 0) i k = pk2_4_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_4_0_0_0.cutWeight 0) pk2_4_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_4_0_0_0_seedLimit_eq : pk2_4_0_0_0.seedLimit = (943137799309130536586 / 775328770125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_4_0_0_0.cutWeight 0) pk2_4_0_0_0.history pk2_4_0_0_0_seedTab pk2_4_0_0_0_seedRun]; decide +kernel
private def pk2_4_0_0_0_pointTab (i : ℕ) : Mass := ML718.getD i (fun _ => 0)
private theorem pk2_4_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_4_0_0_0.cutWeight 2) i k = pk2_4_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_4_0_0_0.cutWeight 2) pk2_4_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_4_0_0_0_pointLimit_eq : pk2_4_0_0_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_4_0_0_0.cutWeight 2) (fun _ => pk2_4_0_0_0.initialMass) pk2_4_0_0_0_pointTab pk2_4_0_0_0_pointRun]; decide +kernel
theorem pk2_4_0_0_0_valid : pk2_4_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_4_0_0_0 W238 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_4_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_4_0_0_0

section Prof_pk2_4_4_0_0
def pk2_4_4_0_0 : Profile := ⟨HS353, ML719, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk2_4_4_0_0_seedTab (i : ℕ) : Mass := ML1.getD i (fun _ => 0)
private theorem pk2_4_4_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_4_4_0_0.cutWeight 0) i k = pk2_4_4_0_0_seedTab i k := running_eq_table_fast 25 (pk2_4_4_0_0.cutWeight 0) pk2_4_4_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_4_4_0_0_seedLimit_eq : pk2_4_4_0_0.seedLimit = (68137012540342255217 / 59640674625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_4_4_0_0.cutWeight 0) pk2_4_4_0_0.history pk2_4_4_0_0_seedTab pk2_4_4_0_0_seedRun]; decide +kernel
private def pk2_4_4_0_0_pointTab (i : ℕ) : Mass := ML2.getD i (fun _ => 0)
private theorem pk2_4_4_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_4_4_0_0.cutWeight 2) i k = pk2_4_4_0_0_pointTab i k := running_eq_table_fast 25 (pk2_4_4_0_0.cutWeight 2) pk2_4_4_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_4_4_0_0_pointLimit_eq : pk2_4_4_0_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_4_4_0_0.cutWeight 2) (fun _ => pk2_4_4_0_0.initialMass) pk2_4_4_0_0_pointTab pk2_4_4_0_0_pointRun]; decide +kernel
theorem pk2_4_4_0_0_valid : pk2_4_4_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_4_4_0_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_4_4_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_4_4_0_0

section Prof_pk2_5_0_0_0
def pk2_5_0_0_0 : Profile := ⟨HS354, ML720, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk2_5_0_0_0_seedTab (i : ℕ) : Mass := ML717.getD i (fun _ => 0)
private theorem pk2_5_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_5_0_0_0.cutWeight 0) i k = pk2_5_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_5_0_0_0.cutWeight 0) pk2_5_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_5_0_0_0_seedLimit_eq : pk2_5_0_0_0.seedLimit = (934778399892492858086 / 775328770125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_5_0_0_0.cutWeight 0) pk2_5_0_0_0.history pk2_5_0_0_0_seedTab pk2_5_0_0_0_seedRun]; decide +kernel
private def pk2_5_0_0_0_pointTab (i : ℕ) : Mass := ML718.getD i (fun _ => 0)
private theorem pk2_5_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_5_0_0_0.cutWeight 2) i k = pk2_5_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_5_0_0_0.cutWeight 2) pk2_5_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_5_0_0_0_pointLimit_eq : pk2_5_0_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_5_0_0_0.cutWeight 2) (fun _ => pk2_5_0_0_0.initialMass) pk2_5_0_0_0_pointTab pk2_5_0_0_0_pointRun]; decide +kernel
theorem pk2_5_0_0_0_valid : pk2_5_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_5_0_0_0 W239 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_5_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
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

namespace pk2_29_1_1_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789253276993,0,0,355211137],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531755483922,110837653600,1276403725,172943319],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1031644042],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8985269681,195832112,234433496],
![0,0,0,0],
![0,413541103794,70116177912,1522416925],
![6050426972463,0,0,0],
![39848513038582,0,0,0],
![0,994007660235,62768032739,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1808331675992,119798309296,20195086389,536467032]
  | some i => match i.val with
    | 1 => ![449053936078,124010004640,18669442124,402137789]
    | 3 => ![414342921612,124010004640,18669442124,437540770]
    | 4 => ![414342921612,124010004640,18669442124,437540770]
    | 5 => ![1830156970865,119894972811,20438827523,520870648]
    | 7 => ![2009219386062,123030398015,22438558465,455152378]
    | 9 => ![1823620763924,121531005082,25795892562,504066698]
    | 10 => ![2007340562825,122994732507,22417575655,455613289]
    | 12 => ![1704552848311,120155246131,25934979179,541299406]
    | 13 => ![2011316850843,123070229782,22461983640,454637985]
    | 15 => ![2335246333015,119776742194,20336846895,525181769]
    | 16 => ![3272685033363,147261744585,42451173919,361476156]
    | 17 => ![1926259117145,121455192657,21512076542,475498933]
    | 18 => ![1877474962447,120528896888,22546154123,487463510]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,123989079744,18665330708,140361184,2767682,103142248,3829866,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 121974199, 121974199, 102772617, 65370084, 65370084, 65370084, 121974199, 65370084, 65370084, 65370084, 121974199, 61759600, 43659816, 95998810, 100246476, 141853527, 169960505],[4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 3214894, 3214894, 3845498, 6158969, 6158969, 6158969, 3214894, 6158969, 6158969, 6158969, 3214894, 6529796, 9322724, 4131974, 3952333, 2734895, 2239589]⟩,
⟨67524,123989079744,18665330708,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 95572722, 100246476, 141750234, 169960505],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 3281895, 3281895, 3845498, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6529796, 9514741, 4149994, 3952333, 2737165, 2239589]⟩,
⟨67524,123989079744,18665330708,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 95572722, 100246476, 141750234, 169960505],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 3281895, 3281895, 3845498, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6529796, 9514741, 4149994, 3952333, 2737165, 2239589]⟩,
⟨52162,119874716379,20434485158,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 133991162, 133991162, 111889526, 71169036, 71169036, 71169036, 133991162, 71169036, 71169036, 71169036, 135199520, 67185000, 58258197, 102211677, 102211677, 143614755, 171236088],[3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 2907629, 2907629, 3519624, 5644743, 5644743, 5644743, 2907629, 5644743, 5644743, 5644743, 2881082, 5991897, 6935219, 3869221, 3869221, 2696202, 2221906]⟩,
⟨53724,123009632251,22433887077,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 146330266, 146330266, 122193314, 77722921, 77722921, 77722921, 146330266, 77722921, 77722921, 77722921, 147538624, 73316702, 62674894, 104432715, 104432715, 144147609, 171600632],[2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2636543, 2636543, 3208756, 5153693, 5153693, 5153693, 2636543, 5153693, 5153693, 5153693, 2613146, 5473702, 6435788, 3779012, 3779012, 2684495, 2217501]⟩,
⟨51492,121510482886,25790682944,0,0,0,0,[125664860, 125664860, 125664860, 125664860, 125664860, 125664860, 125664860, 125664860, 162307884, 146945235, 139492267, 88726189, 88726189, 88726189, 162307884, 88726189, 88726189, 88726189, 162307884, 83611171, 58096978, 103183706, 108161601, 143595304, 171222781],[3111513, 3111513, 3111513, 3111513, 3111513, 3111513, 3111513, 3111513, 2367085, 2623032, 2786771, 4488745, 4488745, 4488745, 2367085, 4488745, 4488745, 4488745, 2367085, 4777319, 6955969, 3828112, 3649301, 2696629, 2222067]⟩,
⟨54930,122973972537,22412910390,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 146200794, 146200794, 122085199, 77654152, 77654152, 77654152, 146200794, 77654152, 77654152, 77654152, 147409152, 73252363, 62628550, 104409410, 104409410, 144142018, 171596807],[2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2639387, 2639387, 3211784, 5158452, 5158452, 5158452, 2639387, 5158452, 5158452, 5158452, 2615303, 5478826, 6440547, 3779822, 3779822, 2684618, 2217547]⟩,
⟨51440,120134947419,25929739617,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 154102961, 154102961, 140208924, 84240938, 84240938, 84240938, 154102961, 84240938, 84240938, 84240938, 154102961, 84037648, 55160083, 101722110, 105262689, 143240981, 170980377],[3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 2503782, 2503782, 2771027, 4739847, 4739847, 4739847, 2503782, 4739847, 4739847, 4739847, 2503782, 4751943, 7336543, 3889926, 3750141, 2704413, 2224996]⟩,
⟨59598,123049457547,22457272582,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 146474808, 146474808, 122314014, 77799694, 77799694, 77799694, 146474808, 77799694, 77799694, 77799694, 147683166, 73388530, 62726632, 104458733, 104458733, 144153851, 171604902],[2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2633367, 2633367, 3205375, 5148380, 5148380, 5148380, 2633367, 5148380, 5148380, 5148380, 2610738, 5467982, 6430474, 3778106, 3778106, 2684358, 2217449]⟩,
⟨49350,119756504967,20332533030,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 133361904, 133361904, 111364064, 70834807, 70834807, 70834807, 133361904, 70834807, 70834807, 70834807, 134570262, 66872302, 70716577, 102098410, 102098410, 145117801, 171812439],[3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 2921454, 2921454, 3537902, 5671361, 5671361, 5671361, 2921454, 5671361, 5671361, 5671361, 2894907, 6020293, 5680777, 3874011, 3874011, 2663180, 2214941]⟩,
⟨29424,147237042579,42443353523,0,0,0,0,[202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 225310044, 143311922, 143311922, 143311922, 202924353, 143311922, 143311922, 143311922, 170456466, 134680645, 93839144, 120971394, 126660099, 147907433, 174172857],[1839006, 1839006, 1839006, 2231326, 1839006, 2231326, 1839006, 1839006, 1839006, 1839006, 1654578, 2702855, 2702855, 2702855, 1839006, 2702855, 2702855, 2702855, 2231326, 2892481, 4230386, 3242984, 3083635, 2607001, 2186420]⟩,
⟨50208,121434682776,21507564443,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 140613518, 140613518, 117419535, 74686484, 74686484, 74686484, 140613518, 74686484, 74686484, 74686484, 141821876, 70475864, 60628624, 103403701, 103403701, 143900736, 171431737],[2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2762138, 2762138, 3342476, 5364612, 5364612, 5364612, 2762138, 5364612, 5364612, 5364612, 2735591, 5699947, 6660244, 3818808, 3818808, 2689919, 2219542]⟩,
⟨47855,120508537478,22541483588,0,0,0,0,[129375925, 129375925, 129375925, 129375925, 129375925, 129375925, 129375925, 129375925, 146994172, 146994172, 122747710, 78075553, 78075553, 78075553, 146994172, 78075553, 78075553, 78075553, 148202531, 73646619, 59425328, 103844781, 104552218, 143755564, 171332420],[3009025, 3009025, 3009025, 3009025, 3009025, 3009025, 3009025, 3009025, 2622217, 2622217, 3193227, 5129289, 5129289, 5129289, 2622217, 5129289, 5129289, 5129289, 2602085, 5447427, 6799033, 3800154, 3774855, 2693108, 2220742]⟩,
⟨47901,119778068566,20190782204,0,0,0,0,[124611290, 124611290, 124611290, 124611290, 124611290, 124611290, 124611290, 124611290, 132487188, 132487188, 110633631, 70370204, 70370204, 70370204, 132487188, 70370204, 70370204, 70370204, 133695546, 66437627, 57719860, 101940961, 101940961, 143549807, 171191655],[3141025, 3141025, 3141025, 3141025, 3141025, 3141025, 3141025, 3141025, 2940671, 2940671, 3563310, 5708362, 5708362, 5708362, 2940671, 5708362, 5708362, 5708362, 2914124, 6059765, 7004506, 3880670, 3880670, 2697628, 2222443]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_1_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_1_1_0 lg mn ≤ 110066428446483657 := by decide +kernel
theorem cert : Cert pk2_29_1_1_0 ![5000000000000,1490000000000,0,0] 110066428446483657 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_1_1_0 110066428446483657 ≤ 112346502973687708 := by decide +kernel
end pk2_29_1_1_0_v

namespace pk2_29_21_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506344408020,0,0,419409365],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![709896341611,121193802309,671221929,206285698],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1105127376],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5213601738,929264715,169598809],
![0,0,0,0],
![8078746161,362972941075,67176942238,1627501990],
![4530332720918,0,0,0],
![39988885977660,0,0,0],
![0,1070709354639,60796770015,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1506323336368,112012361399,20163982073,509718537]
  | some i => match i.val with
    | 1 => ![449053924003,120210977755,19528967280,402137108]
    | 3 => ![414342916038,120210992491,19528967280,437540770]
    | 4 => ![414342916038,120210992491,19528967280,437540770]
    | 5 => ![1414627056834,111409118678,19780677823,544087888]
    | 7 => ![1542476677475,112774562578,20647940108,496167510]
    | 9 => ![1388452939062,109567512643,22470998038,582867719]
    | 10 => ![1541724209545,112758702804,20637865996,496449664]
    | 12 => ![1327767164111,108699462133,22013998465,659782650]
    | 13 => ![1562591859218,113198645130,20917204942,488628106]
    | 15 => ![2076719762608,111409118678,19780677823,520451273]
    | 16 => ![2838297907821,142840768437,40111109171,361476156]
    | 17 => ![1736297323811,111409118678,19780677823,520451273]
    | 18 => ![1531953840407,112552715998,20507079011,500111675]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,120190669990,19524716239,140361184,2767682,103142248,3829866,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 124642790, 124642790, 104083154, 62731061, 62731061, 62731061, 124642790, 62731061, 62731061, 62731061, 130376708, 62731061, 41274909, 91141026, 98079066, 137460021, 165603660],[5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 3140143, 3140143, 3791171, 6430019, 6430019, 6430019, 3140143, 6430019, 6430019, 6430019, 2987038, 6430019, 9874559, 4366723, 4043996, 2831419, 2312176]⟩,
⟨67524,120190684723,19524716239,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 124642790, 124642790, 104083154, 61423510, 61423510, 61423510, 124642790, 61423510, 61423510, 61423510, 130376708, 61423510, 40418738, 90631074, 98079066, 137356728, 165603660],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 3140143, 3140143, 3791171, 6568561, 6568561, 6568561, 3140143, 6568561, 6568561, 6568561, 2987038, 6568561, 10085601, 4392491, 4043996, 2833689, 2312176]⟩,
⟨67524,120190684723,19524716239,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 124642790, 124642790, 104083154, 61423510, 61423510, 61423510, 124642790, 61423510, 61423510, 61423510, 130376708, 61423510, 40418738, 90631074, 98079066, 137356728, 165603660],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 3140143, 3140143, 3791171, 6568561, 6568561, 6568561, 3140143, 6568561, 6568561, 6568561, 2987038, 6568561, 10085601, 4392491, 4043996, 2833689, 2312176]⟩,
⟨52162,111390240724,19776442371,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 126195939, 126195939, 105380114, 67028615, 67028615, 67028615, 126195939, 67028615, 67028615, 67028615, 131929857, 65560191, 52602098, 97887730, 98358633, 138826595, 165883227],[3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3096637, 3096637, 3746056, 6006099, 6006099, 6006099, 3096637, 6006099, 6006099, 6006099, 2952915, 6139443, 7701949, 4052088, 4032173, 2801396, 2307518]⟩,
⟨53724,112755462815,20643559596,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 131547279, 131547279, 109848759, 69870966, 69870966, 69870966, 131547279, 69870966, 69870966, 69870966, 137281197, 68219446, 55755601, 99321874, 99321874, 139207050, 166846468],[3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 2961321, 2961321, 3590612, 5748121, 5748121, 5748121, 2961321, 5748121, 5748121, 5748121, 2835348, 5897961, 7257318, 3991436, 3991436, 2793038, 2291470]⟩,
⟨51492,109548933846,22466328530,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 142796243, 142796243, 119242223, 75845825, 75845825, 75845825, 142796243, 75845825, 75845825, 75845825, 148530160, 73809421, 51956496, 96718794, 96718794, 138748706, 166555960],[3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 2714184, 2714184, 3291420, 5283597, 5283597, 5283597, 2714184, 5283597, 5283597, 5283597, 2596626, 5434462, 7803717, 4101524, 4101524, 2803107, 2296310]⟩,
⟨54930,112739605617,20633489835,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 131485119, 131485119, 109796852, 69837950, 69837950, 69837950, 131485119, 69837950, 69837950, 69837950, 137219037, 68188556, 55737039, 99310685, 99310685, 139204811, 166835279],[3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 2962686, 2962686, 3592418, 5750988, 5750988, 5750988, 2962686, 5750988, 5750988, 5750988, 2836714, 5900766, 7259707, 3991909, 3991909, 2793087, 2291656]⟩,
⟨51440,108681024347,22009395844,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 139976381, 139976381, 116887493, 74348063, 74348063, 74348063, 129133695, 74348063, 74348063, 74348063, 145710298, 72408140, 50459638, 94698049, 94698049, 138568116, 166432413],[3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 2776136, 2776136, 3357379, 5391564, 5391564, 5391564, 3014346, 5391564, 5391564, 5391564, 2650163, 5546060, 8039671, 4186985, 4186985, 2807075, 2298368]⟩,
⟨59598,113179476477,20912744825,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 133208745, 133208745, 111236168, 70753450, 70753450, 70753450, 133208745, 70753450, 70753450, 70753450, 138942663, 69045082, 56251754, 99620938, 99620938, 139266909, 166910480],[3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 2924819, 2924819, 3542351, 5677840, 5677840, 5677840, 2924819, 5677840, 5677840, 5677840, 2798846, 5822987, 7193460, 3978788, 3978788, 2791723, 2290404]⟩,
⟨49350,111390240724,19776454304,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 126195939, 126195939, 105380114, 67028615, 67028615, 67028615, 126195939, 67028615, 67028615, 67028615, 131929857, 65560191, 68933075, 98358633, 98358633, 140796852, 165883227],[3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3096637, 3096637, 3746056, 6006099, 6006099, 6006099, 3096637, 6006099, 6006099, 6006099, 2952915, 6139443, 5833158, 4032173, 4032173, 2758110, 2307518]⟩,
⟨29424,142816784593,40103668905,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 250671240, 250671240, 210134418, 133659221, 133659221, 133659221, 202924353, 133659221, 133659221, 133659221, 202924353, 127898642, 87717925, 118803426, 120939005, 143063158, 169507625],[1839006, 2231326, 1839006, 1839006, 2231326, 1839006, 1839006, 1839006, 1445636, 1445636, 1779604, 2914922, 2914922, 2914922, 1839006, 2914922, 2914922, 2914922, 1839006, 3048942, 4539693, 3303711, 3243891, 2708320, 2247134]⟩,
⟨50208,111390240724,19776446980,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 126195939, 126195939, 105380114, 67028615, 67028615, 67028615, 126195939, 67028615, 67028615, 67028615, 131929857, 65560191, 60536321, 98358633, 98358633, 139783822, 165883227],[3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3096637, 3096637, 3746056, 6006099, 6006099, 6006099, 3096637, 6006099, 6006099, 6006099, 2952915, 6139443, 6670890, 4032173, 4032173, 2780366, 2307518]⟩,
⟨47855,112533652273,20502739712,0,0,0,0,[126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 130678113, 130678113, 109122960, 69409311, 69409311, 69409311, 130678113, 69409311, 69409311, 69409311, 136412031, 67787529, 55496048, 99165424, 99165424, 139175736, 166690018],[3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 2980416, 2980416, 3615860, 5789912, 5789912, 5789912, 2980416, 5789912, 5789912, 5789912, 2854443, 5937183, 7290724, 3998052, 3998052, 2793726, 2294077]⟩,
⟨54277,111993385451,20159649459,0,0,0,0,[124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 128561073, 128561073, 107355123, 68284850, 68284850, 68284850, 128561073, 68284850, 68284850, 68284850, 134294991, 66735503, 54863851, 98784357, 98784357, 139099465, 166308951],[3146401, 3146401, 3146401, 3146401, 3146401, 3146401, 3146401, 3146401, 3030386, 3030386, 3677354, 5892022, 5892022, 5892022, 3030386, 5892022, 5892022, 5892022, 2900954, 6032715, 7378846, 4014168, 4014168, 2795401, 2300425]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_21_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_21_0_0 lg mn ≤ 104614072913198671 := by decide +kernel
theorem cert : Cert pk2_29_21_0_0 ![5000000000000,1490000000000,0,0] 104614072913198671 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_21_0_0 104614072913198671 ≤ 106940182270832367 := by decide +kernel
end pk2_29_21_0_0_v

namespace pk2_29_21_5_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227936208714,0,0,516740904],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![870245908665,133770752237,3266191094,123605605],
![0,0,0,0],
![0,0,0,0],
![0,0,0,3029673514],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9634884495,0,0],
![0,0,0,0],
![126137378413,357819816271,64976348163,0],
![4530332720918,0,0,0],
![39988885977660,0,0,0],
![0,1071717507982,63840897658,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![984024114127,99934816706,17019729288,615017404]
  | some i => match i.val with
    | 1 => ![449053924003,131300283237,17019729288,402136946]
    | 3 => ![414342916038,121271407821,19289017704,437540770]
    | 4 => ![414342916038,131300283237,17019729288,437540770]
    | 5 => ![1000807980497,98113838706,17352105350,600966408]
    | 7 => ![1081310304053,100401237005,18635356308,552724632]
    | 9 => ![983171056192,97612183550,18647298206,611534937]
    | 10 => ![1081437160409,100404837063,18637543409,552648461]
    | 12 => ![948993046508,96853933387,18049974698,635689198]
    | 13 => ![1112967323689,106035149525,19180934788,537243903]
    | 15 => ![1397816601577,98113838706,17352105350,600966408]
    | 16 => ![1982860785228,127906865771,29526927951,361476156]
    | 17 => ![1086866170964,99080827571,17834654630,580566984]
    | 18 => ![1070494129836,100093837008,18448948948,559206321]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131278174078,17015885858,140361184,2767682,103142248,3829866,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 125171801, 125171801, 104524905, 58283834, 58283834, 58283834, 125171801, 58283834, 58283834, 58283834, 125171801, 58283834, 41274909, 91141026, 94698049, 137460021, 165603660],[5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 3125324, 3125324, 3775805, 6931919, 6931919, 6931919, 3125324, 6931919, 6931919, 6931919, 3125324, 6931919, 9874559, 4366723, 4186985, 2831419, 2312176]⟩,
⟨67524,121250927795,19284805641,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 139174177, 139174177, 116217611, 56976283, 56976283, 56976283, 139174177, 56976283, 56976283, 56976283, 139174177, 56976283, 40418738, 90631074, 97218476, 137356728, 165603660],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 2793760, 2793760, 3376144, 7100209, 7100209, 7100209, 2793760, 7100209, 7100209, 7100209, 2793760, 7100209, 10085601, 4392491, 4080392, 2833689, 2312176]⟩,
⟨67524,131278174078,17015885858,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 125171801, 125171801, 104524905, 56976283, 56976283, 56976283, 125171801, 56976283, 56976283, 56976283, 125171801, 56976283, 40418738, 90631074, 94698049, 137356728, 165603660],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 3125324, 3125324, 3775805, 7100209, 7100209, 7100209, 3125324, 7100209, 7100209, 7100209, 3125324, 7100209, 10085601, 4392491, 4186985, 2833689, 2312176]⟩,
⟨52162,98097120493,17348264405,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 127222688, 127222688, 106237502, 67573961, 67573961, 67573961, 127222688, 67573961, 67573961, 67573961, 127222688, 63221037, 49262099, 95067208, 95067208, 138423639, 165972820],[3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3067876, 3067876, 3716231, 5956577, 5956577, 5956577, 3067876, 5956577, 5956577, 5956577, 3067876, 6379694, 8242015, 4171373, 4171373, 2810249, 2306025]⟩,
⟨53724,100384147218,18631302728,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 135140836, 135140836, 112849564, 71779666, 71779666, 71779666, 135140836, 71779666, 71779666, 71779666, 135140836, 67155823, 51247744, 96492475, 96492475, 138663198, 166497461],[3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 2882371, 2882371, 3486228, 5596112, 5596112, 5596112, 2882371, 5596112, 5596112, 5596112, 2882371, 5994547, 7915440, 4111096, 4111096, 2804986, 2297285]⟩,
⟨51492,97595546828,18643249836,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 135214523, 135214523, 112911096, 69817561, 69817561, 69817561, 135214523, 69817561, 69817561, 69817561, 135214523, 67192440, 48827072, 95639248, 96462228, 138371155, 166297664],[3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 2880752, 2880752, 3484088, 5752840, 5752840, 5752840, 2880752, 5752840, 5752840, 5752840, 2880752, 5991222, 8317359, 4147180, 4112375, 2811402, 2300613]⟩,
⟨54930,100387746691,18633492189,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 135154332, 135154332, 112860834, 71786834, 71786834, 71786834, 135154332, 71786834, 71786834, 71786834, 135154332, 67162529, 51250874, 96494904, 96494904, 138663575, 166497719],[3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 2882075, 2882075, 3485836, 5595541, 5595541, 5595541, 2882075, 5595541, 5595541, 5595541, 2882075, 5993938, 7914946, 4110993, 4110993, 2804978, 2297280]⟩,
⟨51440,96837419838,18046016009,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 131528809, 131528809, 109833335, 68530087, 68530087, 68530087, 131528809, 68530087, 68530087, 68530087, 131528809, 65360889, 47984048, 94698049, 94698049, 138269448, 166228083],[3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 2961726, 2961726, 3591149, 5869753, 5869753, 5869753, 2961726, 5869753, 5869753, 5869753, 2961726, 6159913, 8463366, 4186985, 4186985, 2813636, 2301773]⟩,
⟨59598,106017144541,19176756717,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 138507264, 138507264, 115660705, 73567736, 73567736, 73567736, 138507264, 73567736, 73567736, 73567736, 138507264, 68828710, 52028586, 97098432, 97098432, 138757403, 166561910],[3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 2808412, 2808412, 3391743, 5453710, 5453710, 5453710, 2808412, 5453710, 5453710, 5453710, 2808412, 5842635, 7792353, 4085469, 4085469, 2802916, 2296211]⟩,
⟨49350,98097120493,17348276338,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 127222688, 127222688, 106237502, 67573961, 67573961, 67573961, 127222688, 67573961, 67573961, 67573961, 127222688, 63221037, 59054591, 95067208, 95067208, 139605058, 165972820],[3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3067876, 3067876, 3716231, 5956577, 5956577, 5956577, 3067876, 5956577, 5956577, 5956577, 3067876, 6379694, 6841794, 4171373, 4171373, 2784293, 2306025]⟩,
⟨29424,127885307853,29521207024,0,0,0,0,[182192340, 182192340, 182192340, 170456466, 182192340, 170456466, 182192340, 182192340, 202345985, 170456466, 168969327, 107475515, 107475515, 107475515, 202345985, 107475515, 107475515, 107475515, 170456466, 100552246, 73485106, 108589402, 108589402, 141346034, 168332881],[2089518, 2089518, 2089518, 2231326, 2089518, 2231326, 2089518, 2089518, 1845994, 2231326, 2256102, 3673167, 3673167, 3673167, 1845994, 3673167, 3673167, 3673167, 2231326, 3939401, 5460290, 3634420, 3634420, 2746045, 2266706]⟩,
⟨50208,99063952276,17830739907,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 130200200, 130200200, 108723878, 69155459, 69155459, 69155459, 130200200, 69155459, 69155459, 69155459, 130200200, 64700660, 51384783, 95603161, 95603161, 138679731, 166508772],[3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 2990916, 2990916, 3629742, 5812964, 5812964, 5812964, 2990916, 5812964, 5812964, 5812964, 2990916, 6227724, 7893838, 4148706, 4148706, 2804623, 2297096]⟩,
⟨47855,100076797156,18444943980,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 133990632, 133990632, 111889084, 71168738, 71168738, 71168738, 133990632, 71168738, 71168738, 71168738, 133990632, 66584249, 50980954, 96285438, 96285438, 138631011, 166475441],[3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 2907641, 2907641, 3519639, 5644766, 5644766, 5644766, 2907641, 5644766, 5644766, 5644766, 2907641, 6046451, 7957494, 4119852, 4119852, 2805693, 2297652]⟩,
⟨47901,99917802686,17015940921,0,0,0,0,[104641724, 104641724, 104641724, 104641724, 104641724, 104641724, 104641724, 104641724, 125171801, 125171801, 104524905, 66484637, 66484637, 66484637, 125171801, 66484637, 66484637, 66484637, 125171801, 62201885, 48848114, 94698049, 94698049, 138373693, 165603660],[3771741, 3771741, 3771741, 3771741, 3771741, 3771741, 3771741, 3771741, 3125324, 3125324, 3775805, 6055496, 6055496, 6055496, 3125324, 6055496, 6055496, 6055496, 3125324, 6484370, 8313714, 4186985, 4186985, 2811346, 2312176]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_21_5_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_21_5_0 lg mn ≤ 97980790225414423 := by decide +kernel
theorem cert : Cert pk2_29_21_5_0 ![5000000000000,1490000000000,0,0] 97980790225414423 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_21_5_0 97980790225414423 ≤ 100260864752618474 := by decide +kernel
end pk2_29_21_5_0_v

namespace pk2_29_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789253276993,0,0,355211137],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![145997452698,86444033165,317482416,203334616],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1065283236],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7220226752,317512712,229997874],
![0,0,0,0],
![204810551498,385322052374,59583246407,1972581453],
![4192367536180,0,0,0],
![40411109377002,0,0,0],
![0,1068704476490,70481898084,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2067928243062,124145148732,23094208699,440753754]
  | some i => match i.val with
    | 1 => ![449053924003,125186988910,18403026347,402137103]
    | 3 => ![414342916038,125186988910,18403026347,437540770]
    | 4 => ![414342916038,125186988910,18403026347,437540770]
    | 5 => ![1830156970865,119894972811,20438827230,535614048]
    | 7 => ![2009219386062,123030398015,22438558588,455152378]
    | 9 => ![1815479260861,119704932728,25914883107,506612570]
    | 10 => ![2007340562825,122994732507,22417575732,455613289]
    | 12 => ![1704552848311,120155325702,25934979530,541299406]
    | 13 => ![2011316850843,123070229782,22461983650,454637985]
    | 15 => ![3066617128912,119776782160,20336847086,544871129]
    | 16 => ![4188561619086,148831063277,51692475193,361476156]
    | 17 => ![2594777653011,121455192657,21512076321,475499093]
    | 18 => ![2571899193007,122782999613,22293043154,458348129]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125165872820,18398958208,140361184,2767682,103142248,3829866,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 95391791, 95391791, 95391791, 61354200, 61354200, 61354200, 95391791, 61354200, 61354200, 61354200, 95391791, 58375513, 39196622, 84937980, 87322098, 137460021, 165603660],[4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4157646, 4157646, 4157646, 6576555, 6576555, 6576555, 4157646, 6576555, 6576555, 6576555, 4157646, 6920120, 10405782, 4698372, 4559694, 2831419, 2312176]⟩,
⟨67524,125165872820,18398958208,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 84428028, 87322098, 137356728, 165603660],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4272795, 4272795, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6576555, 4272795, 6920120, 10645157, 4728715, 4559694, 2833689, 2312176]⟩,
⟨67524,125165872820,18398958208,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 84428028, 87322098, 137356728, 165603660],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4272795, 4272795, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6576555, 4272795, 6920120, 10645157, 4728715, 4559694, 2833689, 2312176]⟩,
⟨52162,119874716379,20434484865,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 128074252, 128074252, 106948602, 68026299, 68026299, 68026299, 128074252, 68026299, 68026299, 68026299, 130033426, 64617814, 53795003, 89583198, 89583198, 139221249, 166879243],[3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3044023, 3044023, 3691495, 5915501, 5915501, 5915501, 3044023, 5915501, 5915501, 5915501, 2994579, 6236233, 7531481, 4445440, 4445440, 2792726, 2290924]⟩,
⟨53724,123009632251,22433887200,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 140413356, 140413356, 117252389, 74580184, 74580184, 74580184, 140413356, 74580184, 74580184, 74580184, 142372530, 70749516, 58211699, 91804237, 91804237, 139754103, 167243787],[2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2766535, 2766535, 3347158, 5373078, 5373078, 5373078, 2766535, 5373078, 5373078, 5373078, 2723493, 5678153, 6941204, 4333210, 4333210, 2781019, 2284851]⟩,
⟨51492,119684707166,25909654160,0,0,0,0,[125103835, 125103835, 125103835, 125103835, 125103835, 125103835, 125103835, 125103835, 135164452, 135164452, 135164452, 85973430, 85973430, 85973430, 135164452, 85973430, 85973430, 85973430, 135164452, 81408842, 53432969, 93417437, 95665281, 139177571, 166849361],[3127228, 3127228, 3127228, 3127228, 3127228, 3127228, 3127228, 3127228, 2881852, 2881852, 2881852, 4636762, 4636762, 4636762, 2881852, 4636762, 4636762, 4636762, 2881852, 4908361, 7583181, 4251695, 4146079, 2793685, 2291422]⟩,
⟨54930,122973972537,22412910467,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 140283884, 140283884, 117144274, 74511415, 74511415, 74511415, 140283884, 74511415, 74511415, 74511415, 142243058, 70685177, 58165356, 91780932, 91780932, 139748512, 167239962],[2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2769380, 2769380, 3350187, 5378555, 5378555, 5378555, 2769380, 5378555, 5378555, 5378555, 2726337, 5683277, 6947168, 4334388, 4334388, 2781142, 2284914]⟩,
⟨51440,120135026977,25929739968,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 127520553, 127520553, 127520553, 84128303, 84128303, 84128303, 127520553, 84128303, 84128303, 84128303, 127520553, 81470462, 50696888, 91787772, 95687602, 138847475, 166623532],[3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3059533, 3059533, 3059533, 4746549, 4746549, 4746549, 3059533, 4746549, 4746549, 4746549, 3059533, 4904694, 8002272, 4334042, 4145135, 2800937, 2295184]⟩,
⟨59598,123049457547,22457272592,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 140557898, 140557898, 117373090, 74656957, 74656957, 74656957, 140557898, 74656957, 74656957, 74656957, 142517072, 70821344, 58263437, 91830254, 91830254, 139760345, 167248057],[2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2763360, 2763360, 3343777, 5366964, 5366964, 5366964, 2763360, 5366964, 5366964, 5366964, 2720317, 5672433, 6934545, 4331896, 4331896, 2780882, 2284779]⟩,
⟨49350,119756544927,20332533221,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 127444994, 127444994, 106423139, 67692070, 67692070, 67692070, 127444994, 67692070, 67692070, 67692070, 129404168, 64305115, 84293145, 89469932, 89469932, 142900710, 167751494],[3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3061649, 3061649, 3709774, 5945851, 5945851, 5945851, 3061649, 5945851, 5945851, 5945851, 3008404, 6268350, 4736741, 4451164, 4451164, 2711889, 2276392]⟩,
⟨29424,148806106344,51683153602,0,0,0,0,[170456466, 206230076, 202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 170456466, 250671240, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 160449719, 111966681, 124295644, 124295644, 146239395, 171680598],[2231326, 1811771, 1839006, 2231326, 1839006, 1839006, 2231326, 1839006, 2231326, 1445636, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 1839006, 2398042, 3516940, 3149867, 3149867, 2638539, 2216535]⟩,
⟨50208,121434682776,21507564222,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 134696608, 134696608, 112478610, 71543747, 71543747, 71543747, 134696608, 71543747, 71543747, 71543747, 136655782, 67908678, 72654900, 90775222, 90775222, 141496609, 168435895],[2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2892131, 2892131, 3499132, 5614901, 5614901, 5614901, 2892131, 5614901, 5614901, 5614901, 2849088, 5926182, 5526408, 4385207, 4385207, 2742737, 2264990]⟩,
⟨47855,122762274037,22288413735,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 139515470, 139515470, 116502609, 74103274, 74103274, 74103274, 139515470, 74103274, 74103274, 74103274, 141474645, 70303328, 72090585, 91642617, 91642617, 141428527, 168389318],[2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2786262, 2786262, 3368161, 5411059, 5411059, 5411059, 2786262, 5411059, 5411059, 5411059, 2743219, 5713688, 5571350, 4341377, 4341377, 2744232, 2265766]⟩,
⟨60285,124124201883,23089368537,0,0,0,0,[142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 144458966, 144458966, 120630682, 76728999, 76728999, 76728999, 144458966, 76728999, 76728999, 76728999, 146418140, 72759911, 59659797, 92532447, 92532447, 139928809, 167363309],[2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 2677655, 2677655, 3252527, 5222477, 5222477, 5222477, 2677655, 5222477, 5222477, 5222477, 2634612, 5518045, 6771989, 4296414, 4296414, 2777181, 2282859]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_24_0_0 lg mn ≤ 111119473853889117 := by decide +kernel
theorem cert : Cert pk2_29_24_0_0 ![5000000000000,1490000000000,0,0] 111119473853889117 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_24_0_0 111119473853889117 ≤ 113512844218629163 := by decide +kernel
end pk2_29_24_0_0_v

namespace pk2_29_24_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789253276993,0,0,355211137],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![145997452698,86444033165,317482416,203334616],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1064755349],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7224136025,316757212,230075440],
![0,0,0,0],
![204810551498,335346345712,55492719787,2185628813],
![3029033975183,0,0,0],
![39874674780882,0,0,0],
![0,1143428740625,70056301867,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2067928243062,124145148732,23094208537,440753754]
  | some i => match i.val with
    | 1 => ![449053924003,125166370818,18407687619,402137230]
    | 3 => ![414342916038,125187077839,18403026278,437540770]
    | 4 => ![414342916038,125187077839,18403026278,437540770]
    | 5 => ![1830156970865,119894972811,20438827450,539333742]
    | 7 => ![2009219386062,123030398015,22438558539,455152378]
    | 9 => ![1816484049656,121367101989,25900200829,506298327]
    | 10 => ![2007340562825,122994732507,22417575706,455613289]
    | 12 => ![1704552848311,120155414630,25934979368,541299406]
    | 13 => ![2011316850843,123070229782,22461983955,454637985]
    | 15 => ![3066617128912,119776776283,20336847017,545399458]
    | 16 => ![3603492569515,168809900023,51692475031,297920140]
    | 17 => ![2594777653011,121455192657,21512076469,475499220]
    | 18 => ![2571899193007,122782999613,22293043375,458348129]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125145258078,18403618723,140361184,2767682,103142248,3829866,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 95391791, 95391791, 95391791, 61369477, 61369477, 61369477, 95391791, 61369477, 61369477, 61369477, 95391791, 58387489, 39196622, 80968007, 82783233, 132401847, 160592082],[4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4157646, 4157646, 4157646, 6574793, 6574793, 6574793, 4157646, 6574793, 6574793, 6574793, 4157646, 6918738, 10405782, 4934591, 4826583, 2942546, 2395670]⟩,
⟨67524,125165961734,18398958139,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58373196, 38340451, 80359434, 82778056, 132298554, 160586905],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4272795, 4272795, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6576555, 4272795, 6920418, 10645157, 4971234, 4826891, 2944815, 2395757]⟩,
⟨67524,125165961734,18398958139,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58373196, 38340451, 80359434, 82778056, 132298554, 160586905],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4272795, 4272795, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6576555, 4272795, 6920418, 10645157, 4971234, 4826891, 2944815, 2395757]⟩,
⟨52162,119874716379,20434485085,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 128074252, 128074252, 106948602, 68026299, 68026299, 68026299, 128074252, 68026299, 68026299, 68026299, 130028764, 64615497, 53795003, 85039152, 85039156, 134163075, 161862488],[3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3044023, 3044023, 3691495, 5915501, 5915501, 5915501, 3044023, 5915501, 5915501, 5915501, 2994682, 6236471, 7531481, 4692352, 4692352, 2903852, 2374505]⟩,
⟨53724,123009632251,22433887151,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 140413356, 140413356, 117252389, 74580184, 74580184, 74580184, 140413356, 74580184, 74580184, 74580184, 142367868, 70747199, 58211699, 87260190, 87260195, 134695929, 162227032],[2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2766535, 2766535, 3347158, 5373078, 5373078, 5373078, 2766535, 5373078, 5373078, 5373078, 2723595, 5678338, 6941204, 4562823, 4562822, 2892146, 2368432]⟩,
⟨51492,121346606418,25894974267,0,0,0,0,[125173061, 125173061, 125173061, 125173061, 125173061, 125173061, 125173061, 125173061, 135233678, 135233678, 135088799, 85925310, 85925310, 85925310, 135233678, 85925310, 85925310, 85925310, 135233678, 81361505, 53457748, 91104928, 91104932, 134122387, 161834652],[3125289, 3125289, 3125289, 3125289, 3125289, 3125289, 3125289, 3125289, 2880331, 2880331, 2883514, 4639625, 4639625, 4639625, 2880331, 4639625, 4639625, 4639625, 2880331, 4911177, 7579642, 4368547, 4368547, 2904746, 2374969]⟩,
⟨54930,122973972537,22412910441,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 140283884, 140283884, 117144274, 74511415, 74511415, 74511415, 140283884, 74511415, 74511415, 74511415, 142238396, 70682861, 58165356, 87236885, 87236890, 134690338, 162223207],[2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2769380, 2769380, 3350187, 5378555, 5378555, 5378555, 2769380, 5378555, 5378555, 5378555, 2726440, 5683462, 6947168, 4564000, 4564000, 2892268, 2368495]⟩,
⟨51440,120135115891,25929739806,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 127520553, 127520553, 127520553, 84128303, 84128303, 84128303, 127520553, 84128303, 84128303, 84128303, 127520553, 81468145, 50696888, 88262117, 91143560, 133789301, 161606777],[3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3059533, 3059533, 3059533, 4746549, 4746549, 4746549, 3059533, 4746549, 4746549, 4746549, 3059533, 4904832, 8002272, 4512195, 4366595, 2912064, 2378765]⟩,
⟨59598,123049457547,22457272897,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 140557898, 140557898, 117373090, 74656957, 74656957, 74656957, 140557898, 74656957, 74656957, 74656957, 142512410, 70819027, 58263437, 87286208, 87286213, 134702171, 162231302],[2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2763360, 2763360, 3343777, 5366964, 5366964, 5366964, 2763360, 5366964, 5366964, 5366964, 2720420, 5672617, 6934545, 4561508, 4561508, 2892009, 2368360]⟩,
⟨49350,119756539051,20332533152,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 127444994, 127444994, 106423139, 67692070, 67692070, 67692070, 127444994, 67692070, 67692070, 67692070, 129399506, 64302799, 84293145, 84925885, 84925890, 137842536, 162734739],[3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3061649, 3061649, 3709774, 5945851, 5945851, 5945851, 3061649, 5945851, 5945851, 5945851, 3008507, 6268588, 4736741, 4699092, 4699092, 2823016, 2359973]⟩,
⟨29424,168781697643,51683153440,0,0,0,0,[202924353, 248315005, 202924353, 202924353, 202924353, 202924353, 202924353, 248315005, 202924353, 202924353, 149301303, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 160447402, 97535551, 119751597, 119751602, 139440171, 165472731],[1839006, 1465048, 1839006, 1839006, 1839006, 1839006, 1839006, 1465048, 1839006, 1839006, 2583779, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 1839006, 2398081, 4066982, 3277152, 3277152, 2787916, 2314357]⟩,
⟨50208,121434682776,21507564370,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 134696608, 134696608, 112478610, 71543747, 71543747, 71543747, 134696608, 71543747, 71543747, 71543747, 136651120, 67906361, 72654900, 86231176, 86231180, 136438435, 163419140],[2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2892131, 2892131, 3499132, 5614901, 5614901, 5614901, 2892131, 5614901, 5614901, 5614901, 2849191, 5926392, 5526408, 4621425, 4621425, 2853863, 2348571]⟩,
⟨47855,122762274037,22288413956,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 139515470, 139515470, 116502609, 74103274, 74103274, 74103274, 139515470, 74103274, 74103274, 74103274, 141469983, 70301011, 72090585, 87098571, 87098576, 136370353, 163372563],[2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2786262, 2786262, 3368161, 5411059, 5411059, 5411059, 2786262, 5411059, 5411059, 5411059, 2743322, 5713872, 5571350, 4570989, 4570989, 2855359, 2349347]⟩,
⟨60285,124124201883,23089368375,0,0,0,0,[142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 144458966, 144458966, 120630682, 76728999, 76728999, 76728999, 144458966, 76728999, 76728999, 76728999, 146413478, 72757595, 59659797, 87988400, 87988405, 134870635, 162346554],[2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 2677655, 2677655, 3252527, 5222477, 5222477, 5222477, 2677655, 5222477, 5222477, 5222477, 2634714, 5518229, 6771989, 4526026, 4526026, 2888307, 2366440]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_24_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_24_16_0 lg mn ≤ 109273427376368203 := by decide +kernel
theorem cert : Cert pk2_29_24_16_0 ![5000000000000,1490000000000,0,0] 109273427376368203 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_24_16_0 109273427376368203 ≤ 111666797741108249 := by decide +kernel
end pk2_29_24_16_0_v

namespace pk2_29_24_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789253276993,0,0,355211137],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,55176122826,0,214373979],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047949681],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11731567167,0,266372796],
![0,0,0,0],
![257737629861,362373373911,51953665867,2403315613],
![2892578615798,0,0,0],
![40104200514600,0,0,0],
![0,1145571981439,73684319046,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2067928243062,124145148732,23094208680,440753754]
  | some i => match i.val with
    | 1 => ![449053931252,122777288022,18948302723,402136997]
    | 3 => ![414342926652,122777288022,18948302723,437541329]
    | 4 => ![414342926652,122777288022,18948302723,437541329]
    | 5 => ![1830156970865,119895020864,20438827593,570726356]
    | 7 => ![2009219386062,123030398015,22438558569,455152378]
    | 9 => ![1798389399673,119483648130,26164660080,511956648]
    | 10 => ![2007340562825,122994732507,22417575713,455613289]
    | 12 => ![1704552848311,119493859194,25934979511,541299406]
    | 13 => ![2011316850843,123070229782,22461983710,454637985]
    | 15 => ![3002013374935,120044414105,20336847067,579983202]
    | 16 => ![3581524653985,168866460299,52009952409,361476156]
    | 17 => ![2594777653011,121455192657,21512076612,475499420]
    | 18 => ![2571899193007,122782999613,22293043162,458348129]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122756563375,18944146007,140361184,2767682,103142248,3829866,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 62100784, 62100784, 62100784, 85331174, 62100784, 62100784, 62100784, 85331174, 58100425, 36900977, 76943832, 78748531, 132401847, 160586905],[4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 6494753, 6494753, 6494753, 4674977, 6494753, 6494753, 6494753, 4674977, 6955525, 11067780, 5207609, 5082716, 2942546, 2395757]⟩,
⟨67524,122756563375,18944146007,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 76335259, 78748531, 132298554, 160586905],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 6494753, 6494753, 6494753, 4817299, 6494753, 6494753, 6494753, 4817299, 6955525, 11334972, 5249726, 5082716, 2944815, 2395757]⟩,
⟨67524,122756563375,18944146007,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 76335259, 78748531, 132298554, 160586905],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 6494753, 6494753, 6494753, 4817299, 6494753, 6494753, 6494753, 4817299, 6955525, 11334972, 5249726, 5082716, 2944815, 2395757]⟩,
⟨52162,119874764424,20434485228,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 105312746, 66985804, 66985804, 66985804, 126115264, 66985804, 66985804, 66985804, 126115264, 62670765, 51499358, 80404006, 80404010, 134163075, 161862488],[3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3748399, 6009986, 6009986, 6009986, 3098897, 6009986, 6009986, 6009986, 3098897, 6436212, 7875777, 4968150, 4968149, 2903852, 2374505]⟩,
⟨53724,123009632251,22433887181,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 115616534, 73539689, 73539689, 73539689, 138454368, 73539689, 73539689, 73539689, 138454368, 68802467, 55916054, 82625044, 82625049, 134695929, 162227032],[2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 3392981, 5455943, 5455943, 5455943, 2809574, 5455943, 5455943, 5455943, 2809574, 5845018, 7236667, 4835995, 4835995, 2892146, 2368432]⟩,
⟨51492,119463458515,26159390558,0,0,0,0,[123926172, 123926172, 123926172, 123926172, 123926172, 123926172, 123926172, 123926172, 123926172, 123926172, 123926172, 85751549, 85751549, 85751549, 123926172, 85751549, 85751549, 85751549, 123926172, 80227674, 50715788, 86763508, 86763513, 134068541, 161797814],[3160216, 3160216, 3160216, 3160216, 3160216, 3160216, 3160216, 3160216, 3160216, 3160216, 3160216, 4649964, 4649964, 4649964, 3160216, 4649964, 4649964, 4649964, 3160216, 4980353, 7999293, 4589751, 4589751, 2905929, 2375583]⟩,
⟨54930,122973972537,22412910448,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 115508418, 73470920, 73470920, 73470920, 138324896, 73470920, 73470920, 73470920, 138324896, 68738128, 55869711, 82601739, 82601744, 134690338, 162223207],[2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 3396009, 5461420, 5461420, 5461420, 2812418, 5461420, 5461420, 5461420, 2812418, 5850861, 7242631, 4837382, 4837381, 2892268, 2368495]⟩,
⟨51440,119473667921,25929739949,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 84998798, 84998798, 84998798, 117459936, 84998798, 84998798, 84998798, 117459936, 79523413, 48401243, 85118312, 86508414, 133789301, 161606777],[3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 4694754, 4694754, 4694754, 3341344, 4694754, 4694754, 4694754, 3341344, 5029091, 8391110, 4687642, 4604929, 2912064, 2378765]⟩,
⟨59598,123049457547,22457272652,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 115737234, 73616462, 73616462, 73616462, 138598910, 73616462, 73616462, 73616462, 138598910, 68874295, 55967792, 82651062, 82651066, 134702171, 162231302],[2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 3389600, 5449829, 5449829, 5449829, 2806398, 5449829, 5449829, 5449829, 2806398, 5838496, 7230008, 4834447, 4834447, 2892009, 2368360]⟩,
⟨49350,120024133396,20332533202,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 104787283, 66651575, 66651575, 66651575, 125486006, 66651575, 66651575, 66651575, 125486006, 62358066, 80404006, 80290739, 80290744, 137650288, 162129117],[3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3766678, 6040337, 6040337, 6040337, 3116523, 6040337, 6040337, 6040337, 3116523, 6468328, 4968150, 4975988, 4975988, 2827239, 2370063]⟩,
⟨29424,168838248731,52000579245,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 202924353, 202924353, 202924353, 246801197, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 94698049, 115469063, 115469068, 139374799, 165428007],[2231326, 2231326, 2231326, 2231326, 1839006, 1839006, 1839006, 1477520, 1839006, 1839006, 2231326, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2231326, 1839006, 2414262, 4186985, 3397112, 3397111, 2789352, 2315102]⟩,
⟨50208,121434682776,21507564513,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 110842755, 70503252, 70503252, 70503252, 132737620, 70503252, 70503252, 70503252, 132737620, 65961629, 70359255, 81596030, 81596034, 136438435, 163419140],[2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 3556036, 5697766, 5697766, 5697766, 2935169, 5697766, 5697766, 5697766, 2935169, 6102990, 5709234, 4897223, 4897222, 2853863, 2348571]⟩,
⟨47855,122762274037,22288413743,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 114866753, 73062779, 73062779, 73062779, 137556483, 73062779, 73062779, 73062779, 137556483, 68356279, 69794940, 82463425, 82463429, 136370353, 163372563],[2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 3416060, 5493925, 5493925, 5493925, 2829300, 5493925, 5493925, 5493925, 2829300, 5885536, 5754894, 4845611, 4845611, 2855359, 2349347]⟩,
⟨60285,124124201883,23089368518,0,0,0,0,[142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 118994827, 75688504, 75688504, 75688504, 142499978, 75688504, 75688504, 75688504, 142499978, 70812862, 57364152, 83353254, 83353259, 134870635, 162346554],[2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 3298350, 5294484, 5294484, 5294484, 2720693, 5294484, 5294484, 5294484, 2720693, 5673108, 7050288, 4792666, 4792665, 2888307, 2366440]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_24_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_24_24_0 lg mn ≤ 108224289385287473 := by decide +kernel
theorem cert : Cert pk2_29_24_24_0 ![5000000000000,1490000000000,0,0] 108224289385287473 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_24_24_0 108224289385287473 ≤ 110617659750027519 := by decide +kernel
end pk2_29_24_24_0_v

namespace pk2_29_24_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789253276993,0,0,355211137],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,55176122826,0,214373979],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047949681],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11731567167,0,266372796],
![0,0,0,0],
![257737629861,412118115413,59030279015,2002505047],
![4209168521725,0,0,0],
![40487378765790,0,0,0],
![0,1071074773191,71124584234,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2067928243062,124145148732,23094208415,440753754]
  | some i => match i.val with
    | 1 => ![449053930739,122777199094,18948303018,402137175]
    | 3 => ![414342916038,122777199094,18948303018,437540770]
    | 4 => ![414342916038,122777199094,18948303018,437540770]
    | 5 => ![1830156970865,119895032724,20438827196,570726356]
    | 7 => ![2009219386062,123030398015,22438558509,455152378]
    | 9 => ![1795085603774,119440859917,26212946258,512989647]
    | 10 => ![2007340562825,122994732507,22417575608,455613289]
    | 12 => ![1704552848311,119580699685,25934979246,541299406]
    | 13 => ![2011316850843,123070229782,22461983833,454637985]
    | 15 => ![3066617128912,120044414105,20336846802,579983202]
    | 16 => ![3416754780558,196376063181,61466939697,297920115]
    | 17 => ![2594777653011,121455192657,21512076306,475499165]
    | 18 => ![2571899193007,122782999613,22293043253,458348129]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122756474461,18944146302,140361184,2767682,103142248,3829866,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 62100784, 62100784, 62100784, 85331174, 62100784, 62100784, 62100784, 85331174, 58100425, 36900977, 83817478, 86608287, 137460021, 165603660],[4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 6494753, 6494753, 6494753, 4674977, 6494753, 6494753, 6494753, 4674977, 6955525, 11067780, 4765044, 4598987, 2831419, 2312176]⟩,
⟨67524,122756474461,18944146302,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 83307525, 86608287, 137356728, 165603660],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 6494753, 6494753, 6494753, 4817299, 6494753, 6494753, 6494753, 4817299, 6955525, 11334972, 4795386, 4598987, 2833689, 2312176]⟩,
⟨67524,122756474461,18944146302,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 83307525, 86608287, 137356728, 165603660],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 6494753, 6494753, 6494753, 4817299, 6494753, 6494753, 6494753, 4817299, 6955525, 11334972, 4795386, 4598987, 2833689, 2312176]⟩,
⟨52162,119874776282,20434484831,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 105312746, 66985804, 66985804, 66985804, 126115264, 66985804, 66985804, 66985804, 126115264, 62670765, 51499358, 88263765, 88263765, 139221249, 166879243],[3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3748399, 6009986, 6009986, 6009986, 3098897, 6009986, 6009986, 6009986, 3098897, 6436212, 7875777, 4512112, 4512112, 2792726, 2290924]⟩,
⟨53724,123009632251,22433887121,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 115616534, 73539689, 73539689, 73539689, 138454368, 73539689, 73539689, 73539689, 138454368, 68802467, 55916054, 90484804, 90484804, 139754103, 167243787],[2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 3392981, 5455943, 5455943, 5455943, 2809574, 5455943, 5455943, 5455943, 2809574, 5845018, 7236667, 4399882, 4399882, 2781019, 2284851]⟩,
⟨51492,119420677253,26207668892,0,0,0,0,[123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 85909802, 85909802, 85909802, 123698508, 85909802, 85909802, 85909802, 123698508, 80375733, 50634297, 91997321, 94676898, 139116883, 166807843],[3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 4640548, 4640548, 4640548, 3166593, 4640548, 4640548, 4640548, 3166593, 4970106, 8012139, 4323454, 4188054, 2795019, 2292114]⟩,
⟨54930,122973972537,22412910343,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 115508418, 73470920, 73470920, 73470920, 138324896, 73470920, 73470920, 73470920, 138324896, 68738128, 55869711, 90461499, 90461499, 139748512, 167239962],[2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 3396009, 5461420, 5461420, 5461420, 2812418, 5461420, 5461420, 5461420, 2812418, 5850861, 7242631, 4401059, 4401059, 2781142, 2284914]⟩,
⟨51440,119560494305,25929739684,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 84998798, 84998798, 84998798, 117459936, 84998798, 84998798, 84998798, 117459936, 79523413, 48401243, 90667269, 94368169, 138847475, 166623532],[3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 4694754, 4694754, 4694754, 3341344, 4694754, 4694754, 4694754, 3341344, 5029091, 8391110, 4390662, 4203654, 2800937, 2295184]⟩,
⟨59598,123049457547,22457272775,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 115737234, 73616462, 73616462, 73616462, 138598910, 73616462, 73616462, 73616462, 138598910, 68874295, 55967792, 90510822, 90510822, 139760345, 167248057],[2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 3389600, 5449829, 5449829, 5449829, 2806398, 5449829, 5449829, 5449829, 2806398, 5838496, 7230008, 4398567, 4398567, 2780882, 2284779]⟩,
⟨49350,120024133396,20332532937,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 104787283, 66651575, 66651575, 66651575, 125486006, 66651575, 66651575, 66651575, 125486006, 62358066, 81997500, 88150499, 88150499, 142900710, 167145872],[3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3766678, 6040337, 6040337, 6040337, 3116523, 6040337, 6040337, 6040337, 3116523, 6468328, 4873335, 4517835, 4517835, 2711889, 2286482]⟩,
⟨29424,196343382838,61456030300,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 201450634, 201450634, 201450634, 170456466, 201450634, 201450634, 201450634, 170456466, 188473750, 90633889, 115821887, 133832402, 143942650, 170109316],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 1839006, 1856813, 1856813, 1856813, 2231326, 1856813, 1856813, 1856813, 2231326, 2013617, 4392348, 3387228, 2911117, 2688998, 2237110]⟩,
⟨50208,121434682776,21507564207,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 110842755, 70503252, 70503252, 70503252, 132737620, 70503252, 70503252, 70503252, 132737620, 65961629, 70359255, 89455789, 89455789, 141496609, 168435895],[2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 3556036, 5697766, 5697766, 5697766, 2935169, 5697766, 5697766, 5697766, 2935169, 6102990, 5709234, 4451878, 4451878, 2742737, 2264990]⟩,
⟨47855,122762274037,22288413834,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 114866753, 73062779, 73062779, 73062779, 137556483, 73062779, 73062779, 73062779, 137556483, 68356279, 69794940, 90323185, 90323185, 141428527, 168389318],[2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 3416060, 5493925, 5493925, 5493925, 2829300, 5493925, 5493925, 5493925, 2829300, 5885536, 5754894, 4408048, 4408048, 2744232, 2265766]⟩,
⟨60285,124124201883,23089368253,0,0,0,0,[142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 118994827, 75688504, 75688504, 75688504, 142499978, 75688504, 75688504, 75688504, 142499978, 70812862, 57364152, 91213014, 91213014, 139928809, 167363309],[2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 3298350, 5294484, 5294484, 5294484, 2720693, 5294484, 5294484, 5294484, 2720693, 5673108, 7050288, 4363085, 4363085, 2777181, 2282859]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_24_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_24_8_0 lg mn ≤ 110019125532807113 := by decide +kernel
theorem cert : Cert pk2_29_24_8_0 ![5000000000000,1490000000000,0,0] 110019125532807113 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_24_8_0 110019125532807113 ≤ 112412495897547159 := by decide +kernel
end pk2_29_24_8_0_v

namespace pk2_29_25_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789253276993,0,0,355211137],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![145997452698,86444033165,317482416,203334616],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1065283236],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7220226752,317512712,229997874],
![0,0,0,0],
![204810551498,385322052374,59583246407,1972581453],
![4192367536180,0,0,0],
![40411109377002,0,0,0],
![0,1068704476490,70481898084,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1941986985913,121753818160,21687722230,471641473]
  | some i => match i.val with
    | 1 => ![449053924003,125186988910,18403026347,402137103]
    | 3 => ![414342916038,125186988910,18403026347,437540770]
    | 4 => ![414342916038,125186988910,18403026347,437540770]
    | 5 => ![1830156970865,119894972811,20438827230,535614048]
    | 7 => ![2009219386062,123030398015,22438558588,455152378]
    | 9 => ![1815479260861,119704932728,25914883107,506612570]
    | 10 => ![2007340562825,122994732507,22417575732,455613289]
    | 12 => ![1704552848311,120155325702,25934979530,541299406]
    | 13 => ![2011316850843,123070229782,22461983650,454637985]
    | 15 => ![2564341827403,119776782160,20336847086,544871129]
    | 16 => ![3343361697182,147261744585,48084145665,361476156]
    | 17 => ![2135666891492,121455192657,21512076321,475499093]
    | 18 => ![2101769484591,122782999613,22293043154,458348129]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125165872820,18398958208,140361184,2767682,103142248,3829866,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 95391791, 95391791, 95391791, 61354200, 61354200, 61354200, 95391791, 61354200, 61354200, 61354200, 95391791, 58375513, 39196622, 84937980, 87322098, 137460021, 165603660],[4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4157646, 4157646, 4157646, 6576555, 6576555, 6576555, 4157646, 6576555, 6576555, 6576555, 4157646, 6920120, 10405782, 4698372, 4559694, 2831419, 2312176]⟩,
⟨67524,125165872820,18398958208,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 84428028, 87322098, 137356728, 165603660],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4272795, 4272795, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6576555, 4272795, 6920120, 10645157, 4728715, 4559694, 2833689, 2312176]⟩,
⟨67524,125165872820,18398958208,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 84428028, 87322098, 137356728, 165603660],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4272795, 4272795, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6576555, 4272795, 6920120, 10645157, 4728715, 4559694, 2833689, 2312176]⟩,
⟨52162,119874716379,20434484865,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 115173298, 128074252, 106948602, 68026299, 68026299, 68026299, 128074252, 68026299, 68026299, 68026299, 130033426, 64617814, 53795003, 89583198, 89583198, 139221249, 166879243],[3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3405396, 3044023, 3691495, 5915501, 5915501, 5915501, 3044023, 5915501, 5915501, 5915501, 2994579, 6236233, 7531481, 4445440, 4445440, 2792726, 2290924]⟩,
⟨53724,123009632251,22433887200,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 140413356, 140413356, 117252389, 74580184, 74580184, 74580184, 140413356, 74580184, 74580184, 74580184, 142372530, 70749516, 58211699, 91804237, 91804237, 139754103, 167243787],[2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2766535, 2766535, 3347158, 5373078, 5373078, 5373078, 2766535, 5373078, 5373078, 5373078, 2723493, 5678153, 6941204, 4333210, 4333210, 2781019, 2284851]⟩,
⟨51492,119684707166,25909654160,0,0,0,0,[125103835, 125103835, 125103835, 125103835, 125103835, 125103835, 125103835, 125103835, 135164452, 135164452, 135164452, 85973430, 85973430, 85973430, 135164452, 85973430, 85973430, 85973430, 135164452, 81408842, 53432969, 93417437, 95665281, 139177571, 166849361],[3127228, 3127228, 3127228, 3127228, 3127228, 3127228, 3127228, 3127228, 2881852, 2881852, 2881852, 4636762, 4636762, 4636762, 2881852, 4636762, 4636762, 4636762, 2881852, 4908361, 7583181, 4251695, 4146079, 2793685, 2291422]⟩,
⟨54930,122973972537,22412910467,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 140283884, 140283884, 117144274, 74511415, 74511415, 74511415, 140283884, 74511415, 74511415, 74511415, 142243058, 70685177, 58165356, 91780932, 91780932, 139748512, 167239962],[2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2769380, 2769380, 3350187, 5378555, 5378555, 5378555, 2769380, 5378555, 5378555, 5378555, 2726337, 5683277, 6947168, 4334388, 4334388, 2781142, 2284914]⟩,
⟨51440,120135026977,25929739968,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 127520553, 127520553, 127520553, 84128303, 84128303, 84128303, 127520553, 84128303, 84128303, 84128303, 127520553, 81470462, 50696888, 91787772, 95687602, 138847475, 166623532],[3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3059533, 3059533, 3059533, 4746549, 4746549, 4746549, 3059533, 4746549, 4746549, 4746549, 3059533, 4904694, 8002272, 4334042, 4145135, 2800937, 2295184]⟩,
⟨59598,123049457547,22457272592,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 140557898, 140557898, 117373090, 74656957, 74656957, 74656957, 140557898, 74656957, 74656957, 74656957, 142517072, 70821344, 58263437, 91830254, 91830254, 139760345, 167248057],[2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2763360, 2763360, 3343777, 5366964, 5366964, 5366964, 2763360, 5366964, 5366964, 5366964, 2720317, 5672433, 6934545, 4331896, 4331896, 2780882, 2284779]⟩,
⟨49350,119756544927,20332533221,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 127444994, 127444994, 106423139, 67692070, 67692070, 67692070, 127444994, 67692070, 67692070, 67692070, 129404168, 64305115, 71904181, 89469932, 89469932, 141406038, 167751494],[3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3061649, 3061649, 3709774, 5945851, 5945851, 5945851, 3061649, 5945851, 5945851, 5945851, 3008404, 6268350, 5586196, 4451164, 4451164, 2744726, 2276392]⟩,
⟨29424,147237042579,48075410226,0,0,0,0,[170456466, 202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 170456466, 170456466, 202924353, 202924353, 158630590, 158630590, 158630590, 240450118, 158630590, 158630590, 158630590, 170456466, 149385632, 91119241, 115864143, 120287985, 143724247, 169959899],[2231326, 1839006, 2231326, 1839006, 2231326, 1839006, 1839006, 2231326, 2231326, 1839006, 1839006, 2428350, 2428350, 2428350, 1529844, 2428350, 2428350, 2428350, 2231326, 2582374, 4367823, 3386045, 3262127, 2693796, 2239599]⟩,
⟨50208,121434682776,21507564222,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 134696608, 134696608, 112478610, 71543747, 71543747, 71543747, 134696608, 71543747, 71543747, 71543747, 136655782, 67908678, 61330612, 90775222, 90775222, 140130385, 167501215],[2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2892131, 2892131, 3499132, 5614901, 5614901, 5614901, 2892131, 5614901, 5614901, 5614901, 2849088, 5926182, 6579276, 4385207, 4385207, 2772752, 2280562]⟩,
⟨47855,122762274037,22288413735,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 139515470, 139515470, 116502609, 74103274, 74103274, 74103274, 139515470, 74103274, 74103274, 74103274, 141474645, 70303328, 60494515, 91642617, 91642617, 140029514, 167432205],[2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2786262, 2786262, 3368161, 5411059, 5411059, 5411059, 2786262, 5411059, 5411059, 5411059, 2743219, 5713688, 6675712, 4341377, 4341377, 2774968, 2281711]⟩,
⟨54277,121733259769,21683142093,0,0,0,0,[133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 135780410, 135780410, 113383641, 72119406, 72119406, 72119406, 135780410, 72119406, 72119406, 72119406, 137739584, 68447254, 56553369, 90970306, 90970306, 139554033, 167106912],[2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 2868320, 2868320, 3467650, 5569055, 5569055, 5569055, 2868320, 5569055, 5569055, 5569055, 2825277, 5877275, 7154640, 4375349, 4375349, 2785414, 2287131]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_25_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_0_0 lg mn ≤ 108855980152415691 := by decide +kernel
theorem cert : Cert pk2_29_25_0_0 ![5000000000000,1490000000000,0,0] 108855980152415691 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_0_0 108855980152415691 ≤ 111182089510049387 := by decide +kernel
end pk2_29_25_0_0_v

namespace pk2_29_25_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789253276993,0,0,355211137],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![145997452698,86444033165,317482416,203334616],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1064755349],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7224136025,316757212,230075440],
![0,0,0,0],
![204810551498,335346345712,55492719787,2185628813],
![3029033975183,0,0,0],
![39874674780882,0,0,0],
![0,1143428740625,70056301867,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1941986985913,121753818160,21687722407,471641473]
  | some i => match i.val with
    | 1 => ![449053924003,125166370818,18407687619,402137230]
    | 3 => ![414342916038,125187077839,18403026278,437540770]
    | 4 => ![414342916038,125187077839,18403026278,437540770]
    | 5 => ![1830156970865,119894972811,20438827450,539333742]
    | 7 => ![2009219386062,123030398015,22438558539,455152378]
    | 9 => ![1815479279842,121359555852,25914883364,506612570]
    | 10 => ![2007340562825,122994732507,22417575706,455613289]
    | 12 => ![1704552848311,120155414630,25934979368,541299406]
    | 13 => ![2011316850843,123070229782,22461983955,454637985]
    | 15 => ![2564341827403,119776776283,20336847017,545399458]
    | 16 => ![3343361697182,160300180908,48084145822,361476156]
    | 17 => ![2135666891492,121455192657,21512076469,475499220]
    | 18 => ![2101769484591,122782999613,22293043375,458348129]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125145258078,18403618723,140361184,2767682,103142248,3829866,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 95391791, 95391791, 95391791, 61369477, 61369477, 61369477, 95391791, 61369477, 61369477, 61369477, 95391791, 58387489, 39196622, 80968007, 82783233, 132401847, 160592082],[4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4157646, 4157646, 4157646, 6574793, 6574793, 6574793, 4157646, 6574793, 6574793, 6574793, 4157646, 6918738, 10405782, 4934591, 4826583, 2942546, 2395670]⟩,
⟨67524,125165961734,18398958139,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58373196, 38340451, 80359434, 82778056, 132298554, 160586905],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4272795, 4272795, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6576555, 4272795, 6920418, 10645157, 4971234, 4826891, 2944815, 2395757]⟩,
⟨67524,125165961734,18398958139,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58373196, 38340451, 80359434, 82778056, 132298554, 160586905],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4272795, 4272795, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6576555, 4272795, 6920418, 10645157, 4971234, 4826891, 2944815, 2395757]⟩,
⟨52162,119874716379,20434485085,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 128074252, 128074252, 106948602, 68026299, 68026299, 68026299, 128074252, 68026299, 68026299, 68026299, 130028764, 64615497, 53795003, 85039152, 85039156, 134163075, 161862488],[3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3044023, 3044023, 3691495, 5915501, 5915501, 5915501, 3044023, 5915501, 5915501, 5915501, 2994682, 6236471, 7531481, 4692352, 4692352, 2903852, 2374505]⟩,
⟨53724,123009632251,22433887151,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 140413356, 140413356, 117252389, 74580184, 74580184, 74580184, 140413356, 74580184, 74580184, 74580184, 142367868, 70747199, 58211699, 87260190, 87260195, 134695929, 162227032],[2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2766535, 2766535, 3347158, 5373078, 5373078, 5373078, 2766535, 5373078, 5373078, 5373078, 2723595, 5678338, 6941204, 4562823, 4562822, 2892146, 2368432]⟩,
⟨51492,121339061506,25909654417,0,0,0,0,[125103835, 125103835, 125103835, 125103835, 125103835, 125103835, 125103835, 125103835, 135164452, 135164452, 135164452, 85973430, 85973430, 85973430, 135164452, 85973430, 85973430, 85973430, 135164452, 81406525, 53432969, 91087315, 91121240, 134119397, 161832606],[3127228, 3127228, 3127228, 3127228, 3127228, 3127228, 3127228, 3127228, 2881852, 2881852, 2881852, 4636762, 4636762, 4636762, 2881852, 4636762, 4636762, 4636762, 2881852, 4908498, 7583181, 4369437, 4367722, 2904812, 2375003]⟩,
⟨54930,122973972537,22412910441,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 140283884, 140283884, 117144274, 74511415, 74511415, 74511415, 140283884, 74511415, 74511415, 74511415, 142238396, 70682861, 58165356, 87236885, 87236890, 134690338, 162223207],[2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2769380, 2769380, 3350187, 5378555, 5378555, 5378555, 2769380, 5378555, 5378555, 5378555, 2726440, 5683462, 6947168, 4564000, 4564000, 2892268, 2368495]⟩,
⟨51440,120135115891,25929739806,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 127520553, 127520553, 127520553, 84128303, 84128303, 84128303, 127520553, 84128303, 84128303, 84128303, 127520553, 81468145, 50696888, 88262117, 91143560, 133789301, 161606777],[3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3059533, 3059533, 3059533, 4746549, 4746549, 4746549, 3059533, 4746549, 4746549, 4746549, 3059533, 4904832, 8002272, 4512195, 4366595, 2912064, 2378765]⟩,
⟨59598,123049457547,22457272897,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 140557898, 140557898, 117373090, 74656957, 74656957, 74656957, 140557898, 74656957, 74656957, 74656957, 142512410, 70819027, 58263437, 87286208, 87286213, 134702171, 162231302],[2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2763360, 2763360, 3343777, 5366964, 5366964, 5366964, 2763360, 5366964, 5366964, 5366964, 2720420, 5672617, 6934545, 4561508, 4561508, 2892009, 2368360]⟩,
⟨49350,119756539051,20332533152,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 127444994, 127444994, 106423139, 67692070, 67692070, 67692070, 127444994, 67692070, 67692070, 67692070, 129399506, 64302799, 71904181, 84925885, 84925890, 136347864, 162734739],[3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3061649, 3061649, 3709774, 5945851, 5945851, 5945851, 3061649, 5945851, 5945851, 5945851, 3008507, 6268588, 5586196, 4699092, 4699092, 2855853, 2359973]⟩,
⟨29424,160273360884,48075410383,0,0,0,0,[230389501, 230389501, 170456466, 230389501, 230389501, 230389501, 170456466, 202924353, 170456466, 202924353, 202924353, 158630590, 158630590, 158630590, 202924353, 158630590, 158630590, 158630590, 202924353, 149383315, 91119241, 115743939, 115743944, 138666073, 164943144],[1612730, 1612730, 2231326, 1612730, 1612730, 1612730, 2231326, 1839006, 2231326, 1839006, 1839006, 2428350, 2428350, 2428350, 1839006, 2428350, 2428350, 2428350, 1839006, 2582413, 4367823, 3389412, 3389412, 2804923, 2323180]⟩,
⟨50208,121434682776,21507564370,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 134696608, 134696608, 112478610, 71543747, 71543747, 71543747, 134696608, 71543747, 71543747, 71543747, 136651120, 67906361, 61330612, 86231176, 86231180, 135072211, 162484460],[2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2892131, 2892131, 3499132, 5614901, 5614901, 5614901, 2892131, 5614901, 5614901, 5614901, 2849191, 5926392, 6579276, 4621425, 4621425, 2883879, 2364143]⟩,
⟨47855,122762274037,22288413956,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 139515470, 139515470, 116502609, 74103274, 74103274, 74103274, 129133695, 74103274, 74103274, 74103274, 141469983, 70301011, 60494515, 87098571, 87098576, 134971340, 162415450],[2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2786262, 2786262, 3368161, 5411059, 5411059, 5411059, 3014346, 5411059, 5411059, 5411059, 2743322, 5713872, 6675712, 4570989, 4570989, 2886095, 2365292]⟩,
⟨54277,121733259769,21683142270,0,0,0,0,[133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 135780410, 135780410, 113383641, 72119406, 72119406, 72119406, 135780410, 72119406, 72119406, 72119406, 137734922, 68444938, 56553369, 86426260, 86426265, 134495859, 162090157],[2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 2868320, 2868320, 3467650, 5569055, 5569055, 5569055, 2868320, 5569055, 5569055, 5569055, 2825380, 5877485, 7154640, 4609818, 4609817, 2896541, 2370712]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_25_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_16_0 lg mn ≤ 107009933653430278 := by decide +kernel
theorem cert : Cert pk2_29_25_16_0 ![5000000000000,1490000000000,0,0] 107009933653430278 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_16_0 107009933653430278 ≤ 109336043011063974 := by decide +kernel
end pk2_29_25_16_0_v

namespace pk2_29_25_1_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789253276993,0,0,355211137],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![145997452698,86444033165,317482416,203334616],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1075294107],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7220226752,317512712,231684190],
![0,0,0,0],
![204810551498,385322052374,59583246407,1960884265],
![4192367536180,0,0,0],
![40411109377002,0,0,0],
![0,1068704476490,70481898084,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1808331675992,119797386091,20195086530,547728148]
  | some i => match i.val with
    | 1 => ![449053924003,125186988910,18403026347,402137103]
    | 3 => ![414342916038,125186988910,18403026347,437540770]
    | 4 => ![414342916038,125186988910,18403026347,437540770]
    | 5 => ![1830156970865,119894972811,20438827230,529709682]
    | 7 => ![2009219386062,123030398015,22438558588,455152378]
    | 9 => ![1795085603774,119651036816,26212946329,512989647]
    | 10 => ![2007340562825,122994732507,22417575732,455613289]
    | 12 => ![1704552848311,120155325702,25934979530,541299406]
    | 13 => ![2011316850843,123070229782,22461983650,454637985]
    | 15 => ![2335246321013,119776782160,20336847086,534860634]
    | 16 => ![3097350689352,147261744585,44671676369,361476156]
    | 17 => ![1926259117145,121455192657,21512076321,475499093]
    | 18 => ![1877474962447,120528896888,22546154185,487463510]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125165872820,18398958208,140361184,2767682,103142248,3829866,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 95391791, 95391791, 95391791, 61354200, 61354200, 61354200, 95391791, 61354200, 61354200, 61354200, 95391791, 58375513, 39196622, 84937980, 87322098, 137460021, 165603660],[4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4157646, 4157646, 4157646, 6576555, 6576555, 6576555, 4157646, 6576555, 6576555, 6576555, 4157646, 6920120, 10405782, 4698372, 4559694, 2831419, 2312176]⟩,
⟨67524,125165872820,18398958208,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 84428028, 87322098, 137356728, 165603660],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4272795, 4272795, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6576555, 4272795, 6920120, 10645157, 4728715, 4559694, 2833689, 2312176]⟩,
⟨67524,125165872820,18398958208,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 84428028, 87322098, 137356728, 165603660],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4272795, 4272795, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6576555, 4272795, 6920120, 10645157, 4728715, 4559694, 2833689, 2312176]⟩,
⟨52162,119874716379,20434484865,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 128074252, 128074252, 106948602, 68026299, 68026299, 68026299, 128074252, 68026299, 68026299, 68026299, 130033426, 64617814, 53795003, 89583198, 89583198, 139221249, 166879243],[3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3044023, 3044023, 3691495, 5915501, 5915501, 5915501, 3044023, 5915501, 5915501, 5915501, 2994579, 6236233, 7531481, 4445440, 4445440, 2792726, 2290924]⟩,
⟨53724,123009632251,22433887200,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 140413356, 140413356, 117252389, 74580184, 74580184, 74580184, 140413356, 74580184, 74580184, 74580184, 142372530, 70749516, 58211699, 91804237, 91804237, 139754103, 167243787],[2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2766535, 2766535, 3347158, 5373078, 5373078, 5373078, 2766535, 5373078, 5373078, 5373078, 2723493, 5678153, 6941204, 4333210, 4333210, 2781019, 2284851]⟩,
⟨51492,119630820010,26207668963,0,0,0,0,[123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 133759125, 133759125, 133759125, 86950297, 86950297, 86950297, 133759125, 86950297, 86950297, 86950297, 133759125, 82322782, 52929942, 93117824, 95996331, 139116883, 166807843],[3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 2912727, 2912727, 2912727, 4578637, 4578637, 4578637, 2912727, 4578637, 4578637, 4578637, 2912727, 4853980, 7655014, 4266834, 4132079, 2795019, 2292114]⟩,
⟨54930,122973972537,22412910467,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 140283884, 140283884, 117144274, 74511415, 74511415, 74511415, 140283884, 74511415, 74511415, 74511415, 142243058, 70685177, 58165356, 91780932, 91780932, 139748512, 167239962],[2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2769380, 2769380, 3350187, 5378555, 5378555, 5378555, 2769380, 5378555, 5378555, 5378555, 2726337, 5683277, 6947168, 4334388, 4334388, 2781142, 2284914]⟩,
⟨51440,120135026977,25929739968,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 127520553, 127520553, 127520553, 84128303, 84128303, 84128303, 127520553, 84128303, 84128303, 84128303, 127520553, 81470462, 50696888, 91787772, 95687602, 138847475, 166623532],[3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3059533, 3059533, 3059533, 4746549, 4746549, 4746549, 3059533, 4746549, 4746549, 4746549, 3059533, 4904694, 8002272, 4334042, 4145135, 2800937, 2295184]⟩,
⟨59598,123049457547,22457272592,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 140557898, 140557898, 117373090, 74656957, 74656957, 74656957, 140557898, 74656957, 74656957, 74656957, 142517072, 70821344, 58263437, 91830254, 91830254, 139760345, 167248057],[2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2763360, 2763360, 3343777, 5366964, 5366964, 5366964, 2763360, 5366964, 5366964, 5366964, 2720317, 5672433, 6934545, 4331896, 4331896, 2780882, 2284779]⟩,
⟨49350,119756544927,20332533221,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 127444994, 127444994, 106423139, 67692070, 67692070, 67692070, 127444994, 67692070, 67692070, 67692070, 129404168, 64305115, 66253382, 89469932, 89469932, 140724295, 167751494],[3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3061649, 3061649, 3709774, 5945851, 5945851, 5945851, 3061649, 5945851, 5945851, 5945851, 3008404, 6268350, 6076496, 4451164, 4451164, 2759704, 2276392]⟩,
⟨29424,147237042579,44663495266,0,0,0,0,[170456466, 202924353, 170456466, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 146945235, 202924353, 147446621, 147446621, 147446621, 223497609, 147446621, 147446621, 147446621, 202924353, 138922104, 85051209, 112249900, 116497863, 142992167, 169459057],[2231326, 1839006, 2231326, 2231326, 1839006, 1839006, 1839006, 1839006, 1839006, 2623032, 1839006, 2614679, 2614679, 2614679, 1669510, 2614679, 2614679, 2614679, 1839006, 2799298, 4691635, 3507088, 3368293, 2709880, 2247943]⟩,
⟨50208,121434682776,21507564222,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 134696608, 134696608, 112478610, 71543747, 71543747, 71543747, 134696608, 71543747, 71543747, 71543747, 136655782, 67908678, 56165429, 90775222, 90775222, 139507230, 167074892],[2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2892131, 2892131, 3499132, 5614901, 5614901, 5614901, 2892131, 5614901, 5614901, 5614901, 2849088, 5926182, 7204570, 4385207, 4385207, 2786443, 2287664]⟩,
⟨47855,120508537478,22541483650,0,0,0,0,[129375925, 129375925, 129375925, 129375925, 129375925, 129375925, 129375925, 129375925, 139436542, 139436542, 117806785, 74932816, 74932816, 74932816, 139436542, 74932816, 74932816, 74932816, 139436542, 71079433, 54962134, 91923740, 91923740, 139362058, 166975575],[3009025, 3009025, 3009025, 3009025, 3009025, 3009025, 3009025, 3009025, 2787996, 2787996, 3331629, 5346781, 5346781, 5346781, 2787996, 5346781, 5346781, 5346781, 2787996, 5651879, 7364811, 4327172, 4327172, 2789632, 2289319]⟩,
⟨47901,119777145511,20190782345,0,0,0,0,[124611290, 124611290, 124611290, 124611290, 124611290, 124611290, 124611290, 124611290, 126570278, 126570278, 105692706, 67227467, 67227467, 67227467, 126570278, 67227467, 67227467, 67227467, 128529452, 63870440, 53256666, 89312483, 89312483, 139156301, 166834810],[3141025, 3141025, 3141025, 3141025, 3141025, 3141025, 3141025, 3141025, 3086151, 3086151, 3735182, 5988041, 5988041, 5988041, 3086151, 5988041, 5988041, 5988041, 3031272, 6312995, 7608357, 4459120, 4459120, 2794153, 2291664]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_25_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_1_0 lg mn ≤ 107342107609227745 := by decide +kernel
theorem cert : Cert pk2_29_25_1_0 ![5000000000000,1490000000000,0,0] 107342107609227745 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_1_0 107342107609227745 ≤ 109622182136431796 := by decide +kernel
end pk2_29_25_1_0_v

namespace pk2_29_25_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789253276993,0,0,355211137],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,55176122826,0,214373979],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047949681],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11731567167,0,266372796],
![0,0,0,0],
![257737629861,362373373911,51953665867,2403315613],
![2892578615798,0,0,0],
![40104200514600,0,0,0],
![0,1145571981439,73684319046,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1941986985913,121753818160,21687722550,471641473]
  | some i => match i.val with
    | 1 => ![449053931252,122777288022,18948302723,402136997]
    | 3 => ![414342926652,122777288022,18948302723,437541329]
    | 4 => ![414342926652,122777288022,18948302723,437541329]
    | 5 => ![1830156970865,119895020864,20438827593,570726356]
    | 7 => ![2009219386062,123030398015,22438558569,455152378]
    | 9 => ![1795085603774,119440859917,26112507323,512989647]
    | 10 => ![2007340562825,122994732507,22417575713,455613289]
    | 12 => ![1704552848311,119493859194,25934979511,541299406]
    | 13 => ![2011316850843,123070229782,22461983710,454637985]
    | 15 => ![2564341827403,120044414105,20336847067,579983202]
    | 16 => ![3256584132216,161362392949,49183132304,361476156]
    | 17 => ![2135666891492,121455192657,21512076612,475499420]
    | 18 => ![1996189439916,122782999613,22293043162,458348129]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122756563375,18944146007,140361184,2767682,103142248,3829866,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 62100784, 62100784, 62100784, 85331174, 62100784, 62100784, 62100784, 85331174, 58100425, 36900977, 76943832, 78748531, 132401847, 160586905],[4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 6494753, 6494753, 6494753, 4674977, 6494753, 6494753, 6494753, 4674977, 6955525, 11067780, 5207609, 5082716, 2942546, 2395757]⟩,
⟨67524,122756563375,18944146007,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 76335259, 78748531, 132298554, 160586905],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 6494753, 6494753, 6494753, 4817299, 6494753, 6494753, 6494753, 4817299, 6955525, 11334972, 5249726, 5082716, 2944815, 2395757]⟩,
⟨67524,122756563375,18944146007,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 76335259, 78748531, 132298554, 160586905],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 6494753, 6494753, 6494753, 4817299, 6494753, 6494753, 6494753, 4817299, 6955525, 11334972, 5249726, 5082716, 2944815, 2395757]⟩,
⟨52162,119874764424,20434485228,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 105312746, 66985804, 66985804, 66985804, 126115264, 66985804, 66985804, 66985804, 126115264, 62670765, 51499358, 80404006, 80404010, 134163075, 161862488],[3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3748399, 6009986, 6009986, 6009986, 3098897, 6009986, 6009986, 6009986, 3098897, 6436212, 7875777, 4968150, 4968149, 2903852, 2374505]⟩,
⟨53724,123009632251,22433887181,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 115616534, 73539689, 73539689, 73539689, 138454368, 73539689, 73539689, 73539689, 138454368, 68802467, 55916054, 82625044, 82625049, 134695929, 162227032],[2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 3392981, 5455943, 5455943, 5455943, 2809574, 5455943, 5455943, 5455943, 2809574, 5845018, 7236667, 4835995, 4835995, 2892146, 2368432]⟩,
⟨51492,119420677253,26107246272,0,0,0,0,[123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 85580625, 85580625, 85580625, 123698508, 85580625, 85580625, 85580625, 123698508, 80067760, 50634297, 86705584, 86705588, 134058709, 161791088],[3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 4660134, 4660134, 4660134, 3166593, 4660134, 4660134, 4660134, 3166593, 4991419, 8012139, 4593198, 4593197, 2906145, 2375695]⟩,
⟨54930,122973972537,22412910448,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 115508418, 73470920, 73470920, 73470920, 138324896, 73470920, 73470920, 73470920, 138324896, 68738128, 55869711, 82601739, 82601744, 134690338, 162223207],[2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 3396009, 5461420, 5461420, 5461420, 2812418, 5461420, 5461420, 5461420, 2812418, 5850861, 7242631, 4837382, 4837381, 2892268, 2368495]⟩,
⟨51440,119473667921,25929739949,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 84998798, 84998798, 84998798, 117459936, 84998798, 84998798, 84998798, 117459936, 79523413, 48401243, 85118312, 86508414, 133789301, 161606777],[3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 4694754, 4694754, 4694754, 3341344, 4694754, 4694754, 4694754, 3341344, 5029091, 8391110, 4687642, 4604929, 2912064, 2378765]⟩,
⟨59598,123049457547,22457272652,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 115737234, 73616462, 73616462, 73616462, 138598910, 73616462, 73616462, 73616462, 138598910, 68874295, 55967792, 82651062, 82651066, 134702171, 162231302],[2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 3389600, 5449829, 5449829, 5449829, 2806398, 5449829, 5449829, 5449829, 2806398, 5838496, 7230008, 4834447, 4834447, 2892009, 2368360]⟩,
⟨49350,120024133396,20332533202,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 104787283, 66651575, 66651575, 66651575, 125486006, 66651575, 66651575, 66651575, 125486006, 62358066, 69608536, 80290739, 80290744, 136347864, 162129117],[3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3766678, 6040337, 6040337, 6040337, 3116523, 6040337, 6040337, 6040337, 3116523, 6468328, 5771821, 4975988, 4975988, 2855853, 2370063]⟩,
⟨29424,161335400374,49174218341,0,0,0,0,[202924353, 170456466, 202924353, 224409691, 202924353, 224409691, 170456466, 224409691, 202924353, 202924353, 202924353, 161191895, 161191895, 161191895, 202924353, 161191895, 129133695, 161191895, 202924353, 150808365, 86683165, 112329403, 112329407, 138407840, 164766478],[1839006, 2231326, 1839006, 1661995, 1839006, 1661995, 2231326, 1661995, 1839006, 1839006, 1839006, 2385677, 2385677, 2385677, 1839006, 2385677, 3014346, 2385677, 1839006, 2558671, 4594532, 3504322, 3504322, 2810596, 2326123]⟩,
⟨50208,121434682776,21507564513,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 110842755, 70503252, 70503252, 70503252, 132737620, 70503252, 70503252, 70503252, 132737620, 65961629, 59034967, 81596030, 81596034, 135072211, 162484460],[2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 3556036, 5697766, 5697766, 5697766, 2935169, 5697766, 5697766, 5697766, 2935169, 6102990, 6844058, 4897223, 4897222, 2883879, 2364143]⟩,
⟨47855,122762274037,22288413743,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 114866753, 73062779, 73062779, 73062779, 137556483, 73062779, 73062779, 73062779, 137556483, 68356279, 55594663, 82463425, 82463429, 134657154, 162200505],[2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 3416060, 5493925, 5493925, 5493925, 2829300, 5493925, 5493925, 5493925, 2829300, 5885536, 7278031, 4845611, 4845611, 2892998, 2368874]⟩,
⟨54277,121733259769,21683142413,0,0,0,0,[133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 111747785, 71078911, 71078911, 71078911, 133821422, 71078911, 71078911, 71078911, 133821422, 66500205, 54257724, 81791114, 81791119, 134495859, 162090157],[2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 3524554, 5651920, 5651920, 5651920, 2911358, 5651920, 5651920, 5651920, 2911358, 6054082, 7465403, 4885615, 4885615, 2896541, 2370712]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_25_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_24_0 lg mn ≤ 105960795714057326 := by decide +kernel
theorem cert : Cert pk2_29_25_24_0 ![5000000000000,1490000000000,0,0] 105960795714057326 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_24_0 105960795714057326 ≤ 108286905071691022 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789253276993,0,0,355211137],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,55176122826,0,214373979],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047949681],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11731567167,0,268059111],
![0,0,0,0],
![257737629861,362373373911,51953665867,2401629298],
![2892578615798,0,0,0],
![40104200514600,0,0,0],
![0,1145571981439,73684319046,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1808331675992,120252151401,20195086511,592851085]
  | some i => match i.val with
    | 1 => ![449053931252,122777288022,18948302723,402136997]
    | 3 => ![414342926652,122777288022,18948302723,437541329]
    | 4 => ![414342926652,122777288022,18948302723,437541329]
    | 5 => ![1830156970865,119895020864,20438827593,570726356]
    | 7 => ![2009219386062,123030398015,22438558569,455152378]
    | 9 => ![1795085603774,119440859917,26212946310,512989647]
    | 10 => ![2007340562825,122994732507,22417575713,455613289]
    | 12 => ![1704552848311,119493859194,25934979511,541299406]
    | 13 => ![2011316850843,123070229782,22461983710,454637985]
    | 15 => ![2335246321013,120044414105,20336847067,579983132]
    | 16 => ![3027127011443,151747136975,45561016255,361476156]
    | 17 => ![1926259117145,121455192657,21512076612,475499420]
    | 18 => ![1875185958907,120485437338,22551034574,488024901]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122756563375,18944146007,140361184,2767682,103142248,3829866,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 62100784, 62100784, 62100784, 85331174, 62100784, 62100784, 62100784, 85331174, 58100425, 36900977, 76943832, 78748531, 132401847, 160586905],[4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 6494753, 6494753, 6494753, 4674977, 6494753, 6494753, 6494753, 4674977, 6955525, 11067780, 5207609, 5082716, 2942546, 2395757]⟩,
⟨67524,122756563375,18944146007,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 76335259, 78748531, 132298554, 160586905],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 6494753, 6494753, 6494753, 4817299, 6494753, 6494753, 6494753, 4817299, 6955525, 11334972, 5249726, 5082716, 2944815, 2395757]⟩,
⟨67524,122756563375,18944146007,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 76335259, 78748531, 132298554, 160586905],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 6494753, 6494753, 6494753, 4817299, 6494753, 6494753, 6494753, 4817299, 6955525, 11334972, 5249726, 5082716, 2944815, 2395757]⟩,
⟨52162,119874764424,20434485228,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 105312746, 66985804, 66985804, 66985804, 126115264, 66985804, 66985804, 66985804, 126115264, 62670765, 51499358, 80404006, 80404010, 134163075, 161862488],[3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3748399, 6009986, 6009986, 6009986, 3098897, 6009986, 6009986, 6009986, 3098897, 6436212, 7875777, 4968150, 4968149, 2903852, 2374505]⟩,
⟨53724,123009632251,22433887181,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 115616534, 73539689, 73539689, 73539689, 138454368, 73539689, 73539689, 73539689, 138454368, 68802467, 55916054, 82625044, 82625049, 134695929, 162227032],[2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 3392981, 5455943, 5455943, 5455943, 2809574, 5455943, 5455943, 5455943, 2809574, 5845018, 7236667, 4835995, 4835995, 2892146, 2368432]⟩,
⟨51492,119420677253,26207668944,0,0,0,0,[123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 85909802, 85909802, 85909802, 123698508, 85909802, 85909802, 85909802, 123698508, 80375733, 50634297, 86705584, 86817143, 134058709, 161791088],[3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 4640548, 4640548, 4640548, 3166593, 4640548, 4640548, 4640548, 3166593, 4970106, 8012139, 4593198, 4586560, 2906145, 2375695]⟩,
⟨54930,122973972537,22412910448,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 115508418, 73470920, 73470920, 73470920, 138324896, 73470920, 73470920, 73470920, 138324896, 68738128, 55869711, 82601739, 82601744, 134690338, 162223207],[2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 3396009, 5461420, 5461420, 5461420, 2812418, 5461420, 5461420, 5461420, 2812418, 5850861, 7242631, 4837382, 4837381, 2892268, 2368495]⟩,
⟨51440,119473667921,25929739949,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 84998798, 84998798, 84998798, 117459936, 84998798, 84998798, 84998798, 117459936, 79523413, 48401243, 85118312, 86508414, 133789301, 161606777],[3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 4694754, 4694754, 4694754, 3341344, 4694754, 4694754, 4694754, 3341344, 5029091, 8391110, 4687642, 4604929, 2912064, 2378765]⟩,
⟨59598,123049457547,22457272652,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 115737234, 73616462, 73616462, 73616462, 138598910, 73616462, 73616462, 73616462, 138598910, 68874295, 55967792, 82651062, 82651066, 134702171, 162231302],[2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 3389600, 5449829, 5449829, 5449829, 2806398, 5449829, 5449829, 5449829, 2806398, 5838496, 7230008, 4834447, 4834447, 2892009, 2368360]⟩,
⟨49350,120024133396,20332533202,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 104787283, 66651575, 66651575, 66651575, 125486006, 66651575, 66651575, 66651575, 125486006, 62358066, 63957737, 80290739, 80290744, 135666121, 162129117],[3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3766678, 6040337, 6040337, 6040337, 3116523, 6040337, 6040337, 6040337, 3116523, 6468328, 6304029, 4975988, 4975988, 2870831, 2370063]⟩,
⟨29424,151721706343,45552690683,0,0,0,0,[202924353, 170456466, 208597913, 208597913, 202924353, 208597913, 170456466, 208597913, 202924353, 202924353, 202924353, 149320834, 149320834, 149320834, 202924353, 149320834, 146945235, 149320834, 202924353, 139702005, 81023449, 108306432, 108306437, 137725021, 164299338],[1839006, 2231326, 1792263, 1792263, 1839006, 1792263, 2231326, 1792263, 1839006, 1839006, 1839006, 2583454, 2583454, 2583454, 1839006, 2583454, 2623032, 2583454, 1839006, 2782164, 4931292, 3644263, 3644263, 2825597, 2333906]⟩,
⟨50208,121434682776,21507564513,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 110842755, 70503252, 70503252, 70503252, 132737620, 70503252, 70503252, 70503252, 132737620, 65961629, 53869784, 81596030, 81596034, 134449056, 162058137],[2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 3556036, 5697766, 5697766, 5697766, 2935169, 5697766, 5697766, 5697766, 2935169, 6102990, 7520802, 4897223, 4897222, 2897569, 2371245]⟩,
⟨47855,120465084988,22546363246,0,0,0,0,[129218196, 129218196, 129218196, 129218196, 129218196, 129218196, 129218196, 129218196, 129218196, 129218196, 116196076, 73908315, 73908315, 73908315, 129218196, 73908315, 73908315, 73908315, 129218196, 69147348, 52610031, 82749968, 82749972, 134297072, 161954160],[3012490, 3012490, 3012490, 3012490, 3012490, 3012490, 3012490, 3012490, 3012490, 3012490, 3376747, 5426586, 5426586, 5426586, 3012490, 5426586, 5426586, 5426586, 3012490, 5813700, 7700699, 4828562, 4828562, 2900908, 2372978]⟩,
⟨47901,120231836948,20190782326,0,0,0,0,[124611290, 124611290, 124611290, 124611290, 124611290, 124611290, 124611290, 124611290, 124611290, 124611290, 104056850, 66186972, 66186972, 66186972, 124611290, 66186972, 66186972, 66186972, 124611290, 61923391, 50961021, 80133290, 80133295, 134098127, 161818055],[3141025, 3141025, 3141025, 3141025, 3141025, 3141025, 3141025, 3141025, 3141025, 3141025, 3792086, 6082527, 6082527, 6082527, 3141025, 6082527, 6082527, 6082527, 3141025, 6512973, 7960636, 4986884, 4986884, 2905279, 2375245]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_25_25_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_25_0 lg mn ≤ 104449313422119549 := by decide +kernel
theorem cert : Cert pk2_29_25_25_0 ![5000000000000,1490000000000,0,0] 104449313422119549 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_25_0 104449313422119549 ≤ 106729387949323600 := by decide +kernel
end pk2_29_25_25_0_v

namespace pk2_29_25_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789253276993,0,0,355211137],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,55176122826,0,214373979],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047949681],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11731567167,0,266372796],
![0,0,0,0],
![257737629861,412118115413,59030279015,2002505047],
![4209168521726,0,0,0],
![40487378765789,0,0,0],
![0,1071074773191,71124584234,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1941986985913,121753818160,21687722285,471641473]
  | some i => match i.val with
    | 1 => ![449053930738,122777199094,18948303018,402137175]
    | 3 => ![414342916038,122777199094,18948303018,437540770]
    | 4 => ![414342916038,122777199094,18948303018,437540770]
    | 5 => ![1830156970865,119895032724,20438827196,570726356]
    | 7 => ![2009219386062,123030398015,22438558509,455152378]
    | 9 => ![1795085603774,119440859917,26212946258,512989647]
    | 10 => ![2007340562825,122994732507,22417575608,455613289]
    | 12 => ![1704552848311,119580699685,25934979246,541299406]
    | 13 => ![2011316850843,123070229782,22461983833,454637985]
    | 15 => ![2564341827403,120044414105,20336846802,579983202]
    | 16 => ![3356066162288,160715784372,47923249994,361476156]
    | 17 => ![2135666891492,121455192657,21512076306,475499165]
    | 18 => ![1996189439916,122782999613,22293043253,458348129]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122756474461,18944146302,140361184,2767682,103142248,3829866,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 62100784, 62100784, 62100784, 85331174, 62100784, 62100784, 62100784, 85331174, 58100425, 36900977, 83817478, 86608287, 137460021, 165603660],[4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 6494753, 6494753, 6494753, 4674977, 6494753, 6494753, 6494753, 4674977, 6955525, 11067780, 4765044, 4598987, 2831419, 2312176]⟩,
⟨67524,122756474461,18944146302,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 83307525, 86608287, 137356728, 165603660],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 6494753, 6494753, 6494753, 4817299, 6494753, 6494753, 6494753, 4817299, 6955525, 11334972, 4795386, 4598987, 2833689, 2312176]⟩,
⟨67524,122756474461,18944146302,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 83307525, 86608287, 137356728, 165603660],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 6494753, 6494753, 6494753, 4817299, 6494753, 6494753, 6494753, 4817299, 6955525, 11334972, 4795386, 4598987, 2833689, 2312176]⟩,
⟨52162,119874776282,20434484831,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 105312746, 66985804, 66985804, 66985804, 126115264, 66985804, 66985804, 66985804, 126115264, 62670765, 51499358, 88263765, 88263765, 139221249, 166879243],[3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3748399, 6009986, 6009986, 6009986, 3098897, 6009986, 6009986, 6009986, 3098897, 6436212, 7875777, 4512112, 4512112, 2792726, 2290924]⟩,
⟨53724,123009632251,22433887121,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 115616534, 73539689, 73539689, 73539689, 138454368, 73539689, 73539689, 73539689, 138454368, 68802467, 55916054, 90484804, 90484804, 139754103, 167243787],[2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 3392981, 5455943, 5455943, 5455943, 2809574, 5455943, 5455943, 5455943, 2809574, 5845018, 7236667, 4399882, 4399882, 2781019, 2284851]⟩,
⟨51492,119420677253,26207668892,0,0,0,0,[123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 85909802, 85909802, 85909802, 123698508, 85909802, 85909802, 85909802, 123698508, 80375733, 50634297, 91997321, 94676898, 139116883, 166807843],[3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 4640548, 4640548, 4640548, 3166593, 4640548, 4640548, 4640548, 3166593, 4970106, 8012139, 4323454, 4188054, 2795019, 2292114]⟩,
⟨54930,122973972537,22412910343,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 115508418, 73470920, 73470920, 73470920, 138324896, 73470920, 73470920, 73470920, 138324896, 68738128, 55869711, 90461499, 90461499, 139748512, 167239962],[2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 3396009, 5461420, 5461420, 5461420, 2812418, 5461420, 5461420, 5461420, 2812418, 5850861, 7242631, 4401059, 4401059, 2781142, 2284914]⟩,
⟨51440,119560494305,25929739684,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 84998798, 84998798, 84998798, 117459936, 84998798, 84998798, 84998798, 117459936, 79523413, 48401243, 90667269, 94368169, 138847475, 166623532],[3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 4694754, 4694754, 4694754, 3341344, 4694754, 4694754, 4694754, 3341344, 5029091, 8391110, 4390662, 4203654, 2800937, 2295184]⟩,
⟨59598,123049457547,22457272775,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 115737234, 73616462, 73616462, 73616462, 138598910, 73616462, 73616462, 73616462, 138598910, 68874295, 55967792, 90510822, 90510822, 139760345, 167248057],[2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 3389600, 5449829, 5449829, 5449829, 2806398, 5449829, 5449829, 5449829, 2806398, 5838496, 7230008, 4398567, 4398567, 2780882, 2284779]⟩,
⟨49350,120024133396,20332532937,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 104787283, 66651575, 66651575, 66651575, 125486006, 66651575, 66651575, 66651575, 125486006, 62358066, 69608536, 88150499, 88150499, 141406038, 167145872],[3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3766678, 6040337, 6040337, 6040337, 3116523, 6040337, 6040337, 6040337, 3116523, 6468328, 5771821, 4517835, 4517835, 2744726, 2286482]⟩,
⟨29424,160688896834,47914540691,0,0,0,0,[170456466, 202924353, 231264966, 231264966, 231264966, 170456466, 231264966, 231264966, 231264966, 170456466, 202924353, 157062778, 157062778, 157062778, 202924353, 157062778, 157062778, 157062778, 202924353, 146945235, 89136963, 114930287, 118789851, 143762053, 169985763],[2231326, 1839006, 1605517, 1605517, 1605517, 2231326, 1605517, 1605517, 1605517, 2231326, 1839006, 2454470, 2454470, 2454470, 1839006, 2454470, 2454470, 2454470, 1839006, 2623032, 4467989, 3413850, 3304092, 2692966, 2239168]⟩,
⟨50208,121434682776,21507564207,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 110842755, 70503252, 70503252, 70503252, 132737620, 70503252, 70503252, 70503252, 132737620, 65961629, 59034967, 89455789, 89455789, 140130385, 167501215],[2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 3556036, 5697766, 5697766, 5697766, 2935169, 5697766, 5697766, 5697766, 2935169, 6102990, 6844058, 4451878, 4451878, 2772752, 2280562]⟩,
⟨47855,122762274037,22288413834,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 114866753, 73062779, 73062779, 73062779, 137556483, 73062779, 73062779, 73062779, 137556483, 68356279, 55594663, 90323185, 90323185, 139715328, 167217260],[2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 3416060, 5493925, 5493925, 5493925, 2829300, 5493925, 5493925, 5493925, 2829300, 5885536, 7278031, 4408048, 4408048, 2781871, 2285293]⟩,
⟨54277,121733259769,21683142148,0,0,0,0,[133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 111747785, 71078911, 71078911, 71078911, 133821422, 71078911, 71078911, 71078911, 133821422, 66500205, 54257724, 89650874, 89650874, 139554033, 167106912],[2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 3524554, 5651920, 5651920, 5651920, 2911358, 5651920, 5651920, 5651920, 2911358, 6054082, 7465403, 4442021, 4442021, 2785414, 2287131]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_25_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_8_0 lg mn ≤ 107755631822997387 := by decide +kernel
theorem cert : Cert pk2_29_25_8_0 ![5000000000000,1490000000000,0,0] 107755631822997387 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_8_0 107755631822997387 ≤ 110081741180631083 := by decide +kernel
end pk2_29_25_8_0_v

namespace pk2_29_28_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227936208714,0,0,516740904],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![180578296506,83567297838,0,259193425],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1339789586],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12914816449,0,303275517],
![0,0,0,0],
![638476401635,406515708161,60741452060,1623191426],
![4081654864173,0,0,0],
![40614892423341,0,0,0],
![0,1069945138538,71076688222,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1152244798853,102885652898,22331298533,518290292]
  | some i => match i.val with
    | 1 => ![449053936190,130127833518,17285025688,402136946]
    | 3 => ![414342918667,120186048147,19534608238,437541049]
    | 4 => ![414342918667,130127833520,17285025614,437541049]
    | 5 => ![1000807980497,98424439842,17560637976,608659555]
    | 7 => ![1081310304053,100401237005,18635356316,552724779]
    | 9 => ![983171056192,97612123751,18647298214,622534981]
    | 10 => ![1081437160409,100404837063,18637543377,552648461]
    | 12 => ![948993046508,96853933387,18049974706,649424189]
    | 13 => ![1112967323689,101503427382,20138725427,537243903]
    | 15 => ![2231663267416,98424439842,17560637976,594406906]
    | 16 => ![2457355484195,137871767792,47456062153,297920115]
    | 17 => ![1886357398725,99080827571,17834654323,580566567]
    | 18 => ![1761797929992,105070869658,21029231833,488325531]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130105914817,17281139162,140361184,2767682,103142248,3829866,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 91194348, 91194348, 89062538, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 81944126, 86661483, 137460021, 165603660],[5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 4364028, 4364028, 4471749, 8023547, 8023547, 8023547, 4364028, 8023547, 8023547, 8023547, 4364028, 8399222, 11067780, 4876510, 4595822, 2831419, 2312176]⟩,
⟨67524,120165744431,19530356281,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 81434173, 89160024, 137356728, 165603660],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 4550545, 4550545, 4550545, 8371343, 8371343, 8371343, 4550545, 8371343, 8371343, 8371343, 4550545, 8762376, 11334972, 4906853, 4466823, 2833689, 2312176]⟩,
⟨67524,130105914819,17281139088,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 81434173, 86661483, 137356728, 165603660],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 4550545, 4550545, 4550545, 8371343, 8371343, 8371343, 4550545, 8371343, 8371343, 8371343, 4550545, 8762376, 11334972, 4906853, 4595822, 2833689, 2312176]⟩,
⟨52162,98407671174,17556763157,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 108355769, 108355769, 90482652, 57552875, 57552875, 57552875, 108355769, 57552875, 57552875, 57552875, 108355769, 53845479, 44888167, 86701458, 86967597, 138423639, 165909774],[3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3642547, 3642547, 4399991, 7025998, 7025998, 7025998, 3642547, 7025998, 7025998, 7025998, 3642547, 7524273, 9064216, 4593443, 4577607, 2810249, 2307076]⟩,
⟨53724,100384147218,18631302737,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 96020232, 61075139, 61075139, 61075139, 114987192, 61075139, 61075139, 61075139, 114987192, 57140849, 46873812, 87884148, 88161253, 138663198, 166497461],[3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 4131068, 6608742, 6608742, 6608742, 3411870, 6608742, 6608742, 6608742, 3411870, 7079028, 8672065, 4531294, 4517292, 2804986, 2297285]⟩,
⟨51492,97595487039,18643249844,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 115060878, 115060878, 96081764, 61114277, 61114277, 61114277, 115060878, 61114277, 61114277, 61114277, 115060878, 57177466, 44453140, 86442347, 88174516, 138371155, 166297664],[3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3409307, 3409307, 4128465, 6604228, 6604228, 6604228, 3409307, 6604228, 6604228, 6604228, 3409307, 7074315, 9154055, 4608860, 4516621, 2811402, 2300613]⟩,
⟨54930,100387746691,18633492157,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 96031502, 61082307, 61082307, 61082307, 115000688, 61082307, 61082307, 61082307, 115000688, 57147555, 46876942, 87886012, 88163682, 138663575, 166497719],[3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 4130591, 6607916, 6607916, 6607916, 3411401, 6607916, 6607916, 6607916, 3411401, 7078165, 8671472, 4531200, 4517169, 2804978, 2297280]⟩,
⟨51440,96837419838,18046016017,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 111375164, 111375164, 93004003, 59156619, 59156619, 59156619, 111375164, 59156619, 59156619, 59156619, 111375164, 55345915, 43610116, 85940224, 87511088, 138269448, 166228083],[3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3537516, 3537516, 4272586, 6830026, 6830026, 6830026, 3537516, 6830026, 6830026, 6830026, 3537516, 7310047, 9333871, 4638737, 4550145, 2813636, 2301773]⟩,
⟨59598,101486158550,20134391769,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 124263552, 124263552, 103766471, 66002255, 66002255, 66002255, 124263552, 66002255, 66002255, 66002255, 124263552, 61750574, 47654654, 88349233, 89830998, 138757403, 166561910],[3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3150766, 3150766, 3803466, 6099300, 6099300, 6099300, 3150766, 6099300, 6099300, 6099300, 3150766, 6530837, 8524104, 4507793, 4432919, 2802916, 2296211]⟩,
⟨49350,98407671174,17556775090,0,0,0,0,[107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 108355769, 108355769, 90482652, 57552875, 57552875, 57552875, 108355769, 57552875, 57552875, 57552875, 108355769, 53845479, 75248062, 86967597, 86967597, 142086421, 165909774],[3669168, 3669168, 3669168, 3669168, 3669168, 3669168, 3669168, 3669168, 3642547, 3642547, 4399991, 7025998, 7025998, 7025998, 3642547, 7025998, 7025998, 7025998, 3642547, 7524273, 5324965, 4577607, 4577607, 2729779, 2307076]⟩,
⟨29424,137848591134,47447428742,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 155531625, 155531625, 155531625, 202924353, 155531625, 155531625, 155531625, 170456466, 145512714, 80814916, 108100156, 120171506, 142758036, 169298881],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 1839006, 1839006, 2479980, 2479980, 2479980, 1839006, 2479980, 2479980, 2479980, 2231326, 2654504, 4943700, 3651438, 3265390, 2715023, 2250612]⟩,
⟨50208,99063952276,17830739600,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 91894547, 58450932, 58450932, 58450932, 110046556, 58450932, 58450932, 58450932, 110046556, 53372965, 66730851, 87271938, 87271938, 141058859, 166214115],[3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 4328647, 6911421, 6911421, 6911421, 3583732, 6911421, 6911421, 6911421, 3583732, 7591749, 6033138, 4562229, 4562229, 2752354, 2302005]⟩,
⟨47855,105053021315,21024807713,0,0,0,0,[129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 129758317, 129758317, 108354883, 68920786, 68920786, 68920786, 129758317, 68920786, 68920786, 68920786, 129758317, 64481101, 63658505, 90820055, 90820055, 140688194, 167882831],[3014346, 3014346, 3014346, 3014346, 3014346, 3014346, 3014346, 3014346, 3000624, 3000624, 3642577, 5834274, 5834274, 5834274, 3000624, 5834274, 5834274, 5834274, 3000624, 6250275, 6334762, 4382941, 4382941, 2760497, 2274204]⟩,
⟨60285,102868159532,22326582301,0,0,0,0,[122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 137792565, 137792565, 115063894, 73188157, 73188157, 73188157, 137792565, 73188157, 73188157, 73188157, 137792565, 68473580, 48623460, 88926274, 92266220, 138874285, 166641873],[3199313, 3199313, 3199313, 3199313, 3199313, 3199313, 3199313, 3199313, 2824113, 2824113, 3409202, 5483939, 5483939, 5483939, 2824113, 5483939, 5483939, 5483939, 2824113, 5874884, 8352623, 4478635, 4309866, 2800348, 2294879]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_28_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_28_12_0 lg mn ≤ 99806879077411253 := by decide +kernel
theorem cert : Cert pk2_29_28_12_0 ![5000000000000,1490000000000,0,0] 99806879077411253 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_28_12_0 99806879077411253 ≤ 102200249442151299 := by decide +kernel
end pk2_29_28_12_0_v

namespace pk2_29_28_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227936208714,0,0,516740904],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![522678093554,109760627682,1953872390,169236993],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1209938991],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8109375725,0,203978914],
![0,0,0,0],
![389446978920,384109214257,61233628575,1806142416],
![4192367536180,0,0,0],
![40411109377002,0,0,0],
![0,1070963743321,68498720852,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1152244798853,102885652898,22331298643,518290292]
  | some i => match i.val with
    | 1 => ![449053924003,129544834161,17416944413,402136946]
    | 3 => ![414342916038,119646354220,19656727701,437540955]
    | 4 => ![414342916038,129544834161,17416944413,437540955]
    | 5 => ![1000807980497,98228699579,17728319121,606510817]
    | 7 => ![1081310304053,100401237005,18635356443,552725197]
    | 9 => ![983171056192,97612123751,18647298218,618293810]
    | 10 => ![1081437160409,100404837063,18637543484,552648515]
    | 12 => ![948993046508,96853945313,18049974816,641129604]
    | 13 => ![1112967323689,101503427382,20138725656,537243903]
    | 15 => ![2226641428441,98228699579,17728319121,598539943]
    | 16 => ![2761598336464,137871767792,43603011704,297920115]
    | 17 => ![1886357398725,99080827571,17834654632,593168403]
    | 18 => ![1761797929992,105070869658,21029231944,488325531]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129523010165,17413036457,140361184,2767682,103142248,3829866,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 119525262, 119525262, 99809755, 54538404, 54538404, 54538404, 119525262, 54538404, 54538404, 54538404, 119525262, 54538404, 39196622, 84937980, 89524751, 137460021, 165603660],[5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 3283492, 3283492, 3970802, 7425321, 7425321, 7425321, 3283492, 7425321, 7425321, 7425321, 3283492, 7425321, 10405782, 4698372, 4448394, 2831419, 2312176]⟩,
⟨67524,119626138174,19652455906,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 123882262, 123882262, 111350432, 52960399, 52960399, 52960399, 123882262, 52960399, 52960399, 52960399, 123882262, 52960399, 38340451, 84428028, 92012408, 137356728, 165603660],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 3161446, 3161446, 3538376, 7650665, 7650665, 7650665, 3161446, 7650665, 7650665, 7650665, 3161446, 7650665, 10645157, 4728715, 4322691, 2833689, 2312176]⟩,
⟨67524,129523010165,17413036457,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 119525262, 119525262, 99809755, 52960399, 52960399, 52960399, 119525262, 52960399, 52960399, 52960399, 119525262, 52960399, 38340451, 84428028, 89524751, 137356728, 165603660],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 3283492, 3283492, 3970802, 7650665, 7650665, 7650665, 3283492, 7650665, 7650665, 7650665, 3283492, 7650665, 10645157, 4728715, 4448394, 2833689, 2312176]⟩,
⟨52162,98211962708,17724417063,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 121446564, 121446564, 101414141, 64506002, 64506002, 64506002, 121446564, 64506002, 64506002, 64506002, 121446564, 60350708, 47183812, 89695312, 89870585, 138423639, 165949494],[3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3229673, 3229673, 3902950, 6247717, 6247717, 6247717, 3229673, 6247717, 6247717, 6247717, 3229673, 6692299, 8613323, 4439775, 4430918, 2810249, 2306414]⟩,
⟨53724,100384147218,18631302863,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 127043329, 127043329, 106087729, 67478710, 67478710, 67478710, 127043329, 67478710, 67478710, 67478710, 127043329, 63131922, 49169457, 90878003, 90878003, 138663198, 166497461],[3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3072900, 3072900, 3721441, 5965226, 5965226, 5965226, 3072900, 5965226, 5965226, 5965226, 3072900, 6388847, 8258060, 4380013, 4380013, 2804986, 2297285]⟩,
⟨51492,97595487039,18643249848,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 127117016, 127117016, 106149261, 67517849, 67517849, 67517849, 127117016, 67517849, 67517849, 67517849, 127117016, 63168539, 46748785, 89436202, 90891266, 138371155, 166297664],[3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3070836, 3070836, 3719301, 5961672, 5961672, 5961672, 3070836, 5961672, 5961672, 5961672, 3070836, 6385086, 8695756, 4452868, 4379343, 2811402, 2300613]⟩,
⟨54930,100387746691,18633492263,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 127056825, 127056825, 106098998, 67485879, 67485879, 67485879, 127056825, 67485879, 67485879, 67485879, 127056825, 63138629, 49172587, 90879867, 90880432, 138663575, 166497719],[3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3072522, 3072522, 3721049, 5964575, 5964575, 5964575, 3072522, 5964575, 5964575, 5964575, 3072522, 6388158, 8257517, 4379919, 4379891, 2804978, 2297280]⟩,
⟨51440,96837431763,18046016127,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 123431302, 123431302, 103071499, 65560191, 65560191, 65560191, 123431302, 65560191, 65560191, 65560191, 123431302, 61336988, 45905761, 88934079, 90227838, 138269448, 166228083],[3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3174078, 3174078, 3832858, 6139443, 6139443, 6139443, 3174078, 6139443, 6139443, 6139443, 3174078, 6578540, 8855499, 4478240, 4412866, 2813636, 2301773]⟩,
⟨59598,101486158550,20134391998,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 136319690, 136319690, 113833968, 72405826, 72405826, 72405826, 136319690, 72405826, 72405826, 72405826, 136319690, 67741647, 49950299, 91343088, 92547748, 138757403, 166561910],[3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 2856472, 2856472, 3451985, 5546244, 5546244, 5546244, 2856472, 5546244, 5546244, 5546244, 2856472, 5941349, 8122822, 4356512, 4295641, 2802916, 2296211]⟩,
⟨49350,98211962708,17724428996,0,0,0,0,[106857155, 106857155, 106857155, 106857155, 106857155, 106857155, 106857155, 106857155, 121446564, 121446564, 101414141, 64506002, 64506002, 64506002, 121446564, 64506002, 64506002, 64506002, 121446564, 60350708, 77419840, 89870585, 89870585, 142071477, 165949494],[3694676, 3694676, 3694676, 3694676, 3694676, 3694676, 3694676, 3694676, 3229673, 3229673, 3902950, 6247717, 6247717, 6247717, 3229673, 6247717, 6247717, 6247717, 3229673, 6692299, 5174668, 4430918, 4430918, 2730107, 2306414]⟩,
⟨29424,137848591134,43595004199,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 149307275, 149307275, 149307275, 202924353, 149307275, 149307275, 149307275, 202924353, 139689321, 90614919, 115563758, 118608794, 143663403, 169918273],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 1839006, 2583679, 2583679, 2583679, 1839006, 2583679, 2583679, 2583679, 1839006, 2782442, 4393307, 3394459, 3309163, 2695133, 2240293]⟩,
⟨50208,99063952276,17830739909,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 122102693, 122102693, 101962043, 64854504, 64854504, 64854504, 122102693, 64854504, 64854504, 64854504, 122102693, 60676759, 69026496, 89988688, 89988688, 141058859, 166067598],[3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3211294, 3211294, 3879779, 6211923, 6211923, 6211923, 3211294, 6211923, 6211923, 6211923, 3211294, 6654692, 5824675, 4424951, 4424951, 2752354, 2304446]⟩,
⟨47855,105053021315,21024807824,0,0,0,0,[129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 141814455, 141814455, 118422380, 75324357, 75324357, 75324357, 141814455, 75324357, 75324357, 75324357, 141814455, 70472175, 65954150, 93536805, 93536805, 140688194, 167882831],[3014346, 3014346, 3014346, 3014346, 3014346, 3014346, 3014346, 3014346, 2735754, 2735754, 3314385, 5319685, 5319685, 5319685, 2735754, 5319685, 5319685, 5319685, 2735754, 5700241, 6103669, 4245663, 4245663, 2760497, 2274204]⟩,
⟨60285,102868159532,22326582411,0,0,0,0,[122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 149848702, 149848702, 125131390, 76144069, 76144069, 76144069, 149848702, 76144069, 76144069, 76144069, 149848702, 74464653, 50919105, 91920129, 94982970, 138874285, 166641873],[3199313, 3199313, 3199313, 3199313, 3199313, 3199313, 3199313, 3199313, 2574659, 2574659, 3126456, 5262957, 5262957, 5262957, 2574659, 5262957, 5262957, 5262957, 2574659, 5382279, 7967244, 4327354, 4174935, 2800348, 2294879]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_28_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_28_4_0 lg mn ≤ 100870586741147842 := by decide +kernel
theorem cert : Cert pk2_29_28_4_0 ![5000000000000,1490000000000,0,0] 100870586741147842 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_28_4_0 100870586741147842 ≤ 103263957105887888 := by decide +kernel
end pk2_29_28_4_0_v

namespace pk2_29_28_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506344408020,0,0,419409365],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![16767035737,64836496350,0,232559871],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1143267097],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11142418353,0,275066453],
![0,0,0,0],
![523879463098,414412355547,58684759272,1940375049],
![4051219394477,0,0,0],
![40645327893037,0,0,0],
![0,1069698429512,70909191118,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1611392954939,114517345045,21570467969,474216516]
  | some i => match i.val with
    | 1 => ![449053924003,120298267350,19509215540,402137667]
    | 3 => ![414342921768,120298273912,19509215540,437540869]
    | 4 => ![414342921768,120298273912,19509215540,437540869]
    | 5 => ![1414627056834,111376144856,19766902954,544087888]
    | 7 => ![1542476677475,112774562578,20647940009,496167510]
    | 9 => ![1388452939062,109567501105,22470998163,554435871]
    | 10 => ![1541724209545,112758702804,20637866323,496449664]
    | 12 => ![1327767164111,108699462133,22013998664,582682749]
    | 13 => ![1562591859218,113198645130,20917204685,488628106]
    | 15 => ![2540223427140,111376144856,19766902954,521033584]
    | 16 => ![2985206571560,142840768437,44836169841,361476156]
    | 17 => ![2159591606945,111408674234,19780677494,520451244]
    | 18 => ![2132799167713,112552715998,20507079302,500111675]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,120277945405,19504967707,140361184,2767682,103142248,3829866,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 80298973, 80298973, 80298973, 57318519, 57318519, 57318519, 80298973, 57318519, 57318519, 57318519, 80298973, 54816007, 36900977, 81496986, 86847517, 137460021, 165603660],[5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 4975418, 4975418, 4975418, 7056161, 7056161, 7056161, 4975418, 7056161, 7056161, 7056161, 4975418, 7385678, 11067780, 4903116, 4584752, 2831419, 2312176]⟩,
⟨67524,120277951965,19504967707,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 77431913, 77431913, 77431913, 55271971, 55271971, 55271971, 77431913, 55271971, 55271971, 55271971, 77431913, 52858811, 36044806, 80987034, 86847517, 137356728, 165603660],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5173832, 5173832, 5173832, 7320565, 7320565, 7320565, 5173832, 7320565, 7320565, 7320565, 5173832, 7665172, 11334972, 4933459, 4584752, 2833689, 2312176]⟩,
⟨67524,120277951965,19504967707,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 77431913, 77431913, 77431913, 55271971, 55271971, 55271971, 77431913, 55271971, 55271971, 55271971, 77431913, 52858811, 36044806, 80987034, 86847517, 137356728, 165603660],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5173832, 5173832, 5173832, 7320565, 7320565, 7320565, 5173832, 7320565, 7320565, 7320565, 5173832, 7665172, 11334972, 4933459, 4584752, 2833689, 2312176]⟩,
⟨52162,111357272258,19762669740,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 118230365, 118230365, 101850611, 64783651, 64783651, 64783651, 118230365, 64783651, 64783651, 64783651, 118230365, 60610468, 48228166, 87133722, 87133722, 138826595, 165889865],[3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3319764, 3319764, 3884491, 6219201, 6219201, 6219201, 3319764, 6219201, 6219201, 6219201, 3319764, 6662338, 8421086, 4569213, 4569213, 2801396, 2307407]⟩,
⟨53724,112755462815,20643559497,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 106390230, 67671146, 67671146, 67671146, 127405584, 67671146, 67671146, 67671146, 127405584, 63311960, 51381669, 88112262, 88112262, 139207050, 166868405],[3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3710919, 5947751, 5947751, 5947751, 3062753, 5947751, 5947751, 5947751, 3062753, 6370356, 7894329, 4519767, 4519767, 2793038, 2291105]⟩,
⟨51492,109548922311,22466328655,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 116068433, 116068433, 115783694, 73646005, 73646005, 73646005, 116068433, 73646005, 73646005, 73646005, 116068433, 68901935, 47582564, 87859156, 90137076, 138748706, 166555960],[3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3380322, 3380322, 3388298, 5447476, 5447476, 5447476, 3380322, 5447476, 5447476, 5447476, 3380322, 5835986, 8537764, 4532557, 4417453, 2803107, 2296310]⟩,
⟨54930,112739605617,20633490161,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 106338323, 67638130, 67638130, 67638130, 127343424, 67638130, 67638130, 67638130, 127343424, 63281070, 51363107, 88101074, 88101074, 139204811, 166857217],[3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3712724, 5950750, 5950750, 5950750, 3064494, 5950750, 5950750, 5950750, 3064494, 6373528, 7897255, 4520332, 4520332, 2793087, 2291291]⟩,
⟨51440,108681024347,22009396043,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 111055901, 111055901, 111055901, 72148243, 72148243, 72148243, 111055901, 72148243, 72148243, 72148243, 111055901, 67500654, 46085706, 86967597, 89629501, 138568116, 166432413],[3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3548622, 3548622, 3548622, 5566758, 5566758, 5566758, 3548622, 5566758, 5566758, 5566758, 3548622, 5963234, 8821402, 4577607, 4443101, 2807075, 2298368]⟩,
⟨59598,113179476477,20912744568,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 107777640, 68553630, 68553630, 68553630, 129067050, 68553630, 68553630, 68553630, 129067050, 64137596, 51877822, 88411326, 88411326, 139266909, 166910480],[3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3662657, 5867615, 5867615, 5867615, 3016213, 5867615, 5867615, 5867615, 3016213, 6285556, 7816119, 4504655, 4504655, 2791723, 2290404]⟩,
⟨49350,111357272258,19762681673,0,0,0,0,[121925920, 121925920, 121925920, 121925920, 121925920, 121925920, 121925920, 121925920, 121969250, 121969250, 101850611, 64783651, 64783651, 64783651, 121969250, 64783651, 64783651, 64783651, 121969250, 60610468, 75991781, 87133722, 87133722, 142176147, 165889865],[3216246, 3216246, 3216246, 3216246, 3216246, 3216246, 3216246, 3216246, 3215032, 3215032, 3884491, 6219201, 6219201, 6219201, 3215032, 6219201, 6219201, 6219201, 3215032, 6662338, 5273496, 4569213, 4569213, 2727807, 2307407]⟩,
⟨29424,142816784593,44827962017,0,0,0,0,[202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 202924353, 202924353, 146945235, 146945235, 146945235, 202924353, 146945235, 146945235, 146945235, 202924353, 137479435, 86967597, 111317678, 114977370, 143500329, 169806709],[1839006, 1839006, 1839006, 2231326, 2231326, 2231326, 2231326, 2231326, 1839006, 1839006, 1839006, 2623032, 2623032, 2623032, 1839006, 2623032, 2623032, 2623032, 1839006, 2830993, 4577607, 3539516, 3412212, 2698716, 2242151]⟩,
⟨50208,111389796352,19776446651,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 101921585, 64828795, 64828795, 64802240, 122054244, 64828795, 64828795, 64828795, 122054244, 60652705, 66603235, 87149021, 87149021, 141043462, 165905164],[3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3881490, 6214564, 6214564, 6217291, 3212652, 6214564, 6214564, 6214564, 3212652, 6657466, 6044726, 4568440, 4568440, 2752692, 2307153]⟩,
⟨47855,112533652273,20502740003,0,0,0,0,[126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 105664431, 67209491, 67209491, 67209491, 126536418, 67209491, 67209491, 67209491, 126536418, 62880043, 65942381, 87955812, 87955812, 140963733, 166711956],[3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3736166, 5989674, 5989674, 5989674, 3087100, 5989674, 5989674, 5989674, 3087100, 6414717, 6104737, 4527673, 4527673, 2754444, 2293711]⟩,
⟨60285,114497962177,21565875329,0,0,0,0,[133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 111143635, 70694624, 70694624, 70694624, 133097934, 70694624, 70694624, 70694624, 133097934, 66140673, 53081537, 89136885, 89136885, 139412131, 167009832],[2927253, 2927253, 2927253, 2927253, 2927253, 2927253, 2927253, 2927253, 2927253, 2927253, 3545570, 5682525, 5682525, 5682525, 2927253, 5682525, 5682525, 5682525, 2927253, 6086731, 7633366, 4467993, 4467993, 2788532, 2288748]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_28_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_28_8_0 lg mn ≤ 104543852751344271 := by decide +kernel
theorem cert : Cert pk2_29_28_8_0 ![5000000000000,1490000000000,0,0] 104543852751344271 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_28_8_0 104543852751344271 ≤ 106937223116084317 := by decide +kernel
end pk2_29_28_8_0_v

namespace pk2_29_29_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506344408020,0,0,419409365],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![342094479942,96027774976,384149622,216319979],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1121150837],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8109375726,0,272074400],
![0,0,0,0],
![291622393227,385804134543,61946522297,1797453732],
![4192367536180,0,0,0],
![40411109377002,0,0,0],
![0,1070148414517,67554491748,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1506323336368,112012361399,20163981963,509718537]
  | some i => match i.val with
    | 1 => ![449053924003,121585252863,19218002285,402137104]
    | 3 => ![414342916038,121585270830,19218002285,437540770]
    | 4 => ![414342916038,121585270830,19218002285,437540770]
    | 5 => ![1414627056834,110586828038,19619697413,544087888]
    | 7 => ![1542476677475,112774562578,20647939932,496167510]
    | 9 => ![1388452939062,109567501105,22470998393,554435871]
    | 10 => ![1541724209545,112758702804,20637866000,496449664]
    | 12 => ![1327767164111,108699462133,22013998443,582682749]
    | 13 => ![1562591859218,113198645130,20917204682,488628106]
    | 15 => ![2081540983419,110586828038,19619697413,535063845]
    | 16 => ![2701853696016,142840768437,41839092503,361476156]
    | 17 => ![1736297323811,111408674234,19780677713,520451258]
    | 18 => ![1623950262352,112552715998,20507078956,500111675]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,121564721854,19213801758,140361184,2767682,103142248,3829866,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 107170390, 107170390, 101001717, 58985631, 58985631, 58985631, 107170390, 58985631, 58985631, 58985631, 107170390, 58985631, 39196622, 84937980, 90573476, 137460021, 165603660],[5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 3683780, 3683780, 3920392, 6849748, 6849748, 6849748, 3683780, 6849748, 6849748, 6849748, 3683780, 6849748, 10405782, 4698372, 4395401, 2831419, 2312176]⟩,
⟨67524,121564739819,19213801758,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 104303329, 104303329, 101001717, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 84428028, 90573476, 137356728, 165603660],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 3783512, 3783512, 3920392, 7044692, 7044692, 7044692, 3783512, 7044692, 7044692, 7044692, 3783512, 7044692, 10645157, 4728715, 4395401, 2833689, 2312176]⟩,
⟨67524,121564739819,19213801758,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 104303329, 104303329, 101001717, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 84428028, 90573476, 137356728, 165603660],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 3783512, 3783512, 3920392, 7044692, 7044692, 7044692, 3783512, 7044692, 7044692, 7044692, 3783512, 7044692, 10645157, 4728715, 4395401, 2833689, 2312176]⟩,
⟨52162,110568083660,19615488112,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 123431285, 123431285, 103071485, 65560191, 65560191, 65560191, 123431285, 65560191, 65560191, 65560191, 123431285, 61336988, 50523811, 91019626, 91019626, 138826595, 166049810],[3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3174079, 3174079, 3832858, 6139443, 6139443, 6139443, 3174079, 6139443, 6139443, 6139443, 3174079, 6578540, 8029555, 4372857, 4372857, 2801396, 2304743]⟩,
⟨53724,112755462815,20643559420,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 129775934, 129775934, 108369594, 68930135, 68930135, 68930135, 129775934, 68930135, 68930135, 68930135, 129775934, 64489850, 53677314, 92161663, 92161663, 139207050, 166869529],[3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3000237, 3000237, 3642066, 5833425, 5833425, 5833425, 3000237, 5833425, 5833425, 5833425, 3000237, 6249376, 7548287, 4315150, 4315150, 2793038, 2291086]⟩,
⟨51492,109548922311,22466328885,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 141024897, 141024897, 117763058, 74904994, 74904994, 74904994, 141024897, 74904994, 74904994, 74904994, 141024897, 70079826, 49878209, 91300150, 94186477, 138748706, 166555960],[3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 2753100, 2753100, 3332854, 5348706, 5348706, 5348706, 2753100, 5348706, 5348706, 5348706, 2753100, 5731487, 8135308, 4358682, 4212835, 2803107, 2296310]⟩,
⟨54930,112739605617,20633489839,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 129713774, 129713774, 108317687, 68897119, 68897119, 68897119, 129713774, 68897119, 68897119, 68897119, 129713774, 64458961, 53658752, 92150474, 92150474, 139204811, 166867997],[3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3001602, 3001602, 3643871, 5836423, 5836423, 5836423, 3001602, 5836423, 5836423, 5836423, 3001602, 6252549, 7550938, 4315715, 4315715, 2793087, 2291111]⟩,
⟨51440,108681024347,22009395822,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 137927317, 137927317, 115408328, 73407232, 73407232, 73407232, 137927317, 73407232, 73407232, 73407232, 137927317, 68678545, 48381351, 90408591, 93678901, 138568116, 166432413],[3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 2821153, 2821153, 3398813, 5466492, 5466492, 5466492, 2821153, 5466492, 5466492, 5466492, 2821153, 5856271, 8394555, 4403733, 4238483, 2807075, 2298368]⟩,
⟨59598,113179476477,20912744565,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 131437400, 131437400, 109757004, 69812619, 69812619, 69812619, 131437400, 69812619, 69812619, 69812619, 131437400, 65315487, 54173467, 92460727, 92460727, 139266909, 166910480],[3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 2963735, 2963735, 3593804, 5753288, 5753288, 5753288, 2963735, 5753288, 5753288, 5753288, 2963735, 6164576, 7477435, 4300038, 4300038, 2791723, 2290404]⟩,
⟨49350,110568083660,19615500044,0,0,0,0,[118834108, 118834108, 118834108, 118834108, 118834108, 118834108, 118834108, 118834108, 123431285, 123431285, 103071485, 65560191, 65560191, 65560191, 123431285, 65560191, 65560191, 65560191, 123431285, 61336988, 66973705, 91019626, 91019626, 140811199, 166049810],[3302852, 3302852, 3302852, 3302852, 3302852, 3302852, 3302852, 3302852, 3174079, 3174079, 3832858, 6139443, 6139443, 6139443, 3174079, 6139443, 6139443, 6139443, 3174079, 6578540, 6011085, 4372857, 4372857, 2757795, 2304743]⟩,
⟨29424,142816784593,41831371537,0,0,0,0,[202924353, 170456466, 202924353, 170456466, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 146945235, 138381654, 138381654, 138381654, 146945235, 138381654, 138381654, 138381654, 202924353, 129467498, 82274146, 110595825, 115698011, 142657127, 169229845],[1839006, 2231326, 1839006, 2231326, 2231326, 1839006, 1839006, 2231326, 1839006, 1839006, 2623032, 2811171, 2811171, 2811171, 2623032, 2811171, 2811171, 2811171, 1839006, 3007013, 4856874, 3564625, 3390698, 2717240, 2251762]⟩,
⟨50208,111389796352,19776446870,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 124424594, 124424594, 103900949, 66087784, 66087784, 66087784, 124424594, 66087784, 66087784, 66087784, 124424594, 61830595, 58458034, 91198422, 91198422, 139783822, 166228606],[3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3146255, 3146255, 3797779, 6091534, 6091534, 6091534, 3146255, 6091534, 6091534, 6091534, 3146255, 6522504, 6910602, 4363822, 4363822, 2780366, 2301764]⟩,
⟨47855,112533652273,20502739657,0,0,0,0,[126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 128906768, 128906768, 107643795, 68468480, 68468480, 68468480, 128906768, 68468480, 68468480, 68468480, 128906768, 64057933, 55686916, 92005213, 92005213, 139449499, 167035397],[3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3020703, 3020703, 3667313, 5875347, 5875347, 5875347, 3020703, 5875347, 5875347, 5875347, 3020703, 6293738, 7266158, 4323055, 4323055, 2787711, 2288322]⟩,
⟨54277,111993385451,20159649349,0,0,0,0,[124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 126789728, 126789728, 105875958, 67344019, 67344019, 67344019, 126789728, 67344019, 67344019, 67344019, 126789728, 63005907, 52785564, 91624146, 91624146, 139099465, 166654330],[3146401, 3146401, 3146401, 3146401, 3146401, 3146401, 3146401, 3146401, 3080004, 3080004, 3728808, 5977457, 5977457, 5977457, 3080004, 5977457, 5977457, 5977457, 3080004, 6401790, 7675632, 4342310, 4342310, 2795401, 2294671]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_29_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_0_0 lg mn ≤ 103588540028744155 := by decide +kernel
theorem cert : Cert pk2_29_29_0_0 ![5000000000000,1490000000000,0,0] 103588540028744155 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_0_0 103588540028744155 ≤ 105914649386377851 := by decide +kernel
end pk2_29_29_0_0_v

namespace pk2_29_29_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227936208714,0,0,516740904],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![180578296506,83567297838,0,259193425],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1339789586],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12914816449,0,303275517],
![0,0,0,0],
![638476401635,406515708161,60741452060,1623191426],
![4081654864173,0,0,0],
![40614892423341,0,0,0],
![0,1069945138538,71076688222,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1070633855572,100739290341,18451358446,559858320]
  | some i => match i.val with
    | 1 => ![449053936190,130127833518,17285025688,402136946]
    | 3 => ![414342918667,120186048147,19534608238,437541049]
    | 4 => ![414342918667,130127833520,17285025614,437541049]
    | 5 => ![1000807980497,98424439842,17560637976,608659555]
    | 7 => ![1081310304053,100401237005,18635356316,552724779]
    | 9 => ![983171056192,97612123751,18647298214,622534981]
    | 10 => ![1081437160409,100404837063,18637543377,552648461]
    | 12 => ![948993046508,96853933387,18049974706,649424189]
    | 13 => ![1112967323689,101503427382,20138725427,537243903]
    | 15 => ![1627167801791,98424439842,17560637976,594406906]
    | 16 => ![1895442120865,137217180384,37347323026,361476156]
    | 17 => ![1333810612533,99080827571,17834654323,580566567]
    | 18 => ![1296517812600,100093837008,18448948956,559206241]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130105914817,17281139162,140361184,2767682,103142248,3829866,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 91194348, 91194348, 89062538, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 81944126, 86661483, 137460021, 165603660],[5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 4364028, 4364028, 4471749, 8023547, 8023547, 8023547, 4364028, 8023547, 8023547, 8023547, 4364028, 8399222, 11067780, 4876510, 4595822, 2831419, 2312176]⟩,
⟨67524,120165744431,19530356281,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 81434173, 89160024, 137356728, 165603660],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 4550545, 4550545, 4550545, 8371343, 8371343, 8371343, 4550545, 8371343, 8371343, 8371343, 4550545, 8762376, 11334972, 4906853, 4466823, 2833689, 2312176]⟩,
⟨67524,130105914819,17281139088,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 81434173, 86661483, 137356728, 165603660],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 4550545, 4550545, 4550545, 8371343, 8371343, 8371343, 4550545, 8371343, 8371343, 8371343, 4550545, 8762376, 11334972, 4906853, 4595822, 2833689, 2312176]⟩,
⟨52162,98407671174,17556763157,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 108355769, 108355769, 90482652, 57552875, 57552875, 57552875, 108355769, 57552875, 57552875, 57552875, 108355769, 53845479, 44888167, 86701458, 86967597, 138423639, 165909774],[3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3642547, 3642547, 4399991, 7025998, 7025998, 7025998, 3642547, 7025998, 7025998, 7025998, 3642547, 7524273, 9064216, 4593443, 4577607, 2810249, 2307076]⟩,
⟨53724,100384147218,18631302737,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 96020232, 61075139, 61075139, 61075139, 114987192, 61075139, 61075139, 61075139, 114987192, 57140849, 46873812, 87884148, 88161253, 138663198, 166497461],[3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 4131068, 6608742, 6608742, 6608742, 3411870, 6608742, 6608742, 6608742, 3411870, 7079028, 8672065, 4531294, 4517292, 2804986, 2297285]⟩,
⟨51492,97595487039,18643249844,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 115060878, 115060878, 96081764, 61114277, 61114277, 61114277, 115060878, 61114277, 61114277, 61114277, 115060878, 57177466, 44453140, 86442347, 88174516, 138371155, 166297664],[3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3409307, 3409307, 4128465, 6604228, 6604228, 6604228, 3409307, 6604228, 6604228, 6604228, 3409307, 7074315, 9154055, 4608860, 4516621, 2811402, 2300613]⟩,
⟨54930,100387746691,18633492157,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 96031502, 61082307, 61082307, 61082307, 115000688, 61082307, 61082307, 61082307, 115000688, 57147555, 46876942, 87886012, 88163682, 138663575, 166497719],[3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 4130591, 6607916, 6607916, 6607916, 3411401, 6607916, 6607916, 6607916, 3411401, 7078165, 8671472, 4531200, 4517169, 2804978, 2297280]⟩,
⟨51440,96837419838,18046016017,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 111375164, 111375164, 93004003, 59156619, 59156619, 59156619, 111375164, 59156619, 59156619, 59156619, 111375164, 55345915, 43610116, 85940224, 87511088, 138269448, 166228083],[3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3537516, 3537516, 4272586, 6830026, 6830026, 6830026, 3537516, 6830026, 6830026, 6830026, 3537516, 7310047, 9333871, 4638737, 4550145, 2813636, 2301773]⟩,
⟨59598,101486158550,20134391769,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 124263552, 124263552, 103766471, 66002255, 66002255, 66002255, 124263552, 66002255, 66002255, 66002255, 124263552, 61750574, 47654654, 88349233, 89830998, 138757403, 166561910],[3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3150766, 3150766, 3803466, 6099300, 6099300, 6099300, 3150766, 6099300, 6099300, 6099300, 3150766, 6530837, 8524104, 4507793, 4432919, 2802916, 2296211]⟩,
⟨49350,98407671174,17556775090,0,0,0,0,[107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 108355769, 108355769, 90482652, 57552875, 57552875, 57552875, 108355769, 57552875, 57552875, 57552875, 108355769, 53845479, 60337763, 86967597, 86967597, 140287562, 165909774],[3669168, 3669168, 3669168, 3669168, 3669168, 3669168, 3669168, 3669168, 3642547, 3642547, 4399991, 7025998, 7025998, 7025998, 3642547, 7025998, 7025998, 7025998, 3642547, 7524273, 6693792, 4577607, 4577607, 2769299, 2307076]⟩,
⟨29424,137194110060,37340331722,0,0,0,0,[201562473, 201562473, 201562473, 201562473, 201562473, 201562473, 201562473, 170456466, 202924353, 202924353, 170456466, 122401417, 122401417, 122401417, 220765280, 122401417, 122401417, 122401417, 202924353, 114516661, 66954936, 99844871, 108944047, 141085893, 168154910],[1855462, 1855462, 1855462, 1855462, 1855462, 1855462, 1855462, 2231326, 1839006, 1839006, 2231326, 3202927, 3202927, 3202927, 1692020, 3202927, 3202927, 3202927, 1839006, 3428238, 6012789, 3969317, 3622083, 2751760, 2269671]⟩,
⟨50208,99063952276,17830739600,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 91894547, 58450932, 58450932, 58450932, 110046556, 58450932, 58450932, 58450932, 110046556, 54685686, 53101906, 87271938, 87271938, 139414589, 166214115],[3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 4328647, 6911421, 6911421, 6911421, 3583732, 6911421, 6911421, 6911421, 3583732, 7404289, 7630457, 4562229, 4562229, 2788478, 2302005]⟩,
⟨47855,100076797156,18444943988,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 95059753, 60464211, 60464211, 60464211, 113836988, 60464211, 60464211, 60464211, 113836988, 56569275, 52182053, 87954216, 87954216, 139303613, 166896393],[3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 4171688, 6679207, 6679207, 6679207, 3451880, 6679207, 6679207, 6679207, 3451880, 7152593, 7768162, 4527753, 4527753, 2790916, 2290638]⟩,
⟨54277,100722145639,18447304037,0,0,0,0,[113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 95072168, 60472108, 60472108, 60472108, 113851856, 60472108, 60472108, 60472108, 113851856, 56576663, 46610470, 87727296, 87956892, 138631427, 166475725],[3451363, 3451363, 3451363, 3451363, 3451363, 3451363, 3451363, 3451363, 3451363, 3451363, 4171163, 6678296, 6678296, 6678296, 3451363, 6678296, 6678296, 6678296, 3451363, 7151642, 8721965, 4539220, 4527618, 2805684, 2297647]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_29_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_12_0 lg mn ≤ 97088304799354529 := by decide +kernel
theorem cert : Cert pk2_29_29_12_0 ![5000000000000,1490000000000,0,0] 97088304799354529 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_12_0 97088304799354529 ≤ 99414414156988225 := by decide +kernel
end pk2_29_29_12_0_v

namespace pk2_29_29_13_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227936208714,0,0,516740904],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![180578296506,83567297838,0,259193425],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1339789586],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12914816449,0,303275517],
![0,0,0,0],
![638476401635,406515708161,60741452060,1623191426],
![4081654864173,0,0,0],
![40614892423341,0,0,0],
![0,1069945138538,71076688222,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![998087033616,99934816706,17285025688,610799707]
  | some i => match i.val with
    | 1 => ![449053936190,130127833518,17285025688,402136946]
    | 3 => ![414342918667,120186048147,19534608238,437541049]
    | 4 => ![414342918667,130127833520,17285025614,437541049]
    | 5 => ![1000807980497,98424439842,17560637976,608659555]
    | 7 => ![1081310304053,100401237005,18635356316,552724779]
    | 9 => ![983171056192,97612123751,18647298214,622534981]
    | 10 => ![1081437160409,100404837063,18637543377,552648461]
    | 12 => ![948993046508,96853933387,18049974706,649424189]
    | 13 => ![1112967323689,106035149525,19180934789,537243903]
    | 15 => ![1391571318626,98424439842,17560637976,594406906]
    | 16 => ![1676441885142,126023417510,33407537632,346173535]
    | 17 => ![1118460734475,99080827571,17834654323,580566567]
    | 18 => ![1075999529477,100093837008,18448948956,559206241]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130105914817,17281139162,140361184,2767682,103142248,3829866,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 91194348, 91194348, 89062538, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 81944126, 86661483, 137460021, 165603660],[5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 4364028, 4364028, 4471749, 8023547, 8023547, 8023547, 4364028, 8023547, 8023547, 8023547, 4364028, 8399222, 11067780, 4876510, 4595822, 2831419, 2312176]⟩,
⟨67524,120165744431,19530356281,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 81434173, 89160024, 137356728, 165603660],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 4550545, 4550545, 4550545, 8371343, 8371343, 8371343, 4550545, 8371343, 8371343, 8371343, 4550545, 8762376, 11334972, 4906853, 4466823, 2833689, 2312176]⟩,
⟨67524,130105914819,17281139088,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 81434173, 86661483, 137356728, 165603660],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 4550545, 4550545, 4550545, 8371343, 8371343, 8371343, 4550545, 8371343, 8371343, 8371343, 4550545, 8762376, 11334972, 4906853, 4595822, 2833689, 2312176]⟩,
⟨52162,98407671174,17556763157,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 108355769, 108355769, 90482652, 57552875, 57552875, 57552875, 108355769, 57552875, 57552875, 57552875, 108355769, 53845479, 44888167, 86701458, 86967597, 138423639, 165909774],[3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3642547, 3642547, 4399991, 7025998, 7025998, 7025998, 3642547, 7025998, 7025998, 7025998, 3642547, 7524273, 9064216, 4593443, 4577607, 2810249, 2307076]⟩,
⟨53724,100384147218,18631302737,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 96020232, 61075139, 61075139, 61075139, 114987192, 61075139, 61075139, 61075139, 114987192, 57140849, 46873812, 87884148, 88161253, 138663198, 166497461],[3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 4131068, 6608742, 6608742, 6608742, 3411870, 6608742, 6608742, 6608742, 3411870, 7079028, 8672065, 4531294, 4517292, 2804986, 2297285]⟩,
⟨51492,97595487039,18643249844,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 115060878, 115060878, 96081764, 61114277, 61114277, 61114277, 115060878, 61114277, 61114277, 61114277, 115060878, 57177466, 44453140, 86442347, 88174516, 138371155, 166297664],[3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3409307, 3409307, 4128465, 6604228, 6604228, 6604228, 3409307, 6604228, 6604228, 6604228, 3409307, 7074315, 9154055, 4608860, 4516621, 2811402, 2300613]⟩,
⟨54930,100387746691,18633492157,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 96031502, 61082307, 61082307, 61082307, 115000688, 61082307, 61082307, 61082307, 115000688, 57147555, 46876942, 87886012, 88163682, 138663575, 166497719],[3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 4130591, 6607916, 6607916, 6607916, 3411401, 6607916, 6607916, 6607916, 3411401, 7078165, 8671472, 4531200, 4517169, 2804978, 2297280]⟩,
⟨51440,96837419838,18046016017,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 111375164, 111375164, 93004003, 59156619, 59156619, 59156619, 111375164, 59156619, 59156619, 59156619, 111375164, 55345915, 43610116, 85940224, 87511088, 138269448, 166228083],[3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3537516, 3537516, 4272586, 6830026, 6830026, 6830026, 3537516, 6830026, 6830026, 6830026, 3537516, 7310047, 9333871, 4638737, 4550145, 2813636, 2301773]⟩,
⟨59598,106017144541,19176756718,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 98831373, 62863209, 62863209, 62863209, 118353620, 62863209, 62863209, 62863209, 118353620, 58813736, 47654654, 88349233, 88767210, 138757403, 166561910],[3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 4012180, 6416446, 6416446, 6416446, 3316311, 6416446, 6416446, 6416446, 3316311, 6869575, 8524104, 4507793, 4486672, 2802916, 2296211]⟩,
⟨49350,98407671174,17556775090,0,0,0,0,[107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 108355769, 108355769, 90482652, 57552875, 57552875, 57552875, 108355769, 57552875, 57552875, 57552875, 108355769, 53845479, 54526615, 86967597, 86967597, 139586473, 165909774],[3669168, 3669168, 3669168, 3669168, 3669168, 3669168, 3669168, 3669168, 3642547, 3642547, 4399991, 7025998, 7025998, 7025998, 3642547, 7025998, 7025998, 7025998, 3642547, 7524273, 7427005, 4577607, 4577607, 2784702, 2307076]⟩,
⟨29424,126002165547,33401186322,0,0,0,0,[178273837, 178273837, 178273837, 178273837, 178273837, 178273837, 178273837, 178273837, 197476644, 197476644, 172135173, 109489232, 109489232, 109489232, 197476644, 109489232, 109489232, 109489232, 197476644, 102436242, 61553140, 96627453, 104568251, 140434191, 167709059],[2136866, 2136866, 2136866, 2136866, 2136866, 2136866, 2136866, 2136866, 1904832, 1904832, 2211042, 3603119, 3603119, 3603119, 1904832, 3603119, 3603119, 3603119, 1904832, 3859724, 6553609, 4105387, 3774297, 2766078, 2277099]⟩,
⟨50208,99063952276,17830739600,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 91894547, 58450932, 58450932, 58450932, 110046556, 58450932, 58450932, 58450932, 110046556, 54685686, 47790154, 87271938, 87271938, 138773750, 166214115],[3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 4328647, 6911421, 6911421, 6911421, 3583732, 6911421, 6911421, 6911421, 3583732, 7404289, 8498428, 4562229, 4562229, 2802557, 2302005]⟩,
⟨47855,100076797156,18444943988,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 95059753, 60464211, 60464211, 60464211, 113836988, 60464211, 60464211, 60464211, 113836988, 56569275, 46742818, 87806126, 87954216, 138647394, 166486649],[3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 4171688, 6679207, 6679207, 6679207, 3451880, 6679207, 6679207, 6679207, 3451880, 7152593, 8696887, 4535236, 4527753, 2805333, 2297465]⟩,
⟨47901,99917802686,17281194225,0,0,0,0,[106137182, 106137182, 106137182, 106137182, 106137182, 106137182, 106137182, 106137182, 106655138, 106655138, 89062538, 56166782, 56649589, 56649589, 106655138, 56649589, 56649589, 56649589, 106655138, 52758239, 44821053, 86661483, 86661483, 138415542, 165603660],[3719721, 3719721, 3719721, 3719721, 3719721, 3719721, 3719721, 3719721, 3701704, 3701704, 4471749, 7204396, 7142256, 7142256, 3701704, 7142256, 7142256, 7142256, 3701704, 7679534, 9078076, 4595822, 4595822, 2810427, 2312176]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_29_13_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_13_0 lg mn ≤ 95967952097220054 := by decide +kernel
theorem cert : Cert pk2_29_29_13_0 ![5000000000000,1490000000000,0,0] 95967952097220054 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_13_0 95967952097220054 ≤ 98248026624424105 := by decide +kernel
end pk2_29_29_13_0_v

namespace pk2_29_29_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506344408020,0,0,419409365],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![342094479942,96027774976,384149622,216319979],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1121150837],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8109375726,0,272074400],
![0,0,0,0],
![291622393227,335781348298,57797792353,2010050773],
![3029033975183,0,0,0],
![39874674780882,0,0,0],
![0,1144923667507,67186343356,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1506323336368,112012361399,20163982013,509718537]
  | some i => match i.val with
    | 1 => ![449053924003,121585252863,19218002285,402137230]
    | 3 => ![414342916038,121585270830,19218002285,437540770]
    | 4 => ![414342916038,121585270830,19218002285,437540770]
    | 5 => ![1414627056834,110586916966,19619697765,544087888]
    | 7 => ![1542476677475,112774562578,20647940048,496167510]
    | 9 => ![1388452939062,109567501105,22470997979,554435871]
    | 10 => ![1541724209545,112758702804,20637866000,496449664]
    | 12 => ![1327767164111,108699059866,22013998443,582682749]
    | 13 => ![1562591859218,113198645130,20917204882,488628106]
    | 15 => ![2081540983419,110586916966,19619697765,535063845]
    | 16 => ![2701853696016,142840768437,41839092576,361476156]
    | 17 => ![1736297323811,111408674234,19780677763,520451384]
    | 18 => ![1623950262352,112552715998,20507078956,500111675]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,121564721854,19213801758,140361184,2767682,103142248,3829866,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 107170390, 107170390, 101001717, 58985631, 58985631, 58985631, 107170390, 58985631, 58985631, 58985631, 107170390, 58985631, 39196622, 80968007, 85965629, 132401847, 160586905],[5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 3683780, 3683780, 3920392, 6849748, 6849748, 6849748, 3683780, 6849748, 6849748, 6849748, 3683780, 6849748, 10405782, 4934591, 4637226, 2942546, 2395757]⟩,
⟨67524,121564739819,19213801758,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 104303329, 104303329, 101001717, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 80359434, 85965629, 132298554, 160586905],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 3783512, 3783512, 3920392, 7044692, 7044692, 7044692, 3783512, 7044692, 7044692, 7044692, 3783512, 7044692, 10645157, 4971234, 4637226, 2944815, 2395757]⟩,
⟨67524,121564739819,19213801758,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 104303329, 104303329, 101001717, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 80359434, 85965629, 132298554, 160586905],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 3783512, 3783512, 3920392, 7044692, 7044692, 7044692, 3783512, 7044692, 7044692, 7044692, 3783512, 7044692, 10645157, 4971234, 4637226, 2944815, 2395757]⟩,
⟨52162,110568172573,19615488464,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 123431285, 123431285, 103071485, 65560191, 65560191, 65560191, 123431285, 65560191, 65560191, 65560191, 123431285, 61336988, 50523811, 86411775, 86411779, 133768421, 161033055],[3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3174079, 3174079, 3832858, 6139443, 6139443, 6139443, 3174079, 6139443, 6139443, 6139443, 3174079, 6578540, 8029555, 4610680, 4610679, 2912523, 2388324]⟩,
⟨53724,112755462815,20643559536,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 129775934, 129775934, 108369594, 68930135, 68930135, 68930135, 129775934, 68930135, 68930135, 68930135, 129775934, 64489850, 53677314, 87553811, 87553816, 134148876, 161852774],[3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3000237, 3000237, 3642066, 5833425, 5833425, 5833425, 3000237, 5833425, 5833425, 5833425, 3000237, 6249376, 7548287, 4547986, 4547986, 2904164, 2374667]⟩,
⟨51492,109548922311,22466328471,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 141024897, 141024897, 117763058, 74904994, 74904994, 74904994, 141024897, 74904994, 74904994, 74904994, 141024897, 70079826, 49878209, 88560563, 89578629, 133690532, 161539205],[3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 2753100, 2753100, 3332854, 5348706, 5348706, 5348706, 2753100, 5348706, 5348706, 5348706, 2753100, 5731487, 8135308, 4497114, 4445671, 2914234, 2379891]⟩,
⟨54930,112739605617,20633489839,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 129713774, 129713774, 108317687, 68897119, 68897119, 68897119, 129713774, 68897119, 68897119, 68897119, 129713774, 64458961, 53658752, 87542622, 87542627, 134146637, 161851242],[3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3001602, 3001602, 3643871, 5836423, 5836423, 5836423, 3001602, 5836423, 5836423, 5836423, 3001602, 6252549, 7550938, 4548551, 4548551, 2904213, 2374692]⟩,
⟨51440,108680622145,22009395822,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 137927317, 137927317, 115408328, 73407232, 73407232, 73407232, 129133695, 73407232, 73407232, 73407232, 137927317, 68678545, 48381351, 86967597, 89071054, 133509942, 161415658],[3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 2821153, 2821153, 3398813, 5466492, 5466492, 5466492, 3014346, 5466492, 5466492, 5466492, 2821153, 5856271, 8394555, 4577607, 4471319, 2918201, 2381949]⟩,
⟨59598,113179476477,20912744765,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 131437400, 131437400, 109757004, 69812619, 69812619, 69812619, 131437400, 69812619, 69812619, 69812619, 131437400, 65315487, 54173467, 87852875, 87852880, 134208735, 161893725],[3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 2963735, 2963735, 3593804, 5753288, 5753288, 5753288, 2963735, 5753288, 5753288, 5753288, 2963735, 6164576, 7477435, 4532874, 4532874, 2902849, 2373985]⟩,
⟨49350,110568172573,19615500396,0,0,0,0,[118834108, 118834108, 118834108, 118834108, 118834108, 118834108, 118834108, 118834108, 123431285, 123431285, 103071485, 65560191, 65560191, 65560191, 123431285, 65560191, 65560191, 65560191, 123431285, 61336988, 66973705, 86411775, 86411779, 135753025, 161033055],[3302852, 3302852, 3302852, 3302852, 3302852, 3302852, 3302852, 3302852, 3174079, 3174079, 3832858, 6139443, 6139443, 6139443, 3174079, 6139443, 6139443, 6139443, 3174079, 6578540, 6011085, 4610680, 4610679, 2868922, 2388324]⟩,
⟨29424,142816784593,41831371610,0,0,0,0,[202924353, 202924353, 170456466, 170456466, 202924353, 170456466, 170456466, 202924353, 202924353, 202924353, 202924353, 138381654, 138381654, 138381654, 250671240, 138381654, 138381654, 138381654, 202924353, 129467498, 82274146, 111090159, 111090164, 137598953, 164213090],[1839006, 1839006, 2231326, 2231326, 1839006, 2231326, 2231326, 1839006, 1839006, 1839006, 1839006, 2811171, 2811171, 2811171, 1445636, 2811171, 2811171, 2811171, 1839006, 3007013, 4856874, 3547430, 3547430, 2828367, 2335343]⟩,
⟨50208,111389796352,19776446920,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 124424594, 124424594, 103900949, 66087784, 66087784, 66087784, 124424594, 66087784, 66087784, 66087784, 124424594, 61830595, 58458034, 86590570, 86590575, 134725648, 161211851],[3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3146255, 3146255, 3797779, 6091534, 6091534, 6091534, 3146255, 6091534, 6091534, 6091534, 3146255, 6522504, 6910602, 4600041, 4600041, 2891493, 2385345]⟩,
⟨47855,112533652273,20502739657,0,0,0,0,[126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 128906768, 128906768, 107643795, 68468480, 68468480, 68468480, 128906768, 68468480, 68468480, 68468480, 128906768, 64057933, 55686916, 87397361, 87397366, 134391325, 162018642],[3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3020703, 3020703, 3667313, 5875347, 5875347, 5875347, 3020703, 5875347, 5875347, 5875347, 3020703, 6293738, 7266158, 4555891, 4555891, 2898838, 2371903]⟩,
⟨54277,111993385451,20159649399,0,0,0,0,[124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 126789728, 126789728, 105875958, 67344019, 67344019, 67344019, 126789728, 67344019, 67344019, 67344019, 126789728, 63005907, 52785564, 87016294, 87016299, 134041291, 161637575],[3146401, 3146401, 3146401, 3146401, 3146401, 3146401, 3146401, 3146401, 3080004, 3080004, 3728808, 5977457, 5977457, 5977457, 3080004, 5977457, 5977457, 5977457, 3080004, 6401790, 7675632, 4575147, 4575147, 2906528, 2378252]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_29_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_16_0 lg mn ≤ 101749801707787845 := by decide +kernel
theorem cert : Cert pk2_29_29_16_0 ![5000000000000,1490000000000,0,0] 101749801707787845 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_16_0 101749801707787845 ≤ 104075911065421541 := by decide +kernel
end pk2_29_29_16_0_v

namespace pk2_29_29_17_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506344408020,0,0,419409365],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![342094479942,95630228645,609939159,208416597],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1116349358],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7928857534,0,275431572],
![0,0,0,0],
![291622393227,336359412820,57572002816,2019398461],
![3029033975183,0,0,0],
![39874674780882,0,0,0],
![0,1144923667507,67276298346,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1394817945221,112788166859,19128047455,575063871]
  | some i => match i.val with
    | 1 => ![449053924003,121982799194,19128047455,402137230]
    | 3 => ![414342916038,121982817161,19128047455,437540770]
    | 4 => ![414342916038,121982817161,19128047455,437540770]
    | 5 => ![1414627056834,110575923528,19531734534,544087888]
    | 7 => ![1542476677475,112774562578,20647940048,496167510]
    | 9 => ![1388452939062,109567501105,22470997960,554435871]
    | 10 => ![1541724209545,112758702804,20637866014,496449664]
    | 12 => ![1327767164111,108699059866,22013998361,582682749]
    | 13 => ![1562591859218,113198645130,20917204882,488628106]
    | 15 => ![1801253283316,110575923528,19531734534,535257781]
    | 16 => ![2406550812989,140982478478,37517096463,361476156]
    | 17 => ![1477689041726,111408674234,19780677763,520451384]
    | 18 => ![1426377501392,110326898591,20661711988,539683622]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,121962203606,19123861540,140361184,2767682,103142248,3829866,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 107170390, 107170390, 101701616, 58985631, 58985631, 58985631, 107170390, 58985631, 58985631, 58985631, 107170390, 58985631, 39196622, 80968007, 85865719, 132401847, 160586905],[5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 3683780, 3683780, 3890792, 6849748, 6849748, 6849748, 3683780, 6849748, 6849748, 6849748, 3683780, 6849748, 10405782, 4934591, 4643171, 2942546, 2395757]⟩,
⟨67524,121962221571,19123861540,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 104303329, 104303329, 101701616, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 80359434, 85865719, 132298554, 160586905],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 3783512, 3783512, 3890792, 7044692, 7044692, 7044692, 3783512, 7044692, 7044692, 7044692, 3783512, 7044692, 10645157, 4971234, 4643171, 2944815, 2395757]⟩,
⟨67524,121962221571,19123861540,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 104303329, 104303329, 101701616, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 80359434, 85865719, 132298554, 160586905],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 3783512, 3783512, 3890792, 7044692, 7044692, 7044692, 3783512, 7044692, 7044692, 7044692, 3783512, 7044692, 10645157, 4971234, 4643171, 2944815, 2395757]⟩,
⟨52162,110557180921,19527539522,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 124281727, 124281727, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 50523811, 86314077, 86314081, 133768421, 161035267],[3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3150257, 3150257, 3802824, 6098424, 6098424, 6098424, 3150257, 6098424, 6098424, 6098424, 3150257, 6529796, 8029555, 4616493, 4616492, 2912523, 2388287]⟩,
⟨53724,112755462815,20643559536,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 131169141, 131169141, 109532994, 69670134, 69670134, 69670134, 131169141, 69670134, 69670134, 69670134, 131169141, 65182180, 53677314, 87553811, 87553816, 134148876, 161852774],[3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 2969628, 2969628, 3601596, 5766227, 5766227, 5766227, 2969628, 5766227, 5766227, 5766227, 2969628, 6178268, 7548287, 4547986, 4547986, 2904164, 2374667]⟩,
⟨51492,109548922311,22466328452,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 142418104, 142418104, 118926458, 75644993, 75644993, 75644993, 142418104, 75644993, 75644993, 75644993, 142418104, 70772156, 49878209, 88560563, 89578629, 133690532, 161539205],[3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 2722492, 2722492, 3300265, 5297495, 5297495, 5297495, 2722492, 5297495, 5297495, 5297495, 2722492, 5676350, 8135308, 4497114, 4445671, 2914234, 2379891]⟩,
⟨54930,112739605617,20633489853,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 131106981, 131106981, 109481087, 69637118, 69637118, 69637118, 131106981, 69637118, 69637118, 69637118, 131106981, 65151291, 53658752, 87542622, 87542627, 134146637, 161851242],[3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 2970994, 2970994, 3603402, 5769225, 5769225, 5769225, 2970994, 5769225, 5769225, 5769225, 2970994, 6181441, 7550938, 4548551, 4548551, 2904213, 2374692]⟩,
⟨51440,108680622145,22009395740,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 137927317, 137927317, 116571728, 74147230, 74147230, 74147230, 137927317, 74147230, 74147230, 74147230, 137927317, 69370875, 48381351, 86967597, 89071054, 133509942, 161415658],[3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 2821153, 2821153, 3366224, 5407559, 5407559, 5407559, 2821153, 5407559, 5407559, 5407559, 2821153, 5793402, 8394555, 4577607, 4471319, 2918201, 2381949]⟩,
⟨59598,113179476477,20912744765,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 132830607, 132830607, 110920404, 70552617, 70552617, 70552617, 132830607, 70552617, 70552617, 70552617, 132830607, 66007817, 54173467, 87852875, 87852880, 134208735, 161893725],[3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 2933126, 2933126, 3553335, 5693834, 5693834, 5693834, 2933126, 5693834, 5693834, 5693834, 2933126, 6098795, 7477435, 4532874, 4532874, 2902849, 2373985]⟩,
⟨49350,110557180921,19527551454,0,0,0,0,[118791342, 118791342, 118791342, 118791342, 118791342, 118791342, 118791342, 118791342, 124281727, 124281727, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 60060218, 86314077, 86314081, 134918944, 161035267],[3304050, 3304050, 3304050, 3304050, 3304050, 3304050, 3304050, 3304050, 3150257, 3150257, 3802824, 6098424, 6098424, 6098424, 3150257, 6098424, 6098424, 6098424, 3150257, 6529796, 6725804, 4616493, 4616492, 2887246, 2388287]⟩,
⟨29424,140958796502,37510077580,0,0,0,0,[198776420, 170456466, 198776420, 198776420, 198776420, 198776420, 198776420, 198776420, 202924353, 202924353, 196452778, 124956816, 124956816, 124956816, 227032762, 124956816, 124956816, 124956816, 170456466, 116907451, 74990295, 106289854, 106289858, 136720190, 163611898],[1889126, 2231326, 1889126, 1889126, 1889126, 1889126, 1889126, 1889126, 1839006, 1839006, 1917204, 3131346, 3131346, 3131346, 1640385, 3131346, 3131346, 3131346, 2231326, 3356820, 5342803, 3714410, 3714410, 2847673, 2345359]⟩,
⟨50208,111389796352,19776446920,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 125817801, 125817801, 105064349, 66827783, 66827783, 66827783, 125817801, 66827783, 66827783, 66827783, 125817801, 62522926, 52079281, 86590570, 86590575, 133956081, 161311761],[3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3107229, 3107229, 3757040, 6024336, 6024336, 6024336, 3107229, 6024336, 6024336, 6024336, 3107229, 6451396, 7784362, 4600041, 4600041, 2908400, 2383680]⟩,
⟨47855,110308196437,20657347570,0,0,0,0,[117816006, 117816006, 117816006, 117816006, 117816006, 117816006, 117816006, 117816006, 131254120, 131254120, 109603956, 69715270, 69715270, 69715270, 131254120, 69715270, 69715270, 69715270, 131254120, 65224409, 50813645, 87569107, 87569112, 133803388, 161616413],[3331370, 3331370, 3331370, 3331370, 3331370, 3331370, 3331370, 3331370, 2967761, 2967761, 3599128, 5762128, 5762128, 5762128, 2967761, 5762128, 5762128, 5762128, 2967761, 6173931, 7983868, 4547213, 4547213, 2911755, 2378605]⟩,
⟨47901,112769064886,19123916603,0,0,0,0,[115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 121790824, 121790824, 101701616, 64688864, 64688864, 64688864, 121790824, 64688864, 64688864, 64688864, 121790824, 60521790, 50035206, 85865714, 85865719, 133709473, 160586905],[3404389, 3404389, 3404389, 3404389, 3404389, 3404389, 3404389, 3404389, 3220030, 3220030, 3890792, 6228936, 6228936, 6228936, 3220030, 6228936, 6228936, 6228936, 3220030, 6672566, 8108117, 4643171, 4643171, 2913818, 2395757]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_29_17_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_17_0 lg mn ≤ 100254470547729470 := by decide +kernel
theorem cert : Cert pk2_29_29_17_0 ![5000000000000,1490000000000,0,0] 100254470547729470 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_17_0 100254470547729470 ≤ 102534545074933521 := by decide +kernel
end pk2_29_29_17_0_v

namespace pk2_29_29_1_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506344408020,0,0,419409365],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![342094479942,95859099862,453096829,213870252],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1126599371],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8109375725,0,276758153],
![0,0,0,0],
![291622393227,385972809658,61877575090,1789771173],
![4192367536180,0,0,0],
![40411109377002,0,0,0],
![0,1070148414517,67592658793,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1394817945221,112788077930,19179835244,570145944]
  | some i => match i.val with
    | 1 => ![449053924003,121753927981,19179835184,402137104]
    | 3 => ![414342916038,121753945945,19179835184,437540770]
    | 4 => ![414342916038,121753945945,19179835184,437540770]
    | 5 => ![1414627056834,110755831773,19550750500,544087888]
    | 7 => ![1542476677475,112774562578,20647940014,496167510]
    | 9 => ![1388452939062,109567501105,22470998393,554435871]
    | 10 => ![1541724209545,112758702804,20637866031,496449664]
    | 12 => ![1327767164111,108699462133,22013998427,582682749]
    | 13 => ![1562591859218,113198645130,20917204598,488628106]
    | 15 => ![1800683787794,110755831773,19550750500,532064983]
    | 16 => ![2400640138086,140763761910,37591950769,361476156]
    | 17 => ![1477689041726,111408674234,19780677768,520451258]
    | 18 => ![1426377501392,110326898591,20661711979,539683622]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,121733369572,19175640857,140361184,2767682,103142248,3829866,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 107170390, 107170390, 101160314, 58985631, 58985631, 58985631, 107170390, 58985631, 58985631, 58985631, 107170390, 58985631, 39196622, 84937980, 90531085, 137460021, 165603660],[5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 3683780, 3683780, 3913685, 6849748, 6849748, 6849748, 3683780, 6849748, 6849748, 6849748, 3683780, 6849748, 10405782, 4698372, 4397543, 2831419, 2312176]⟩,
⟨67524,121733387533,19175640857,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 104303329, 104303329, 101160314, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 84428028, 90531085, 137356728, 165603660],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 3783512, 3783512, 3913685, 7044692, 7044692, 7044692, 3783512, 7044692, 7044692, 7044692, 3783512, 7044692, 10645157, 4728715, 4397543, 2833689, 2312176]⟩,
⟨67524,121733387533,19175640857,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 104303329, 104303329, 101160314, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 84428028, 90531085, 137356728, 165603660],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 3783512, 3783512, 3913685, 7044692, 7044692, 7044692, 3783512, 7044692, 7044692, 7044692, 3783512, 7044692, 10645157, 4728715, 4397543, 2833689, 2312176]⟩,
⟨52162,110737059941,19546552399,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 123431285, 123431285, 103071485, 65560191, 65560191, 65560191, 123431285, 65560191, 65560191, 65560191, 123431285, 61336988, 50523811, 90943049, 90943049, 138826595, 166015624],[3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3174079, 3174079, 3832858, 6139443, 6139443, 6139443, 3174079, 6139443, 6139443, 6139443, 3174079, 6578540, 8029555, 4376727, 4376727, 2801396, 2305312]⟩,
⟨53724,112755462815,20643559502,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 130201364, 130201364, 108724850, 69156102, 69156102, 69156102, 130201364, 69156102, 69156102, 69156102, 130201364, 64701261, 53677314, 92161663, 92161663, 139207050, 166869529],[3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 2990890, 2990890, 3629708, 5812905, 5812905, 5812905, 2990890, 5812905, 5812905, 5812905, 2990890, 6227663, 7548287, 4315150, 4315150, 2793038, 2291086]⟩,
⟨51492,109548922311,22466328885,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 141450328, 141450328, 118118315, 75130961, 75130961, 75130961, 141450328, 75130961, 75130961, 75130961, 141450328, 70291236, 49878209, 91300150, 94186477, 138748706, 166555960],[3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 2743753, 2743753, 3322902, 5333068, 5333068, 5333068, 2743753, 5333068, 5333068, 5333068, 2743753, 5714651, 8135308, 4358682, 4212835, 2803107, 2296310]⟩,
⟨54930,112739605617,20633489870,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 130139204, 130139204, 108672944, 69123085, 69123085, 69123085, 130139204, 69123085, 69123085, 69123085, 130139204, 64670371, 53658752, 92150474, 92150474, 139204811, 166867997],[3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 2992256, 2992256, 3631514, 5815904, 5815904, 5815904, 2992256, 5815904, 5815904, 5815904, 2992256, 6230835, 7550938, 4315715, 4315715, 2793087, 2291111]⟩,
⟨51440,108681024347,22009395806,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 137927317, 137927317, 115763585, 73633198, 73633198, 73633198, 137927317, 73633198, 73633198, 73633198, 137927317, 68889955, 48381351, 90408591, 93678901, 138568116, 166432413],[3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 2821153, 2821153, 3388862, 5448496, 5448496, 5448496, 2821153, 5448496, 5448496, 5448496, 2821153, 5837074, 8394555, 4403733, 4238483, 2807075, 2298368]⟩,
⟨59598,113179476477,20912744481,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 131862830, 131862830, 110112260, 70038585, 70038585, 70038585, 131862830, 70038585, 70038585, 70038585, 131862830, 65526897, 54173467, 92460727, 92460727, 139266909, 166910480],[3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 2954388, 2954388, 3581446, 5734772, 5734772, 5734772, 2954388, 5734772, 5734772, 5734772, 2954388, 6142863, 7477435, 4300038, 4300038, 2791723, 2290404]⟩,
⟨49350,110737059941,19546564331,0,0,0,0,[119494951, 119494951, 119494951, 119494951, 119494951, 119494951, 119494951, 119494951, 123431285, 123431285, 103071485, 65560191, 65560191, 65560191, 123431285, 65560191, 65560191, 65560191, 123431285, 61336988, 60046171, 90943049, 90943049, 139975423, 166015624],[3284341, 3284341, 3284341, 3284341, 3284341, 3284341, 3284341, 3284341, 3174079, 3174079, 3832858, 6139443, 6139443, 6139443, 3174079, 6139443, 6139443, 6139443, 3174079, 6578540, 6727424, 4376727, 4376727, 2776157, 2305312]⟩,
⟨29424,140740115464,37584919726,0,0,0,0,[198288213, 170456466, 198288213, 198288213, 198288213, 198288213, 198288213, 198288213, 202924353, 226544554, 170456466, 124688111, 124688111, 124688111, 226544554, 124688111, 124688111, 124688111, 202924353, 116656055, 74844505, 106170581, 110980844, 141760775, 168616620],[1895026, 2231326, 1895026, 1895026, 1895026, 1895026, 1895026, 1895026, 1839006, 1644407, 2231326, 3138873, 3138873, 3138873, 1644407, 3138873, 3138873, 3138873, 1839006, 3363862, 5352893, 3718559, 3551232, 2736933, 2261979]⟩,
⟨50208,111389796352,19776446925,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 124850024, 124850024, 104256206, 66313750, 66313750, 66313750, 124850024, 66313750, 66313750, 66313750, 124850024, 62042006, 52079281, 91198422, 91198422, 139014255, 166270997],[3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3134338, 3134338, 3785151, 6071014, 6071014, 6071014, 3134338, 6071014, 6071014, 6071014, 3134338, 6500790, 7784362, 4363822, 4363822, 2797273, 2301058]⟩,
⟨47855,110308196437,20657347561,0,0,0,0,[117816006, 117816006, 117816006, 117816006, 117816006, 117816006, 117816006, 117816006, 130286343, 130286343, 108795812, 69201238, 69201238, 69201238, 130286343, 69201238, 69201238, 69201238, 130286343, 64743489, 50813645, 91857315, 92176959, 138861562, 166633168],[3331370, 3331370, 3331370, 3331370, 3331370, 3331370, 3331370, 3331370, 2989023, 2989023, 3627240, 5808807, 5808807, 5808807, 2989023, 5808807, 5808807, 5808807, 2989023, 6223325, 7983868, 4330528, 4314377, 2800628, 2295024]⟩,
⟨47901,112768975972,19175695980,0,0,0,0,[115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 121142599, 121142599, 101160314, 64344560, 64344560, 64344560, 121142599, 64344560, 64344560, 64344560, 121142599, 60199665, 50035206, 90531085, 90531085, 138767647, 165603660],[3404389, 3404389, 3404389, 3404389, 3404389, 3404389, 3404389, 3404389, 3238188, 3238188, 3913685, 6264299, 6264299, 6264299, 3238188, 6264299, 6264299, 6264299, 3238188, 6709720, 8108117, 4397543, 4397543, 2802691, 2312176]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_29_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_1_0 lg mn ≤ 102093373749586963 := by decide +kernel
theorem cert : Cert pk2_29_29_1_0 ![5000000000000,1490000000000,0,0] 102093373749586963 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_1_0 102093373749586963 ≤ 104373448276791014 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227936208714,0,0,516740904],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![522678093554,109760627682,1953872390,172112807],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1207063177],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8308872720,0,224324952],
![0,0,0,0],
![389446978920,333798831047,58850635072,1918763514],
![3029033975183,0,0,0],
![39874674780882,0,0,0],
![0,1145827096282,66427561064,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1070633855572,100739290341,18451358524,559122454]
  | some i => match i.val with
    | 1 => ![449053924003,129822040700,17354219376,402137230]
    | 3 => ![414342916038,119902969744,19598662020,437540955]
    | 4 => ![414342916038,129822040700,17354219376,437540955]
    | 5 => ![1000807980497,98540207009,17608784956,614848655]
    | 7 => ![1081310304053,100401237005,18635356244,552724632]
    | 9 => ![983171056192,97612123751,18647298218,631408049]
    | 10 => ![1081437160409,100404837063,18637543657,552648461]
    | 12 => ![948993046508,96854022315,18049974646,663496829]
    | 13 => ![1112967323689,101503427382,20138725324,537243903]
    | 15 => ![1625725837723,98540207009,17608784956,591975045]
    | 16 => ![2112469017373,137871767792,34598809106,297920115]
    | 17 => ![1333810612533,99080827571,17834654360,580566602]
    | 18 => ![1296517812600,100093837008,18448949149,559206241]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129800171673,17350321610,140361184,2767682,103142248,3829866,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 119138225, 119138225, 99486559, 54538404, 54538404, 54538404, 119138225, 54538404, 54538404, 54538404, 119138225, 54538404, 39196622, 80968007, 86808385, 132401847, 160586905],[5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 3294333, 3294333, 3984471, 7425321, 7425321, 7425321, 3294333, 7425321, 7425321, 7425321, 3294333, 7425321, 10405782, 4934591, 4587081, 2942546, 2395757]⟩,
⟨67524,119882712012,19594399657,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 123882262, 123882262, 111051243, 52960399, 52960399, 52960399, 123882262, 52960399, 52960399, 52960399, 123882262, 52960399, 38340451, 80359434, 89301217, 132298554, 160586905],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 3161446, 3161446, 3548784, 7650665, 7650665, 7650665, 3161446, 7650665, 7650665, 7650665, 3161446, 7650665, 10645157, 4971234, 4459689, 2944815, 2395757]⟩,
⟨67524,129800171673,17350321610,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 119138225, 119138225, 99486559, 52960399, 52960399, 52960399, 119138225, 52960399, 52960399, 52960399, 119138225, 52960399, 38340451, 80359434, 86808385, 132298554, 160586905],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 3294333, 3294333, 3984471, 7650665, 7650665, 7650665, 3294333, 7650665, 7650665, 7650665, 3294333, 7650665, 10645157, 4971234, 4587081, 2944815, 2395757]⟩,
⟨52162,98523419535,17604902315,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 120708992, 120708992, 100798230, 64114242, 64114242, 64114242, 120708992, 64114242, 64114242, 64114242, 120708992, 59984184, 47183812, 86645364, 87091123, 133365465, 160869643],[3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3250334, 3250334, 3928998, 6287954, 6287954, 6287954, 3250334, 6287954, 6287954, 6287954, 3250334, 6734574, 8613323, 4596781, 4571366, 2921376, 2391046]⟩,
⟨53724,100384147218,18631302664,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 127043329, 127043329, 106087729, 67478710, 67478710, 67478710, 127043329, 67478710, 67478710, 67478710, 127043329, 63131922, 49169457, 88056776, 88231303, 133605024, 161480706],[3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3072900, 3072900, 3721441, 5965226, 5965226, 5965226, 3072900, 5965226, 5965226, 5965226, 3072900, 6388847, 8258060, 4522571, 4513752, 2916113, 2380866]⟩,
⟨51492,97595487039,18643249848,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 127117016, 127117016, 106149261, 67517849, 67517849, 67517849, 127117016, 67517849, 67517849, 67517849, 127117016, 63168539, 46748785, 86336144, 88244567, 133312981, 161280909],[3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3070836, 3070836, 3719301, 5961672, 5961672, 5961672, 3070836, 5961672, 5961672, 5961672, 3070836, 6385086, 8695756, 4615180, 4513082, 2922529, 2384194]⟩,
⟨54930,100387746691,18633492436,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 127056825, 127056825, 106098998, 67485879, 67485879, 67485879, 127056825, 67485879, 67485879, 67485879, 127056825, 63138629, 49172587, 88059001, 88233733, 133605401, 161480964],[3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3072522, 3072522, 3721049, 5964575, 5964575, 5964575, 3072522, 5964575, 5964575, 5964575, 3072522, 6388158, 8257517, 4522458, 4513629, 2916104, 2380861]⟩,
⟨51440,96837508752,18046015957,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 123431302, 123431302, 103071499, 65560191, 65560191, 65560191, 123431302, 65560191, 65560191, 65560191, 123431302, 61336988, 45905761, 85736916, 87581138, 133211274, 161211328],[3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3174078, 3174078, 3832858, 6139443, 6139443, 6139443, 3174078, 6139443, 6139443, 6139443, 3174078, 6578540, 8855499, 4650835, 4546605, 2924763, 2385354]⟩,
⟨59598,101486158550,20134391666,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 136319690, 136319690, 113833968, 72405826, 72405826, 72405826, 136319690, 72405826, 72405826, 72405826, 136319690, 67741647, 49950299, 88611805, 89901048, 133699229, 161545155],[3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 2856472, 2856472, 3451985, 5546244, 5546244, 5546244, 2856472, 5546244, 5546244, 5546244, 2856472, 5941349, 8122822, 4494525, 4429379, 2914043, 2379792]⟩,
⟨49350,98523419535,17604914248,0,0,0,0,[108022021, 108022021, 108022021, 108022021, 108022021, 108022021, 108022021, 108022021, 120708992, 120708992, 100798230, 64114242, 64114242, 64114242, 120708992, 64114242, 64114242, 64114242, 120708992, 59984184, 62597841, 87091118, 87091123, 135225097, 160869643],[3654156, 3654156, 3654156, 3654156, 3654156, 3654156, 3654156, 3654156, 3250334, 3250334, 3928998, 6287954, 6287954, 6287954, 3250334, 6287954, 6287954, 6287954, 3250334, 6734574, 6443702, 4571366, 4571366, 2880520, 2391046]⟩,
⟨29424,137848591134,34592264281,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 225543917, 202924353, 188340796, 119797055, 119797055, 119797055, 202924353, 119797055, 119797055, 119797055, 202924353, 112080067, 74603699, 105961405, 105961409, 136673548, 163579989],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1652651, 1839006, 2015224, 3275879, 3275879, 3275879, 1839006, 3275879, 3275879, 3275879, 1839006, 3512996, 5371205, 3725835, 3725835, 2848698, 2345891]⟩,
⟨50208,99063952276,17830739637,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 122102693, 122102693, 101962043, 64854504, 64854504, 64854504, 122102693, 64854504, 64854504, 64854504, 122102693, 60287598, 55397551, 87341984, 87341989, 134356415, 161120509],[3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3211294, 3211294, 3879779, 6211923, 6211923, 6211923, 3211294, 6211923, 6211923, 6211923, 3211294, 6699578, 7303401, 4558690, 4558689, 2899605, 2386867]⟩,
⟨47855,100076797156,18444944181,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 125893125, 125893125, 105127249, 66867782, 66867782, 66867782, 125893125, 66867782, 66867782, 66867782, 125893125, 62560348, 54477698, 88024262, 88024267, 134245439, 161802787],[3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3105119, 3105119, 3754852, 6020703, 6020703, 6020703, 3105119, 6020703, 6020703, 6020703, 3105119, 6447552, 7433990, 4524214, 4524214, 2902043, 2375500]⟩,
⟨54277,100722145639,18447304115,0,0,0,0,[113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 125907993, 125907993, 105139664, 66875679, 66875679, 66875679, 125907993, 66875679, 66875679, 66875679, 125907993, 62567737, 48906115, 87869591, 88026943, 133573253, 161458970],[3451363, 3451363, 3451363, 3451363, 3451363, 3451363, 3451363, 3451363, 3104703, 3104703, 3754420, 6019986, 6019986, 6019986, 3104703, 6019986, 6019986, 6019986, 3104703, 6446793, 8303669, 4532029, 4524078, 2916811, 2381228]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_29_20_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_20_0 lg mn ≤ 96308450056131738 := by decide +kernel
theorem cert : Cert pk2_29_29_20_0 ![5000000000000,1490000000000,0,0] 96308450056131738 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_20_0 96308450056131738 ≤ 98634559413765434 := by decide +kernel
end pk2_29_29_20_0_v

namespace pk2_29_29_21_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227936208714,0,0,516740904],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![522678093554,108545485509,2363895228,154979853],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1224196131],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8149044883,0,180715630],
![0,0,0,0],
![389446978920,335173801057,58385960549,1965133308],
![3029033975183,0,0,0],
![39874674780882,0,0,0],
![0,1145827096282,66563499258,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![984890341280,99934905635,17272932604,627033234]
  | some i => match i.val with
    | 1 => ![449053924003,130181277614,17272932604,402136946]
    | 3 => ![414342916038,120235522394,19523413572,437540955]
    | 4 => ![414342916038,130181277614,17272932604,437540955]
    | 5 => ![1000807980497,98404385864,17552223049,612088182]
    | 7 => ![1081310304053,100401237005,18635356228,552724632]
    | 9 => ![983171056192,97612123751,18647298192,628647577]
    | 10 => ![1081437160409,100404837063,18637543577,552648543]
    | 12 => ![948993046508,96854022315,18049974979,660736356]
    | 13 => ![1112967323689,106035149525,19180935181,537243903]
    | 15 => ![1391823328828,98404385864,17552223062,594832040]
    | 16 => ![1874928884155,131960800825,30893818610,321993019]
    | 17 => ![1037078871146,99080827571,17834654530,580566629]
    | 18 => ![1075993754639,100093837008,18448949069,559206241]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130159350231,17269048043,140361184,2767682,103142248,3829866,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 121166654, 121166654, 101180401, 54538404, 54538404, 54538404, 121166654, 54538404, 54538404, 54538404, 121166654, 54538404, 39196622, 80968007, 86657402, 132401847, 160586905],[5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 3237514, 3237514, 3912836, 7425321, 7425321, 7425321, 3237514, 7425321, 7425321, 7425321, 3237514, 7425321, 10405782, 4934591, 4596064, 2942546, 2395757]⟩,
⟨67524,120215210641,19519163433,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 123882262, 123882262, 112776197, 52960399, 52960399, 52960399, 123882262, 52960399, 52960399, 52960399, 123882262, 52960399, 38340451, 80359434, 89156941, 132298554, 160586905],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 3161446, 3161446, 3488780, 7650665, 7650665, 7650665, 3161446, 7650665, 7650665, 7650665, 3161446, 7650665, 10645157, 4971234, 4466979, 2944815, 2395757]⟩,
⟨67524,130159350231,17269048043,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 121166654, 121166654, 101180401, 52960399, 52960399, 52960399, 121166654, 52960399, 52960399, 52960399, 121166654, 52960399, 38340451, 80359434, 86657402, 132298554, 160586905],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 3237514, 3237514, 3912836, 7650665, 7650665, 7650665, 3237514, 7650665, 7650665, 7650665, 3237514, 7650665, 10645157, 4971234, 4596064, 2944815, 2395757]⟩,
⟨52162,98387620453,17548349597,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 122889982, 122889982, 102619469, 65272670, 65272670, 65272670, 122889982, 65272670, 65272670, 65272670, 122889982, 61067989, 47183812, 86645364, 86967601, 133365465, 160897104],[3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3189241, 3189241, 3851975, 6168974, 6168974, 6168974, 3189241, 6168974, 6168974, 6168974, 3189241, 6609567, 8613323, 4596781, 4577607, 2921376, 2390589]⟩,
⟨53724,100384147218,18631302648,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 129573327, 129573327, 108200407, 68822512, 68822512, 68822512, 129573327, 68822512, 68822512, 68822512, 129573327, 64389160, 49169457, 88056776, 88170603, 133605024, 161480706],[3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3004688, 3004688, 3647951, 5843198, 5843198, 5843198, 3004688, 5843198, 5843198, 5843198, 3004688, 6259718, 8258060, 4522571, 4516819, 2916113, 2380866]⟩,
⟨51492,97595487039,18643249822,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 129647013, 129647013, 108261939, 68457768, 68457768, 68457768, 129647013, 68457768, 68457768, 68457768, 129647013, 64425777, 46748785, 86336144, 88183867, 133312981, 161280909],[3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3003069, 3003069, 3645811, 5876320, 5876320, 5876320, 3003069, 5876320, 5876320, 5876320, 3003069, 6255957, 8695756, 4615180, 4516149, 2922529, 2384194]⟩,
⟨54930,100387746691,18633492356,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 129586823, 129586823, 108211676, 68829680, 68829680, 68829680, 129586823, 68829680, 68829680, 68829680, 129586823, 64395867, 49172587, 88059001, 88173033, 133605401, 161480964],[3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3004391, 3004391, 3647559, 5842547, 5842547, 5842547, 3004391, 5842547, 5842547, 5842547, 3004391, 6259029, 8257517, 4522458, 4516696, 2916104, 2380861]⟩,
⟨51440,96837508752,18046016290,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 125961299, 125961299, 105184177, 66903993, 66903993, 66903993, 125961299, 66903993, 66903993, 66903993, 125961299, 62594226, 45905761, 85736916, 87520439, 133211274, 161211328],[3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3103210, 3103210, 3752872, 6017415, 6017415, 6017415, 3103210, 6017415, 6017415, 6017415, 3103210, 6444073, 8855499, 4650835, 4549672, 2924763, 2385354]⟩,
⟨59598,106017144541,19176757110,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 132939755, 132939755, 111011548, 70610582, 70610582, 70610582, 132939755, 70610582, 70610582, 70610582, 132939755, 66062048, 49950299, 88611805, 88776561, 133699229, 161545155],[3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 2930728, 2930728, 3550164, 5689218, 5689218, 5689218, 2930728, 5689218, 5689218, 5689218, 2930728, 6093871, 8122822, 4494525, 4486200, 2914043, 2379792]⟩,
⟨49350,98387620453,17548361543,0,0,0,0,[107515042, 107515042, 107515042, 107515042, 107515042, 107515042, 107515042, 107515042, 122889982, 122889982, 102619469, 65272670, 65272670, 65272670, 122889982, 65272670, 65272670, 65272670, 122889982, 61067989, 56828476, 86967597, 86967601, 134529049, 160897104],[3671792, 3671792, 3671792, 3671792, 3671792, 3671792, 3671792, 3671792, 3189241, 3189241, 3851975, 6168974, 6168974, 6168974, 3189241, 6168974, 6168974, 6168974, 3189241, 6609567, 7119232, 4577607, 4577607, 2895812, 2390589]⟩,
⟨29424,131938584369,30887875640,0,0,0,0,[190626576, 190626576, 190626576, 190626576, 190626576, 190626576, 190626576, 190626576, 205212711, 202924353, 170456466, 108998185, 108998185, 108998185, 205212711, 108998185, 108998185, 108998185, 202924353, 101976829, 68744607, 101785688, 101785693, 135966676, 163096393],[1987604, 1987604, 1987604, 1987604, 1987604, 1987604, 1987604, 1987604, 1820153, 1839006, 2231326, 3620200, 3620200, 3620200, 1820153, 3620200, 3620200, 3620200, 1839006, 3879153, 5850273, 3887237, 3887237, 2864228, 2353948]⟩,
⟨50208,99063952276,17830739807,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 124632691, 124632691, 104074721, 66198305, 66198305, 66198305, 124632691, 66198305, 66198305, 66198305, 124632691, 61933997, 48078456, 87281284, 87281289, 133473400, 161210792],[3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3140426, 3140426, 3791465, 6081497, 6081497, 6081497, 3140426, 6081497, 6081497, 6081497, 3140426, 6511884, 8447015, 4561757, 4561756, 2919004, 2385363]⟩,
⟨47855,100076797156,18444944101,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 128423123, 128423123, 107239927, 68211584, 68211584, 68211584, 128423123, 68211584, 68211584, 68211584, 128423123, 63817586, 49038318, 87963562, 87963567, 133589203, 161469882],[3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3034250, 3034250, 3681362, 5898675, 5898675, 5898675, 3034250, 5898675, 5898675, 5898675, 3034250, 6318423, 8280772, 4527281, 4527281, 2916460, 2381046]⟩,
⟨47901,99917891600,17269103106,0,0,0,0,[104733840, 104733840, 104733840, 104733840, 104733840, 104733840, 104733840, 104733840, 121166654, 121166654, 101180401, 64357328, 64357328, 64357328, 121166654, 64357328, 64357328, 64357328, 121166654, 60211611, 46791193, 86366288, 86657402, 133318097, 160586905],[3768537, 3768537, 3768537, 3768537, 3768537, 3768537, 3768537, 3768537, 3237514, 3237514, 3912836, 6262987, 6262987, 6262987, 3237514, 6262987, 6262987, 6262987, 3237514, 6708342, 8687720, 4613386, 4596064, 2922416, 2395757]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_29_21_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_21_0 lg mn ≤ 95188691489609089 := by decide +kernel
theorem cert : Cert pk2_29_29_21_0 ![5000000000000,1490000000000,0,0] 95188691489609089 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_21_0 95188691489609089 ≤ 97468766016813140 := by decide +kernel
end pk2_29_29_21_0_v

namespace pk2_29_29_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506344408020,0,0,419409365],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![16903509109,64835444171,0,232559871],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1142916635],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11140736235,0,275033268],
![0,0,0,0],
![523742989726,364352342298,52622962163,2299721481],
![2817104943067,0,0,0],
![40179674187331,0,0,0],
![0,1144513643802,72452309765,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1506323336368,112012361399,20163981986,509718537]
  | some i => match i.val with
    | 1 => ![449053924003,120290311883,19511015632,402137071]
    | 3 => ![414342937713,120290326300,19511015632,437540937]
    | 4 => ![414342937713,120290326300,19511015632,437540937]
    | 5 => ![1414627056834,111371852440,19769531297,544087888]
    | 7 => ![1542476677475,112774562578,20647940021,496167510]
    | 9 => ![1388452939062,109567501105,22470998138,554435871]
    | 10 => ![1541724209545,112758702804,20637866297,496449664]
    | 12 => ![1327767164111,108699059866,22013998639,582682749]
    | 13 => ![1562591859218,113198645130,20917204855,488628106]
    | 15 => ![2077053555047,111371852440,19769531297,521114756]
    | 16 => ![2471185146954,142840768437,44760369517,361476156]
    | 17 => ![1736297323811,111408674234,19780677736,520451192]
    | 18 => ![1699345903433,112552715998,20507079312,500111675]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,120269991230,19506767507,140361184,2767682,103142248,3829866,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 80310246, 80310246, 80310246, 57326565, 57326565, 57326565, 80310246, 57326565, 57326565, 57326565, 80310246, 54823702, 36900977, 75620584, 80116885, 132401847, 160586905],[5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 4974638, 4974638, 4974638, 7055125, 7055125, 7055125, 4974638, 7055125, 7055125, 7055125, 4974638, 7384580, 11067780, 5299184, 4988020, 2942546, 2395757]⟩,
⟨67524,120270005645,19506767507,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 77443185, 77443185, 77443185, 55280018, 55280018, 55280018, 77443185, 55280018, 55280018, 55280018, 77443185, 52866506, 36044806, 75012012, 80116885, 132298554, 160586905],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5173052, 5173052, 5173052, 7319416, 7319416, 7319416, 5173052, 7319416, 7319416, 7319416, 5173052, 7664073, 11334972, 5341300, 4988020, 2944815, 2395757]⟩,
⟨67524,120270005645,19506767507,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 77443185, 77443185, 77443185, 55280018, 55280018, 55280018, 77443185, 55280018, 55280018, 55280018, 77443185, 52866506, 36044806, 75012012, 80116885, 132298554, 160586905],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5173052, 5173052, 5173052, 7319416, 7319416, 7319416, 5173052, 7319416, 7319416, 7319416, 5173052, 7664073, 11334972, 5341300, 4988020, 2944815, 2395757]⟩,
⟨52162,111352980539,19765297656,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 118241637, 118241637, 101864151, 64792264, 64792264, 64792264, 118241637, 64792264, 64792264, 64792264, 118241637, 60618526, 48228166, 80404006, 80404010, 133768421, 160874030],[3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3319448, 3319448, 3883919, 6218316, 6218316, 6218316, 3319448, 6218316, 6218316, 6218316, 3319448, 6661408, 8421086, 4968150, 4968149, 2912523, 2390973]⟩,
⟨53724,112755462815,20643559509,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 106390230, 67671146, 67671146, 67671146, 127405584, 67671146, 67671146, 67671146, 127405584, 63311960, 51381669, 81379627, 81379631, 134148876, 161849651],[3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3710919, 5947751, 5947751, 5947751, 3062753, 5947751, 5947751, 5947751, 3062753, 6370356, 7894329, 4910099, 4910099, 2904164, 2374719]⟩,
⟨51492,109548922311,22466328630,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 116079705, 116079705, 115783694, 73646005, 73646005, 73646005, 116079705, 73646005, 73646005, 73646005, 116079705, 68901935, 47582564, 83213141, 83404445, 133690532, 161539205],[3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3380007, 3380007, 3388298, 5447476, 5447476, 5447476, 3380007, 5447476, 5447476, 5447476, 3380007, 5835986, 8537764, 4801002, 4789620, 2914234, 2379891]⟩,
⟨54930,112739605617,20633490136,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 106338323, 67638130, 67638130, 67638130, 127343424, 67638130, 67638130, 67638130, 127343424, 63281070, 51363107, 81368438, 81368443, 134146637, 161838462],[3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3712724, 5950750, 5950750, 5950750, 3064494, 5950750, 5950750, 5950750, 3064494, 6373528, 7897255, 4910765, 4910764, 2904213, 2374905]⟩,
⟨51440,108680622145,22009396018,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 111067173, 111067173, 111067173, 72148243, 72148243, 72148243, 111067173, 72148243, 72148243, 72148243, 111067173, 67500654, 46085706, 82149162, 82896870, 133509942, 161415658],[3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3548229, 3548229, 3548229, 5566758, 5566758, 5566758, 3548229, 5566758, 5566758, 5566758, 3548229, 5963234, 8821402, 4864311, 4819821, 2918201, 2381949]⟩,
⟨59598,113179476477,20912744738,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 107777640, 68553630, 68553630, 68553630, 129067050, 68553630, 68553630, 68553630, 129067050, 64137596, 51877822, 81678691, 81678695, 134208735, 161893725],[3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3662657, 5867615, 5867615, 5867615, 3016213, 5867615, 5867615, 5867615, 3016213, 6285556, 7816119, 4892304, 4892304, 2902849, 2373985]⟩,
⟨49350,111352980539,19765309589,0,0,0,0,[121908146, 121908146, 121908146, 121908146, 121908146, 121908146, 121908146, 121908146, 121985466, 121985466, 101864151, 64792264, 64792264, 64792264, 121985466, 64792264, 64792264, 64792264, 121985466, 60618526, 64567377, 80404006, 80404010, 135739671, 160874030],[3216744, 3216744, 3216744, 3216744, 3216744, 3216744, 3216744, 3216744, 3214578, 3214578, 3883919, 6218316, 6218316, 6218316, 3214578, 6218316, 6218316, 6218316, 3214578, 6661408, 6241414, 4968150, 4968149, 2869215, 2390973]⟩,
⟨29424,142816784593,44752174006,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 146696808, 146696808, 146696808, 205511295, 146696808, 146696808, 146696808, 170456466, 137247011, 74288903, 102196217, 108160550, 136912529, 163743484],[1839006, 2231326, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2628490, 2628490, 2628490, 1817693, 2628490, 2628490, 2628490, 2231326, 2836099, 5396276, 3869875, 3649337, 2843448, 2343167]⟩,
⟨50208,111389796352,19776446893,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 101921585, 64813427, 64828795, 64828795, 122054244, 64828795, 64828795, 64813427, 122054244, 60652705, 56162389, 80416386, 80416390, 134725648, 160886410],[3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3881490, 6216142, 6214564, 6214564, 3212652, 6214564, 6214564, 6216142, 3212652, 6657466, 7204962, 4967413, 4967413, 2891493, 2390767]⟩,
⟨47855,112533652273,20502740013,0,0,0,0,[126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 105664431, 67209491, 67209491, 67209491, 126536418, 67209491, 67209491, 67209491, 126536418, 62880043, 55250955, 81223177, 81223182, 134615688, 161693201],[3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3736166, 5989674, 5989674, 5989674, 3087100, 5989674, 5989674, 5989674, 3087100, 6414717, 7323567, 4919408, 4919408, 2893909, 2377325]⟩,
⟨54277,111993385451,20159649372,0,0,0,0,[124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 103896594, 66085030, 66085030, 66085030, 124419378, 66085030, 66085030, 66085030, 124419378, 61828017, 50489919, 80842110, 80842114, 134041291, 161312134],[3146401, 3146401, 3146401, 3146401, 3146401, 3146401, 3146401, 3146401, 3146401, 3146401, 3797963, 6091784, 6091784, 6091784, 3146401, 6091784, 6091784, 6091784, 3146401, 6522769, 8034897, 4942082, 4942082, 2906528, 2383674]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_29_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_24_0 lg mn ≤ 100678114905571651 := by decide +kernel
theorem cert : Cert pk2_29_29_24_0 ![5000000000000,1490000000000,0,0] 100678114905571651 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_24_0 100678114905571651 ≤ 103004224263205347 := by decide +kernel
end pk2_29_29_24_0_v

namespace pk2_29_29_25_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506344408020,0,0,419409365],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,64774449022,0,232559871],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1186324639],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11548767377,0,278365043],
![0,0,0,0],
![540646498835,363968749838,53260429202,2226224591],
![2841607743998,0,0,0],
![40155171386400,0,0,0],
![0,1144550200270,72193794541,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1394817945221,112788166859,19132064257,551512713]
  | some i => match i.val with
    | 1 => ![449053924003,121965048364,19132063816,402137071]
    | 3 => ![414342938324,121450461271,19248505318,437541193]
    | 4 => ![414342938324,121965048364,19132063816,437541193]
    | 5 => ![1414627056834,112788166859,19132064257,547871868]
    | 7 => ![1542476677475,112774562578,20647940009,496167510]
    | 9 => ![1388452939062,109567501105,22470997960,554435871]
    | 10 => ![1541724209545,112758702804,20637866239,496449664]
    | 12 => ![1327767164111,108699059866,22013998399,582682749]
    | 13 => ![1562591859218,113198645130,20917204685,488628106]
    | 15 => ![1813222905905,112788166859,19132064257,547871868]
    | 16 => ![2218112903900,134009484459,39903546150,361476156]
    | 17 => ![1477689041726,111408674234,19780677625,520451170]
    | 18 => ![1428635184286,110374496557,20658405219,538837321]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,121944455660,19127877250,140361184,2767682,103142248,3829866,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 56329940, 56329940, 56329940, 78914049, 56329940, 56329940, 56329940, 78914049, 53870589, 36900977, 76050181, 80404010, 132401847, 160586905],[5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 7183397, 7183397, 7183397, 5071261, 7183397, 7183397, 7183397, 5071261, 7520687, 11067780, 5269454, 4968149, 2942546, 2395757]⟩,
⟨67524,121429952158,19244299836,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 54283393, 54283393, 54283393, 76046988, 54283393, 54283393, 54283393, 76046988, 51913394, 36044806, 75441609, 80533338, 132298554, 160586905],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 7461737, 7461737, 7461737, 5269675, 7461737, 7461737, 7461737, 5269675, 7810511, 11334972, 5311570, 4960454, 2944815, 2395757]⟩,
⟨67524,121944455660,19127877250,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 54283393, 54283393, 54283393, 76046988, 54283393, 54283393, 54283393, 76046988, 51913394, 36044806, 75441609, 80404010, 132298554, 160586905],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 7461737, 7461737, 7461737, 5269675, 7461737, 7461737, 7461737, 5269675, 7810511, 11334972, 5311570, 4968149, 2944815, 2395757]⟩,
⟨52162,112769064886,19127934169,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 98579548, 62703040, 62703040, 62703040, 116845440, 62703040, 62703040, 62703040, 116845440, 58663885, 48228166, 80404006, 80404010, 133768421, 160586905],[3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 4022830, 6432897, 6432897, 6432897, 3358557, 6432897, 6432897, 6432897, 3358557, 6886859, 8421086, 4968150, 4968149, 2912523, 2395757]⟩,
⟨53724,112755462815,20643559497,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 106390230, 67671146, 67671146, 67671146, 127405584, 67671146, 67671146, 67671146, 127405584, 63311960, 51381669, 82087641, 82087646, 134148876, 161852774],[3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3710919, 5947751, 5947751, 5947751, 3062753, 5947751, 5947751, 5947751, 3062753, 6370356, 7894329, 4867971, 4867971, 2904164, 2374667]⟩,
⟨51492,109548922311,22466328452,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 73646005, 73646005, 73646005, 114683508, 73646005, 73646005, 73646005, 114683508, 68901935, 47582564, 83642738, 84112459, 133690532, 161539205],[3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 5447476, 5447476, 5447476, 3422434, 5447476, 5447476, 5447476, 3422434, 5835986, 8537764, 4775441, 4747492, 2914234, 2379891]⟩,
⟨54930,112739605617,20633490078,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 106338323, 67638130, 67638130, 67638130, 127343424, 67638130, 67638130, 67638130, 127343424, 63281070, 51363107, 82076453, 82076457, 134146637, 161851242],[3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3712724, 5950750, 5950750, 5950750, 3064494, 5950750, 5950750, 5950750, 3064494, 6373528, 7897255, 4868637, 4868637, 2904213, 2374692]⟩,
⟨51440,108680622145,22009395778,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 72148243, 72148243, 72148243, 109670976, 72148243, 72148243, 72148243, 109670976, 67500654, 46085706, 82578759, 83604884, 133509942, 161415658],[3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 5566758, 5566758, 5566758, 3596797, 5566758, 5566758, 5566758, 3596797, 5963234, 8821402, 4838749, 4777693, 2918201, 2381949]⟩,
⟨59598,113179476477,20912744568,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 107777640, 68553630, 68553630, 68553630, 129067050, 68553630, 68553630, 68553630, 129067050, 64137596, 51877822, 82386705, 82386710, 134208735, 161893725],[3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3662657, 5867615, 5867615, 5867615, 3016213, 5867615, 5867615, 5867615, 3016213, 6285556, 7816119, 4850176, 4850176, 2902849, 2373985]⟩,
⟨49350,112769064886,19127946102,0,0,0,0,[118052051, 116011718, 118052051, 118052051, 118052051, 118052051, 118052051, 118052051, 118052051, 118052051, 98579548, 62703040, 62703040, 62703040, 118052051, 62703040, 62703040, 62703040, 118052051, 58663885, 58059812, 80404006, 80404010, 134954563, 160586905],[3324758, 3381911, 3324758, 3324758, 3324758, 3324758, 3324758, 3324758, 3324758, 3324758, 4022830, 6432897, 6432897, 6432897, 3324758, 6432897, 6432897, 6432897, 3324758, 6886859, 6960752, 4968150, 4968149, 2886464, 2395757]⟩,
⟨29424,133986935206,39896139602,0,0,0,0,[170456466, 183211826, 183211826, 183211826, 183211826, 183211826, 183211826, 170456466, 183211826, 170456466, 146945235, 130779139, 130779139, 130779139, 183211826, 130779139, 130779139, 130779139, 170456466, 122354713, 68046703, 98188809, 103474243, 136159436, 163228267],[2231326, 2077199, 2077199, 2077199, 2077199, 2077199, 2077199, 2231326, 2077199, 2231326, 2623032, 2978196, 2978196, 2978196, 2077199, 2978196, 2978196, 2978196, 2231326, 3204235, 5913648, 4039355, 3815825, 2859993, 2351751]⟩,
⟨50208,111389796352,19776446782,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 101921585, 64828795, 64828795, 64828795, 122054244, 64828795, 64828795, 64828795, 122054244, 60652705, 49783636, 81124400, 81124405, 133956081, 161307300],[3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3881490, 6214564, 6214564, 6214564, 3212652, 6214564, 6214564, 6214564, 3212652, 6657466, 8151687, 4925285, 4925285, 2908400, 2383755]⟩,
⟨47855,110355786671,20654041338,0,0,0,0,[118002497, 118002497, 118002497, 118002497, 118002497, 118002497, 118002497, 118002497, 118002497, 118002497, 106444152, 67705444, 67705444, 67705444, 118002497, 67705444, 67705444, 67705444, 118002497, 63344048, 48573690, 82099265, 82099269, 133810106, 161621010],[3326147, 3326147, 3326147, 3326147, 3326147, 3326147, 3326147, 3326147, 3326147, 3326147, 3709043, 5944637, 5944637, 5944637, 3326147, 5944637, 5944637, 5944637, 3326147, 6367060, 8361243, 4867279, 4867279, 2911607, 2378528]⟩,
⟨47901,112769064886,19127932754,0,0,0,0,[115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 98579548, 62703040, 62703040, 62703040, 115209246, 62703040, 62703040, 62703040, 115209246, 58663885, 47739561, 80404006, 80404010, 133709473, 160586905],[3404389, 3404389, 3404389, 3404389, 3404389, 3404389, 3404389, 3404389, 3404389, 3404389, 4022830, 6432897, 6432897, 6432897, 3404389, 6432897, 6432897, 6432897, 3404389, 6886859, 8508015, 4968150, 4968149, 2913818, 2395757]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_29_25_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_25_0 lg mn ≤ 99182658549712026 := by decide +kernel
theorem cert : Cert pk2_29_29_25_0 ![5000000000000,1490000000000,0,0] 99182658549712026 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_25_0 99182658549712026 ≤ 101462733076916077 := by decide +kernel
end pk2_29_29_25_0_v

namespace pk2_29_29_28_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227936208714,0,0,516740904],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![180578296506,83567297838,0,259193425],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1339789586],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12902266918,0,303275517],
![0,0,0,0],
![638476401635,355852569575,55209903030,1949737299],
![2817932679159,0,0,0],
![40178846451239,0,0,0],
![0,1145373293400,72085008493,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1070633855572,100739290341,18451358614,559122454]
  | some i => match i.val with
    | 1 => ![449053924003,130099768519,17291376091,402136946]
    | 3 => ![414342918667,120160067828,19540486745,437541049]
    | 4 => ![414342918667,130099768519,17291376036,437541049]
    | 5 => ![1000807980497,98359792300,17578869530,600965898]
    | 7 => ![1081310304053,100401237005,18635356316,552724632]
    | 9 => ![983171056192,97612123751,18647298214,611534937]
    | 10 => ![1081437160409,100404837063,18637543762,552648461]
    | 12 => ![948993046508,96854022315,18049974706,635689198]
    | 13 => ![1112967323689,101503427382,20138725492,537243903]
    | 15 => ![1626621730570,98359792300,17578869530,595779698]
    | 16 => ![1895442120865,137217180384,37347323026,300586076]
    | 17 => ![1333810612533,99080827571,17834654413,580566340]
    | 18 => ![1296517812600,100093837008,18448949254,559206241]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130077854377,17287488534,140361184,2767682,103142248,3829866,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 91194348, 91194348, 89095259, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 75635097, 80524835, 132401847, 160586905],[5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 4364028, 4364028, 4470096, 8023547, 8023547, 8023547, 4364028, 8023547, 8023547, 8023547, 4364028, 8399222, 11067780, 5298180, 4960960, 2942546, 2395757]⟩,
⟨67524,120139768333,19536233832,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 75026524, 83022852, 132298554, 160586905],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 4550545, 4550545, 4550545, 8371343, 8371343, 8371343, 4550545, 8371343, 8371343, 8371343, 4550545, 8762376, 11334972, 5340296, 4812325, 2944815, 2395757]⟩,
⟨67524,130077854377,17287488479,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 75026524, 80524835, 132298554, 160586905],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 4550545, 4550545, 4550545, 8371343, 8371343, 8371343, 4550545, 8371343, 8371343, 8371343, 4550545, 8762376, 11334972, 5340296, 4960960, 2944815, 2395757]⟩,
⟨52162,98343034133,17574991749,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 108468264, 108468264, 90576592, 57612627, 57612627, 57612627, 108468264, 57612627, 57612627, 57612627, 108468264, 53901381, 44888167, 80844140, 80844145, 133365465, 160906215],[3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3638633, 3638633, 4395244, 7018308, 7018308, 7018308, 3638633, 7018308, 7018308, 7018308, 3638633, 7516290, 9064216, 4941961, 4941961, 2921376, 2390437]⟩,
⟨53724,100384147218,18631302737,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 96020232, 61075139, 61075139, 61075139, 114987192, 61075139, 61075139, 61075139, 114987192, 57140849, 46873812, 82017547, 82017552, 133605024, 161480706],[3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 4131068, 6608742, 6608742, 6608742, 3411870, 6608742, 6608742, 6608742, 3411870, 7079028, 8672065, 4872142, 4872142, 2916113, 2380866]⟩,
⟨51492,97595487039,18643249844,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 115060878, 115060878, 96081764, 61114277, 61114277, 61114277, 115060878, 61114277, 61114277, 61114277, 115060878, 57177466, 44453140, 81003234, 82030815, 133312981, 161280909],[3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3409307, 3409307, 4128465, 6604228, 6604228, 6604228, 3409307, 6604228, 6604228, 6604228, 3409307, 7074315, 9154055, 4932495, 4871352, 2922529, 2384194]⟩,
⟨54930,100387746691,18633492541,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 96031502, 61082307, 61082307, 61082307, 115000688, 61082307, 61082307, 61082307, 115000688, 57147555, 46876942, 82019977, 82019981, 133605401, 161480964],[3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 4130591, 6607916, 6607916, 6607916, 3411401, 6607916, 6607916, 6607916, 3411401, 7078165, 8671472, 4871997, 4871997, 2916104, 2380861]⟩,
⟨51440,96837508752,18046016017,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 111375164, 111375164, 93004003, 59156619, 59156619, 59156619, 111375164, 59156619, 59156619, 59156619, 111375164, 55345915, 43610116, 80404006, 81367387, 133211274, 161211328],[3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3537516, 3537516, 4272586, 6830026, 6830026, 6830026, 3537516, 6830026, 6830026, 6830026, 3537516, 7310047, 9333871, 4968150, 4910827, 2924763, 2385354]⟩,
⟨59598,101486158550,20134391834,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 124263552, 124263552, 103766471, 66002255, 66002255, 66002255, 124263552, 66002255, 66002255, 66002255, 124263552, 61750574, 47654654, 83278895, 83687297, 133699229, 161545155],[3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3150766, 3150766, 3803466, 6099300, 6099300, 6099300, 3150766, 6099300, 6099300, 6099300, 3150766, 6530837, 8524104, 4797090, 4772790, 2914043, 2379792]⟩,
⟨49350,98343034133,17575003682,0,0,0,0,[107346847, 107346847, 107346847, 107346847, 107346847, 107346847, 107346847, 107346847, 108468264, 108468264, 90576592, 57612627, 57612627, 57612627, 108468264, 57612627, 57612627, 57612627, 108468264, 53901381, 60324295, 80844140, 80844145, 135227763, 160906215],[3677642, 3677642, 3677642, 3677642, 3677642, 3677642, 3677642, 3677642, 3638633, 3638633, 4395244, 7018308, 7018308, 7018308, 3638633, 7018308, 7018308, 7018308, 3638633, 7516290, 6695345, 4941961, 4941961, 2880461, 2390437]⟩,
⟨29424,137194110060,37340331722,0,0,0,0,[201562473, 201562473, 201562473, 201562473, 201562473, 201562473, 201562473, 201562473, 202924353, 202924353, 170456466, 122401417, 122401417, 122401417, 220765280, 122401417, 122401417, 122401417, 202924353, 114516661, 66954936, 96997687, 102800346, 136027719, 163138155],[1855462, 1855462, 1855462, 1855462, 1855462, 1855462, 1855462, 1855462, 1839006, 1839006, 2231326, 3202927, 3202927, 3202927, 1692020, 3202927, 3202927, 3202927, 1839006, 3428238, 6012789, 4089730, 3844325, 2862887, 2353252]⟩,
⟨50208,99063952276,17830739690,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 91894547, 58450932, 58450932, 58450932, 110046556, 58450932, 58450932, 58450932, 110046556, 54685686, 53101906, 81128233, 81128237, 134356415, 161190307],[3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 4328647, 6911421, 6911421, 6911421, 3583732, 6911421, 6911421, 6911421, 3583732, 7404289, 7630457, 4925057, 4925057, 2899605, 2385704]⟩,
⟨47855,100076797156,18444944286,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 95059753, 60464211, 60464211, 60464211, 113836988, 60464211, 60464211, 60464211, 113836988, 56569275, 52182053, 81810511, 81810515, 134245439, 161872585],[3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 4171688, 6679207, 6679207, 6679207, 3451880, 6679207, 6679207, 6679207, 3451880, 7152593, 7768162, 4884461, 4884460, 2902043, 2374337]⟩,
⟨54277,100722145639,18447304205,0,0,0,0,[113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 95072168, 60472108, 60472108, 60472108, 113851856, 60472108, 60472108, 60472108, 113851856, 56576663, 46610470, 81813187, 81813191, 133573253, 161458970],[3451363, 3451363, 3451363, 3451363, 3451363, 3451363, 3451363, 3451363, 3451363, 3451363, 4171163, 6678296, 6678296, 6678296, 3451363, 6678296, 6678296, 6678296, 3451363, 7151642, 8721965, 4884301, 4884301, 2916811, 2381228]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_29_28_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_28_0 lg mn ≤ 95294760622723240 := by decide +kernel
theorem cert : Cert pk2_29_29_28_0 ![5000000000000,1490000000000,0,0] 95294760622723240 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_28_0 95294760622723240 ≤ 97620869980356936 := by decide +kernel
end pk2_29_29_28_0_v

namespace pk2_29_29_29_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227936208714,0,0,516740904],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![180578296506,83567297838,0,259193425],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1339789586],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12914816449,0,303275517],
![0,0,0,0],
![638476401635,355840020045,55251216294,1949737299],
![2817932679159,0,0,0],
![40178846451239,0,0,0],
![0,1145373293400,72050045651,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![984398074880,99934905635,17285025713,610800380]
  | some i => match i.val with
    | 1 => ![449053924003,130127833518,17285025688,402136946]
    | 3 => ![414342918667,120186048147,19534607992,437541049]
    | 4 => ![414342918667,130127833520,17285025614,437541049]
    | 5 => ![1000807980497,98424526060,17560638075,600965898]
    | 7 => ![1081310304053,100401237005,18635356480,552724632]
    | 9 => ![983171056192,97612123751,18647298323,611534937]
    | 10 => ![1081437160409,100404837063,18637543451,552648461]
    | 12 => ![948993046508,96854022315,18049974706,635689198]
    | 13 => ![1112967323689,106035149525,19180935055,537243903]
    | 15 => ![1391571318626,98424526060,17560638075,594407552]
    | 16 => ![1676441885142,126023417510,33407537567,361476156]
    | 17 => ![1118460734475,99080827571,17834654490,580566284]
    | 18 => ![1075999501126,100093837008,18448948956,559206241]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130105914817,17281139162,140361184,2767682,103142248,3829866,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 91194348, 91194348, 89062538, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 75635097, 80563667, 132401847, 160586905],[5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 4364028, 4364028, 4471749, 8023547, 8023547, 8023547, 4364028, 8023547, 8023547, 8023547, 4364028, 8399222, 11067780, 5298180, 4958650, 2942546, 2395757]⟩,
⟨67524,120165744431,19530356035,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 75026524, 83062208, 132298554, 160586905],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 4550545, 4550545, 4550545, 8371343, 8371343, 8371343, 4550545, 8371343, 8371343, 8371343, 4550545, 8762376, 11334972, 5340296, 4809983, 2944815, 2395757]⟩,
⟨67524,130105914819,17281139088,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 75026524, 80563667, 132298554, 160586905],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 4550545, 4550545, 4550545, 8371343, 8371343, 8371343, 4550545, 8371343, 8371343, 8371343, 4550545, 8762376, 11334972, 5340296, 4958650, 2944815, 2395757]⟩,
⟨52162,98407757377,17556763256,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 108355769, 108355769, 90482652, 57552875, 57552875, 57552875, 108355769, 57552875, 57552875, 57552875, 108355769, 53845479, 44888167, 80869777, 80869781, 133365465, 160893019],[3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3642547, 3642547, 4399991, 7025998, 7025998, 7025998, 3642547, 7025998, 7025998, 7025998, 3642547, 7524273, 9064216, 4940436, 4940435, 2921376, 2390657]⟩,
⟨53724,100384147218,18631302900,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 96020232, 61075139, 61075139, 61075139, 114987192, 61075139, 61075139, 61075139, 114987192, 57140849, 46873812, 82063433, 82063437, 133605024, 161480706],[3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 4131068, 6608742, 6608742, 6608742, 3411870, 6608742, 6608742, 6608742, 3411870, 7079028, 8672065, 4869412, 4869411, 2916113, 2380866]⟩,
⟨51492,97595487039,18643249953,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 115060878, 115060878, 96081764, 61114277, 61114277, 61114277, 115060878, 61114277, 61114277, 61114277, 115060878, 57177466, 44453140, 81003234, 82076701, 133312981, 161280909],[3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3409307, 3409307, 4128465, 6604228, 6604228, 6604228, 3409307, 6604228, 6604228, 6604228, 3409307, 7074315, 9154055, 4932495, 4868622, 2922529, 2384194]⟩,
⟨54930,100387746691,18633492230,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 96031502, 61082307, 61082307, 61082307, 115000688, 61082307, 61082307, 61082307, 115000688, 57147555, 46876942, 82065862, 82065866, 133605401, 161480964],[3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 4130591, 6607916, 6607916, 6607916, 3411401, 6607916, 6607916, 6607916, 3411401, 7078165, 8671472, 4869267, 4869267, 2916104, 2380861]⟩,
⟨51440,96837508752,18046016017,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 111375164, 111375164, 93004003, 59156619, 59156619, 59156619, 111375164, 59156619, 59156619, 59156619, 111375164, 55345915, 43610116, 80404006, 81413272, 133211274, 161211328],[3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3537516, 3537516, 4272586, 6830026, 6830026, 6830026, 3537516, 6830026, 6830026, 6830026, 3537516, 7310047, 9333871, 4968150, 4908097, 2924763, 2385354]⟩,
⟨59598,106017144541,19176756984,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 98831373, 62863209, 62863209, 62863209, 118353620, 62863209, 62863209, 62863209, 118353620, 58813736, 47654654, 82669390, 82669394, 133699229, 161545155],[3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 4012180, 6416446, 6416446, 6416446, 3316311, 6416446, 6416446, 6416446, 3316311, 6869575, 8524104, 4833356, 4833356, 2914043, 2379792]⟩,
⟨49350,98407757377,17556775189,0,0,0,0,[107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 108355769, 108355769, 90482652, 57552875, 57552875, 57552875, 108355769, 57552875, 57552875, 57552875, 108355769, 53845479, 54526615, 80869777, 80869781, 134528299, 160893019],[3669168, 3669168, 3669168, 3669168, 3669168, 3669168, 3669168, 3669168, 3642547, 3642547, 4399991, 7025998, 7025998, 7025998, 3642547, 7025998, 7025998, 7025998, 3642547, 7524273, 7427005, 4940436, 4940435, 2895828, 2390657]⟩,
⟨29424,126002165547,33401186257,0,0,0,0,[178273837, 178273837, 178273837, 170456466, 170456466, 178273837, 178273837, 178273837, 197476644, 197476644, 170456466, 109489232, 109489232, 109489232, 197476644, 109489232, 109489232, 109489232, 197476644, 102436242, 61553140, 93158048, 98470435, 135376017, 162692304],[2136866, 2136866, 2136866, 2231326, 2231326, 2136866, 2136866, 2136866, 1904832, 1904832, 2231326, 3603119, 3603119, 3603119, 1904832, 3603119, 3603119, 3603119, 1904832, 3859724, 6553609, 4264802, 4027445, 2877204, 2360680]⟩,
⟨50208,99063952276,17830739767,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 91894547, 58450932, 58450932, 58450932, 110046556, 58450932, 58450932, 58450932, 110046556, 54685686, 47790154, 81174118, 81174123, 133715576, 161197360],[3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 4328647, 6911421, 6911421, 6911421, 3583732, 6911421, 6911421, 6911421, 3583732, 7404289, 8498428, 4922327, 4922327, 2913684, 2385586]⟩,
⟨47855,100076797156,18444943988,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 95059753, 60464211, 60464211, 60464211, 113836988, 60464211, 60464211, 60464211, 113836988, 56569275, 46742818, 81856396, 81856400, 133589220, 161469894],[3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 4171688, 6679207, 6679207, 6679207, 3451880, 6679207, 6679207, 6679207, 3451880, 7152593, 8696887, 4881731, 4881730, 2916460, 2381046]⟩,
⟨47901,99917891600,17281194250,0,0,0,0,[104681491, 104681491, 104681491, 104681491, 104681491, 104681491, 104681491, 104681491, 106655138, 106655138, 89062538, 56649589, 56649589, 56649589, 106655138, 56649589, 56649589, 56649589, 106655138, 52758239, 44483406, 80563663, 80563667, 133316632, 160586905],[3770358, 3770358, 3770358, 3770358, 3770358, 3770358, 3770358, 3770358, 3701704, 3701704, 4471749, 7142256, 7142256, 7142256, 3701704, 7142256, 7142256, 7142256, 3701704, 7679534, 9147805, 4958650, 4958650, 2922448, 2395757]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_29_29_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_29_0 lg mn ≤ 94174240115298103 := by decide +kernel
theorem cert : Cert pk2_29_29_29_0 ![5000000000000,1490000000000,0,0] 94174240115298103 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_29_0 94174240115298103 ≤ 96454314642502154 := by decide +kernel
end pk2_29_29_29_0_v

namespace pk2_29_29_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227936208714,0,0,516740904],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![522678093554,109760627682,1953872390,172112807],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1207063177],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8109375725,0,222386918],
![0,0,0,0],
![389446978920,384109214257,61483122611,1787734412],
![4192367536180,0,0,0],
![40411109377002,0,0,0],
![0,1070963743321,68268960257,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1070633855572,100739290341,18451358524,559857838]
  | some i => match i.val with
    | 1 => ![449053924003,129632043964,17397211078,402136946]
    | 3 => ![414342916038,119727086043,19638460150,437540955]
    | 4 => ![414342916038,129632043964,17397211078,437540955]
    | 5 => ![1000807980497,98611838263,17638699850,606510817]
    | 7 => ![1081310304053,100401237005,18635356266,552725197]
    | 9 => ![983171056192,97612123751,18647298218,618293810]
    | 10 => ![1081437160409,100404837063,18637543484,552648461]
    | 12 => ![948993046508,96853945313,18049974646,641129604]
    | 13 => ![1112967323689,101503427382,20138725480,537243903]
    | 15 => ![1624829944875,98611838263,17638699850,590464627]
    | 16 => ![2112469019910,137871767792,34598809075,297920115]
    | 17 => ![1333810612533,99080827571,17834654360,580566985]
    | 18 => ![1296517812600,100093837008,18448949191,559206241]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129610205801,17393306328,140361184,2767682,103142248,3829866,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 119403500, 119403500, 99708077, 54538404, 54538404, 54538404, 119403500, 54538404, 54538404, 54538404, 119403500, 54538404, 39196622, 84937980, 89779939, 137460021, 165603660],[5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 3286903, 3286903, 3975103, 7425321, 7425321, 7425321, 3286903, 7425321, 7425321, 7425321, 3286903, 7425321, 10405782, 4698372, 4435499, 2831419, 2312176]⟩,
⟨67524,119706856883,19634191323,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 123882262, 123882262, 111256307, 52960399, 52960399, 52960399, 123882262, 52960399, 52960399, 52960399, 123882262, 52960399, 38340451, 84428028, 92269224, 137356728, 165603660],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 3161446, 3161446, 3541650, 7650665, 7650665, 7650665, 3161446, 7650665, 7650665, 7650665, 3161446, 7650665, 10645157, 4728715, 4309714, 2833689, 2312176]⟩,
⟨67524,129610205801,17393306328,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 119403500, 119403500, 99708077, 52960399, 52960399, 52960399, 119403500, 52960399, 52960399, 52960399, 119403500, 52960399, 38340451, 84428028, 89779939, 137356728, 165603660],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 3286903, 3286903, 3975103, 7650665, 7650665, 7650665, 3286903, 7650665, 7650665, 7650665, 3286903, 7650665, 10645157, 4728715, 4435499, 2833689, 2312176]⟩,
⟨52162,98595039153,17634812350,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 120893578, 120893578, 100952369, 64212285, 64212285, 64212285, 120893578, 64212285, 64212285, 64212285, 120893578, 60075911, 47183812, 89695312, 90048153, 138423639, 165871874],[3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3245163, 3245163, 3922479, 6277885, 6277885, 6277885, 3245163, 6277885, 6277885, 6277885, 3245163, 6723994, 8613323, 4439775, 4421946, 2810249, 2307707]⟩,
⟨53724,100384147218,18631302686,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 127043329, 127043329, 106087729, 67478710, 67478710, 67478710, 127043329, 67478710, 67478710, 67478710, 127043329, 63131922, 49169457, 90878003, 91155108, 138663198, 166497461],[3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3072900, 3072900, 3721441, 5965226, 5965226, 5965226, 3072900, 5965226, 5965226, 5965226, 3072900, 6388847, 8258060, 4380013, 4366011, 2804986, 2297285]⟩,
⟨51492,97595487039,18643249848,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 127117016, 127117016, 106149261, 67517849, 67517849, 67517849, 127117016, 67517849, 67517849, 67517849, 127117016, 63168539, 46748785, 89436202, 91168371, 138371155, 166297664],[3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3070836, 3070836, 3719301, 5961672, 5961672, 5961672, 3070836, 5961672, 5961672, 5961672, 3070836, 6385086, 8695756, 4452868, 4365341, 2811402, 2300613]⟩,
⟨54930,100387746691,18633492263,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 127056825, 127056825, 106098998, 67485879, 67485879, 67485879, 127056825, 67485879, 67485879, 67485879, 127056825, 63138629, 49172587, 90879867, 91157537, 138663575, 166497719],[3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3072522, 3072522, 3721049, 5964575, 5964575, 5964575, 3072522, 5964575, 5964575, 5964575, 3072522, 6388158, 8257517, 4379919, 4365888, 2804978, 2297280]⟩,
⟨51440,96837431763,18046015957,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 123431302, 123431302, 103071499, 65560191, 65560191, 65560191, 123431302, 65560191, 65560191, 65560191, 123431302, 61336988, 45905761, 88934079, 90504943, 138269448, 166228083],[3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3174078, 3174078, 3832858, 6139443, 6139443, 6139443, 3174078, 6139443, 6139443, 6139443, 3174078, 6578540, 8855499, 4478240, 4398864, 2813636, 2301773]⟩,
⟨59598,101486158550,20134391822,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 136319690, 136319690, 113833968, 72405826, 72405826, 72405826, 136319690, 72405826, 72405826, 72405826, 136319690, 67741647, 49950299, 91343088, 92824853, 138757403, 166561910],[3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 2856472, 2856472, 3451985, 5546244, 5546244, 5546244, 2856472, 5546244, 5546244, 5546244, 2856472, 5941349, 8122822, 4356512, 4281638, 2802916, 2296211]⟩,
⟨49350,98595039153,17634824283,0,0,0,0,[108290157, 108290157, 108290157, 108290157, 108290157, 108290157, 108290157, 108290157, 120893578, 120893578, 100952369, 64212285, 64212285, 64212285, 120893578, 64212285, 64212285, 64212285, 120893578, 60075911, 62575743, 90048153, 90048153, 140280605, 165871874],[3644829, 3644829, 3644829, 3644829, 3644829, 3644829, 3644829, 3644829, 3245163, 3245163, 3922479, 6277885, 6277885, 6277885, 3245163, 6277885, 6277885, 6277885, 3245163, 6723994, 6445971, 4421946, 4421946, 2769452, 2307707]⟩,
⟨29424,137848591134,34592264250,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 188340796, 119797055, 119797055, 119797055, 202924353, 119797055, 119797055, 119797055, 202924353, 112080067, 74603699, 106027152, 108885214, 141731722, 168596744],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 2231326, 2015224, 3275879, 3275879, 3275879, 1839006, 3275879, 3275879, 3275879, 1839006, 3512996, 5371205, 3723548, 3624130, 2737571, 2262310]⟩,
⟨50208,99063952276,17830739637,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 122102693, 122102693, 101962043, 64854504, 64854504, 64854504, 122102693, 64854504, 64854504, 64854504, 122102693, 60676759, 55397551, 90265793, 90265793, 139414589, 166089515],[3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3211294, 3211294, 3879779, 6211923, 6211923, 6211923, 3211294, 6211923, 6211923, 6211923, 3211294, 6654692, 7303401, 4410949, 4410949, 2788478, 2304081]⟩,
⟨47855,100076797156,18444944223,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 125893125, 125893125, 105127249, 66867782, 66867782, 66867782, 125893125, 66867782, 66867782, 66867782, 125893125, 62560348, 54477698, 90948071, 90948071, 139303613, 166771793],[3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3105119, 3105119, 3754852, 6020703, 6020703, 6020703, 3105119, 6020703, 6020703, 6020703, 3105119, 6447552, 7433990, 4376473, 4376473, 2790916, 2292714]⟩,
⟨54277,100722145639,18447304115,0,0,0,0,[113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 125907993, 125907993, 105139664, 66875679, 66875679, 66875679, 125907993, 66875679, 66875679, 66875679, 125907993, 62567737, 48906115, 90721151, 90950747, 138631427, 166475725],[3451363, 3451363, 3451363, 3451363, 3451363, 3451363, 3451363, 3451363, 3104703, 3104703, 3754420, 6019986, 6019986, 6019986, 3104703, 6019986, 6019986, 6019986, 3104703, 6446793, 8303669, 4387939, 4376338, 2805684, 2297647]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_29_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_4_0 lg mn ≤ 98152640470647550 := by decide +kernel
theorem cert : Cert pk2_29_29_4_0 ![5000000000000,1490000000000,0,0] 98152640470647550 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_4_0 98152640470647550 ≤ 100478749828281246 := by decide +kernel
end pk2_29_29_4_0_v

namespace pk2_29_29_5_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227936208714,0,0,516740904],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![522678093554,108624766393,2337143649,155910047],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1223265936],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8159472710,0,192497341],
![0,0,0,0],
![389446978920,385194978562,61099851352,1817623988],
![4192367536180,0,0,0],
![40411109377002,0,0,0],
![0,1070963743321,68387934903,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![984024126636,99934816706,17278236100,617724132]
  | some i => match i.val with
    | 1 => ![449053924003,130157839517,17278235998,402136946]
    | 3 => ![414342916038,120213825288,19528322888,437540955]
    | 4 => ![414342916038,130157839517,17278235998,437540955]
    | 5 => ![1000807980497,98413215447,17555913681,606510817]
    | 7 => ![1081310304053,100401237005,18635356274,552725197]
    | 9 => ![983171056192,97612123751,18647298172,618293810]
    | 10 => ![1081437160409,100404837063,18637543445,552648561]
    | 12 => ![948993046508,96853945313,18049974664,641129604]
    | 13 => ![1112967323689,106035149525,19180934842,537243903]
    | 15 => ![1391712810714,98413215447,17555913681,594645892]
    | 16 => ![1873920752669,131998671827,30906585855,321838896]
    | 17 => ![1118460734475,99080827571,17834654259,580566985]
    | 18 => ![1075999533471,100093837008,18448948914,559206241]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130135915941,17274350575,140361184,2767682,103142248,3829866,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 121034310, 121034310, 101069888, 54538404, 54538404, 54538404, 121034310, 54538404, 54538404, 54538404, 121034310, 54538404, 39196622, 84937980, 89647797, 137460021, 165603660],[5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 3241221, 3241221, 3917509, 7425321, 7425321, 7425321, 3241221, 7425321, 7425321, 7425321, 3241221, 7425321, 10405782, 4698372, 4442176, 2831419, 2312176]⟩,
⟨67524,120193517060,19524071952,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 123882262, 123882262, 112663654, 52960399, 52960399, 52960399, 123882262, 52960399, 52960399, 52960399, 123882262, 52960399, 38340451, 84428028, 92146898, 137356728, 165603660],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 3161446, 3161446, 3492695, 7650665, 7650665, 7650665, 3161446, 7650665, 7650665, 7650665, 3161446, 7650665, 10645157, 4728715, 4315896, 2833689, 2312176]⟩,
⟨67524,130135915941,17274350575,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 121034310, 121034310, 101069888, 52960399, 52960399, 52960399, 121034310, 52960399, 52960399, 52960399, 121034310, 52307976, 38340451, 84428028, 89647797, 137356728, 165603660],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 3241221, 3241221, 3917509, 7650665, 7650665, 7650665, 3241221, 7650665, 7650665, 7650665, 3241221, 7748312, 10645157, 4728715, 4442176, 2833689, 2312176]⟩,
⟨52162,98396448602,17552039629,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 122747685, 122747685, 102500644, 65197089, 65197089, 65197089, 122747685, 65197089, 65197089, 65197089, 122747685, 60997277, 47183812, 89695312, 89956205, 138423639, 165912067],[3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3193227, 3193227, 3857000, 6176737, 6176737, 6176737, 3193227, 6176737, 6176737, 6176737, 3193227, 6617723, 8613323, 4439775, 4426592, 2810249, 2307038]⟩,
⟨53724,100384147218,18631302694,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 129408259, 129408259, 108062567, 68734837, 68734837, 68734837, 129408259, 68734837, 68734837, 68734837, 129408259, 64307133, 49169457, 90878003, 91155108, 138663198, 166497461],[3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3008314, 3008314, 3652746, 5851160, 5851160, 5851160, 3008314, 5851160, 5851160, 5851160, 3008314, 6268143, 8258060, 4380013, 4366011, 2804986, 2297285]⟩,
⟨51492,97595487039,18643249802,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 129481946, 129481946, 108124099, 68457768, 68457768, 68457768, 129481946, 68457768, 68457768, 68457768, 129481946, 64343750, 46748785, 89436202, 91168371, 138371155, 166297664],[3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3006695, 3006695, 3650605, 5876320, 5876320, 5876320, 3006695, 5876320, 5876320, 5876320, 3006695, 6264382, 8695756, 4452868, 4365341, 2811402, 2300613]⟩,
⟨54930,100387746691,18633492225,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 129421755, 129421755, 108073837, 68742005, 68742005, 68742005, 129421755, 68742005, 68742005, 68742005, 129421755, 64313839, 49172587, 90879867, 91157537, 138663575, 166497719],[3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3008018, 3008018, 3652354, 5850509, 5850509, 5850509, 3008018, 5850509, 5850509, 5850509, 3008018, 6267454, 8257517, 4379919, 4365888, 2804978, 2297280]⟩,
⟨51440,96837431763,18046015975,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 125796232, 125796232, 105046338, 66816317, 66816317, 66816317, 125796232, 66816317, 66816317, 66816317, 125796232, 62512199, 45905761, 88934079, 90504943, 138269448, 166228083],[3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3107833, 3107833, 3757666, 6025377, 6025377, 6025377, 3107833, 6025377, 6025377, 6025377, 3107833, 6452498, 8855499, 4478240, 4398864, 2813636, 2301773]⟩,
⟨59598,106017144541,19176756771,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 132774687, 132774687, 110873708, 70522907, 70522907, 70522907, 132774687, 70522907, 70522907, 70522907, 132774687, 65980020, 49950299, 91343088, 91761065, 138757403, 166561910],[3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 2934355, 2934355, 3554959, 5696200, 5696200, 5696200, 2934355, 5696200, 5696200, 5696200, 2934355, 6101319, 8122822, 4356512, 4335392, 2802916, 2296211]⟩,
⟨49350,98396448602,17552051562,0,0,0,0,[107548119, 107548119, 107548119, 107548119, 107548119, 107548119, 107548119, 107548119, 122747685, 122747685, 102500644, 65197089, 65197089, 65197089, 122747685, 65197089, 65197089, 65197089, 122747685, 60997277, 56825750, 89956205, 89956205, 139586894, 165912067],[3670641, 3670641, 3670641, 3670641, 3670641, 3670641, 3670641, 3670641, 3193227, 3193227, 3857000, 6176737, 6176737, 6176737, 3193227, 6176737, 6176737, 6176737, 3193227, 6617723, 7119583, 4426592, 4426592, 2784693, 2307038]⟩,
⟨29424,131976449219,30900640810,0,0,0,0,[190705356, 190705356, 190705356, 190705356, 190705356, 190705356, 190705356, 190705356, 202924353, 202924353, 171291137, 108952354, 108952354, 108952354, 202924353, 108952354, 108952354, 108952354, 202924353, 101933950, 68719741, 102522547, 104784377, 141021850, 168111096],[1986652, 1986652, 1986652, 1986652, 1986652, 1986652, 1986652, 1986652, 1839006, 1839006, 2221241, 3621794, 3621794, 3621794, 1839006, 3621794, 3621794, 3621794, 1839006, 3880967, 5852531, 3856074, 3766779, 2753167, 2270401]⟩,
⟨50208,99063952276,17830739536,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 124467623, 124467623, 103936881, 66110630, 66110630, 66110630, 124467623, 66110630, 66110630, 66110630, 124467623, 61851970, 50085799, 90265793, 90265793, 138773750, 166221656],[3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3145049, 3145049, 3796259, 6089459, 6089459, 6089459, 3145049, 6089459, 6089459, 6089459, 3145049, 6520309, 8099354, 4410949, 4410949, 2802557, 2301880]⟩,
⟨47855,100076797156,18444943946,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 128258055, 128258055, 107102087, 68123909, 68123909, 68123909, 128258055, 68123909, 68123909, 68123909, 128258055, 63735559, 49038463, 90799981, 90948071, 138647394, 166486649],[3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3038874, 3038874, 3686156, 5906637, 5906637, 5906637, 3038874, 5906637, 5906637, 5906637, 3038874, 6326848, 8280747, 4383956, 4376473, 2805333, 2297465]⟩,
⟨47901,99917802686,17274405740,0,0,0,0,[104641724, 104641724, 104641724, 104641724, 104641724, 104641724, 104641724, 104641724, 121034310, 121034310, 101069888, 64287035, 64287035, 64287035, 121034310, 64287035, 64287035, 64287035, 121034310, 60145845, 46769827, 89448735, 89647797, 138373693, 165603660],[3771741, 3771741, 3771741, 3771741, 3771741, 3771741, 3771741, 3771741, 3241221, 3241221, 3917509, 6270207, 6270207, 6270207, 3241221, 6270207, 6270207, 6270207, 3241221, 6715928, 8691769, 4452235, 4442176, 2811346, 2312176]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_29_5_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_5_0 lg mn ≤ 97032847485806751 := by decide +kernel
theorem cert : Cert pk2_29_29_5_0 ![5000000000000,1490000000000,0,0] 97032847485806751 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_5_0 97032847485806751 ≤ 99312922013010802 := by decide +kernel
end pk2_29_29_5_0_v

namespace pk2_29_29_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506344408020,0,0,419409365],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![16767035737,64836496350,0,232559871],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1143267097],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11142418353,0,275066453],
![0,0,0,0],
![523879463098,414412355547,58684759272,1940375049],
![4051219394477,0,0,0],
![40645327893037,0,0,0],
![0,1069698429512,70909191118,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1506323336368,112012361399,20163981856,509718537]
  | some i => match i.val with
    | 1 => ![449053924003,120298267350,19509215540,402137667]
    | 3 => ![414342921768,120298273912,19509215540,437540869]
    | 4 => ![414342921768,120298273912,19509215540,437540869]
    | 5 => ![1414627056834,111376144856,19766902954,544087888]
    | 7 => ![1542476677475,112774562578,20647940009,496167510]
    | 9 => ![1388452939062,109567501105,22470998163,554435871]
    | 10 => ![1541724209545,112758702804,20637866323,496449664]
    | 12 => ![1327767164111,108699462133,22013998664,582682749]
    | 13 => ![1562591859218,113198645130,20917204685,488628106]
    | 15 => ![2077132250218,111376144856,19766902954,521033584]
    | 16 => ![2490350073092,142840768437,44517656994,361476156]
    | 17 => ![1736297323811,111408674234,19780677402,520451170]
    | 18 => ![1699345903433,112552715998,20507079302,500111675]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,120277945405,19504967707,140361184,2767682,103142248,3829866,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 80298973, 80298973, 80298973, 57318519, 57318519, 57318519, 80298973, 57318519, 57318519, 57318519, 80298973, 54816007, 36900977, 81496986, 86847517, 137460021, 165603660],[5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 4975418, 4975418, 4975418, 7056161, 7056161, 7056161, 4975418, 7056161, 7056161, 7056161, 4975418, 7385678, 11067780, 4903116, 4584752, 2831419, 2312176]⟩,
⟨67524,120277951965,19504967707,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 77431913, 77431913, 77431913, 55271971, 55271971, 55271971, 77431913, 55271971, 55271971, 55271971, 77431913, 52858811, 36044806, 80987034, 86847517, 137356728, 165603660],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5173832, 5173832, 5173832, 7320565, 7320565, 7320565, 5173832, 7320565, 7320565, 7320565, 5173832, 7665172, 11334972, 4933459, 4584752, 2833689, 2312176]⟩,
⟨67524,120277951965,19504967707,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 77431913, 77431913, 77431913, 55271971, 55271971, 55271971, 77431913, 55271971, 55271971, 55271971, 77431913, 52858811, 36044806, 80987034, 86847517, 137356728, 165603660],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5173832, 5173832, 5173832, 7320565, 7320565, 7320565, 5173832, 7320565, 7320565, 7320565, 5173832, 7665172, 11334972, 4933459, 4584752, 2833689, 2312176]⟩,
⟨52162,111357272258,19762669740,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 118230365, 118230365, 101850611, 64783651, 64783651, 64783651, 118230365, 64783651, 64783651, 64783651, 118230365, 60610468, 48228166, 87133722, 87133722, 138826595, 165889865],[3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3319764, 3319764, 3884491, 6219201, 6219201, 6219201, 3319764, 6219201, 6219201, 6219201, 3319764, 6662338, 8421086, 4569213, 4569213, 2801396, 2307407]⟩,
⟨53724,112755462815,20643559497,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 106390230, 67671146, 67671146, 67671146, 127405584, 67671146, 67671146, 67671146, 127405584, 63311960, 51381669, 88112262, 88112262, 139207050, 166868405],[3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3710919, 5947751, 5947751, 5947751, 3062753, 5947751, 5947751, 5947751, 3062753, 6370356, 7894329, 4519767, 4519767, 2793038, 2291105]⟩,
⟨51492,109548922311,22466328655,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 116068433, 116068433, 115783694, 73646005, 73646005, 73646005, 116068433, 73646005, 73646005, 73646005, 116068433, 68901935, 47582564, 87859156, 90137076, 138748706, 166555960],[3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3380322, 3380322, 3388298, 5447476, 5447476, 5447476, 3380322, 5447476, 5447476, 5447476, 3380322, 5835986, 8537764, 4532557, 4417453, 2803107, 2296310]⟩,
⟨54930,112739605617,20633490161,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 106338323, 67638130, 67638130, 67638130, 127343424, 67638130, 67638130, 67638130, 127343424, 63281070, 51363107, 88101074, 88101074, 139204811, 166857217],[3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3712724, 5950750, 5950750, 5950750, 3064494, 5950750, 5950750, 5950750, 3064494, 6373528, 7897255, 4520332, 4520332, 2793087, 2291291]⟩,
⟨51440,108681024347,22009396043,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 111055901, 111055901, 111055901, 72148243, 72148243, 72148243, 111055901, 72148243, 72148243, 72148243, 111055901, 67500654, 46085706, 86967597, 89629501, 138568116, 166432413],[3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3548622, 3548622, 3548622, 5566758, 5566758, 5566758, 3548622, 5566758, 5566758, 5566758, 3548622, 5963234, 8821402, 4577607, 4443101, 2807075, 2298368]⟩,
⟨59598,113179476477,20912744568,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 107777640, 68553630, 68553630, 68553630, 129067050, 68553630, 68553630, 68553630, 129067050, 64137596, 51877822, 88411326, 88411326, 139266909, 166910480],[3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3662657, 5867615, 5867615, 5867615, 3016213, 5867615, 5867615, 5867615, 3016213, 6285556, 7816119, 4504655, 4504655, 2791723, 2290404]⟩,
⟨49350,111357272258,19762681673,0,0,0,0,[121925920, 121925920, 121925920, 121925920, 121925920, 121925920, 121925920, 121925920, 121969250, 121969250, 101850611, 64783651, 64783651, 64783651, 121969250, 64783651, 64783651, 64783651, 121969250, 60610468, 64569318, 87133722, 87133722, 140798079, 165889865],[3216246, 3216246, 3216246, 3216246, 3216246, 3216246, 3216246, 3216246, 3215032, 3215032, 3884491, 6219201, 6219201, 6219201, 3215032, 6219201, 6219201, 6219201, 3215032, 6662338, 6241214, 4569213, 4569213, 2758083, 2307407]⟩,
⟨29424,142816784593,44509500910,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 202924353, 202924353, 146945235, 170456466, 202924353, 145901346, 145901346, 145901346, 202924353, 145901346, 145901346, 145901346, 202924353, 136502791, 74761620, 104047551, 114623608, 142027734, 168799256],[2231326, 2231326, 2231326, 2231326, 2231326, 1839006, 1839006, 1839006, 2623032, 2231326, 1839006, 2645966, 2645966, 2645966, 1839006, 2645966, 2645966, 2645966, 1839006, 2852449, 5358629, 3792410, 3424518, 2731068, 2258936]⟩,
⟨50208,111389796352,19776446559,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 101921585, 64828795, 64828795, 64828795, 122054244, 64828795, 64828795, 64828795, 122054244, 60625955, 56162389, 87149021, 87149021, 139783822, 165905164],[3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3881490, 6214564, 6214564, 6214564, 3212652, 6214564, 6214564, 6214564, 3212652, 6660552, 7204962, 4568440, 4568440, 2780366, 2307153]⟩,
⟨47855,112533652273,20502740003,0,0,0,0,[126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 105664431, 67209491, 67209491, 67209491, 126536418, 67209491, 67209491, 67209491, 126536418, 62880043, 55250955, 87955812, 87955812, 139673862, 166711956],[3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3736166, 5989674, 5989674, 5989674, 3087100, 5989674, 5989674, 5989674, 3087100, 6414717, 7323567, 4527673, 4527673, 2782782, 2293711]⟩,
⟨54277,111993385451,20159649241,0,0,0,0,[124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 103896594, 66085030, 66085030, 66085030, 124419378, 66085030, 66085030, 66085030, 124419378, 61828017, 50489919, 87574745, 87574745, 139099465, 166330888],[3146401, 3146401, 3146401, 3146401, 3146401, 3146401, 3146401, 3146401, 3146401, 3146401, 3797963, 6091784, 6091784, 6091784, 3146401, 6091784, 6091784, 6091784, 3146401, 6522769, 8034897, 4546928, 4546928, 2795401, 2300060]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_29_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_8_0 lg mn ≤ 102464800947737668 := by decide +kernel
theorem cert : Cert pk2_29_29_8_0 ![5000000000000,1490000000000,0,0] 102464800947737668 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_8_0 102464800947737668 ≤ 104790910305371364 := by decide +kernel
end pk2_29_29_8_0_v

namespace pk2_29_29_9_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506344408020,0,0,419409365],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,64774449022,0,232559871],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1186324639],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11548767377,0,278365043],
![0,0,0,0],
![540646498835,414020965327,59170025907,1874736098],
![4075729109859,0,0,0],
![40620818177655,0,0,0],
![0,1069745518035,70801076173,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1394817945221,112788077930,19132063962,551512713]
  | some i => match i.val with
    | 1 => ![449053924003,121965048362,19132063962,402137508]
    | 3 => ![414342946614,121450461271,19248505535,437540855]
    | 4 => ![414342946614,121965048362,19132063962,437540855]
    | 5 => ![1414627056834,112788077930,19132063962,547871186]
    | 7 => ![1542476677475,112774562578,20647940056,496167510]
    | 9 => ![1388452939062,109567501105,22257476851,554435871]
    | 10 => ![1541724209545,112758702804,20637865944,496449664]
    | 12 => ![1327767164111,108699462133,22013998399,582682749]
    | 13 => ![1562591859218,113198645130,20917204890,488628106]
    | 15 => ![1813222905905,112788077930,19132063962,547871186]
    | 16 => ![2257756367066,135476458844,39401486113,361476156]
    | 17 => ![1477689041726,111408674234,19780677771,520451170]
    | 18 => ![1426377501392,110326898591,20661712054,539683622]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,121944455658,19127877396,140361184,2767682,103142248,3829866,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 56329940, 56329940, 56329940, 78914049, 56329940, 56329940, 56329940, 78914049, 53870589, 36900977, 81857068, 86967597, 137460021, 165603660],[5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 7183397, 7183397, 7183397, 5071261, 7183397, 7183397, 7183397, 5071261, 7520687, 11067780, 4881691, 4577607, 2831419, 2312176]⟩,
⟨67524,121429952158,19244300053,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 54283393, 54283393, 54283393, 76046988, 54283393, 54283393, 54283393, 76046988, 51913394, 36044806, 81347116, 87096925, 137356728, 165603660],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 7461737, 7461737, 7461737, 5269675, 7461737, 7461737, 7461737, 5269675, 7810511, 11334972, 4912033, 4571072, 2833689, 2312176]⟩,
⟨67524,121944455658,19127877396,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 54283393, 54283393, 54283393, 76046988, 54283393, 54283393, 54283393, 76046988, 51913394, 36044806, 81347116, 86967597, 137356728, 165603660],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 7461737, 7461737, 7461737, 5269675, 7461737, 7461737, 7461737, 5269675, 7810511, 11334972, 4912033, 4577607, 2833689, 2312176]⟩,
⟨52162,112768975972,19127933874,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 98579548, 62703040, 62703040, 62703040, 116845440, 62703040, 62703040, 62703040, 116845440, 58663885, 48228166, 86967597, 86967597, 138826595, 165603660],[3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 4022830, 6432897, 6432897, 6432897, 3358557, 6432897, 6432897, 6432897, 3358557, 6886859, 8421086, 4577607, 4577607, 2801396, 2312176]⟩,
⟨53724,112755462815,20643559544,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 106390230, 67671146, 67671146, 67671146, 127405584, 67671146, 67671146, 67671146, 127405584, 63311960, 51381669, 88651233, 88651233, 139207050, 166869529],[3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3710919, 5947751, 5947751, 5947751, 3062753, 5947751, 5947751, 5947751, 3062753, 6370356, 7894329, 4492533, 4492533, 2793038, 2291086]⟩,
⟨51492,109548922311,22252842028,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 72946215, 72946215, 72946215, 114683508, 72946215, 72946215, 72946215, 114683508, 68247223, 47582564, 88219237, 90438895, 138748706, 166555960],[3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 5503208, 5503208, 5503208, 3422434, 5503208, 5503208, 5503208, 3422434, 5895439, 8537764, 4514362, 4402202, 2803107, 2296310]⟩,
⟨54930,112739605617,20633489783,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 106338323, 67638130, 67638130, 67638130, 127343424, 67638130, 67638130, 67638130, 127343424, 63281070, 51363107, 88640044, 88640044, 139204811, 166867997],[3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3712724, 5950750, 5950750, 5950750, 3064494, 5950750, 5950750, 5950750, 3064494, 6373528, 7897255, 4493098, 4493098, 2793087, 2291111]⟩,
⟨51440,108681024347,22009395778,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 72148243, 72148243, 72148243, 109670976, 72148243, 72148243, 72148243, 109670976, 67500654, 46085706, 87327678, 90168471, 138568116, 166432413],[3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 5566758, 5566758, 5566758, 3596797, 5566758, 5566758, 5566758, 3596797, 5963234, 8821402, 4559412, 4415866, 2807075, 2298368]⟩,
⟨59598,113179476477,20912744773,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 107777640, 68553630, 68553630, 68553630, 129067050, 68553630, 68553630, 68553630, 129067050, 64137596, 51877822, 88950297, 88950297, 139266909, 166910480],[3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3662657, 5867615, 5867615, 5867615, 3016213, 5867615, 5867615, 5867615, 3016213, 6285556, 7816119, 4477421, 4477421, 2791723, 2290404]⟩,
⟨49350,112768975972,19127945807,0,0,0,0,[116011718, 118052051, 118052051, 118052051, 118052051, 118052051, 118052051, 118052051, 118052051, 118052051, 98579548, 62703040, 62703040, 62703040, 118052051, 62703040, 62703040, 62703040, 118052051, 58663885, 58059812, 86967597, 86967597, 140012737, 165603660],[3381911, 3324758, 3324758, 3324758, 3324758, 3324758, 3324758, 3324758, 3324758, 3324758, 4022830, 6432897, 6432897, 6432897, 3324758, 6432897, 6432897, 6432897, 3324758, 6886859, 6960752, 4577607, 4577607, 2775337, 2312176]⟩,
⟨29424,135453671289,39394161121,0,0,0,0,[170456466, 186486298, 170456466, 186486298, 186486298, 186486298, 186486298, 170456466, 186486298, 186486298, 146945235, 129133695, 129133695, 129133695, 186486298, 129133695, 129133695, 129133695, 186486298, 120815265, 69024536, 100990510, 109480208, 141335581, 168325730],[2231326, 2037632, 2231326, 2037632, 2037632, 2037632, 2037632, 2231326, 2037632, 2037632, 2623032, 3014346, 3014346, 3014346, 2037632, 3014346, 3014346, 3014346, 2037632, 3247357, 5824853, 3920866, 3603433, 2746274, 2266825]⟩,
⟨50208,111389796352,19776446928,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 101921585, 64828795, 64828795, 64828795, 122054244, 64828795, 64828795, 64828795, 122054244, 60652705, 49783636, 87687992, 87687992, 139014255, 166324055],[3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3881490, 6214564, 6214564, 6214564, 3212652, 6214564, 6214564, 6214564, 3212652, 6657466, 8151687, 4541206, 4541206, 2797273, 2300174]⟩,
⟨47855,110308196437,20657347636,0,0,0,0,[117816006, 117816006, 117816006, 117816006, 117816006, 117816006, 117816006, 117816006, 117816006, 117816006, 106461191, 67716283, 67716283, 67716283, 117816006, 67716283, 67716283, 67716283, 117816006, 63354188, 48518000, 88666529, 88666529, 138861562, 166633168],[3331370, 3331370, 3331370, 3331370, 3331370, 3331370, 3331370, 3331370, 3331370, 3331370, 3708450, 5943653, 5943653, 5943653, 3331370, 5943653, 5943653, 5943653, 3331370, 6366018, 8370888, 4491760, 4491760, 2800628, 2295024]⟩,
⟨47901,112768975972,19127932459,0,0,0,0,[115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 98579548, 62703040, 62703040, 62703040, 115209246, 62703040, 62703040, 62703040, 115209246, 58663885, 47739561, 86967597, 86967597, 138767647, 165603660],[3404389, 3404389, 3404389, 3404389, 3404389, 3404389, 3404389, 3404389, 3404389, 3404389, 4022830, 6432897, 6432897, 6432897, 3404389, 6432897, 6432897, 6432897, 3404389, 6886859, 8508015, 4577607, 4577607, 2802691, 2312176]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_29_9_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_9_0 lg mn ≤ 100969405142336311 := by decide +kernel
theorem cert : Cert pk2_29_29_9_0 ![5000000000000,1490000000000,0,0] 100969405142336311 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_9_0 100969405142336311 ≤ 103249479669540362 := by decide +kernel
end pk2_29_29_9_0_v

namespace pk2_29_4_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506344408020,0,0,419409365],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![709896341611,121796944976,531513149,211143593],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1112951140],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,4610459071,1068973495,156917150],
![0,0,0,0],
![8078746161,418243139160,70964690819,1467375816],
![6147116237588,0,0,0],
![39848513038582,0,0,0],
![0,994690549003,60795267747,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1611392971119,114517345045,21570468081,474216516]
  | some i => match i.val with
    | 1 => ![449053936078,119607835088,19665443407,402137071]
    | 3 => ![414342916038,119607849824,19665443407,437540770]
    | 4 => ![414342916038,119607849824,19665443407,437540770]
    | 5 => ![1414627056834,111408853963,19780677594,555833658]
    | 7 => ![1542476677475,112774562578,20647940000,496167510]
    | 9 => ![1388452939062,109567501105,22470998210,568063228]
    | 10 => ![1541724209545,112758702804,20637866370,496449664]
    | 12 => ![1327767164111,108699092477,22013998511,596417320]
    | 13 => ![1562591859218,113198645130,20917204646,488628106]
    | 15 => ![2539811009517,111408853963,19780677594,520451367]
    | 16 => ![3378736054943,142840768437,46462517078,361476156]
    | 17 => ![2159591606945,111408853963,19780677594,520451367]
    | 18 => ![2132799167713,112552715998,20507079024,500111675]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,119587625299,19661170196,140361184,2767682,103142248,3829866,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 124622845, 124622845, 104066499, 62731061, 62731061, 62731061, 124622845, 62731061, 62731061, 62731061, 131218819, 62731061, 41274909, 95998810, 102437564, 141853527, 169960505],[5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 3140701, 3140701, 3791751, 6430019, 6430019, 6430019, 3140701, 6430019, 6430019, 6430019, 2968537, 6430019, 9874559, 4131974, 3859668, 2734895, 2239589]⟩,
⟨67524,119587640033,19661170196,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 124622845, 124622845, 104066499, 61423510, 61423510, 61423510, 124622845, 61423510, 61423510, 61423510, 131218819, 61423510, 40418738, 95572722, 102437564, 141750234, 169960505],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 3140701, 3140701, 3791751, 6568561, 6568561, 6568561, 3140701, 6568561, 6568561, 6568561, 2968537, 6568561, 10085601, 4149994, 3859668, 2737165, 2239589]⟩,
⟨67524,119587640033,19661170196,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 124622845, 124622845, 104066499, 61423510, 61423510, 61423510, 124622845, 61423510, 61423510, 61423510, 131218819, 61423510, 40418738, 95572722, 102437564, 141750234, 169960505],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 3140701, 3140701, 3791751, 6568561, 6568561, 6568561, 3140701, 6568561, 6568561, 6568561, 2968537, 6568561, 10085601, 4149994, 3859668, 2737165, 2239589]⟩,
⟨52162,111389976052,19776442142,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 125333883, 125333883, 104660252, 66570736, 66570736, 66570736, 125333883, 66570736, 66570736, 66570736, 131929857, 65560191, 52602098, 101635976, 102565551, 143220101, 170088492],[3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3120784, 3120784, 3771097, 6047678, 6047678, 6047678, 3120784, 6047678, 6047678, 6047678, 2952915, 6139443, 7701949, 3893568, 3854255, 2704872, 2237457]⟩,
⟨53724,112755462815,20643559488,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 130685223, 130685223, 109128897, 69413087, 69413087, 69413087, 130685223, 69413087, 69413087, 69413087, 137281197, 68219446, 55755601, 103205369, 103528792, 143600556, 171051733],[3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 2980260, 2980260, 3615653, 5789569, 5789569, 5789569, 2980260, 5789569, 5789569, 5789569, 2835348, 5897961, 7257318, 3827196, 3813518, 2696514, 2224133]⟩,
⟨51492,109548922311,22466328702,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 141934186, 141934186, 118522361, 75387946, 75387946, 75387946, 141934186, 75387946, 75387946, 75387946, 148530160, 73809421, 51956496, 101314681, 105553606, 143142212, 170912805],[3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 2733123, 2733123, 3311584, 5315284, 5315284, 5315284, 2733123, 5315284, 5315284, 5315284, 2596626, 5434462, 7803717, 3907157, 3740021, 2706583, 2225812]⟩,
⟨54930,112739605617,20633490208,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 130623063, 130623063, 109076990, 69380071, 69380071, 69380071, 130623063, 69380071, 69380071, 69380071, 137219037, 68188556, 55737039, 103196131, 103517604, 143598317, 171040544],[3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 2981625, 2981625, 3617459, 5792567, 5792567, 5792567, 2981625, 5792567, 5792567, 5792567, 2836714, 5900766, 7259707, 3827587, 3813991, 2696563, 2224269]⟩,
⟨51440,108680654751,22009395890,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 139114324, 139114324, 116167632, 73890184, 73890184, 73890184, 139114324, 73890184, 73890184, 73890184, 145710298, 72408140, 50459638, 100569744, 104905766, 142961622, 170789258],[3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 2795075, 2795075, 3377544, 5428030, 5428030, 5428030, 2795075, 5428030, 5428030, 5428030, 2650163, 5546060, 8039671, 3938661, 3762556, 2710551, 2227305]⟩,
⟨59598,113179476477,20912744529,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 132346689, 132346689, 110516307, 70295570, 70295570, 70295570, 132346689, 70295570, 70295570, 70295570, 138942663, 69045082, 56251754, 103452288, 103827856, 143660415, 171267325],[3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 2943758, 2943758, 3567392, 5714306, 5714306, 5714306, 2943758, 5714306, 5714306, 5714306, 2798846, 5822987, 7193460, 3816754, 3800870, 2695198, 2221528]⟩,
⟨49350,111389976052,19776454075,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 125333883, 125333883, 104660252, 66570736, 66570736, 66570736, 125333883, 66570736, 66570736, 66570736, 131929857, 65560191, 80355538, 102565551, 102565551, 146568426, 170088492],[3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3120784, 3120784, 3771097, 6047678, 6047678, 6047678, 3120784, 6047678, 6047678, 6047678, 2952915, 6139443, 4971504, 3854255, 3854255, 2631310, 2237457]⟩,
⟨29424,142816784593,46454045062,0,0,0,0,[202924353, 202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 170456466, 154017338, 154017338, 154017338, 202924353, 154017338, 154017338, 154017338, 170456466, 147373729, 101048206, 125745993, 132200233, 149064901, 174964720],[1839006, 1839006, 2231326, 1839006, 1839006, 2231326, 1839006, 2231326, 1839006, 1839006, 2231326, 2505208, 2505208, 2505208, 1839006, 2505208, 2505208, 2505208, 2231326, 2615893, 3918426, 3109241, 2946975, 2587717, 2176851]⟩,
⟨50208,111389976052,19776446751,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 125333883, 125333883, 104660252, 66570736, 66570736, 66570736, 125333883, 66570736, 66570736, 66570736, 131929857, 65560191, 70977167, 102565551, 102565551, 145436968, 170088492],[3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3120784, 3120784, 3771097, 6047678, 6047678, 6047678, 3120784, 6047678, 6047678, 6047678, 2952915, 6139443, 5660023, 3854255, 3854255, 2656168, 2237457]⟩,
⟨47855,112533652273,20502739725,0,0,0,0,[126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 129816057, 129816057, 108403099, 68951432, 68951432, 68951432, 129816057, 68951432, 68951432, 68951432, 136412031, 67787529, 70316313, 103372342, 103372342, 145357239, 170895283],[3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 2999355, 2999355, 3640900, 5831491, 5831491, 5831491, 2999355, 5831491, 5831491, 5831491, 2854443, 5937183, 5712654, 3820135, 3820135, 2657920, 2226024]⟩,
⟨60285,114497962177,21565875441,0,0,0,0,[133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 136377573, 136377573, 113882303, 72436565, 72436565, 72436565, 136377573, 72436565, 72436565, 72436565, 142973547, 71048159, 57455469, 104051337, 104553415, 143805637, 171366677],[2927253, 2927253, 2927253, 2927253, 2927253, 2927253, 2927253, 2927253, 2855200, 2855200, 3450304, 5543796, 5543796, 5543796, 2855200, 5543796, 5543796, 5543796, 2710289, 5654369, 7038535, 3792278, 3774813, 2692008, 2220328]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_4_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_4_0_0 lg mn ≤ 108334787465733273 := by decide +kernel
theorem cert : Cert pk2_29_4_0_0 ![5000000000000,1490000000000,0,0] 108334787465733273 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_4_0_0 108334787465733273 ≤ 110728157830473319 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227936208714,0,0,516740904],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![870245908665,133770752237,2860056088,137727558],
![0,0,0,0],
![0,0,0,0],
![0,0,0,2840715115],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9478278609,0,0],
![0,0,0,0],
![126137378413,413414895674,69376082767,0],
![6147116237588,0,0,0],
![39848513038582,0,0,0],
![0,995157352081,63273119208,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1152244798853,102885652898,22331298448,518290400]
  | some i => match i.val with
    | 1 => ![449053936078,129104280612,17516630574,402136946]
    | 3 => ![414342916038,119238525169,19749009243,437540770]
    | 4 => ![414342916038,129104280612,17516630574,437540770]
    | 5 => ![1000807980497,98534114667,17703897927,600965898]
    | 7 => ![1081310304053,100401237005,18635356243,552724632]
    | 9 => ![983171056192,97612123751,18647298159,611534937]
    | 10 => ![1081437160409,100404837063,18637543499,552648531]
    | 12 => ![948993046508,96854385839,18049974661,635689198]
    | 13 => ![1112967323689,101503427382,20138725457,537243903]
    | 15 => ![2227372791560,98534114667,17703897927,592102696]
    | 16 => ![2956947108415,137871767792,41129036800,361476156]
    | 17 => ![1886357398725,99080827571,17834654375,586574494]
    | 18 => ![1761797929992,105070869658,21029231877,488325531]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129082528180,17512706425,140361184,2767682,103142248,3829866,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 125731865, 125731865, 104992588, 58283834, 58283834, 58283834, 125731865, 58283834, 58283834, 58283834, 125731865, 58283834, 41274909, 95998810, 99685492, 141853527, 169960505],[5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 3109636, 3109636, 3759536, 6931919, 6931919, 6931919, 3109636, 6931919, 6931919, 6931919, 3109636, 6931919, 9874559, 4131974, 3976058, 2734895, 2239589]⟩,
⟨67524,119218375373,19744722457,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 139506492, 139506492, 116495112, 56976283, 56976283, 56976283, 139506492, 56976283, 56976283, 56976283, 139506492, 56976283, 40418738, 95572722, 102164925, 141750234, 169960505],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 2786459, 2786459, 3368371, 7100209, 7100209, 7100209, 2786459, 7100209, 7100209, 7100209, 2786459, 7100209, 10085601, 4149994, 3871198, 2737165, 2239589]⟩,
⟨67524,129082528180,17512706425,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 125731865, 125731865, 104992588, 56976283, 56976283, 56976283, 125731865, 56976283, 56976283, 56976283, 125731865, 56976283, 40418738, 95572722, 99685492, 141750234, 169960505],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 3109636, 3109636, 3759536, 7100209, 7100209, 7100209, 3109636, 7100209, 7100209, 7100209, 3109636, 7100209, 10085601, 4149994, 3976058, 2737165, 2239589]⟩,
⟨52162,98517328183,17699999836,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 126887374, 126887374, 105957497, 67395860, 67395860, 67395860, 126887374, 67395860, 67395860, 67395860, 126887374, 63054409, 49262099, 99893484, 99893484, 142817145, 170168497],[3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3077269, 3077269, 3725971, 5972750, 5972750, 5972750, 3077269, 5972750, 5972750, 5972750, 3077269, 6396808, 8242015, 3967261, 3967261, 2713725, 2236124]⟩,
⟨53724,100384147218,18631302663,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 132634828, 132634828, 110756918, 70448606, 70448606, 70448606, 132634828, 70448606, 70448606, 70448606, 132634828, 65910506, 51247744, 100928026, 100928026, 143056704, 170854306],[3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 2937427, 2937427, 3559022, 5702118, 5702118, 5702118, 2937427, 5702118, 5702118, 5702118, 2937427, 6107632, 7915440, 3923509, 3923509, 2708462, 2226519]⟩,
⟨51492,97595487039,18643249789,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 132708515, 132708515, 110818450, 69817561, 69817561, 69817561, 132708515, 69817561, 69817561, 69817561, 132708515, 65947123, 48827072, 99757270, 100941289, 142764661, 170654509],[3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 2935809, 2935809, 3556881, 5752840, 5752840, 5752840, 2935809, 5752840, 5752840, 5752840, 2935809, 6104307, 8317359, 3973022, 3922948, 2714878, 2228933]⟩,
⟨54930,100387746691,18633492278,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 129133695, 129133695, 110768188, 70455775, 70455775, 70455775, 132648324, 70455775, 70455775, 70455775, 129133695, 65917212, 51250874, 100930455, 100930455, 143057081, 170854564],[3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3014346, 3014346, 3558630, 5701547, 5701547, 5701547, 2937131, 5701547, 5701547, 5701547, 3014346, 6107023, 7914946, 3923406, 3923406, 2708454, 2226516]⟩,
⟨51440,96837872217,18046015972,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 129022801, 129022801, 107740689, 68530087, 68530087, 68530087, 129022801, 68530087, 68530087, 68530087, 129022801, 64115572, 47984048, 99337725, 100277861, 142662954, 170552873],[3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3017453, 3017453, 3663942, 5869753, 5869753, 5869753, 3017453, 5869753, 5869753, 5869753, 3017453, 6287818, 8463366, 3990765, 3951005, 2717112, 2230161]⟩,
⟨59598,101486158550,20134391799,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 141911189, 141911189, 118503157, 74706939, 74706939, 74706939, 141911189, 74706939, 74706939, 74706939, 141911189, 70520231, 52028586, 101350557, 102597771, 143150909, 170918755],[3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 2733628, 2733628, 3312122, 5362983, 5362983, 5362983, 2733628, 5362983, 5362983, 5362983, 2733628, 5696414, 7792353, 3905639, 3852893, 2706392, 2225740]⟩,
⟨49350,98517328183,17700011769,0,0,0,0,[107999498, 107999498, 107999498, 107999498, 107999498, 107999498, 107999498, 107999498, 126887374, 126887374, 105957497, 67395860, 67395860, 67395860, 126887374, 67395860, 67395860, 67395860, 126887374, 63054409, 79516167, 99893484, 99893484, 146467159, 170168497],[3654940, 3654940, 3654940, 3654940, 3654940, 3654940, 3654940, 3654940, 3077269, 3077269, 3725971, 5972750, 5972750, 5972750, 3077269, 5972750, 5972750, 5972750, 3077269, 6396808, 5029592, 3967261, 3967261, 2633535, 2236124]⟩,
⟨29424,137848591134,41121431178,0,0,0,0,[170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 226657550, 144169008, 144169008, 144169008, 170456466, 144169008, 144169008, 144169008, 170456466, 134882047, 97511620, 123985952, 125911051, 148638228, 174672819],[2231326, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 1839006, 1839006, 1839006, 1643476, 2684025, 2684025, 2684025, 2231326, 2684025, 2684025, 2684025, 2231326, 2888057, 4067994, 3158542, 3104617, 2594826, 2180379]⟩,
⟨50208,99063952276,17830739652,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 127694192, 127694192, 106631233, 67824400, 67824400, 67824400, 127694192, 67824400, 67824400, 67824400, 127694192, 63455343, 71104783, 100038711, 100038711, 145452365, 170313724],[3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3054669, 3054669, 3702535, 5933835, 5933835, 5933835, 3054669, 5933835, 5933835, 5933835, 3054669, 6355629, 5649860, 3961120, 3961120, 2655830, 2233704]⟩,
⟨47855,105053021315,21024807757,0,0,0,0,[129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 147405954, 147405954, 123091569, 78294253, 78294253, 78294253, 147405954, 78294253, 78294253, 78294253, 147405954, 73250758, 68032437, 103586828, 103586828, 145081700, 172239676],[3014346, 3014346, 3014346, 3014346, 3014346, 3014346, 3014346, 3014346, 2615356, 2615356, 3183595, 5114154, 5114154, 5114154, 2615356, 5114154, 5114154, 5114154, 2615356, 5478954, 5914943, 3811064, 3811064, 2663973, 2209779]⟩,
⟨60285,102868159532,22326582216,0,0,0,0,[122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 155440201, 155440201, 129800580, 76186509, 76186509, 76186509, 146945235, 76186509, 76186509, 76186509, 155440201, 76186509, 52997392, 101832700, 105032993, 143267791, 170998718],[3199313, 3199313, 3199313, 3199313, 3199313, 3199313, 3199313, 3199313, 2481503, 2481503, 2999695, 5260020, 5260020, 5260020, 2623032, 5260020, 5260020, 5260020, 2481503, 5260020, 7645382, 3885249, 3758131, 2703824, 2224774]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_4_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_4_4_0 lg mn ≤ 103467671337592391 := by decide +kernel
theorem cert : Cert pk2_29_4_4_0 ![5000000000000,1490000000000,0,0] 103467671337592391 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_4_4_0 103467671337592391 ≤ 105861041702332437 := by decide +kernel
end pk2_29_4_4_0_v

namespace pk2_29_5_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506344408020,0,0,419409365],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![709896341611,121796944976,531513149,211143593],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1112951140],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,4610459071,1068973495,156917150],
![0,0,0,0],
![8078746161,418243139160,70964690819,1467375816],
![6147116237588,0,0,0],
![39848513038582,0,0,0],
![0,994690549003,60795267747,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1506323336368,112012361399,20163981847,512990096]
  | some i => match i.val with
    | 1 => ![449053936078,119607835088,19665443407,402137071]
    | 3 => ![414342916038,119607849824,19665443407,437540770]
    | 4 => ![414342916038,119607849824,19665443407,437540770]
    | 5 => ![1414627056834,111408853963,19780677594,555833658]
    | 7 => ![1542476677475,112774562578,20647940000,496167510]
    | 9 => ![1388452939062,109567501105,22470998210,568063228]
    | 10 => ![1541724209545,112758702804,20637866370,496449664]
    | 12 => ![1327767164111,108699092477,22013998511,596417320]
    | 13 => ![1562591859218,113198645130,20917204646,488628106]
    | 15 => ![2076719762608,111408853963,19780677594,520451367]
    | 16 => ![2832514975481,142840768437,40184348311,361476156]
    | 17 => ![1736297323811,111408853963,19780677594,520451367]
    | 18 => ![1556079075583,112552715998,20507079024,500111675]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,119587625299,19661170196,140361184,2767682,103142248,3829866,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 124622845, 124622845, 104066499, 62731061, 62731061, 62731061, 124622845, 62731061, 62731061, 62731061, 131218819, 62731061, 41274909, 95998810, 102437564, 141853527, 169960505],[5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 3140701, 3140701, 3791751, 6430019, 6430019, 6430019, 3140701, 6430019, 6430019, 6430019, 2968537, 6430019, 9874559, 4131974, 3859668, 2734895, 2239589]⟩,
⟨67524,119587640033,19661170196,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 124622845, 124622845, 104066499, 61423510, 61423510, 61423510, 124622845, 61423510, 61423510, 61423510, 131218819, 61423510, 40418738, 95572722, 102437564, 141750234, 169960505],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 3140701, 3140701, 3791751, 6568561, 6568561, 6568561, 3140701, 6568561, 6568561, 6568561, 2968537, 6568561, 10085601, 4149994, 3859668, 2737165, 2239589]⟩,
⟨67524,119587640033,19661170196,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 124622845, 124622845, 104066499, 61423510, 61423510, 61423510, 124622845, 61423510, 61423510, 61423510, 131218819, 61423510, 40418738, 95572722, 102437564, 141750234, 169960505],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 3140701, 3140701, 3791751, 6568561, 6568561, 6568561, 3140701, 6568561, 6568561, 6568561, 2968537, 6568561, 10085601, 4149994, 3859668, 2737165, 2239589]⟩,
⟨52162,111389976052,19776442142,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 125333883, 125333883, 104660252, 66570736, 66570736, 66570736, 125333883, 66570736, 66570736, 66570736, 131929857, 65560191, 52602098, 101635976, 102565551, 143220101, 170088492],[3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3120784, 3120784, 3771097, 6047678, 6047678, 6047678, 3120784, 6047678, 6047678, 6047678, 2952915, 6139443, 7701949, 3893568, 3854255, 2704872, 2237457]⟩,
⟨53724,112755462815,20643559488,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 130685223, 130685223, 109128897, 69413087, 69413087, 69413087, 130685223, 69413087, 69413087, 69413087, 137281197, 68219446, 55755601, 103205369, 103528792, 143600556, 171051733],[3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 2980260, 2980260, 3615653, 5789569, 5789569, 5789569, 2980260, 5789569, 5789569, 5789569, 2835348, 5897961, 7257318, 3827196, 3813518, 2696514, 2224133]⟩,
⟨51492,109548922311,22466328702,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 141934186, 141934186, 118522361, 75387946, 75387946, 75387946, 141934186, 75387946, 75387946, 75387946, 148530160, 73809421, 51956496, 101314681, 105553606, 143142212, 170912805],[3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 2733123, 2733123, 3311584, 5315284, 5315284, 5315284, 2733123, 5315284, 5315284, 5315284, 2596626, 5434462, 7803717, 3907157, 3740021, 2706583, 2225812]⟩,
⟨54930,112739605617,20633490208,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 130623063, 130623063, 109076990, 69380071, 69380071, 69380071, 130623063, 69380071, 69380071, 69380071, 137219037, 68188556, 55737039, 103196131, 103517604, 143598317, 171040544],[3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 2981625, 2981625, 3617459, 5792567, 5792567, 5792567, 2981625, 5792567, 5792567, 5792567, 2836714, 5900766, 7259707, 3827587, 3813991, 2696563, 2224269]⟩,
⟨51440,108680654751,22009395890,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 139114324, 139114324, 116167632, 73890184, 73890184, 73890184, 139114324, 73890184, 73890184, 73890184, 145710298, 72408140, 50459638, 100569744, 104905766, 142961622, 170789258],[3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 2795075, 2795075, 3377544, 5428030, 5428030, 5428030, 2795075, 5428030, 5428030, 5428030, 2650163, 5546060, 8039671, 3938661, 3762556, 2710551, 2227305]⟩,
⟨59598,113179476477,20912744529,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 132346689, 132346689, 110516307, 70295570, 70295570, 70295570, 132346689, 70295570, 70295570, 70295570, 138942663, 69045082, 56251754, 103452288, 103827856, 143660415, 171267325],[3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 2943758, 2943758, 3567392, 5714306, 5714306, 5714306, 2943758, 5714306, 5714306, 5714306, 2798846, 5822987, 7193460, 3816754, 3800870, 2695198, 2221528]⟩,
⟨49350,111389976052,19776454075,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 125333883, 125333883, 104660252, 66570736, 66570736, 66570736, 125333883, 66570736, 66570736, 66570736, 131929857, 65560191, 68933075, 102565551, 102565551, 145190358, 170088492],[3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3120784, 3120784, 3771097, 6047678, 6047678, 6047678, 3120784, 6047678, 6047678, 6047678, 2952915, 6139443, 5833158, 3854255, 3854255, 2661586, 2237457]⟩,
⟨29424,142816784593,40176896148,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 133441375, 133441375, 133441375, 202924353, 133441375, 133441375, 133441375, 170456466, 128123212, 87575281, 119040966, 125227268, 147439455, 173852697],[1839006, 2231326, 1839006, 1839006, 2231326, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 2919708, 2919708, 2919708, 1839006, 2919708, 2919708, 2919708, 2231326, 3042651, 4546901, 3297058, 3123771, 2614798, 2190288]⟩,
⟨50208,111389976052,19776446751,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 125333883, 125333883, 104660252, 66570736, 66570736, 66570736, 125333883, 66570736, 66570736, 66570736, 131929857, 65560191, 60536321, 102565551, 102565551, 144177328, 170088492],[3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3120784, 3120784, 3771097, 6047678, 6047678, 6047678, 3120784, 6047678, 6047678, 6047678, 2952915, 6139443, 6670890, 3854255, 3854255, 2683842, 2237457]⟩,
⟨47855,112533652273,20502739725,0,0,0,0,[126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 129816057, 129816057, 108403099, 68951432, 68951432, 68951432, 129816057, 68951432, 68951432, 68951432, 136412031, 67787529, 56091114, 103372342, 103372342, 143641034, 170895283],[3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 3087100, 2999355, 2999355, 3640900, 5831491, 5831491, 5831491, 2999355, 5831491, 5831491, 5831491, 2854443, 5937183, 7214135, 3820135, 3820135, 2695624, 2226024]⟩,
⟨54277,111993385451,20159649232,0,0,0,0,[124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 127699017, 127699017, 106635261, 67826971, 67826971, 67826971, 127699017, 67826971, 67826971, 67826971, 134294991, 66735503, 54863851, 102761575, 102991275, 143492971, 170514216],[3146401, 3146401, 3146401, 3146401, 3146401, 3146401, 3146401, 3146401, 3054534, 3054534, 3702395, 5933601, 5933601, 5933601, 3054534, 5933601, 5933601, 5933601, 2900954, 6032715, 7378846, 3845965, 3836251, 2698877, 2230628]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_5_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_5_0_0 lg mn ≤ 106255904075018633 := by decide +kernel
theorem cert : Cert pk2_29_5_0_0 ![5000000000000,1490000000000,0,0] 106255904075018633 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_5_0_0 106255904075018633 ≤ 108582013432652329 := by decide +kernel
end pk2_29_5_0_0_v

namespace pk2_29_5_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227936208714,0,0,516740904],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![870245908665,133770752237,2860056088,137727558],
![0,0,0,0],
![0,0,0,0],
![0,0,0,2839440322],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9478278609,0,0],
![0,0,0,0],
![126137378413,413414895674,69548353495,0],
![6147116237588,0,0,0],
![39848513038582,0,0,0],
![0,995126261240,63111267785,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1070633855572,100739290341,18451358446,559122561]
  | some i => match i.val with
    | 1 => ![449053936078,129150327607,17506211442,402136946]
    | 3 => ![414342916038,119281151774,19739363829,437540770]
    | 4 => ![414342916038,129150327607,17506211442,437540770]
    | 5 => ![1000807980497,98735428384,17662356126,600965898]
    | 7 => ![1081310304053,100401237005,18635356522,552724632]
    | 9 => ![983171056192,97612123751,18647298159,611534937]
    | 10 => ![1081437160409,100404837063,18637543499,552648869]
    | 12 => ![948993046508,96854278640,18049974895,635689198]
    | 13 => ![1112967323689,101503427382,20138725305,537917202]
    | 15 => ![1624121391367,98735428384,17662356126,587850187]
    | 16 => ![2239850135188,137871767792,32886852247,361476156]
    | 17 => ![1333810612533,99080827571,17834654375,580566287]
    | 18 => ![1296517812600,100093837008,18448948985,559206241]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129128567696,17502288986,140361184,2767682,103142248,3829866,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 125667574, 125667574, 104938902, 58283834, 58283834, 58283834, 125667574, 58283834, 58283834, 58283834, 125667574, 58283834, 41274909, 95998810, 99865256, 141853527, 169960505],[5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 5579238, 3111437, 3111437, 3761404, 6931919, 6931919, 6931919, 3111437, 6931919, 6931919, 6931919, 3111437, 6931919, 9874559, 4131974, 3968455, 2734895, 2239589]⟩,
⟨67524,119260995053,19735078610,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 139446976, 139446976, 116445413, 56976283, 56976283, 56976283, 139446976, 56976283, 56976283, 56976283, 139446976, 56976283, 40418738, 95572722, 102345548, 141750234, 169960505],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 2787767, 2787767, 3369763, 7100209, 7100209, 7100209, 2787767, 7100209, 7100209, 7100209, 2787767, 7100209, 10085601, 4149994, 3863559, 2737165, 2239589]⟩,
⟨67524,129128567696,17502288986,129511539,3006045,95169554,4167044,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 125667574, 125667574, 104938902, 56976283, 56976283, 56976283, 125667574, 56976283, 56976283, 56976283, 125667574, 56976283, 40418738, 95572722, 99865256, 141750234, 169960505],[5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 5890614, 3111437, 3111437, 3761404, 7100209, 7100209, 7100209, 3111437, 7100209, 7100209, 7100209, 3111437, 7100209, 10085601, 4149994, 3968455, 2737165, 2239589]⟩,
⟨52162,98718609197,17658464784,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 126631045, 126631045, 105743450, 67259712, 67259712, 67259712, 126631045, 67259712, 67259712, 67259712, 126631045, 62927031, 49262099, 99973769, 100038681, 142817145, 170133930],[3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3709656, 3084449, 3084449, 3733417, 5985113, 5985113, 5985113, 3084449, 5985113, 5985113, 5985113, 3084449, 6409891, 8242015, 3963866, 3961121, 2713725, 2236700]⟩,
⟨53724,100384147218,18631302942,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 132634828, 132634828, 110756918, 70448606, 70448606, 70448606, 132634828, 70448606, 70448606, 70448606, 132634828, 65910506, 51247744, 100961958, 101119362, 143056704, 170854306],[3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 3411870, 2937427, 2937427, 3559022, 5702118, 5702118, 5702118, 2937427, 5702118, 5702118, 5702118, 2937427, 6107632, 7915440, 3922074, 3915417, 2708462, 2226519]⟩,
⟨51492,97595487039,18643249789,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 132708515, 132708515, 110818450, 69817561, 69817561, 69817561, 132708515, 69817561, 69817561, 69817561, 132708515, 65947123, 48827072, 99757270, 101132625, 142764661, 170654509],[3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 3774897, 2935809, 2935809, 3556881, 5752840, 5752840, 5752840, 2935809, 5752840, 5752840, 5752840, 2935809, 6104307, 8317359, 3973022, 3914856, 2714878, 2228933]⟩,
⟨54930,100387746691,18633492278,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 132648324, 132648324, 110768188, 70455775, 70455775, 70455775, 132648324, 70455775, 70455775, 70455775, 132648324, 65917212, 51250874, 100963516, 101121791, 143057081, 170854564],[3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 3411401, 2937131, 2937131, 3558630, 5701547, 5701547, 5701547, 2937131, 5701547, 5701547, 5701547, 2937131, 6107023, 7914946, 3922008, 3915314, 2708454, 2226516]⟩,
⟨51440,96837765035,18046016206,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 129022801, 129022801, 107740689, 68530087, 68530087, 68530087, 129022801, 68530087, 68530087, 68530087, 129022801, 64115572, 47984048, 99337725, 100469197, 142662954, 170564446],[3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3923997, 3017453, 3017453, 3663942, 5869753, 5869753, 5869753, 3017453, 5869753, 5869753, 5869753, 3017453, 6287818, 8463366, 3990765, 3942914, 2717112, 2230021]⟩,
⟨59598,101486158550,20134391647,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 141911189, 141911189, 118503157, 74706939, 74706939, 74706939, 141911189, 74706939, 74706939, 74706939, 141911189, 70520231, 52028586, 101350557, 102789106, 143150909, 170918755],[3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 3316311, 2733628, 2733628, 3312122, 5362983, 5362983, 5362983, 2733628, 5362983, 5362983, 5362983, 2733628, 5696414, 7792353, 3905639, 3844801, 2706392, 2225740]⟩,
⟨49350,98718609197,17658476716,0,0,0,0,[108753993, 108753993, 108753993, 108753993, 108753993, 108753993, 108753993, 108753993, 126631045, 126631045, 105743450, 67259712, 67259712, 67259712, 126631045, 67259712, 67259712, 67259712, 126631045, 62927031, 64636555, 100038681, 100038681, 144672002, 170133930],[3628694, 3628694, 3628694, 3628694, 3628694, 3628694, 3628694, 3628694, 3084449, 3084449, 3733417, 5985113, 5985113, 5985113, 3084449, 5985113, 5985113, 5985113, 3084449, 6409891, 6234308, 3961121, 3961121, 2672974, 2236700]⟩,
⟨29424,137848591134,32880585520,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 202924353, 202924353, 202924353, 170456466, 117156213, 117156213, 117156213, 170456466, 117156213, 117156213, 117156213, 170456466, 109609340, 79823925, 115183374, 116948051, 146504289, 173212918],[2231326, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 1839006, 1839006, 1839006, 2231326, 3349852, 3349852, 3349852, 2231326, 3349852, 3349852, 3349852, 2231326, 3598941, 5008294, 3405114, 3355683, 2632719, 2198019]⟩,
⟨50208,99063952276,17830739652,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 127694192, 127694192, 106631233, 67824400, 67824400, 67824400, 127694192, 67824400, 67824400, 67824400, 127694192, 63455343, 57475838, 100230047, 100230047, 143808095, 170325296],[3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3583732, 3054669, 3054669, 3702535, 5933835, 5933835, 5933835, 3054669, 5933835, 5933835, 5933835, 3054669, 6355629, 7035913, 3953028, 3953028, 2691954, 2233512]⟩,
⟨47855,100076797156,18444944017,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 131484624, 131484624, 109796439, 69837678, 69837678, 69837678, 131484624, 69837678, 69837678, 69837678, 131484624, 65338932, 56555985, 100912325, 100912325, 143697119, 170456466],[3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 3451880, 2962697, 2962697, 3592432, 5751013, 5751013, 5751013, 2962697, 5751013, 5751013, 5751013, 2962697, 6162168, 7154304, 3924173, 3924173, 2694392, 2231326]⟩,
⟨54277,100722145639,18447304037,0,0,0,0,[113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 131499492, 131499492, 109808854, 69845575, 69845575, 69845575, 131499492, 69845575, 69845575, 69845575, 131499492, 65346320, 50984402, 100830902, 100915001, 143024933, 170832570],[3451363, 3451363, 3451363, 3451363, 3451363, 3451363, 3451363, 3451363, 2962370, 2962370, 3592001, 5750296, 5750296, 5750296, 2962370, 5750296, 5750296, 5750296, 2962370, 6161410, 7956951, 3927616, 3924060, 2709160, 2226782]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_5_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_5_4_0 lg mn ≤ 100749273809267112 := by decide +kernel
theorem cert : Cert pk2_29_5_4_0 ![5000000000000,1490000000000,0,0] 100749273809267112 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_5_4_0 100749273809267112 ≤ 103075383166900808 := by decide +kernel
end pk2_29_5_4_0_v

namespace pk2_29_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789253276993,0,0,355211137],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![145997452698,87621429126,51066570,212598314],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1052850379],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7220226751,317512712,233167033],
![0,0,0,0],
![204810551498,439602854601,64775035062,1735275390],
![5726046764724,0,0,0],
![40353840726048,0,0,0],
![0,992927176832,69212832144,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2067928243062,124145148732,23094208601,440753754]
  | some i => match i.val with
    | 1 => ![449053936078,124010004640,18669442348,402137459]
    | 3 => ![414342916038,124010004640,18669442348,437540770]
    | 4 => ![414342916038,124010004640,18669442348,437540770]
    | 5 => ![1830156970865,119894972811,20438827208,562966223]
    | 7 => ![2009219386062,123030398015,22438558490,455152378]
    | 9 => ![1805960803177,119600404662,26054000051,509589047]
    | 10 => ![2007340562825,122994732507,22417575634,455613289]
    | 12 => ![1704552848311,120155246131,25934979432,541299406]
    | 13 => ![2011316850843,123070229782,22461983671,454637985]
    | 15 => ![3066617128912,119776742194,20336846988,572223409]
    | 16 => ![4167525070358,147653667315,51958890723,297920115]
    | 17 => ![2481434774209,121455192657,21512076324,475499449]
    | 18 => ![2571899193007,122782999613,22293043439,458348129]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,123989079744,18665330932,140361184,2767682,103142248,3829866,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 95391791, 95391791, 95391791, 61354200, 61354200, 61354200, 95391791, 61354200, 61354200, 61354200, 95391791, 58375513, 39196622, 89795764, 93088440, 141853527, 169960505],[4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4157646, 4157646, 4157646, 6576555, 6576555, 6576555, 4157646, 6576555, 6576555, 6576555, 4157646, 6920120, 10405782, 4434699, 4268319, 2734895, 2239589]⟩,
⟨67524,123989079744,18665330932,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 89369676, 93088440, 141750234, 169960505],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4272795, 4272795, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6576555, 4272795, 6920120, 10645157, 4456230, 4268319, 2737165, 2239589]⟩,
⟨67524,123989079744,18665330932,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 89369676, 93088440, 141750234, 169960505],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4272795, 4272795, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6576555, 4272795, 6920120, 10645157, 4456230, 4268319, 2737165, 2239589]⟩,
⟨52162,119874716379,20434484843,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126430364, 126430364, 105575871, 67153152, 67153152, 67153152, 126430364, 67153152, 67153152, 67153152, 128389539, 63800913, 53795003, 95053640, 95053640, 143614755, 171236088],[3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3090070, 3090070, 3739246, 5994790, 5994790, 5994790, 3090070, 5994790, 5994790, 5994790, 3035191, 6320136, 7531481, 4171947, 4171947, 2696202, 2221906]⟩,
⟨53724,123009632251,22433887102,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138769468, 138769468, 115879659, 73707037, 73707037, 73707037, 138769468, 73707037, 73707037, 73707037, 140728643, 69932615, 58211699, 97274679, 97274679, 144147609, 171600632],[2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2802651, 2802651, 3385610, 5442616, 5442616, 5442616, 2802651, 5442616, 5442616, 5442616, 2759609, 5743211, 6941204, 4078015, 4078015, 2684495, 2217501]⟩,
⟨51492,119580196080,26048748505,0,0,0,0,[124447917, 124447917, 124447917, 124447917, 124447917, 124447917, 124447917, 124447917, 134508534, 134508534, 134508534, 85556223, 85556223, 85556223, 134508534, 85556223, 85556223, 85556223, 134508534, 81018510, 53198188, 96763878, 101290236, 143542752, 171186828],[3145601, 3145601, 3145601, 3145601, 3145601, 3145601, 3145601, 3145601, 2896263, 2896263, 2896263, 4661586, 4661586, 4661586, 2896263, 4661586, 4661586, 4661586, 2896263, 4931586, 7616708, 4099618, 3908190, 2697783, 2222501]⟩,
⟨54930,122973972537,22412910369,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138639996, 138639996, 115771543, 73638268, 73638268, 73638268, 138639996, 73638268, 73638268, 73638268, 140599171, 69868276, 58165356, 97251374, 97251374, 144142018, 171596807],[2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2805496, 2805496, 3388639, 5448093, 5448093, 5448093, 2805496, 5448093, 5448093, 5448093, 2762453, 5748335, 6947168, 4079001, 4079001, 2684618, 2217547]⟩,
⟨51440,120134947419,25929739870,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 127520553, 127520553, 127520553, 84128303, 84128303, 84128303, 127520553, 84128303, 84128303, 84128303, 127520553, 80653561, 50696888, 95519064, 101158044, 143240981, 170980377],[3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3059533, 3059533, 3059533, 4746549, 4746549, 4746549, 3059533, 4746549, 4746549, 4746549, 3059533, 4953301, 8002272, 4152263, 3913781, 2704413, 2224996]⟩,
⟨59598,123049457547,22457272613,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138914010, 138914010, 116000359, 73783810, 73783810, 73783810, 138914010, 73783810, 73783810, 73783810, 140873185, 70004443, 58263437, 97300696, 97300696, 144153851, 171604902],[2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2799476, 2799476, 3382229, 5436502, 5436502, 5436502, 2799476, 5436502, 5436502, 5436502, 2756433, 5737491, 6934545, 4076915, 4076915, 2684358, 2217449]⟩,
⟨49350,119756504967,20332533123,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125801106, 125801106, 105050408, 66818923, 66818923, 66818923, 125801106, 66818923, 66818923, 66818923, 127760281, 63488214, 84293145, 94940374, 94940374, 147294216, 171812439],[3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3107697, 3107697, 3757525, 6025140, 6025140, 6025140, 3107697, 6025140, 6025140, 6025140, 3052818, 6352253, 4736741, 4176737, 4176737, 2617218, 2214941]⟩,
⟨29424,147628901644,51949525853,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 250671240, 250671240, 250671240, 170456466, 170456466, 170456466, 202924353, 170456466, 146945235, 170456466, 250671240, 160449719, 111447799, 125752773, 130061985, 150570300, 175994616],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1445636, 1445636, 1445636, 2231326, 2231326, 2231326, 1839006, 2231326, 2623032, 2231326, 1445636, 2398042, 3534989, 3109051, 2993952, 2562637, 2164407]⟩,
⟨50208,121434682776,21507564225,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 133052720, 133052720, 111105880, 70670600, 70670600, 70670600, 133052720, 70670600, 70670600, 70670600, 135011895, 67091777, 69859219, 96245664, 96245664, 145552829, 172561991],[2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2928246, 2928246, 3546883, 5684438, 5684438, 5684438, 2928246, 5684438, 5684438, 5684438, 2885204, 6000363, 5749057, 4121534, 4121534, 2653623, 2205884]⟩,
⟨47855,122762274037,22288414020,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137871583, 137871583, 115129878, 73230127, 73230127, 73230127, 137871583, 73230127, 73230127, 73230127, 139830757, 69486427, 72090585, 97113060, 97113060, 145822033, 172746163],[2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2822377, 2822377, 3406907, 5480597, 5480597, 5480597, 2822377, 5480597, 5480597, 5480597, 2779335, 5782909, 5571350, 4084850, 4084850, 2647708, 2203659]⟩,
⟨60285,124124201883,23089368439,0,0,0,0,[142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142815078, 142815078, 119257952, 75855853, 75855853, 75855853, 142815078, 75855853, 75855853, 75855853, 144774253, 71943010, 59659797, 98002889, 98002889, 144322315, 171720154],[2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 2713770, 2713770, 3290980, 5282903, 5282903, 5282903, 2713770, 5282903, 5282903, 5282903, 2670728, 5583103, 6771989, 4047218, 4047218, 2680657, 2216057]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_8_0_0 lg mn ≤ 112714174094669274 := by decide +kernel
theorem cert : Cert pk2_29_8_0_0 ![5000000000000,1490000000000,0,0] 112714174094669274 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_8_0_0 112714174094669274 ≤ 115107544459409320 := by decide +kernel
end pk2_29_8_0_0_v

namespace pk2_29_8_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789253276993,0,0,355211137],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,55176122826,0,214373979],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047949681],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11731567167,0,266372796],
![0,0,0,0],
![257737629861,469815126239,63750205392,1764100902],
![5713597305176,0,0,0],
![40459360559931,0,0,0],
![0,991881264933,70327380573,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2067928243062,124145148732,23094208354,440753754]
  | some i => match i.val with
    | 1 => ![449053935944,122777610785,18948302833,402137176]
    | 3 => ![414342916038,122777610785,18948302833,437540770]
    | 4 => ![414342916038,122777610785,18948302833,437540770]
    | 5 => ![1830156970865,119894982210,20438827531,570726356]
    | 7 => ![2009219386062,123030398015,22438558509,455152378]
    | 9 => ![1795085603774,119440859917,26212946258,512989647]
    | 10 => ![2007340562825,122994732507,22417575608,455613289]
    | 12 => ![1704552848311,118922852276,25934979239,541299406]
    | 13 => ![2011316850843,123070229782,22461983658,454637985]
    | 15 => ![3066617128912,120044414105,20336846743,579983202]
    | 16 => ![4321537608301,163553175060,50008414351,361476156]
    | 17 => ![2594777653011,121455192657,21512076550,475499166]
    | 18 => ![2571899193007,122782999613,22293043162,458348129]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122756886085,18944146117,140361184,2767682,103142248,3829866,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 62100784, 62100784, 62100784, 85331174, 62100784, 62100784, 62100784, 85331174, 58100425, 36900977, 88500477, 91850546, 141853527, 169960505],[4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 6494753, 6494753, 6494753, 4674977, 6494753, 6494753, 6494753, 4674977, 6955525, 11067780, 4500151, 4330870, 2734895, 2239589]⟩,
⟨67524,122756886085,18944146117,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 88074389, 91850546, 141750234, 169960505],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 6494753, 6494753, 6494753, 4817299, 6494753, 6494753, 6494753, 4817299, 6955525, 11334972, 4521681, 4330870, 2737165, 2239589]⟩,
⟨67524,122756886085,18944146117,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 88074389, 91850546, 141750234, 169960505],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 6494753, 6494753, 6494753, 4817299, 6494753, 6494753, 6494753, 4817299, 6955525, 11334972, 4521681, 4330870, 2737165, 2239589]⟩,
⟨52162,119874725776,20434485166,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 105312746, 66985804, 66985804, 66985804, 126115264, 66985804, 66985804, 66985804, 126115264, 62670765, 51499358, 93506025, 93506025, 143614755, 171236088],[3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3748399, 6009986, 6009986, 6009986, 3098897, 6009986, 6009986, 6009986, 3098897, 6436212, 7875777, 4247219, 4247219, 2696202, 2221906]⟩,
⟨53724,123009632251,22433887121,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 115616534, 73539689, 73539689, 73539689, 138454368, 73539689, 73539689, 73539689, 138454368, 68802467, 55916054, 95727063, 95727063, 144147609, 171600632],[2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 3392981, 5455943, 5455943, 5455943, 2809574, 5455943, 5455943, 5455943, 2809574, 5845018, 7236667, 4143466, 4143466, 2684495, 2217501]⟩,
⟨51492,119420677253,26207668892,0,0,0,0,[123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 85909802, 85909802, 85909802, 123698508, 85909802, 85909802, 85909802, 123698508, 80375733, 50634297, 95335094, 99919157, 143510389, 171164688],[3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 4640548, 4640548, 4640548, 3166593, 4640548, 4640548, 4640548, 3166593, 4970106, 8012139, 4160043, 3966176, 2698494, 2222768]⟩,
⟨54930,122973972537,22412910343,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 115508418, 73470920, 73470920, 73470920, 138324896, 73470920, 73470920, 73470920, 138324896, 68738128, 55869711, 95703758, 95703758, 144142018, 171596807],[2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 3396009, 5461420, 5461420, 5461420, 2812418, 5461420, 5461420, 5461420, 2812418, 5850861, 7242631, 4144452, 4144452, 2684618, 2217547]⟩,
⟨51440,118902753759,25929739677,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 84998798, 84998798, 84998798, 117459936, 84998798, 84998798, 84998798, 117459936, 79523413, 48401243, 94223777, 99610428, 143240981, 170980377],[3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 4694754, 4694754, 4694754, 3341344, 4694754, 4694754, 4694754, 3341344, 5029091, 8391110, 4210950, 3979232, 2704413, 2224996]⟩,
⟨59598,123049457547,22457272600,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 115737234, 73616462, 73616462, 73616462, 138598910, 73616462, 73616462, 73616462, 138598910, 68874295, 55967792, 95753081, 95753081, 144153851, 171604902],[2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 3389600, 5449829, 5449829, 5449829, 2806398, 5449829, 5449829, 5449829, 2806398, 5838496, 7230008, 4142366, 4142366, 2684358, 2217449]⟩,
⟨49350,120024133396,20332532878,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 104787283, 66651575, 66651575, 66651575, 125486006, 66651575, 66651575, 66651575, 125486006, 62358066, 81997500, 93392758, 93392758, 147294216, 171502717],[3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3766678, 6040337, 6040337, 6040337, 3116523, 6040337, 6040337, 6040337, 3116523, 6468328, 4873335, 4252942, 4252942, 2617218, 2218684]⟩,
⟨29424,163525826605,49999366325,0,0,0,0,[237241860, 170456466, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 163896659, 163896659, 163896659, 250671240, 163896659, 163896659, 163896659, 202924353, 153338896, 112950982, 126348037, 126348037, 151028611, 176308162],[1556276, 2231326, 2231326, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 2340615, 2340615, 2340615, 1445636, 2340615, 2340615, 2340615, 1839006, 2516511, 3482700, 3092376, 3092376, 2555001, 2160618]⟩,
⟨50208,121434682776,21507564451,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 110842755, 70503252, 70503252, 70503252, 132737620, 70503252, 70503252, 70503252, 132737620, 65961629, 70359255, 94698049, 94698049, 145890115, 172792740],[2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 3556036, 5697766, 5697766, 5697766, 2935169, 5697766, 5697766, 5697766, 2935169, 6102990, 5709234, 4186985, 4186985, 2646213, 2203096]⟩,
⟨47855,122762274037,22288413743,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 114866753, 73062779, 73062779, 73062779, 137556483, 73062779, 73062779, 73062779, 137556483, 68356279, 69794940, 95565444, 95565444, 145822033, 172746163],[2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 3416060, 5493925, 5493925, 5493925, 2829300, 5493925, 5493925, 5493925, 2829300, 5885536, 5754894, 4150302, 4150302, 2647708, 2203659]⟩,
⟨60285,124124201883,23089368192,0,0,0,0,[142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 118994827, 75688504, 75688504, 75688504, 142499978, 75688504, 75688504, 75688504, 142499978, 70812862, 57364152, 96455273, 96455273, 144322315, 170456466],[2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 3298350, 5294484, 5294484, 5294484, 2720693, 5294484, 5294484, 5294484, 2720693, 5673108, 7050288, 4112669, 4112669, 2680657, 2231326]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_8_8_0 lg mn ≤ 111550462143318575 := by decide +kernel
theorem cert : Cert pk2_29_8_8_0 ![5000000000000,1490000000000,0,0] 111550462143318575 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_8_8_0 111550462143318575 ≤ 113943832508058621 := by decide +kernel
end pk2_29_8_8_0_v

namespace pk2_29_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789253276993,0,0,355211137],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![145997452698,87621429126,51066570,212598314],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1052850379],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7220226751,317512712,233167033],
![0,0,0,0],
![204810551498,439602854601,64775035062,1735275390],
![5726046764724,0,0,0],
![40353840726048,0,0,0],
![0,992927176832,69212832144,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1941986985913,121753818160,21687722471,471641473]
  | some i => match i.val with
    | 1 => ![449053936078,124010004640,18669442348,402137459]
    | 3 => ![414342916038,124010004640,18669442348,437540770]
    | 4 => ![414342916038,124010004640,18669442348,437540770]
    | 5 => ![1830156970865,119894972811,20438827208,562966223]
    | 7 => ![2009219386062,123030398015,22438558490,455152378]
    | 9 => ![1819672891605,119759225918,25853591909,505301144]
    | 10 => ![2007340562825,122994732507,22417575634,455613289]
    | 12 => ![1704552848311,120155246131,25934979432,541299406]
    | 13 => ![2011316850843,123070229782,22461983671,454637985]
    | 15 => ![2564341827403,119776742194,20336846988,572223409]
    | 16 => ![3333321695799,159971747587,48211295424,297920115]
    | 17 => ![2135666891492,121455192657,21512076324,475499449]
    | 18 => ![2101769484591,122782999613,22293043439,458348129]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,123989079744,18665330932,140361184,2767682,103142248,3829866,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 95391791, 95391791, 95391791, 61354200, 61354200, 61354200, 95391791, 61354200, 61354200, 61354200, 95391791, 58375513, 39196622, 89795764, 93088440, 141853527, 169960505],[4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4157646, 4157646, 4157646, 6576555, 6576555, 6576555, 4157646, 6576555, 6576555, 6576555, 4157646, 6920120, 10405782, 4434699, 4268319, 2734895, 2239589]⟩,
⟨67524,123989079744,18665330932,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 89369676, 93088440, 141750234, 169960505],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4272795, 4272795, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6576555, 4272795, 6920120, 10645157, 4456230, 4268319, 2737165, 2239589]⟩,
⟨67524,123989079744,18665330932,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 89369676, 93088440, 141750234, 169960505],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4272795, 4272795, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6576555, 4272795, 6920120, 10645157, 4456230, 4268319, 2737165, 2239589]⟩,
⟨52162,119874716379,20434484843,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126430364, 126430364, 105575871, 67153152, 67153152, 67153152, 126430364, 67153152, 67153152, 67153152, 128389539, 63800913, 53795003, 95053640, 95053640, 143614755, 171236088],[3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3090070, 3090070, 3739246, 5994790, 5994790, 5994790, 3090070, 5994790, 5994790, 5994790, 3035191, 6320136, 7531481, 4171947, 4171947, 2696202, 2221906]⟩,
⟨53724,123009632251,22433887102,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138769468, 138769468, 115879659, 73707037, 73707037, 73707037, 138769468, 73707037, 73707037, 73707037, 140728643, 69932615, 58211699, 97274679, 97274679, 144147609, 171600632],[2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2802651, 2802651, 3385610, 5442616, 5442616, 5442616, 2802651, 5442616, 5442616, 5442616, 2759609, 5743211, 6941204, 4078015, 4078015, 2684495, 2217501]⟩,
⟨51492,119738991537,25848372918,0,0,0,0,[125392815, 125392815, 125392815, 125392815, 125392815, 125392815, 125392815, 125392815, 135453432, 135453432, 133475913, 84899408, 84899408, 84899408, 135453432, 84899408, 84899408, 84899408, 135453432, 80404006, 53536407, 96932198, 101067649, 143583556, 171214744],[3119134, 3119134, 3119134, 3119134, 3119134, 3119134, 3119134, 3119134, 2875504, 2875504, 2918949, 4700667, 4700667, 4700667, 2875504, 4700667, 4700667, 4700667, 2875504, 4968150, 7568409, 4092499, 3917604, 2696887, 2222164]⟩,
⟨54930,122973972537,22412910369,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138639996, 138639996, 115771543, 73638268, 73638268, 73638268, 138639996, 73638268, 73638268, 73638268, 140599171, 69868276, 58165356, 97251374, 97251374, 144142018, 171596807],[2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2805496, 2805496, 3388639, 5448093, 5448093, 5448093, 2805496, 5448093, 5448093, 5448093, 2762453, 5748335, 6947168, 4079001, 4079001, 2684618, 2217547]⟩,
⟨51440,120134947419,25929739870,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 127520553, 127520553, 127520553, 84128303, 84128303, 84128303, 127520553, 84128303, 84128303, 84128303, 127520553, 80653561, 50696888, 95519064, 101158044, 143240981, 170980377],[3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3059533, 3059533, 3059533, 4746549, 4746549, 4746549, 3059533, 4746549, 4746549, 4746549, 3059533, 4953301, 8002272, 4152263, 3913781, 2704413, 2224996]⟩,
⟨59598,123049457547,22457272613,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138914010, 138914010, 116000359, 73783810, 73783810, 73783810, 138914010, 73783810, 73783810, 73783810, 140873185, 70004443, 58263437, 97300696, 97300696, 144153851, 171604902],[2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2799476, 2799476, 3382229, 5436502, 5436502, 5436502, 2799476, 5436502, 5436502, 5436502, 2756433, 5737491, 6934545, 4076915, 4076915, 2684358, 2217449]⟩,
⟨49350,119756504967,20332533123,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125801106, 125801106, 105050408, 66818923, 66818923, 66818923, 125801106, 66818923, 66818923, 66818923, 127760281, 63488214, 71904181, 94940374, 94940374, 145799544, 171812439],[3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3107697, 3107697, 3757525, 6025140, 6025140, 6025140, 3107697, 6025140, 6025140, 6025140, 3052818, 6352253, 5586196, 4176737, 4176737, 2648202, 2214941]⟩,
⟨29424,159944980914,48202539329,0,0,0,0,[202924353, 202924353, 229697653, 229697653, 229697653, 229697653, 202924353, 202924353, 202924353, 202924353, 146945235, 158174161, 158174161, 158174161, 239758270, 158174161, 158174161, 158174161, 202924353, 148958606, 90871599, 115512683, 125899649, 148087876, 174296304],[1839006, 1839006, 1618430, 1618430, 1618430, 1618430, 1839006, 1839006, 1839006, 1839006, 2623032, 2435954, 2435954, 2435954, 1535544, 2435954, 2435954, 2435954, 1839006, 2589488, 4380337, 3395890, 3104936, 2603995, 2184928]⟩,
⟨50208,121434682776,21507564225,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 133052720, 133052720, 111105880, 70670600, 70670600, 70670600, 133052720, 70670600, 70670600, 70670600, 135011895, 67091777, 61330612, 96245664, 96245664, 144523891, 171858060],[2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2928246, 2928246, 3546883, 5684438, 5684438, 5684438, 2928246, 5684438, 5684438, 5684438, 2885204, 6000363, 6579276, 4121534, 4121534, 2676228, 2214390]⟩,
⟨47855,122762274037,22288414020,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137871583, 137871583, 115129878, 73230127, 73230127, 73230127, 137871583, 73230127, 73230127, 73230127, 139830757, 69486427, 60494515, 97113060, 97113060, 144423020, 171789050],[2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2822377, 2822377, 3406907, 5480597, 5480597, 5480597, 2822377, 5480597, 5480597, 5480597, 2779335, 5782909, 6675712, 4084850, 4084850, 2678444, 2215224]⟩,
⟨54277,121733259769,21683142334,0,0,0,0,[133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 134136522, 134136522, 112010910, 71246259, 71246259, 71246259, 134136522, 71246259, 71246259, 71246259, 136095697, 67630353, 56553369, 96440749, 96440749, 143947539, 171463757],[2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 2904436, 2904436, 3515401, 5638593, 5638593, 5638593, 2904436, 5638593, 5638593, 5638593, 2861393, 5951456, 7154640, 4113283, 4113283, 2688890, 2219155]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_9_0_0 lg mn ≤ 110450680367557408 := by decide +kernel
theorem cert : Cert pk2_29_9_0_0 ![5000000000000,1490000000000,0,0] 110450680367557408 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_9_0_0 110450680367557408 ≤ 112776789725191104 := by decide +kernel
end pk2_29_9_0_0_v

namespace pk2_29_9_1_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789253276993,0,0,355211137],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![145997452698,87621429126,51066570,212598314],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1099891985],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7220226751,317512712,234853349],
![0,0,0,0],
![204810551498,439602854601,64775035062,1686547467],
![5726046764724,0,0,0],
![40353840726048,0,0,0],
![0,992927176832,69212832144,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1808331675992,119695478585,20195086432,538049685]
  | some i => match i.val with
    | 1 => ![449053936078,124010004640,18669442348,402137459]
    | 3 => ![414342916038,124010004640,18669442348,437540770]
    | 4 => ![414342916038,124010004640,18669442348,437540770]
    | 5 => ![1830156970865,119894972811,20438827208,520871218]
    | 7 => ![2009219386062,123030398015,22438558490,455152378]
    | 9 => ![1805960803177,119600404662,26054000051,509589047]
    | 10 => ![2007340562825,122994732507,22417575634,455613289]
    | 12 => ![1704552848311,120155246131,25934979432,541299406]
    | 13 => ![2011316850843,123070229782,22461983671,454637985]
    | 15 => ![2335246321013,119776742194,20336846988,525182135]
    | 16 => ![3087310754481,147261744585,44798826015,361476156]
    | 17 => ![1926259117145,121455192657,21512076324,475499449]
    | 18 => ![1873959831254,120462143097,22553648775,488325531]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,123989079744,18665330932,140361184,2767682,103142248,3829866,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 95391791, 95391791, 95391791, 61354200, 61354200, 61354200, 95391791, 61354200, 61354200, 61354200, 95391791, 58375513, 39196622, 89795764, 93088440, 141853527, 169960505],[4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4157646, 4157646, 4157646, 6576555, 6576555, 6576555, 4157646, 6576555, 6576555, 6576555, 4157646, 6920120, 10405782, 4434699, 4268319, 2734895, 2239589]⟩,
⟨67524,123989079744,18665330932,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 89369676, 93088440, 141750234, 169960505],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4272795, 4272795, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6576555, 4272795, 6920120, 10645157, 4456230, 4268319, 2737165, 2239589]⟩,
⟨67524,123989079744,18665330932,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 89369676, 93088440, 141750234, 169960505],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4272795, 4272795, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6576555, 4272795, 6920120, 10645157, 4456230, 4268319, 2737165, 2239589]⟩,
⟨52162,119874716379,20434484843,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126430364, 126430364, 105575871, 67153152, 67153152, 67153152, 126430364, 67153152, 67153152, 67153152, 128389539, 63800913, 53795003, 95053640, 95053640, 143614755, 171236088],[3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3090070, 3090070, 3739246, 5994790, 5994790, 5994790, 3090070, 5994790, 5994790, 5994790, 3035191, 6320136, 7531481, 4171947, 4171947, 2696202, 2221906]⟩,
⟨53724,123009632251,22433887102,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138769468, 138769468, 115879659, 73707037, 73707037, 73707037, 138769468, 73707037, 73707037, 73707037, 140728643, 69932615, 58211699, 97274679, 97274679, 144147609, 171600632],[2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2802651, 2802651, 3385610, 5442616, 5442616, 5442616, 2802651, 5442616, 5442616, 5442616, 2759609, 5743211, 6941204, 4078015, 4078015, 2684495, 2217501]⟩,
⟨51492,119580196080,26048748505,0,0,0,0,[124447917, 124447917, 124447917, 124447917, 124447917, 124447917, 124447917, 124447917, 134508534, 134508534, 134508534, 85556223, 85556223, 85556223, 134508534, 85556223, 85556223, 85556223, 134508534, 81018510, 53198188, 96763878, 101290236, 143542752, 171186828],[3145601, 3145601, 3145601, 3145601, 3145601, 3145601, 3145601, 3145601, 2896263, 2896263, 2896263, 4661586, 4661586, 4661586, 2896263, 4661586, 4661586, 4661586, 2896263, 4931586, 7616708, 4099618, 3908190, 2697783, 2222501]⟩,
⟨54930,122973972537,22412910369,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138639996, 138639996, 115771543, 73638268, 73638268, 73638268, 138639996, 73638268, 73638268, 73638268, 140599171, 69868276, 58165356, 97251374, 97251374, 144142018, 171596807],[2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2805496, 2805496, 3388639, 5448093, 5448093, 5448093, 2805496, 5448093, 5448093, 5448093, 2762453, 5748335, 6947168, 4079001, 4079001, 2684618, 2217547]⟩,
⟨51440,120134947419,25929739870,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 127520553, 127520553, 127520553, 84128303, 84128303, 84128303, 127520553, 84128303, 84128303, 84128303, 127520553, 80653561, 50696888, 95519064, 101158044, 143240981, 170980377],[3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3059533, 3059533, 3059533, 4746549, 4746549, 4746549, 3059533, 4746549, 4746549, 4746549, 3059533, 4953301, 8002272, 4152263, 3913781, 2704413, 2224996]⟩,
⟨59598,123049457547,22457272613,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138914010, 138914010, 116000359, 73783810, 73783810, 73783810, 138914010, 73783810, 73783810, 73783810, 140873185, 70004443, 58263437, 97300696, 97300696, 144153851, 171604902],[2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2799476, 2799476, 3382229, 5436502, 5436502, 5436502, 2799476, 5436502, 5436502, 5436502, 2756433, 5737491, 6934545, 4076915, 4076915, 2684358, 2217449]⟩,
⟨49350,119756504967,20332533123,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125801106, 125801106, 105050408, 66818923, 66818923, 66818923, 125801106, 66818923, 66818923, 66818923, 127760281, 63488214, 66253382, 94940374, 94940374, 145117801, 171812439],[3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3107697, 3107697, 3757525, 6025140, 6025140, 6025140, 3107697, 6025140, 6025140, 6025140, 3052818, 6352253, 6076496, 4176737, 4176737, 2663180, 2214941]⟩,
⟨29424,147237042579,44790624257,0,0,0,0,[202924353, 170456466, 170456466, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 222805761, 170456466, 146990193, 146990193, 146990193, 202924353, 146990193, 146990193, 146990193, 202924353, 138495077, 84803566, 112492824, 122109526, 147355796, 173795463],[1839006, 2231326, 2231326, 2231326, 1839006, 1839006, 1839006, 1839006, 1839006, 1675210, 2231326, 2622283, 2622283, 2622283, 1839006, 2622283, 2622283, 2622283, 1839006, 2808679, 4706370, 3498638, 3211103, 2616192, 2190980]⟩,
⟨50208,121434682776,21507564225,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 133052720, 133052720, 111105880, 70670600, 70670600, 70670600, 133052720, 70670600, 70670600, 70670600, 135011895, 67091777, 56165429, 96245664, 96245664, 143900736, 171431737],[2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2928246, 2928246, 3546883, 5684438, 5684438, 5684438, 2928246, 5684438, 5684438, 5684438, 2885204, 6000363, 7204570, 4121534, 4121534, 2689919, 2219542]⟩,
⟨47855,120441794531,22548977023,0,0,0,0,[129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 139194312, 139194312, 116472672, 74084232, 74084232, 74084232, 139194312, 74084232, 74084232, 74084232, 139194312, 70285512, 54875429, 97402506, 97402506, 143745103, 171325264],[3014346, 3014346, 3014346, 3014346, 3014346, 3014346, 3014346, 3014346, 2793317, 2793317, 3368999, 5412576, 5412576, 5412576, 2793317, 5412576, 5412576, 5412576, 2793317, 5715107, 7377193, 4072609, 4072609, 2693338, 2220828]⟩,
⟨47901,119675254559,20190782247,0,0,0,0,[124611290, 124611290, 124611290, 124611290, 124611290, 124611290, 124611290, 124611290, 124926390, 124926390, 104319975, 66354320, 66354320, 66354320, 124926390, 66354320, 66354320, 66354320, 126885565, 63053539, 53256666, 94782925, 94782925, 143549807, 171191655],[3141025, 3141025, 3141025, 3141025, 3141025, 3141025, 3141025, 3141025, 3132199, 3132199, 3782933, 6067330, 6067330, 6067330, 3132199, 6067330, 6067330, 6067330, 3077320, 6396898, 7608357, 4183396, 4183396, 2697628, 2222443]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_9_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_9_1_0 lg mn ≤ 108936398777841542 := by decide +kernel
theorem cert : Cert pk2_29_9_1_0 ![5000000000000,1490000000000,0,0] 108936398777841542 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_9_1_0 108936398777841542 ≤ 111216473305045593 := by decide +kernel
end pk2_29_9_1_0_v

namespace pk2_29_9_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789253276993,0,0,355211137],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,55176122826,0,214373979],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047949681],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11731567167,0,266372796],
![0,0,0,0],
![257737629861,469815126239,63750205392,1764100902],
![5713597305176,0,0,0],
![40459360559931,0,0,0],
![0,991881264933,70327380573,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1941986985913,121753818160,21687722200,471641473]
  | some i => match i.val with
    | 1 => ![449053935944,122777610785,18948302833,402137176]
    | 3 => ![414342916038,122777610785,18948302833,437540770]
    | 4 => ![414342916038,122777610785,18948302833,437540770]
    | 5 => ![1830156970865,119894982210,20438827531,570726356]
    | 7 => ![2009219386062,123030398015,22438558509,455152378]
    | 9 => ![1795085603774,119440859917,26212946258,512989647]
    | 10 => ![2007340562825,122994732507,22417575608,455613289]
    | 12 => ![1704552848311,118922852276,25934979239,541299406]
    | 13 => ![2011316850843,123070229782,22461983658,454637985]
    | 15 => ![2564341827403,120044414105,20336846743,579983202]
    | 16 => ![3581524653985,150438254241,45067956925,361476156]
    | 17 => ![2135666891492,121455192657,21512076550,475499166]
    | 18 => ![1996189439916,122782999613,22293043162,458348129]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122756886085,18944146117,140361184,2767682,103142248,3829866,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 62100784, 62100784, 62100784, 85331174, 62100784, 62100784, 62100784, 85331174, 58100425, 36900977, 88500477, 91850546, 141853527, 169960505],[4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 6494753, 6494753, 6494753, 4674977, 6494753, 6494753, 6494753, 4674977, 6955525, 11067780, 4500151, 4330870, 2734895, 2239589]⟩,
⟨67524,122756886085,18944146117,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 88074389, 91850546, 141750234, 169960505],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 6494753, 6494753, 6494753, 4817299, 6494753, 6494753, 6494753, 4817299, 6955525, 11334972, 4521681, 4330870, 2737165, 2239589]⟩,
⟨67524,122756886085,18944146117,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 88074389, 91850546, 141750234, 169960505],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 6494753, 6494753, 6494753, 4817299, 6494753, 6494753, 6494753, 4817299, 6955525, 11334972, 4521681, 4330870, 2737165, 2239589]⟩,
⟨52162,119874725776,20434485166,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 105312746, 66985804, 66985804, 66985804, 126115264, 66985804, 66985804, 66985804, 126115264, 62670765, 51499358, 93506025, 93506025, 143614755, 171236088],[3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3748399, 6009986, 6009986, 6009986, 3098897, 6009986, 6009986, 6009986, 3098897, 6436212, 7875777, 4247219, 4247219, 2696202, 2221906]⟩,
⟨53724,123009632251,22433887121,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 115616534, 73539689, 73539689, 73539689, 138454368, 73539689, 73539689, 73539689, 138454368, 68802467, 55916054, 95727063, 95727063, 144147609, 171600632],[2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 3392981, 5455943, 5455943, 5455943, 2809574, 5455943, 5455943, 5455943, 2809574, 5845018, 7236667, 4143466, 4143466, 2684495, 2217501]⟩,
⟨51492,119420677253,26207668892,0,0,0,0,[123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 85909802, 85909802, 85909802, 123698508, 85909802, 85909802, 85909802, 123698508, 80375733, 50634297, 95335094, 99919157, 143510389, 171164688],[3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 3166593, 4640548, 4640548, 4640548, 3166593, 4640548, 4640548, 4640548, 3166593, 4970106, 8012139, 4160043, 3966176, 2698494, 2222768]⟩,
⟨54930,122973972537,22412910343,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 115508418, 73470920, 73470920, 73470920, 138324896, 73470920, 73470920, 73470920, 138324896, 68738128, 55869711, 95703758, 95703758, 144142018, 171596807],[2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 3396009, 5461420, 5461420, 5461420, 2812418, 5461420, 5461420, 5461420, 2812418, 5850861, 7242631, 4144452, 4144452, 2684618, 2217547]⟩,
⟨51440,118902753759,25929739677,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 84998798, 84998798, 84998798, 117459936, 84998798, 84998798, 84998798, 117459936, 79523413, 48401243, 94223777, 99610428, 143240981, 170980377],[3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 4694754, 4694754, 4694754, 3341344, 4694754, 4694754, 4694754, 3341344, 5029091, 8391110, 4210950, 3979232, 2704413, 2224996]⟩,
⟨59598,123049457547,22457272600,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 115737234, 73616462, 73616462, 73616462, 138598910, 73616462, 73616462, 73616462, 138598910, 68874295, 55967792, 95753081, 95753081, 144153851, 171604902],[2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 3389600, 5449829, 5449829, 5449829, 2806398, 5449829, 5449829, 5449829, 2806398, 5838496, 7230008, 4142366, 4142366, 2684358, 2217449]⟩,
⟨49350,120024133396,20332532878,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 104787283, 66651575, 66651575, 66651575, 125486006, 66651575, 66651575, 66651575, 125486006, 62358066, 69608536, 93392758, 93392758, 145799544, 171502717],[3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3766678, 6040337, 6040337, 6040337, 3116523, 6040337, 6040337, 6040337, 3116523, 6468328, 5771821, 4252942, 4252942, 2648202, 2218684]⟩,
⟨29424,150413036229,45059711448,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 209615595, 202924353, 202924353, 170456466, 170456466, 202924353, 202924353, 147704889, 147704889, 147704889, 246801197, 147704889, 147704889, 147704889, 246801197, 138190155, 94698049, 117264159, 120860826, 148826479, 174801607],[1839006, 1839006, 1839006, 1839006, 1783879, 1839006, 1839006, 2231326, 2231326, 1839006, 1839006, 2610376, 2610376, 2610376, 1477520, 2610376, 2610376, 2610376, 1477520, 2815379, 4186985, 3346828, 3246081, 2591690, 2178822]⟩,
⟨50208,121434682776,21507564451,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 110842755, 70503252, 70503252, 70503252, 132737620, 70503252, 70503252, 70503252, 132737620, 65961629, 59034967, 94698049, 94698049, 144523891, 171858060],[2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 3556036, 5697766, 5697766, 5697766, 2935169, 5697766, 5697766, 5697766, 2935169, 6102990, 6844058, 4186985, 4186985, 2676228, 2214390]⟩,
⟨47855,122762274037,22288413743,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 114866753, 73062779, 73062779, 73062779, 137556483, 73062779, 73062779, 73062779, 137556483, 68356279, 55594663, 95565444, 95565444, 144108834, 171574105],[2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 3416060, 5493925, 5493925, 5493925, 2829300, 5493925, 5493925, 5493925, 2829300, 5885536, 7278031, 4150302, 4150302, 2685347, 2217821]⟩,
⟨54277,121733259769,21683142063,0,0,0,0,[133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 129133695, 133821422, 111747785, 71078911, 71078911, 71078911, 133821422, 71078911, 71078911, 71078911, 133821422, 66500205, 54257724, 94893133, 94893133, 143947539, 171463757],[2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 2911358, 3014346, 2911358, 3524554, 5651920, 5651920, 5651920, 2911358, 5651920, 5651920, 5651920, 2911358, 6054082, 7465403, 4178735, 4178735, 2688890, 2219155]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_9_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_9_8_0 lg mn ≤ 109286968465930436 := by decide +kernel
theorem cert : Cert pk2_29_9_8_0 ![5000000000000,1490000000000,0,0] 109286968465930436 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_9_8_0 109286968465930436 ≤ 111613077823564132 := by decide +kernel
end pk2_29_9_8_0_v

namespace pk2_4_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789253276993,0,0,355211137],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1157561909728,141895187520,2805088780,125641872],
![0,0,0,0],
![0,0,0,0],
![0,0,0,964046979],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5579362005,1056478432,150013638],
![0,0,0,0],
![0,452114907389,78323722630,1344195287],
![8684327578812,0,0,0],
![38573923764408,0,0,0],
![0,912043004177,57193555805,0],
![36742034733967,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2224390594105,127604005131,24841547784,407830504]
  | some i => match i.val with
    | 1 => ![449053904320,122895085809,18921645196,402136997]
    | 3 => ![414342925536,122895085809,18921645196,437540770]
    | 4 => ![414342925536,122895085809,18921645196,437540770]
    | 5 => ![1830156966974,119895261201,20438827313,518286470]
    | 7 => ![2009219386062,123030398015,22438558443,455152378]
    | 9 => ![1856958568540,120242058469,25308647290,493641896]
    | 10 => ![2007340562825,122994732507,22417575683,455613410]
    | 12 => ![1704552848311,120155341352,24288147945,541299406]
    | 13 => ![2011316850843,123070229782,22461983828,454638051]
    | 15 => ![2860270528494,119776747346,20336846855,521832132]
    | 16 => ![3935701860296,147261744585,44061698365,361476156]
    | 17 => ![1926259117145,121455192657,21512076396,480967508]
    | 18 => ![2860270528494,125369999946,23832278659,424932527]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122874342026,18917492811,140361184,2767682,103142248,3829866,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 129133695, 134062139, 111948796, 71206714, 71206714, 71206714, 129133695, 71206714, 71206714, 71206714, 140581014, 69859219, 59095763, 111504922, 112296188, 147760845, 175818840],[4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 3014346, 2906070, 3517562, 5641742, 5641742, 5641742, 3014346, 5641742, 5641742, 5641742, 2762852, 5749057, 6837045, 3533002, 3505478, 2609444, 2166531]⟩,
⟨67524,122874342026,18917492811,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948796, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 111155610, 112296188, 147657552, 175818840],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 2906070, 2906070, 3517562, 5641742, 5641742, 5641742, 2906070, 5641742, 5641742, 5641742, 2762852, 5749057, 6937613, 3545153, 3505478, 2611164, 2166531]⟩,
⟨67524,122874342026,18917492811,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948797, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 111155610, 112296188, 147657552, 175818840],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 2906070, 2906070, 3517562, 5641742, 5641742, 5641742, 2906070, 5641742, 5641742, 5641742, 2762852, 5749057, 6937613, 3545153, 3505478, 2611164, 2166531]⟩,
⟨52162,119875004722,20434484948,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 143423731, 143423731, 119766208, 76179100, 76179100, 76179100, 143423731, 76179100, 76179100, 76179100, 149942606, 74511299, 73694145, 113981274, 113981274, 149522073, 176935477],[3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 2700398, 2700398, 3276743, 5260532, 5260532, 5260532, 2700398, 5260532, 5260532, 5260532, 2573095, 5378564, 5443642, 3446861, 3446861, 2580101, 2153038]⟩,
⟨53724,123009632251,22433887055,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 155762835, 155762835, 130069996, 82732985, 82732985, 82732985, 155762835, 82732985, 82732985, 82732985, 162281710, 80643000, 78110841, 116202313, 116202313, 150054927, 177458967],[2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2476127, 2476127, 2993776, 4829572, 4829572, 4829572, 2476127, 4829572, 4829572, 4829572, 2367521, 4953929, 5126847, 3376572, 3376572, 2571223, 2146713]⟩,
⟨51492,120221745655,25303516822,0,0,0,0,[127962154, 127962154, 127962154, 127962154, 127962154, 127962154, 127962154, 127962154, 173472377, 173472377, 144858377, 90910514, 90910514, 90910514, 173472377, 90910514, 90910514, 90910514, 179991252, 89443448, 74355226, 116427442, 116427442, 149601829, 177148987],[3047163, 3047163, 3047163, 3047163, 3047163, 3047163, 3047163, 3047163, 2194884, 2194884, 2668880, 4378371, 4378371, 4378371, 2194884, 4378371, 4378371, 4378371, 2116114, 4452502, 5390994, 3370266, 3370266, 2578772, 2150458]⟩,
⟨54930,122973972537,22412910418,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 155633363, 155633363, 129961880, 82664216, 82664216, 82664216, 155633363, 82664216, 82664216, 82664216, 162152238, 80578662, 78064498, 116179008, 116179008, 150049336, 177455142],[2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2478285, 2478285, 2996151, 4833664, 4833664, 4833664, 2478285, 4833664, 4833664, 4833664, 2369678, 4957757, 5130054, 3377225, 3377225, 2571316, 2146759]⟩,
⟨51440,120135042624,24283175901,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 167175507, 167175507, 139600166, 86314328, 86314328, 86314328, 167175507, 86314328, 86314328, 86314328, 173694382, 86314328, 70596030, 116196957, 116261593, 149148299, 176838712],[3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 2285988, 2285988, 2784401, 4616478, 4616478, 4616478, 2285988, 4616478, 4616478, 4616478, 2192201, 4616478, 5690377, 3376722, 3374912, 2586328, 2154207]⟩,
⟨59598,123049457547,22457272770,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 155907377, 155907377, 130190696, 82809758, 82809758, 82809758, 155907377, 82809758, 82809758, 82809758, 162426252, 80714828, 78162579, 116228331, 116228331, 150061169, 177463237],[2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2473719, 2473719, 2991124, 4825004, 4825004, 4825004, 2473719, 4825004, 4825004, 4825004, 2365112, 4949655, 5123267, 3375843, 3375843, 2571119, 2146661]⟩,
⟨49350,119756510119,20332532990,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 142794473, 142794473, 119240745, 75844872, 75844872, 75844872, 142794473, 75844872, 75844872, 75844872, 149313348, 74198600, 99102608, 113868008, 113868008, 152587487, 177390660],[3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 2714223, 2714223, 3291462, 5283663, 5283663, 5283663, 2714223, 5283663, 5283663, 5283663, 2583578, 5403468, 4000709, 3450801, 3450801, 2529030, 2147538]⟩,
⟨29424,147237042579,44053616349,0,0,0,0,[202924353, 170456466, 170456466, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 153600292, 153600292, 153600292, 170456466, 153600292, 153600292, 153600292, 202924353, 146945235, 125628862, 138649998, 140218456, 155787758, 181380994],[1839006, 2231326, 2231326, 1839006, 2231326, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2512156, 2512156, 2512156, 2231326, 2512156, 2512156, 2512156, 1839006, 2623032, 3112522, 2805276, 2770817, 2475712, 2099321]⟩,
⟨50208,121434682776,21507564297,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 150046087, 150046087, 125296217, 79696549, 79696549, 79696549, 150046087, 79696549, 79696549, 79696549, 156564962, 77802163, 76064571, 115173298, 115173298, 149808054, 177290072],[2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2571371, 2571371, 3121839, 5017109, 5017109, 5017109, 2571371, 5017109, 5017109, 5017109, 2462764, 5148209, 5268458, 3405396, 3405396, 2575336, 2148753]⟩,
⟨47855,125348854127,23827399200,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 164362620, 164362620, 137251260, 87300740, 87300740, 87300740, 164362620, 87300740, 87300740, 87300740, 170881495, 84916513, 99102608, 117750274, 117750274, 152587487, 179191578],[2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2623032, 2332852, 2332852, 2836006, 4560774, 4560774, 4560774, 2332852, 4560774, 4560774, 4560774, 2226190, 4699650, 4000709, 3333212, 3333212, 2529030, 2125777]⟩,
⟨67749,127582496411,24836384581,0,0,0,0,[153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 170590193, 170590193, 142451604, 90608500, 90608500, 90608500, 170590193, 90608500, 90608500, 90608500, 177109068, 88011197, 83418191, 118871238, 118871238, 150695234, 175818840],[2517464, 2517464, 2517464, 2517464, 2517464, 2517464, 2517464, 2517464, 2229710, 2229710, 2721756, 4393631, 4393631, 4393631, 2229710, 4393631, 4393631, 4393631, 2150941, 4524874, 4788802, 3301812, 3301812, 2560556, 2166531]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_4_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_4_0_0_0 lg mn ≤ 120989016352554512 := by decide +kernel
theorem cert : Cert pk2_4_0_0_0 ![5000000000000,1490000000000,0,0] 120989016352554512 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_4_0_0_0 120989016352554512 ≤ 123465947995097786 := by decide +kernel
end pk2_4_0_0_0_v

namespace pk2_4_4_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506344408020,0,0,419409365],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1309605520108,153498032033,1756149087,163037668],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1190707957],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5462820474,1079459629,0],
![0,0,0,0],
![0,451030147806,80223891434,1214669999],
![8815192837406,0,0,0],
![38573923764408,0,0,0],
![0,913127763761,55293387001,0],
![36742034733967,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1741925680922,118057625910,24701997652,435843198]
  | some i => match i.val with
    | 1 => ![449053910274,118360858853,19947603826,402137071]
    | 3 => ![414342921406,118360883330,19947603826,437540770]
    | 4 => ![414342921406,118360883330,19947603826,437540770]
    | 5 => ![1414627056834,111408782825,19947603826,544087888]
    | 7 => ![1542476677475,112774562578,20647940267,496167847]
    | 9 => ![1388452939062,109567554305,22470998018,554435871]
    | 10 => ![1541724209545,112758702804,20637866155,496449664]
    | 12 => ![1327767164111,109182289614,22013998487,582682749]
    | 13 => ![1562591859218,113198645130,20917204726,488628245]
    | 15 => ![1950145494096,111408782825,19947603826,520451418]
    | 16 => ![4342595697671,142840768437,50253819346,361476156]
    | 17 => ![2216247519340,111408782825,19947603826,520451418]
    | 18 => ![1950145494096,118992977421,23779460858,425704764]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,118340851628,19943284780,140361184,2767682,103142248,3829866,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 133920351, 133920351, 111830396, 68306938, 68306938, 68306938, 133920351, 68306938, 68306938, 68306938, 140581029, 68306938, 55867881, 111504922, 114406646, 147760845, 175818840],[5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 5071261, 2909185, 2909185, 3521680, 5890016, 5890016, 5890016, 2909185, 5890016, 5890016, 5890016, 2762852, 5890016, 7242867, 3533002, 3432065, 2609444, 2166531]⟩,
⟨67524,118340876102,19943284780,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 133920351, 133920351, 111830396, 67260140, 67260140, 67260140, 133920351, 67260140, 67260140, 67260140, 140581029, 67260140, 55011711, 111155610, 114406646, 147657552, 175818840],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 2909185, 2909185, 3521680, 5985074, 5985074, 5985074, 2909185, 5985074, 5985074, 5985074, 2762852, 5985074, 7357731, 3545153, 3432065, 2611164, 2166531]⟩,
⟨67524,118340876102,19943284780,129511539,3006045,95169554,4167044,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 115173298, 133920351, 111830396, 67260140, 67260140, 67260140, 133920351, 67260140, 67260140, 67260140, 140581029, 67260140, 55011711, 111155610, 114406646, 147657552, 175818840],[5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 5269675, 3405396, 2909185, 3521680, 5985074, 5985074, 5985074, 2909185, 5985074, 5985074, 5985074, 2762852, 5985074, 7357731, 3545153, 3432065, 2611164, 2166531]⟩,
⟨52162,111389904925,19943341258,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 133920351, 133920351, 111830396, 71131396, 71131396, 71131396, 133920351, 71131396, 71131396, 71131396, 140581029, 69859219, 67195071, 114406646, 114406646, 149127419, 175818840],[3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 3358557, 2909185, 2909185, 3521680, 5647740, 5647740, 5647740, 2909185, 5647740, 5647740, 5647740, 2762852, 5749057, 5990983, 3432065, 3432065, 2586676, 2166531]⟩,
⟨53724,112755462815,20643559755,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 138241693, 138241693, 115438940, 73426666, 73426666, 73426666, 138241693, 73426666, 73426666, 73426666, 144902371, 72006634, 70348574, 115184487, 115184487, 149507874, 176596682],[3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 3062753, 2814246, 2814246, 3397955, 5464945, 5464945, 5464945, 2814246, 5464945, 5464945, 5464945, 2667913, 5578036, 5710084, 3405083, 3405083, 2580337, 2157132]⟩,
⟨51492,109548975502,22466328510,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 149490657, 149490657, 124832404, 79401525, 79401525, 79401525, 149490657, 79401525, 79401525, 79401525, 156151334, 77596610, 66549468, 115862941, 115907449, 149049530, 176771140],[3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 3422434, 2580624, 2580624, 3134831, 5037526, 5037526, 5037526, 2580624, 5037526, 5037526, 5037526, 2469655, 5162434, 6049609, 3386078, 3384832, 2587974, 2155024]⟩,
⟨54930,112739605617,20633489994,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 138179533, 138179533, 115387033, 73393650, 73393650, 73393650, 138179533, 73393650, 73393650, 73393650, 144840211, 71975745, 70330012, 115173298, 115173298, 149505635, 176585493],[3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 3064494, 2815612, 2815612, 3399409, 5467574, 5467574, 5467574, 2815612, 5467574, 5467574, 5467574, 2669279, 5580496, 5711563, 3405396, 3405396, 2580375, 2157267]⟩,
⟨51440,109163773395,22009395866,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 146670795, 146670795, 122477674, 77903763, 77903763, 77903763, 146670795, 77903763, 77903763, 77903763, 153331472, 76195329, 65052611, 115173298, 115173298, 148868940, 176647593],[3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 3596797, 2629061, 2629061, 3200791, 5141178, 5141178, 5141178, 2629061, 5141178, 5141178, 5141178, 2516635, 5259409, 6191576, 3405396, 3405396, 2590982, 2156517]⟩,
⟨59598,113179476477,20912744609,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 139903159, 139903159, 116826349, 74309150, 74309150, 74309150, 139903159, 74309150, 74309150, 74309150, 146563837, 72832271, 70844726, 115483551, 115483551, 149567733, 176895745],[3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 3016213, 2777744, 2777744, 3359092, 5394663, 5394663, 5394663, 2777744, 5394663, 5394663, 5394663, 2631411, 5512282, 5670571, 3396706, 3396706, 2579340, 2153518]⟩,
⟨49350,111389904925,19943353191,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 133920351, 133920351, 111830396, 71131396, 71131396, 71131396, 133920351, 71131396, 71131396, 71131396, 140581029, 69859219, 80404006, 114406646, 114406646, 150721016, 175818840],[3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 2909185, 2909185, 3521680, 5647740, 5647740, 5647740, 2909185, 5647740, 5647740, 5647740, 2762852, 5749057, 4968150, 3432065, 3432065, 2560126, 2166531]⟩,
⟨29424,142816784593,50244731455,0,0,0,0,[170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 250671240, 250671240, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 162786048, 139415437, 145591787, 148066808, 157840474, 182785328],[2231326, 1839006, 1839006, 2231326, 1839006, 1839006, 2231326, 1839006, 1839006, 1445636, 1445636, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 1839006, 2359118, 2788459, 2652767, 2604346, 2441513, 2082352]⟩,
⟨50208,111389904925,19943345867,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 133920351, 133920351, 111830396, 71131396, 71131396, 71131396, 133920351, 71131396, 71131396, 71131396, 140581029, 69859219, 86967597, 114406646, 114406646, 151512883, 175818840],[3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 3212652, 2909185, 2909185, 3521680, 5647740, 5647740, 5647740, 2909185, 5647740, 5647740, 5647740, 2762852, 5749057, 4577607, 3432065, 3432065, 2546933, 2166531]⟩,
⟨47855,118972867513,23774589980,0,0,0,0,[146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 157564371, 157564371, 131574371, 83689859, 83689859, 83689859, 157564371, 83689859, 83689859, 83689859, 164225048, 81608701, 80404006, 118662569, 118662569, 150721016, 177914661],[2627799, 2627799, 2627799, 2627799, 2627799, 2627799, 2627799, 2627799, 2446113, 2446113, 2960725, 4772637, 4772637, 4772637, 2446113, 4772637, 4772637, 4772637, 2335144, 4896469, 4968150, 3307657, 3307657, 2560126, 2141206]⟩,
⟨67749,118037667944,24696857119,0,0,0,0,[143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 163256773, 163256773, 136327821, 86713364, 86713364, 86713364, 163256773, 86713364, 86713364, 86713364, 169917451, 84437441, 75268121, 119420095, 119687202, 150101395, 177490757],[2690381, 2690381, 2690381, 2690381, 2690381, 2690381, 2690381, 2690381, 2351276, 2351276, 2856293, 4592735, 4592735, 4592735, 2351276, 4592735, 4592735, 4592735, 2240306, 4728155, 5323576, 3286438, 3278956, 2570449, 2146328]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_4_4_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_4_4_0_0 lg mn ≤ 115775038252430390 := by decide +kernel
theorem cert : Cert pk2_4_4_0_0 ![5000000000000,1490000000000,0,0] 115775038252430390 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_4_4_0_0 115775038252430390 ≤ 118251969894973664 := by decide +kernel
end pk2_4_4_0_0_v

namespace pk2_5_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789253276993,0,0,355211137],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1157561909728,141895187520,2805088780,130139725],
![0,0,0,0],
![0,0,0,0],
![0,0,0,965017683],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5579362005,1056478432,150013638],
![0,0,0,0],
![0,452114907389,78323722630,1344195287],
![8684327578812,0,0,0],
![38573923764408,0,0,0],
![0,912043004177,57193555805,0],
![36742034733967,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2067928243062,124145148732,23094208434,440753754]
  | some i => match i.val with
    | 1 => ![449053904320,122895085809,18921645196,402136997]
    | 3 => ![414342925536,122895085809,18921645196,437540770]
    | 4 => ![414342925536,122895085809,18921645196,437540770]
    | 5 => ![1830156970865,119894972811,20438827313,512817913]
    | 7 => ![2009219386062,123030398015,22438558443,455152378]
    | 9 => ![1837390403821,119988695498,25594643302,499760805]
    | 10 => ![2007340444218,122994732507,22417575683,455613289]
    | 12 => ![1704552848311,120155341352,24819875019,541299406]
    | 13 => ![2011316850843,123070229782,22461983828,454637985]
    | 15 => ![2681700241933,119776747346,20336846855,516363575]
    | 16 => ![3715025457894,147261744585,42031097260,361476156]
    | 17 => ![2368291241606,121455192657,21512076396,475498951]
    | 18 => ![1996189439916,122782999613,22293043248,458348129]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122874342026,18917492811,140361184,2767682,103142248,3829866,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 134062139, 134062139, 111948797, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 59095763, 111504922, 112296188, 147760845, 175818840],[4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 4674977, 2906070, 2906070, 3517562, 5641742, 5641742, 5641742, 2906070, 5641742, 5641742, 5641742, 2762852, 5749057, 6837045, 3533002, 3505478, 2609444, 2166531]⟩,
⟨67524,122874342026,18917492811,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948797, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 111155610, 112296188, 147657552, 175818840],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 2906070, 2906070, 3517562, 5641742, 5641742, 5641742, 2906070, 5641742, 5641742, 5641742, 2762852, 5749057, 6937613, 3545153, 3505478, 2611164, 2166531]⟩,
⟨67524,122874342026,18917492811,129511539,3006045,95169554,4167044,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948796, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 111155610, 112296188, 147657552, 175818840],[4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 4817299, 2906070, 2906070, 3517562, 5641742, 5641742, 5641742, 2906070, 5641742, 5641742, 5641742, 2762852, 5749057, 6937613, 3545153, 3505478, 2611164, 2166531]⟩,
⟨52162,119874716379,20434484948,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 143423731, 143423731, 119766208, 76179100, 76179100, 76179100, 143423731, 76179100, 76179100, 76179100, 149942606, 74511299, 73694145, 113981274, 113981274, 149522073, 177094423],[3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 3098897, 2700398, 2700398, 3276743, 5260532, 5260532, 5260532, 2700398, 5260532, 5260532, 5260532, 2573095, 5378564, 5443642, 3446861, 3446861, 2580101, 2151117]⟩,
⟨53724,123009632251,22433887055,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 155762835, 155762835, 130069996, 82732985, 82732985, 82732985, 155762835, 82732985, 82732985, 82732985, 162281710, 80643000, 78110841, 116202313, 116202313, 150054927, 177458967],[2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2809574, 2476127, 2476127, 2993776, 4829572, 4829572, 4829572, 2476127, 4829572, 4829572, 4829572, 2367521, 4953929, 5126847, 3376572, 3376572, 2571223, 2146713]⟩,
⟨51492,119968423841,25589466375,0,0,0,0,[126613722, 126613722, 126613722, 126613722, 126613722, 126613722, 126613722, 126613722, 175237082, 175237082, 146331996, 90320387, 90320387, 90320387, 175237082, 90320387, 90320387, 90320387, 170456466, 90320387, 73872564, 115944772, 115944772, 149543598, 177109149],[3084934, 3084934, 3084934, 3084934, 3084934, 3084934, 3084934, 3084934, 2173560, 2173560, 2636505, 4408190, 4408190, 4408190, 2173560, 4408190, 4408190, 4408190, 2231326, 4408190, 5429433, 3383786, 3383786, 2579742, 2150940]⟩,
⟨54930,122973972537,22412910418,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 155633363, 155633363, 129961880, 82664216, 82664216, 82664216, 155633363, 82664216, 82664216, 82664216, 162152238, 80578662, 78064498, 116179008, 116179008, 150049336, 175818840],[2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2812418, 2478285, 2478285, 2996151, 4833664, 4833664, 4833664, 2478285, 4833664, 4833664, 4833664, 2369678, 4957757, 5130054, 3377225, 3377225, 2571316, 2166531]⟩,
⟨51440,120135042624,24814816600,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 170456466, 170456466, 142339935, 86314328, 86314328, 86314328, 170456466, 86314328, 86314328, 86314328, 176975341, 86314328, 70596030, 116196957, 116261593, 149148299, 176838712],[3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 3341344, 2231326, 2231326, 2724209, 4616478, 4616478, 4616478, 2231326, 4616478, 4616478, 4616478, 2152556, 4616478, 5690377, 3376722, 3374912, 2586328, 2154207]⟩,
⟨59598,123049457547,22457272770,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 155907377, 155907377, 130190696, 82809758, 82809758, 82809758, 155907377, 82809758, 82809758, 82809758, 162426252, 80714828, 78162579, 116228331, 116228331, 150061169, 177463237],[2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2806398, 2473719, 2473719, 2991124, 4825004, 4825004, 4825004, 2473719, 4825004, 4825004, 4825004, 2365112, 4949655, 5123267, 3375843, 3375843, 2571119, 2146661]⟩,
⟨49350,119756510119,20332532990,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 142794473, 142794473, 119240745, 75844872, 75844872, 75844872, 142794473, 75844872, 75844872, 75844872, 149313348, 74198600, 94698049, 113868008, 113868008, 152056097, 177390660],[3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 3116523, 2714223, 2714223, 3291462, 5283663, 5283663, 5283663, 2714223, 5283663, 5283663, 5283663, 2583578, 5403468, 4186985, 3450801, 3450801, 2537883, 2147538]⟩,
⟨29424,147237042579,42023345103,0,0,0,0,[170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 202924353, 202924353, 250671240, 170456466, 170456466, 146945235, 146945235, 146945235, 250671240, 146945235, 146945235, 146945235, 202924353, 140718878, 120185727, 136429233, 137963131, 155131069, 180931730],[2231326, 1839006, 2231326, 2231326, 2231326, 1839006, 1839006, 1839006, 1445636, 2231326, 2231326, 2623032, 2623032, 2623032, 1445636, 2623032, 2623032, 2623032, 1839006, 2759823, 3264991, 2854065, 2820366, 2486653, 2104750]⟩,
⟨50208,121434682776,21507564297,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 146945235, 150046087, 125296217, 79696549, 79696549, 79696549, 150046087, 79696549, 79696549, 79696549, 156564962, 77802163, 86967597, 115173298, 115173298, 151123454, 178189983],[2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2935169, 2623032, 2571371, 3121839, 5017109, 5017109, 5017109, 2571371, 5017109, 5017109, 5017109, 2462764, 5148209, 4577607, 3405396, 3405396, 2553421, 2137879]⟩,
⟨47855,122762274037,22288413829,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 154864950, 154864950, 129320216, 82256076, 82256076, 82256076, 154864950, 82256076, 82256076, 82256076, 161383824, 80196812, 77789449, 116040694, 116040694, 150016152, 177432440],[2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2829300, 2491087, 2491087, 3010249, 4857949, 4857949, 4857949, 2491087, 4857949, 4857949, 4857949, 2382480, 4982488, 5149089, 3381099, 3381099, 2571869, 2147033]⟩,
⟨60285,124124201883,23089368272,0,0,0,0,[142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 159808445, 159808445, 133448289, 84881801, 84881801, 84881801, 159808445, 84881801, 84881801, 84881801, 166327320, 82653396, 79558939, 116930523, 116930523, 150229633, 177578489],[2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 2720693, 2408726, 2408726, 2919556, 4701715, 4701715, 4701715, 2408726, 4701715, 4701715, 4701715, 2300119, 4834308, 5026632, 3356174, 3356174, 2568313, 2145268]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_5_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_5_0_0_0 lg mn ≤ 117764054904063522 := by decide +kernel
theorem cert : Cert pk2_5_0_0_0 ![5000000000000,1490000000000,0,0] 117764054904063522 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_5_0_0_0 117764054904063522 ≤ 120157425268803568 := by decide +kernel
end pk2_5_0_0_0_v
end
end Band78A1.Early80

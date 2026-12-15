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
theorem pk2_29_1_1_0_seedLimit_eq : pk2_29_1_1_0.seedLimit = (2703708842428895867 / 2328314625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_1_1_0.cutWeight 0) pk2_29_1_1_0.history pk2_29_1_1_0_seedTab pk2_29_1_1_0_seedRun]; decide +kernel
private def pk2_29_1_1_0_pointTab (i : ℕ) : Mass := ML597.getD i (fun _ => 0)
private theorem pk2_29_1_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_1_1_0.cutWeight 2) i k = pk2_29_1_1_0_pointTab i k := running_eq_table_fast 25 (pk2_29_1_1_0.cutWeight 2) pk2_29_1_1_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_1_1_0_pointLimit_eq : pk2_29_1_1_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_1_1_0.cutWeight 2) (fun _ => pk2_29_1_1_0.initialMass) pk2_29_1_1_0_pointTab pk2_29_1_1_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_1_1_0

section Prof_pk2_29_21_0_0
def pk2_29_21_0_0 : Profile := ⟨HS312, ML658, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_29_21_0_0_seedTab (i : ℕ) : Mass := ML659.getD i (fun _ => 0)
private theorem pk2_29_21_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_21_0_0.cutWeight 0) i k = pk2_29_21_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_21_0_0.cutWeight 0) pk2_29_21_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_21_0_0_seedLimit_eq : pk2_29_21_0_0.seedLimit = (2545296377380388162 / 2328314625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_21_0_0.cutWeight 0) pk2_29_21_0_0.history pk2_29_21_0_0_seedTab pk2_29_21_0_0_seedRun]; decide +kernel
private def pk2_29_21_0_0_pointTab (i : ℕ) : Mass := ML660.getD i (fun _ => 0)
private theorem pk2_29_21_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_21_0_0.cutWeight 2) i k = pk2_29_21_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_21_0_0.cutWeight 2) pk2_29_21_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_21_0_0_pointLimit_eq : pk2_29_21_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_21_0_0.cutWeight 2) (fun _ => pk2_29_21_0_0.initialMass) pk2_29_21_0_0_pointTab pk2_29_21_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_21_0_0

section Prof_pk2_29_21_5_0
def pk2_29_21_5_0 : Profile := ⟨HS313, ML661, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_29_21_5_0_seedTab (i : ℕ) : Mass := ML611.getD i (fun _ => 0)
private theorem pk2_29_21_5_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_21_5_0.cutWeight 0) i k = pk2_29_21_5_0_seedTab i k := running_eq_table_fast 25 (pk2_29_21_5_0.cutWeight 0) pk2_29_21_5_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_21_5_0_seedLimit_eq : pk2_29_21_5_0.seedLimit = (467513952563439844 / 465662925 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_21_5_0.cutWeight 0) pk2_29_21_5_0.history pk2_29_21_5_0_seedTab pk2_29_21_5_0_seedRun]; decide +kernel
private def pk2_29_21_5_0_pointTab (i : ℕ) : Mass := ML612.getD i (fun _ => 0)
private theorem pk2_29_21_5_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_21_5_0.cutWeight 2) i k = pk2_29_21_5_0_pointTab i k := running_eq_table_fast 25 (pk2_29_21_5_0.cutWeight 2) pk2_29_21_5_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_21_5_0_pointLimit_eq : pk2_29_21_5_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_21_5_0.cutWeight 2) (fun _ => pk2_29_21_5_0.initialMass) pk2_29_21_5_0_pointTab pk2_29_21_5_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_21_5_0

section Prof_pk2_29_24_0_0
def pk2_29_24_0_0 : Profile := ⟨HS314, ML662, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_29_24_0_0_seedTab (i : ℕ) : Mass := ML614.getD i (fun _ => 0)
private theorem pk2_29_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_0_0.cutWeight 0) i k = pk2_29_24_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_24_0_0.cutWeight 0) pk2_29_24_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_24_0_0_seedLimit_eq : pk2_29_24_0_0.seedLimit = (56382057204464620207 / 48894607125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_0_0.cutWeight 0) pk2_29_24_0_0.history pk2_29_24_0_0_seedTab pk2_29_24_0_0_seedRun]; decide +kernel
private def pk2_29_24_0_0_pointTab (i : ℕ) : Mass := ML615.getD i (fun _ => 0)
private theorem pk2_29_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_0_0.cutWeight 2) i k = pk2_29_24_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_24_0_0.cutWeight 2) pk2_29_24_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_24_0_0_pointLimit_eq : pk2_29_24_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_0_0.cutWeight 2) (fun _ => pk2_29_24_0_0.initialMass) pk2_29_24_0_0_pointTab pk2_29_24_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_24_0_0

section Prof_pk2_29_24_16_0
def pk2_29_24_16_0 : Profile := ⟨HS315, ML663, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_29_24_16_0_seedTab (i : ℕ) : Mass := ML664.getD i (fun _ => 0)
private theorem pk2_29_24_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_16_0.cutWeight 0) i k = pk2_29_24_16_0_seedTab i k := running_eq_table_fast 25 (pk2_29_24_16_0.cutWeight 0) pk2_29_24_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_24_16_0_seedLimit_eq : pk2_29_24_16_0.seedLimit = (56382057204464620207 / 48894607125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_16_0.cutWeight 0) pk2_29_24_16_0.history pk2_29_24_16_0_seedTab pk2_29_24_16_0_seedRun]; decide +kernel
private def pk2_29_24_16_0_pointTab (i : ℕ) : Mass := ML665.getD i (fun _ => 0)
private theorem pk2_29_24_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_16_0.cutWeight 2) i k = pk2_29_24_16_0_pointTab i k := running_eq_table_fast 25 (pk2_29_24_16_0.cutWeight 2) pk2_29_24_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_24_16_0_pointLimit_eq : pk2_29_24_16_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_16_0.cutWeight 2) (fun _ => pk2_29_24_16_0.initialMass) pk2_29_24_16_0_pointTab pk2_29_24_16_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_24_16_0

section Prof_pk2_29_24_24_0
def pk2_29_24_24_0 : Profile := ⟨HS316, ML666, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_29_24_24_0_seedTab (i : ℕ) : Mass := ML617.getD i (fun _ => 0)
private theorem pk2_29_24_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_24_0.cutWeight 0) i k = pk2_29_24_24_0_seedTab i k := running_eq_table_fast 25 (pk2_29_24_24_0.cutWeight 0) pk2_29_24_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_24_24_0_seedLimit_eq : pk2_29_24_24_0.seedLimit = (7879222703029488851 / 6984943875 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_24_0.cutWeight 0) pk2_29_24_24_0.history pk2_29_24_24_0_seedTab pk2_29_24_24_0_seedRun]; decide +kernel
private def pk2_29_24_24_0_pointTab (i : ℕ) : Mass := ML618.getD i (fun _ => 0)
private theorem pk2_29_24_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_24_0.cutWeight 2) i k = pk2_29_24_24_0_pointTab i k := running_eq_table_fast 25 (pk2_29_24_24_0.cutWeight 2) pk2_29_24_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_24_24_0_pointLimit_eq : pk2_29_24_24_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_24_0.cutWeight 2) (fun _ => pk2_29_24_24_0.initialMass) pk2_29_24_24_0_pointTab pk2_29_24_24_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_24_24_0

section Prof_pk2_29_24_8_0
def pk2_29_24_8_0 : Profile := ⟨HS317, ML667, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_29_24_8_0_seedTab (i : ℕ) : Mass := ML620.getD i (fun _ => 0)
private theorem pk2_29_24_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_8_0.cutWeight 0) i k = pk2_29_24_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_24_8_0.cutWeight 0) pk2_29_24_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_24_8_0_seedLimit_eq : pk2_29_24_8_0.seedLimit = (23638104741584766553 / 20954831625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_8_0.cutWeight 0) pk2_29_24_8_0.history pk2_29_24_8_0_seedTab pk2_29_24_8_0_seedRun]; decide +kernel
private def pk2_29_24_8_0_pointTab (i : ℕ) : Mass := ML621.getD i (fun _ => 0)
private theorem pk2_29_24_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_24_8_0.cutWeight 2) i k = pk2_29_24_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_24_8_0.cutWeight 2) pk2_29_24_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_24_8_0_pointLimit_eq : pk2_29_24_8_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_24_8_0.cutWeight 2) (fun _ => pk2_29_24_8_0.initialMass) pk2_29_24_8_0_pointTab pk2_29_24_8_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_24_8_0

section Prof_pk2_29_25_0_0
def pk2_29_25_0_0 : Profile := ⟨HS318, ML668, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_29_25_0_0_seedTab (i : ℕ) : Mass := ML614.getD i (fun _ => 0)
private theorem pk2_29_25_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_0_0.cutWeight 0) i k = pk2_29_25_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_25_0_0.cutWeight 0) pk2_29_25_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_25_0_0_seedLimit_eq : pk2_29_25_0_0.seedLimit = (55957722618432308707 / 48894607125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_0_0.cutWeight 0) pk2_29_25_0_0.history pk2_29_25_0_0_seedTab pk2_29_25_0_0_seedRun]; decide +kernel
private def pk2_29_25_0_0_pointTab (i : ℕ) : Mass := ML615.getD i (fun _ => 0)
private theorem pk2_29_25_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_0_0.cutWeight 2) i k = pk2_29_25_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_25_0_0.cutWeight 2) pk2_29_25_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_25_0_0_pointLimit_eq : pk2_29_25_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_0_0.cutWeight 2) (fun _ => pk2_29_25_0_0.initialMass) pk2_29_25_0_0_pointTab pk2_29_25_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_25_0_0

section Prof_pk2_29_25_16_0
def pk2_29_25_16_0 : Profile := ⟨HS319, ML669, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_29_25_16_0_seedTab (i : ℕ) : Mass := ML664.getD i (fun _ => 0)
private theorem pk2_29_25_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_16_0.cutWeight 0) i k = pk2_29_25_16_0_seedTab i k := running_eq_table_fast 25 (pk2_29_25_16_0.cutWeight 0) pk2_29_25_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_25_16_0_seedLimit_eq : pk2_29_25_16_0.seedLimit = (55957722618432308707 / 48894607125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_16_0.cutWeight 0) pk2_29_25_16_0.history pk2_29_25_16_0_seedTab pk2_29_25_16_0_seedRun]; decide +kernel
private def pk2_29_25_16_0_pointTab (i : ℕ) : Mass := ML665.getD i (fun _ => 0)
private theorem pk2_29_25_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_16_0.cutWeight 2) i k = pk2_29_25_16_0_pointTab i k := running_eq_table_fast 25 (pk2_29_25_16_0.cutWeight 2) pk2_29_25_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_25_16_0_pointLimit_eq : pk2_29_25_16_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_16_0.cutWeight 2) (fun _ => pk2_29_25_16_0.initialMass) pk2_29_25_16_0_pointTab pk2_29_25_16_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_25_16_0

section Prof_pk2_29_25_1_0
def pk2_29_25_1_0 : Profile := ⟨HS320, ML670, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_29_25_1_0_seedTab (i : ℕ) : Mass := ML614.getD i (fun _ => 0)
private theorem pk2_29_25_1_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_1_0.cutWeight 0) i k = pk2_29_25_1_0_seedTab i k := running_eq_table_fast 25 (pk2_29_25_1_0.cutWeight 0) pk2_29_25_1_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_25_1_0_seedLimit_eq : pk2_29_25_1_0.seedLimit = (55667299213344947707 / 48894607125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_1_0.cutWeight 0) pk2_29_25_1_0.history pk2_29_25_1_0_seedTab pk2_29_25_1_0_seedRun]; decide +kernel
private def pk2_29_25_1_0_pointTab (i : ℕ) : Mass := ML615.getD i (fun _ => 0)
private theorem pk2_29_25_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_1_0.cutWeight 2) i k = pk2_29_25_1_0_pointTab i k := running_eq_table_fast 25 (pk2_29_25_1_0.cutWeight 2) pk2_29_25_1_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_25_1_0_pointLimit_eq : pk2_29_25_1_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_1_0.cutWeight 2) (fun _ => pk2_29_25_1_0.initialMass) pk2_29_25_1_0_pointTab pk2_29_25_1_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_25_1_0

section Prof_pk2_29_25_24_0
def pk2_29_25_24_0 : Profile := ⟨HS321, ML671, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_29_25_24_0_seedTab (i : ℕ) : Mass := ML617.getD i (fun _ => 0)
private theorem pk2_29_25_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_24_0.cutWeight 0) i k = pk2_29_25_24_0_seedTab i k := running_eq_table_fast 25 (pk2_29_25_24_0.cutWeight 0) pk2_29_25_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_25_24_0_seedLimit_eq : pk2_29_25_24_0.seedLimit = (7818603476453444351 / 6984943875 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_24_0.cutWeight 0) pk2_29_25_24_0.history pk2_29_25_24_0_seedTab pk2_29_25_24_0_seedRun]; decide +kernel
private def pk2_29_25_24_0_pointTab (i : ℕ) : Mass := ML618.getD i (fun _ => 0)
private theorem pk2_29_25_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_24_0.cutWeight 2) i k = pk2_29_25_24_0_pointTab i k := running_eq_table_fast 25 (pk2_29_25_24_0.cutWeight 2) pk2_29_25_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_25_24_0_pointLimit_eq : pk2_29_25_24_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_24_0.cutWeight 2) (fun _ => pk2_29_25_24_0.initialMass) pk2_29_25_24_0_pointTab pk2_29_25_24_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_25_24_0

section Prof_pk2_29_25_25_0
def pk2_29_25_25_0 : Profile := ⟨HS322, ML672, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_29_25_25_0_seedTab (i : ℕ) : Mass := ML617.getD i (fun _ => 0)
private theorem pk2_29_25_25_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_25_0.cutWeight 0) i k = pk2_29_25_25_0_seedTab i k := running_eq_table_fast 25 (pk2_29_25_25_0.cutWeight 0) pk2_29_25_25_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_25_25_0_seedLimit_eq : pk2_29_25_25_0.seedLimit = (7777114418583821351 / 6984943875 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_25_0.cutWeight 0) pk2_29_25_25_0.history pk2_29_25_25_0_seedTab pk2_29_25_25_0_seedRun]; decide +kernel
private def pk2_29_25_25_0_pointTab (i : ℕ) : Mass := ML618.getD i (fun _ => 0)
private theorem pk2_29_25_25_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_25_0.cutWeight 2) i k = pk2_29_25_25_0_pointTab i k := running_eq_table_fast 25 (pk2_29_25_25_0.cutWeight 2) pk2_29_25_25_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_25_25_0_pointLimit_eq : pk2_29_25_25_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_25_0.cutWeight 2) (fun _ => pk2_29_25_25_0.initialMass) pk2_29_25_25_0_pointTab pk2_29_25_25_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_25_25_0

section Prof_pk2_29_25_8_0
def pk2_29_25_8_0 : Profile := ⟨HS323, ML673, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_29_25_8_0_seedTab (i : ℕ) : Mass := ML620.getD i (fun _ => 0)
private theorem pk2_29_25_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_8_0.cutWeight 0) i k = pk2_29_25_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_25_8_0.cutWeight 0) pk2_29_25_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_25_8_0_seedLimit_eq : pk2_29_25_8_0.seedLimit = (23456247061856633053 / 20954831625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_8_0.cutWeight 0) pk2_29_25_8_0.history pk2_29_25_8_0_seedTab pk2_29_25_8_0_seedRun]; decide +kernel
private def pk2_29_25_8_0_pointTab (i : ℕ) : Mass := ML621.getD i (fun _ => 0)
private theorem pk2_29_25_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_25_8_0.cutWeight 2) i k = pk2_29_25_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_25_8_0.cutWeight 2) pk2_29_25_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_25_8_0_pointLimit_eq : pk2_29_25_8_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_25_8_0.cutWeight 2) (fun _ => pk2_29_25_8_0.initialMass) pk2_29_25_8_0_pointTab pk2_29_25_8_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_25_8_0

section Prof_pk2_29_28_12_0
def pk2_29_28_12_0 : Profile := ⟨HS324, ML674, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_29_28_12_0_seedTab (i : ℕ) : Mass := ML623.getD i (fun _ => 0)
private theorem pk2_29_28_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_28_12_0.cutWeight 0) i k = pk2_29_28_12_0_seedTab i k := running_eq_table_fast 25 (pk2_29_28_12_0.cutWeight 0) pk2_29_28_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_28_12_0_seedLimit_eq : pk2_29_28_12_0.seedLimit = (44709567088086806 / 46054575 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_28_12_0.cutWeight 0) pk2_29_28_12_0.history pk2_29_28_12_0_seedTab pk2_29_28_12_0_seedRun]; decide +kernel
private def pk2_29_28_12_0_pointTab (i : ℕ) : Mass := ML624.getD i (fun _ => 0)
private theorem pk2_29_28_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_28_12_0.cutWeight 2) i k = pk2_29_28_12_0_pointTab i k := running_eq_table_fast 25 (pk2_29_28_12_0.cutWeight 2) pk2_29_28_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_28_12_0_pointLimit_eq : pk2_29_28_12_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_28_12_0.cutWeight 2) (fun _ => pk2_29_28_12_0.initialMass) pk2_29_28_12_0_pointTab pk2_29_28_12_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_28_12_0

section Prof_pk2_29_28_4_0
def pk2_29_28_4_0 : Profile := ⟨HS325, ML675, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_29_28_4_0_seedTab (i : ℕ) : Mass := ML676.getD i (fun _ => 0)
private theorem pk2_29_28_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_28_4_0.cutWeight 0) i k = pk2_29_28_4_0_seedTab i k := running_eq_table_fast 25 (pk2_29_28_4_0.cutWeight 0) pk2_29_28_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_28_4_0_seedLimit_eq : pk2_29_28_4_0.seedLimit = (749125177424907548 / 752224725 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_28_4_0.cutWeight 0) pk2_29_28_4_0.history pk2_29_28_4_0_seedTab pk2_29_28_4_0_seedRun]; decide +kernel
private def pk2_29_28_4_0_pointTab (i : ℕ) : Mass := ML677.getD i (fun _ => 0)
private theorem pk2_29_28_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_28_4_0.cutWeight 2) i k = pk2_29_28_4_0_pointTab i k := running_eq_table_fast 25 (pk2_29_28_4_0.cutWeight 2) pk2_29_28_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_28_4_0_pointLimit_eq : pk2_29_28_4_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_28_4_0.cutWeight 2) (fun _ => pk2_29_28_4_0.initialMass) pk2_29_28_4_0_pointTab pk2_29_28_4_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_28_4_0

section Prof_pk2_29_28_8_0
def pk2_29_28_8_0 : Profile := ⟨HS326, ML678, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_29_28_8_0_seedTab (i : ℕ) : Mass := ML679.getD i (fun _ => 0)
private theorem pk2_29_28_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_28_8_0.cutWeight 0) i k = pk2_29_28_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_28_8_0.cutWeight 0) pk2_29_28_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_28_8_0_seedLimit_eq : pk2_29_28_8_0.seedLimit = (1699071183272256016 / 1611910125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_28_8_0.cutWeight 0) pk2_29_28_8_0.history pk2_29_28_8_0_seedTab pk2_29_28_8_0_seedRun]; decide +kernel
private def pk2_29_28_8_0_pointTab (i : ℕ) : Mass := ML680.getD i (fun _ => 0)
private theorem pk2_29_28_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_28_8_0.cutWeight 2) i k = pk2_29_28_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_28_8_0.cutWeight 2) pk2_29_28_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_28_8_0_pointLimit_eq : pk2_29_28_8_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_28_8_0.cutWeight 2) (fun _ => pk2_29_28_8_0.initialMass) pk2_29_28_8_0_pointTab pk2_29_28_8_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_28_8_0

section Prof_pk2_29_29_0_0
def pk2_29_29_0_0 : Profile := ⟨HS327, ML681, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_29_29_0_0_seedTab (i : ℕ) : Mass := ML682.getD i (fun _ => 0)
private theorem pk2_29_29_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_0_0.cutWeight 0) i k = pk2_29_29_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_0_0.cutWeight 0) pk2_29_29_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_0_0_seedLimit_eq : pk2_29_29_0_0.seedLimit = (4026202880563560454 / 3761123625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_0_0.cutWeight 0) pk2_29_29_0_0.history pk2_29_29_0_0_seedTab pk2_29_29_0_0_seedRun]; decide +kernel
private def pk2_29_29_0_0_pointTab (i : ℕ) : Mass := ML683.getD i (fun _ => 0)
private theorem pk2_29_29_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_0_0.cutWeight 2) i k = pk2_29_29_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_0_0.cutWeight 2) pk2_29_29_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_0_0_pointLimit_eq : pk2_29_29_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_0_0.cutWeight 2) (fun _ => pk2_29_29_0_0.initialMass) pk2_29_29_0_0_pointTab pk2_29_29_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_29_0_0

section Prof_pk2_29_29_12_0
def pk2_29_29_12_0 : Profile := ⟨HS328, ML684, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_29_29_12_0_seedTab (i : ℕ) : Mass := ML623.getD i (fun _ => 0)
private theorem pk2_29_29_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_12_0.cutWeight 0) i k = pk2_29_29_12_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_12_0.cutWeight 0) pk2_29_29_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_12_0_seedLimit_eq : pk2_29_29_12_0.seedLimit = (44309879879893106 / 46054575 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_12_0.cutWeight 0) pk2_29_29_12_0.history pk2_29_29_12_0_seedTab pk2_29_29_12_0_seedRun]; decide +kernel
private def pk2_29_29_12_0_pointTab (i : ℕ) : Mass := ML624.getD i (fun _ => 0)
private theorem pk2_29_29_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_12_0.cutWeight 2) i k = pk2_29_29_12_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_12_0.cutWeight 2) pk2_29_29_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_12_0_pointLimit_eq : pk2_29_29_12_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_12_0.cutWeight 2) (fun _ => pk2_29_29_12_0.initialMass) pk2_29_29_12_0_pointTab pk2_29_29_12_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_29_12_0

section Prof_pk2_29_29_13_0
def pk2_29_29_13_0 : Profile := ⟨HS329, ML685, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_29_29_13_0_seedTab (i : ℕ) : Mass := ML623.getD i (fun _ => 0)
private theorem pk2_29_29_13_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_13_0.cutWeight 0) i k = pk2_29_29_13_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_13_0.cutWeight 0) pk2_29_29_13_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_13_0_seedLimit_eq : pk2_29_29_13_0.seedLimit = (44036325652181306 / 46054575 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_13_0.cutWeight 0) pk2_29_29_13_0.history pk2_29_29_13_0_seedTab pk2_29_29_13_0_seedRun]; decide +kernel
private def pk2_29_29_13_0_pointTab (i : ℕ) : Mass := ML624.getD i (fun _ => 0)
private theorem pk2_29_29_13_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_13_0.cutWeight 2) i k = pk2_29_29_13_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_13_0.cutWeight 2) pk2_29_29_13_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_13_0_pointLimit_eq : pk2_29_29_13_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_13_0.cutWeight 2) (fun _ => pk2_29_29_13_0.initialMass) pk2_29_29_13_0_pointTab pk2_29_29_13_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_29_13_0

section Prof_pk2_29_29_16_0
def pk2_29_29_16_0 : Profile := ⟨HS330, ML686, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_29_29_16_0_seedTab (i : ℕ) : Mass := ML687.getD i (fun _ => 0)
private theorem pk2_29_29_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_16_0.cutWeight 0) i k = pk2_29_29_16_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_16_0.cutWeight 0) pk2_29_29_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_16_0_seedLimit_eq : pk2_29_29_16_0.seedLimit = (4026202880563560454 / 3761123625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_16_0.cutWeight 0) pk2_29_29_16_0.history pk2_29_29_16_0_seedTab pk2_29_29_16_0_seedRun]; decide +kernel
private def pk2_29_29_16_0_pointTab (i : ℕ) : Mass := ML688.getD i (fun _ => 0)
private theorem pk2_29_29_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_16_0.cutWeight 2) i k = pk2_29_29_16_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_16_0.cutWeight 2) pk2_29_29_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_16_0_pointLimit_eq : pk2_29_29_16_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_16_0.cutWeight 2) (fun _ => pk2_29_29_16_0.initialMass) pk2_29_29_16_0_pointTab pk2_29_29_16_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_29_16_0

section Prof_pk2_29_29_17_0
def pk2_29_29_17_0 : Profile := ⟨HS331, ML689, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_29_29_17_0_seedTab (i : ℕ) : Mass := ML687.getD i (fun _ => 0)
private theorem pk2_29_29_17_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_17_0.cutWeight 0) i k = pk2_29_29_17_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_17_0.cutWeight 0) pk2_29_29_17_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_17_0_seedLimit_eq : pk2_29_29_17_0.seedLimit = (4003862618633763454 / 3761123625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_17_0.cutWeight 0) pk2_29_29_17_0.history pk2_29_29_17_0_seedTab pk2_29_29_17_0_seedRun]; decide +kernel
private def pk2_29_29_17_0_pointTab (i : ℕ) : Mass := ML688.getD i (fun _ => 0)
private theorem pk2_29_29_17_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_17_0.cutWeight 2) i k = pk2_29_29_17_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_17_0.cutWeight 2) pk2_29_29_17_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_17_0_pointLimit_eq : pk2_29_29_17_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_17_0.cutWeight 2) (fun _ => pk2_29_29_17_0.initialMass) pk2_29_29_17_0_pointTab pk2_29_29_17_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_29_17_0

section Prof_pk2_29_29_1_0
def pk2_29_29_1_0 : Profile := ⟨HS332, ML690, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_29_29_1_0_seedTab (i : ℕ) : Mass := ML682.getD i (fun _ => 0)
private theorem pk2_29_29_1_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_1_0.cutWeight 0) i k = pk2_29_29_1_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_1_0.cutWeight 0) pk2_29_29_1_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_1_0_seedLimit_eq : pk2_29_29_1_0.seedLimit = (4003862618633763454 / 3761123625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_1_0.cutWeight 0) pk2_29_29_1_0.history pk2_29_29_1_0_seedTab pk2_29_29_1_0_seedRun]; decide +kernel
private def pk2_29_29_1_0_pointTab (i : ℕ) : Mass := ML683.getD i (fun _ => 0)
private theorem pk2_29_29_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_1_0.cutWeight 2) i k = pk2_29_29_1_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_1_0.cutWeight 2) pk2_29_29_1_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_1_0_pointLimit_eq : pk2_29_29_1_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_1_0.cutWeight 2) (fun _ => pk2_29_29_1_0.initialMass) pk2_29_29_1_0_pointTab pk2_29_29_1_0_pointRun]; decide +kernel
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
theorem pk2_29_29_20_0_seedLimit_eq : pk2_29_29_20_0.seedLimit = (742596953024410448 / 752224725 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_20_0.cutWeight 0) pk2_29_29_20_0.history pk2_29_29_20_0_seedTab pk2_29_29_20_0_seedRun]; decide +kernel
private def pk2_29_29_20_0_pointTab (i : ℕ) : Mass := ML693.getD i (fun _ => 0)
private theorem pk2_29_29_20_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_20_0.cutWeight 2) i k = pk2_29_29_20_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_20_0.cutWeight 2) pk2_29_29_20_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_20_0_pointLimit_eq : pk2_29_29_20_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_20_0.cutWeight 2) (fun _ => pk2_29_29_20_0.initialMass) pk2_29_29_20_0_pointTab pk2_29_29_20_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_29_20_0

section Prof_pk2_29_29_21_0
def pk2_29_29_21_0 : Profile := ⟨HS334, ML694, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_29_29_21_0_seedTab (i : ℕ) : Mass := ML692.getD i (fun _ => 0)
private theorem pk2_29_29_21_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_21_0.cutWeight 0) i k = pk2_29_29_21_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_21_0.cutWeight 0) pk2_29_29_21_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_21_0_seedLimit_eq : pk2_29_29_21_0.seedLimit = (738128900638451048 / 752224725 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_21_0.cutWeight 0) pk2_29_29_21_0.history pk2_29_29_21_0_seedTab pk2_29_29_21_0_seedRun]; decide +kernel
private def pk2_29_29_21_0_pointTab (i : ℕ) : Mass := ML693.getD i (fun _ => 0)
private theorem pk2_29_29_21_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_21_0.cutWeight 2) i k = pk2_29_29_21_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_21_0.cutWeight 2) pk2_29_29_21_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_21_0_pointLimit_eq : pk2_29_29_21_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_21_0.cutWeight 2) (fun _ => pk2_29_29_21_0.initialMass) pk2_29_29_21_0_pointTab pk2_29_29_21_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_29_21_0

section Prof_pk2_29_29_24_0
def pk2_29_29_24_0 : Profile := ⟨HS335, ML695, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_29_29_24_0_seedTab (i : ℕ) : Mass := ML626.getD i (fun _ => 0)
private theorem pk2_29_29_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_24_0.cutWeight 0) i k = pk2_29_29_24_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_24_0.cutWeight 0) pk2_29_29_24_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_24_0_seedLimit_eq : pk2_29_29_24_0.seedLimit = (561682847956792172 / 537303375 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_24_0.cutWeight 0) pk2_29_29_24_0.history pk2_29_29_24_0_seedTab pk2_29_29_24_0_seedRun]; decide +kernel
private def pk2_29_29_24_0_pointTab (i : ℕ) : Mass := ML627.getD i (fun _ => 0)
private theorem pk2_29_29_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_24_0.cutWeight 2) i k = pk2_29_29_24_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_24_0.cutWeight 2) pk2_29_29_24_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_24_0_pointLimit_eq : pk2_29_29_24_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_24_0.cutWeight 2) (fun _ => pk2_29_29_24_0.initialMass) pk2_29_29_24_0_pointTab pk2_29_29_24_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_29_24_0

section Prof_pk2_29_29_25_0
def pk2_29_29_25_0 : Profile := ⟨HS336, ML696, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_29_29_25_0_seedTab (i : ℕ) : Mass := ML626.getD i (fun _ => 0)
private theorem pk2_29_29_25_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_25_0.cutWeight 0) i k = pk2_29_29_25_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_25_0.cutWeight 0) pk2_29_29_25_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_25_0_seedLimit_eq : pk2_29_29_25_0.seedLimit = (558491381966821172 / 537303375 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_25_0.cutWeight 0) pk2_29_29_25_0.history pk2_29_29_25_0_seedTab pk2_29_29_25_0_seedRun]; decide +kernel
private def pk2_29_29_25_0_pointTab (i : ℕ) : Mass := ML627.getD i (fun _ => 0)
private theorem pk2_29_29_25_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_25_0.cutWeight 2) i k = pk2_29_29_25_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_25_0.cutWeight 2) pk2_29_29_25_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_25_0_pointLimit_eq : pk2_29_29_25_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_25_0.cutWeight 2) (fun _ => pk2_29_29_25_0.initialMass) pk2_29_29_25_0_pointTab pk2_29_29_25_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_29_25_0

section Prof_pk2_29_29_28_0
def pk2_29_29_28_0 : Profile := ⟨HS337, ML697, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_29_29_28_0_seedTab (i : ℕ) : Mass := ML629.getD i (fun _ => 0)
private theorem pk2_29_29_28_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_28_0.cutWeight 0) i k = pk2_29_29_28_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_28_0.cutWeight 0) pk2_29_29_28_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_28_0_seedLimit_eq : pk2_29_29_28_0.seedLimit = (14769640082677702 / 15351525 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_28_0.cutWeight 0) pk2_29_29_28_0.history pk2_29_29_28_0_seedTab pk2_29_29_28_0_seedRun]; decide +kernel
private def pk2_29_29_28_0_pointTab (i : ℕ) : Mass := ML630.getD i (fun _ => 0)
private theorem pk2_29_29_28_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_28_0.cutWeight 2) i k = pk2_29_29_28_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_28_0.cutWeight 2) pk2_29_29_28_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_28_0_pointLimit_eq : pk2_29_29_28_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_28_0.cutWeight 2) (fun _ => pk2_29_29_28_0.initialMass) pk2_29_29_28_0_pointTab pk2_29_29_28_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_29_28_0

section Prof_pk2_29_29_29_0
def pk2_29_29_29_0 : Profile := ⟨HS338, ML698, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def pk2_29_29_29_0_seedTab (i : ℕ) : Mass := ML629.getD i (fun _ => 0)
private theorem pk2_29_29_29_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_29_0.cutWeight 0) i k = pk2_29_29_29_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_29_0.cutWeight 0) pk2_29_29_29_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_29_0_seedLimit_eq : pk2_29_29_29_0.seedLimit = (14678455340107102 / 15351525 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_29_0.cutWeight 0) pk2_29_29_29_0.history pk2_29_29_29_0_seedTab pk2_29_29_29_0_seedRun]; decide +kernel
private def pk2_29_29_29_0_pointTab (i : ℕ) : Mass := ML630.getD i (fun _ => 0)
private theorem pk2_29_29_29_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_29_0.cutWeight 2) i k = pk2_29_29_29_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_29_0.cutWeight 2) pk2_29_29_29_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_29_0_pointLimit_eq : pk2_29_29_29_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_29_0.cutWeight 2) (fun _ => pk2_29_29_29_0.initialMass) pk2_29_29_29_0_pointTab pk2_29_29_29_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_29_29_0

section Prof_pk2_29_29_4_0
def pk2_29_29_4_0 : Profile := ⟨HS339, ML699, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_29_29_4_0_seedTab (i : ℕ) : Mass := ML676.getD i (fun _ => 0)
private theorem pk2_29_29_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_4_0.cutWeight 0) i k = pk2_29_29_4_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_4_0.cutWeight 0) pk2_29_29_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_4_0_seedLimit_eq : pk2_29_29_4_0.seedLimit = (742596953024410448 / 752224725 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_4_0.cutWeight 0) pk2_29_29_4_0.history pk2_29_29_4_0_seedTab pk2_29_29_4_0_seedRun]; decide +kernel
private def pk2_29_29_4_0_pointTab (i : ℕ) : Mass := ML677.getD i (fun _ => 0)
private theorem pk2_29_29_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_4_0.cutWeight 2) i k = pk2_29_29_4_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_4_0.cutWeight 2) pk2_29_29_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_4_0_pointLimit_eq : pk2_29_29_4_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_4_0.cutWeight 2) (fun _ => pk2_29_29_4_0.initialMass) pk2_29_29_4_0_pointTab pk2_29_29_4_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_29_4_0

section Prof_pk2_29_29_5_0
def pk2_29_29_5_0 : Profile := ⟨HS340, ML700, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_29_29_5_0_seedTab (i : ℕ) : Mass := ML676.getD i (fun _ => 0)
private theorem pk2_29_29_5_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_5_0.cutWeight 0) i k = pk2_29_29_5_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_5_0.cutWeight 0) pk2_29_29_5_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_5_0_seedLimit_eq : pk2_29_29_5_0.seedLimit = (738128900638451048 / 752224725 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_5_0.cutWeight 0) pk2_29_29_5_0.history pk2_29_29_5_0_seedTab pk2_29_29_5_0_seedRun]; decide +kernel
private def pk2_29_29_5_0_pointTab (i : ℕ) : Mass := ML677.getD i (fun _ => 0)
private theorem pk2_29_29_5_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_5_0.cutWeight 2) i k = pk2_29_29_5_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_5_0.cutWeight 2) pk2_29_29_5_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_5_0_pointLimit_eq : pk2_29_29_5_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_5_0.cutWeight 2) (fun _ => pk2_29_29_5_0.initialMass) pk2_29_29_5_0_pointTab pk2_29_29_5_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_29_5_0

section Prof_pk2_29_29_8_0
def pk2_29_29_8_0 : Profile := ⟨HS341, ML701, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_29_29_8_0_seedTab (i : ℕ) : Mass := ML679.getD i (fun _ => 0)
private theorem pk2_29_29_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_8_0.cutWeight 0) i k = pk2_29_29_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_8_0.cutWeight 0) pk2_29_29_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_8_0_seedLimit_eq : pk2_29_29_8_0.seedLimit = (1685082130985476516 / 1611910125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_8_0.cutWeight 0) pk2_29_29_8_0.history pk2_29_29_8_0_seedTab pk2_29_29_8_0_seedRun]; decide +kernel
private def pk2_29_29_8_0_pointTab (i : ℕ) : Mass := ML680.getD i (fun _ => 0)
private theorem pk2_29_29_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_8_0.cutWeight 2) i k = pk2_29_29_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_8_0.cutWeight 2) pk2_29_29_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_8_0_pointLimit_eq : pk2_29_29_8_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_8_0.cutWeight 2) (fun _ => pk2_29_29_8_0.initialMass) pk2_29_29_8_0_pointTab pk2_29_29_8_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_29_8_0

section Prof_pk2_29_29_9_0
def pk2_29_29_9_0 : Profile := ⟨HS342, ML702, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def pk2_29_29_9_0_seedTab (i : ℕ) : Mass := ML679.getD i (fun _ => 0)
private theorem pk2_29_29_9_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_9_0.cutWeight 0) i k = pk2_29_29_9_0_seedTab i k := running_eq_table_fast 25 (pk2_29_29_9_0.cutWeight 0) pk2_29_29_9_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_9_0_seedLimit_eq : pk2_29_29_9_0.seedLimit = (1675507733015563516 / 1611910125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_9_0.cutWeight 0) pk2_29_29_9_0.history pk2_29_29_9_0_seedTab pk2_29_29_9_0_seedRun]; decide +kernel
private def pk2_29_29_9_0_pointTab (i : ℕ) : Mass := ML680.getD i (fun _ => 0)
private theorem pk2_29_29_9_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_9_0.cutWeight 2) i k = pk2_29_29_9_0_pointTab i k := running_eq_table_fast 25 (pk2_29_29_9_0.cutWeight 2) pk2_29_29_9_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_9_0_pointLimit_eq : pk2_29_29_9_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_29_9_0.cutWeight 2) (fun _ => pk2_29_29_9_0.initialMass) pk2_29_29_9_0_pointTab pk2_29_29_9_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_29_9_0

section Prof_pk2_29_4_0_0
def pk2_29_4_0_0 : Profile := ⟨HS343, ML703, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_29_4_0_0_seedTab (i : ℕ) : Mass := ML704.getD i (fun _ => 0)
private theorem pk2_29_4_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_4_0_0.cutWeight 0) i k = pk2_29_4_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_4_0_0.cutWeight 0) pk2_29_4_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_4_0_0_seedLimit_eq : pk2_29_4_0_0.seedLimit = (2565502786239069662 / 2328314625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_4_0_0.cutWeight 0) pk2_29_4_0_0.history pk2_29_4_0_0_seedTab pk2_29_4_0_0_seedRun]; decide +kernel
private def pk2_29_4_0_0_pointTab (i : ℕ) : Mass := ML705.getD i (fun _ => 0)
private theorem pk2_29_4_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_4_0_0.cutWeight 2) i k = pk2_29_4_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_4_0_0.cutWeight 2) pk2_29_4_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_4_0_0_pointLimit_eq : pk2_29_4_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_4_0_0.cutWeight 2) (fun _ => pk2_29_4_0_0.initialMass) pk2_29_4_0_0_pointTab pk2_29_4_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_4_0_0

section Prof_pk2_29_4_4_0
def pk2_29_4_4_0 : Profile := ⟨HS344, ML706, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_29_4_4_0_seedTab (i : ℕ) : Mass := ML707.getD i (fun _ => 0)
private theorem pk2_29_4_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_4_4_0.cutWeight 0) i k = pk2_29_4_4_0_seedTab i k := running_eq_table_fast 25 (pk2_29_4_4_0.cutWeight 0) pk2_29_4_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_4_4_0_seedLimit_eq : pk2_29_4_4_0.seedLimit = (474321171526484344 / 465662925 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_4_4_0.cutWeight 0) pk2_29_4_4_0.history pk2_29_4_4_0_seedTab pk2_29_4_4_0_seedRun]; decide +kernel
private def pk2_29_4_4_0_pointTab (i : ℕ) : Mass := ML708.getD i (fun _ => 0)
private theorem pk2_29_4_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_4_4_0.cutWeight 2) i k = pk2_29_4_4_0_pointTab i k := running_eq_table_fast 25 (pk2_29_4_4_0.cutWeight 2) pk2_29_4_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_4_4_0_pointLimit_eq : pk2_29_4_4_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_4_4_0.cutWeight 2) (fun _ => pk2_29_4_4_0.initialMass) pk2_29_4_4_0_pointTab pk2_29_4_4_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_4_4_0

section Prof_pk2_29_5_0_0
def pk2_29_5_0_0 : Profile := ⟨HS345, ML709, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_29_5_0_0_seedTab (i : ℕ) : Mass := ML704.getD i (fun _ => 0)
private theorem pk2_29_5_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_5_0_0.cutWeight 0) i k = pk2_29_5_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_5_0_0.cutWeight 0) pk2_29_5_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_5_0_0_seedLimit_eq : pk2_29_5_0_0.seedLimit = (2545296377380388162 / 2328314625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_5_0_0.cutWeight 0) pk2_29_5_0_0.history pk2_29_5_0_0_seedTab pk2_29_5_0_0_seedRun]; decide +kernel
private def pk2_29_5_0_0_pointTab (i : ℕ) : Mass := ML705.getD i (fun _ => 0)
private theorem pk2_29_5_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_5_0_0.cutWeight 2) i k = pk2_29_5_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_5_0_0.cutWeight 2) pk2_29_5_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_5_0_0_pointLimit_eq : pk2_29_5_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_5_0_0.cutWeight 2) (fun _ => pk2_29_5_0_0.initialMass) pk2_29_5_0_0_pointTab pk2_29_5_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_5_0_0

section Prof_pk2_29_5_4_0
def pk2_29_5_4_0 : Profile := ⟨HS346, ML710, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_29_5_4_0_seedTab (i : ℕ) : Mass := ML707.getD i (fun _ => 0)
private theorem pk2_29_5_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_5_4_0.cutWeight 0) i k = pk2_29_5_4_0_seedTab i k := running_eq_table_fast 25 (pk2_29_5_4_0.cutWeight 0) pk2_29_5_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_5_4_0_seedLimit_eq : pk2_29_5_4_0.seedLimit = (470279889754748044 / 465662925 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_5_4_0.cutWeight 0) pk2_29_5_4_0.history pk2_29_5_4_0_seedTab pk2_29_5_4_0_seedRun]; decide +kernel
private def pk2_29_5_4_0_pointTab (i : ℕ) : Mass := ML708.getD i (fun _ => 0)
private theorem pk2_29_5_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_5_4_0.cutWeight 2) i k = pk2_29_5_4_0_pointTab i k := running_eq_table_fast 25 (pk2_29_5_4_0.cutWeight 2) pk2_29_5_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_5_4_0_pointLimit_eq : pk2_29_5_4_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_5_4_0.cutWeight 2) (fun _ => pk2_29_5_4_0.initialMass) pk2_29_5_4_0_pointTab pk2_29_5_4_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_5_4_0

section Prof_pk2_29_8_0_0
def pk2_29_8_0_0 : Profile := ⟨HS347, ML711, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_29_8_0_0_seedTab (i : ℕ) : Mass := ML632.getD i (fun _ => 0)
private theorem pk2_29_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_8_0_0.cutWeight 0) i k = pk2_29_8_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_8_0_0.cutWeight 0) pk2_29_8_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_8_0_0_seedLimit_eq : pk2_29_8_0_0.seedLimit = (56382057204464620207 / 48894607125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_8_0_0.cutWeight 0) pk2_29_8_0_0.history pk2_29_8_0_0_seedTab pk2_29_8_0_0_seedRun]; decide +kernel
private def pk2_29_8_0_0_pointTab (i : ℕ) : Mass := ML633.getD i (fun _ => 0)
private theorem pk2_29_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_8_0_0.cutWeight 2) i k = pk2_29_8_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_8_0_0.cutWeight 2) pk2_29_8_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_8_0_0_pointLimit_eq : pk2_29_8_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_8_0_0.cutWeight 2) (fun _ => pk2_29_8_0_0.initialMass) pk2_29_8_0_0_pointTab pk2_29_8_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_8_0_0

section Prof_pk2_29_8_8_0
def pk2_29_8_8_0 : Profile := ⟨HS348, ML712, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_29_8_8_0_seedTab (i : ℕ) : Mass := ML635.getD i (fun _ => 0)
private theorem pk2_29_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_8_8_0.cutWeight 0) i k = pk2_29_8_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_8_8_0.cutWeight 0) pk2_29_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_8_8_0_seedLimit_eq : pk2_29_8_8_0.seedLimit = (23664209127256416553 / 20954831625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_8_8_0.cutWeight 0) pk2_29_8_8_0.history pk2_29_8_8_0_seedTab pk2_29_8_8_0_seedRun]; decide +kernel
private def pk2_29_8_8_0_pointTab (i : ℕ) : Mass := ML636.getD i (fun _ => 0)
private theorem pk2_29_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_8_8_0.cutWeight 2) i k = pk2_29_8_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_8_8_0.cutWeight 2) pk2_29_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_8_8_0_pointLimit_eq : pk2_29_8_8_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_8_8_0.cutWeight 2) (fun _ => pk2_29_8_8_0.initialMass) pk2_29_8_8_0_pointTab pk2_29_8_8_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_8_8_0

section Prof_pk2_29_9_0_0
def pk2_29_9_0_0 : Profile := ⟨HS349, ML713, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_29_9_0_0_seedTab (i : ℕ) : Mass := ML632.getD i (fun _ => 0)
private theorem pk2_29_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_9_0_0.cutWeight 0) i k = pk2_29_9_0_0_seedTab i k := running_eq_table_fast 25 (pk2_29_9_0_0.cutWeight 0) pk2_29_9_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_9_0_0_seedLimit_eq : pk2_29_9_0_0.seedLimit = (55957722618432308707 / 48894607125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_9_0_0.cutWeight 0) pk2_29_9_0_0.history pk2_29_9_0_0_seedTab pk2_29_9_0_0_seedRun]; decide +kernel
private def pk2_29_9_0_0_pointTab (i : ℕ) : Mass := ML633.getD i (fun _ => 0)
private theorem pk2_29_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_9_0_0.cutWeight 2) i k = pk2_29_9_0_0_pointTab i k := running_eq_table_fast 25 (pk2_29_9_0_0.cutWeight 2) pk2_29_9_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_9_0_0_pointLimit_eq : pk2_29_9_0_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_9_0_0.cutWeight 2) (fun _ => pk2_29_9_0_0.initialMass) pk2_29_9_0_0_pointTab pk2_29_9_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_9_0_0

section Prof_pk2_29_9_1_0
def pk2_29_9_1_0 : Profile := ⟨HS350, ML714, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_29_9_1_0_seedTab (i : ℕ) : Mass := ML632.getD i (fun _ => 0)
private theorem pk2_29_9_1_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_9_1_0.cutWeight 0) i k = pk2_29_9_1_0_seedTab i k := running_eq_table_fast 25 (pk2_29_9_1_0.cutWeight 0) pk2_29_9_1_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_9_1_0_seedLimit_eq : pk2_29_9_1_0.seedLimit = (55667299213344947707 / 48894607125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_9_1_0.cutWeight 0) pk2_29_9_1_0.history pk2_29_9_1_0_seedTab pk2_29_9_1_0_seedRun]; decide +kernel
private def pk2_29_9_1_0_pointTab (i : ℕ) : Mass := ML633.getD i (fun _ => 0)
private theorem pk2_29_9_1_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_9_1_0.cutWeight 2) i k = pk2_29_9_1_0_pointTab i k := running_eq_table_fast 25 (pk2_29_9_1_0.cutWeight 2) pk2_29_9_1_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_9_1_0_pointLimit_eq : pk2_29_9_1_0.pointLimit = 574418724266 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_9_1_0.cutWeight 2) (fun _ => pk2_29_9_1_0.initialMass) pk2_29_9_1_0_pointTab pk2_29_9_1_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_9_1_0

section Prof_pk2_29_9_8_0
def pk2_29_9_8_0 : Profile := ⟨HS351, ML715, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def pk2_29_9_8_0_seedTab (i : ℕ) : Mass := ML635.getD i (fun _ => 0)
private theorem pk2_29_9_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_9_8_0.cutWeight 0) i k = pk2_29_9_8_0_seedTab i k := running_eq_table_fast 25 (pk2_29_9_8_0.cutWeight 0) pk2_29_9_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_9_8_0_seedLimit_eq : pk2_29_9_8_0.seedLimit = (23482351447528283053 / 20954831625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_29_9_8_0.cutWeight 0) pk2_29_9_8_0.history pk2_29_9_8_0_seedTab pk2_29_9_8_0_seedRun]; decide +kernel
private def pk2_29_9_8_0_pointTab (i : ℕ) : Mass := ML636.getD i (fun _ => 0)
private theorem pk2_29_9_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_9_8_0.cutWeight 2) i k = pk2_29_9_8_0_pointTab i k := running_eq_table_fast 25 (pk2_29_9_8_0.cutWeight 2) pk2_29_9_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_9_8_0_pointLimit_eq : pk2_29_9_8_0.pointLimit = 587962918274 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_29_9_8_0.cutWeight 2) (fun _ => pk2_29_9_8_0.initialMass) pk2_29_9_8_0_pointTab pk2_29_9_8_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_29_9_8_0

section Prof_pk2_4_0_0_0
def pk2_4_0_0_0 : Profile := ⟨HS352, ML716, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk2_4_0_0_0_seedTab (i : ℕ) : Mass := ML717.getD i (fun _ => 0)
private theorem pk2_4_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_4_0_0_0.cutWeight 0) i k = pk2_4_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_4_0_0_0.cutWeight 0) pk2_4_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_4_0_0_0_seedLimit_eq : pk2_4_0_0_0.seedLimit = (945510730716393184961 / 775328770125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_4_0_0_0.cutWeight 0) pk2_4_0_0_0.history pk2_4_0_0_0_seedTab pk2_4_0_0_0_seedRun]; decide +kernel
private def pk2_4_0_0_0_pointTab (i : ℕ) : Mass := ML718.getD i (fun _ => 0)
private theorem pk2_4_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_4_0_0_0.cutWeight 2) i k = pk2_4_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_4_0_0_0.cutWeight 2) pk2_4_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_4_0_0_0_pointLimit_eq : pk2_4_0_0_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_4_0_0_0.cutWeight 2) (fun _ => pk2_4_0_0_0.initialMass) pk2_4_0_0_0_pointTab pk2_4_0_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_4_0_0_0

section Prof_pk2_4_4_0_0
def pk2_4_4_0_0 : Profile := ⟨HS353, ML719, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk2_4_4_0_0_seedTab (i : ℕ) : Mass := ML1.getD i (fun _ => 0)
private theorem pk2_4_4_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_4_4_0_0.cutWeight 0) i k = pk2_4_4_0_0_seedTab i k := running_eq_table_fast 25 (pk2_4_4_0_0.cutWeight 0) pk2_4_4_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_4_4_0_0_seedLimit_eq : pk2_4_4_0_0.seedLimit = (68319545725516305092 / 59640674625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_4_4_0_0.cutWeight 0) pk2_4_4_0_0.history pk2_4_4_0_0_seedTab pk2_4_4_0_0_seedRun]; decide +kernel
private def pk2_4_4_0_0_pointTab (i : ℕ) : Mass := ML2.getD i (fun _ => 0)
private theorem pk2_4_4_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_4_4_0_0.cutWeight 2) i k = pk2_4_4_0_0_pointTab i k := running_eq_table_fast 25 (pk2_4_4_0_0.cutWeight 2) pk2_4_4_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_4_4_0_0_pointLimit_eq : pk2_4_4_0_0.pointLimit = 632337281522 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_4_4_0_0.cutWeight 2) (fun _ => pk2_4_4_0_0.initialMass) pk2_4_4_0_0_pointTab pk2_4_4_0_0_pointRun]; decide +kernel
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
  wid_drop := by decide +kernel
end Prof_pk2_4_4_0_0

section Prof_pk2_5_0_0_0
def pk2_5_0_0_0 : Profile := ⟨HS354, ML720, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def pk2_5_0_0_0_seedTab (i : ℕ) : Mass := ML717.getD i (fun _ => 0)
private theorem pk2_5_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_5_0_0_0.cutWeight 0) i k = pk2_5_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_5_0_0_0.cutWeight 0) pk2_5_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_5_0_0_0_seedLimit_eq : pk2_5_0_0_0.seedLimit = (937151331299755506461 / 775328770125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_5_0_0_0.cutWeight 0) pk2_5_0_0_0.history pk2_5_0_0_0_seedTab pk2_5_0_0_0_seedRun]; decide +kernel
private def pk2_5_0_0_0_pointTab (i : ℕ) : Mass := ML718.getD i (fun _ => 0)
private theorem pk2_5_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_5_0_0_0.cutWeight 2) i k = pk2_5_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_5_0_0_0.cutWeight 2) pk2_5_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_5_0_0_0_pointLimit_eq : pk2_5_0_0_0.pointLimit = 607752197846 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_5_0_0_0.cutWeight 2) (fun _ => pk2_5_0_0_0.initialMass) pk2_5_0_0_0_pointTab pk2_5_0_0_0_pointRun]; decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789090677713,0,0,355137957],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531645933463,110814819203,1276140765,172907690],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1031431507],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8983418566,195791768,234385199],
![0,0,0,0],
![0,413455907460,70101732815,1522103281],
![6049180484046,0,0,0],
![39840303583257,0,0,0],
![0,993802878153,62755101482,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1807959129641,119773628855,20190925866,536356511]
  | some i => match i.val with
    | 1 => ![448961423511,123984456520,18665595909,402054942]
    | 3 => ![414257560091,123984456520,18665595909,437450629]
    | 4 => ![414257560091,123984456520,18665595909,437450629]
    | 5 => ![1829779928142,119870272456,20434616785,520763340]
    | 7 => ![2008805453508,123005051710,22433935749,455058609]
    | 9 => ![1823245067767,121505967677,25790578179,503962852]
    | 10 => ![2006927017339,122969393550,22412957262,455519426]
    | 12 => ![1704201682122,120130492155,25929636142,541187889]
    | 13 => ![2010902486176,123044875271,22457356098,454544322]
    | 15 => ![2334765233496,119752066196,20332657167,525073573]
    | 16 => ![3272010805907,147231406221,42442428273,361401685]
    | 17 => ![1925862275783,121430170871,21507644697,475400972]
    | 18 => ![1877088171431,120504065934,22541509241,487363084]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,123963652085,18661502825,140361184,2767113,103142248,3829079,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 121974199, 121974199, 102772617, 65370084, 65370084, 65370084, 121974199, 65370084, 65370084, 65370084, 121974199, 61759600, 43659816, 95998810, 100246476, 141853527, 169960505],[4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 3214233, 3214233, 3844708, 6157704, 6157704, 6157704, 3214233, 6157704, 6157704, 6157704, 3214233, 6528455, 9320810, 4131125, 3951521, 2734334, 2239129]⟩,
⟨67524,123963652085,18661502825,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 95572722, 100246476, 141750234, 169960505],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 3281221, 3281221, 3844708, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6528455, 9512787, 4149141, 3951521, 2736602, 2239129]⟩,
⟨67524,123963652085,18661502825,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 95572722, 100246476, 141750234, 169960505],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 3281221, 3281221, 3844708, 6157704, 6157704, 6157704, 3281221, 6157704, 6157704, 6157704, 3281221, 6528455, 9512787, 4149141, 3951521, 2736602, 2239129]⟩,
⟨52162,119850132492,20430294458,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 133991162, 133991162, 111889526, 71169036, 71169036, 71169036, 133991162, 71169036, 71169036, 71169036, 135199520, 67185000, 58258197, 102211677, 102211677, 143614755, 171236088],[3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 2907032, 2907032, 3518901, 5643583, 5643583, 5643583, 2907032, 5643583, 5643583, 5643583, 2880490, 5990667, 6933795, 3868427, 3868427, 2695648, 2221449]⟩,
⟨53724,122984405457,22429286339,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 146330266, 146330266, 122193314, 77722921, 77722921, 77722921, 146330266, 77722921, 77722921, 77722921, 147538624, 73316702, 62674894, 104432715, 104432715, 144147609, 171600632],[2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2636001, 2636001, 3208097, 5152635, 5152635, 5152635, 2636001, 5152635, 5152635, 5152635, 2612609, 5472578, 6434466, 3778235, 3778235, 2683944, 2217045]⟩,
⟨51492,121485563537,25785393795,0,0,0,0,[125664860, 125664860, 125664860, 125664860, 125664860, 125664860, 125664860, 125664860, 162307884, 146945235, 139492267, 88726189, 88726189, 88726189, 162307884, 88726189, 88726189, 88726189, 162307884, 83611171, 58096978, 103183706, 108161601, 143595304, 171222781],[3110874, 3110874, 3110874, 3110874, 3110874, 3110874, 3110874, 3110874, 2366598, 2622493, 2786199, 4487823, 4487823, 4487823, 2366598, 4487823, 4487823, 4487823, 2366598, 4776338, 6954540, 3827326, 3648551, 2696075, 2221610]⟩,
⟨54930,122948753056,22408313954,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 146200794, 146200794, 122085199, 77654152, 77654152, 77654152, 146200794, 77654152, 77654152, 77654152, 147409152, 73252363, 62628550, 104409410, 104409410, 144142018, 171596807],[2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2638845, 2638845, 3211125, 5157393, 5157393, 5157393, 2638845, 5157393, 5157393, 5157393, 2614766, 5477701, 6439225, 3779046, 3779046, 2684066, 2217092]⟩,
⟨51440,120110310165,25924421950,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 154102961, 154102961, 140208924, 84240938, 84240938, 84240938, 154102961, 84240938, 84240938, 84240938, 154102961, 84037648, 55160083, 101722110, 105262689, 143240981, 170980377],[3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 2503267, 2503267, 2770458, 4738874, 4738874, 4738874, 2503267, 4738874, 4738874, 4738874, 2503267, 4750967, 7335037, 3889127, 3749370, 2703858, 2224539]⟩,
⟨59598,123024222586,22452667049,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 146474808, 146474808, 122314014, 77799694, 77799694, 77799694, 146474808, 77799694, 77799694, 77799694, 147683166, 73388530, 62726632, 104458733, 104458733, 144153851, 171604902],[2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2632826, 2632826, 3204717, 5147323, 5147323, 5147323, 2632826, 5147323, 5147323, 5147323, 2610202, 5466859, 6429153, 3777331, 3777331, 2683807, 2216994]⟩,
⟨49350,119731945324,20328363237,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 133361904, 133361904, 111364064, 70834807, 70834807, 70834807, 133361904, 70834807, 70834807, 70834807, 134570262, 66872302, 70716577, 102098410, 102098410, 145117801, 171812439],[3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 2920854, 2920854, 3537175, 5670196, 5670196, 5670196, 2920854, 5670196, 5670196, 5670196, 2894312, 6019057, 5679610, 3873216, 3873216, 2662633, 2214487]⟩,
⟨29424,147206847232,42434649248,0,0,0,0,[202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 225310044, 143311922, 143311922, 143311922, 202924353, 143311922, 143311922, 143311922, 170456466, 134680645, 93839144, 120971394, 126660099, 147907433, 174172857],[1838628, 1838628, 1838628, 2230868, 1838628, 2230868, 1838628, 1838628, 1838628, 1838628, 1654238, 2702300, 2702300, 2702300, 1838628, 2702300, 2702300, 2702300, 2230868, 2891887, 4229517, 3242318, 3083002, 2606466, 2185971]⟩,
⟨50208,121409778972,21503153676,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 140613518, 140613518, 117419535, 74686484, 74686484, 74686484, 140613518, 74686484, 74686484, 74686484, 141821876, 70475864, 60628624, 103403701, 103403701, 143900736, 171431737],[2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2761571, 2761571, 3341790, 5363511, 5363511, 5363511, 2761571, 5363511, 5363511, 5363511, 2735029, 5698776, 6658876, 3818024, 3818024, 2689366, 2219086]⟩,
⟨47855,120483823608,22536860784,0,0,0,0,[129375925, 129375925, 129375925, 129375925, 129375925, 129375925, 129375925, 129375925, 146994172, 146994172, 122747710, 78075553, 78075553, 78075553, 146994172, 78075553, 78075553, 78075553, 148202531, 73646619, 59425328, 103844781, 104552218, 143755564, 171332420],[3008407, 3008407, 3008407, 3008407, 3008407, 3008407, 3008407, 3008407, 2621678, 2621678, 3192571, 5128236, 5128236, 5128236, 2621678, 5128236, 5128236, 5128236, 2601551, 5446309, 6797637, 3799374, 3774079, 2692555, 2220286]⟩,
⟨47901,119753504500,20186641482,0,0,0,0,[124611290, 124611290, 124611290, 124611290, 124611290, 124611290, 124611290, 124611290, 132487188, 132487188, 110633631, 70370204, 70370204, 70370204, 132487188, 70370204, 70370204, 70370204, 133695546, 66437627, 57719860, 101940961, 101940961, 143549807, 171191655],[3140380, 3140380, 3140380, 3140380, 3140380, 3140380, 3140380, 3140380, 2940067, 2940067, 3562579, 5707189, 5707189, 5707189, 2940067, 5707189, 5707189, 5707189, 2913525, 6058521, 7003068, 3879873, 3879873, 2697074, 2221986]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_1_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_1_1_0 lg mn ≤ 110043482622015879 := by decide +kernel
theorem cert : Cert pk2_29_1_1_0 ![5000000000000,1490000000000,0,0] 110043482622015879 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_1_1_0 110043482622015879 ≤ 112322958206013783 := by decide +kernel
end pk2_29_1_1_0_v

namespace pk2_29_21_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506240092664,0,0,419322960],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![709750091178,121168834373,671083646,206243200],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1104899701],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5212527650,929073271,169563869],
![0,0,0,0],
![8077081805,362898162622,67163102672,1627166698],
![4529399397157,0,0,0],
![39980647603178,0,0,0],
![0,1070488770734,60784244871,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1506013008750,111989284993,20159827958,509613526]
  | some i => match i.val with
    | 1 => ![448961411439,120186212298,19524943988,402054261]
    | 3 => ![414257554518,120186227031,19524943988,437450629]
    | 4 => ![414257554518,120186227031,19524943988,437450629]
    | 5 => ![1414335620173,111386166550,19776602675,543975797]
    | 7 => ![1542158901669,112751329145,20643686290,496065291]
    | 9 => ![1388166894703,109544939916,22466368639,582747639]
    | 10 => ![1541406588759,112735472639,20633614253,496347388]
    | 12 => ![1327493622029,108677068239,22009463216,659646724]
    | 13 => ![1562269939350,113175324329,20912895651,488527440]
    | 15 => ![2076291923856,111386166550,19776602675,520344051]
    | 16 => ![2837713171325,142811340867,40102845616,361401685]
    | 17 => ![1735939617733,111386166550,19776602675,520344051]
    | 18 => ![1531638232480,112529528270,20502854212,500008644]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,120166021308,19520712113,140361184,2767113,103142248,3829079,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 124642790, 124642790, 104083154, 62731061, 62731061, 62731061, 124642790, 62731061, 62731061, 62731061, 130376708, 62731061, 41274909, 91141026, 98079066, 137460021, 165603660],[5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 3139498, 3139498, 3790393, 6428698, 6428698, 6428698, 3139498, 6428698, 6428698, 6428698, 2986424, 6428698, 9872531, 4365826, 4043166, 2830838, 2311701]⟩,
⟨67524,120166036038,19520712113,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 124642790, 124642790, 104083154, 61423510, 61423510, 61423510, 124642790, 61423510, 61423510, 61423510, 130376708, 61423510, 40418738, 90631074, 98079066, 137356728, 165603660],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 3139498, 3139498, 3790393, 6567212, 6567212, 6567212, 3139498, 6567212, 6567212, 6567212, 2986424, 6567212, 10083530, 4391589, 4043166, 2833107, 2311701]⟩,
⟨67524,120166036038,19520712113,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 124642790, 124642790, 104083154, 61423510, 61423510, 61423510, 124642790, 61423510, 61423510, 61423510, 130376708, 61423510, 40418738, 90631074, 98079066, 137356728, 165603660],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 3139498, 3139498, 3790393, 6567212, 6567212, 6567212, 3139498, 6567212, 6567212, 6567212, 2986424, 6567212, 10083530, 4391589, 4043166, 2833107, 2311701]⟩,
⟨52162,111367396832,19772386622,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 126195939, 126195939, 105380114, 67028615, 67028615, 67028615, 126195939, 67028615, 67028615, 67028615, 131929857, 65560191, 52602098, 97887730, 98358633, 138826595, 165883227],[3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3096001, 3096001, 3745287, 6004865, 6004865, 6004865, 3096001, 6004865, 6004865, 6004865, 2952309, 6138183, 7700367, 4051256, 4031345, 2800821, 2307044]⟩,
⟨53724,112732338944,20639326018,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 131547279, 131547279, 109848759, 69870966, 69870966, 69870966, 131547279, 69870966, 69870966, 69870966, 137281197, 68219446, 55755601, 99321874, 99321874, 139207050, 166846468],[3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 2960712, 2960712, 3589875, 5746941, 5746941, 5746941, 2960712, 5746941, 5746941, 5746941, 2834766, 5896750, 7255827, 3990616, 3990616, 2792464, 2290999]⟩,
⟨51492,109526467570,22461721139,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 142796243, 142796243, 119242223, 75845825, 75845825, 75845825, 142796243, 75845825, 75845825, 75845825, 148530160, 73809421, 51956496, 96718794, 96718794, 138748706, 166555960],[3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 2713627, 2713627, 3290744, 5282512, 5282512, 5282512, 2713627, 5282512, 5282512, 5282512, 2596093, 5433346, 7802114, 4100682, 4100682, 2802532, 2295838]⟩,
⟨54930,112716484998,20629258322,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 131485119, 131485119, 109796852, 69837950, 69837950, 69837950, 131485119, 69837950, 69837950, 69837950, 137219037, 68188556, 55737039, 99310685, 99310685, 139204811, 166835279],[3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 2962078, 2962078, 3591680, 5749807, 5749807, 5749807, 2962078, 5749807, 5749807, 5749807, 2836131, 5899555, 7258216, 3991089, 3991089, 2792513, 2291186]⟩,
⟨51440,108658736061,22004882161,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 139976381, 139976381, 116887493, 74348063, 74348063, 74348063, 129133695, 74348063, 74348063, 74348063, 145710298, 72408140, 50459638, 94698049, 94698049, 138568116, 166432413],[3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 2775566, 2775566, 3356690, 5390457, 5390457, 5390457, 3013727, 5390457, 5390457, 5390457, 2649619, 5544921, 8038020, 4186125, 4186125, 2806498, 2297896]⟩,
⟨59598,113156265650,20908456043,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 133208745, 133208745, 111236168, 70753450, 70753450, 70753450, 133208745, 70753450, 70753450, 70753450, 138942663, 69045082, 56251754, 99620938, 99620938, 139266909, 166910480],[3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 2924218, 2924218, 3541623, 5676674, 5676674, 5676674, 2924218, 5676674, 5676674, 5676674, 2798271, 5821791, 7191983, 3977971, 3977971, 2791149, 2289933]⟩,
⟨49350,111367396832,19772398552,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 126195939, 126195939, 105380114, 67028615, 67028615, 67028615, 126195939, 67028615, 67028615, 67028615, 131929857, 65560191, 68933075, 98358633, 98358633, 140796852, 165883227],[3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3096001, 3096001, 3745287, 6004865, 6004865, 6004865, 3096001, 6004865, 6004865, 6004865, 2952309, 6138183, 5831960, 4031345, 4031345, 2757544, 2307044]⟩,
⟨29424,142787495752,40095444452,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 250671240, 250671240, 210134418, 133659221, 133659221, 133659221, 202924353, 133659221, 133659221, 133659221, 202924353, 127898642, 87717925, 118803426, 120939005, 143063158, 169507625],[1838628, 2230868, 1838628, 1838628, 2230868, 1838628, 1838628, 1838628, 1445339, 1445339, 1779239, 2914323, 2914323, 2914323, 1838628, 2914323, 2914323, 2914323, 1838628, 3048316, 4538761, 3303033, 3243225, 2707764, 2246673]⟩,
⟨50208,111367396832,19772391230,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 126195939, 126195939, 105380114, 67028615, 67028615, 67028615, 126195939, 67028615, 67028615, 67028615, 131929857, 65560191, 60536321, 98358633, 98358633, 139783822, 165883227],[3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3096001, 3096001, 3745287, 6004865, 6004865, 6004865, 3096001, 6004865, 6004865, 6004865, 2952309, 6138183, 6669520, 4031345, 4031345, 2779795, 2307044]⟩,
⟨47855,112510573891,20498535013,0,0,0,0,[126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 130678113, 130678113, 109122960, 69409311, 69409311, 69409311, 130678113, 69409311, 69409311, 69409311, 136412031, 67787529, 55496048, 99165424, 99165424, 139175736, 166690018],[3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 2979804, 2979804, 3615117, 5788723, 5788723, 5788723, 2979804, 5788723, 5788723, 5788723, 2853857, 5935964, 7289226, 3997231, 3997231, 2793152, 2293605]⟩,
⟨54277,111970417867,20155515121,0,0,0,0,[124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 128561073, 128561073, 107355123, 68284850, 68284850, 68284850, 128561073, 68284850, 68284850, 68284850, 134294991, 66735503, 54863851, 98784357, 98784357, 139099465, 166308951],[3145755, 3145755, 3145755, 3145755, 3145755, 3145755, 3145755, 3145755, 3029764, 3029764, 3676599, 5890812, 5890812, 5890812, 3029764, 5890812, 5890812, 5890812, 2900358, 6031477, 7377331, 4013344, 4013344, 2794827, 2299953]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_21_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_21_0_0 lg mn ≤ 104592263754967533 := by decide +kernel
theorem cert : Cert pk2_29_21_0_0 ![5000000000000,1490000000000,0,0] 104592263754967533 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_21_0_0 104592263754967533 ≤ 106917762076698724 := by decide +kernel
end pk2_29_21_0_0_v

namespace pk2_29_21_5_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227889250070,0,0,516634447],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![870066623558,133743193241,3265518204,123580140],
![0,0,0,0],
![0,0,0,0],
![0,0,0,3029049351],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9632899549,0,0],
![0,0,0,0],
![126111392018,357746099448,64962961957,0],
![4529399397157,0,0,0],
![39980647603178,0,0,0],
![0,1071496716381,63827745373,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![983821388820,99914228475,17016222941,614890700]
  | some i => match i.val with
    | 1 => ![448961411439,131273233198,17016222941,402054099]
    | 3 => ![414257554518,121246423897,19285043846,437450629]
    | 4 => ![414257554518,131273233198,17016222941,437450629]
    | 5 => ![1000601797436,98093625626,17348530528,600842599]
    | 7 => ![1081087536176,100380552683,18631517116,552610761]
    | 9 => ![982968506630,97592073820,18643456553,611408951]
    | 10 => ![1081214366398,100384151999,18633703766,552534607]
    | 12 => ![948797538184,96833979868,18046256103,635558236]
    | 13 => ![1112738033940,106013304524,19176983197,537133221]
    | 15 => ![1397528628148,98093625626,17348530528,600842599]
    | 16 => ![1982452282983,127880514833,29520844914,361401685]
    | 17 => ![1086642258487,99060415276,17830980395,580447378]
    | 18 => ![1070273590271,100073216016,18445148158,559091115]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131251251572,17012396243,140361184,2767113,103142248,3829079,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 125171801, 125171801, 104524905, 58283834, 58283834, 58283834, 125171801, 58283834, 58283834, 58283834, 125171801, 58283834, 41274909, 91141026, 94698049, 137460021, 165603660],[5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 3124683, 3124683, 3775029, 6930496, 6930496, 6930496, 3124683, 6930496, 6930496, 6930496, 3124683, 6930496, 9872531, 4365826, 4186125, 2830838, 2311701]⟩,
⟨67524,121226061675,19280850716,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 139174177, 139174177, 116217611, 56976283, 56976283, 56976283, 139174177, 56976283, 56976283, 56976283, 139174177, 56976283, 40418738, 90631074, 97218476, 137356728, 165603660],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 2793186, 2793186, 3375450, 7098751, 7098751, 7098751, 2793186, 7098751, 7098751, 7098751, 2793186, 7098751, 10083530, 4391589, 4079554, 2833107, 2311701]⟩,
⟨67524,131251251572,17012396243,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 125171801, 125171801, 104524905, 56976283, 56976283, 56976283, 125171801, 56976283, 56976283, 56976283, 125171801, 56976283, 40418738, 90631074, 94698049, 137356728, 165603660],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 3124683, 3124683, 3775029, 7098751, 7098751, 7098751, 3124683, 7098751, 7098751, 7098751, 3124683, 7098751, 10083530, 4391589, 4186125, 2833107, 2311701]⟩,
⟨52162,98077002753,17344706626,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 127222688, 127222688, 106237502, 67573961, 67573961, 67573961, 127222688, 67573961, 67573961, 67573961, 127222688, 63221037, 49262099, 95067208, 95067208, 138423639, 165972820],[3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3067246, 3067246, 3715468, 5955353, 5955353, 5955353, 3067246, 5955353, 5955353, 5955353, 3067246, 6378384, 8240322, 4170516, 4170516, 2809672, 2305552]⟩,
⟨53724,100363560454,18627481824,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 135140836, 135140836, 112849564, 71779666, 71779666, 71779666, 135140836, 71779666, 71779666, 71779666, 135140836, 67155823, 51247744, 96492475, 96492475, 138663198, 166497461],[3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 2881779, 2881779, 3485512, 5594963, 5594963, 5594963, 2881779, 5594963, 5594963, 5594963, 2881779, 5993316, 7913814, 4110252, 4110252, 2804410, 2296813]⟩,
⟨51492,97575531950,18639426482,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 135214523, 135214523, 112911096, 69817561, 69817561, 69817561, 135214523, 69817561, 69817561, 69817561, 135214523, 67192440, 48827072, 95639248, 96462228, 138371155, 166297664],[3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 2880161, 2880161, 3483372, 5751658, 5751658, 5751658, 2880161, 5751658, 5751658, 5751658, 2880161, 5989991, 8315651, 4146329, 4111530, 2810825, 2300141]⟩,
⟨54930,100367159189,18629670836,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 135154332, 135154332, 112860834, 71786834, 71786834, 71786834, 135154332, 71786834, 71786834, 71786834, 135154332, 67162529, 51250874, 96494904, 96494904, 138663575, 166497719],[3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 2881483, 2881483, 3485120, 5594392, 5594392, 5594392, 2881483, 5594392, 5594392, 5594392, 2881483, 5992707, 7913321, 4110149, 4110149, 2804402, 2296809]⟩,
⟨51440,96817560437,18042315136,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 131528809, 131528809, 109833335, 68530087, 68530087, 68530087, 131528809, 68530087, 68530087, 68530087, 131528809, 65360889, 47984048, 94698049, 94698049, 138269448, 166228083],[3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 2961118, 2961118, 3590411, 5868547, 5868547, 5868547, 2961118, 5868547, 5868547, 5868547, 2961118, 6158648, 8461628, 4186125, 4186125, 2813059, 2301300]⟩,
⟨59598,105995402563,19172823951,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 138507264, 138507264, 115660705, 73567736, 73567736, 73567736, 138507264, 73567736, 73567736, 73567736, 138507264, 68828710, 52028586, 97098432, 97098432, 138757403, 166561910],[3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 2807835, 2807835, 3391047, 5452590, 5452590, 5452590, 2807835, 5452590, 5452590, 5452590, 2807835, 5841435, 7790753, 4084630, 4084630, 2802341, 2295739]⟩,
⟨49350,98077002753,17344718557,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 127222688, 127222688, 106237502, 67573961, 67573961, 67573961, 127222688, 67573961, 67573961, 67573961, 127222688, 63221037, 59054591, 95067208, 95067208, 139605058, 165972820],[3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3067246, 3067246, 3715468, 5955353, 5955353, 5955353, 3067246, 5955353, 5955353, 5955353, 3067246, 6378384, 6840389, 4170516, 4170516, 2783722, 2305552]⟩,
⟨29424,127859081156,29515152820,0,0,0,0,[182192340, 182192340, 182192340, 170456466, 182192340, 170456466, 182192340, 182192340, 202345985, 170456466, 168969327, 107475515, 107475515, 107475515, 202345985, 107475515, 107475515, 107475515, 170456466, 100552246, 73485106, 108589402, 108589402, 141346034, 168332881],[2089088, 2089088, 2089088, 2230868, 2089088, 2230868, 2089088, 2089088, 1845615, 2230868, 2255639, 3672412, 3672412, 3672412, 1845615, 3672412, 3672412, 3672412, 2230868, 3938592, 5459169, 3633673, 3633673, 2745481, 2266240]⟩,
⟨50208,99043636258,17827083182,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 130200200, 130200200, 108723878, 69155459, 69155459, 69155459, 130200200, 69155459, 69155459, 69155459, 130200200, 64700660, 51384783, 95603161, 95603161, 138679731, 166508772],[3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 2990301, 2990301, 3628996, 5811770, 5811770, 5811770, 2990301, 5811770, 5811770, 5811770, 2990301, 6226445, 7892217, 4147854, 4147854, 2804047, 2296624]⟩,
⟨47855,100056273423,18441161294,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 133990632, 133990632, 111889084, 71168738, 71168738, 71168738, 133990632, 71168738, 71168738, 71168738, 133990632, 66584249, 50980954, 96285438, 96285438, 138631011, 166475441],[3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 2907044, 2907044, 3518916, 5643607, 5643607, 5643607, 2907044, 5643607, 5643607, 5643607, 2907044, 6045209, 7955860, 4119006, 4119006, 2805117, 2297180]⟩,
⟨47901,99897311560,17012451294,0,0,0,0,[104641724, 104641724, 104641724, 104641724, 104641724, 104641724, 104641724, 104641724, 125171801, 125171801, 104524905, 66484637, 66484637, 66484637, 125171801, 66484637, 66484637, 66484637, 125171801, 62201885, 48848114, 94698049, 94698049, 138373693, 165603660],[3770967, 3770967, 3770967, 3770967, 3770967, 3770967, 3770967, 3770967, 3124683, 3124683, 3775029, 6054253, 6054253, 6054253, 3124683, 6054253, 6054253, 6054253, 3124683, 6483038, 8312007, 4186125, 4186125, 2810769, 2311701]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_21_5_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_21_5_0 lg mn ≤ 97960363924266478 := by decide +kernel
theorem cert : Cert pk2_29_21_5_0 ![5000000000000,1490000000000,0,0] 97960363924266478 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_21_5_0 97960363924266478 ≤ 100239839508264382 := by decide +kernel
end pk2_29_21_5_0_v

namespace pk2_29_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789090677713,0,0,355137957],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![145967374798,86426224259,317417009,203292726],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1065063770],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7218739266,317447299,229950490],
![0,0,0,0],
![204768357123,385242669634,59570971269,1972175068],
![4191503838858,0,0,0],
![40402784017489,0,0,0],
![0,1068484305623,70467377643,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2067502215508,124119572770,23089450909,440662951]
  | some i => match i.val with
    | 1 => ![448961411439,125161198312,18399235018,402054256]
    | 3 => ![414257554518,125161198312,18399235018,437450629]
    | 4 => ![414257554518,125161198312,18399235018,437450629]
    | 5 => ![1829779928142,119870272456,20434616492,535503702]
    | 7 => ![2008805453508,123005051710,22433935872,455058609]
    | 9 => ![1815105241989,119680271524,25909544211,506508199]
    | 10 => ![2006927017339,122969393550,22412957339,455519426]
    | 12 => ![1704201682122,120130571710,25929636493,541187889]
    | 13 => ![2010902486176,123044875271,22457356108,454544322]
    | 15 => ![3065985354866,119752106154,20332657358,544758877]
    | 16 => ![4187698705846,148800401606,51681825685,361401685]
    | 17 => ![2594243085731,121430170871,21507644476,475401132]
    | 18 => ![2571369339069,122757704276,22288450417,458253701]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125140203825,18395184953,140361184,2767113,103142248,3829079,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 95391791, 95391791, 95391791, 61354200, 61354200, 61354200, 95391791, 61354200, 61354200, 61354200, 95391791, 58375513, 39196622, 84937980, 87322098, 137460021, 165603660],[4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4156792, 4156792, 4156792, 6575205, 6575205, 6575205, 4156792, 6575205, 6575205, 6575205, 4156792, 6918699, 10403645, 4697407, 4558758, 2830838, 2311701]⟩,
⟨67524,125140203825,18395184953,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 84428028, 87322098, 137356728, 165603660],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4271917, 4271917, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6575205, 4271917, 6918699, 10642971, 4727744, 4558758, 2833107, 2311701]⟩,
⟨67524,125140203825,18395184953,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 84428028, 87322098, 137356728, 165603660],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4271917, 4271917, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6575205, 4271917, 6918699, 10642971, 4727744, 4558758, 2833107, 2311701]⟩,
⟨52162,119850132492,20430294165,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 128074252, 128074252, 106948602, 68026299, 68026299, 68026299, 128074252, 68026299, 68026299, 68026299, 130033426, 64617814, 53795003, 89583198, 89583198, 139221249, 166879243],[3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3043398, 3043398, 3690737, 5914286, 5914286, 5914286, 3043398, 5914286, 5914286, 5914286, 2993965, 6234953, 7529934, 4444527, 4444527, 2792152, 2290454]⟩,
⟨53724,122984405457,22429286462,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 140413356, 140413356, 117252389, 74580184, 74580184, 74580184, 140413356, 74580184, 74580184, 74580184, 142372530, 70749516, 58211699, 91804237, 91804237, 139754103, 167243787],[2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2765967, 2765967, 3346471, 5371975, 5371975, 5371975, 2765967, 5371975, 5371975, 5371975, 2722934, 5676987, 6939778, 4332321, 4332321, 2780448, 2284381]⟩,
⟨51492,119660162247,25904340613,0,0,0,0,[125103835, 125103835, 125103835, 125103835, 125103835, 125103835, 125103835, 125103835, 135164452, 135164452, 135164452, 85973430, 85973430, 85973430, 135164452, 85973430, 85973430, 85973430, 135164452, 81408842, 53432969, 93417437, 95665281, 139177571, 166849361],[3126586, 3126586, 3126586, 3126586, 3126586, 3126586, 3126586, 3126586, 2881260, 2881260, 2881260, 4635809, 4635809, 4635809, 2881260, 4635809, 4635809, 4635809, 2881260, 4907353, 7581623, 4250822, 4145228, 2793112, 2290951]⟩,
⟨54930,122948753056,22408314031,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 140283884, 140283884, 117144274, 74511415, 74511415, 74511415, 140283884, 74511415, 74511415, 74511415, 142243058, 70685177, 58165356, 91780932, 91780932, 139748512, 167239962],[2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2768811, 2768811, 3349499, 5377450, 5377450, 5377450, 2768811, 5377450, 5377450, 5377450, 2725777, 5682110, 6945741, 4333498, 4333498, 2780571, 2284445]⟩,
⟨51440,120110389706,25924422301,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 127520553, 127520553, 127520553, 84128303, 84128303, 84128303, 127520553, 84128303, 84128303, 84128303, 127520553, 81470462, 50696888, 91787772, 95687602, 138847475, 166623532],[3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3058904, 3058904, 3058904, 4745574, 4745574, 4745574, 3058904, 4745574, 4745574, 4745574, 3058904, 4903687, 8000629, 4333152, 4144284, 2800362, 2294713]⟩,
⟨59598,123024222586,22452667059,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 140557898, 140557898, 117373090, 74656957, 74656957, 74656957, 140557898, 74656957, 74656957, 74656957, 142517072, 70821344, 58263437, 91830254, 91830254, 139760345, 167248057],[2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2762792, 2762792, 3343090, 5365862, 5365862, 5365862, 2762792, 5365862, 5365862, 5365862, 2719759, 5671268, 6933120, 4331006, 4331006, 2780311, 2284310]⟩,
⟨49350,119731985275,20328363428,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 127444994, 127444994, 106423139, 67692070, 67692070, 67692070, 127444994, 67692070, 67692070, 67692070, 129404168, 64305115, 84293145, 89469932, 89469932, 142900710, 167751494],[3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3061020, 3061020, 3709012, 5944630, 5944630, 5944630, 3061020, 5944630, 5944630, 5944630, 3007786, 6267063, 4735768, 4450250, 4450250, 2711332, 2275925]⟩,
⟨29424,148775589213,51672554429,0,0,0,0,[170456466, 206230076, 202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 170456466, 250671240, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 160449719, 111966681, 124295644, 124295644, 146239395, 171680598],[2230868, 1811399, 1838628, 2230868, 1838628, 1838628, 2230868, 1838628, 2230868, 1445339, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 1838628, 2397550, 3516217, 3149220, 3149220, 2637997, 2216079]⟩,
⟨50208,121409778972,21503153455,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 134696608, 134696608, 112478610, 71543747, 71543747, 71543747, 134696608, 71543747, 71543747, 71543747, 136655782, 67908678, 72654900, 90775222, 90775222, 141496609, 168435895],[2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2891537, 2891537, 3498413, 5613747, 5613747, 5613747, 2891537, 5613747, 5613747, 5613747, 2848503, 5924965, 5525273, 4384306, 4384306, 2742173, 2264524]⟩,
⟨47855,122737097971,22283842831,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 139515470, 139515470, 116502609, 74103274, 74103274, 74103274, 139515470, 74103274, 74103274, 74103274, 141474645, 70303328, 72090585, 91642617, 91642617, 141428527, 168389318],[2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2785690, 2785690, 3367469, 5409948, 5409948, 5409948, 2785690, 5409948, 5409948, 5409948, 2742656, 5712514, 5570206, 4340486, 4340486, 2743669, 2265300]⟩,
⟨60285,124098746513,23084633373,0,0,0,0,[142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 144458966, 144458966, 120630682, 76728999, 76728999, 76728999, 144458966, 76728999, 76728999, 76728999, 146418140, 72759911, 59659797, 92532447, 92532447, 139928809, 167363309],[2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 2677105, 2677105, 3251860, 5221404, 5221404, 5221404, 2677105, 5221404, 5221404, 5221404, 2634071, 5516912, 6770598, 4295531, 4295531, 2776610, 2282390]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_24_0_0 lg mn ≤ 111096308498403425 := by decide +kernel
theorem cert : Cert pk2_29_24_0_0 ![5000000000000,1490000000000,0,0] 111096308498403425 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_24_0_0 111096308498403425 ≤ 113489050158729360 := by decide +kernel
end pk2_29_24_0_0_v

namespace pk2_29_24_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789090677713,0,0,355137957],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![145967374798,86426224259,317417009,203292726],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1064535992],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7222647733,316691955,230028040],
![0,0,0,0],
![204768357123,335277258796,55481287365,2185178537],
![3028409943890,0,0,0],
![39866459935803,0,0,0],
![0,1143193175319,70041869106,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2067502215508,124119572770,23089450747,440662951]
  | some i => match i.val with
    | 1 => ![448961411439,125140584467,18403895330,402054383]
    | 3 => ![414257554518,125161287222,18399234949,437450629]
    | 4 => ![414257554518,125161287222,18399234949,437450629]
    | 5 => ![1829779928142,119870272456,20434616712,539222630]
    | 7 => ![2008805453508,123005051710,22433935823,455058609]
    | 9 => ![1816109823781,121342098351,25894864958,506194021]
    | 10 => ![2006927017339,122969393550,22412957313,455519426]
    | 12 => ![1704201682122,120130660620,25929636331,541187889]
    | 13 => ![2010902486176,123044875271,22457356414,454544322]
    | 15 => ![3065985354866,119752100279,20332657289,545287096]
    | 16 => ![3602750190213,168775122380,51681825523,297858763]
    | 17 => ![2594243085731,121430170871,21507644624,475401259]
    | 18 => ![2571369339069,122757704276,22288450638,458253701]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125119593310,18399844512,140361184,2767113,103142248,3829079,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 95391791, 95391791, 95391791, 61369477, 61369477, 61369477, 95391791, 61369477, 61369477, 61369477, 95391791, 58387489, 39196622, 80968007, 82783233, 132401847, 160592082],[4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4156792, 4156792, 4156792, 6573443, 6573443, 6573443, 4156792, 6573443, 6573443, 6573443, 4156792, 6917318, 10403645, 4933577, 4825591, 2941942, 2395178]⟩,
⟨67524,125140292721,18395184884,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58373196, 38340451, 80359434, 82778056, 132298554, 160586905],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4271917, 4271917, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6575205, 4271917, 6918997, 10642971, 4970213, 4825899, 2944211, 2395265]⟩,
⟨67524,125140292721,18395184884,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58373196, 38340451, 80359434, 82778056, 132298554, 160586905],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4271917, 4271917, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6575205, 4271917, 6918997, 10642971, 4970213, 4825899, 2944211, 2395265]⟩,
⟨52162,119850132492,20430294385,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 128074252, 128074252, 106948602, 68026299, 68026299, 68026299, 128074252, 68026299, 68026299, 68026299, 130028764, 64615497, 53795003, 85039152, 85039156, 134163075, 161862488],[3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3043398, 3043398, 3690737, 5914286, 5914286, 5914286, 3043398, 5914286, 5914286, 5914286, 2994067, 6235191, 7529934, 4691389, 4691389, 2903256, 2374017]⟩,
⟨53724,122984405457,22429286413,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 140413356, 140413356, 117252389, 74580184, 74580184, 74580184, 140413356, 74580184, 74580184, 74580184, 142367868, 70747199, 58211699, 87260190, 87260195, 134695929, 162227032],[2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2765967, 2765967, 3346471, 5371975, 5371975, 5371975, 2765967, 5371975, 5371975, 5371975, 2723036, 5677172, 6939778, 4561886, 4561885, 2891552, 2367945]⟩,
⟨51492,121321720677,25889663730,0,0,0,0,[125173061, 125173061, 125173061, 125173061, 125173061, 125173061, 125173061, 125173061, 135233678, 135233678, 135088799, 85925310, 85925310, 85925310, 135233678, 85925310, 85925310, 85925310, 135233678, 81361505, 53457748, 91104928, 91104932, 134122387, 161834652],[3124647, 3124647, 3124647, 3124647, 3124647, 3124647, 3124647, 3124647, 2879740, 2879740, 2882922, 4638672, 4638672, 4638672, 2879740, 4638672, 4638672, 4638672, 2879740, 4910169, 7578085, 4367650, 4367649, 2904150, 2374481]⟩,
⟨54930,122948753056,22408314005,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 140283884, 140283884, 117144274, 74511415, 74511415, 74511415, 140283884, 74511415, 74511415, 74511415, 142238396, 70682861, 58165356, 87236885, 87236890, 134690338, 162223207],[2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2768811, 2768811, 3349499, 5377450, 5377450, 5377450, 2768811, 5377450, 5377450, 5377450, 2725880, 5682294, 6945741, 4563063, 4563063, 2891675, 2368009]⟩,
⟨51440,120110478602,25924422139,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 127520553, 127520553, 127520553, 84128303, 84128303, 84128303, 127520553, 84128303, 84128303, 84128303, 127520553, 81468145, 50696888, 88262117, 91143560, 133789301, 161606777],[3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3058904, 3058904, 3058904, 4745574, 4745574, 4745574, 3058904, 4745574, 4745574, 4745574, 3058904, 4903825, 8000629, 4511268, 4365698, 2911466, 2378277]⟩,
⟨59598,123024222586,22452667364,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 140557898, 140557898, 117373090, 74656957, 74656957, 74656957, 140557898, 74656957, 74656957, 74656957, 142512410, 70819027, 58263437, 87286208, 87286213, 134702171, 162231302],[2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2762792, 2762792, 3343090, 5365862, 5365862, 5365862, 2762792, 5365862, 5365862, 5365862, 2719861, 5671452, 6933120, 4560571, 4560571, 2891415, 2367874]⟩,
⟨49350,119731979401,20328363359,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 127444994, 127444994, 106423139, 67692070, 67692070, 67692070, 127444994, 67692070, 67692070, 67692070, 129399506, 64302799, 84293145, 84925885, 84925890, 137842536, 162734739],[3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3061020, 3061020, 3709012, 5944630, 5944630, 5944630, 3061020, 5944630, 5944630, 5944630, 3007889, 6267301, 4735768, 4698127, 4698127, 2822436, 2359488]⟩,
⟨29424,168747083922,51672554267,0,0,0,0,[202924353, 248315005, 202924353, 202924353, 202924353, 202924353, 202924353, 248315005, 202924353, 202924353, 149301303, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 160447402, 97535551, 119751597, 119751602, 139440171, 165472731],[1838628, 1464747, 1838628, 1838628, 1838628, 1838628, 1838628, 1464747, 1838628, 1838628, 2583248, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 1838628, 2397588, 4066147, 3276479, 3276479, 2787343, 2313882]⟩,
⟨50208,121409778972,21503153603,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 134696608, 134696608, 112478610, 71543747, 71543747, 71543747, 134696608, 71543747, 71543747, 71543747, 136651120, 67906361, 72654900, 86231176, 86231180, 136438435, 163419140],[2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2891537, 2891537, 3498413, 5613747, 5613747, 5613747, 2891537, 5613747, 5613747, 5613747, 2848606, 5925175, 5525273, 4620476, 4620476, 2853277, 2348088]⟩,
⟨47855,122737097971,22283843052,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 139515470, 139515470, 116502609, 74103274, 74103274, 74103274, 139515470, 74103274, 74103274, 74103274, 141469983, 70301011, 72090585, 87098571, 87098576, 136370353, 163372563],[2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2785690, 2785690, 3367469, 5409948, 5409948, 5409948, 2785690, 5409948, 5409948, 5409948, 2742758, 5712699, 5570206, 4570051, 4570050, 2854773, 2348864]⟩,
⟨60285,124098746513,23084633211,0,0,0,0,[142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 144458966, 144458966, 120630682, 76728999, 76728999, 76728999, 144458966, 76728999, 76728999, 76728999, 146413478, 72757595, 59659797, 87988400, 87988405, 134870635, 162346554],[2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 2677105, 2677105, 3251860, 5221404, 5221404, 5221404, 2677105, 5221404, 5221404, 5221404, 2634173, 5517096, 6770598, 4525096, 4525096, 2887714, 2365954]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_24_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_24_16_0 lg mn ≤ 109250646870822956 := by decide +kernel
theorem cert : Cert pk2_29_24_16_0 ![5000000000000,1490000000000,0,0] 109250646870822956 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_24_16_0 109250646870822956 ≤ 111643388531148891 := by decide +kernel
end pk2_29_24_16_0_v

namespace pk2_29_24_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789090677713,0,0,355137957],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,55164755629,0,214329815],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047733786],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11729150270,0,266317919],
![0,0,0,0],
![257684531630,362298718979,51942962549,2402820491],
![2891982696576,0,0,0],
![40095938383409,0,0,0],
![0,1145335974590,73669138853,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2067502215508,124119572770,23089450890,440662951]
  | some i => match i.val with
    | 1 => ![448961418686,122751993862,18944399058,402054150]
    | 3 => ![414257565130,122751993862,18944399058,437451189]
    | 4 => ![414257565130,122751993862,18944399058,437451189]
    | 5 => ![1829779928142,119870320499,20434616855,570608777]
    | 7 => ![2008805453508,123005051710,22433935853,455058609]
    | 9 => ![1798018901596,119459032514,26159269726,511851176]
    | 10 => ![2006927017339,122969393550,22412957320,455519426]
    | 12 => ![1704201682122,119469241475,25929636474,541187889]
    | 13 => ![2010902486176,123044875271,22457356168,454544322]
    | 15 => ![3001394910334,120019682962,20332657339,579863716]
    | 16 => ![3580786800439,168831671004,51999237495,361401685]
    | 17 => ![2594243085731,121430170871,21507644767,475401459]
    | 18 => ![2571369339069,122757704276,22288450425,458253701]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122731388480,18940260945,140361184,2767113,103142248,3829079,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 62100784, 62100784, 62100784, 85331174, 62100784, 62100784, 62100784, 85331174, 58100425, 36900977, 76943832, 78748531, 132401847, 160586905],[4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 6493420, 6493420, 6493420, 4674017, 6493420, 6493420, 6493420, 4674017, 6954097, 11065507, 5206540, 5081672, 2941942, 2395265]⟩,
⟨67524,122731388480,18940260945,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 76335259, 78748531, 132298554, 160586905],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 6493420, 6493420, 6493420, 4816310, 6493420, 6493420, 6493420, 4816310, 6954097, 11332644, 5248647, 5081672, 2944211, 2395265]⟩,
⟨67524,122731388480,18940260945,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 76335259, 78748531, 132298554, 160586905],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 6493420, 6493420, 6493420, 4816310, 6493420, 6493420, 6493420, 4816310, 6954097, 11332644, 5248647, 5081672, 2944211, 2395265]⟩,
⟨52162,119850180528,20430294528,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 105312746, 66985804, 66985804, 66985804, 126115264, 66985804, 66985804, 66985804, 126115264, 62670765, 51499358, 80404006, 80404010, 134163075, 161862488],[3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3747630, 6008752, 6008752, 6008752, 3098260, 6008752, 6008752, 6008752, 3098260, 6434890, 7874160, 4967129, 4967129, 2903256, 2374017]⟩,
⟨53724,122984405457,22429286443,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 115616534, 73539689, 73539689, 73539689, 138454368, 73539689, 73539689, 73539689, 138454368, 68802467, 55916054, 82625044, 82625049, 134695929, 162227032],[2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 3392284, 5454823, 5454823, 5454823, 2808997, 5454823, 5454823, 5454823, 2808997, 5843818, 7235180, 4835002, 4835002, 2891552, 2367945]⟩,
⟨51492,119438958969,26154025795,0,0,0,0,[123926172, 123926172, 123926172, 123926172, 123926172, 123926172, 123926172, 123926172, 123926172, 123926172, 123926172, 85751549, 85751549, 85751549, 123926172, 85751549, 85751549, 85751549, 123926172, 80227674, 50715788, 86763508, 86763513, 134068541, 161797814],[3159567, 3159567, 3159567, 3159567, 3159567, 3159567, 3159567, 3159567, 3159567, 3159567, 3159567, 4649009, 4649009, 4649009, 3159567, 4649009, 4649009, 4649009, 3159567, 4979330, 7997650, 4588808, 4588808, 2905332, 2375095]⟩,
⟨54930,122948753056,22408314012,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 115508418, 73470920, 73470920, 73470920, 138324896, 73470920, 73470920, 73470920, 138324896, 68738128, 55869711, 82601739, 82601744, 134690338, 162223207],[2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 3395312, 5460299, 5460299, 5460299, 2811841, 5460299, 5460299, 5460299, 2811841, 5849659, 7241144, 4836388, 4836388, 2891675, 2368009]⟩,
⟨51440,119449166281,25924422282,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 84998798, 84998798, 84998798, 117459936, 84998798, 84998798, 84998798, 117459936, 79523413, 48401243, 85118312, 86508414, 133789301, 161606777],[3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 4693789, 4693789, 4693789, 3340658, 4693789, 4693789, 4693789, 3340658, 5028058, 8389387, 4686680, 4603984, 2911466, 2378277]⟩,
⟨59598,123024222586,22452667119,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 115737234, 73616462, 73616462, 73616462, 138598910, 73616462, 73616462, 73616462, 138598910, 68874295, 55967792, 82651062, 82651066, 134702171, 162231302],[2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 3388904, 5448710, 5448710, 5448710, 2805822, 5448710, 5448710, 5448710, 2805822, 5837297, 7228523, 4833454, 4833454, 2891415, 2367874]⟩,
⟨49350,119999518868,20328363409,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 104787283, 66651575, 66651575, 66651575, 125486006, 66651575, 66651575, 66651575, 125486006, 62358066, 80404006, 80290739, 80290744, 137650288, 162129117],[3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3765904, 6039096, 6039096, 6039096, 3115883, 6039096, 6039096, 6039096, 3115883, 6467000, 4967129, 4974966, 4974966, 2826659, 2369576]⟩,
⟨29424,168803623412,51989914975,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 202924353, 202924353, 202924353, 246801197, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 94698049, 115469063, 115469068, 139374799, 165428007],[2230868, 2230868, 2230868, 2230868, 1838628, 1838628, 1838628, 1477216, 1838628, 1838628, 2230868, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 2230868, 1838628, 2413767, 4186125, 3396414, 3396414, 2788779, 2314627]⟩,
⟨50208,121409778972,21503153746,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 110842755, 70503252, 70503252, 70503252, 132737620, 70503252, 70503252, 70503252, 132737620, 65961629, 70359255, 81596030, 81596034, 136438435, 163419140],[2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 3555306, 5696596, 5696596, 5696596, 2934566, 5696596, 5696596, 5696596, 2934566, 6101736, 5708061, 4896217, 4896217, 2853277, 2348088]⟩,
⟨47855,122737097971,22283842839,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 114866753, 73062779, 73062779, 73062779, 137556483, 73062779, 73062779, 73062779, 137556483, 68356279, 69794940, 82463425, 82463429, 136370353, 163372563],[2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 3415358, 5492796, 5492796, 5492796, 2828719, 5492796, 5492796, 5492796, 2828719, 5884327, 5753712, 4844616, 4844616, 2854773, 2348864]⟩,
⟨60285,124098746513,23084633354,0,0,0,0,[142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 118994827, 75688504, 75688504, 75688504, 142499978, 75688504, 75688504, 75688504, 142499978, 70812862, 57364152, 83353254, 83353259, 134870635, 162346554],[2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 3297673, 5293397, 5293397, 5293397, 2720134, 5293397, 5293397, 5293397, 2720134, 5671943, 7048840, 4791681, 4791681, 2887714, 2365954]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_24_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_24_24_0 lg mn ≤ 108201727596171255 := by decide +kernel
theorem cert : Cert pk2_29_24_24_0 ![5000000000000,1490000000000,0,0] 108201727596171255 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_24_24_0 108201727596171255 ≤ 110594469256497190 := by decide +kernel
end pk2_29_24_24_0_v

namespace pk2_29_24_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789090677713,0,0,355137957],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,55164755629,0,214329815],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047733786],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11729150270,0,266317919],
![0,0,0,0],
![257684531630,412033212239,59018117797,2002092497],
![4208301363121,0,0,0],
![40479037693517,0,0,0],
![0,1070854114004,71109931389,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2067502215508,124119572770,23089450625,440662951]
  | some i => match i.val with
    | 1 => ![448961418173,122751904952,18944399353,402054328]
    | 3 => ![414257554518,122751904952,18944399353,437450629]
    | 4 => ![414257554518,122751904952,18944399353,437450629]
    | 5 => ![1829779928142,119870332356,20434616458,570608777]
    | 7 => ![2008805453508,123005051710,22433935793,455058609]
    | 9 => ![1794715786334,119416253117,26207545956,512883963]
    | 10 => ![2006927017339,122969393550,22412957215,455519426]
    | 12 => ![1704201682122,119556064076,25929636209,541187889]
    | 13 => ![2010902486176,123044875271,22457356291,454544322]
    | 15 => ![3065985354866,120019682962,20332657074,579863716]
    | 16 => ![3416050872342,196335606451,61454276487,297858738]
    | 17 => ![2594243085731,121430170871,21507644461,475401204]
    | 18 => ![2571369339069,122757704276,22288450516,458253701]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122731299584,18940261240,140361184,2767113,103142248,3829079,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 62100784, 62100784, 62100784, 85331174, 62100784, 62100784, 62100784, 85331174, 58100425, 36900977, 83817478, 86608287, 137460021, 165603660],[4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 6493420, 6493420, 6493420, 4674017, 6493420, 6493420, 6493420, 4674017, 6954097, 11065507, 4764065, 4598042, 2830838, 2311701]⟩,
⟨67524,122731299584,18940261240,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 83307525, 86608287, 137356728, 165603660],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 6493420, 6493420, 6493420, 4816310, 6493420, 6493420, 6493420, 4816310, 6954097, 11332644, 4794402, 4598042, 2833107, 2311701]⟩,
⟨67524,122731299584,18940261240,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 83307525, 86608287, 137356728, 165603660],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 6493420, 6493420, 6493420, 4816310, 6493420, 6493420, 6493420, 4816310, 6954097, 11332644, 4794402, 4598042, 2833107, 2311701]⟩,
⟨52162,119850192383,20430294131,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 105312746, 66985804, 66985804, 66985804, 126115264, 66985804, 66985804, 66985804, 126115264, 62670765, 51499358, 88263765, 88263765, 139221249, 166879243],[3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3747630, 6008752, 6008752, 6008752, 3098260, 6008752, 6008752, 6008752, 3098260, 6434890, 7874160, 4511185, 4511185, 2792152, 2290454]⟩,
⟨53724,122984405457,22429286383,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 115616534, 73539689, 73539689, 73539689, 138454368, 73539689, 73539689, 73539689, 138454368, 68802467, 55916054, 90484804, 90484804, 139754103, 167243787],[2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 3392284, 5454823, 5454823, 5454823, 2808997, 5454823, 5454823, 5454823, 2808997, 5843818, 7235180, 4398978, 4398978, 2780448, 2284381]⟩,
⟨51492,119396186481,26202294228,0,0,0,0,[123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 85909802, 85909802, 85909802, 123698508, 85909802, 85909802, 85909802, 123698508, 80375733, 50634297, 91997321, 94676898, 139116883, 166807843],[3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 4639595, 4639595, 4639595, 3165943, 4639595, 4639595, 4639595, 3165943, 4969086, 8010493, 4322566, 4187194, 2794445, 2291643]⟩,
⟨54930,122948753056,22408313907,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 115508418, 73470920, 73470920, 73470920, 138324896, 73470920, 73470920, 73470920, 138324896, 68738128, 55869711, 90461499, 90461499, 139748512, 167239962],[2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 3395312, 5460299, 5460299, 5460299, 2811841, 5460299, 5460299, 5460299, 2811841, 5849659, 7241144, 4400156, 4400156, 2780571, 2284445]⟩,
⟨51440,119535974859,25924422017,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 84998798, 84998798, 84998798, 117459936, 84998798, 84998798, 84998798, 117459936, 79523413, 48401243, 90667269, 94368169, 138847475, 166623532],[3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 4693789, 4693789, 4693789, 3340658, 4693789, 4693789, 4693789, 3340658, 5028058, 8389387, 4389760, 4202791, 2800362, 2294713]⟩,
⟨59598,123024222586,22452667242,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 115737234, 73616462, 73616462, 73616462, 138598910, 73616462, 73616462, 73616462, 138598910, 68874295, 55967792, 90510822, 90510822, 139760345, 167248057],[2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 3388904, 5448710, 5448710, 5448710, 2805822, 5448710, 5448710, 5448710, 2805822, 5837297, 7228523, 4397664, 4397664, 2780311, 2284310]⟩,
⟨49350,119999518868,20328363144,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 104787283, 66651575, 66651575, 66651575, 125486006, 66651575, 66651575, 66651575, 125486006, 62358066, 81997500, 88150499, 88150499, 142900710, 167145872],[3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3765904, 6039096, 6039096, 6039096, 3115883, 6039096, 6039096, 6039096, 3115883, 6467000, 4872334, 4516907, 4516907, 2711332, 2286012]⟩,
⟨29424,196303116771,61443426908,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 201450634, 201450634, 201450634, 170456466, 201450634, 201450634, 201450634, 170456466, 188473750, 90633889, 115821887, 133832402, 143942650, 170109316],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 1838628, 1856432, 1856432, 1856432, 2230868, 1856432, 1856432, 1856432, 2230868, 2013204, 4391446, 3386533, 2910519, 2688446, 2236650]⟩,
⟨50208,121409778972,21503153440,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 110842755, 70503252, 70503252, 70503252, 132737620, 70503252, 70503252, 70503252, 132737620, 65961629, 70359255, 89455789, 89455789, 141496609, 168435895],[2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 3555306, 5696596, 5696596, 5696596, 2934566, 5696596, 5696596, 5696596, 2934566, 6101736, 5708061, 4450964, 4450964, 2742173, 2264524]⟩,
⟨47855,122737097971,22283842930,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 114866753, 73062779, 73062779, 73062779, 137556483, 73062779, 73062779, 73062779, 137556483, 68356279, 69794940, 90323185, 90323185, 141428527, 168389318],[2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 3415358, 5492796, 5492796, 5492796, 2828719, 5492796, 5492796, 5492796, 2828719, 5884327, 5753712, 4407143, 4407143, 2743669, 2265300]⟩,
⟨60285,124098746513,23084633089,0,0,0,0,[142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 118994827, 75688504, 75688504, 75688504, 142499978, 75688504, 75688504, 75688504, 142499978, 70812862, 57364152, 91213014, 91213014, 139928809, 167363309],[2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 3297673, 5293397, 5293397, 5293397, 2720134, 5293397, 5293397, 5293397, 2720134, 5671943, 7048840, 4362189, 4362189, 2776610, 2282390]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_24_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_24_8_0 lg mn ≤ 109996189569696420 := by decide +kernel
theorem cert : Cert pk2_29_24_8_0 ![5000000000000,1490000000000,0,0] 109996189569696420 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_24_8_0 109996189569696420 ≤ 112388931230022355 := by decide +kernel
end pk2_29_24_8_0_v

namespace pk2_29_25_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789090677713,0,0,355137957],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![145967374798,86426224259,317417009,203292726],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1065063770],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7218739266,317447299,229950490],
![0,0,0,0],
![204768357123,385242669634,59570971269,1972175068],
![4191503838858,0,0,0],
![40402784017489,0,0,0],
![0,1068484305623,70467377643,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1941586904349,121728734852,21683254199,471544307]
  | some i => match i.val with
    | 1 => ![448961411439,125161198312,18399235018,402054256]
    | 3 => ![414257554518,125161198312,18399235018,437450629]
    | 4 => ![414257554518,125161198312,18399235018,437450629]
    | 5 => ![1829779928142,119870272456,20434616492,535503702]
    | 7 => ![2008805453508,123005051710,22433935872,455058609]
    | 9 => ![1815105241989,119680271524,25909544211,506508199]
    | 10 => ![2006927017339,122969393550,22412957339,455519426]
    | 12 => ![1704201682122,120130571710,25929636493,541187889]
    | 13 => ![2010902486176,123044875271,22457356108,454544322]
    | 15 => ![2563813530409,119752106154,20332657358,544758877]
    | 16 => ![3342672909160,147231406221,48074239533,361401685]
    | 17 => ![2135226908652,121430170871,21507644476,475401132]
    | 18 => ![2101336485180,122757704276,22288450417,458253701]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125140203825,18395184953,140361184,2767113,103142248,3829079,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 95391791, 95391791, 95391791, 61354200, 61354200, 61354200, 95391791, 61354200, 61354200, 61354200, 95391791, 58375513, 39196622, 84937980, 87322098, 137460021, 165603660],[4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4156792, 4156792, 4156792, 6575205, 6575205, 6575205, 4156792, 6575205, 6575205, 6575205, 4156792, 6918699, 10403645, 4697407, 4558758, 2830838, 2311701]⟩,
⟨67524,125140203825,18395184953,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 84428028, 87322098, 137356728, 165603660],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4271917, 4271917, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6575205, 4271917, 6918699, 10642971, 4727744, 4558758, 2833107, 2311701]⟩,
⟨67524,125140203825,18395184953,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 84428028, 87322098, 137356728, 165603660],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4271917, 4271917, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6575205, 4271917, 6918699, 10642971, 4727744, 4558758, 2833107, 2311701]⟩,
⟨52162,119850132492,20430294165,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 115173298, 128074252, 106948602, 68026299, 68026299, 68026299, 128074252, 68026299, 68026299, 68026299, 130033426, 64617814, 53795003, 89583198, 89583198, 139221249, 166879243],[3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3404697, 3043398, 3690737, 5914286, 5914286, 5914286, 3043398, 5914286, 5914286, 5914286, 2993965, 6234953, 7529934, 4444527, 4444527, 2792152, 2290454]⟩,
⟨53724,122984405457,22429286462,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 140413356, 140413356, 117252389, 74580184, 74580184, 74580184, 140413356, 74580184, 74580184, 74580184, 142372530, 70749516, 58211699, 91804237, 91804237, 139754103, 167243787],[2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2765967, 2765967, 3346471, 5371975, 5371975, 5371975, 2765967, 5371975, 5371975, 5371975, 2722934, 5676987, 6939778, 4332321, 4332321, 2780448, 2284381]⟩,
⟨51492,119660162247,25904340613,0,0,0,0,[125103835, 125103835, 125103835, 125103835, 125103835, 125103835, 125103835, 125103835, 135164452, 135164452, 135164452, 85973430, 85973430, 85973430, 135164452, 85973430, 85973430, 85973430, 135164452, 81408842, 53432969, 93417437, 95665281, 139177571, 166849361],[3126586, 3126586, 3126586, 3126586, 3126586, 3126586, 3126586, 3126586, 2881260, 2881260, 2881260, 4635809, 4635809, 4635809, 2881260, 4635809, 4635809, 4635809, 2881260, 4907353, 7581623, 4250822, 4145228, 2793112, 2290951]⟩,
⟨54930,122948753056,22408314031,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 140283884, 140283884, 117144274, 74511415, 74511415, 74511415, 140283884, 74511415, 74511415, 74511415, 142243058, 70685177, 58165356, 91780932, 91780932, 139748512, 167239962],[2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2768811, 2768811, 3349499, 5377450, 5377450, 5377450, 2768811, 5377450, 5377450, 5377450, 2725777, 5682110, 6945741, 4333498, 4333498, 2780571, 2284445]⟩,
⟨51440,120110389706,25924422301,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 127520553, 127520553, 127520553, 84128303, 84128303, 84128303, 127520553, 84128303, 84128303, 84128303, 127520553, 81470462, 50696888, 91787772, 95687602, 138847475, 166623532],[3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3058904, 3058904, 3058904, 4745574, 4745574, 4745574, 3058904, 4745574, 4745574, 4745574, 3058904, 4903687, 8000629, 4333152, 4144284, 2800362, 2294713]⟩,
⟨59598,123024222586,22452667059,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 140557898, 140557898, 117373090, 74656957, 74656957, 74656957, 140557898, 74656957, 74656957, 74656957, 142517072, 70821344, 58263437, 91830254, 91830254, 139760345, 167248057],[2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2762792, 2762792, 3343090, 5365862, 5365862, 5365862, 2762792, 5365862, 5365862, 5365862, 2719759, 5671268, 6933120, 4331006, 4331006, 2780311, 2284310]⟩,
⟨49350,119731985275,20328363428,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 127444994, 127444994, 106423139, 67692070, 67692070, 67692070, 127444994, 67692070, 67692070, 67692070, 129404168, 64305115, 71904181, 89469932, 89469932, 141406038, 167751494],[3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3061020, 3061020, 3709012, 5944630, 5944630, 5944630, 3061020, 5944630, 5944630, 5944630, 3007786, 6267063, 5585048, 4450250, 4450250, 2744163, 2275925]⟩,
⟨29424,147206847232,48065550929,0,0,0,0,[170456466, 202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 170456466, 170456466, 202924353, 202924353, 158630590, 158630590, 158630590, 240450118, 158630590, 158630590, 158630590, 170456466, 149385632, 91119241, 115864143, 120287985, 143724247, 169959899],[2230868, 1838628, 2230868, 1838628, 2230868, 1838628, 1838628, 2230868, 2230868, 1838628, 1838628, 2427851, 2427851, 2427851, 1529530, 2427851, 2427851, 2427851, 2230868, 2581844, 4366926, 3385349, 3261457, 2693243, 2239139]⟩,
⟨50208,121409778972,21503153455,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 134696608, 134696608, 112478610, 71543747, 71543747, 71543747, 134696608, 71543747, 71543747, 71543747, 136655782, 67908678, 61330612, 90775222, 90775222, 140130385, 167501215],[2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2891537, 2891537, 3498413, 5613747, 5613747, 5613747, 2891537, 5613747, 5613747, 5613747, 2848503, 5924965, 6577925, 4384306, 4384306, 2772183, 2280093]⟩,
⟨47855,122737097971,22283842831,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 139515470, 139515470, 116502609, 74103274, 74103274, 74103274, 139515470, 74103274, 74103274, 74103274, 141474645, 70303328, 60494515, 91642617, 91642617, 140029514, 167432205],[2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2785690, 2785690, 3367469, 5409948, 5409948, 5409948, 2785690, 5409948, 5409948, 5409948, 2742656, 5712514, 6674341, 4340486, 4340486, 2774398, 2281243]⟩,
⟨54277,121708294733,21678695318,0,0,0,0,[133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 135780410, 135780410, 113383641, 72119406, 72119406, 72119406, 135780410, 72119406, 72119406, 72119406, 137739584, 68447254, 56553369, 90970306, 90970306, 139554033, 167106912],[2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 2867731, 2867731, 3466938, 5567911, 5567911, 5567911, 2867731, 5567911, 5567911, 5567911, 2824697, 5876068, 7153171, 4374451, 4374451, 2784842, 2286661]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_25_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_0_0 lg mn ≤ 108833286673140494 := by decide +kernel
theorem cert : Cert pk2_29_25_0_0 ![5000000000000,1490000000000,0,0] 108833286673140494 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_0_0 108833286673140494 ≤ 111158784994871685 := by decide +kernel
end pk2_29_25_0_0_v

namespace pk2_29_25_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789090677713,0,0,355137957],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![145967374798,86426224259,317417009,203292726],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1064535992],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7222647733,316691955,230028040],
![0,0,0,0],
![204768357123,335277258796,55481287365,2185178537],
![3028409943890,0,0,0],
![39866459935803,0,0,0],
![0,1143193175319,70041869106,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1941586904349,121728734852,21683254376,471544307]
  | some i => match i.val with
    | 1 => ![448961411439,125140584467,18403895330,402054383]
    | 3 => ![414257554518,125161287222,18399234949,437450629]
    | 4 => ![414257554518,125161287222,18399234949,437450629]
    | 5 => ![1829779928142,119870272456,20434616712,539222630]
    | 7 => ![2008805453508,123005051710,22433935823,455058609]
    | 9 => ![1815105260967,121334553768,25909544468,506508199]
    | 10 => ![2006927017339,122969393550,22412957313,455519426]
    | 12 => ![1704201682122,120130660620,25929636331,541187889]
    | 13 => ![2010902486176,123044875271,22457356414,454544322]
    | 15 => ![2563813530409,119752100279,20332657289,545287096]
    | 16 => ![3342672909160,160267156410,48074239690,361401685]
    | 17 => ![2135226908652,121430170871,21507644624,475401259]
    | 18 => ![2101336485180,122757704276,22288450638,458253701]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125119593310,18399844512,140361184,2767113,103142248,3829079,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 95391791, 95391791, 95391791, 61369477, 61369477, 61369477, 95391791, 61369477, 61369477, 61369477, 95391791, 58387489, 39196622, 80968007, 82783233, 132401847, 160592082],[4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4156792, 4156792, 4156792, 6573443, 6573443, 6573443, 4156792, 6573443, 6573443, 6573443, 4156792, 6917318, 10403645, 4933577, 4825591, 2941942, 2395178]⟩,
⟨67524,125140292721,18395184884,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58373196, 38340451, 80359434, 82778056, 132298554, 160586905],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4271917, 4271917, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6575205, 4271917, 6918997, 10642971, 4970213, 4825899, 2944211, 2395265]⟩,
⟨67524,125140292721,18395184884,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58373196, 38340451, 80359434, 82778056, 132298554, 160586905],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4271917, 4271917, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6575205, 4271917, 6918997, 10642971, 4970213, 4825899, 2944211, 2395265]⟩,
⟨52162,119850132492,20430294385,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 128074252, 128074252, 106948602, 68026299, 68026299, 68026299, 128074252, 68026299, 68026299, 68026299, 130028764, 64615497, 53795003, 85039152, 85039156, 134163075, 161862488],[3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3043398, 3043398, 3690737, 5914286, 5914286, 5914286, 3043398, 5914286, 5914286, 5914286, 2994067, 6235191, 7529934, 4691389, 4691389, 2903256, 2374017]⟩,
⟨53724,122984405457,22429286413,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 140413356, 140413356, 117252389, 74580184, 74580184, 74580184, 140413356, 74580184, 74580184, 74580184, 142367868, 70747199, 58211699, 87260190, 87260195, 134695929, 162227032],[2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2765967, 2765967, 3346471, 5371975, 5371975, 5371975, 2765967, 5371975, 5371975, 5371975, 2723036, 5677172, 6939778, 4561886, 4561885, 2891552, 2367945]⟩,
⟨51492,121314177313,25904340870,0,0,0,0,[125103835, 125103835, 125103835, 125103835, 125103835, 125103835, 125103835, 125103835, 135164452, 135164452, 135164452, 85973430, 85973430, 85973430, 135164452, 85973430, 85973430, 85973430, 135164452, 81406525, 53432969, 91087315, 91121240, 134119397, 161832606],[3126586, 3126586, 3126586, 3126586, 3126586, 3126586, 3126586, 3126586, 2881260, 2881260, 2881260, 4635809, 4635809, 4635809, 2881260, 4635809, 4635809, 4635809, 2881260, 4907490, 7581623, 4368539, 4366826, 2904215, 2374515]⟩,
⟨54930,122948753056,22408314005,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 140283884, 140283884, 117144274, 74511415, 74511415, 74511415, 140283884, 74511415, 74511415, 74511415, 142238396, 70682861, 58165356, 87236885, 87236890, 134690338, 162223207],[2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2768811, 2768811, 3349499, 5377450, 5377450, 5377450, 2768811, 5377450, 5377450, 5377450, 2725880, 5682294, 6945741, 4563063, 4563063, 2891675, 2368009]⟩,
⟨51440,120110478602,25924422139,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 127520553, 127520553, 127520553, 84128303, 84128303, 84128303, 127520553, 84128303, 84128303, 84128303, 127520553, 81468145, 50696888, 88262117, 91143560, 133789301, 161606777],[3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3058904, 3058904, 3058904, 4745574, 4745574, 4745574, 3058904, 4745574, 4745574, 4745574, 3058904, 4903825, 8000629, 4511268, 4365698, 2911466, 2378277]⟩,
⟨59598,123024222586,22452667364,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 140557898, 140557898, 117373090, 74656957, 74656957, 74656957, 140557898, 74656957, 74656957, 74656957, 142512410, 70819027, 58263437, 87286208, 87286213, 134702171, 162231302],[2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2762792, 2762792, 3343090, 5365862, 5365862, 5365862, 2762792, 5365862, 5365862, 5365862, 2719861, 5671452, 6933120, 4560571, 4560571, 2891415, 2367874]⟩,
⟨49350,119731979401,20328363359,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 127444994, 127444994, 106423139, 67692070, 67692070, 67692070, 127444994, 67692070, 67692070, 67692070, 129399506, 64302799, 71904181, 84925885, 84925890, 136347864, 162734739],[3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3061020, 3061020, 3709012, 5944630, 5944630, 5944630, 3061020, 5944630, 5944630, 5944630, 3007889, 6267301, 5585048, 4698127, 4698127, 2855267, 2359488]⟩,
⟨29424,160240492050,48065551086,0,0,0,0,[230389501, 230389501, 170456466, 230389501, 230389501, 230389501, 170456466, 202924353, 170456466, 202924353, 202924353, 158630590, 158630590, 158630590, 202924353, 158630590, 158630590, 158630590, 202924353, 149383315, 91119241, 115743939, 115743944, 138666073, 164943144],[1612399, 1612399, 2230868, 1612399, 1612399, 1612399, 2230868, 1838628, 2230868, 1838628, 1838628, 2427851, 2427851, 2427851, 1838628, 2427851, 2427851, 2427851, 1838628, 2581882, 4366926, 3388716, 3388716, 2804347, 2322703]⟩,
⟨50208,121409778972,21503153603,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 134696608, 134696608, 112478610, 71543747, 71543747, 71543747, 134696608, 71543747, 71543747, 71543747, 136651120, 67906361, 61330612, 86231176, 86231180, 135072211, 162484460],[2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2891537, 2891537, 3498413, 5613747, 5613747, 5613747, 2891537, 5613747, 5613747, 5613747, 2848606, 5925175, 6577925, 4620476, 4620476, 2883287, 2363657]⟩,
⟨47855,122737097971,22283843052,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 139515470, 139515470, 116502609, 74103274, 74103274, 74103274, 129133695, 74103274, 74103274, 74103274, 141469983, 70301011, 60494515, 87098571, 87098576, 134971340, 162415450],[2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2785690, 2785690, 3367469, 5409948, 5409948, 5409948, 3013727, 5409948, 5409948, 5409948, 2742758, 5712699, 6674341, 4570051, 4570050, 2885502, 2364807]⟩,
⟨54277,121708294733,21678695495,0,0,0,0,[133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 135780410, 135780410, 113383641, 72119406, 72119406, 72119406, 135780410, 72119406, 72119406, 72119406, 137734922, 68444938, 56553369, 86426260, 86426265, 134495859, 162090157],[2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 2867731, 2867731, 3466938, 5567911, 5567911, 5567911, 2867731, 5567911, 5567911, 5567911, 2824800, 5876278, 7153171, 4608871, 4608871, 2895946, 2370225]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_25_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_16_0 lg mn ≤ 106987625024100000 := by decide +kernel
theorem cert : Cert pk2_29_25_16_0 ![5000000000000,1490000000000,0,0] 106987625024100000 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_16_0 106987625024100000 ≤ 109313123345831191 := by decide +kernel
end pk2_29_25_16_0_v

namespace pk2_29_25_1_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789090677713,0,0,355137957],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![145967374798,86426224259,317417009,203292726],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1075072578],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7218739266,317447299,231636459],
![0,0,0,0],
![204768357123,385242669634,59570971269,1960480290],
![4191503838858,0,0,0],
![40402784017489,0,0,0],
![0,1068484305623,70467377643,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1807959129641,119772705841,20190926007,547615307]
  | some i => match i.val with
    | 1 => ![448961411439,125161198312,18399235018,402054256]
    | 3 => ![414257554518,125161198312,18399235018,437450629]
    | 4 => ![414257554518,125161198312,18399235018,437450629]
    | 5 => ![1829779928142,119870272456,20434616492,529600553]
    | 7 => ![2008805453508,123005051710,22433935872,455058609]
    | 9 => ![1794715786334,119626386716,26207546027,512883963]
    | 10 => ![2006927017339,122969393550,22412957339,455519426]
    | 12 => ![1704201682122,120130571710,25929636493,541187889]
    | 13 => ![2010902486176,123044875271,22457356108,454544322]
    | 15 => ![2334765221497,119752106154,20332657358,534750443]
    | 16 => ![3096712583682,147231406221,44662473262,361401685]
    | 17 => ![1925862275783,121430170871,21507644476,475401132]
    | 18 => ![1877088171431,120504065934,22541509303,487363084]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125140203825,18395184953,140361184,2767113,103142248,3829079,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 95391791, 95391791, 95391791, 61354200, 61354200, 61354200, 95391791, 61354200, 61354200, 61354200, 95391791, 58375513, 39196622, 84937980, 87322098, 137460021, 165603660],[4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4156792, 4156792, 4156792, 6575205, 6575205, 6575205, 4156792, 6575205, 6575205, 6575205, 4156792, 6918699, 10403645, 4697407, 4558758, 2830838, 2311701]⟩,
⟨67524,125140203825,18395184953,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 84428028, 87322098, 137356728, 165603660],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4271917, 4271917, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6575205, 4271917, 6918699, 10642971, 4727744, 4558758, 2833107, 2311701]⟩,
⟨67524,125140203825,18395184953,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 84428028, 87322098, 137356728, 165603660],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4271917, 4271917, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6575205, 4271917, 6918699, 10642971, 4727744, 4558758, 2833107, 2311701]⟩,
⟨52162,119850132492,20430294165,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 128074252, 128074252, 106948602, 68026299, 68026299, 68026299, 128074252, 68026299, 68026299, 68026299, 130033426, 64617814, 53795003, 89583198, 89583198, 139221249, 166879243],[3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3043398, 3043398, 3690737, 5914286, 5914286, 5914286, 3043398, 5914286, 5914286, 5914286, 2993965, 6234953, 7529934, 4444527, 4444527, 2792152, 2290454]⟩,
⟨53724,122984405457,22429286462,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 140413356, 140413356, 117252389, 74580184, 74580184, 74580184, 140413356, 74580184, 74580184, 74580184, 142372530, 70749516, 58211699, 91804237, 91804237, 139754103, 167243787],[2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2765967, 2765967, 3346471, 5371975, 5371975, 5371975, 2765967, 5371975, 5371975, 5371975, 2722934, 5676987, 6939778, 4332321, 4332321, 2780448, 2284381]⟩,
⟨51492,119606286142,26202294299,0,0,0,0,[123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 133759125, 133759125, 133759125, 86950297, 86950297, 86950297, 133759125, 86950297, 86950297, 86950297, 133759125, 82322782, 52929942, 93117824, 95996331, 139116883, 166807843],[3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 2912129, 2912129, 2912129, 4577697, 4577697, 4577697, 2912129, 4577697, 4577697, 4577697, 2912129, 4852983, 7653442, 4265958, 4131230, 2794445, 2291643]⟩,
⟨54930,122948753056,22408314031,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 140283884, 140283884, 117144274, 74511415, 74511415, 74511415, 140283884, 74511415, 74511415, 74511415, 142243058, 70685177, 58165356, 91780932, 91780932, 139748512, 167239962],[2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2768811, 2768811, 3349499, 5377450, 5377450, 5377450, 2768811, 5377450, 5377450, 5377450, 2725777, 5682110, 6945741, 4333498, 4333498, 2780571, 2284445]⟩,
⟨51440,120110389706,25924422301,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 127520553, 127520553, 127520553, 84128303, 84128303, 84128303, 127520553, 84128303, 84128303, 84128303, 127520553, 81470462, 50696888, 91787772, 95687602, 138847475, 166623532],[3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3058904, 3058904, 3058904, 4745574, 4745574, 4745574, 3058904, 4745574, 4745574, 4745574, 3058904, 4903687, 8000629, 4333152, 4144284, 2800362, 2294713]⟩,
⟨59598,123024222586,22452667059,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 140557898, 140557898, 117373090, 74656957, 74656957, 74656957, 140557898, 74656957, 74656957, 74656957, 142517072, 70821344, 58263437, 91830254, 91830254, 139760345, 167248057],[2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2762792, 2762792, 3343090, 5365862, 5365862, 5365862, 2762792, 5365862, 5365862, 5365862, 2719759, 5671268, 6933120, 4331006, 4331006, 2780311, 2284310]⟩,
⟨49350,119731985275,20328363428,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 127444994, 127444994, 106423139, 67692070, 67692070, 67692070, 127444994, 67692070, 67692070, 67692070, 129404168, 64305115, 66253382, 89469932, 89469932, 140724295, 167751494],[3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3061020, 3061020, 3709012, 5944630, 5944630, 5944630, 3061020, 5944630, 5944630, 5944630, 3007786, 6267063, 6075248, 4450250, 4450250, 2759137, 2275925]⟩,
⟨29424,147206847232,44654335684,0,0,0,0,[170456466, 202924353, 170456466, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 146945235, 202924353, 147446621, 147446621, 147446621, 223497609, 147446621, 147446621, 147446621, 202924353, 138922104, 85051209, 112249900, 116497863, 142992167, 169459057],[2230868, 1838628, 2230868, 2230868, 1838628, 1838628, 1838628, 1838628, 1838628, 2622493, 1838628, 2614142, 2614142, 2614142, 1669167, 2614142, 2614142, 2614142, 1838628, 2798723, 4690672, 3506368, 3367602, 2709323, 2247482]⟩,
⟨50208,121409778972,21503153455,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 134696608, 134696608, 112478610, 71543747, 71543747, 71543747, 134696608, 71543747, 71543747, 71543747, 136655782, 67908678, 56165429, 90775222, 90775222, 139507230, 167074892],[2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2891537, 2891537, 3498413, 5613747, 5613747, 5613747, 2891537, 5613747, 5613747, 5613747, 2848503, 5924965, 7203091, 4384306, 4384306, 2785871, 2287195]⟩,
⟨47855,120483823608,22536860846,0,0,0,0,[129375925, 129375925, 129375925, 129375925, 129375925, 129375925, 129375925, 129375925, 139436542, 139436542, 117806785, 74932816, 74932816, 74932816, 139436542, 74932816, 74932816, 74932816, 139436542, 71079433, 54962134, 91923740, 91923740, 139362058, 166975575],[3008407, 3008407, 3008407, 3008407, 3008407, 3008407, 3008407, 3008407, 2787423, 2787423, 3330945, 5345683, 5345683, 5345683, 2787423, 5345683, 5345683, 5345683, 2787423, 5650718, 7363299, 4326283, 4326283, 2789059, 2288849]⟩,
⟨47901,119752581635,20186641623,0,0,0,0,[124611290, 124611290, 124611290, 124611290, 124611290, 124611290, 124611290, 124611290, 126570278, 126570278, 105692706, 67227467, 67227467, 67227467, 126570278, 67227467, 67227467, 67227467, 128529452, 63870440, 53256666, 89312483, 89312483, 139156301, 166834810],[3140380, 3140380, 3140380, 3140380, 3140380, 3140380, 3140380, 3140380, 3085517, 3085517, 3734415, 5986811, 5986811, 5986811, 3085517, 5986811, 5986811, 5986811, 3030649, 6311698, 7606795, 4458204, 4458204, 2793579, 2291194]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_25_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_1_0 lg mn ≤ 107319729730759559 := by decide +kernel
theorem cert : Cert pk2_29_25_1_0 ![5000000000000,1490000000000,0,0] 107319729730759559 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_1_0 107319729730759559 ≤ 109599205314757463 := by decide +kernel
end pk2_29_25_1_0_v

namespace pk2_29_25_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789090677713,0,0,355137957],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,55164755629,0,214329815],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047733786],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11729150270,0,266317919],
![0,0,0,0],
![257684531630,362298718979,51942962549,2402820491],
![2891982696576,0,0,0],
![40095938383409,0,0,0],
![0,1145335974590,73669138853,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1941586904349,121728734852,21683254519,471544307]
  | some i => match i.val with
    | 1 => ![448961418686,122751993862,18944399058,402054150]
    | 3 => ![414257565130,122751993862,18944399058,437451189]
    | 4 => ![414257565130,122751993862,18944399058,437451189]
    | 5 => ![1829779928142,119870320499,20434616855,570608777]
    | 7 => ![2008805453508,123005051710,22433935853,455058609]
    | 9 => ![1794715786334,119416253117,26107127713,512883963]
    | 10 => ![2006927017339,122969393550,22412957320,455519426]
    | 12 => ![1704201682122,119469241475,25929636474,541187889]
    | 13 => ![2010902486176,123044875271,22457356168,454544322]
    | 15 => ![2563813530409,120019682962,20332657339,579863716]
    | 16 => ![3255913221813,161329149617,49172999762,361401685]
    | 17 => ![2135226908652,121430170871,21507644767,475401459]
    | 18 => ![1995778191747,122757704276,22288450425,458253701]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122731388480,18940260945,140361184,2767113,103142248,3829079,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 62100784, 62100784, 62100784, 85331174, 62100784, 62100784, 62100784, 85331174, 58100425, 36900977, 76943832, 78748531, 132401847, 160586905],[4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 6493420, 6493420, 6493420, 4674017, 6493420, 6493420, 6493420, 4674017, 6954097, 11065507, 5206540, 5081672, 2941942, 2395265]⟩,
⟨67524,122731388480,18940260945,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 76335259, 78748531, 132298554, 160586905],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 6493420, 6493420, 6493420, 4816310, 6493420, 6493420, 6493420, 4816310, 6954097, 11332644, 5248647, 5081672, 2944211, 2395265]⟩,
⟨67524,122731388480,18940260945,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 76335259, 78748531, 132298554, 160586905],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 6493420, 6493420, 6493420, 4816310, 6493420, 6493420, 6493420, 4816310, 6954097, 11332644, 5248647, 5081672, 2944211, 2395265]⟩,
⟨52162,119850180528,20430294528,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 105312746, 66985804, 66985804, 66985804, 126115264, 66985804, 66985804, 66985804, 126115264, 62670765, 51499358, 80404006, 80404010, 134163075, 161862488],[3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3747630, 6008752, 6008752, 6008752, 3098260, 6008752, 6008752, 6008752, 3098260, 6434890, 7874160, 4967129, 4967129, 2903256, 2374017]⟩,
⟨53724,122984405457,22429286443,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 115616534, 73539689, 73539689, 73539689, 138454368, 73539689, 73539689, 73539689, 138454368, 68802467, 55916054, 82625044, 82625049, 134695929, 162227032],[2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 3392284, 5454823, 5454823, 5454823, 2808997, 5454823, 5454823, 5454823, 2808997, 5843818, 7235180, 4835002, 4835002, 2891552, 2367945]⟩,
⟨51492,119396186481,26101892203,0,0,0,0,[123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 85580625, 85580625, 85580625, 123698508, 85580625, 85580625, 85580625, 123698508, 80067760, 50634297, 86705584, 86705588, 134058709, 161791088],[3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 4659177, 4659177, 4659177, 3165943, 4659177, 4659177, 4659177, 3165943, 4990394, 8010493, 4592254, 4592254, 2905548, 2375207]⟩,
⟨54930,122948753056,22408314012,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 115508418, 73470920, 73470920, 73470920, 138324896, 73470920, 73470920, 73470920, 138324896, 68738128, 55869711, 82601739, 82601744, 134690338, 162223207],[2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 3395312, 5460299, 5460299, 5460299, 2811841, 5460299, 5460299, 5460299, 2811841, 5849659, 7241144, 4836388, 4836388, 2891675, 2368009]⟩,
⟨51440,119449166281,25924422282,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 84998798, 84998798, 84998798, 117459936, 84998798, 84998798, 84998798, 117459936, 79523413, 48401243, 85118312, 86508414, 133789301, 161606777],[3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 4693789, 4693789, 4693789, 3340658, 4693789, 4693789, 4693789, 3340658, 5028058, 8389387, 4686680, 4603984, 2911466, 2378277]⟩,
⟨59598,123024222586,22452667119,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 115737234, 73616462, 73616462, 73616462, 138598910, 73616462, 73616462, 73616462, 138598910, 68874295, 55967792, 82651062, 82651066, 134702171, 162231302],[2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 3388904, 5448710, 5448710, 5448710, 2805822, 5448710, 5448710, 5448710, 2805822, 5837297, 7228523, 4833454, 4833454, 2891415, 2367874]⟩,
⟨49350,119999518868,20328363409,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 104787283, 66651575, 66651575, 66651575, 125486006, 66651575, 66651575, 66651575, 125486006, 62358066, 69608536, 80290739, 80290744, 136347864, 162129117],[3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3765904, 6039096, 6039096, 6039096, 3115883, 6039096, 6039096, 6039096, 3115883, 6467000, 5770635, 4974966, 4974966, 2855267, 2369576]⟩,
⟨29424,161302313738,49164133701,0,0,0,0,[202924353, 170456466, 202924353, 224409691, 202924353, 224409691, 170456466, 224409691, 202924353, 202924353, 202924353, 161191895, 161191895, 161191895, 202924353, 161191895, 129133695, 161191895, 202924353, 150808365, 86683165, 112329403, 112329407, 138407840, 164766478],[1838628, 2230868, 1838628, 1661654, 1838628, 1661654, 2230868, 1661654, 1838628, 1838628, 1838628, 2385187, 2385187, 2385187, 1838628, 2385187, 3013727, 2385187, 1838628, 2558145, 4593588, 3503603, 3503602, 2810019, 2325646]⟩,
⟨50208,121409778972,21503153746,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 110842755, 70503252, 70503252, 70503252, 132737620, 70503252, 70503252, 70503252, 132737620, 65961629, 59034967, 81596030, 81596034, 135072211, 162484460],[2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 3555306, 5696596, 5696596, 5696596, 2934566, 5696596, 5696596, 5696596, 2934566, 6101736, 6842652, 4896217, 4896217, 2883287, 2363657]⟩,
⟨47855,122737097971,22283842839,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 114866753, 73062779, 73062779, 73062779, 137556483, 73062779, 73062779, 73062779, 137556483, 68356279, 55594663, 82463425, 82463429, 134657154, 162200505],[2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 3415358, 5492796, 5492796, 5492796, 2828719, 5492796, 5492796, 5492796, 2828719, 5884327, 7276537, 4844616, 4844616, 2892403, 2368387]⟩,
⟨54277,121708294733,21678695638,0,0,0,0,[133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 111747785, 71078911, 71078911, 71078911, 133821422, 71078911, 71078911, 71078911, 133821422, 66500205, 54257724, 81791114, 81791119, 134495859, 162090157],[2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 3523830, 5650759, 5650759, 5650759, 2910760, 5650759, 5650759, 5650759, 2910760, 6052839, 7463870, 4884612, 4884611, 2895946, 2370225]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_25_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_24_0 lg mn ≤ 105938705801145297 := by decide +kernel
theorem cert : Cert pk2_29_25_24_0 ![5000000000000,1490000000000,0,0] 105938705801145297 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_24_0 105938705801145297 ≤ 108264204122876488 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789090677713,0,0,355137957],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,55164755629,0,214329815],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047733786],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11729150270,0,268003887],
![0,0,0,0],
![257684531630,362298718979,51942962549,2401134522],
![2891982696576,0,0,0],
![40095938383409,0,0,0],
![0,1145335974590,73669138853,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1807959129641,120227377462,20190925988,592728948]
  | some i => match i.val with
    | 1 => ![448961418686,122751993862,18944399058,402054150]
    | 3 => ![414257565130,122751993862,18944399058,437451189]
    | 4 => ![414257565130,122751993862,18944399058,437451189]
    | 5 => ![1829779928142,119870320499,20434616855,570608777]
    | 7 => ![2008805453508,123005051710,22433935853,455058609]
    | 9 => ![1794715786334,119416253117,26207546008,512883963]
    | 10 => ![2006927017339,122969393550,22412957320,455519426]
    | 12 => ![1704201682122,119469241475,25929636474,541187889]
    | 13 => ![2010902486176,123044875271,22457356168,454544322]
    | 15 => ![2334765221497,120019682962,20332657339,579863646]
    | 16 => ![3026503373017,151715874546,45551629929,361401685]
    | 17 => ![1925862275783,121430170871,21507644767,475401459]
    | 18 => ![1874799639464,120460615337,22546388687,487924360]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122731388480,18940260945,140361184,2767113,103142248,3829079,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 62100784, 62100784, 62100784, 85331174, 62100784, 62100784, 62100784, 85331174, 58100425, 36900977, 76943832, 78748531, 132401847, 160586905],[4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 6493420, 6493420, 6493420, 4674017, 6493420, 6493420, 6493420, 4674017, 6954097, 11065507, 5206540, 5081672, 2941942, 2395265]⟩,
⟨67524,122731388480,18940260945,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 76335259, 78748531, 132298554, 160586905],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 6493420, 6493420, 6493420, 4816310, 6493420, 6493420, 6493420, 4816310, 6954097, 11332644, 5248647, 5081672, 2944211, 2395265]⟩,
⟨67524,122731388480,18940260945,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 76335259, 78748531, 132298554, 160586905],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 6493420, 6493420, 6493420, 4816310, 6493420, 6493420, 6493420, 4816310, 6954097, 11332644, 5248647, 5081672, 2944211, 2395265]⟩,
⟨52162,119850180528,20430294528,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 105312746, 66985804, 66985804, 66985804, 126115264, 66985804, 66985804, 66985804, 126115264, 62670765, 51499358, 80404006, 80404010, 134163075, 161862488],[3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3747630, 6008752, 6008752, 6008752, 3098260, 6008752, 6008752, 6008752, 3098260, 6434890, 7874160, 4967129, 4967129, 2903256, 2374017]⟩,
⟨53724,122984405457,22429286443,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 115616534, 73539689, 73539689, 73539689, 138454368, 73539689, 73539689, 73539689, 138454368, 68802467, 55916054, 82625044, 82625049, 134695929, 162227032],[2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 3392284, 5454823, 5454823, 5454823, 2808997, 5454823, 5454823, 5454823, 2808997, 5843818, 7235180, 4835002, 4835002, 2891552, 2367945]⟩,
⟨51492,119396186481,26202294280,0,0,0,0,[123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 85909802, 85909802, 85909802, 123698508, 85909802, 85909802, 85909802, 123698508, 80375733, 50634297, 86705584, 86817143, 134058709, 161791088],[3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 4639595, 4639595, 4639595, 3165943, 4639595, 4639595, 4639595, 3165943, 4969086, 8010493, 4592254, 4585618, 2905548, 2375207]⟩,
⟨54930,122948753056,22408314012,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 115508418, 73470920, 73470920, 73470920, 138324896, 73470920, 73470920, 73470920, 138324896, 68738128, 55869711, 82601739, 82601744, 134690338, 162223207],[2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 3395312, 5460299, 5460299, 5460299, 2811841, 5460299, 5460299, 5460299, 2811841, 5849659, 7241144, 4836388, 4836388, 2891675, 2368009]⟩,
⟨51440,119449166281,25924422282,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 84998798, 84998798, 84998798, 117459936, 84998798, 84998798, 84998798, 117459936, 79523413, 48401243, 85118312, 86508414, 133789301, 161606777],[3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 4693789, 4693789, 4693789, 3340658, 4693789, 4693789, 4693789, 3340658, 5028058, 8389387, 4686680, 4603984, 2911466, 2378277]⟩,
⟨59598,123024222586,22452667119,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 115737234, 73616462, 73616462, 73616462, 138598910, 73616462, 73616462, 73616462, 138598910, 68874295, 55967792, 82651062, 82651066, 134702171, 162231302],[2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 3388904, 5448710, 5448710, 5448710, 2805822, 5448710, 5448710, 5448710, 2805822, 5837297, 7228523, 4833454, 4833454, 2891415, 2367874]⟩,
⟨49350,119999518868,20328363409,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 104787283, 66651575, 66651575, 66651575, 125486006, 66651575, 66651575, 66651575, 125486006, 62358066, 63957737, 80290739, 80290744, 135666121, 162129117],[3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3765904, 6039096, 6039096, 6039096, 3115883, 6039096, 6039096, 6039096, 3115883, 6467000, 6302734, 4974966, 4974966, 2870241, 2369576]⟩,
⟨29424,151690591282,45543348745,0,0,0,0,[202924353, 170456466, 208597913, 208597913, 202924353, 208597913, 170456466, 208597913, 202924353, 202924353, 202924353, 149320834, 149320834, 149320834, 202924353, 149320834, 146945235, 149320834, 202924353, 139702005, 81023449, 108306432, 108306437, 137725021, 164299338],[1838628, 2230868, 1791895, 1791895, 1838628, 1791895, 2230868, 1791895, 1838628, 1838628, 1838628, 2582923, 2582923, 2582923, 1838628, 2582923, 2622493, 2582923, 1838628, 2781592, 4930279, 3643514, 3643514, 2825017, 2333427]⟩,
⟨50208,121409778972,21503153746,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 110842755, 70503252, 70503252, 70503252, 132737620, 70503252, 70503252, 70503252, 132737620, 65961629, 53869784, 81596030, 81596034, 134449056, 162058137],[2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 3555306, 5696596, 5696596, 5696596, 2934566, 5696596, 5696596, 5696596, 2934566, 6101736, 7519257, 4896217, 4896217, 2896974, 2370758]⟩,
⟨47855,120440380029,22541739442,0,0,0,0,[129218196, 129218196, 129218196, 129218196, 129218196, 129218196, 129218196, 129218196, 129218196, 129218196, 116196076, 73908315, 73908315, 73908315, 129218196, 73908315, 73908315, 73908315, 129218196, 69147348, 52610031, 82749968, 82749972, 134297072, 161954160],[3011871, 3011871, 3011871, 3011871, 3011871, 3011871, 3011871, 3011871, 3011871, 3011871, 3376053, 5425471, 5425471, 5425471, 3011871, 5425471, 5425471, 5425471, 3011871, 5812506, 7699117, 4827570, 4827570, 2900313, 2372490]⟩,
⟨47901,120207179823,20186641604,0,0,0,0,[124611290, 124611290, 124611290, 124611290, 124611290, 124611290, 124611290, 124611290, 124611290, 124611290, 104056850, 66186972, 66186972, 66186972, 124611290, 66186972, 66186972, 66186972, 124611290, 61923391, 50961021, 80133290, 80133295, 134098127, 161818055],[3140380, 3140380, 3140380, 3140380, 3140380, 3140380, 3140380, 3140380, 3140380, 3140380, 3791307, 6081277, 6081277, 6081277, 3140380, 6081277, 6081277, 6081277, 3140380, 6511636, 7959002, 4985860, 4985860, 2904683, 2374757]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_25_25_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_25_0 lg mn ≤ 104427538611712857 := by decide +kernel
theorem cert : Cert pk2_29_25_25_0 ![5000000000000,1490000000000,0,0] 104427538611712857 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_25_0 104427538611712857 ≤ 106707014195710761 := by decide +kernel
end pk2_29_25_25_0_v

namespace pk2_29_25_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789090677713,0,0,355137957],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,55164755629,0,214329815],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047733786],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11729150270,0,266317919],
![0,0,0,0],
![257684531630,412033212239,59018117797,2002092497],
![4208301363122,0,0,0],
![40479037693516,0,0,0],
![0,1070854114004,71109931389,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1941586904349,121728734852,21683254254,471544307]
  | some i => match i.val with
    | 1 => ![448961418172,122751904952,18944399353,402054328]
    | 3 => ![414257554518,122751904952,18944399353,437450629]
    | 4 => ![414257554518,122751904952,18944399353,437450629]
    | 5 => ![1829779928142,119870332356,20434616458,570608777]
    | 7 => ![2008805453508,123005051710,22433935793,455058609]
    | 9 => ![1794715786334,119416253117,26207545956,512883963]
    | 10 => ![2006927017339,122969393550,22412957215,455519426]
    | 12 => ![1704201682122,119556064076,25929636209,541187889]
    | 13 => ![2010902486176,123044875271,22457356291,454544322]
    | 15 => ![2563813530409,120019682962,20332657074,579863716]
    | 16 => ![3355374756935,160682674252,47913377009,361401685]
    | 17 => ![2135226908652,121430170871,21507644461,475401204]
    | 18 => ![1995778191747,122757704276,22288450516,458253701]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122731299584,18940261240,140361184,2767113,103142248,3829079,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 62100784, 62100784, 62100784, 85331174, 62100784, 62100784, 62100784, 85331174, 58100425, 36900977, 83817478, 86608287, 137460021, 165603660],[4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 6493420, 6493420, 6493420, 4674017, 6493420, 6493420, 6493420, 4674017, 6954097, 11065507, 4764065, 4598042, 2830838, 2311701]⟩,
⟨67524,122731299584,18940261240,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 83307525, 86608287, 137356728, 165603660],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 6493420, 6493420, 6493420, 4816310, 6493420, 6493420, 6493420, 4816310, 6954097, 11332644, 4794402, 4598042, 2833107, 2311701]⟩,
⟨67524,122731299584,18940261240,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 83307525, 86608287, 137356728, 165603660],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 6493420, 6493420, 6493420, 4816310, 6493420, 6493420, 6493420, 4816310, 6954097, 11332644, 4794402, 4598042, 2833107, 2311701]⟩,
⟨52162,119850192383,20430294131,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 105312746, 66985804, 66985804, 66985804, 126115264, 66985804, 66985804, 66985804, 126115264, 62670765, 51499358, 88263765, 88263765, 139221249, 166879243],[3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3747630, 6008752, 6008752, 6008752, 3098260, 6008752, 6008752, 6008752, 3098260, 6434890, 7874160, 4511185, 4511185, 2792152, 2290454]⟩,
⟨53724,122984405457,22429286383,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 115616534, 73539689, 73539689, 73539689, 138454368, 73539689, 73539689, 73539689, 138454368, 68802467, 55916054, 90484804, 90484804, 139754103, 167243787],[2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 3392284, 5454823, 5454823, 5454823, 2808997, 5454823, 5454823, 5454823, 2808997, 5843818, 7235180, 4398978, 4398978, 2780448, 2284381]⟩,
⟨51492,119396186481,26202294228,0,0,0,0,[123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 85909802, 85909802, 85909802, 123698508, 85909802, 85909802, 85909802, 123698508, 80375733, 50634297, 91997321, 94676898, 139116883, 166807843],[3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 4639595, 4639595, 4639595, 3165943, 4639595, 4639595, 4639595, 3165943, 4969086, 8010493, 4322566, 4187194, 2794445, 2291643]⟩,
⟨54930,122948753056,22408313907,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 115508418, 73470920, 73470920, 73470920, 138324896, 73470920, 73470920, 73470920, 138324896, 68738128, 55869711, 90461499, 90461499, 139748512, 167239962],[2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 3395312, 5460299, 5460299, 5460299, 2811841, 5460299, 5460299, 5460299, 2811841, 5849659, 7241144, 4400156, 4400156, 2780571, 2284445]⟩,
⟨51440,119535974859,25924422017,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 84998798, 84998798, 84998798, 117459936, 84998798, 84998798, 84998798, 117459936, 79523413, 48401243, 90667269, 94368169, 138847475, 166623532],[3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 4693789, 4693789, 4693789, 3340658, 4693789, 4693789, 4693789, 3340658, 5028058, 8389387, 4389760, 4202791, 2800362, 2294713]⟩,
⟨59598,123024222586,22452667242,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 115737234, 73616462, 73616462, 73616462, 138598910, 73616462, 73616462, 73616462, 138598910, 68874295, 55967792, 90510822, 90510822, 139760345, 167248057],[2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 3388904, 5448710, 5448710, 5448710, 2805822, 5448710, 5448710, 5448710, 2805822, 5837297, 7228523, 4397664, 4397664, 2780311, 2284310]⟩,
⟨49350,119999518868,20328363144,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 104787283, 66651575, 66651575, 66651575, 125486006, 66651575, 66651575, 66651575, 125486006, 62358066, 69608536, 88150499, 88150499, 141406038, 167145872],[3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3765904, 6039096, 6039096, 6039096, 3115883, 6039096, 6039096, 6039096, 3115883, 6467000, 5770635, 4516907, 4516907, 2744163, 2286012]⟩,
⟨29424,160655942783,47904714385,0,0,0,0,[170456466, 202924353, 231264966, 231264966, 231264966, 170456466, 231264966, 231264966, 231264966, 170456466, 202924353, 157062778, 157062778, 157062778, 202924353, 157062778, 157062778, 157062778, 202924353, 146945235, 89136963, 114930287, 118789851, 143762053, 169985763],[2230868, 1838628, 1605188, 1605188, 1605188, 2230868, 1605188, 1605188, 1605188, 2230868, 1838628, 2453966, 2453966, 2453966, 1838628, 2453966, 2453966, 2453966, 1838628, 2622493, 4467071, 3413148, 3303413, 2692412, 2238708]⟩,
⟨50208,121409778972,21503153440,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 110842755, 70503252, 70503252, 70503252, 132737620, 70503252, 70503252, 70503252, 132737620, 65961629, 59034967, 89455789, 89455789, 140130385, 167501215],[2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 3555306, 5696596, 5696596, 5696596, 2934566, 5696596, 5696596, 5696596, 2934566, 6101736, 6842652, 4450964, 4450964, 2772183, 2280093]⟩,
⟨47855,122737097971,22283842930,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 114866753, 73062779, 73062779, 73062779, 137556483, 73062779, 73062779, 73062779, 137556483, 68356279, 55594663, 90323185, 90323185, 139715328, 167217260],[2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 3415358, 5492796, 5492796, 5492796, 2828719, 5492796, 5492796, 5492796, 2828719, 5884327, 7276537, 4407143, 4407143, 2781300, 2284823]⟩,
⟨54277,121708294733,21678695373,0,0,0,0,[133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 111747785, 71078911, 71078911, 71078911, 133821422, 71078911, 71078911, 71078911, 133821422, 66500205, 54257724, 89650874, 89650874, 139554033, 167106912],[2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 3523830, 5650759, 5650759, 5650759, 2910760, 5650759, 5650759, 5650759, 2910760, 6052839, 7463870, 4441108, 4441108, 2784842, 2286661]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_25_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_8_0 lg mn ≤ 107733167736098926 := by decide +kernel
theorem cert : Cert pk2_29_25_8_0 ![5000000000000,1490000000000,0,0] 107733167736098926 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_8_0 107733167736098926 ≤ 110058666057830117 := by decide +kernel
end pk2_29_25_8_0_v

namespace pk2_29_28_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227889250070,0,0,516634447],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![180541094378,83550081587,0,259140027],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1339513567],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12912155782,0,303213037],
![0,0,0,0],
![638344864895,406431959176,60728938312,1622857021],
![4080813975500,0,0,0],
![40606525081138,0,0,0],
![0,1069724712074,71062045244,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1152007417293,102864456745,22326697915,518183516]
  | some i => match i.val with
    | 1 => ![448961423623,130101025024,17281464686,402054099]
    | 3 => ![414257557146,120161287825,19530583785,437450908]
    | 4 => ![414257557146,130101025026,17281464612,437450908]
    | 5 => ![1000601797436,98404162773,17557020193,608534161]
    | 7 => ![1081087536176,100380552683,18631517124,552610908]
    | 9 => ![982968506630,97592014033,18643456561,622406728]
    | 10 => ![1081214366398,100384151999,18633703734,552534607]
    | 12 => ![948797538184,96833979868,18046256111,649290397]
    | 13 => ![1112738033940,101482515991,20134576515,537133221]
    | 15 => ![2231203507729,98404162773,17557020193,594284448]
    | 16 => ![2456849228164,137843363919,47446285416,297858738]
    | 17 => ![1885968777780,99060415276,17830980088,580446960]
    | 18 => ![1761434970365,105049223314,21024899462,488224928]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130079232718,17277595149,140361184,2767113,103142248,3829079,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 91194348, 91194348, 89062538, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 81944126, 86661483, 137460021, 165603660],[5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 4363132, 4363132, 4470831, 8021899, 8021899, 8021899, 4363132, 8021899, 8021899, 8021899, 4363132, 8397497, 11065507, 4875509, 4594878, 2830838, 2311701]⟩,
⟨67524,120141100861,19526350999,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 81434173, 89160024, 137356728, 165603660],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 4549611, 4549611, 4549611, 8369623, 8369623, 8369623, 4549611, 8369623, 8369623, 8369623, 4549611, 8760576, 11332644, 4905846, 4465906, 2833107, 2311701]⟩,
⟨67524,130079232720,17277595075,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 81434173, 86661483, 137356728, 165603660],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 4549611, 4549611, 4549611, 8369623, 8369623, 8369623, 4549611, 8369623, 8369623, 8369623, 4549611, 8760576, 11332644, 4905846, 4594878, 2833107, 2311701]⟩,
⟨52162,98387489746,17553162619,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 108355769, 108355769, 90482652, 57552875, 57552875, 57552875, 108355769, 57552875, 57552875, 57552875, 108355769, 53845479, 44888167, 86701458, 86967597, 138423639, 165909774],[3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3641799, 3641799, 4399087, 7024555, 7024555, 7024555, 3641799, 7024555, 7024555, 7024555, 3641799, 7522728, 9062354, 4592500, 4576667, 2809672, 2306602]⟩,
⟨53724,100363560454,18627481832,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 96020232, 61075139, 61075139, 61075139, 114987192, 61075139, 61075139, 61075139, 114987192, 57140849, 46873812, 87884148, 88161253, 138663198, 166497461],[3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 4130219, 6607385, 6607385, 6607385, 3411169, 6607385, 6607385, 6607385, 3411169, 7077574, 8670284, 4530363, 4516364, 2804410, 2296813]⟩,
⟨51492,97575472173,18639426490,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 115060878, 115060878, 96081764, 61114277, 61114277, 61114277, 115060878, 61114277, 61114277, 61114277, 115060878, 57177466, 44453140, 86442347, 88174516, 138371155, 166297664],[3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3408607, 3408607, 4127618, 6602872, 6602872, 6602872, 3408607, 6602872, 6602872, 6602872, 3408607, 7072863, 9152176, 4607914, 4515694, 2810825, 2300141]⟩,
⟨54930,100367159189,18629670804,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 96031502, 61082307, 61082307, 61082307, 115000688, 61082307, 61082307, 61082307, 115000688, 57147555, 46876942, 87886012, 88163682, 138663575, 166497719],[3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 4129743, 6606558, 6606558, 6606558, 3410700, 6606558, 6606558, 6606558, 3410700, 7076712, 8669691, 4530269, 4516241, 2804402, 2296809]⟩,
⟨51440,96817560437,18042315144,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 111375164, 111375164, 93004003, 59156619, 59156619, 59156619, 111375164, 59156619, 59156619, 59156619, 111375164, 55345915, 43610116, 85940224, 87511088, 138269448, 166228083],[3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3536789, 3536789, 4271708, 6828624, 6828624, 6828624, 3536789, 6828624, 6828624, 6828624, 3536789, 7308546, 9331954, 4637785, 4549210, 2813059, 2301300]⟩,
⟨59598,101465345786,20130262611,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 124263552, 124263552, 103766471, 66002255, 66002255, 66002255, 124263552, 66002255, 66002255, 66002255, 124263552, 61750574, 47654654, 88349233, 89830998, 138757403, 166561910],[3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3150119, 3150119, 3802685, 6098048, 6098048, 6098048, 3150119, 6098048, 6098048, 6098048, 3150119, 6529496, 8522353, 4506867, 4432008, 2802341, 2295739]⟩,
⟨49350,98387489746,17553174550,0,0,0,0,[107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 108355769, 108355769, 90482652, 57552875, 57552875, 57552875, 108355769, 57552875, 57552875, 57552875, 108355769, 53845479, 75248062, 86967597, 86967597, 142086421, 165909774],[3668414, 3668414, 3668414, 3668414, 3668414, 3668414, 3668414, 3668414, 3641799, 3641799, 4399087, 7024555, 7024555, 7024555, 3641799, 7024555, 7024555, 7024555, 3641799, 7522728, 5323871, 4576667, 4576667, 2729218, 2306602]⟩,
⟨29424,137820321168,47437698231,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 155531625, 155531625, 155531625, 202924353, 155531625, 155531625, 155531625, 170456466, 145512714, 80814916, 108100156, 120171506, 142758036, 169298881],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 1838628, 1838628, 2479470, 2479470, 2479470, 1838628, 2479470, 2479470, 2479470, 2230868, 2653959, 4942685, 3650688, 3264719, 2714466, 2250150]⟩,
⟨50208,99043636258,17827082875,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 91894547, 58450932, 58450932, 58450932, 110046556, 58450932, 58450932, 58450932, 110046556, 53372965, 66730851, 87271938, 87271938, 141058859, 166214115],[3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 4327758, 6910001, 6910001, 6910001, 3582996, 6910001, 6910001, 6910001, 3582996, 7590190, 6031899, 4561292, 4561292, 2751789, 2301533]⟩,
⟨47855,105031477060,21020495949,0,0,0,0,[129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 129758317, 129758317, 108354883, 68920786, 68920786, 68920786, 129758317, 68920786, 68920786, 68920786, 129758317, 64481101, 63658505, 90820055, 90820055, 140688194, 167882831],[3013727, 3013727, 3013727, 3013727, 3013727, 3013727, 3013727, 3013727, 3000007, 3000007, 3641829, 5833076, 5833076, 5833076, 3000007, 5833076, 5833076, 5833076, 3000007, 6248991, 6333461, 4382041, 4382041, 2759930, 2273737]⟩,
⟨60285,102847063347,22322003569,0,0,0,0,[122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 137792565, 137792565, 115063894, 73188157, 73188157, 73188157, 137792565, 73188157, 73188157, 73188157, 137792565, 68473580, 48623460, 88926274, 92266220, 138874285, 166641873],[3198656, 3198656, 3198656, 3198656, 3198656, 3198656, 3198656, 3198656, 2823533, 2823533, 3408502, 5482813, 5482813, 5482813, 2823533, 5482813, 5482813, 5482813, 2823533, 5873677, 8350908, 4477715, 4308981, 2799773, 2294407]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_28_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_28_12_0 lg mn ≤ 99786072086939126 := by decide +kernel
theorem cert : Cert pk2_29_28_12_0 ![5000000000000,1490000000000,0,0] 99786072086939126 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_28_12_0 99786072086939126 ≤ 102178813747265061 := by decide +kernel
end pk2_29_28_12_0_v

namespace pk2_29_28_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227889250070,0,0,516634447],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![522570413189,109738015170,1953469860,169202127],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1209689723],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8107705059,0,203936891],
![0,0,0,0],
![389366746376,384030081382,61221013431,1805770320],
![4191503838858,0,0,0],
![40402784017489,0,0,0],
![0,1070743107008,68484608978,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1152007417293,102864456745,22326698025,518183516]
  | some i => match i.val with
    | 1 => ![448961411439,129518145774,17413356233,402054099]
    | 3 => ![414257554518,119621705085,19652678089,437450814]
    | 4 => ![414257554518,129518145774,17413356233,437450814]
    | 5 => ![1000601797436,98208462836,17724666793,606385866]
    | 7 => ![1081087536176,100380552683,18631517250,552611326]
    | 9 => ![982968506630,97592014033,18643456565,618166431]
    | 10 => ![1081214366398,100384151999,18633703840,552534660]
    | 12 => ![948797538184,96833991793,18046256221,640997521]
    | 13 => ![1112738033940,101482515991,20134576744,537133221]
    | 15 => ![2226182703335,98208462836,17724666793,598416633]
    | 16 => ![2761029401354,137843363919,43594028760,297858738]
    | 17 => ![1885968777780,99060415276,17830980397,593046201]
    | 18 => ![1761434970365,105049223314,21024899573,488224928]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129496447608,17409465395,140361184,2767113,103142248,3829079,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 119525262, 119525262, 99809755, 54538404, 54538404, 54538404, 119525262, 54538404, 54538404, 54538404, 119525262, 54538404, 39196622, 84937980, 89524751, 137460021, 165603660],[5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 3282817, 3282817, 3969987, 7423796, 7423796, 7423796, 3282817, 7423796, 7423796, 7423796, 3282817, 7423796, 10403645, 4697407, 4447480, 2830838, 2311701]⟩,
⟨67524,119601605267,19648425584,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 123882262, 123882262, 111350432, 52960399, 52960399, 52960399, 123882262, 52960399, 52960399, 52960399, 123882262, 52960399, 38340451, 84428028, 92012408, 137356728, 165603660],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 3160797, 3160797, 3537650, 7649094, 7649094, 7649094, 3160797, 7649094, 7649094, 7649094, 3160797, 7649094, 10642971, 4727744, 4321804, 2833107, 2311701]⟩,
⟨67524,129496447608,17409465395,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 119525262, 119525262, 99809755, 52960399, 52960399, 52960399, 119525262, 52960399, 52960399, 52960399, 119525262, 52960399, 38340451, 84428028, 89524751, 137356728, 165603660],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 3282817, 3282817, 3969987, 7649094, 7649094, 7649094, 3282817, 7649094, 7649094, 7649094, 3282817, 7649094, 10642971, 4727744, 4447480, 2833107, 2311701]⟩,
⟨52162,98191821415,17720782143,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 121446564, 121446564, 101414141, 64506002, 64506002, 64506002, 121446564, 64506002, 64506002, 64506002, 121446564, 60350708, 47183812, 89695312, 89870585, 138423639, 165949494],[3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3229010, 3229010, 3902149, 6246434, 6246434, 6246434, 3229010, 6246434, 6246434, 6246434, 3229010, 6690924, 8611554, 4438863, 4430009, 2809672, 2305940]⟩,
⟨53724,100363560454,18627481958,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 127043329, 127043329, 106087729, 67478710, 67478710, 67478710, 127043329, 67478710, 67478710, 67478710, 127043329, 63131922, 49169457, 90878003, 90878003, 138663198, 166497461],[3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3072269, 3072269, 3720677, 5964001, 5964001, 5964001, 3072269, 5964001, 5964001, 5964001, 3072269, 6387535, 8256364, 4379114, 4379114, 2804410, 2296813]⟩,
⟨51492,97575472173,18639426494,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 127117016, 127117016, 106149261, 67517849, 67517849, 67517849, 127117016, 67517849, 67517849, 67517849, 127117016, 63168539, 46748785, 89436202, 90891266, 138371155, 166297664],[3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3070206, 3070206, 3718537, 5960448, 5960448, 5960448, 3070206, 5960448, 5960448, 5960448, 3070206, 6383775, 8693970, 4451954, 4378444, 2810825, 2300141]⟩,
⟨54930,100367159189,18629670910,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 127056825, 127056825, 106098998, 67485879, 67485879, 67485879, 127056825, 67485879, 67485879, 67485879, 127056825, 63138629, 49172587, 90879867, 90880432, 138663575, 166497719],[3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3071891, 3071891, 3720285, 5963350, 5963350, 5963350, 3071891, 5963350, 5963350, 5963350, 3071891, 6386846, 8255822, 4379020, 4378991, 2804402, 2296809]⟩,
⟨51440,96817572359,18042315254,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 123431302, 123431302, 103071499, 65560191, 65560191, 65560191, 123431302, 65560191, 65560191, 65560191, 123431302, 61336988, 45905761, 88934079, 90227838, 138269448, 166228083],[3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3173426, 3173426, 3832071, 6138183, 6138183, 6138183, 3173426, 6138183, 6138183, 6138183, 3173426, 6577189, 8853681, 4477321, 4411960, 2813059, 2301300]⟩,
⟨59598,101465345786,20130262840,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 136319690, 136319690, 113833968, 72405826, 72405826, 72405826, 136319690, 72405826, 72405826, 72405826, 136319690, 67741647, 49950299, 91343088, 92547748, 138757403, 166561910],[3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 2855885, 2855885, 3451277, 5545105, 5545105, 5545105, 2855885, 5545105, 5545105, 5545105, 2855885, 5940129, 8121154, 4355618, 4294758, 2802341, 2295739]⟩,
⟨49350,98191821415,17720794073,0,0,0,0,[106857155, 106857155, 106857155, 106857155, 106857155, 106857155, 106857155, 106857155, 121446564, 121446564, 101414141, 64506002, 64506002, 64506002, 121446564, 64506002, 64506002, 64506002, 121446564, 60350708, 77419840, 89870585, 89870585, 142071477, 165949494],[3693918, 3693918, 3693918, 3693918, 3693918, 3693918, 3693918, 3693918, 3229010, 3229010, 3902149, 6246434, 6246434, 6246434, 3229010, 6246434, 6246434, 6246434, 3229010, 6690924, 5173605, 4430009, 4430009, 2729546, 2305940]⟩,
⟨29424,137820321168,43586063743,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 149307275, 149307275, 149307275, 202924353, 149307275, 149307275, 149307275, 202924353, 139689321, 90614919, 115563758, 118608794, 143663403, 169918273],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 1838628, 2583149, 2583149, 2583149, 1838628, 2583149, 2583149, 2583149, 1838628, 2781871, 4392405, 3393762, 3308484, 2694579, 2239833]⟩,
⟨50208,99043636258,17827083184,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 122102693, 122102693, 101962043, 64854504, 64854504, 64854504, 122102693, 64854504, 64854504, 64854504, 122102693, 60676759, 69026496, 89988688, 89988688, 141058859, 166067598],[3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3210635, 3210635, 3878982, 6210648, 6210648, 6210648, 3210635, 6210648, 6210648, 6210648, 3210635, 6653325, 5823479, 4424042, 4424042, 2751789, 2303973]⟩,
⟨47855,105031477060,21020496060,0,0,0,0,[129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 141814455, 141814455, 118422380, 75324357, 75324357, 75324357, 141814455, 75324357, 75324357, 75324357, 141814455, 70472175, 65954150, 93536805, 93536805, 140688194, 167882831],[3013727, 3013727, 3013727, 3013727, 3013727, 3013727, 3013727, 3013727, 2735192, 2735192, 3313704, 5318592, 5318592, 5318592, 2735192, 5318592, 5318592, 5318592, 2735192, 5699070, 6102415, 4244791, 4244791, 2759930, 2273737]⟩,
⟨60285,102847063347,22322003679,0,0,0,0,[122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 149848702, 149848702, 125131390, 76144069, 76144069, 76144069, 149848702, 76144069, 76144069, 76144069, 149848702, 74464653, 50919105, 91920129, 94982970, 138874285, 166641873],[3198656, 3198656, 3198656, 3198656, 3198656, 3198656, 3198656, 3198656, 2574130, 2574130, 3125814, 5261876, 5261876, 5261876, 2574130, 5261876, 5261876, 5261876, 2574130, 5381174, 7965608, 4326466, 4174078, 2799773, 2294407]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_28_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_28_4_0 lg mn ≤ 100849557996870476 := by decide +kernel
theorem cert : Cert pk2_29_28_4_0 ![5000000000000,1490000000000,0,0] 100849557996870476 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_28_4_0 100849557996870476 ≤ 103242299657196411 := by decide +kernel
end pk2_29_28_4_0_v

namespace pk2_29_28_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506240092664,0,0,419322960],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![16763581449,64823138955,0,232511960],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1143031565],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11140122830,0,275009785],
![0,0,0,0],
![523771535230,414326979721,58672669238,1939975300],
![4050384776016,0,0,0],
![40636954280622,0,0,0],
![0,1069478053874,70894582648,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1611060981235,114493752570,21566024094,474118820]
  | some i => match i.val with
    | 1 => ![448961411439,120273483910,19505196318,402054820]
    | 3 => ![414257560247,120273490470,19505196318,437450728]
    | 4 => ![414257560247,120273490470,19505196318,437450728]
    | 5 => ![1414335620173,111353199521,19762830644,543975797]
    | 7 => ![1542158901669,112751329145,20643686191,496065291]
    | 9 => ![1388166894703,109544928380,22466368764,554321648]
    | 10 => ![1541406588759,112735472639,20633614579,496347388]
    | 12 => ![1327493622029,108677068239,22009463415,582562706]
    | 13 => ![1562269939350,113175324329,20912895394,488527440]
    | 15 => ![2539700098937,111353199521,19762830644,520926242]
    | 16 => ![2984591569440,142811340867,44826932846,361401685]
    | 17 => ![2159146695216,111385722197,19776602346,520344022]
    | 18 => ![2132359775672,112529528270,20502854503,500008644]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,120253278825,19500967632,140361184,2767113,103142248,3829079,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 80298973, 80298973, 80298973, 57318519, 57318519, 57318519, 80298973, 57318519, 57318519, 57318519, 80298973, 54816007, 36900977, 81496986, 86847517, 137460021, 165603660],[5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 4974397, 4974397, 4974397, 7054712, 7054712, 7054712, 4974397, 7054712, 7054712, 7054712, 4974397, 7384162, 11065507, 4902109, 4583811, 2830838, 2311701]⟩,
⟨67524,120253285384,19500967632,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 77431913, 77431913, 77431913, 55271971, 55271971, 55271971, 77431913, 55271971, 55271971, 55271971, 77431913, 52858811, 36044806, 80987034, 86847517, 137356728, 165603660],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5172770, 5172770, 5172770, 7319062, 7319062, 7319062, 5172770, 7319062, 7319062, 7319062, 5172770, 7663598, 11332644, 4932446, 4583811, 2833107, 2311701]⟩,
⟨67524,120253285384,19500967632,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 77431913, 77431913, 77431913, 55271971, 55271971, 55271971, 77431913, 55271971, 55271971, 55271971, 77431913, 52858811, 36044806, 80987034, 86847517, 137356728, 165603660],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5172770, 5172770, 5172770, 7319062, 7319062, 7319062, 5172770, 7319062, 7319062, 7319062, 5172770, 7663598, 11332644, 4932446, 4583811, 2833107, 2311701]⟩,
⟨52162,111334435128,19758616815,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 118230365, 118230365, 101850611, 64783651, 64783651, 64783651, 118230365, 64783651, 64783651, 64783651, 118230365, 60610468, 48228166, 87133722, 87133722, 138826595, 165889865],[3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3319082, 3319082, 3883693, 6217923, 6217923, 6217923, 3319082, 6217923, 6217923, 6217923, 3319082, 6660970, 8419357, 4568275, 4568275, 2800821, 2306934]⟩,
⟨53724,112732338944,20639325919,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 106390230, 67671146, 67671146, 67671146, 127405584, 67671146, 67671146, 67671146, 127405584, 63311960, 51381669, 88112262, 88112262, 139207050, 166868405],[3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3710157, 5946530, 5946530, 5946530, 3062124, 5946530, 5946530, 5946530, 3062124, 6369047, 7892707, 4518839, 4518839, 2792464, 2290634]⟩,
⟨51492,109526456037,22461721264,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 116068433, 116068433, 115783694, 73646005, 73646005, 73646005, 116068433, 73646005, 73646005, 73646005, 116068433, 68901935, 47582564, 87859156, 90137076, 138748706, 166555960],[3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3379628, 3379628, 3387602, 5446358, 5446358, 5446358, 3379628, 5446358, 5446358, 5446358, 3379628, 5834787, 8536011, 4531626, 4416545, 2802532, 2295838]⟩,
⟨54930,112716484998,20629258648,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 106338323, 67638130, 67638130, 67638130, 127343424, 67638130, 67638130, 67638130, 127343424, 63281070, 51363107, 88101074, 88101074, 139204811, 166857217],[3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3711962, 5949528, 5949528, 5949528, 3063865, 5949528, 5949528, 5949528, 3063865, 6372219, 7895633, 4519404, 4519404, 2792513, 2290820]⟩,
⟨51440,108658736061,22004882360,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 111055901, 111055901, 111055901, 72148243, 72148243, 72148243, 111055901, 72148243, 72148243, 72148243, 111055901, 67500654, 46085706, 86967597, 89629501, 138568116, 166432413],[3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3547893, 3547893, 3547893, 5565615, 5565615, 5565615, 3547893, 5565615, 5565615, 5565615, 3547893, 5962009, 8819590, 4576667, 4442188, 2806498, 2297896]⟩,
⟨59598,113156265650,20908455786,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 107777640, 68553630, 68553630, 68553630, 129067050, 68553630, 68553630, 68553630, 129067050, 64137596, 51877822, 88411326, 88411326, 139266909, 166910480],[3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3661905, 5866410, 5866410, 5866410, 3015594, 5866410, 5866410, 5866410, 3015594, 6284265, 7814513, 4503730, 4503730, 2791149, 2289933]⟩,
⟨49350,111334435128,19758628746,0,0,0,0,[121925920, 121925920, 121925920, 121925920, 121925920, 121925920, 121925920, 121925920, 121969250, 121969250, 101850611, 64783651, 64783651, 64783651, 121969250, 64783651, 64783651, 64783651, 121969250, 60610468, 75991781, 87133722, 87133722, 142176147, 165889865],[3215586, 3215586, 3215586, 3215586, 3215586, 3215586, 3215586, 3215586, 3214372, 3214372, 3883693, 6217923, 6217923, 6217923, 3214372, 6217923, 6217923, 6217923, 3214372, 6660970, 5272413, 4568275, 4568275, 2727247, 2306934]⟩,
⟨29424,142787495752,44818768706,0,0,0,0,[202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 202924353, 202924353, 146945235, 146945235, 146945235, 202924353, 146945235, 146945235, 146945235, 202924353, 137479435, 86967597, 111317678, 114977370, 143500329, 169806709],[1838628, 1838628, 1838628, 2230868, 2230868, 2230868, 2230868, 2230868, 1838628, 1838628, 1838628, 2622493, 2622493, 2622493, 1838628, 2622493, 2622493, 2622493, 1838628, 2830411, 4576667, 3538789, 3411511, 2698161, 2241691]⟩,
⟨50208,111366952552,19772390901,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 101921585, 64828795, 64828795, 64802240, 122054244, 64828795, 64828795, 64828795, 122054244, 60652705, 66603235, 87149021, 87149021, 141043462, 165905164],[3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3880692, 6213288, 6213288, 6216014, 3211992, 6213288, 6213288, 6213288, 3211992, 6656099, 6043485, 4567502, 4567502, 2752127, 2306679]⟩,
⟨47855,112510573891,20498535304,0,0,0,0,[126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 105664431, 67209491, 67209491, 67209491, 126536418, 67209491, 67209491, 67209491, 126536418, 62880043, 65942381, 87955812, 87955812, 140963733, 166711956],[3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3735399, 5988443, 5988443, 5988443, 3086466, 5988443, 5988443, 5988443, 3086466, 6413400, 6103484, 4526743, 4526743, 2753878, 2293240]⟩,
⟨60285,114474480955,21561452603,0,0,0,0,[133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 111143635, 70694624, 70694624, 70694624, 133097934, 70694624, 70694624, 70694624, 133097934, 66140673, 53081537, 89136885, 89136885, 139412131, 167009832],[2926652, 2926652, 2926652, 2926652, 2926652, 2926652, 2926652, 2926652, 2926652, 2926652, 3544842, 5681358, 5681358, 5681358, 2926652, 5681358, 5681358, 5681358, 2926652, 6085481, 7631798, 4467075, 4467075, 2787959, 2288278]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_28_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_28_8_0 lg mn ≤ 104522058232086440 := by decide +kernel
theorem cert : Cert pk2_29_28_8_0 ![5000000000000,1490000000000,0,0] 104522058232086440 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_28_8_0 104522058232086440 ≤ 106914799892412375 := by decide +kernel
end pk2_29_28_8_0_v

namespace pk2_29_29_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506240092664,0,0,419322960],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![342024002799,96007991660,384070481,216275414],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1120919862],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8107705060,0,272018348],
![0,0,0,0],
![291562314172,385724652485,61933760285,1797083427],
![4191503838858,0,0,0],
![40402784017489,0,0,0],
![0,1069927946175,67540574401,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1506013008750,111989284993,20159827848,509613526]
  | some i => match i.val with
    | 1 => ![448961411439,121560204282,19214043057,402054257]
    | 3 => ![414257554518,121560222246,19214043057,437450629]
    | 4 => ![414257554518,121560222246,19214043057,437450629]
    | 5 => ![1414335620173,110564045315,19615655430,543975797]
    | 7 => ![1542158901669,112751329145,20643686114,496065291]
    | 9 => ![1388166894703,109544928380,22466368994,554321648]
    | 10 => ![1541406588759,112735472639,20633614257,496347388]
    | 12 => ![1327493622029,108677068239,22009463194,582562706]
    | 13 => ![1562269939350,113175324329,20912895391,488527440]
    | 15 => ![2081112151414,110564045315,19615655430,534953613]
    | 16 => ![2701297069293,142811340867,41830472956,361401685]
    | 17 => ![1735939617733,111385722197,19776602565,520344036]
    | 18 => ![1623615701634,112529528270,20502854157,500008644]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,121539791382,19209861395,140361184,2767113,103142248,3829079,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 107170390, 107170390, 101001717, 58985631, 58985631, 58985631, 107170390, 58985631, 58985631, 58985631, 107170390, 58985631, 39196622, 84937980, 90573476, 137460021, 165603660],[5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 3683024, 3683024, 3919587, 6848341, 6848341, 6848341, 3683024, 6848341, 6848341, 6848341, 3683024, 6848341, 10403645, 4697407, 4394499, 2830838, 2311701]⟩,
⟨67524,121539809343,19209861395,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 104303329, 104303329, 101001717, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 84428028, 90573476, 137356728, 165603660],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 3782735, 3782735, 3919587, 7043246, 7043246, 7043246, 3782735, 7043246, 7043246, 7043246, 3782735, 7043246, 10642971, 4727744, 4394499, 2833107, 2311701]⟩,
⟨67524,121539809343,19209861395,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 104303329, 104303329, 101001717, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 84428028, 90573476, 137356728, 165603660],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 3782735, 3782735, 3919587, 7043246, 7043246, 7043246, 3782735, 7043246, 7043246, 7043246, 3782735, 7043246, 10642971, 4727744, 4394499, 2833107, 2311701]⟩,
⟨52162,110545408376,19611465371,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 123431285, 123431285, 103071485, 65560191, 65560191, 65560191, 123431285, 65560191, 65560191, 65560191, 123431285, 61336988, 50523811, 91019626, 91019626, 138826595, 166049810],[3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3173427, 3173427, 3832071, 6138183, 6138183, 6138183, 3173427, 6138183, 6138183, 6138183, 3173427, 6577189, 8027906, 4371959, 4371959, 2800821, 2304269]⟩,
⟨53724,112732338944,20639325842,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 129775934, 129775934, 108369594, 68930135, 68930135, 68930135, 129775934, 68930135, 68930135, 68930135, 129775934, 64489850, 53677314, 92161663, 92161663, 139207050, 166869529],[3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 2999620, 2999620, 3641318, 5832227, 5832227, 5832227, 2999620, 5832227, 5832227, 5832227, 2999620, 6248093, 7546737, 4314263, 4314263, 2792464, 2290615]⟩,
⟨51492,109526456037,22461721494,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 141024897, 141024897, 117763058, 74904994, 74904994, 74904994, 141024897, 74904994, 74904994, 74904994, 141024897, 70079826, 49878209, 91300150, 94186477, 138748706, 166555960],[3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 2752535, 2752535, 3332169, 5347608, 5347608, 5347608, 2752535, 5347608, 5347608, 5347608, 2752535, 5730310, 8133637, 4357787, 4211970, 2802532, 2295838]⟩,
⟨54930,112716484998,20629258326,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 129713774, 129713774, 108317687, 68897119, 68897119, 68897119, 129713774, 68897119, 68897119, 68897119, 129713774, 64458961, 53658752, 92150474, 92150474, 139204811, 166867997],[3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3000986, 3000986, 3643123, 5835225, 5835225, 5835225, 3000986, 5835225, 5835225, 5835225, 3000986, 6251265, 7549387, 4314829, 4314829, 2792513, 2290641]⟩,
⟨51440,108658736061,22004882139,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 137927317, 137927317, 115408328, 73407232, 73407232, 73407232, 137927317, 73407232, 73407232, 73407232, 137927317, 68678545, 48381351, 90408591, 93678901, 138568116, 166432413],[3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 2820574, 2820574, 3398115, 5465370, 5465370, 5465370, 2820574, 5465370, 5465370, 5465370, 2820574, 5855069, 8392831, 4402828, 4237613, 2806498, 2297896]⟩,
⟨59598,113156265650,20908455783,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 131437400, 131437400, 109757004, 69812619, 69812619, 69812619, 131437400, 69812619, 69812619, 69812619, 131437400, 65315487, 54173467, 92460727, 92460727, 139266909, 166910480],[3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 2963126, 2963126, 3593066, 5752107, 5752107, 5752107, 2963126, 5752107, 5752107, 5752107, 2963126, 6163311, 7475900, 4299155, 4299155, 2791149, 2289933]⟩,
⟨49350,110545408376,19611477301,0,0,0,0,[118834108, 118834108, 118834108, 118834108, 118834108, 118834108, 118834108, 118834108, 123431285, 123431285, 103071485, 65560191, 65560191, 65560191, 123431285, 65560191, 65560191, 65560191, 123431285, 61336988, 66973705, 91019626, 91019626, 140811199, 166049810],[3302174, 3302174, 3302174, 3302174, 3302174, 3302174, 3302174, 3302174, 3173427, 3173427, 3832071, 6138183, 6138183, 6138183, 3173427, 6138183, 6138183, 6138183, 3173427, 6577189, 6009850, 4371959, 4371959, 2757229, 2304269]⟩,
⟨29424,142787495752,41822792766,0,0,0,0,[202924353, 170456466, 202924353, 170456466, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 146945235, 138381654, 138381654, 138381654, 146945235, 138381654, 138381654, 138381654, 202924353, 129467498, 82274146, 110595825, 115698011, 142657127, 169229845],[1838628, 2230868, 1838628, 2230868, 2230868, 1838628, 1838628, 2230868, 1838628, 1838628, 2622493, 2810594, 2810594, 2810594, 2622493, 2810594, 2810594, 2810594, 1838628, 3006395, 4855876, 3563893, 3390002, 2716682, 2251300]⟩,
⟨50208,111366952552,19772391120,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 124424594, 124424594, 103900949, 66087784, 66087784, 66087784, 124424594, 66087784, 66087784, 66087784, 124424594, 61830595, 58458034, 91198422, 91198422, 139783822, 166228606],[3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3145609, 3145609, 3796999, 6090283, 6090283, 6090283, 3145609, 6090283, 6090283, 6090283, 3145609, 6521165, 6909182, 4362926, 4362926, 2779795, 2301291]⟩,
⟨47855,112510573891,20498534958,0,0,0,0,[126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 128906768, 128906768, 107643795, 68468480, 68468480, 68468480, 128906768, 68468480, 68468480, 68468480, 128906768, 64057933, 55686916, 92005213, 92005213, 139449499, 167035397],[3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3020083, 3020083, 3666560, 5874140, 5874140, 5874140, 3020083, 5874140, 5874140, 5874140, 3020083, 6292445, 7264666, 4322167, 4322167, 2787139, 2287853]⟩,
⟨54277,111970417867,20155515011,0,0,0,0,[124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 126789728, 126789728, 105875958, 67344019, 67344019, 67344019, 126789728, 67344019, 67344019, 67344019, 126789728, 63005907, 52785564, 91624146, 91624146, 139099465, 166654330],[3145755, 3145755, 3145755, 3145755, 3145755, 3145755, 3145755, 3145755, 3079372, 3079372, 3728042, 5976230, 5976230, 5976230, 3079372, 5976230, 5976230, 5976230, 3079372, 6400475, 7674056, 4341419, 4341419, 2794827, 2294200]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_29_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_0_0 lg mn ≤ 103566944665926248 := by decide +kernel
theorem cert : Cert pk2_29_29_0_0 ![5000000000000,1490000000000,0,0] 103566944665926248 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_0_0 103566944665926248 ≤ 105892442987657439 := by decide +kernel
end pk2_29_29_0_0_v

namespace pk2_29_29_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227889250070,0,0,516634447],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![180541094378,83550081587,0,259140027],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1339513567],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12912155782,0,303213037],
![0,0,0,0],
![638344864895,406431959176,60728938312,1622857021],
![4080813975500,0,0,0],
![40606525081138,0,0,0],
![0,1069724712074,71062045244,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1070413287221,100718536375,18447557160,559742980]
  | some i => match i.val with
    | 1 => ![448961423623,130101025024,17281464686,402054099]
    | 3 => ![414257557146,120161287825,19530583785,437450908]
    | 4 => ![414257557146,130101025026,17281464612,437450908]
    | 5 => ![1000601797436,98404162773,17557020193,608534161]
    | 7 => ![1081087536176,100380552683,18631517124,552610908]
    | 9 => ![982968506630,97592014033,18643456561,622406728]
    | 10 => ![1081214366398,100384151999,18633703734,552534607]
    | 12 => ![948797538184,96833979868,18046256111,649290397]
    | 13 => ![1112738033940,101482515991,20134576515,537133221]
    | 15 => ![1626832578207,98404162773,17557020193,594284448]
    | 16 => ![1895051628316,137188911367,37339628858,361401685]
    | 17 => ![1333535825400,99060415276,17830980088,580446960]
    | 18 => ![1296250708404,100073216016,18445148166,559091035]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130079232718,17277595149,140361184,2767113,103142248,3829079,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 91194348, 91194348, 89062538, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 81944126, 86661483, 137460021, 165603660],[5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 4363132, 4363132, 4470831, 8021899, 8021899, 8021899, 4363132, 8021899, 8021899, 8021899, 4363132, 8397497, 11065507, 4875509, 4594878, 2830838, 2311701]⟩,
⟨67524,120141100861,19526350999,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 81434173, 89160024, 137356728, 165603660],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 4549611, 4549611, 4549611, 8369623, 8369623, 8369623, 4549611, 8369623, 8369623, 8369623, 4549611, 8760576, 11332644, 4905846, 4465906, 2833107, 2311701]⟩,
⟨67524,130079232720,17277595075,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 81434173, 86661483, 137356728, 165603660],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 4549611, 4549611, 4549611, 8369623, 8369623, 8369623, 4549611, 8369623, 8369623, 8369623, 4549611, 8760576, 11332644, 4905846, 4594878, 2833107, 2311701]⟩,
⟨52162,98387489746,17553162619,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 108355769, 108355769, 90482652, 57552875, 57552875, 57552875, 108355769, 57552875, 57552875, 57552875, 108355769, 53845479, 44888167, 86701458, 86967597, 138423639, 165909774],[3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3641799, 3641799, 4399087, 7024555, 7024555, 7024555, 3641799, 7024555, 7024555, 7024555, 3641799, 7522728, 9062354, 4592500, 4576667, 2809672, 2306602]⟩,
⟨53724,100363560454,18627481832,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 96020232, 61075139, 61075139, 61075139, 114987192, 61075139, 61075139, 61075139, 114987192, 57140849, 46873812, 87884148, 88161253, 138663198, 166497461],[3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 4130219, 6607385, 6607385, 6607385, 3411169, 6607385, 6607385, 6607385, 3411169, 7077574, 8670284, 4530363, 4516364, 2804410, 2296813]⟩,
⟨51492,97575472173,18639426490,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 115060878, 115060878, 96081764, 61114277, 61114277, 61114277, 115060878, 61114277, 61114277, 61114277, 115060878, 57177466, 44453140, 86442347, 88174516, 138371155, 166297664],[3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3408607, 3408607, 4127618, 6602872, 6602872, 6602872, 3408607, 6602872, 6602872, 6602872, 3408607, 7072863, 9152176, 4607914, 4515694, 2810825, 2300141]⟩,
⟨54930,100367159189,18629670804,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 96031502, 61082307, 61082307, 61082307, 115000688, 61082307, 61082307, 61082307, 115000688, 57147555, 46876942, 87886012, 88163682, 138663575, 166497719],[3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 4129743, 6606558, 6606558, 6606558, 3410700, 6606558, 6606558, 6606558, 3410700, 7076712, 8669691, 4530269, 4516241, 2804402, 2296809]⟩,
⟨51440,96817560437,18042315144,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 111375164, 111375164, 93004003, 59156619, 59156619, 59156619, 111375164, 59156619, 59156619, 59156619, 111375164, 55345915, 43610116, 85940224, 87511088, 138269448, 166228083],[3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3536789, 3536789, 4271708, 6828624, 6828624, 6828624, 3536789, 6828624, 6828624, 6828624, 3536789, 7308546, 9331954, 4637785, 4549210, 2813059, 2301300]⟩,
⟨59598,101465345786,20130262611,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 124263552, 124263552, 103766471, 66002255, 66002255, 66002255, 124263552, 66002255, 66002255, 66002255, 124263552, 61750574, 47654654, 88349233, 89830998, 138757403, 166561910],[3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3150119, 3150119, 3802685, 6098048, 6098048, 6098048, 3150119, 6098048, 6098048, 6098048, 3150119, 6529496, 8522353, 4506867, 4432008, 2802341, 2295739]⟩,
⟨49350,98387489746,17553174550,0,0,0,0,[107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 108355769, 108355769, 90482652, 57552875, 57552875, 57552875, 108355769, 57552875, 57552875, 57552875, 108355769, 53845479, 60337763, 86967597, 86967597, 140287562, 165909774],[3668414, 3668414, 3668414, 3668414, 3668414, 3668414, 3668414, 3668414, 3641799, 3641799, 4399087, 7024555, 7024555, 7024555, 3641799, 7024555, 7024555, 7024555, 3641799, 7522728, 6692417, 4576667, 4576667, 2768730, 2306602]⟩,
⟨29424,137165974315,37332673973,0,0,0,0,[201562473, 201562473, 201562473, 201562473, 201562473, 201562473, 201562473, 170456466, 202924353, 202924353, 170456466, 122401417, 122401417, 122401417, 220765280, 122401417, 122401417, 122401417, 202924353, 114516661, 66954936, 99844871, 108944047, 141085893, 168154910],[1855081, 1855081, 1855081, 1855081, 1855081, 1855081, 1855081, 2230868, 1838628, 1838628, 2230868, 3202269, 3202269, 3202269, 1691673, 3202269, 3202269, 3202269, 1838628, 3427534, 6011554, 3968502, 3621339, 2751195, 2269205]⟩,
⟨50208,99043636258,17827082875,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 91894547, 58450932, 58450932, 58450932, 110046556, 58450932, 58450932, 58450932, 110046556, 54685686, 53101906, 87271938, 87271938, 139414589, 166214115],[3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 4327758, 6910001, 6910001, 6910001, 3582996, 6910001, 6910001, 6910001, 3582996, 7402768, 7628890, 4561292, 4561292, 2787905, 2301533]⟩,
⟨47855,100056273423,18441161302,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 95059753, 60464211, 60464211, 60464211, 113836988, 60464211, 60464211, 60464211, 113836988, 56569275, 52182053, 87954216, 87954216, 139303613, 166896393],[3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 4170831, 6677836, 6677836, 6677836, 3451171, 6677836, 6677836, 6677836, 3451171, 7151124, 7766567, 4526823, 4526823, 2790343, 2290168]⟩,
⟨54277,100701489559,18443520867,0,0,0,0,[113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 95072168, 60472108, 60472108, 60472108, 113851856, 60472108, 60472108, 60472108, 113851856, 56576663, 46610470, 87727296, 87956892, 138631427, 166475725],[3450654, 3450654, 3450654, 3450654, 3450654, 3450654, 3450654, 3450654, 3450654, 3450654, 4170306, 6676925, 6676925, 6676925, 3450654, 6676925, 6676925, 6676925, 3450654, 7150174, 8720174, 4538287, 4526688, 2805108, 2297175]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_29_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_12_0 lg mn ≤ 97068064556882381 := by decide +kernel
theorem cert : Cert pk2_29_29_12_0 ![5000000000000,1490000000000,0,0] 97068064556882381 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_12_0 97068064556882381 ≤ 99393562878613572 := by decide +kernel
end pk2_29_29_12_0_v

namespace pk2_29_29_13_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227889250070,0,0,516634447],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![180541094378,83550081587,0,259140027],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1339513567],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12912155782,0,303213037],
![0,0,0,0],
![638344864895,406431959176,60728938312,1622857021],
![4080813975500,0,0,0],
![40606525081138,0,0,0],
![0,1069724712074,71062045244,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![997881411115,99914228475,17281464686,610673872]
  | some i => match i.val with
    | 1 => ![448961423623,130101025024,17281464686,402054099]
    | 3 => ![414257557146,120161287825,19530583785,437450908]
    | 4 => ![414257557146,130101025026,17281464612,437450908]
    | 5 => ![1000601797436,98404162773,17557020193,608534161]
    | 7 => ![1081087536176,100380552683,18631517124,552610908]
    | 9 => ![982968506630,97592014033,18643456561,622406728]
    | 10 => ![1081214366398,100384151999,18633703734,552534607]
    | 12 => ![948797538184,96833979868,18046256111,649290397]
    | 13 => ![1112738033940,106013304524,19176983198,537133221]
    | 15 => ![1391284631828,98404162773,17557020193,594284448]
    | 16 => ![1676096510279,125997454593,33400655124,346102218]
    | 17 => ![1118230312993,99060415276,17830980088,580446960]
    | 18 => ![1075777855708,100073216016,18445148166,559091035]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130079232718,17277595149,140361184,2767113,103142248,3829079,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 91194348, 91194348, 89062538, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 81944126, 86661483, 137460021, 165603660],[5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 4363132, 4363132, 4470831, 8021899, 8021899, 8021899, 4363132, 8021899, 8021899, 8021899, 4363132, 8397497, 11065507, 4875509, 4594878, 2830838, 2311701]⟩,
⟨67524,120141100861,19526350999,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 81434173, 89160024, 137356728, 165603660],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 4549611, 4549611, 4549611, 8369623, 8369623, 8369623, 4549611, 8369623, 8369623, 8369623, 4549611, 8760576, 11332644, 4905846, 4465906, 2833107, 2311701]⟩,
⟨67524,130079232720,17277595075,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 81434173, 86661483, 137356728, 165603660],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 4549611, 4549611, 4549611, 8369623, 8369623, 8369623, 4549611, 8369623, 8369623, 8369623, 4549611, 8760576, 11332644, 4905846, 4594878, 2833107, 2311701]⟩,
⟨52162,98387489746,17553162619,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 108355769, 108355769, 90482652, 57552875, 57552875, 57552875, 108355769, 57552875, 57552875, 57552875, 108355769, 53845479, 44888167, 86701458, 86967597, 138423639, 165909774],[3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3641799, 3641799, 4399087, 7024555, 7024555, 7024555, 3641799, 7024555, 7024555, 7024555, 3641799, 7522728, 9062354, 4592500, 4576667, 2809672, 2306602]⟩,
⟨53724,100363560454,18627481832,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 96020232, 61075139, 61075139, 61075139, 114987192, 61075139, 61075139, 61075139, 114987192, 57140849, 46873812, 87884148, 88161253, 138663198, 166497461],[3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 4130219, 6607385, 6607385, 6607385, 3411169, 6607385, 6607385, 6607385, 3411169, 7077574, 8670284, 4530363, 4516364, 2804410, 2296813]⟩,
⟨51492,97575472173,18639426490,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 115060878, 115060878, 96081764, 61114277, 61114277, 61114277, 115060878, 61114277, 61114277, 61114277, 115060878, 57177466, 44453140, 86442347, 88174516, 138371155, 166297664],[3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3408607, 3408607, 4127618, 6602872, 6602872, 6602872, 3408607, 6602872, 6602872, 6602872, 3408607, 7072863, 9152176, 4607914, 4515694, 2810825, 2300141]⟩,
⟨54930,100367159189,18629670804,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 96031502, 61082307, 61082307, 61082307, 115000688, 61082307, 61082307, 61082307, 115000688, 57147555, 46876942, 87886012, 88163682, 138663575, 166497719],[3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 4129743, 6606558, 6606558, 6606558, 3410700, 6606558, 6606558, 6606558, 3410700, 7076712, 8669691, 4530269, 4516241, 2804402, 2296809]⟩,
⟨51440,96817560437,18042315144,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 111375164, 111375164, 93004003, 59156619, 59156619, 59156619, 111375164, 59156619, 59156619, 59156619, 111375164, 55345915, 43610116, 85940224, 87511088, 138269448, 166228083],[3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3536789, 3536789, 4271708, 6828624, 6828624, 6828624, 3536789, 6828624, 6828624, 6828624, 3536789, 7308546, 9331954, 4637785, 4549210, 2813059, 2301300]⟩,
⟨59598,105995402563,19172823952,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 98831373, 62863209, 62863209, 62863209, 118353620, 62863209, 62863209, 62863209, 118353620, 58813736, 47654654, 88349233, 88767210, 138757403, 166561910],[3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 4011356, 6415128, 6415128, 6415128, 3315630, 6415128, 6415128, 6415128, 3315630, 6868164, 8522353, 4506867, 4485751, 2802341, 2295739]⟩,
⟨49350,98387489746,17553174550,0,0,0,0,[107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 108355769, 108355769, 90482652, 57552875, 57552875, 57552875, 108355769, 57552875, 57552875, 57552875, 108355769, 53845479, 54526615, 86967597, 86967597, 139586473, 165909774],[3668414, 3668414, 3668414, 3668414, 3668414, 3668414, 3668414, 3668414, 3641799, 3641799, 4399087, 7024555, 7024555, 7024555, 3641799, 7024555, 7024555, 7024555, 3641799, 7522728, 7425479, 4576667, 4576667, 2784130, 2306602]⟩,
⟨29424,125976325045,33394336413,0,0,0,0,[178273837, 178273837, 178273837, 178273837, 178273837, 178273837, 178273837, 178273837, 197476644, 197476644, 172135173, 109489232, 109489232, 109489232, 197476644, 109489232, 109489232, 109489232, 197476644, 102436242, 61553140, 96627453, 104568251, 140434191, 167709059],[2136427, 2136427, 2136427, 2136427, 2136427, 2136427, 2136427, 2136427, 1904441, 1904441, 2210588, 3602379, 3602379, 3602379, 1904441, 3602379, 3602379, 3602379, 1904441, 3858931, 6552263, 4104544, 3773522, 2765510, 2276631]⟩,
⟨50208,99043636258,17827082875,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 91894547, 58450932, 58450932, 58450932, 110046556, 58450932, 58450932, 58450932, 110046556, 54685686, 47790154, 87271938, 87271938, 138773750, 166214115],[3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 4327758, 6910001, 6910001, 6910001, 3582996, 6910001, 6910001, 6910001, 3582996, 7402768, 8496683, 4561292, 4561292, 2801982, 2301533]⟩,
⟨47855,100056273423,18441161302,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 95059753, 60464211, 60464211, 60464211, 113836988, 60464211, 60464211, 60464211, 113836988, 56569275, 46742818, 87806126, 87954216, 138647394, 166486649],[3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 4170831, 6677836, 6677836, 6677836, 3451171, 6677836, 6677836, 6677836, 3451171, 7151124, 8695101, 4534305, 4526823, 2804757, 2296993]⟩,
⟨47901,99897311560,17277650201,0,0,0,0,[106137182, 106137182, 106137182, 106137182, 106137182, 106137182, 106137182, 106137182, 106655138, 106655138, 89062538, 56166782, 56649589, 56649589, 106655138, 56649589, 56649589, 56649589, 106655138, 52758239, 44821053, 86661483, 86661483, 138415542, 165603660],[3718957, 3718957, 3718957, 3718957, 3718957, 3718957, 3718957, 3718957, 3700944, 3700944, 4470831, 7202917, 7140789, 7140789, 3700944, 7140789, 7140789, 7140789, 3700944, 7677957, 9076212, 4594878, 4594878, 2809850, 2311701]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_29_13_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_13_0 lg mn ≤ 95947945417486409 := by decide +kernel
theorem cert : Cert pk2_29_29_13_0 ![5000000000000,1490000000000,0,0] 95947945417486409 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_13_0 95947945417486409 ≤ 98227421001484313 := by decide +kernel
end pk2_29_29_13_0_v

namespace pk2_29_29_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506240092664,0,0,419322960],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![342024002799,96007991660,384070481,216275414],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1120919862],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8107705060,0,272018348],
![0,0,0,0],
![291562314172,335712171765,57785885048,2009636669],
![3028409943890,0,0,0],
![39866459935803,0,0,0],
![0,1144687794222,67172501854,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1506013008750,111989284993,20159827898,509613526]
  | some i => match i.val with
    | 1 => ![448961411439,121560204282,19214043057,402054383]
    | 3 => ![414257554518,121560222246,19214043057,437450629]
    | 4 => ![414257554518,121560222246,19214043057,437450629]
    | 5 => ![1414335620173,110564134225,19615655782,543975797]
    | 7 => ![1542158901669,112751329145,20643686230,496065291]
    | 9 => ![1388166894703,109544928380,22466368580,554321648]
    | 10 => ![1541406588759,112735472639,20633614257,496347388]
    | 12 => ![1327493622029,108676666055,22009463194,582562706]
    | 13 => ![1562269939350,113175324329,20912895591,488527440]
    | 15 => ![2081112151414,110564134225,19615655782,534953613]
    | 16 => ![2701297069293,142811340867,41830473029,361401685]
    | 17 => ![1735939617733,111385722197,19776602615,520344162]
    | 18 => ![1623615701634,112529528270,20502854157,500008644]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,121539791382,19209861395,140361184,2767113,103142248,3829079,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 107170390, 107170390, 101001717, 58985631, 58985631, 58985631, 107170390, 58985631, 58985631, 58985631, 107170390, 58985631, 39196622, 80968007, 85965629, 132401847, 160586905],[5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 3683024, 3683024, 3919587, 6848341, 6848341, 6848341, 3683024, 6848341, 6848341, 6848341, 3683024, 6848341, 10403645, 4933577, 4636274, 2941942, 2395265]⟩,
⟨67524,121539809343,19209861395,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 104303329, 104303329, 101001717, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 80359434, 85965629, 132298554, 160586905],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 3782735, 3782735, 3919587, 7043246, 7043246, 7043246, 3782735, 7043246, 7043246, 7043246, 3782735, 7043246, 10642971, 4970213, 4636274, 2944211, 2395265]⟩,
⟨67524,121539809343,19209861395,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 104303329, 104303329, 101001717, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 80359434, 85965629, 132298554, 160586905],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 3782735, 3782735, 3919587, 7043246, 7043246, 7043246, 3782735, 7043246, 7043246, 7043246, 3782735, 7043246, 10642971, 4970213, 4636274, 2944211, 2395265]⟩,
⟨52162,110545497272,19611465723,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 123431285, 123431285, 103071485, 65560191, 65560191, 65560191, 123431285, 65560191, 65560191, 65560191, 123431285, 61336988, 50523811, 86411775, 86411779, 133768421, 161033055],[3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3173427, 3173427, 3832071, 6138183, 6138183, 6138183, 3173427, 6138183, 6138183, 6138183, 3173427, 6577189, 8027906, 4609733, 4609732, 2911925, 2387833]⟩,
⟨53724,112732338944,20639325958,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 129775934, 129775934, 108369594, 68930135, 68930135, 68930135, 129775934, 68930135, 68930135, 68930135, 129775934, 64489850, 53677314, 87553811, 87553816, 134148876, 161852774],[3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 2999620, 2999620, 3641318, 5832227, 5832227, 5832227, 2999620, 5832227, 5832227, 5832227, 2999620, 6248093, 7546737, 4547052, 4547052, 2903568, 2374179]⟩,
⟨51492,109526456037,22461721080,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 141024897, 141024897, 117763058, 74904994, 74904994, 74904994, 141024897, 74904994, 74904994, 74904994, 141024897, 70079826, 49878209, 88560563, 89578629, 133690532, 161539205],[3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 2752535, 2752535, 3332169, 5347608, 5347608, 5347608, 2752535, 5347608, 5347608, 5347608, 2752535, 5730310, 8133637, 4496191, 4444758, 2913635, 2379402]⟩,
⟨54930,112716484998,20629258326,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 129713774, 129713774, 108317687, 68897119, 68897119, 68897119, 129713774, 68897119, 68897119, 68897119, 129713774, 64458961, 53658752, 87542622, 87542627, 134146637, 161851242],[3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3000986, 3000986, 3643123, 5835225, 5835225, 5835225, 3000986, 5835225, 5835225, 5835225, 3000986, 6251265, 7549387, 4547617, 4547617, 2903617, 2374205]⟩,
⟨51440,108658333942,22004882139,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 137927317, 137927317, 115408328, 73407232, 73407232, 73407232, 129133695, 73407232, 73407232, 73407232, 137927317, 68678545, 48381351, 86967597, 89071054, 133509942, 161415658],[3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 2820574, 2820574, 3398115, 5465370, 5465370, 5465370, 3013727, 5465370, 5465370, 5465370, 2820574, 5855069, 8392831, 4576667, 4470401, 2917602, 2381460]⟩,
⟨59598,113156265650,20908455983,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 131437400, 131437400, 109757004, 69812619, 69812619, 69812619, 131437400, 69812619, 69812619, 69812619, 131437400, 65315487, 54173467, 87852875, 87852880, 134208735, 161893725],[3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 2963126, 2963126, 3593066, 5752107, 5752107, 5752107, 2963126, 5752107, 5752107, 5752107, 2963126, 6163311, 7475900, 4531943, 4531943, 2902253, 2373497]⟩,
⟨49350,110545497272,19611477653,0,0,0,0,[118834108, 118834108, 118834108, 118834108, 118834108, 118834108, 118834108, 118834108, 123431285, 123431285, 103071485, 65560191, 65560191, 65560191, 123431285, 65560191, 65560191, 65560191, 123431285, 61336988, 66973705, 86411775, 86411779, 135753025, 161033055],[3302174, 3302174, 3302174, 3302174, 3302174, 3302174, 3302174, 3302174, 3173427, 3173427, 3832071, 6138183, 6138183, 6138183, 3173427, 6138183, 6138183, 6138183, 3173427, 6577189, 6009850, 4609733, 4609732, 2868332, 2387833]⟩,
⟨29424,142787495752,41822792839,0,0,0,0,[202924353, 202924353, 170456466, 170456466, 202924353, 170456466, 170456466, 202924353, 202924353, 202924353, 202924353, 138381654, 138381654, 138381654, 250671240, 138381654, 138381654, 138381654, 202924353, 129467498, 82274146, 111090159, 111090164, 137598953, 164213090],[1838628, 1838628, 2230868, 2230868, 1838628, 2230868, 2230868, 1838628, 1838628, 1838628, 1838628, 2810594, 2810594, 2810594, 1445339, 2810594, 2810594, 2810594, 1838628, 3006395, 4855876, 3546701, 3546701, 2827786, 2334864]⟩,
⟨50208,111366952552,19772391170,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 124424594, 124424594, 103900949, 66087784, 66087784, 66087784, 124424594, 66087784, 66087784, 66087784, 124424594, 61830595, 58458034, 86590570, 86590575, 134725648, 161211851],[3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3145609, 3145609, 3796999, 6090283, 6090283, 6090283, 3145609, 6090283, 6090283, 6090283, 3145609, 6521165, 6909182, 4599096, 4599096, 2890899, 2384855]⟩,
⟨47855,112510573891,20498534958,0,0,0,0,[126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 128906768, 128906768, 107643795, 68468480, 68468480, 68468480, 128906768, 68468480, 68468480, 68468480, 128906768, 64057933, 55686916, 87397361, 87397366, 134391325, 162018642],[3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3020083, 3020083, 3666560, 5874140, 5874140, 5874140, 3020083, 5874140, 5874140, 5874140, 3020083, 6292445, 7264666, 4554956, 4554955, 2898242, 2371416]⟩,
⟨54277,111970417867,20155515061,0,0,0,0,[124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 126789728, 126789728, 105875958, 67344019, 67344019, 67344019, 126789728, 67344019, 67344019, 67344019, 126789728, 63005907, 52785564, 87016294, 87016299, 134041291, 161637575],[3145755, 3145755, 3145755, 3145755, 3145755, 3145755, 3145755, 3145755, 3079372, 3079372, 3728042, 5976230, 5976230, 5976230, 3079372, 5976230, 5976230, 5976230, 3079372, 6400475, 7674056, 4574207, 4574207, 2905931, 2377764]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_29_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_16_0 lg mn ≤ 101728589671360649 := by decide +kernel
theorem cert : Cert pk2_29_29_16_0 ![5000000000000,1490000000000,0,0] 101728589671360649 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_16_0 101728589671360649 ≤ 104054087993091840 := by decide +kernel
end pk2_29_29_16_0_v

namespace pk2_29_29_17_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506240092664,0,0,419322960],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![342024002799,95610527230,609813502,208373660],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1116119372],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7927224058,0,275374829],
![0,0,0,0],
![291562314172,336290117197,57560142027,2018982432],
![3028409943890,0,0,0],
![39866459935803,0,0,0],
![0,1144687794222,67262438312,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1394530589565,112764930624,19124106759,574945399]
  | some i => match i.val with
    | 1 => ![448961411439,121957668712,19124106759,402054383]
    | 3 => ![414257554518,121957686675,19124106759,437450629]
    | 4 => ![414257554518,121957686675,19124106759,437450629]
    | 5 => ![1414335620173,110553143052,19527710672,543975797]
    | 7 => ![1542158901669,112751329145,20643686230,496065291]
    | 9 => ![1388166894703,109544928380,22466368561,554321648]
    | 10 => ![1541406588759,112735472639,20633614271,496347388]
    | 12 => ![1327493622029,108676666055,22009463112,582562706]
    | 13 => ![1562269939350,113175324329,20912895591,488527440]
    | 15 => ![1800882195232,110553143052,19527710672,535147509]
    | 16 => ![2406055023563,140953433746,37509367318,361401685]
    | 17 => ![1477384613248,111385722197,19776602615,520344162]
    | 18 => ![1426083643943,110304169418,20657455332,539572438]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,121937191619,19119939622,140361184,2767113,103142248,3829079,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 107170390, 107170390, 101701616, 58985631, 58985631, 58985631, 107170390, 58985631, 58985631, 58985631, 107170390, 58985631, 39196622, 80968007, 85865719, 132401847, 160586905],[5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 3683024, 3683024, 3889993, 6848341, 6848341, 6848341, 3683024, 6848341, 6848341, 6848341, 3683024, 6848341, 10403645, 4933577, 4642217, 2941942, 2395265]⟩,
⟨67524,121937209579,19119939622,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 104303329, 104303329, 101701616, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 80359434, 85865719, 132298554, 160586905],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 3782735, 3782735, 3889993, 7043246, 7043246, 7043246, 3782735, 7043246, 7043246, 7043246, 3782735, 7043246, 10642971, 4970213, 4642217, 2944211, 2395265]⟩,
⟨67524,121937209579,19119939622,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 104303329, 104303329, 101701616, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 80359434, 85865719, 132298554, 160586905],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 3782735, 3782735, 3889993, 7043246, 7043246, 7043246, 3782735, 7043246, 7043246, 7043246, 3782735, 7043246, 10642971, 4970213, 4642217, 2944211, 2395265]⟩,
⟨52162,110534507874,19523534817,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 124281727, 124281727, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 50523811, 86314077, 86314081, 133768421, 161035267],[3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3149610, 3149610, 3802043, 6097172, 6097172, 6097172, 3149610, 6097172, 6097172, 6097172, 3149610, 6528455, 8027906, 4615545, 4615544, 2911925, 2387796]⟩,
⟨53724,112732338944,20639325958,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 131169141, 131169141, 109532994, 69670134, 69670134, 69670134, 131169141, 69670134, 69670134, 69670134, 131169141, 65182180, 53677314, 87553811, 87553816, 134148876, 161852774],[3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 2969018, 2969018, 3600857, 5765043, 5765043, 5765043, 2969018, 5765043, 5765043, 5765043, 2969018, 6176999, 7546737, 4547052, 4547052, 2903568, 2374179]⟩,
⟨51492,109526456037,22461721061,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 142418104, 142418104, 118926458, 75644993, 75644993, 75644993, 142418104, 75644993, 75644993, 75644993, 142418104, 70772156, 49878209, 88560563, 89578629, 133690532, 161539205],[3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 2721933, 2721933, 3299587, 5296407, 5296407, 5296407, 2721933, 5296407, 5296407, 5296407, 2721933, 5675184, 8133637, 4496191, 4444758, 2913635, 2379402]⟩,
⟨54930,112716484998,20629258340,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 131106981, 131106981, 109481087, 69637118, 69637118, 69637118, 131106981, 69637118, 69637118, 69637118, 131106981, 65151291, 53658752, 87542622, 87542627, 134146637, 161851242],[3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 2970384, 2970384, 3602662, 5768040, 5768040, 5768040, 2970384, 5768040, 5768040, 5768040, 2970384, 6180171, 7549387, 4547617, 4547617, 2903617, 2374205]⟩,
⟨51440,108658333942,22004882057,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 137927317, 137927317, 116571728, 74147230, 74147230, 74147230, 137927317, 74147230, 74147230, 74147230, 137927317, 69370875, 48381351, 86967597, 89071054, 133509942, 161415658],[3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 2820574, 2820574, 3365533, 5406448, 5406448, 5406448, 2820574, 5406448, 5406448, 5406448, 2820574, 5792213, 8392831, 4576667, 4470401, 2917602, 2381460]⟩,
⟨59598,113156265650,20908455983,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 132830607, 132830607, 110920404, 70552617, 70552617, 70552617, 132830607, 70552617, 70552617, 70552617, 132830607, 66007817, 54173467, 87852875, 87852880, 134208735, 161893725],[3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 2932524, 2932524, 3552605, 5692665, 5692665, 5692665, 2932524, 5692665, 5692665, 5692665, 2932524, 6097543, 7475900, 4531943, 4531943, 2902253, 2373497]⟩,
⟨49350,110534507874,19523546748,0,0,0,0,[118791342, 118791342, 118791342, 118791342, 118791342, 118791342, 118791342, 118791342, 124281727, 124281727, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 60060218, 86314077, 86314081, 134918944, 161035267],[3303371, 3303371, 3303371, 3303371, 3303371, 3303371, 3303371, 3303371, 3149610, 3149610, 3802043, 6097172, 6097172, 6097172, 3149610, 6097172, 6097172, 6097172, 3149610, 6528455, 6724423, 4615545, 4615544, 2886653, 2387796]⟩,
⟨29424,140929888696,37502385020,0,0,0,0,[198776420, 170456466, 198776420, 198776420, 198776420, 198776420, 198776420, 198776420, 202924353, 202924353, 196452778, 124956816, 124956816, 124956816, 227032762, 124956816, 124956816, 124956816, 170456466, 116907451, 74990295, 106289854, 106289858, 136720190, 163611898],[1888738, 2230868, 1888738, 1888738, 1888738, 1888738, 1888738, 1888738, 1838628, 1838628, 1916810, 3130703, 3130703, 3130703, 1640048, 3130703, 3130703, 3130703, 2230868, 3356131, 5341706, 3713647, 3713647, 2847088, 2344878]⟩,
⟨50208,111366952552,19772391170,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 125817801, 125817801, 105064349, 66827783, 66827783, 66827783, 125817801, 66827783, 66827783, 66827783, 125817801, 62522926, 52079281, 86590570, 86590575, 133956081, 161311761],[3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3106591, 3106591, 3756268, 6023099, 6023099, 6023099, 3106591, 6023099, 6023099, 6023099, 3106591, 6450071, 7782764, 4599096, 4599096, 2907803, 2383191]⟩,
⟨47855,110285574451,20653111164,0,0,0,0,[117816006, 117816006, 117816006, 117816006, 117816006, 117816006, 117816006, 117816006, 131254120, 131254120, 109603956, 69715270, 69715270, 69715270, 131254120, 69715270, 69715270, 69715270, 131254120, 65224409, 50813645, 87569107, 87569112, 133803388, 161616413],[3330686, 3330686, 3330686, 3330686, 3330686, 3330686, 3330686, 3330686, 2967152, 2967152, 3598389, 5760945, 5760945, 5760945, 2967152, 5760945, 5760945, 5760945, 2967152, 6172663, 7982228, 4546279, 4546279, 2911157, 2378116]⟩,
⟨47901,112745938226,19119994674,0,0,0,0,[115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 121790824, 121790824, 101701616, 64688864, 64688864, 64688864, 121790824, 64688864, 64688864, 64688864, 121790824, 60521790, 50035206, 85865714, 85865719, 133709473, 160586905],[3403690, 3403690, 3403690, 3403690, 3403690, 3403690, 3403690, 3403690, 3219369, 3219369, 3889993, 6227657, 6227657, 6227657, 3219369, 6227657, 6227657, 6227657, 3219369, 6671196, 8106451, 4642217, 4642217, 2913219, 2395265]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_29_17_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_17_0 lg mn ≤ 100233570246740629 := by decide +kernel
theorem cert : Cert pk2_29_29_17_0 ![5000000000000,1490000000000,0,0] 100233570246740629 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_17_0 100233570246740629 ≤ 102513045830738533 := by decide +kernel
end pk2_29_29_17_0_v

namespace pk2_29_29_1_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506240092664,0,0,419322960],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![342024002799,95839351295,453003484,213826191],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1126367273],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8107705059,0,276701136],
![0,0,0,0],
![291562314172,385893292851,61864827282,1789402450],
![4191503838858,0,0,0],
![40402784017489,0,0,0],
![0,1069927946175,67578733583,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1394530589565,112764841713,19175883879,570028484]
  | some i => match i.val with
    | 1 => ![448961411439,121728844650,19175883819,402054257]
    | 3 => ![414257554518,121728862610,19175883819,437450629]
    | 4 => ![414257554518,121728862610,19175883819,437450629]
    | 5 => ![1414335620173,110733014233,19546722721,543975797]
    | 7 => ![1542158901669,112751329145,20643686196,496065291]
    | 9 => ![1388166894703,109544928380,22466368994,554321648]
    | 10 => ![1541406588759,112735472639,20633614288,496347388]
    | 12 => ![1327493622029,108677068239,22009463178,582562706]
    | 13 => ![1562269939350,113175324329,20912895307,488527440]
    | 15 => ![1800312817035,110733014233,19546722721,531955369]
    | 16 => ![2400145566358,140734762238,37584206203,361401685]
    | 17 => ![1477384613248,111385722197,19776602620,520344036]
    | 18 => ![1426083643943,110304169418,20657455323,539572438]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,121708404513,19171708320,140361184,2767113,103142248,3829079,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 107170390, 107170390, 101160314, 58985631, 58985631, 58985631, 107170390, 58985631, 58985631, 58985631, 107170390, 58985631, 39196622, 84937980, 90531085, 137460021, 165603660],[5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 3683024, 3683024, 3912881, 6848341, 6848341, 6848341, 3683024, 6848341, 6848341, 6848341, 3683024, 6848341, 10403645, 4697407, 4396640, 2830838, 2311701]⟩,
⟨67524,121708422471,19171708320,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 104303329, 104303329, 101160314, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 84428028, 90531085, 137356728, 165603660],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 3782735, 3782735, 3912881, 7043246, 7043246, 7043246, 3782735, 7043246, 7043246, 7043246, 3782735, 7043246, 10642971, 4727744, 4396640, 2833107, 2311701]⟩,
⟨67524,121708422471,19171708320,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 104303329, 104303329, 101160314, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 84428028, 90531085, 137356728, 165603660],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 3782735, 3782735, 3912881, 7043246, 7043246, 7043246, 3782735, 7043246, 7043246, 7043246, 3782735, 7043246, 10642971, 4727744, 4396640, 2833107, 2311701]⟩,
⟨52162,110714350004,19542543795,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 123431285, 123431285, 103071485, 65560191, 65560191, 65560191, 123431285, 65560191, 65560191, 65560191, 123431285, 61336988, 50523811, 90943049, 90943049, 138826595, 166015624],[3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3173427, 3173427, 3832071, 6138183, 6138183, 6138183, 3173427, 6138183, 6138183, 6138183, 3173427, 6577189, 8027906, 4375828, 4375828, 2800821, 2304839]⟩,
⟨53724,112732338944,20639325924,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 130201364, 130201364, 108724850, 69156102, 69156102, 69156102, 130201364, 69156102, 69156102, 69156102, 130201364, 64701261, 53677314, 92161663, 92161663, 139207050, 166869529],[3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 2990276, 2990276, 3628963, 5811712, 5811712, 5811712, 2990276, 5811712, 5811712, 5811712, 2990276, 6226384, 7546737, 4314263, 4314263, 2792464, 2290615]⟩,
⟨51492,109526456037,22461721494,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 141450328, 141450328, 118118315, 75130961, 75130961, 75130961, 141450328, 75130961, 75130961, 75130961, 141450328, 70291236, 49878209, 91300150, 94186477, 138748706, 166555960],[3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 2743190, 2743190, 3322220, 5331973, 5331973, 5331973, 2743190, 5331973, 5331973, 5331973, 2743190, 5713477, 8133637, 4357787, 4211970, 2802532, 2295838]⟩,
⟨54930,112716484998,20629258357,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 130139204, 130139204, 108672944, 69123085, 69123085, 69123085, 130139204, 69123085, 69123085, 69123085, 130139204, 64670371, 53658752, 92150474, 92150474, 139204811, 166867997],[3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 2991641, 2991641, 3630768, 5814709, 5814709, 5814709, 2991641, 5814709, 5814709, 5814709, 2991641, 6229556, 7549387, 4314829, 4314829, 2792513, 2290641]⟩,
⟨51440,108658736061,22004882123,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 137927317, 137927317, 115763585, 73633198, 73633198, 73633198, 137927317, 73633198, 73633198, 73633198, 137927317, 68889955, 48381351, 90408591, 93678901, 138568116, 166432413],[3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 2820574, 2820574, 3388166, 5447377, 5447377, 5447377, 2820574, 5447377, 5447377, 5447377, 2820574, 5835875, 8392831, 4402828, 4237613, 2806498, 2297896]⟩,
⟨59598,113156265650,20908455699,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 131862830, 131862830, 110112260, 70038585, 70038585, 70038585, 131862830, 70038585, 70038585, 70038585, 131862830, 65526897, 54173467, 92460727, 92460727, 139266909, 166910480],[3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 2953781, 2953781, 3580711, 5733594, 5733594, 5733594, 2953781, 5733594, 5733594, 5733594, 2953781, 6141601, 7475900, 4299155, 4299155, 2791149, 2289933]⟩,
⟨49350,110714350004,19542555725,0,0,0,0,[119494951, 119494951, 119494951, 119494951, 119494951, 119494951, 119494951, 119494951, 123431285, 123431285, 103071485, 65560191, 65560191, 65560191, 123431285, 65560191, 65560191, 65560191, 123431285, 61336988, 60046171, 90943049, 90943049, 139975423, 166015624],[3283666, 3283666, 3283666, 3283666, 3283666, 3283666, 3283666, 3283666, 3173427, 3173427, 3832071, 6138183, 6138183, 6138183, 3173427, 6138183, 6138183, 6138183, 3173427, 6577189, 6726043, 4375828, 4375828, 2775587, 2304839]⟩,
⟨29424,140711252505,37577211817,0,0,0,0,[198288213, 170456466, 198288213, 198288213, 198288213, 198288213, 198288213, 198288213, 202924353, 226544554, 170456466, 124688111, 124688111, 124688111, 226544554, 124688111, 124688111, 124688111, 202924353, 116656055, 74844505, 106170581, 110980844, 141760775, 168616620],[1894636, 2230868, 1894636, 1894636, 1894636, 1894636, 1894636, 1894636, 1838628, 1644069, 2230868, 3138229, 3138229, 3138229, 1644069, 3138229, 3138229, 3138229, 1838628, 3363171, 5351793, 3717796, 3550503, 2736371, 2261514]⟩,
⟨50208,111366952552,19772391175,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 124850024, 124850024, 104256206, 66313750, 66313750, 66313750, 124850024, 66313750, 66313750, 66313750, 124850024, 62042006, 52079281, 91198422, 91198422, 139014255, 166270997],[3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3133694, 3133694, 3784374, 6069767, 6069767, 6069767, 3133694, 6069767, 6069767, 6069767, 3133694, 6499455, 7782764, 4362926, 4362926, 2796699, 2300585]⟩,
⟨47855,110285574451,20653111155,0,0,0,0,[117816006, 117816006, 117816006, 117816006, 117816006, 117816006, 117816006, 117816006, 130286343, 130286343, 108795812, 69201238, 69201238, 69201238, 130286343, 69201238, 69201238, 69201238, 130286343, 64743489, 50813645, 91857315, 92176959, 138861562, 166633168],[3330686, 3330686, 3330686, 3330686, 3330686, 3330686, 3330686, 3330686, 2988409, 2988409, 3626495, 5807614, 5807614, 5807614, 2988409, 5807614, 5807614, 5807614, 2988409, 6222047, 7982228, 4329639, 4313491, 2800053, 2294552]⟩,
⟨47901,112745849330,19171763432,0,0,0,0,[115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 121142599, 121142599, 101160314, 64344560, 64344560, 64344560, 121142599, 64344560, 64344560, 64344560, 121142599, 60199665, 50035206, 90531085, 90531085, 138767647, 165603660],[3403690, 3403690, 3403690, 3403690, 3403690, 3403690, 3403690, 3403690, 3237523, 3237523, 3912881, 6263012, 6263012, 6263012, 3237523, 6263012, 6263012, 6263012, 3237523, 6708342, 8106451, 4396640, 4396640, 2802116, 2311701]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_29_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_1_0 lg mn ≤ 102072090087834276 := by decide +kernel
theorem cert : Cert pk2_29_29_1_0 ![5000000000000,1490000000000,0,0] 102072090087834276 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_1_0 102072090087834276 ≤ 104351565671832180 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227889250070,0,0,516634447],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![522570413189,109738015170,1953469860,172077349],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1206814502],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8307160954,0,224278738],
![0,0,0,0],
![389366746376,333730062945,58838510864,1918368217],
![3028409943890,0,0,0],
![39866459935803,0,0,0],
![0,1145591036875,66413875883,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1070413287221,100718536375,18447557238,559007265]
  | some i => match i.val with
    | 1 => ![448961411439,129795295204,17350644118,402054383]
    | 3 => ![414257554518,119878267741,19594624370,437450814]
    | 4 => ![414257554518,129795295204,17350644118,437450814]
    | 5 => ![1000601797436,98519906090,17605157254,614721986]
    | 7 => ![1081087536176,100380552683,18631517052,552610761]
    | 9 => ![982968506630,97592014033,18643456565,631277969]
    | 10 => ![1081214366398,100384151999,18633704013,552534607]
    | 12 => ![948797538184,96834068778,18046256051,663360137]
    | 13 => ![1112738033940,101482515991,20134576412,537133221]
    | 15 => ![1625390911207,98519906090,17605157254,591853089]
    | 16 => ![2112033813681,137843363919,34591681177,297858738]
    | 17 => ![1333535825400,99060415276,17830980125,580446995]
    | 18 => ![1296250708404,100073216016,18445148359,559091035]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129773552276,17346763409,140361184,2767113,103142248,3829079,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 119138225, 119138225, 99486559, 54538404, 54538404, 54538404, 119138225, 54538404, 54538404, 54538404, 119138225, 54538404, 39196622, 80968007, 86808385, 132401847, 160586905],[5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 3293657, 3293657, 3983653, 7423796, 7423796, 7423796, 3293657, 7423796, 7423796, 7423796, 3293657, 7423796, 10403645, 4933577, 4586139, 2941942, 2395265]⟩,
⟨67524,119858126486,19590381241,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 123882262, 123882262, 111051243, 52960399, 52960399, 52960399, 123882262, 52960399, 52960399, 52960399, 123882262, 52960399, 38340451, 80359434, 89301217, 132298554, 160586905],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 3160797, 3160797, 3548055, 7649094, 7649094, 7649094, 3160797, 7649094, 7649094, 7649094, 3160797, 7649094, 10642971, 4970213, 4458773, 2944211, 2395265]⟩,
⟨67524,129773552276,17346763409,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 119138225, 119138225, 99486559, 52960399, 52960399, 52960399, 119138225, 52960399, 52960399, 52960399, 119138225, 52960399, 38340451, 80359434, 86808385, 132298554, 160586905],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 3293657, 3293657, 3983653, 7649094, 7649094, 7649094, 3293657, 7649094, 7649094, 7649094, 3293657, 7649094, 10642971, 4970213, 4586139, 2944211, 2395265]⟩,
⟨52162,98503214369,17601291905,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 120708992, 120708992, 100798230, 64114242, 64114242, 64114242, 120708992, 64114242, 64114242, 64114242, 120708992, 59984184, 47183812, 86645364, 87091123, 133365465, 160869643],[3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3249666, 3249666, 3928191, 6286663, 6286663, 6286663, 3249666, 6286663, 6286663, 6286663, 3249666, 6733191, 8611554, 4595837, 4570427, 2920776, 2390555]⟩,
⟨53724,100363560454,18627481760,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 127043329, 127043329, 106087729, 67478710, 67478710, 67478710, 127043329, 67478710, 67478710, 67478710, 127043329, 63131922, 49169457, 88056776, 88231303, 133605024, 161480706],[3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3072269, 3072269, 3720677, 5964001, 5964001, 5964001, 3072269, 5964001, 5964001, 5964001, 3072269, 6387535, 8256364, 4521642, 4512825, 2915514, 2380377]⟩,
⟨51492,97575472173,18639426494,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 127117016, 127117016, 106149261, 67517849, 67517849, 67517849, 127117016, 67517849, 67517849, 67517849, 127117016, 63168539, 46748785, 86336144, 88244567, 133312981, 161280909],[3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3070206, 3070206, 3718537, 5960448, 5960448, 5960448, 3070206, 5960448, 5960448, 5960448, 3070206, 6383775, 8693970, 4614232, 4512155, 2921928, 2383705]⟩,
⟨54930,100367159189,18629671083,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 127056825, 127056825, 106098998, 67485879, 67485879, 67485879, 127056825, 67485879, 67485879, 67485879, 127056825, 63138629, 49172587, 88059001, 88233733, 133605401, 161480964],[3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3071891, 3071891, 3720285, 5963350, 5963350, 5963350, 3071891, 5963350, 5963350, 5963350, 3071891, 6386846, 8255822, 4521530, 4512702, 2915505, 2380372]⟩,
⟨51440,96817649332,18042315084,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 123431302, 123431302, 103071499, 65560191, 65560191, 65560191, 123431302, 65560191, 65560191, 65560191, 123431302, 61336988, 45905761, 85736916, 87581138, 133211274, 161211328],[3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3173426, 3173426, 3832071, 6138183, 6138183, 6138183, 3173426, 6138183, 6138183, 6138183, 3173426, 6577189, 8853681, 4649879, 4545671, 2924162, 2384864]⟩,
⟨59598,101465345786,20130262508,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 136319690, 136319690, 113833968, 72405826, 72405826, 72405826, 136319690, 72405826, 72405826, 72405826, 136319690, 67741647, 49950299, 88611805, 89901048, 133699229, 161545155],[3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 2855885, 2855885, 3451277, 5545105, 5545105, 5545105, 2855885, 5545105, 5545105, 5545105, 2855885, 5940129, 8121154, 4493602, 4428470, 2913444, 2379303]⟩,
⟨49350,98503214369,17601303835,0,0,0,0,[108022021, 108022021, 108022021, 108022021, 108022021, 108022021, 108022021, 108022021, 120708992, 120708992, 100798230, 64114242, 64114242, 64114242, 120708992, 64114242, 64114242, 64114242, 120708992, 59984184, 62597841, 87091118, 87091123, 135225097, 160869643],[3653406, 3653406, 3653406, 3653406, 3653406, 3653406, 3653406, 3653406, 3249666, 3249666, 3928191, 6286663, 6286663, 6286663, 3249666, 6286663, 6286663, 6286663, 3249666, 6733191, 6442378, 4570427, 4570427, 2879928, 2390555]⟩,
⟨29424,137820321168,34585170106,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 225543917, 202924353, 188340796, 119797055, 119797055, 119797055, 202924353, 119797055, 119797055, 119797055, 202924353, 112080067, 74603699, 105961405, 105961409, 136673548, 163579989],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1652312, 1838628, 2014810, 3275206, 3275206, 3275206, 1838628, 3275206, 3275206, 3275206, 1838628, 3512274, 5370102, 3725070, 3725070, 2848113, 2345409]⟩,
⟨50208,99043636258,17827082912,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 122102693, 122102693, 101962043, 64854504, 64854504, 64854504, 122102693, 64854504, 64854504, 64854504, 122102693, 60287598, 55397551, 87341984, 87341989, 134356415, 161120509],[3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3210635, 3210635, 3878982, 6210648, 6210648, 6210648, 3210635, 6210648, 6210648, 6210648, 3210635, 6698202, 7301901, 4557753, 4557753, 2899009, 2386376]⟩,
⟨47855,100056273423,18441161495,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 125893125, 125893125, 105127249, 66867782, 66867782, 66867782, 125893125, 66867782, 66867782, 66867782, 125893125, 62560348, 54477698, 88024262, 88024267, 134245439, 161802787],[3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3104481, 3104481, 3754081, 6019467, 6019467, 6019467, 3104481, 6019467, 6019467, 6019467, 3104481, 6446228, 7432463, 4523285, 4523284, 2901447, 2375012]⟩,
⟨54277,100701489559,18443520945,0,0,0,0,[113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 125907993, 125907993, 105139664, 66875679, 66875679, 66875679, 125907993, 66875679, 66875679, 66875679, 125907993, 62567737, 48906115, 87869591, 88026943, 133573253, 161458970],[3450654, 3450654, 3450654, 3450654, 3450654, 3450654, 3450654, 3450654, 3104065, 3104065, 3753649, 6018750, 6018750, 6018750, 3104065, 6018750, 6018750, 6018750, 3104065, 6445469, 8301964, 4531099, 4523149, 2916212, 2380739]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_29_20_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_20_0 lg mn ≤ 96288372391934373 := by decide +kernel
theorem cert : Cert pk2_29_29_20_0 ![5000000000000,1490000000000,0,0] 96288372391934373 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_20_0 96288372391934373 ≤ 98613870713665564 := by decide +kernel
end pk2_29_29_20_0_v

namespace pk2_29_29_21_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227889250070,0,0,516634447],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![522570413189,108523123336,2363408227,154947924],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1223943926],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8147366044,0,180678400],
![0,0,0,0],
![389366746376,335104749689,58373932071,1964728458],
![3028409943890,0,0,0],
![39866459935803,0,0,0],
![0,1145591036875,66549786072,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![984687437516,99914317385,17269374093,626904055]
  | some i => match i.val with
    | 1 => ![448961411439,130154458110,17269374093,402054099]
    | 3 => ![414257554518,120210751880,19519391425,437450814]
    | 4 => ![414257554518,130154458110,17269374093,437450814]
    | 5 => ![1000601797436,98384112926,17548607000,611962082]
    | 7 => ![1081087536176,100380552683,18631517036,552610761]
    | 9 => ![982968506630,97592014033,18643456539,628518065]
    | 10 => ![1081214366398,100384151999,18633703933,552534688]
    | 12 => ![948797538184,96834068778,18046256384,660600234]
    | 13 => ![1112738033940,106013304524,19176983590,537133221]
    | 15 => ![1391536590113,98384112926,17548607013,594709495]
    | 16 => ![1874542617674,131933614709,30887453970,321926684]
    | 17 => ![1036865215679,99060415276,17830980295,580447022]
    | 18 => ![1075772082060,100073216016,18445148279,559091035]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130132657174,17265506510,140361184,2767113,103142248,3829079,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 121166654, 121166654, 101180401, 54538404, 54538404, 54538404, 121166654, 54538404, 54538404, 54538404, 121166654, 54538404, 39196622, 80968007, 86657402, 132401847, 160586905],[5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 3236849, 3236849, 3912032, 7423796, 7423796, 7423796, 3236849, 7423796, 7423796, 7423796, 3236849, 7423796, 10403645, 4933577, 4595121, 2941942, 2395265]⟩,
⟨67524,120190556927,19515160446,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 123882262, 123882262, 112776197, 52960399, 52960399, 52960399, 123882262, 52960399, 52960399, 52960399, 123882262, 52960399, 38340451, 80359434, 89156941, 132298554, 160586905],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 3160797, 3160797, 3488064, 7649094, 7649094, 7649094, 3160797, 7649094, 7649094, 7649094, 3160797, 7649094, 10642971, 4970213, 4466062, 2944211, 2395265]⟩,
⟨67524,130132657174,17265506510,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 121166654, 121166654, 101180401, 52960399, 52960399, 52960399, 121166654, 52960399, 52960399, 52960399, 121166654, 52960399, 38340451, 80359434, 86657402, 132298554, 160586905],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 3236849, 3236849, 3912032, 7649094, 7649094, 7649094, 3236849, 7649094, 7649094, 7649094, 3236849, 7649094, 10642971, 4970213, 4595121, 2944211, 2395265]⟩,
⟨52162,98367443137,17544750784,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 122889982, 122889982, 102619469, 65272670, 65272670, 65272670, 122889982, 65272670, 65272670, 65272670, 122889982, 61067989, 47183812, 86645364, 86967601, 133365465, 160897104],[3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3188586, 3188586, 3851184, 6167707, 6167707, 6167707, 3188586, 6167707, 6167707, 6167707, 3188586, 6608210, 8611554, 4595837, 4576667, 2920776, 2390098]⟩,
⟨53724,100363560454,18627481744,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 129573327, 129573327, 108200407, 68822512, 68822512, 68822512, 129573327, 68822512, 68822512, 68822512, 129573327, 64389160, 49169457, 88056776, 88170603, 133605024, 161480706],[3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3004071, 3004071, 3647202, 5841998, 5841998, 5841998, 3004071, 5841998, 5841998, 5841998, 3004071, 6258433, 8256364, 4521642, 4515892, 2915514, 2380377]⟩,
⟨51492,97575472173,18639426468,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 129647013, 129647013, 108261939, 68457768, 68457768, 68457768, 129647013, 68457768, 68457768, 68457768, 129647013, 64425777, 46748785, 86336144, 88183867, 133312981, 161280909],[3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3002452, 3002452, 3645062, 5875113, 5875113, 5875113, 3002452, 5875113, 5875113, 5875113, 3002452, 6254672, 8693970, 4614232, 4515221, 2921928, 2383705]⟩,
⟨54930,100367159189,18629671003,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 129586823, 129586823, 108211676, 68829680, 68829680, 68829680, 129586823, 68829680, 68829680, 68829680, 129586823, 64395867, 49172587, 88059001, 88173033, 133605401, 161480964],[3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3003774, 3003774, 3646810, 5841347, 5841347, 5841347, 3003774, 5841347, 5841347, 5841347, 3003774, 6257744, 8255822, 4521530, 4515769, 2915505, 2380372]⟩,
⟨51440,96817649332,18042315417,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 125961299, 125961299, 105184177, 66903993, 66903993, 66903993, 125961299, 66903993, 66903993, 66903993, 125961299, 62594226, 45905761, 85736916, 87520439, 133211274, 161211328],[3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3102572, 3102572, 3752101, 6016179, 6016179, 6016179, 3102572, 6016179, 6016179, 6016179, 3102572, 6442749, 8853681, 4649879, 4548738, 2924162, 2384864]⟩,
⟨59598,105995402563,19172824344,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 132939755, 132939755, 111011548, 70610582, 70610582, 70610582, 132939755, 70610582, 70610582, 70610582, 132939755, 66062048, 49950299, 88611805, 88776561, 133699229, 161545155],[3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 2930126, 2930126, 3549435, 5688050, 5688050, 5688050, 2930126, 5688050, 5688050, 5688050, 2930126, 6092619, 8121154, 4493602, 4485279, 2913444, 2379303]⟩,
⟨49350,98367443137,17544762728,0,0,0,0,[107515042, 107515042, 107515042, 107515042, 107515042, 107515042, 107515042, 107515042, 122889982, 122889982, 102619469, 65272670, 65272670, 65272670, 122889982, 65272670, 65272670, 65272670, 122889982, 61067989, 56828476, 86967597, 86967601, 134529049, 160897104],[3671038, 3671038, 3671038, 3671038, 3671038, 3671038, 3671038, 3671038, 3188586, 3188586, 3851184, 6167707, 6167707, 6167707, 3188586, 6167707, 6167707, 6167707, 3188586, 6608210, 7117770, 4576667, 4576667, 2895217, 2390098]⟩,
⟨29424,131911526427,30881541160,0,0,0,0,[190626576, 190626576, 190626576, 190626576, 190626576, 190626576, 190626576, 190626576, 205212711, 202924353, 170456466, 108998185, 108998185, 108998185, 205212711, 108998185, 108998185, 108998185, 202924353, 101976829, 68744607, 101785688, 101785693, 135966676, 163096393],[1987196, 1987196, 1987196, 1987196, 1987196, 1987196, 1987196, 1987196, 1819779, 1838628, 2230868, 3619456, 3619456, 3619456, 1819779, 3619456, 3619456, 3619456, 1838628, 3878357, 5849071, 3886439, 3886438, 2863639, 2353464]⟩,
⟨50208,99043636258,17827083082,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 124632691, 124632691, 104074721, 66198305, 66198305, 66198305, 124632691, 66198305, 66198305, 66198305, 124632691, 61933997, 48078456, 87281284, 87281289, 133473400, 161210792],[3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3139781, 3139781, 3790686, 6080248, 6080248, 6080248, 3139781, 6080248, 6080248, 6080248, 3139781, 6510547, 8445280, 4560820, 4560820, 2918405, 2384873]⟩,
⟨47855,100056273423,18441161415,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 128423123, 128423123, 107239927, 68211584, 68211584, 68211584, 128423123, 68211584, 68211584, 68211584, 128423123, 63817586, 49038318, 87963562, 87963567, 133589203, 161469882],[3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3033627, 3033627, 3680606, 5897464, 5897464, 5897464, 3033627, 5897464, 5897464, 5897464, 3033627, 6317126, 8279072, 4526351, 4526351, 2915861, 2380557]⟩,
⟨47901,99897400456,17265561561,0,0,0,0,[104733840, 104733840, 104733840, 104733840, 104733840, 104733840, 104733840, 104733840, 121166654, 121166654, 101180401, 64357328, 64357328, 64357328, 121166654, 64357328, 64357328, 64357328, 121166654, 60211611, 46791193, 86366288, 86657402, 133318097, 160586905],[3767763, 3767763, 3767763, 3767763, 3767763, 3767763, 3767763, 3767763, 3236849, 3236849, 3912032, 6261701, 6261701, 6261701, 3236849, 6261701, 6261701, 6261701, 3236849, 6706965, 8685936, 4612439, 4595121, 2921816, 2395265]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_29_21_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_21_0 lg mn ≤ 95168847264289285 := by decide +kernel
theorem cert : Cert pk2_29_29_21_0 ![5000000000000,1490000000000,0,0] 95168847264289285 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_21_0 95168847264289285 ≤ 97448322848287189 := by decide +kernel
end pk2_29_29_21_0_v

namespace pk2_29_29_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506240092664,0,0,419322960],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![16900026706,64822086993,0,232511960],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1142681176],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11138441059,0,274976606],
![0,0,0,0],
![523635089974,364277279666,52612120959,2299247701],
![2816524572674,0,0,0],
![40171396507311,0,0,0],
![0,1144277854988,72437383386,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1506013008750,111989284993,20159827871,509613526]
  | some i => match i.val with
    | 1 => ![448961411439,120265530081,19506996039,402054224]
    | 3 => ![414257576188,120265544496,19506996039,437450796]
    | 4 => ![414257576188,120265544496,19506996039,437450796]
    | 5 => ![1414335620173,111348907989,19765458445,543975797]
    | 7 => ![1542158901669,112751329145,20643686203,496065291]
    | 9 => ![1388166894703,109544928380,22466368739,554321648]
    | 10 => ![1541406588759,112735472639,20633614554,496347388]
    | 12 => ![1327493622029,108676666055,22009463390,582562706]
    | 13 => ![1562269939350,113175324329,20912895564,488527440]
    | 15 => ![2076625647527,111348907989,19765458445,521007398]
    | 16 => ![2470676041783,142811340867,44751148138,361401685]
    | 17 => ![1735939617733,111385722197,19776602588,520343970]
    | 18 => ![1698995809961,112529528270,20502854513,500008644]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,120245326281,19502767062,140361184,2767113,103142248,3829079,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 80310246, 80310246, 80310246, 57326565, 57326565, 57326565, 80310246, 57326565, 57326565, 57326565, 80310246, 54823702, 36900977, 75620584, 80116885, 132401847, 160586905],[5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 4973617, 4973617, 4973617, 7053677, 7053677, 7053677, 4973617, 7053677, 7053677, 7053677, 4973617, 7383063, 11065507, 5298096, 4986995, 2941942, 2395265]⟩,
⟨67524,120245340693,19502767062,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 77443185, 77443185, 77443185, 55280018, 55280018, 55280018, 77443185, 55280018, 55280018, 55280018, 77443185, 52866506, 36044806, 75012012, 80116885, 132298554, 160586905],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5171990, 5171990, 5171990, 7317913, 7317913, 7317913, 5171990, 7317913, 7317913, 7317913, 5171990, 7662499, 11332644, 5340203, 4986995, 2944211, 2395265]⟩,
⟨67524,120245340693,19502767062,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 77443185, 77443185, 77443185, 55280018, 55280018, 55280018, 77443185, 55280018, 55280018, 55280018, 77443185, 52866506, 36044806, 75012012, 80116885, 132298554, 160586905],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5171990, 5171990, 5171990, 7317913, 7317913, 7317913, 5171990, 7317913, 7317913, 7317913, 5171990, 7662499, 11332644, 5340203, 4986995, 2944211, 2395265]⟩,
⟨52162,111330144289,19761244192,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 118241637, 118241637, 101864151, 64792264, 64792264, 64792264, 118241637, 64792264, 64792264, 64792264, 118241637, 60618526, 48228166, 80404006, 80404010, 133768421, 160874030],[3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3318766, 3318766, 3883121, 6217039, 6217039, 6217039, 3318766, 6217039, 6217039, 6217039, 3318766, 6660040, 8419357, 4967129, 4967129, 2911925, 2390482]⟩,
⟨53724,112732338944,20639325931,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 106390230, 67671146, 67671146, 67671146, 127405584, 67671146, 67671146, 67671146, 127405584, 63311960, 51381669, 81379627, 81379631, 134148876, 161849651],[3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3710157, 5946530, 5946530, 5946530, 3062124, 5946530, 5946530, 5946530, 3062124, 6369047, 7892707, 4909091, 4909090, 2903568, 2374231]⟩,
⟨51492,109526456037,22461721239,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 116079705, 116079705, 115783694, 73646005, 73646005, 73646005, 116079705, 73646005, 73646005, 73646005, 116079705, 68901935, 47582564, 83213141, 83404445, 133690532, 161539205],[3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3379312, 3379312, 3387602, 5446358, 5446358, 5446358, 3379312, 5446358, 5446358, 5446358, 3379312, 5834787, 8536011, 4800016, 4788636, 2913635, 2379402]⟩,
⟨54930,112716484998,20629258623,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 106338323, 67638130, 67638130, 67638130, 127343424, 67638130, 67638130, 67638130, 127343424, 63281070, 51363107, 81368438, 81368443, 134146637, 161838462],[3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3711962, 5949528, 5949528, 5949528, 3063865, 5949528, 5949528, 5949528, 3063865, 6372219, 7895633, 4909756, 4909756, 2903617, 2374418]⟩,
⟨51440,108658333942,22004882335,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 111067173, 111067173, 111067173, 72148243, 72148243, 72148243, 111067173, 72148243, 72148243, 72148243, 111067173, 67500654, 46085706, 82149162, 82896870, 133509942, 161415658],[3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3547501, 3547501, 3547501, 5565615, 5565615, 5565615, 3547501, 5565615, 5565615, 5565615, 3547501, 5962009, 8819590, 4863312, 4818831, 2917602, 2381460]⟩,
⟨59598,113156265650,20908455956,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 107777640, 68553630, 68553630, 68553630, 129067050, 68553630, 68553630, 68553630, 129067050, 64137596, 51877822, 81678691, 81678695, 134208735, 161893725],[3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3661905, 5866410, 5866410, 5866410, 3015594, 5866410, 5866410, 5866410, 3015594, 6284265, 7814513, 4891299, 4891299, 2902253, 2373497]⟩,
⟨49350,111330144289,19761256122,0,0,0,0,[121908146, 121908146, 121908146, 121908146, 121908146, 121908146, 121908146, 121908146, 121985466, 121985466, 101864151, 64792264, 64792264, 64792264, 121985466, 64792264, 64792264, 64792264, 121985466, 60618526, 64567377, 80404006, 80404010, 135739671, 160874030],[3216083, 3216083, 3216083, 3216083, 3216083, 3216083, 3216083, 3216083, 3213918, 3213918, 3883121, 6217039, 6217039, 6217039, 3213918, 6217039, 6217039, 6217039, 3213918, 6660040, 6240132, 4967129, 4967129, 2868626, 2390482]⟩,
⟨29424,142787495752,44742996238,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 146696808, 146696808, 146696808, 205511295, 146696808, 146696808, 146696808, 170456466, 137247011, 74288903, 102196217, 108160550, 136912529, 163743484],[1838628, 2230868, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2627950, 2627950, 2627950, 1817319, 2627950, 2627950, 2627950, 2230868, 2835517, 5395168, 3869080, 3648588, 2842864, 2342686]⟩,
⟨50208,111366952552,19772391143,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 101921585, 64813427, 64828795, 64828795, 122054244, 64828795, 64828795, 64813427, 122054244, 60652705, 56162389, 80416386, 80416390, 134725648, 160886410],[3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3880692, 6214866, 6213288, 6213288, 3211992, 6213288, 6213288, 6214866, 3211992, 6656099, 7203482, 4966393, 4966393, 2890899, 2390276]⟩,
⟨47855,112510573891,20498535314,0,0,0,0,[126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 105664431, 67209491, 67209491, 67209491, 126536418, 67209491, 67209491, 67209491, 126536418, 62880043, 55250955, 81223177, 81223182, 134615688, 161693201],[3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3735399, 5988443, 5988443, 5988443, 3086466, 5988443, 5988443, 5988443, 3086466, 6413400, 7322063, 4918398, 4918397, 2893314, 2376837]⟩,
⟨54277,111970417867,20155515034,0,0,0,0,[124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 103896594, 66085030, 66085030, 66085030, 124419378, 66085030, 66085030, 66085030, 124419378, 61828017, 50489919, 80842110, 80842114, 134041291, 161312134],[3145755, 3145755, 3145755, 3145755, 3145755, 3145755, 3145755, 3145755, 3145755, 3145755, 3797183, 6090533, 6090533, 6090533, 3145755, 6090533, 6090533, 6090533, 3145755, 6521429, 8033247, 4941067, 4941067, 2905931, 2383185]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_29_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_24_0 lg mn ≤ 100657126286380711 := by decide +kernel
theorem cert : Cert pk2_29_29_24_0 ![5000000000000,1490000000000,0,0] 100657126286380711 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_24_0 100657126286380711 ≤ 102982624608111902 := by decide +kernel
end pk2_29_29_24_0_v

namespace pk2_29_29_25_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506240092664,0,0,419322960],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,64761104410,0,232511960],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1186080236],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11546388139,0,278307695],
![0,0,0,0],
![540535116679,363893766232,53249456670,2225765952],
![2841022325622,0,0,0],
![40146898754363,0,0,0],
![0,1144314403925,72178921420,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1394530589565,112764930624,19128122734,551399092]
  | some i => match i.val with
    | 1 => ![448961411439,121939921539,19128122293,402054224]
    | 3 => ![414257576799,121425440459,19244539806,437451053]
    | 4 => ![414257576799,121939921539,19128122293,437451053]
    | 5 => ![1414335620173,112764930624,19128122734,547758998]
    | 7 => ![1542158901669,112751329145,20643686191,496065291]
    | 9 => ![1388166894703,109544928380,22466368561,554321648]
    | 10 => ![1541406588759,112735472639,20633614496,496347388]
    | 12 => ![1327493622029,108676666055,22009463150,582562706]
    | 13 => ![1562269939350,113175324329,20912895394,488527440]
    | 15 => ![1812849351880,112764930624,19128122734,547758998]
    | 16 => ![2217655935813,133981876280,39895325357,361401685]
    | 17 => ![1477384613248,111385722197,19776602477,520343948]
    | 18 => ![1428340861717,110351757578,20654149245,538726312]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,121919447312,19123954508,140361184,2767113,103142248,3829079,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 56329940, 56329940, 56329940, 78914049, 56329940, 56329940, 56329940, 78914049, 53870589, 36900977, 76050181, 80404010, 132401847, 160586905],[5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 7181922, 7181922, 7181922, 5070220, 7181922, 7181922, 7181922, 5070220, 7519143, 11065507, 5268372, 4967129, 2941942, 2395265]⟩,
⟨67524,121405049325,19240353218,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 54283393, 54283393, 54283393, 76046988, 54283393, 54283393, 54283393, 76046988, 51913394, 36044806, 75441609, 80533338, 132298554, 160586905],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 7460205, 7460205, 7460205, 5268593, 7460205, 7460205, 7460205, 5268593, 7808907, 11332644, 5310479, 4959435, 2944211, 2395265]⟩,
⟨67524,121919447312,19123954508,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 54283393, 54283393, 54283393, 76046988, 54283393, 54283393, 54283393, 76046988, 51913394, 36044806, 75441609, 80404010, 132298554, 160586905],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 7460205, 7460205, 7460205, 5268593, 7460205, 7460205, 7460205, 5268593, 7808907, 11332644, 5310479, 4967129, 2944211, 2395265]⟩,
⟨52162,112745938226,19124011416,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 98579548, 62703040, 62703040, 62703040, 116845440, 62703040, 62703040, 62703040, 116845440, 58663885, 48228166, 80404006, 80404010, 133768421, 160586905],[3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 4022004, 6431576, 6431576, 6431576, 3357868, 6431576, 6431576, 6431576, 3357868, 6885444, 8419357, 4967129, 4967129, 2911925, 2395265]⟩,
⟨53724,112732338944,20639325919,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 106390230, 67671146, 67671146, 67671146, 127405584, 67671146, 67671146, 67671146, 127405584, 63311960, 51381669, 82087641, 82087646, 134148876, 161852774],[3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3710157, 5946530, 5946530, 5946530, 3062124, 5946530, 5946530, 5946530, 3062124, 6369047, 7892707, 4866971, 4866971, 2903568, 2374179]⟩,
⟨51492,109526456037,22461721061,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 73646005, 73646005, 73646005, 114683508, 73646005, 73646005, 73646005, 114683508, 68901935, 47582564, 83642738, 84112459, 133690532, 161539205],[3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 5446358, 5446358, 5446358, 3421731, 5446358, 5446358, 5446358, 3421731, 5834787, 8536011, 4774460, 4746517, 2913635, 2379402]⟩,
⟨54930,112716484998,20629258565,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 106338323, 67638130, 67638130, 67638130, 127343424, 67638130, 67638130, 67638130, 127343424, 63281070, 51363107, 82076453, 82076457, 134146637, 161851242],[3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3711962, 5949528, 5949528, 5949528, 3063865, 5949528, 5949528, 5949528, 3063865, 6372219, 7895633, 4867637, 4867637, 2903617, 2374205]⟩,
⟨51440,108658333942,22004882095,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 72148243, 72148243, 72148243, 109670976, 72148243, 72148243, 72148243, 109670976, 67500654, 46085706, 82578759, 83604884, 133509942, 161415658],[3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 5565615, 5565615, 5565615, 3596058, 5565615, 5565615, 5565615, 3596058, 5962009, 8819590, 4837755, 4776712, 2917602, 2381460]⟩,
⟨59598,113156265650,20908455786,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 107777640, 68553630, 68553630, 68553630, 129067050, 68553630, 68553630, 68553630, 129067050, 64137596, 51877822, 82386705, 82386710, 134208735, 161893725],[3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3661905, 5866410, 5866410, 5866410, 3015594, 5866410, 5866410, 5866410, 3015594, 6284265, 7814513, 4849180, 4849180, 2902253, 2373497]⟩,
⟨49350,112745938226,19124023346,0,0,0,0,[118052051, 116011718, 118052051, 118052051, 118052051, 118052051, 118052051, 118052051, 118052051, 118052051, 98579548, 62703040, 62703040, 62703040, 118052051, 62703040, 62703040, 62703040, 118052051, 58663885, 58059812, 80404006, 80404010, 134954563, 160586905],[3324076, 3381217, 3324076, 3324076, 3324076, 3324076, 3324076, 3324076, 3324076, 3324076, 4022004, 6431576, 6431576, 6431576, 3324076, 6431576, 6431576, 6431576, 3324076, 6885444, 6959323, 4967129, 4967129, 2885871, 2395265]⟩,
⟨29424,133959457188,39887957709,0,0,0,0,[170456466, 183211826, 183211826, 183211826, 183211826, 183211826, 183211826, 170456466, 183211826, 170456466, 146945235, 130779139, 130779139, 130779139, 183211826, 130779139, 130779139, 130779139, 170456466, 122354713, 68046703, 98188809, 103474243, 136159436, 163228267],[2230868, 2076772, 2076772, 2076772, 2076772, 2076772, 2076772, 2230868, 2076772, 2230868, 2622493, 2977585, 2977585, 2977585, 2076772, 2977585, 2977585, 2977585, 2230868, 3203577, 5912433, 4038525, 3815041, 2859405, 2351268]⟩,
⟨50208,111366952552,19772391032,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 101921585, 64828795, 64828795, 64828795, 122054244, 64828795, 64828795, 64828795, 122054244, 60652705, 49783636, 81124400, 81124405, 133956081, 161307300],[3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3880692, 6213288, 6213288, 6213288, 3211992, 6213288, 6213288, 6213288, 3211992, 6656099, 8150013, 4924274, 4924273, 2907803, 2383265]⟩,
⟨47855,110333154925,20649805611,0,0,0,0,[118002497, 118002497, 118002497, 118002497, 118002497, 118002497, 118002497, 118002497, 118002497, 118002497, 106444152, 67705444, 67705444, 67705444, 118002497, 67705444, 67705444, 67705444, 118002497, 63344048, 48573690, 82099265, 82099269, 133810106, 161621010],[3325463, 3325463, 3325463, 3325463, 3325463, 3325463, 3325463, 3325463, 3325463, 3325463, 3708281, 5943416, 5943416, 5943416, 3325463, 5943416, 5943416, 5943416, 3325463, 6365752, 8359526, 4866280, 4866280, 2911009, 2378040]⟩,
⟨47901,112745938226,19124010000,0,0,0,0,[115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 98579548, 62703040, 62703040, 62703040, 115209246, 62703040, 62703040, 62703040, 115209246, 58663885, 47739561, 80404006, 80404010, 133709473, 160586905],[3403690, 3403690, 3403690, 3403690, 3403690, 3403690, 3403690, 3403690, 3403690, 3403690, 4022004, 6431576, 6431576, 6431576, 3403690, 6431576, 6431576, 6431576, 3403690, 6885444, 8506268, 4967129, 4967129, 2913219, 2395265]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_29_25_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_25_0 lg mn ≤ 99161981692059324 := by decide +kernel
theorem cert : Cert pk2_29_29_25_0 ![5000000000000,1490000000000,0,0] 99161981692059324 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_25_0 99161981692059324 ≤ 101441457276057228 := by decide +kernel
end pk2_29_29_25_0_v

namespace pk2_29_29_28_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227889250070,0,0,516634447],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![180541094378,83550081587,0,259140027],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1339513567],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12899608837,0,303213037],
![0,0,0,0],
![638344864895,355779258038,55198528873,1949335621],
![2817352138239,0,0,0],
![40170568941746,0,0,0],
![0,1145137327484,72070157784,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1070413287221,100718536375,18447557328,559007265]
  | some i => match i.val with
    | 1 => ![448961411439,130072965807,17287813781,402054099]
    | 3 => ![414257557146,120135312859,19536461080,437450908]
    | 4 => ![414257557146,130072965807,17287813726,437450908]
    | 5 => ![1000601797436,98339528549,17575247991,600842089]
    | 7 => ![1081087536176,100380552683,18631517124,552610761]
    | 9 => ![982968506630,97592014033,18643456561,611408951]
    | 10 => ![1081214366398,100384151999,18633704118,552534607]
    | 12 => ![948797538184,96834068778,18046256111,635558236]
    | 13 => ![1112738033940,101482515991,20134576580,537133221]
    | 15 => ![1626286619485,98339528549,17575247991,595656958]
    | 16 => ![1895051628316,137188911367,37339628858,300524150]
    | 17 => ![1333535825400,99060415276,17830980178,580446733]
    | 18 => ![1296250708404,100073216016,18445148464,559091035]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130051178033,17283943219,140361184,2767113,103142248,3829079,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 91194348, 91194348, 89095259, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 75635097, 80524835, 132401847, 160586905],[5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 4363132, 4363132, 4469178, 8021899, 8021899, 8021899, 4363132, 8021899, 8021899, 8021899, 4363132, 8397497, 11065507, 5297092, 4959941, 2941942, 2395265]⟩,
⟨67524,120115130090,19532227345,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 75026524, 83022852, 132298554, 160586905],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 4549611, 4549611, 4549611, 8369623, 8369623, 8369623, 4549611, 8369623, 8369623, 8369623, 4549611, 8760576, 11332644, 5339199, 4811337, 2944211, 2395265]⟩,
⟨67524,130051178033,17283943164,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 75026524, 80524835, 132298554, 160586905],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 4549611, 4549611, 4549611, 8369623, 8369623, 8369623, 4549611, 8369623, 8369623, 8369623, 4549611, 8760576, 11332644, 5339199, 4959941, 2944211, 2395265]⟩,
⟨52162,98322865960,17571387473,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 108468264, 108468264, 90576592, 57612627, 57612627, 57612627, 108468264, 57612627, 57612627, 57612627, 108468264, 53901381, 44888167, 80844140, 80844145, 133365465, 160906215],[3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3637886, 3637886, 4394341, 7016866, 7016866, 7016866, 3637886, 7016866, 7016866, 7016866, 3637886, 7514746, 9062354, 4940946, 4940946, 2920776, 2389946]⟩,
⟨53724,100363560454,18627481832,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 96020232, 61075139, 61075139, 61075139, 114987192, 61075139, 61075139, 61075139, 114987192, 57140849, 46873812, 82017547, 82017552, 133605024, 161480706],[3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 4130219, 6607385, 6607385, 6607385, 3411169, 6607385, 6607385, 6607385, 3411169, 7077574, 8670284, 4871141, 4871141, 2915514, 2380377]⟩,
⟨51492,97575472173,18639426490,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 115060878, 115060878, 96081764, 61114277, 61114277, 61114277, 115060878, 61114277, 61114277, 61114277, 115060878, 57177466, 44453140, 81003234, 82030815, 133312981, 161280909],[3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3408607, 3408607, 4127618, 6602872, 6602872, 6602872, 3408607, 6602872, 6602872, 6602872, 3408607, 7072863, 9152176, 4931482, 4870352, 2921928, 2383705]⟩,
⟨54930,100367159189,18629671188,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 96031502, 61082307, 61082307, 61082307, 115000688, 61082307, 61082307, 61082307, 115000688, 57147555, 46876942, 82019977, 82019981, 133605401, 161480964],[3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 4129743, 6606558, 6606558, 6606558, 3410700, 6606558, 6606558, 6606558, 3410700, 7076712, 8669691, 4870997, 4870996, 2915505, 2380372]⟩,
⟨51440,96817649332,18042315144,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 111375164, 111375164, 93004003, 59156619, 59156619, 59156619, 111375164, 59156619, 59156619, 59156619, 111375164, 55345915, 43610116, 80404006, 81367387, 133211274, 161211328],[3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3536789, 3536789, 4271708, 6828624, 6828624, 6828624, 3536789, 6828624, 6828624, 6828624, 3536789, 7308546, 9331954, 4967129, 4909819, 2924162, 2384864]⟩,
⟨59598,101465345786,20130262676,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 124263552, 124263552, 103766471, 66002255, 66002255, 66002255, 124263552, 66002255, 66002255, 66002255, 124263552, 61750574, 47654654, 83278895, 83687297, 133699229, 161545155],[3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3150119, 3150119, 3802685, 6098048, 6098048, 6098048, 3150119, 6098048, 6098048, 6098048, 3150119, 6529496, 8522353, 4796105, 4771809, 2913444, 2379303]⟩,
⟨49350,98322865960,17571399403,0,0,0,0,[107346847, 107346847, 107346847, 107346847, 107346847, 107346847, 107346847, 107346847, 108468264, 108468264, 90576592, 57612627, 57612627, 57612627, 108468264, 57612627, 57612627, 57612627, 108468264, 53901381, 60324295, 80844140, 80844145, 135227763, 160906215],[3676887, 3676887, 3676887, 3676887, 3676887, 3676887, 3676887, 3676887, 3637886, 3637886, 4394341, 7016866, 7016866, 7016866, 3637886, 7016866, 7016866, 7016866, 3637886, 7514746, 6693970, 4940946, 4940946, 2879870, 2389946]⟩,
⟨29424,137165974315,37332673973,0,0,0,0,[201562473, 201562473, 201562473, 201562473, 201562473, 201562473, 201562473, 201562473, 202924353, 202924353, 170456466, 122401417, 122401417, 122401417, 220765280, 122401417, 122401417, 122401417, 202924353, 114516661, 66954936, 96997687, 102800346, 136027719, 163138155],[1855081, 1855081, 1855081, 1855081, 1855081, 1855081, 1855081, 1855081, 1838628, 1838628, 2230868, 3202269, 3202269, 3202269, 1691673, 3202269, 3202269, 3202269, 1838628, 3427534, 6011554, 4088890, 3843536, 2862299, 2352769]⟩,
⟨50208,99043636258,17827082965,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 91894547, 58450932, 58450932, 58450932, 110046556, 58450932, 58450932, 58450932, 110046556, 54685686, 53101906, 81128233, 81128237, 134356415, 161190307],[3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 4327758, 6910001, 6910001, 6910001, 3582996, 6910001, 6910001, 6910001, 3582996, 7402768, 7628890, 4924046, 4924045, 2899009, 2385214]⟩,
⟨47855,100056273423,18441161600,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 95059753, 60464211, 60464211, 60464211, 113836988, 60464211, 60464211, 60464211, 113836988, 56569275, 52182053, 81810511, 81810515, 134245439, 161872585],[3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 4170831, 6677836, 6677836, 6677836, 3451171, 6677836, 6677836, 6677836, 3451171, 7151124, 7766567, 4883458, 4883457, 2901447, 2373849]⟩,
⟨54277,100701489559,18443521035,0,0,0,0,[113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 95072168, 60472108, 60472108, 60472108, 113851856, 60472108, 60472108, 60472108, 113851856, 56576663, 46610470, 81813187, 81813191, 133573253, 161458970],[3450654, 3450654, 3450654, 3450654, 3450654, 3450654, 3450654, 3450654, 3450654, 3450654, 4170306, 6676925, 6676925, 6676925, 3450654, 6676925, 6676925, 6676925, 3450654, 7150174, 8720174, 4883298, 4883298, 2916212, 2380739]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_29_28_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_28_0 lg mn ≤ 95274894284905155 := by decide +kernel
theorem cert : Cert pk2_29_29_28_0 ![5000000000000,1490000000000,0,0] 95274894284905155 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_28_0 95274894284905155 ≤ 97600392606636346 := by decide +kernel
end pk2_29_29_28_0_v

namespace pk2_29_29_29_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227889250070,0,0,516634447],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![180541094378,83550081587,0,259140027],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1339513567],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12912155782,0,303213037],
![0,0,0,0],
![638344864895,355766711092,55239833626,1949335621],
![2817352138239,0,0,0],
![40170568941746,0,0,0],
![0,1145137327484,72035202145,0],
![34414380113496,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![984195272531,99914317385,17281464711,610674545]
  | some i => match i.val with
    | 1 => ![448961411439,130101025024,17281464686,402054099]
    | 3 => ![414257557146,120161287825,19530583539,437450908]
    | 4 => ![414257557146,130101025026,17281464612,437450908]
    | 5 => ![1000601797436,98404248973,17557020292,600842089]
    | 7 => ![1081087536176,100380552683,18631517287,552610761]
    | 9 => ![982968506630,97592014033,18643456670,611408951]
    | 10 => ![1081214366398,100384151999,18633703807,552534607]
    | 12 => ![948797538184,96834068778,18046256111,635558236]
    | 13 => ![1112738033940,106013304524,19176983464,537133221]
    | 15 => ![1391284631828,98404248973,17557020292,594285094]
    | 16 => ![1676096510279,125997454593,33400655059,361401685]
    | 17 => ![1118230312993,99060415276,17830980255,580446677]
    | 18 => ![1075777827363,100073216016,18445148166,559091035]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130079232718,17277595149,140361184,2767113,103142248,3829079,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 91194348, 91194348, 89062538, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 75635097, 80563667, 132401847, 160586905],[5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 4363132, 4363132, 4470831, 8021899, 8021899, 8021899, 4363132, 8021899, 8021899, 8021899, 4363132, 8397497, 11065507, 5297092, 4957631, 2941942, 2395265]⟩,
⟨67524,120141100861,19526350753,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 75026524, 83062208, 132298554, 160586905],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 4549611, 4549611, 4549611, 8369623, 8369623, 8369623, 4549611, 8369623, 8369623, 8369623, 4549611, 8760576, 11332644, 5339199, 4808995, 2944211, 2395265]⟩,
⟨67524,130079232720,17277595075,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 75026524, 80563667, 132298554, 160586905],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 4549611, 4549611, 4549611, 8369623, 8369623, 8369623, 4549611, 8369623, 8369623, 8369623, 4549611, 8760576, 11332644, 5339199, 4957631, 2944211, 2395265]⟩,
⟨52162,98387575931,17553162718,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 108355769, 108355769, 90482652, 57552875, 57552875, 57552875, 108355769, 57552875, 57552875, 57552875, 108355769, 53845479, 44888167, 80869777, 80869781, 133365465, 160893019],[3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3641799, 3641799, 4399087, 7024555, 7024555, 7024555, 3641799, 7024555, 7024555, 7024555, 3641799, 7522728, 9062354, 4939421, 4939421, 2920776, 2390166]⟩,
⟨53724,100363560454,18627481995,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 96020232, 61075139, 61075139, 61075139, 114987192, 61075139, 61075139, 61075139, 114987192, 57140849, 46873812, 82063433, 82063437, 133605024, 161480706],[3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 4130219, 6607385, 6607385, 6607385, 3411169, 6607385, 6607385, 6607385, 3411169, 7077574, 8670284, 4868412, 4868411, 2915514, 2380377]⟩,
⟨51492,97575472173,18639426599,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 115060878, 115060878, 96081764, 61114277, 61114277, 61114277, 115060878, 61114277, 61114277, 61114277, 115060878, 57177466, 44453140, 81003234, 82076701, 133312981, 161280909],[3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3408607, 3408607, 4127618, 6602872, 6602872, 6602872, 3408607, 6602872, 6602872, 6602872, 3408607, 7072863, 9152176, 4931482, 4867622, 2921928, 2383705]⟩,
⟨54930,100367159189,18629670877,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 96031502, 61082307, 61082307, 61082307, 115000688, 61082307, 61082307, 61082307, 115000688, 57147555, 46876942, 82065862, 82065866, 133605401, 161480964],[3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 4129743, 6606558, 6606558, 6606558, 3410700, 6606558, 6606558, 6606558, 3410700, 7076712, 8669691, 4868267, 4868267, 2915505, 2380372]⟩,
⟨51440,96817649332,18042315144,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 111375164, 111375164, 93004003, 59156619, 59156619, 59156619, 111375164, 59156619, 59156619, 59156619, 111375164, 55345915, 43610116, 80404006, 81413272, 133211274, 161211328],[3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3536789, 3536789, 4271708, 6828624, 6828624, 6828624, 3536789, 6828624, 6828624, 6828624, 3536789, 7308546, 9331954, 4967129, 4907089, 2924162, 2384864]⟩,
⟨59598,105995402563,19172824218,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 98831373, 62863209, 62863209, 62863209, 118353620, 62863209, 62863209, 62863209, 118353620, 58813736, 47654654, 82669390, 82669394, 133699229, 161545155],[3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 4011356, 6415128, 6415128, 6415128, 3315630, 6415128, 6415128, 6415128, 3315630, 6868164, 8522353, 4832364, 4832363, 2913444, 2379303]⟩,
⟨49350,98387575931,17553174649,0,0,0,0,[107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 108355769, 108355769, 90482652, 57552875, 57552875, 57552875, 108355769, 57552875, 57552875, 57552875, 108355769, 53845479, 54526615, 80869777, 80869781, 134528299, 160893019],[3668414, 3668414, 3668414, 3668414, 3668414, 3668414, 3668414, 3668414, 3641799, 3641799, 4399087, 7024555, 7024555, 7024555, 3641799, 7024555, 7024555, 7024555, 3641799, 7522728, 7425479, 4939421, 4939421, 2895234, 2390166]⟩,
⟨29424,125976325045,33394336348,0,0,0,0,[178273837, 178273837, 178273837, 170456466, 170456466, 178273837, 178273837, 178273837, 197476644, 197476644, 170456466, 109489232, 109489232, 109489232, 197476644, 109489232, 109489232, 109489232, 197476644, 102436242, 61553140, 93158048, 98470435, 135376017, 162692304],[2136427, 2136427, 2136427, 2230868, 2230868, 2136427, 2136427, 2136427, 1904441, 1904441, 2230868, 3602379, 3602379, 3602379, 1904441, 3602379, 3602379, 3602379, 1904441, 3858931, 6552263, 4263926, 4026617, 2876613, 2360195]⟩,
⟨50208,99043636258,17827083042,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 91894547, 58450932, 58450932, 58450932, 110046556, 58450932, 58450932, 58450932, 110046556, 54685686, 47790154, 81174118, 81174123, 133715576, 161197360],[3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 4327758, 6910001, 6910001, 6910001, 3582996, 6910001, 6910001, 6910001, 3582996, 7402768, 8496683, 4921316, 4921316, 2913085, 2385096]⟩,
⟨47855,100056273423,18441161302,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 95059753, 60464211, 60464211, 60464211, 113836988, 60464211, 60464211, 60464211, 113836988, 56569275, 46742818, 81856396, 81856400, 133589220, 161469894],[3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 4170831, 6677836, 6677836, 6677836, 3451171, 6677836, 6677836, 6677836, 3451171, 7151124, 8695101, 4880728, 4880728, 2915861, 2380557]⟩,
⟨47901,99897400456,17277650226,0,0,0,0,[104681491, 104681491, 104681491, 104681491, 104681491, 104681491, 104681491, 104681491, 106655138, 106655138, 89062538, 56649589, 56649589, 56649589, 106655138, 56649589, 56649589, 56649589, 106655138, 52758239, 44483406, 80563663, 80563667, 133316632, 160586905],[3769583, 3769583, 3769583, 3769583, 3769583, 3769583, 3769583, 3769583, 3700944, 3700944, 4470831, 7140789, 7140789, 7140789, 3700944, 7140789, 7140789, 7140789, 3700944, 7677957, 9145926, 4957631, 4957631, 2921848, 2395265]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_29_29_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_29_0 lg mn ≤ 94154607375201310 := by decide +kernel
theorem cert : Cert pk2_29_29_29_0 ![5000000000000,1490000000000,0,0] 94154607375201310 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_29_0 94154607375201310 ≤ 96434082959199214 := by decide +kernel
end pk2_29_29_29_0_v

namespace pk2_29_29_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227889250070,0,0,516634447],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![522570413189,109738015170,1953469860,172077349],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1206814502],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8107705059,0,222341102],
![0,0,0,0],
![389366746376,384030081382,61470456067,1787366109],
![4191503838858,0,0,0],
![40402784017489,0,0,0],
![0,1070743107008,68254895717,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1070413287221,100718536375,18447557238,559742498]
  | some i => match i.val with
    | 1 => ![448961411439,129605337611,17393626964,402054099]
    | 3 => ![414257554518,119702420276,19634414301,437450814]
    | 4 => ![414257554518,129605337611,17393626964,437450814]
    | 5 => ![1000601797436,98591522587,17635065985,606385866]
    | 7 => ![1081087536176,100380552683,18631517074,552611326]
    | 9 => ![982968506630,97592014033,18643456565,618166431]
    | 10 => ![1081214366398,100384151999,18633703840,552534607]
    | 12 => ![948797538184,96833991793,18046256051,640997521]
    | 13 => ![1112738033940,101482515991,20134576568,537133221]
    | 15 => ![1624495202928,98591522587,17635065985,590342981]
    | 16 => ![2112033816217,137843363919,34591681146,297858738]
    | 17 => ![1333535825400,99060415276,17830980125,580447379]
    | 18 => ![1296250708404,100073216016,18445148401,559091035]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129583625362,17389739312,140361184,2767113,103142248,3829079,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 119403500, 119403500, 99708077, 54538404, 54538404, 54538404, 119403500, 54538404, 54538404, 54538404, 119403500, 54538404, 39196622, 84937980, 89779939, 137460021, 165603660],[5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 3286228, 3286228, 3974286, 7423796, 7423796, 7423796, 3286228, 7423796, 7423796, 7423796, 3286228, 7423796, 10403645, 4697407, 4434588, 2830838, 2311701]⟩,
⟨67524,119682307422,19630164746,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 123882262, 123882262, 111256307, 52960399, 52960399, 52960399, 123882262, 52960399, 52960399, 52960399, 123882262, 52960399, 38340451, 84428028, 92269224, 137356728, 165603660],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 3160797, 3160797, 3540923, 7649094, 7649094, 7649094, 3160797, 7649094, 7649094, 7649094, 3160797, 7649094, 10642971, 4727744, 4308829, 2833107, 2311701]⟩,
⟨67524,129583625362,17389739312,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 119403500, 119403500, 99708077, 52960399, 52960399, 52960399, 119403500, 52960399, 52960399, 52960399, 119403500, 52960399, 38340451, 84428028, 89779939, 137356728, 165603660],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 3286228, 3286228, 3974286, 7649094, 7649094, 7649094, 3286228, 7649094, 7649094, 7649094, 3286228, 7649094, 10642971, 4727744, 4434588, 2833107, 2311701]⟩,
⟨52162,98574819300,17631195806,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 120893578, 120893578, 100952369, 64212285, 64212285, 64212285, 120893578, 64212285, 64212285, 64212285, 120893578, 60075911, 47183812, 89695312, 90048153, 138423639, 165871874],[3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3244497, 3244497, 3921674, 6276595, 6276595, 6276595, 3244497, 6276595, 6276595, 6276595, 3244497, 6722613, 8611554, 4438863, 4421038, 2809672, 2307233]⟩,
⟨53724,100363560454,18627481782,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 127043329, 127043329, 106087729, 67478710, 67478710, 67478710, 127043329, 67478710, 67478710, 67478710, 127043329, 63131922, 49169457, 90878003, 91155108, 138663198, 166497461],[3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3072269, 3072269, 3720677, 5964001, 5964001, 5964001, 3072269, 5964001, 5964001, 5964001, 3072269, 6387535, 8256364, 4379114, 4365114, 2804410, 2296813]⟩,
⟨51492,97575472173,18639426494,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 127117016, 127117016, 106149261, 67517849, 67517849, 67517849, 127117016, 67517849, 67517849, 67517849, 127117016, 63168539, 46748785, 89436202, 91168371, 138371155, 166297664],[3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3070206, 3070206, 3718537, 5960448, 5960448, 5960448, 3070206, 5960448, 5960448, 5960448, 3070206, 6383775, 8693970, 4451954, 4364444, 2810825, 2300141]⟩,
⟨54930,100367159189,18629670910,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 127056825, 127056825, 106098998, 67485879, 67485879, 67485879, 127056825, 67485879, 67485879, 67485879, 127056825, 63138629, 49172587, 90879867, 91157537, 138663575, 166497719],[3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3071891, 3071891, 3720285, 5963350, 5963350, 5963350, 3071891, 5963350, 5963350, 5963350, 3071891, 6386846, 8255822, 4379020, 4364992, 2804402, 2296809]⟩,
⟨51440,96817572359,18042315084,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 123431302, 123431302, 103071499, 65560191, 65560191, 65560191, 123431302, 65560191, 65560191, 65560191, 123431302, 61336988, 45905761, 88934079, 90504943, 138269448, 166228083],[3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3173426, 3173426, 3832071, 6138183, 6138183, 6138183, 3173426, 6138183, 6138183, 6138183, 3173426, 6577189, 8853681, 4477321, 4397961, 2813059, 2301300]⟩,
⟨59598,101465345786,20130262664,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 136319690, 136319690, 113833968, 72405826, 72405826, 72405826, 136319690, 72405826, 72405826, 72405826, 136319690, 67741647, 49950299, 91343088, 92824853, 138757403, 166561910],[3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 2855885, 2855885, 3451277, 5545105, 5545105, 5545105, 2855885, 5545105, 5545105, 5545105, 2855885, 5940129, 8121154, 4355618, 4280759, 2802341, 2295739]⟩,
⟨49350,98574819300,17631207737,0,0,0,0,[108290157, 108290157, 108290157, 108290157, 108290157, 108290157, 108290157, 108290157, 120893578, 120893578, 100952369, 64212285, 64212285, 64212285, 120893578, 64212285, 64212285, 64212285, 120893578, 60075911, 62575743, 90048153, 90048153, 140280605, 165871874],[3644080, 3644080, 3644080, 3644080, 3644080, 3644080, 3644080, 3644080, 3244497, 3244497, 3921674, 6276595, 6276595, 6276595, 3244497, 6276595, 6276595, 6276595, 3244497, 6722613, 6444647, 4421038, 4421038, 2768883, 2307233]⟩,
⟨29424,137820321168,34585170075,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 188340796, 119797055, 119797055, 119797055, 202924353, 119797055, 119797055, 119797055, 202924353, 112080067, 74603699, 106027152, 108885214, 141731722, 168596744],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 2230868, 2014810, 3275206, 3275206, 3275206, 1838628, 3275206, 3275206, 3275206, 1838628, 3512274, 5370102, 3722784, 3623385, 2737009, 2261845]⟩,
⟨50208,99043636258,17827082912,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 122102693, 122102693, 101962043, 64854504, 64854504, 64854504, 122102693, 64854504, 64854504, 64854504, 122102693, 60676759, 55397551, 90265793, 90265793, 139414589, 166089515],[3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3210635, 3210635, 3878982, 6210648, 6210648, 6210648, 3210635, 6210648, 6210648, 6210648, 3210635, 6653325, 7301901, 4410043, 4410043, 2787905, 2303608]⟩,
⟨47855,100056273423,18441161537,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 125893125, 125893125, 105127249, 66867782, 66867782, 66867782, 125893125, 66867782, 66867782, 66867782, 125893125, 62560348, 54477698, 90948071, 90948071, 139303613, 166771793],[3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3104481, 3104481, 3754081, 6019467, 6019467, 6019467, 3104481, 6019467, 6019467, 6019467, 3104481, 6446228, 7432463, 4375574, 4375574, 2790343, 2292243]⟩,
⟨54277,100701489559,18443520945,0,0,0,0,[113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 125907993, 125907993, 105139664, 66875679, 66875679, 66875679, 125907993, 66875679, 66875679, 66875679, 125907993, 62567737, 48906115, 90721151, 90950747, 138631427, 166475725],[3450654, 3450654, 3450654, 3450654, 3450654, 3450654, 3450654, 3450654, 3104065, 3104065, 3753649, 6018750, 6018750, 6018750, 3104065, 6018750, 6018750, 6018750, 3104065, 6445469, 8301964, 4387038, 4375439, 2805108, 2297175]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_29_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_4_0 lg mn ≤ 98132178343447852 := by decide +kernel
theorem cert : Cert pk2_29_29_4_0 ![5000000000000,1490000000000,0,0] 98132178343447852 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_4_0 98132178343447852 ≤ 100457676665179043 := by decide +kernel
end pk2_29_29_4_0_v

namespace pk2_29_29_5_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227889250070,0,0,516634447],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![522570413189,108602387888,2336662158,155877927],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1223013923],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8157791723,0,192457683],
![0,0,0,0],
![389366746376,385115622000,61087263769,1817249527],
![4191503838858,0,0,0],
![40402784017489,0,0,0],
![0,1070743107008,68373845853,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![983821401327,99914228475,17274676497,617596870]
  | some i => match i.val with
    | 1 => ![448961411439,130131024841,17274676395,402054099]
    | 3 => ![414257554518,120189059244,19524299730,437450814]
    | 4 => ![414257554518,130131024841,17274676395,437450814]
    | 5 => ![1000601797436,98392940691,17552296871,606385866]
    | 7 => ![1081087536176,100380552683,18631517082,552611326]
    | 9 => ![982968506630,97592014033,18643456519,618166431]
    | 10 => ![1081214366398,100384151999,18633703802,552534706]
    | 12 => ![948797538184,96833991793,18046256069,640997521]
    | 13 => ![1112738033940,106013304524,19176983251,537133221]
    | 15 => ![1391426094768,98392940691,17552296871,594523385]
    | 16 => ![1873534693880,131971477909,30900218585,321772592]
    | 17 => ![1118230312993,99060415276,17830980024,580447379]
    | 18 => ![1075777859701,100073216016,18445148124,559091035]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130109227690,17270807955,140361184,2767113,103142248,3829079,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 121034310, 121034310, 101069888, 54538404, 54538404, 54538404, 121034310, 54538404, 54538404, 54538404, 121034310, 54538404, 39196622, 84937980, 89647797, 137460021, 165603660],[5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 3240556, 3240556, 3916705, 7423796, 7423796, 7423796, 3240556, 7423796, 7423796, 7423796, 3240556, 7423796, 10403645, 4697407, 4441264, 2830838, 2311701]⟩,
⟨67524,120168867794,19520067958,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 123882262, 123882262, 112663654, 52960399, 52960399, 52960399, 123882262, 52960399, 52960399, 52960399, 123882262, 52960399, 38340451, 84428028, 92146898, 137356728, 165603660],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 3160797, 3160797, 3491978, 7649094, 7649094, 7649094, 3160797, 7649094, 7649094, 7649094, 3160797, 7649094, 10642971, 4727744, 4315009, 2833107, 2311701]⟩,
⟨67524,130109227690,17270807955,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 121034310, 121034310, 101069888, 52960399, 52960399, 52960399, 121034310, 52960399, 52960399, 52960399, 121034310, 52307976, 38340451, 84428028, 89647797, 137356728, 165603660],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 3240556, 3240556, 3916705, 7649094, 7649094, 7649094, 3240556, 7649094, 7649094, 7649094, 3240556, 7746721, 10642971, 4727744, 4441264, 2833107, 2311701]⟩,
⟨52162,98376269476,17548440060,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 122747685, 122747685, 102500644, 65197089, 65197089, 65197089, 122747685, 65197089, 65197089, 65197089, 122747685, 60997277, 47183812, 89695312, 89956205, 138423639, 165912067],[3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3192572, 3192572, 3856208, 6175468, 6175468, 6175468, 3192572, 6175468, 6175468, 6175468, 3192572, 6616364, 8611554, 4438863, 4425683, 2809672, 2306564]⟩,
⟨53724,100363560454,18627481790,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 129408259, 129408259, 108062567, 68734837, 68734837, 68734837, 129408259, 68734837, 68734837, 68734837, 129408259, 64307133, 49169457, 90878003, 91155108, 138663198, 166497461],[3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3007696, 3007696, 3651996, 5849958, 5849958, 5849958, 3007696, 5849958, 5849958, 5849958, 3007696, 6266856, 8256364, 4379114, 4365114, 2804410, 2296813]⟩,
⟨51492,97575472173,18639426448,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 129481946, 129481946, 108124099, 68457768, 68457768, 68457768, 129481946, 68457768, 68457768, 68457768, 129481946, 64343750, 46748785, 89436202, 91168371, 138371155, 166297664],[3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3006078, 3006078, 3649856, 5875113, 5875113, 5875113, 3006078, 5875113, 5875113, 5875113, 3006078, 6263096, 8693970, 4451954, 4364444, 2810825, 2300141]⟩,
⟨54930,100367159189,18629670872,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 129421755, 129421755, 108073837, 68742005, 68742005, 68742005, 129421755, 68742005, 68742005, 68742005, 129421755, 64313839, 49172587, 90879867, 91157537, 138663575, 166497719],[3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3007400, 3007400, 3651604, 5849307, 5849307, 5849307, 3007400, 5849307, 5849307, 5849307, 3007400, 6266167, 8255822, 4379020, 4364992, 2804402, 2296809]⟩,
⟨51440,96817572359,18042315102,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 125796232, 125796232, 105046338, 66816317, 66816317, 66816317, 125796232, 66816317, 66816317, 66816317, 125796232, 62512199, 45905761, 88934079, 90504943, 138269448, 166228083],[3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3107195, 3107195, 3756895, 6024139, 6024139, 6024139, 3107195, 6024139, 6024139, 6024139, 3107195, 6451173, 8853681, 4477321, 4397961, 2813059, 2301300]⟩,
⟨59598,105995402563,19172824005,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 132774687, 132774687, 110873708, 70522907, 70522907, 70522907, 132774687, 70522907, 70522907, 70522907, 132774687, 65980020, 49950299, 91343088, 91761065, 138757403, 166561910],[3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 2933752, 2933752, 3554229, 5695031, 5695031, 5695031, 2933752, 5695031, 5695031, 5695031, 2933752, 6100066, 8121154, 4355618, 4334502, 2802341, 2295739]⟩,
⟨49350,98376269476,17548451990,0,0,0,0,[107548119, 107548119, 107548119, 107548119, 107548119, 107548119, 107548119, 107548119, 122747685, 122747685, 102500644, 65197089, 65197089, 65197089, 122747685, 65197089, 65197089, 65197089, 122747685, 60997277, 56825750, 89956205, 89956205, 139586894, 165912067],[3669887, 3669887, 3669887, 3669887, 3669887, 3669887, 3669887, 3669887, 3192572, 3192572, 3856208, 6175468, 6175468, 6175468, 3192572, 6175468, 6175468, 6175468, 3192572, 6616364, 7118121, 4425683, 4425683, 2784121, 2306564]⟩,
⟨29424,131949383512,30894303712,0,0,0,0,[190705356, 190705356, 190705356, 190705356, 190705356, 190705356, 190705356, 190705356, 202924353, 202924353, 171291137, 108952354, 108952354, 108952354, 202924353, 108952354, 108952354, 108952354, 202924353, 101933950, 68719741, 102522547, 104784377, 141021850, 168111096],[1986244, 1986244, 1986244, 1986244, 1986244, 1986244, 1986244, 1986244, 1838628, 1838628, 2220784, 3621050, 3621050, 3621050, 1838628, 3621050, 3621050, 3621050, 1838628, 3880170, 5851329, 3855282, 3766005, 2752602, 2269935]⟩,
⟨50208,99043636258,17827082811,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 124467623, 124467623, 103936881, 66110630, 66110630, 66110630, 124467623, 66110630, 66110630, 66110630, 124467623, 61851970, 50085799, 90265793, 90265793, 138773750, 166221656],[3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3144404, 3144404, 3795480, 6088208, 6088208, 6088208, 3144404, 6088208, 6088208, 6088208, 3144404, 6518970, 8097691, 4410043, 4410043, 2801982, 2301407]⟩,
⟨47855,100056273423,18441161260,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 128258055, 128258055, 107102087, 68123909, 68123909, 68123909, 128258055, 68123909, 68123909, 68123909, 128258055, 63735559, 49038463, 90799981, 90948071, 138647394, 166486649],[3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3038250, 3038250, 3685399, 5905424, 5905424, 5905424, 3038250, 5905424, 5905424, 5905424, 3038250, 6325549, 8279046, 4383055, 4375574, 2804757, 2296993]⟩,
⟨47901,99897311560,17270863108,0,0,0,0,[104641724, 104641724, 104641724, 104641724, 104641724, 104641724, 104641724, 104641724, 121034310, 121034310, 101069888, 64287035, 64287035, 64287035, 121034310, 64287035, 64287035, 64287035, 121034310, 60145845, 46769827, 89448735, 89647797, 138373693, 165603660],[3770967, 3770967, 3770967, 3770967, 3770967, 3770967, 3770967, 3770967, 3240556, 3240556, 3916705, 6268919, 6268919, 6268919, 3240556, 6268919, 6268919, 6268919, 3240556, 6714549, 8689984, 4451320, 4441264, 2810769, 2311701]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_29_5_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_5_0 lg mn ≤ 97012618804659887 := by decide +kernel
theorem cert : Cert pk2_29_29_5_0 ![5000000000000,1490000000000,0,0] 97012618804659887 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_5_0 97012618804659887 ≤ 99292094388657791 := by decide +kernel
end pk2_29_29_5_0_v

namespace pk2_29_29_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506240092664,0,0,419322960],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![16763581449,64823138955,0,232511960],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1143031565],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11140122830,0,275009785],
![0,0,0,0],
![523771535230,414326979721,58672669238,1939975300],
![4050384776016,0,0,0],
![40636954280622,0,0,0],
![0,1069478053874,70894582648,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1506013008750,111989284993,20159827741,509613526]
  | some i => match i.val with
    | 1 => ![448961411439,120273483910,19505196318,402054820]
    | 3 => ![414257560247,120273490470,19505196318,437450728]
    | 4 => ![414257560247,120273490470,19505196318,437450728]
    | 5 => ![1414335620173,111353199521,19762830644,543975797]
    | 7 => ![1542158901669,112751329145,20643686191,496065291]
    | 9 => ![1388166894703,109544928380,22466368764,554321648]
    | 10 => ![1541406588759,112735472639,20633614579,496347388]
    | 12 => ![1327493622029,108677068239,22009463415,582562706]
    | 13 => ![1562269939350,113175324329,20912895394,488527440]
    | 15 => ![2076704326486,111353199521,19762830644,520926242]
    | 16 => ![2489837019628,142811340867,44508485618,361401685]
    | 17 => ![1735939617733,111385722197,19776602254,520343948]
    | 18 => ![1698995809961,112529528270,20502854503,500008644]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,120253278825,19500967632,140361184,2767113,103142248,3829079,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 80298973, 80298973, 80298973, 57318519, 57318519, 57318519, 80298973, 57318519, 57318519, 57318519, 80298973, 54816007, 36900977, 81496986, 86847517, 137460021, 165603660],[5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 4974397, 4974397, 4974397, 7054712, 7054712, 7054712, 4974397, 7054712, 7054712, 7054712, 4974397, 7384162, 11065507, 4902109, 4583811, 2830838, 2311701]⟩,
⟨67524,120253285384,19500967632,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 77431913, 77431913, 77431913, 55271971, 55271971, 55271971, 77431913, 55271971, 55271971, 55271971, 77431913, 52858811, 36044806, 80987034, 86847517, 137356728, 165603660],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5172770, 5172770, 5172770, 7319062, 7319062, 7319062, 5172770, 7319062, 7319062, 7319062, 5172770, 7663598, 11332644, 4932446, 4583811, 2833107, 2311701]⟩,
⟨67524,120253285384,19500967632,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 77431913, 77431913, 77431913, 55271971, 55271971, 55271971, 77431913, 55271971, 55271971, 55271971, 77431913, 52858811, 36044806, 80987034, 86847517, 137356728, 165603660],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5172770, 5172770, 5172770, 7319062, 7319062, 7319062, 5172770, 7319062, 7319062, 7319062, 5172770, 7663598, 11332644, 4932446, 4583811, 2833107, 2311701]⟩,
⟨52162,111334435128,19758616815,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 118230365, 118230365, 101850611, 64783651, 64783651, 64783651, 118230365, 64783651, 64783651, 64783651, 118230365, 60610468, 48228166, 87133722, 87133722, 138826595, 165889865],[3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3319082, 3319082, 3883693, 6217923, 6217923, 6217923, 3319082, 6217923, 6217923, 6217923, 3319082, 6660970, 8419357, 4568275, 4568275, 2800821, 2306934]⟩,
⟨53724,112732338944,20639325919,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 106390230, 67671146, 67671146, 67671146, 127405584, 67671146, 67671146, 67671146, 127405584, 63311960, 51381669, 88112262, 88112262, 139207050, 166868405],[3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3710157, 5946530, 5946530, 5946530, 3062124, 5946530, 5946530, 5946530, 3062124, 6369047, 7892707, 4518839, 4518839, 2792464, 2290634]⟩,
⟨51492,109526456037,22461721264,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 116068433, 116068433, 115783694, 73646005, 73646005, 73646005, 116068433, 73646005, 73646005, 73646005, 116068433, 68901935, 47582564, 87859156, 90137076, 138748706, 166555960],[3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3379628, 3379628, 3387602, 5446358, 5446358, 5446358, 3379628, 5446358, 5446358, 5446358, 3379628, 5834787, 8536011, 4531626, 4416545, 2802532, 2295838]⟩,
⟨54930,112716484998,20629258648,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 106338323, 67638130, 67638130, 67638130, 127343424, 67638130, 67638130, 67638130, 127343424, 63281070, 51363107, 88101074, 88101074, 139204811, 166857217],[3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3711962, 5949528, 5949528, 5949528, 3063865, 5949528, 5949528, 5949528, 3063865, 6372219, 7895633, 4519404, 4519404, 2792513, 2290820]⟩,
⟨51440,108658736061,22004882360,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 111055901, 111055901, 111055901, 72148243, 72148243, 72148243, 111055901, 72148243, 72148243, 72148243, 111055901, 67500654, 46085706, 86967597, 89629501, 138568116, 166432413],[3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3547893, 3547893, 3547893, 5565615, 5565615, 5565615, 3547893, 5565615, 5565615, 5565615, 3547893, 5962009, 8819590, 4576667, 4442188, 2806498, 2297896]⟩,
⟨59598,113156265650,20908455786,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 107777640, 68553630, 68553630, 68553630, 129067050, 68553630, 68553630, 68553630, 129067050, 64137596, 51877822, 88411326, 88411326, 139266909, 166910480],[3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3661905, 5866410, 5866410, 5866410, 3015594, 5866410, 5866410, 5866410, 3015594, 6284265, 7814513, 4503730, 4503730, 2791149, 2289933]⟩,
⟨49350,111334435128,19758628746,0,0,0,0,[121925920, 121925920, 121925920, 121925920, 121925920, 121925920, 121925920, 121925920, 121969250, 121969250, 101850611, 64783651, 64783651, 64783651, 121969250, 64783651, 64783651, 64783651, 121969250, 60610468, 64569318, 87133722, 87133722, 140798079, 165889865],[3215586, 3215586, 3215586, 3215586, 3215586, 3215586, 3215586, 3215586, 3214372, 3214372, 3883693, 6217923, 6217923, 6217923, 3214372, 6217923, 6217923, 6217923, 3214372, 6660970, 6239933, 4568275, 4568275, 2757517, 2306934]⟩,
⟨29424,142787495752,44500372910,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 202924353, 202924353, 146945235, 170456466, 202924353, 145901346, 145901346, 145901346, 202924353, 145901346, 145901346, 145901346, 202924353, 136502791, 74761620, 104047551, 114623608, 142027734, 168799256],[2230868, 2230868, 2230868, 2230868, 2230868, 1838628, 1838628, 1838628, 2622493, 2230868, 1838628, 2645422, 2645422, 2645422, 1838628, 2645422, 2645422, 2645422, 1838628, 2851864, 5357528, 3791631, 3423814, 2730507, 2258472]⟩,
⟨50208,111366952552,19772390809,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 101921585, 64828795, 64828795, 64828795, 122054244, 64828795, 64828795, 64828795, 122054244, 60625955, 56162389, 87149021, 87149021, 139783822, 165905164],[3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3880692, 6213288, 6213288, 6213288, 3211992, 6213288, 6213288, 6213288, 3211992, 6659184, 7203482, 4567502, 4567502, 2779795, 2306679]⟩,
⟨47855,112510573891,20498535304,0,0,0,0,[126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 105664431, 67209491, 67209491, 67209491, 126536418, 67209491, 67209491, 67209491, 126536418, 62880043, 55250955, 87955812, 87955812, 139673862, 166711956],[3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3735399, 5988443, 5988443, 5988443, 3086466, 5988443, 5988443, 5988443, 3086466, 6413400, 7322063, 4526743, 4526743, 2782210, 2293240]⟩,
⟨54277,111970417867,20155514904,0,0,0,0,[124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 103896594, 66085030, 66085030, 66085030, 124419378, 66085030, 66085030, 66085030, 124419378, 61828017, 50489919, 87574745, 87574745, 139099465, 166330888],[3145755, 3145755, 3145755, 3145755, 3145755, 3145755, 3145755, 3145755, 3145755, 3145755, 3797183, 6090533, 6090533, 6090533, 3145755, 6090533, 6090533, 6090533, 3145755, 6521429, 8033247, 4545994, 4545994, 2794827, 2299587]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_29_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_8_0 lg mn ≤ 102443439853625163 := by decide +kernel
theorem cert : Cert pk2_29_29_8_0 ![5000000000000,1490000000000,0,0] 102443439853625163 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_8_0 102443439853625163 ≤ 104768938175356354 := by decide +kernel
end pk2_29_29_8_0_v

namespace pk2_29_29_9_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506240092664,0,0,419322960],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,64761104410,0,232511960],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1186080236],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11546388139,0,278307695],
![0,0,0,0],
![540535116679,413935670134,59157835899,1874349871],
![4074889441990,0,0,0],
![40612449614648,0,0,0],
![0,1069525132697,70786489976,0],
![35178662539286,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1394530589565,112764841713,19128122439,551399092]
  | some i => match i.val with
    | 1 => ![448961411439,121939921537,19128122439,402054661]
    | 3 => ![414257585087,121425440459,19244540023,437450714]
    | 4 => ![414257585087,121939921537,19128122439,437450714]
    | 5 => ![1414335620173,112764841713,19128122439,547758315]
    | 7 => ![1542158901669,112751329145,20643686238,496065291]
    | 9 => ![1388166894703,109544928380,22252891441,554321648]
    | 10 => ![1541406588759,112735472639,20633614201,496347388]
    | 12 => ![1327493622029,108677068239,22009463150,582562706]
    | 13 => ![1562269939350,113175324329,20912895599,488527440]
    | 15 => ![1812849351880,112764841713,19128122439,547758315]
    | 16 => ![2257291231766,135448548444,39393368753,361401685]
    | 17 => ![1477384613248,111385722197,19776602623,520343948]
    | 18 => ![1426083643943,110304169418,20657455398,539572438]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,121919447310,19123954654,140361184,2767113,103142248,3829079,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 56329940, 56329940, 56329940, 78914049, 56329940, 56329940, 56329940, 78914049, 53870589, 36900977, 81857068, 86967597, 137460021, 165603660],[5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 7181922, 7181922, 7181922, 5070220, 7181922, 7181922, 7181922, 5070220, 7519143, 11065507, 4880688, 4576667, 2830838, 2311701]⟩,
⟨67524,121405049325,19240353435,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 54283393, 54283393, 54283393, 76046988, 54283393, 54283393, 54283393, 76046988, 51913394, 36044806, 81347116, 87096925, 137356728, 165603660],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 7460205, 7460205, 7460205, 5268593, 7460205, 7460205, 7460205, 5268593, 7808907, 11332644, 4911025, 4570134, 2833107, 2311701]⟩,
⟨67524,121919447310,19123954654,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 54283393, 54283393, 54283393, 76046988, 54283393, 54283393, 54283393, 76046988, 51913394, 36044806, 81347116, 86967597, 137356728, 165603660],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 7460205, 7460205, 7460205, 5268593, 7460205, 7460205, 7460205, 5268593, 7808907, 11332644, 4911025, 4576667, 2833107, 2311701]⟩,
⟨52162,112745849330,19124011121,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 98579548, 62703040, 62703040, 62703040, 116845440, 62703040, 62703040, 62703040, 116845440, 58663885, 48228166, 86967597, 86967597, 138826595, 165603660],[3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 4022004, 6431576, 6431576, 6431576, 3357868, 6431576, 6431576, 6431576, 3357868, 6885444, 8419357, 4576667, 4576667, 2800821, 2311701]⟩,
⟨53724,112732338944,20639325966,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 106390230, 67671146, 67671146, 67671146, 127405584, 67671146, 67671146, 67671146, 127405584, 63311960, 51381669, 88651233, 88651233, 139207050, 166869529],[3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3710157, 5946530, 5946530, 5946530, 3062124, 5946530, 5946530, 5946530, 3062124, 6369047, 7892707, 4491610, 4491610, 2792464, 2290615]⟩,
⟨51492,109526456037,22248278419,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 72946215, 72946215, 72946215, 114683508, 72946215, 72946215, 72946215, 114683508, 68247223, 47582564, 88219237, 90438895, 138748706, 166555960],[3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 5502078, 5502078, 5502078, 3421731, 5502078, 5502078, 5502078, 3421731, 5894228, 8536011, 4513435, 4401298, 2802532, 2295838]⟩,
⟨54930,112716484998,20629258270,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 106338323, 67638130, 67638130, 67638130, 127343424, 67638130, 67638130, 67638130, 127343424, 63281070, 51363107, 88640044, 88640044, 139204811, 166867997],[3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3711962, 5949528, 5949528, 5949528, 3063865, 5949528, 5949528, 5949528, 3063865, 6372219, 7895633, 4492175, 4492175, 2792513, 2290641]⟩,
⟨51440,108658736061,22004882095,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 72148243, 72148243, 72148243, 109670976, 72148243, 72148243, 72148243, 109670976, 67500654, 46085706, 87327678, 90168471, 138568116, 166432413],[3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 5565615, 5565615, 5565615, 3596058, 5565615, 5565615, 5565615, 3596058, 5962009, 8819590, 4558476, 4414959, 2806498, 2297896]⟩,
⟨59598,113156265650,20908455991,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 107777640, 68553630, 68553630, 68553630, 129067050, 68553630, 68553630, 68553630, 129067050, 64137596, 51877822, 88950297, 88950297, 139266909, 166910480],[3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3661905, 5866410, 5866410, 5866410, 3015594, 5866410, 5866410, 5866410, 3015594, 6284265, 7814513, 4476501, 4476501, 2791149, 2289933]⟩,
⟨49350,112745849330,19124023051,0,0,0,0,[116011718, 118052051, 118052051, 118052051, 118052051, 118052051, 118052051, 118052051, 118052051, 118052051, 98579548, 62703040, 62703040, 62703040, 118052051, 62703040, 62703040, 62703040, 118052051, 58663885, 58059812, 86967597, 86967597, 140012737, 165603660],[3381217, 3324076, 3324076, 3324076, 3324076, 3324076, 3324076, 3324076, 3324076, 3324076, 4022004, 6431576, 6431576, 6431576, 3324076, 6431576, 6431576, 6431576, 3324076, 6885444, 6959323, 4576667, 4576667, 2774767, 2311701]⟩,
⟨29424,135425892474,39386082174,0,0,0,0,[170456466, 186486298, 170456466, 186486298, 186486298, 186486298, 186486298, 170456466, 186486298, 186486298, 146945235, 129133695, 129133695, 129133695, 186486298, 129133695, 129133695, 129133695, 186486298, 120815265, 69024536, 100990510, 109480208, 141335581, 168325730],[2230868, 2037214, 2230868, 2037214, 2037214, 2037214, 2037214, 2230868, 2037214, 2037214, 2622493, 3013727, 3013727, 3013727, 2037214, 3013727, 3013727, 3013727, 2037214, 3246690, 5823656, 3920061, 3602693, 2745710, 2266360]⟩,
⟨50208,111366952552,19772391178,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 101921585, 64828795, 64828795, 64828795, 122054244, 64828795, 64828795, 64828795, 122054244, 60652705, 49783636, 87687992, 87687992, 139014255, 166324055],[3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3880692, 6213288, 6213288, 6213288, 3211992, 6213288, 6213288, 6213288, 3211992, 6656099, 8150013, 4540273, 4540273, 2796699, 2299701]⟩,
⟨47855,110285574451,20653111230,0,0,0,0,[117816006, 117816006, 117816006, 117816006, 117816006, 117816006, 117816006, 117816006, 117816006, 117816006, 106461191, 67716283, 67716283, 67716283, 117816006, 67716283, 67716283, 67716283, 117816006, 63354188, 48518000, 88666529, 88666529, 138861562, 166633168],[3330686, 3330686, 3330686, 3330686, 3330686, 3330686, 3330686, 3330686, 3330686, 3330686, 3707689, 5942432, 5942432, 5942432, 3330686, 5942432, 5942432, 5942432, 3330686, 6364711, 8369169, 4490837, 4490837, 2800053, 2294552]⟩,
⟨47901,112745849330,19124009705,0,0,0,0,[115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 98579548, 62703040, 62703040, 62703040, 115209246, 62703040, 62703040, 62703040, 115209246, 58663885, 47739561, 86967597, 86967597, 138767647, 165603660],[3403690, 3403690, 3403690, 3403690, 3403690, 3403690, 3403690, 3403690, 3403690, 3403690, 4022004, 6431576, 6431576, 6431576, 3403690, 6431576, 6431576, 6431576, 3403690, 6885444, 8506268, 4576667, 4576667, 2802116, 2311701]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_29_9_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_9_0 lg mn ≤ 100948355797138937 := by decide +kernel
theorem cert : Cert pk2_29_29_9_0 ![5000000000000,1490000000000,0,0] 100948355797138937 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_9_0 100948355797138937 ≤ 103227831381136841 := by decide +kernel
end pk2_29_29_9_0_v

namespace pk2_29_4_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506240092664,0,0,419322960],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![709750091178,121771852783,531403649,211100094],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1112721853],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,4609509240,1068753268,156884823],
![0,0,0,0],
![8077081805,418156974129,70950070915,1467073512],
![6145849829577,0,0,0],
![39840303583257,0,0,0],
![0,994485626234,60782742912,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1611060997412,114493752570,21566024206,474118820]
  | some i => match i.val with
    | 1 => ![448961423511,119583193888,19661391999,402054224]
    | 3 => ![414257554518,119583208621,19661391999,437450629]
    | 4 => ![414257554518,119583208621,19661391999,437450629]
    | 5 => ![1414335620173,111385901890,19776602446,555719147]
    | 7 => ![1542158901669,112751329145,20643686182,496065291]
    | 9 => ![1388166894703,109544928380,22466368811,567946198]
    | 10 => ![1541406588759,112735472639,20633614626,496347388]
    | 12 => ![1327493622029,108676698659,22009463262,596294448]
    | 13 => ![1562269939350,113175324329,20912895355,488527440]
    | 15 => ![2539287766278,111385901890,19776602446,520344145]
    | 16 => ![3378039979216,142811340867,46452945028,361401685]
    | 17 => ![2159146695216,111385901890,19776602446,520344145]
    | 18 => ![2132359775672,112529528270,20502854225,500008644]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,119563100290,19657138087,140361184,2767113,103142248,3829079,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 124622845, 124622845, 104066499, 62731061, 62731061, 62731061, 124622845, 62731061, 62731061, 62731061, 131218819, 62731061, 41274909, 95998810, 102437564, 141853527, 169960505],[5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 3140056, 3140056, 3790972, 6428698, 6428698, 6428698, 3140056, 6428698, 6428698, 6428698, 2967927, 6428698, 9872531, 4131125, 3858875, 2734334, 2239129]⟩,
⟨67524,119563115020,19657138087,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 124622845, 124622845, 104066499, 61423510, 61423510, 61423510, 124622845, 61423510, 61423510, 61423510, 131218819, 61423510, 40418738, 95572722, 102437564, 141750234, 169960505],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 3140056, 3140056, 3790972, 6567212, 6567212, 6567212, 3140056, 6567212, 6567212, 6567212, 2967927, 6567212, 10083530, 4149141, 3858875, 2736602, 2239129]⟩,
⟨67524,119563115020,19657138087,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 124622845, 124622845, 104066499, 61423510, 61423510, 61423510, 124622845, 61423510, 61423510, 61423510, 131218819, 61423510, 40418738, 95572722, 102437564, 141750234, 169960505],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 3140056, 3140056, 3790972, 6567212, 6567212, 6567212, 3140056, 6567212, 6567212, 6567212, 2967927, 6567212, 10083530, 4149141, 3858875, 2736602, 2239129]⟩,
⟨52162,111367132215,19772386393,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 125333883, 125333883, 104660252, 66570736, 66570736, 66570736, 125333883, 66570736, 66570736, 66570736, 131929857, 65560191, 52602098, 101635976, 102565551, 143220101, 170088492],[3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3120143, 3120143, 3770322, 6046436, 6046436, 6046436, 3120143, 6046436, 6046436, 6046436, 2952309, 6138183, 7700367, 3892769, 3853464, 2704317, 2236997]⟩,
⟨53724,112732338944,20639325910,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 130685223, 130685223, 109128897, 69413087, 69413087, 69413087, 130685223, 69413087, 69413087, 69413087, 137281197, 68219446, 55755601, 103205369, 103528792, 143600556, 171051733],[3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 2979648, 2979648, 3614911, 5788380, 5788380, 5788380, 2979648, 5788380, 5788380, 5788380, 2834766, 5896750, 7255827, 3826410, 3812735, 2695960, 2223677]⟩,
⟨51492,109526456037,22461721311,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 141934186, 141934186, 118522361, 75387946, 75387946, 75387946, 141934186, 75387946, 75387946, 75387946, 148530160, 73809421, 51956496, 101314681, 105553606, 143142212, 170912805],[3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 2732562, 2732562, 3310904, 5314192, 5314192, 5314192, 2732562, 5314192, 5314192, 5314192, 2596093, 5433346, 7802114, 3906354, 3739253, 2706027, 2225355]⟩,
⟨54930,112716484998,20629258695,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 130623063, 130623063, 109076990, 69380071, 69380071, 69380071, 130623063, 69380071, 69380071, 69380071, 137219037, 68188556, 55737039, 103196131, 103517604, 143598317, 171040544],[3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 2981013, 2981013, 3616716, 5791378, 5791378, 5791378, 2981013, 5791378, 5791378, 5791378, 2836131, 5899555, 7258216, 3826801, 3813208, 2696009, 2223812]⟩,
⟨51440,108658366541,22004882207,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 139114324, 139114324, 116167632, 73890184, 73890184, 73890184, 139114324, 73890184, 73890184, 73890184, 145710298, 72408140, 50459638, 100569744, 104905766, 142961622, 170789258],[3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 2794501, 2794501, 3376850, 5426915, 5426915, 5426915, 2794501, 5426915, 5426915, 5426915, 2649619, 5544921, 8038020, 3937852, 3761784, 2709994, 2226848]⟩,
⟨59598,113156265650,20908455747,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 132346689, 132346689, 110516307, 70295570, 70295570, 70295570, 132346689, 70295570, 70295570, 70295570, 138942663, 69045082, 56251754, 103452288, 103827856, 143660415, 171267325],[3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 2943153, 2943153, 3566659, 5713132, 5713132, 5713132, 2943153, 5713132, 5713132, 5713132, 2798271, 5821791, 7191983, 3815970, 3800090, 2694645, 2221072]⟩,
⟨49350,111367132215,19772398323,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 125333883, 125333883, 104660252, 66570736, 66570736, 66570736, 125333883, 66570736, 66570736, 66570736, 131929857, 65560191, 80355538, 102565551, 102565551, 146568426, 170088492],[3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3120143, 3120143, 3770322, 6046436, 6046436, 6046436, 3120143, 6046436, 6046436, 6046436, 2952309, 6138183, 4970483, 3853464, 3853464, 2630770, 2236997]⟩,
⟨29424,142787495752,46444518275,0,0,0,0,[202924353, 202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 170456466, 154017338, 154017338, 154017338, 202924353, 154017338, 154017338, 154017338, 170456466, 147373729, 101048206, 125745993, 132200233, 149064901, 174964720],[1838628, 1838628, 2230868, 1838628, 1838628, 2230868, 1838628, 2230868, 1838628, 1838628, 2230868, 2504694, 2504694, 2504694, 1838628, 2504694, 2504694, 2504694, 2230868, 2615356, 3917622, 3108602, 2946370, 2587186, 2176404]⟩,
⟨50208,111367132215,19772391001,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 125333883, 125333883, 104660252, 66570736, 66570736, 66570736, 125333883, 66570736, 66570736, 66570736, 131929857, 65560191, 70977167, 102565551, 102565551, 145436968, 170088492],[3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3120143, 3120143, 3770322, 6046436, 6046436, 6046436, 3120143, 6046436, 6046436, 6046436, 2952309, 6138183, 5658861, 3853464, 3853464, 2655623, 2236997]⟩,
⟨47855,112510573891,20498535026,0,0,0,0,[126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 129816057, 129816057, 108403099, 68951432, 68951432, 68951432, 129816057, 68951432, 68951432, 68951432, 136412031, 67787529, 70316313, 103372342, 103372342, 145357239, 170895283],[3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 2998739, 2998739, 3640153, 5830294, 5830294, 5830294, 2998739, 5830294, 5830294, 5830294, 2853857, 5935964, 5711480, 3819350, 3819350, 2657374, 2225567]⟩,
⟨60285,114474480955,21561452715,0,0,0,0,[133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 136377573, 136377573, 113882303, 72436565, 72436565, 72436565, 136377573, 72436565, 72436565, 72436565, 142973547, 71048159, 57455469, 104051337, 104553415, 143805637, 171366677],[2926652, 2926652, 2926652, 2926652, 2926652, 2926652, 2926652, 2926652, 2854614, 2854614, 3449596, 5542658, 5542658, 5542658, 2854614, 5542658, 5542658, 5542658, 2709732, 5653208, 7037089, 3791499, 3774038, 2691455, 2219872]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_4_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_4_0_0 lg mn ≤ 108312202640805012 := by decide +kernel
theorem cert : Cert pk2_29_4_0_0 ![5000000000000,1490000000000,0,0] 108312202640805012 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_4_0_0 108312202640805012 ≤ 110704944301130947 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227889250070,0,0,516634447],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![870066623558,133743193241,2859466869,137699184],
![0,0,0,0],
![0,0,0,0],
![0,0,0,2840129880],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9476325926,0,0],
![0,0,0,0],
![126111392018,413329725341,69361790142,0],
![6145849829577,0,0,0],
![39840303583257,0,0,0],
![0,994952333143,63260083895,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1152007417293,102864456745,22326697830,518183624]
  | some i => match i.val with
    | 1 => ![448961423511,129077682986,17513021857,402054099]
    | 3 => ![414257554518,119213960053,19744940619,437450629]
    | 4 => ![414257554518,129077682986,17513021857,437450629]
    | 5 => ![1000601797436,98513815003,17700250630,600842089]
    | 7 => ![1081087536176,100380552683,18631517051,552610761]
    | 9 => ![982968506630,97592014033,18643456506,611408951]
    | 10 => ![1081214366398,100384151999,18633703855,552534676]
    | 12 => ![948797538184,96834432227,18046256066,635558236]
    | 13 => ![1112738033940,101482515991,20134576545,537133221]
    | 15 => ![2226913915782,98513815003,17700250630,591980713]
    | 16 => ![2956337928214,137843363919,41120563536,361401685]
    | 17 => ![1885968777780,99060415276,17830980140,586453650]
    | 18 => ![1761434970365,105049223314,21024899506,488224928]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129056055958,17509114922,140361184,2767113,103142248,3829079,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 125731865, 125731865, 104992588, 58283834, 58283834, 58283834, 125731865, 58283834, 58283834, 58283834, 125731865, 58283834, 41274909, 95998810, 99685492, 141853527, 169960505],[5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 3108998, 3108998, 3758764, 6930496, 6930496, 6930496, 3108998, 6930496, 6930496, 6930496, 3108998, 6930496, 9872531, 4131125, 3975241, 2734334, 2239129]⟩,
⟨67524,119193926089,19740673213,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 139506492, 139506492, 116495112, 56976283, 56976283, 56976283, 139506492, 56976283, 56976283, 56976283, 139506492, 56976283, 40418738, 95572722, 102164925, 141750234, 169960505],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 2785887, 2785887, 3367679, 7098751, 7098751, 7098751, 2785887, 7098751, 7098751, 7098751, 2785887, 7098751, 10083530, 4149141, 3870403, 2736602, 2239129]⟩,
⟨67524,129056055958,17509114922,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 125731865, 125731865, 104992588, 56976283, 56976283, 56976283, 125731865, 56976283, 56976283, 56976283, 125731865, 56976283, 40418738, 95572722, 99685492, 141750234, 169960505],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 3108998, 3108998, 3758764, 7098751, 7098751, 7098751, 3108998, 7098751, 7098751, 7098751, 3108998, 7098751, 10083530, 4149141, 3975241, 2736602, 2239129]⟩,
⟨52162,98497124266,17696369923,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 126887374, 126887374, 105957497, 67395860, 67395860, 67395860, 126887374, 67395860, 67395860, 67395860, 126887374, 63054409, 49262099, 99893484, 99893484, 142817145, 170168497],[3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3076637, 3076637, 3725206, 5971523, 5971523, 5971523, 3076637, 5971523, 5971523, 5971523, 3076637, 6395494, 8240322, 3966447, 3966447, 2713168, 2235665]⟩,
⟨53724,100363560454,18627481759,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 132634828, 132634828, 110756918, 70448606, 70448606, 70448606, 132634828, 70448606, 70448606, 70448606, 132634828, 65910506, 51247744, 100928026, 100928026, 143056704, 170854306],[3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 2936824, 2936824, 3558291, 5700947, 5700947, 5700947, 2936824, 5700947, 5700947, 5700947, 2936824, 6106378, 7913814, 3922703, 3922703, 2707906, 2226062]⟩,
⟨51492,97575472173,18639426435,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 132708515, 132708515, 110818450, 69817561, 69817561, 69817561, 132708515, 69817561, 69817561, 69817561, 132708515, 65947123, 48827072, 99757270, 100941289, 142764661, 170654509],[3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 2935206, 2935206, 3556151, 5751658, 5751658, 5751658, 2935206, 5751658, 5751658, 5751658, 2935206, 6103053, 8315651, 3972206, 3922142, 2714320, 2228475]⟩,
⟨54930,100367159189,18629670925,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 129133695, 129133695, 110768188, 70455775, 70455775, 70455775, 132648324, 70455775, 70455775, 70455775, 129133695, 65917212, 51250874, 100930455, 100930455, 143057081, 170854564],[3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3013727, 3013727, 3557899, 5700376, 5700376, 5700376, 2936528, 5700376, 5700376, 5700376, 3013727, 6105769, 7913321, 3922600, 3922600, 2707897, 2226059]⟩,
⟨51440,96818012723,18042315099,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 129022801, 129022801, 107740689, 68530087, 68530087, 68530087, 129022801, 68530087, 68530087, 68530087, 129022801, 64115572, 47984048, 99337725, 100277861, 142662954, 170552873],[3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3016833, 3016833, 3663190, 5868547, 5868547, 5868547, 3016833, 5868547, 5868547, 5868547, 3016833, 6286527, 8461628, 3989946, 3950194, 2716554, 2229703]⟩,
⟨59598,101465345786,20130262641,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 141911189, 141911189, 118503157, 74706939, 74706939, 74706939, 141911189, 74706939, 74706939, 74706939, 141911189, 70520231, 52028586, 101350557, 102597771, 143150909, 170918755],[3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 2733067, 2733067, 3311442, 5361882, 5361882, 5361882, 2733067, 5361882, 5361882, 5361882, 2733067, 5695244, 7790753, 3904837, 3852101, 2705836, 2225283]⟩,
⟨49350,98497124266,17696381854,0,0,0,0,[107999498, 107999498, 107999498, 107999498, 107999498, 107999498, 107999498, 107999498, 126887374, 126887374, 105957497, 67395860, 67395860, 67395860, 126887374, 67395860, 67395860, 67395860, 126887374, 63054409, 79516167, 99893484, 99893484, 146467159, 170168497],[3654189, 3654189, 3654189, 3654189, 3654189, 3654189, 3654189, 3654189, 3076637, 3076637, 3725206, 5971523, 5971523, 5971523, 3076637, 5971523, 5971523, 5971523, 3076637, 6395494, 5028559, 3966447, 3966447, 2632994, 2235665]⟩,
⟨29424,137820321168,41112998002,0,0,0,0,[170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 226657550, 144169008, 144169008, 144169008, 170456466, 144169008, 144169008, 144169008, 170456466, 134882047, 97511620, 123985952, 125911051, 148638228, 174672819],[2230868, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 1838628, 1838628, 1838628, 1643139, 2683474, 2683474, 2683474, 2230868, 2683474, 2683474, 2683474, 2230868, 2887464, 4067159, 3157893, 3103979, 2594293, 2179931]⟩,
⟨50208,99043636258,17827082927,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 127694192, 127694192, 106631233, 67824400, 67824400, 67824400, 127694192, 67824400, 67824400, 67824400, 127694192, 63455343, 71104783, 100038711, 100038711, 145452365, 170313724],[3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3054041, 3054041, 3701775, 5932616, 5932616, 5932616, 3054041, 5932616, 5932616, 5932616, 3054041, 6354324, 5648699, 3960306, 3960306, 2655284, 2233246]⟩,
⟨47855,105031477060,21020495993,0,0,0,0,[129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 147405954, 147405954, 123091569, 78294253, 78294253, 78294253, 147405954, 78294253, 78294253, 78294253, 147405954, 73250758, 68032437, 103586828, 103586828, 145081700, 172239676],[3013727, 3013727, 3013727, 3013727, 3013727, 3013727, 3013727, 3013727, 2614819, 2614819, 3182941, 5113104, 5113104, 5113104, 2614819, 5113104, 5113104, 5113104, 2614819, 5477829, 5913729, 3810281, 3810281, 2663426, 2209325]⟩,
⟨60285,102847063347,22322003484,0,0,0,0,[122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 155440201, 155440201, 129800580, 76186509, 76186509, 76186509, 146945235, 76186509, 76186509, 76186509, 155440201, 76186509, 52997392, 101832700, 105032993, 143267791, 170998718],[3198656, 3198656, 3198656, 3198656, 3198656, 3198656, 3198656, 3198656, 2480993, 2480993, 2999079, 5258939, 5258939, 5258939, 2622493, 5258939, 5258939, 5258939, 2480993, 5258939, 7643812, 3884451, 3757359, 2703269, 2224317]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_4_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_4_4_0 lg mn ≤ 103446101172573759 := by decide +kernel
theorem cert : Cert pk2_29_4_4_0 ![5000000000000,1490000000000,0,0] 103446101172573759 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_4_4_0 103446101172573759 ≤ 105838842832899694 := by decide +kernel
end pk2_29_4_4_0_v

namespace pk2_29_5_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506240092664,0,0,419322960],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![709750091178,121771852783,531403649,211100094],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1112721853],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,4609509240,1068753268,156884823],
![0,0,0,0],
![8077081805,418156974129,70950070915,1467073512],
![6145849829577,0,0,0],
![39840303583257,0,0,0],
![0,994485626234,60782742912,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1506013008750,111989284993,20159827732,512884411]
  | some i => match i.val with
    | 1 => ![448961423511,119583193888,19661391999,402054224]
    | 3 => ![414257554518,119583208621,19661391999,437450629]
    | 4 => ![414257554518,119583208621,19661391999,437450629]
    | 5 => ![1414335620173,111385901890,19776602446,555719147]
    | 7 => ![1542158901669,112751329145,20643686182,496065291]
    | 9 => ![1388166894703,109544928380,22466368811,567946198]
    | 10 => ![1541406588759,112735472639,20633614626,496347388]
    | 12 => ![1327493622029,108676698659,22009463262,596294448]
    | 13 => ![1562269939350,113175324329,20912895355,488527440]
    | 15 => ![2076291923856,111385901890,19776602446,520344145]
    | 16 => ![2831931430366,142811340867,40176069668,361401685]
    | 17 => ![1735939617733,111385901890,19776602446,520344145]
    | 18 => ![1555758497457,112529528270,20502854225,500008644]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,119563100290,19657138087,140361184,2767113,103142248,3829079,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 124622845, 124622845, 104066499, 62731061, 62731061, 62731061, 124622845, 62731061, 62731061, 62731061, 131218819, 62731061, 41274909, 95998810, 102437564, 141853527, 169960505],[5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 3140056, 3140056, 3790972, 6428698, 6428698, 6428698, 3140056, 6428698, 6428698, 6428698, 2967927, 6428698, 9872531, 4131125, 3858875, 2734334, 2239129]⟩,
⟨67524,119563115020,19657138087,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 124622845, 124622845, 104066499, 61423510, 61423510, 61423510, 124622845, 61423510, 61423510, 61423510, 131218819, 61423510, 40418738, 95572722, 102437564, 141750234, 169960505],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 3140056, 3140056, 3790972, 6567212, 6567212, 6567212, 3140056, 6567212, 6567212, 6567212, 2967927, 6567212, 10083530, 4149141, 3858875, 2736602, 2239129]⟩,
⟨67524,119563115020,19657138087,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 124622845, 124622845, 104066499, 61423510, 61423510, 61423510, 124622845, 61423510, 61423510, 61423510, 131218819, 61423510, 40418738, 95572722, 102437564, 141750234, 169960505],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 3140056, 3140056, 3790972, 6567212, 6567212, 6567212, 3140056, 6567212, 6567212, 6567212, 2967927, 6567212, 10083530, 4149141, 3858875, 2736602, 2239129]⟩,
⟨52162,111367132215,19772386393,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 125333883, 125333883, 104660252, 66570736, 66570736, 66570736, 125333883, 66570736, 66570736, 66570736, 131929857, 65560191, 52602098, 101635976, 102565551, 143220101, 170088492],[3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3120143, 3120143, 3770322, 6046436, 6046436, 6046436, 3120143, 6046436, 6046436, 6046436, 2952309, 6138183, 7700367, 3892769, 3853464, 2704317, 2236997]⟩,
⟨53724,112732338944,20639325910,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 130685223, 130685223, 109128897, 69413087, 69413087, 69413087, 130685223, 69413087, 69413087, 69413087, 137281197, 68219446, 55755601, 103205369, 103528792, 143600556, 171051733],[3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 2979648, 2979648, 3614911, 5788380, 5788380, 5788380, 2979648, 5788380, 5788380, 5788380, 2834766, 5896750, 7255827, 3826410, 3812735, 2695960, 2223677]⟩,
⟨51492,109526456037,22461721311,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 141934186, 141934186, 118522361, 75387946, 75387946, 75387946, 141934186, 75387946, 75387946, 75387946, 148530160, 73809421, 51956496, 101314681, 105553606, 143142212, 170912805],[3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 2732562, 2732562, 3310904, 5314192, 5314192, 5314192, 2732562, 5314192, 5314192, 5314192, 2596093, 5433346, 7802114, 3906354, 3739253, 2706027, 2225355]⟩,
⟨54930,112716484998,20629258695,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 130623063, 130623063, 109076990, 69380071, 69380071, 69380071, 130623063, 69380071, 69380071, 69380071, 137219037, 68188556, 55737039, 103196131, 103517604, 143598317, 171040544],[3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 2981013, 2981013, 3616716, 5791378, 5791378, 5791378, 2981013, 5791378, 5791378, 5791378, 2836131, 5899555, 7258216, 3826801, 3813208, 2696009, 2223812]⟩,
⟨51440,108658366541,22004882207,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 139114324, 139114324, 116167632, 73890184, 73890184, 73890184, 139114324, 73890184, 73890184, 73890184, 145710298, 72408140, 50459638, 100569744, 104905766, 142961622, 170789258],[3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 2794501, 2794501, 3376850, 5426915, 5426915, 5426915, 2794501, 5426915, 5426915, 5426915, 2649619, 5544921, 8038020, 3937852, 3761784, 2709994, 2226848]⟩,
⟨59598,113156265650,20908455747,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 132346689, 132346689, 110516307, 70295570, 70295570, 70295570, 132346689, 70295570, 70295570, 70295570, 138942663, 69045082, 56251754, 103452288, 103827856, 143660415, 171267325],[3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 2943153, 2943153, 3566659, 5713132, 5713132, 5713132, 2943153, 5713132, 5713132, 5713132, 2798271, 5821791, 7191983, 3815970, 3800090, 2694645, 2221072]⟩,
⟨49350,111367132215,19772398323,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 125333883, 125333883, 104660252, 66570736, 66570736, 66570736, 125333883, 66570736, 66570736, 66570736, 131929857, 65560191, 68933075, 102565551, 102565551, 145190358, 170088492],[3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3120143, 3120143, 3770322, 6046436, 6046436, 6046436, 3120143, 6046436, 6046436, 6046436, 2952309, 6138183, 5831960, 3853464, 3853464, 2661039, 2236997]⟩,
⟨29424,142787495752,40168656677,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 133441375, 133441375, 133441375, 202924353, 133441375, 133441375, 133441375, 170456466, 128123212, 87575281, 119040966, 125227268, 147439455, 173852697],[1838628, 2230868, 1838628, 1838628, 2230868, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 2919108, 2919108, 2919108, 1838628, 2919108, 2919108, 2919108, 2230868, 3042026, 4545967, 3296381, 3123129, 2614261, 2189839]⟩,
⟨50208,111367132215,19772391001,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 125333883, 125333883, 104660252, 66570736, 66570736, 66570736, 125333883, 66570736, 66570736, 66570736, 131929857, 65560191, 60536321, 102565551, 102565551, 144177328, 170088492],[3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3120143, 3120143, 3770322, 6046436, 6046436, 6046436, 3120143, 6046436, 6046436, 6046436, 2952309, 6138183, 6669520, 3853464, 3853464, 2683291, 2236997]⟩,
⟨47855,112510573891,20498535026,0,0,0,0,[126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 129816057, 129816057, 108403099, 68951432, 68951432, 68951432, 129816057, 68951432, 68951432, 68951432, 136412031, 67787529, 56091114, 103372342, 103372342, 143641034, 170895283],[3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 3086466, 2998739, 2998739, 3640153, 5830294, 5830294, 5830294, 2998739, 5830294, 5830294, 5830294, 2853857, 5935964, 7212654, 3819350, 3819350, 2695071, 2225567]⟩,
⟨54277,111970417867,20155514895,0,0,0,0,[124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 127699017, 127699017, 106635261, 67826971, 67826971, 67826971, 127699017, 67826971, 67826971, 67826971, 134294991, 66735503, 54863851, 102761575, 102991275, 143492971, 170514216],[3145755, 3145755, 3145755, 3145755, 3145755, 3145755, 3145755, 3145755, 3053906, 3053906, 3701635, 5932383, 5932383, 5932383, 3053906, 5932383, 5932383, 5932383, 2900358, 6031477, 7377331, 3845175, 3835463, 2698323, 2230170]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_5_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_5_0_0 lg mn ≤ 106233752640126241 := by decide +kernel
theorem cert : Cert pk2_29_5_0_0 ![5000000000000,1490000000000,0,0] 106233752640126241 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_5_0_0 106233752640126241 ≤ 108559250961857432 := by decide +kernel
end pk2_29_5_0_0_v

namespace pk2_29_5_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227889250070,0,0,516634447],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![870066623558,133743193241,2859466869,137699184],
![0,0,0,0],
![0,0,0,0],
![0,0,0,2838855350],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9476325926,0,0],
![0,0,0,0],
![126111392018,413329725341,69534025379,0],
![6145849829577,0,0,0],
![39840303583257,0,0,0],
![0,994921248708,63098265816,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1070413287221,100718536375,18447557160,559007372]
  | some i => match i.val with
    | 1 => ![448961423511,129123720495,17502604872,402054099]
    | 3 => ![414257554518,119256577876,19735297192,437450629]
    | 4 => ![414257554518,129123720495,17502604872,437450629]
    | 5 => ![1000601797436,98715087246,17658717388,600842089]
    | 7 => ![1081087536176,100380552683,18631517329,552610761]
    | 9 => ![982968506630,97592014033,18643456506,611408951]
    | 10 => ![1081214366398,100384151999,18633703855,552535014]
    | 12 => ![948797538184,96834325051,18046256300,635558236]
    | 13 => ![1112738033940,101482515991,20134576393,537806382]
    | 15 => ![1623786795394,98715087246,17658717388,587729081]
    | 16 => ![2239388688870,137843363919,32880077009,361401685]
    | 17 => ![1333535825400,99060415276,17830980140,580446680]
    | 18 => ![1296250708404,100073216016,18445148195,559091035]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129102086031,17498699619,140361184,2767113,103142248,3829079,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 125667574, 125667574, 104938902, 58283834, 58283834, 58283834, 125667574, 58283834, 58283834, 58283834, 125667574, 58283834, 41274909, 95998810, 99865256, 141853527, 169960505],[5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 5578092, 3110798, 3110798, 3760631, 6930496, 6930496, 6930496, 3110798, 6930496, 6930496, 6930496, 3110798, 6930496, 9872531, 4131125, 3967640, 2734334, 2239129]⟩,
⟨67524,119236537029,19731031343,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 139446976, 139446976, 116445413, 56976283, 56976283, 56976283, 139446976, 56976283, 56976283, 56976283, 139446976, 56976283, 40418738, 95572722, 102345548, 141750234, 169960505],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 2787194, 2787194, 3369071, 7098751, 7098751, 7098751, 2787194, 7098751, 7098751, 7098751, 2787194, 7098751, 10083530, 4149141, 3862766, 2736602, 2239129]⟩,
⟨67524,129102086031,17498699619,129511539,3005428,95169554,4166189,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 125667574, 125667574, 104938902, 56976283, 56976283, 56976283, 125667574, 56976283, 56976283, 56976283, 125667574, 56976283, 40418738, 95572722, 99865256, 141750234, 169960505],[5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 5889405, 3110798, 3110798, 3760631, 7098751, 7098751, 7098751, 3110798, 7098751, 7098751, 7098751, 3110798, 7098751, 10083530, 4149141, 3967640, 2736602, 2239129]⟩,
⟨52162,98698364002,17654843389,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 126631045, 126631045, 105743450, 67259712, 67259712, 67259712, 126631045, 67259712, 67259712, 67259712, 126631045, 62927031, 49262099, 99973769, 100038681, 142817145, 170133930],[3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3708894, 3083816, 3083816, 3732650, 5983884, 5983884, 5983884, 3083816, 5983884, 5983884, 5983884, 3083816, 6408575, 8240322, 3963052, 3960307, 2713168, 2236240]⟩,
⟨53724,100363560454,18627482037,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 132634828, 132634828, 110756918, 70448606, 70448606, 70448606, 132634828, 70448606, 70448606, 70448606, 132634828, 65910506, 51247744, 100961958, 101119362, 143056704, 170854306],[3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 3411169, 2936824, 2936824, 3558291, 5700947, 5700947, 5700947, 2936824, 5700947, 5700947, 5700947, 2936824, 6106378, 7913814, 3921268, 3914613, 2707906, 2226062]⟩,
⟨51492,97575472173,18639426435,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 132708515, 132708515, 110818450, 69817561, 69817561, 69817561, 132708515, 69817561, 69817561, 69817561, 132708515, 65947123, 48827072, 99757270, 101132625, 142764661, 170654509],[3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 3774121, 2935206, 2935206, 3556151, 5751658, 5751658, 5751658, 2935206, 5751658, 5751658, 5751658, 2935206, 6103053, 8315651, 3972206, 3914052, 2714320, 2228475]⟩,
⟨54930,100367159189,18629670925,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 132648324, 132648324, 110768188, 70455775, 70455775, 70455775, 132648324, 70455775, 70455775, 70455775, 132648324, 65917212, 51250874, 100963516, 101121791, 143057081, 170854564],[3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 3410700, 2936528, 2936528, 3557899, 5700376, 5700376, 5700376, 2936528, 5700376, 5700376, 5700376, 2936528, 6105769, 7913321, 3921203, 3914510, 2707897, 2226059]⟩,
⟨51440,96817905563,18042315333,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 129022801, 129022801, 107740689, 68530087, 68530087, 68530087, 129022801, 68530087, 68530087, 68530087, 129022801, 64115572, 47984048, 99337725, 100469197, 142662954, 170564446],[3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3923191, 3016833, 3016833, 3663190, 5868547, 5868547, 5868547, 3016833, 5868547, 5868547, 5868547, 3016833, 6286527, 8461628, 3989946, 3942104, 2716554, 2229563]⟩,
⟨59598,101465345786,20130262489,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 141911189, 141911189, 118503157, 74706939, 74706939, 74706939, 141911189, 74706939, 74706939, 74706939, 141911189, 70520231, 52028586, 101350557, 102789106, 143150909, 170918755],[3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 3315630, 2733067, 2733067, 3311442, 5361882, 5361882, 5361882, 2733067, 5361882, 5361882, 5361882, 2733067, 5695244, 7790753, 3904837, 3844011, 2705836, 2225283]⟩,
⟨49350,98698364002,17654855319,0,0,0,0,[108753993, 108753993, 108753993, 108753993, 108753993, 108753993, 108753993, 108753993, 126631045, 126631045, 105743450, 67259712, 67259712, 67259712, 126631045, 67259712, 67259712, 67259712, 126631045, 62927031, 64636555, 100038681, 100038681, 144672002, 170133930],[3627949, 3627949, 3627949, 3627949, 3627949, 3627949, 3627949, 3627949, 3083816, 3083816, 3732650, 5983884, 5983884, 5983884, 3083816, 5983884, 5983884, 5983884, 3083816, 6408575, 6233028, 3960307, 3960307, 2672425, 2236240]⟩,
⟨29424,137820321168,32873842375,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 202924353, 202924353, 202924353, 170456466, 117156213, 117156213, 117156213, 170456466, 117156213, 117156213, 117156213, 170456466, 109609340, 79823925, 115183374, 116948051, 146504289, 173212918],[2230868, 2230868, 2230868, 2230868, 1838628, 2230868, 2230868, 1838628, 1838628, 1838628, 2230868, 3349164, 3349164, 3349164, 2230868, 3349164, 3349164, 3349164, 2230868, 3598202, 5007265, 3404415, 3354994, 2632179, 2197568]⟩,
⟨50208,99043636258,17827082927,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 127694192, 127694192, 106631233, 67824400, 67824400, 67824400, 127694192, 67824400, 67824400, 67824400, 127694192, 63455343, 57475838, 100230047, 100230047, 143808095, 170325296],[3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3582996, 3054041, 3054041, 3701775, 5932616, 5932616, 5932616, 3054041, 5932616, 5932616, 5932616, 3054041, 6354324, 7034468, 3952216, 3952216, 2691401, 2233053]⟩,
⟨47855,100056273423,18441161331,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 131484624, 131484624, 109796439, 69837678, 69837678, 69837678, 131484624, 69837678, 69837678, 69837678, 131484624, 65338932, 56555985, 100912325, 100912325, 143697119, 170456466],[3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 3451171, 2962089, 2962089, 3591695, 5749832, 5749832, 5749832, 2962089, 5749832, 5749832, 5749832, 2962089, 6160903, 7152834, 3923367, 3923367, 2693839, 2230868]⟩,
⟨54277,100701489559,18443520867,0,0,0,0,[113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 131499492, 131499492, 109808854, 69845575, 69845575, 69845575, 131499492, 69845575, 69845575, 69845575, 131499492, 65346320, 50984402, 100830902, 100915001, 143024933, 170832570],[3450654, 3450654, 3450654, 3450654, 3450654, 3450654, 3450654, 3450654, 2961762, 2961762, 3591263, 5749115, 5749115, 5749115, 2961762, 5749115, 5749115, 5749115, 2961762, 6160144, 7955317, 3926810, 3923254, 2708603, 2226324]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_5_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_5_4_0 lg mn ≤ 100728270355400998 := by decide +kernel
theorem cert : Cert pk2_29_5_4_0 ![5000000000000,1490000000000,0,0] 100728270355400998 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_5_4_0 100728270355400998 ≤ 103053768677132189 := by decide +kernel
end pk2_29_5_4_0_v

namespace pk2_29_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789090677713,0,0,355137957],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![145967374798,87603377657,51056049,212554516],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1052633474],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7218739265,317447299,233118996],
![0,0,0,0],
![204768357123,439512289114,64761690329,1734917894],
![5724867104016,0,0,0],
![40345527164829,0,0,0],
![0,992722617347,69198573152,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2067502215508,124119572770,23089450811,440662951]
  | some i => match i.val with
    | 1 => ![448961423511,123984456520,18665596133,402054612]
    | 3 => ![414257554518,123984456520,18665596133,437450629]
    | 4 => ![414257554518,123984456520,18665596133,437450629]
    | 5 => ![1829779928142,119870272456,20434616470,562850242]
    | 7 => ![2008805453508,123005051710,22433935774,455058609]
    | 9 => ![1805588745265,119575764993,26048632495,509484063]
    | 10 => ![2006927017339,122969393550,22412957241,455519426]
    | 12 => ![1704201682122,120130492155,25929636395,541187889]
    | 13 => ![2010902486176,123044875271,22457356129,454544322]
    | 15 => ![3065985354866,119752066196,20332657260,572105522]
    | 16 => ![4166666490997,147623248208,51948186329,297858738]
    | 17 => ![2480923557444,121430170871,21507644479,475401488]
    | 18 => ![2571369339069,122757704276,22288450702,458253701]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,123963652085,18661503049,140361184,2767113,103142248,3829079,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 95391791, 95391791, 95391791, 61354200, 61354200, 61354200, 95391791, 61354200, 61354200, 61354200, 95391791, 58375513, 39196622, 89795764, 93088440, 141853527, 169960505],[4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4156792, 4156792, 4156792, 6575205, 6575205, 6575205, 4156792, 6575205, 6575205, 6575205, 4156792, 6918699, 10403645, 4433788, 4267443, 2734334, 2239129]⟩,
⟨67524,123963652085,18661503049,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 89369676, 93088440, 141750234, 169960505],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4271917, 4271917, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6575205, 4271917, 6918699, 10642971, 4455314, 4267443, 2736602, 2239129]⟩,
⟨67524,123963652085,18661503049,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 89369676, 93088440, 141750234, 169960505],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4271917, 4271917, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6575205, 4271917, 6918699, 10642971, 4455314, 4267443, 2736602, 2239129]⟩,
⟨52162,119850132492,20430294143,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126430364, 126430364, 105575871, 67153152, 67153152, 67153152, 126430364, 67153152, 67153152, 67153152, 128389539, 63800913, 53795003, 95053640, 95053640, 143614755, 171236088],[3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3089436, 3089436, 3738479, 5993558, 5993558, 5993558, 3089436, 5993558, 5993558, 5993558, 3034568, 6318838, 7529934, 4171090, 4171090, 2695648, 2221449]⟩,
⟨53724,122984405457,22429286364,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138769468, 138769468, 115879659, 73707037, 73707037, 73707037, 138769468, 73707037, 73707037, 73707037, 140728643, 69932615, 58211699, 97274679, 97274679, 144147609, 171600632],[2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2802076, 2802076, 3384915, 5441498, 5441498, 5441498, 2802076, 5441498, 5441498, 5441498, 2759042, 5742032, 6939778, 4077178, 4077178, 2683944, 2217045]⟩,
⟨51492,119555672594,26043406432,0,0,0,0,[124447917, 124447917, 124447917, 124447917, 124447917, 124447917, 124447917, 124447917, 134508534, 134508534, 134508534, 85556223, 85556223, 85556223, 134508534, 85556223, 85556223, 85556223, 134508534, 81018510, 53198188, 96763878, 101290236, 143542752, 171186828],[3144955, 3144955, 3144955, 3144955, 3144955, 3144955, 3144955, 3144955, 2895668, 2895668, 2895668, 4660629, 4660629, 4660629, 2895668, 4660629, 4660629, 4660629, 2895668, 4930573, 7615144, 4098776, 3907388, 2697229, 2222045]⟩,
⟨54930,122948753056,22408313933,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138639996, 138639996, 115771543, 73638268, 73638268, 73638268, 138639996, 73638268, 73638268, 73638268, 140599171, 69868276, 58165356, 97251374, 97251374, 144142018, 171596807],[2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2804919, 2804919, 3387943, 5446974, 5446974, 5446974, 2804919, 5446974, 5446974, 5446974, 2761886, 5747155, 6945741, 4078163, 4078163, 2684066, 2217092]⟩,
⟨51440,120110310165,25924422203,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 127520553, 127520553, 127520553, 84128303, 84128303, 84128303, 127520553, 84128303, 84128303, 84128303, 127520553, 80653561, 50696888, 95519064, 101158044, 143240981, 170980377],[3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3058904, 3058904, 3058904, 4745574, 4745574, 4745574, 3058904, 4745574, 4745574, 4745574, 3058904, 4952284, 8000629, 4151410, 3912977, 2703858, 2224539]⟩,
⟨59598,123024222586,22452667080,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138914010, 138914010, 116000359, 73783810, 73783810, 73783810, 138914010, 73783810, 73783810, 73783810, 140873185, 70004443, 58263437, 97300696, 97300696, 144153851, 171604902],[2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2798901, 2798901, 3381535, 5435385, 5435385, 5435385, 2798901, 5435385, 5435385, 5435385, 2755867, 5736313, 6933120, 4076078, 4076078, 2683807, 2216994]⟩,
⟨49350,119731945324,20328363330,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125801106, 125801106, 105050408, 66818923, 66818923, 66818923, 125801106, 66818923, 66818923, 66818923, 127760281, 63488214, 84293145, 94940374, 94940374, 147294216, 171812439],[3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3107059, 3107059, 3756753, 6023903, 6023903, 6023903, 3107059, 6023903, 6023903, 6023903, 3052191, 6350948, 4735768, 4175879, 4175879, 2616680, 2214487]⟩,
⟨29424,147598625934,51938872053,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 250671240, 250671240, 250671240, 170456466, 170456466, 170456466, 202924353, 170456466, 146945235, 170456466, 250671240, 160449719, 111447799, 125752773, 130061985, 150570300, 175994616],[1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1445339, 1445339, 1445339, 2230868, 2230868, 2230868, 1838628, 2230868, 2622493, 2230868, 1445339, 2397550, 3534263, 3108412, 2993337, 2562111, 2163962]⟩,
⟨50208,121409778972,21503153458,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 133052720, 133052720, 111105880, 70670600, 70670600, 70670600, 133052720, 70670600, 70670600, 70670600, 135011895, 67091777, 69859219, 96245664, 96245664, 145552829, 172561991],[2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2927645, 2927645, 3546155, 5683271, 5683271, 5683271, 2927645, 5683271, 5683271, 5683271, 2884611, 5999131, 5747876, 4120687, 4120687, 2653078, 2205431]⟩,
⟨47855,122737097971,22283843116,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137871583, 137871583, 115129878, 73230127, 73230127, 73230127, 137871583, 73230127, 73230127, 73230127, 139830757, 69486427, 72090585, 97113060, 97113060, 145822033, 172746163],[2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2821798, 2821798, 3406207, 5479471, 5479471, 5479471, 2821798, 5479471, 5479471, 5479471, 2778764, 5781722, 5570206, 4084011, 4084011, 2647165, 2203206]⟩,
⟨60285,124098746513,23084633275,0,0,0,0,[142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142815078, 142815078, 119257952, 75855853, 75855853, 75855853, 142815078, 75855853, 75855853, 75855853, 144774253, 71943010, 59659797, 98002889, 98002889, 144322315, 171720154],[2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 2713213, 2713213, 3290304, 5281818, 5281818, 5281818, 2713213, 5281818, 5281818, 5281818, 2670179, 5581957, 6770598, 4046387, 4046387, 2680106, 2215602]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_8_0_0 lg mn ≤ 112690676288023677 := by decide +kernel
theorem cert : Cert pk2_29_8_0_0 ![5000000000000,1490000000000,0,0] 112690676288023677 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_8_0_0 112690676288023677 ≤ 115083417948349612 := by decide +kernel
end pk2_29_8_0_0_v

namespace pk2_29_8_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789090677713,0,0,355137957],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,55164755629,0,214329815],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047733786],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11729150270,0,266317919],
![0,0,0,0],
![257684531630,469718336522,63737071791,1763737468],
![5712420209263,0,0,0],
![40451025259873,0,0,0],
![0,991676920923,70312891965,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2067502215508,124119572770,23089450564,440662951]
  | some i => match i.val with
    | 1 => ![448961423377,122752316558,18944399168,402054329]
    | 3 => ![414257554518,122752316558,18944399168,437450629]
    | 4 => ![414257554518,122752316558,18944399168,437450629]
    | 5 => ![1829779928142,119870281853,20434616793,570608777]
    | 7 => ![2008805453508,123005051710,22433935793,455058609]
    | 9 => ![1794715786334,119416253117,26207545956,512883963]
    | 10 => ![2006927017339,122969393550,22412957215,455519426]
    | 12 => ![1704201682122,118898352194,25929636202,541187889]
    | 13 => ![2010902486176,123044875271,22457356116,454544322]
    | 15 => ![3065985354866,120019682962,20332657015,579863716]
    | 16 => ![4320647299799,163519480390,49998111787,361401685]
    | 17 => ![2594243085731,121430170871,21507644705,475401205]
    | 18 => ![2571369339069,122757704276,22288450425,458253701]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122731711124,18940261055,140361184,2767113,103142248,3829079,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 62100784, 62100784, 62100784, 85331174, 62100784, 62100784, 62100784, 85331174, 58100425, 36900977, 88500477, 91850546, 141853527, 169960505],[4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 6493420, 6493420, 6493420, 4674017, 6493420, 6493420, 6493420, 4674017, 6954097, 11065507, 4499226, 4329981, 2734334, 2239129]⟩,
⟨67524,122731711124,18940261055,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 88074389, 91850546, 141750234, 169960505],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 6493420, 6493420, 6493420, 4816310, 6493420, 6493420, 6493420, 4816310, 6954097, 11332644, 4520752, 4329981, 2736602, 2239129]⟩,
⟨67524,122731711124,18940261055,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 88074389, 91850546, 141750234, 169960505],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 6493420, 6493420, 6493420, 4816310, 6493420, 6493420, 6493420, 4816310, 6954097, 11332644, 4520752, 4329981, 2736602, 2239129]⟩,
⟨52162,119850141888,20430294466,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 105312746, 66985804, 66985804, 66985804, 126115264, 66985804, 66985804, 66985804, 126115264, 62670765, 51499358, 93506025, 93506025, 143614755, 171236088],[3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3747630, 6008752, 6008752, 6008752, 3098260, 6008752, 6008752, 6008752, 3098260, 6434890, 7874160, 4246346, 4246346, 2695648, 2221449]⟩,
⟨53724,122984405457,22429286383,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 115616534, 73539689, 73539689, 73539689, 138454368, 73539689, 73539689, 73539689, 138454368, 68802467, 55916054, 95727063, 95727063, 144147609, 171600632],[2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 3392284, 5454823, 5454823, 5454823, 2808997, 5454823, 5454823, 5454823, 2808997, 5843818, 7235180, 4142615, 4142615, 2683944, 2217045]⟩,
⟨51492,119396186481,26202294228,0,0,0,0,[123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 85909802, 85909802, 85909802, 123698508, 85909802, 85909802, 85909802, 123698508, 80375733, 50634297, 95335094, 99919157, 143510389, 171164688],[3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 4639595, 4639595, 4639595, 3165943, 4639595, 4639595, 4639595, 3165943, 4969086, 8010493, 4159189, 3965361, 2697940, 2222312]⟩,
⟨54930,122948753056,22408313907,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 115508418, 73470920, 73470920, 73470920, 138324896, 73470920, 73470920, 73470920, 138324896, 68738128, 55869711, 95703758, 95703758, 144142018, 171596807],[2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 3395312, 5460299, 5460299, 5460299, 2811841, 5460299, 5460299, 5460299, 2811841, 5849659, 7241144, 4143601, 4143601, 2684066, 2217092]⟩,
⟨51440,118878369203,25924422010,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 84998798, 84998798, 84998798, 117459936, 84998798, 84998798, 84998798, 117459936, 79523413, 48401243, 94223777, 99610428, 143240981, 170980377],[3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 4693789, 4693789, 4693789, 3340658, 4693789, 4693789, 4693789, 3340658, 5028058, 8389387, 4210085, 3978415, 2703858, 2224539]⟩,
⟨59598,123024222586,22452667067,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 115737234, 73616462, 73616462, 73616462, 138598910, 73616462, 73616462, 73616462, 138598910, 68874295, 55967792, 95753081, 95753081, 144153851, 171604902],[2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 3388904, 5448710, 5448710, 5448710, 2805822, 5448710, 5448710, 5448710, 2805822, 5837297, 7228523, 4141515, 4141515, 2683807, 2216994]⟩,
⟨49350,119999518868,20328363085,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 104787283, 66651575, 66651575, 66651575, 125486006, 66651575, 66651575, 66651575, 125486006, 62358066, 81997500, 93392758, 93392758, 147294216, 171502717],[3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3765904, 6039096, 6039096, 6039096, 3115883, 6039096, 6039096, 6039096, 3115883, 6467000, 4872334, 4252069, 4252069, 2616680, 2218228]⟩,
⟨29424,163492290757,49989112464,0,0,0,0,[237241860, 170456466, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 163896659, 163896659, 163896659, 250671240, 163896659, 163896659, 163896659, 202924353, 153338896, 112950982, 126348037, 126348037, 151028611, 176308162],[1555956, 2230868, 2230868, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2230868, 2340134, 2340134, 2340134, 1445339, 2340134, 2340134, 2340134, 1838628, 2515994, 3481985, 3091741, 3091741, 2554477, 2160174]⟩,
⟨50208,121409778972,21503153684,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 110842755, 70503252, 70503252, 70503252, 132737620, 70503252, 70503252, 70503252, 132737620, 65961629, 70359255, 94698049, 94698049, 145890115, 172792740],[2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 3555306, 5696596, 5696596, 5696596, 2934566, 5696596, 5696596, 5696596, 2934566, 6101736, 5708061, 4186125, 4186125, 2645669, 2202644]⟩,
⟨47855,122737097971,22283842839,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 114866753, 73062779, 73062779, 73062779, 137556483, 73062779, 73062779, 73062779, 137556483, 68356279, 69794940, 95565444, 95565444, 145822033, 172746163],[2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 3415358, 5492796, 5492796, 5492796, 2828719, 5492796, 5492796, 5492796, 2828719, 5884327, 5753712, 4149449, 4149449, 2647165, 2203206]⟩,
⟨60285,124098746513,23084633028,0,0,0,0,[142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 118994827, 75688504, 75688504, 75688504, 142499978, 75688504, 75688504, 75688504, 142499978, 70812862, 57364152, 96455273, 96455273, 144322315, 170456466],[2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 3297673, 5293397, 5293397, 5293397, 2720134, 5293397, 5293397, 5293397, 2720134, 5671943, 7048840, 4111825, 4111825, 2680106, 2230868]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_8_8_0 lg mn ≤ 111527206938622943 := by decide +kernel
theorem cert : Cert pk2_29_8_8_0 ![5000000000000,1490000000000,0,0] 111527206938622943 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_8_8_0 111527206938622943 ≤ 113919948598948878 := by decide +kernel
end pk2_29_8_8_0_v

namespace pk2_29_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789090677713,0,0,355137957],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![145967374798,87603377657,51056049,212554516],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1052633474],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7218739265,317447299,233118996],
![0,0,0,0],
![204768357123,439512289114,64761690329,1734917894],
![5724867104016,0,0,0],
![40345527164829,0,0,0],
![0,992722617347,69198573152,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1941586904349,121728734852,21683254440,471544307]
  | some i => match i.val with
    | 1 => ![448961423511,123984456520,18665596133,402054612]
    | 3 => ![414257554518,123984456520,18665596133,437450629]
    | 4 => ![414257554518,123984456520,18665596133,437450629]
    | 5 => ![1829779928142,119870272456,20434616470,562850242]
    | 7 => ![2008805453508,123005051710,22433935774,455058609]
    | 9 => ![1819298008775,119734553529,25848265640,505197043]
    | 10 => ![2006927017339,122969393550,22412957241,455519426]
    | 12 => ![1704201682122,120130492155,25929636395,541187889]
    | 13 => ![2010902486176,123044875271,22457356129,454544322]
    | 15 => ![2563813530409,119752066196,20332657260,572105522]
    | 16 => ![3332634976183,159938790751,48201363096,297858738]
    | 17 => ![2135226908652,121430170871,21507644479,475401488]
    | 18 => ![2101336485180,122757704276,22288450702,458253701]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,123963652085,18661503049,140361184,2767113,103142248,3829079,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 95391791, 95391791, 95391791, 61354200, 61354200, 61354200, 95391791, 61354200, 61354200, 61354200, 95391791, 58375513, 39196622, 89795764, 93088440, 141853527, 169960505],[4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4156792, 4156792, 4156792, 6575205, 6575205, 6575205, 4156792, 6575205, 6575205, 6575205, 4156792, 6918699, 10403645, 4433788, 4267443, 2734334, 2239129]⟩,
⟨67524,123963652085,18661503049,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 89369676, 93088440, 141750234, 169960505],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4271917, 4271917, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6575205, 4271917, 6918699, 10642971, 4455314, 4267443, 2736602, 2239129]⟩,
⟨67524,123963652085,18661503049,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 89369676, 93088440, 141750234, 169960505],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4271917, 4271917, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6575205, 4271917, 6918699, 10642971, 4455314, 4267443, 2736602, 2239129]⟩,
⟨52162,119850132492,20430294143,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126430364, 126430364, 105575871, 67153152, 67153152, 67153152, 126430364, 67153152, 67153152, 67153152, 128389539, 63800913, 53795003, 95053640, 95053640, 143614755, 171236088],[3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3089436, 3089436, 3738479, 5993558, 5993558, 5993558, 3089436, 5993558, 5993558, 5993558, 3034568, 6318838, 7529934, 4171090, 4171090, 2695648, 2221449]⟩,
⟨53724,122984405457,22429286364,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138769468, 138769468, 115879659, 73707037, 73707037, 73707037, 138769468, 73707037, 73707037, 73707037, 140728643, 69932615, 58211699, 97274679, 97274679, 144147609, 171600632],[2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2802076, 2802076, 3384915, 5441498, 5441498, 5441498, 2802076, 5441498, 5441498, 5441498, 2759042, 5742032, 6939778, 4077178, 4077178, 2683944, 2217045]⟩,
⟨51492,119714435485,25843071938,0,0,0,0,[125392815, 125392815, 125392815, 125392815, 125392815, 125392815, 125392815, 125392815, 135453432, 135453432, 133475913, 84899408, 84899408, 84899408, 135453432, 84899408, 84899408, 84899408, 135453432, 80404006, 53536407, 96932198, 101067649, 143583556, 171214744],[3118493, 3118493, 3118493, 3118493, 3118493, 3118493, 3118493, 3118493, 2874913, 2874913, 2918350, 4699702, 4699702, 4699702, 2874913, 4699702, 4699702, 4699702, 2874913, 4967129, 7566855, 4091659, 3916799, 2696333, 2221707]⟩,
⟨54930,122948753056,22408313933,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138639996, 138639996, 115771543, 73638268, 73638268, 73638268, 138639996, 73638268, 73638268, 73638268, 140599171, 69868276, 58165356, 97251374, 97251374, 144142018, 171596807],[2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2804919, 2804919, 3387943, 5446974, 5446974, 5446974, 2804919, 5446974, 5446974, 5446974, 2761886, 5747155, 6945741, 4078163, 4078163, 2684066, 2217092]⟩,
⟨51440,120110310165,25924422203,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 127520553, 127520553, 127520553, 84128303, 84128303, 84128303, 127520553, 84128303, 84128303, 84128303, 127520553, 80653561, 50696888, 95519064, 101158044, 143240981, 170980377],[3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3058904, 3058904, 3058904, 4745574, 4745574, 4745574, 3058904, 4745574, 4745574, 4745574, 3058904, 4952284, 8000629, 4151410, 3912977, 2703858, 2224539]⟩,
⟨59598,123024222586,22452667080,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138914010, 138914010, 116000359, 73783810, 73783810, 73783810, 138914010, 73783810, 73783810, 73783810, 140873185, 70004443, 58263437, 97300696, 97300696, 144153851, 171604902],[2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2798901, 2798901, 3381535, 5435385, 5435385, 5435385, 2798901, 5435385, 5435385, 5435385, 2755867, 5736313, 6933120, 4076078, 4076078, 2683807, 2216994]⟩,
⟨49350,119731945324,20328363330,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125801106, 125801106, 105050408, 66818923, 66818923, 66818923, 125801106, 66818923, 66818923, 66818923, 127760281, 63488214, 71904181, 94940374, 94940374, 145799544, 171812439],[3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3107059, 3107059, 3756753, 6023903, 6023903, 6023903, 3107059, 6023903, 6023903, 6023903, 3052191, 6350948, 5585048, 4175879, 4175879, 2647659, 2214487]⟩,
⟨29424,159912179425,48192653961,0,0,0,0,[202924353, 202924353, 229697653, 229697653, 229697653, 229697653, 202924353, 202924353, 202924353, 202924353, 146945235, 158174161, 158174161, 158174161, 239758270, 158174161, 158174161, 158174161, 202924353, 148958606, 90871599, 115512683, 125899649, 148087876, 174296304],[1838628, 1838628, 1618097, 1618097, 1618097, 1618097, 1838628, 1838628, 1838628, 1838628, 2622493, 2435454, 2435454, 2435454, 1535229, 2435454, 2435454, 2435454, 1838628, 2588957, 4379437, 3395192, 3104299, 2603460, 2184479]⟩,
⟨50208,121409778972,21503153458,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 133052720, 133052720, 111105880, 70670600, 70670600, 70670600, 133052720, 70670600, 70670600, 70670600, 135011895, 67091777, 61330612, 96245664, 96245664, 144523891, 171858060],[2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2927645, 2927645, 3546155, 5683271, 5683271, 5683271, 2927645, 5683271, 5683271, 5683271, 2884611, 5999131, 6577925, 4120687, 4120687, 2675679, 2213935]⟩,
⟨47855,122737097971,22283843116,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137871583, 137871583, 115129878, 73230127, 73230127, 73230127, 137871583, 73230127, 73230127, 73230127, 139830757, 69486427, 60494515, 97113060, 97113060, 144423020, 171789050],[2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2821798, 2821798, 3406207, 5479471, 5479471, 5479471, 2821798, 5479471, 5479471, 5479471, 2778764, 5781722, 6674341, 4084011, 4084011, 2677894, 2214769]⟩,
⟨54277,121708294733,21678695559,0,0,0,0,[133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 134136522, 134136522, 112010910, 71246259, 71246259, 71246259, 134136522, 71246259, 71246259, 71246259, 136095697, 67630353, 56553369, 96440749, 96440749, 143947539, 171463757],[2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 2903839, 2903839, 3514679, 5637435, 5637435, 5637435, 2903839, 5637435, 5637435, 5637435, 2860806, 5950234, 7153171, 4112439, 4112439, 2688338, 2218699]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_9_0_0 lg mn ≤ 110427654437127650 := by decide +kernel
theorem cert : Cert pk2_29_9_0_0 ![5000000000000,1490000000000,0,0] 110427654437127650 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_9_0_0 110427654437127650 ≤ 112753152758858841 := by decide +kernel
end pk2_29_9_0_0_v

namespace pk2_29_9_1_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789090677713,0,0,355137957],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![145967374798,87603377657,51056049,212554516],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1099665389],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7218739265,317447299,234804966],
![0,0,0,0],
![204768357123,439512289114,64761690329,1686200010],
![5724867104016,0,0,0],
![40345527164829,0,0,0],
![0,992722617347,69198573152,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1807959129641,119670819329,20190925909,537938837]
  | some i => match i.val with
    | 1 => ![448961423511,123984456520,18665596133,402054612]
    | 3 => ![414257554518,123984456520,18665596133,437450629]
    | 4 => ![414257554518,123984456520,18665596133,437450629]
    | 5 => ![1829779928142,119870272456,20434616470,520763910]
    | 7 => ![2008805453508,123005051710,22433935774,455058609]
    | 9 => ![1805588745265,119575764993,26048632495,509484063]
    | 10 => ![2006927017339,122969393550,22412957241,455519426]
    | 12 => ![1704201682122,120130492155,25929636395,541187889]
    | 13 => ![2010902486176,123044875271,22457356129,454544322]
    | 15 => ![2334765221497,119752066196,20332657260,525073939]
    | 16 => ![3086674717204,147231406221,44789596713,361401685]
    | 17 => ![1925862275783,121430170871,21507644479,475401488]
    | 18 => ![1873573764414,120437325896,22549002349,488224928]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,123963652085,18661503049,140361184,2767113,103142248,3829079,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 95391791, 95391791, 95391791, 61354200, 61354200, 61354200, 95391791, 61354200, 61354200, 61354200, 95391791, 58375513, 39196622, 89795764, 93088440, 141853527, 169960505],[4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4156792, 4156792, 4156792, 6575205, 6575205, 6575205, 4156792, 6575205, 6575205, 6575205, 4156792, 6918699, 10403645, 4433788, 4267443, 2734334, 2239129]⟩,
⟨67524,123963652085,18661503049,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 89369676, 93088440, 141750234, 169960505],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4271917, 4271917, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6575205, 4271917, 6918699, 10642971, 4455314, 4267443, 2736602, 2239129]⟩,
⟨67524,123963652085,18661503049,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 89369676, 93088440, 141750234, 169960505],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4271917, 4271917, 4271917, 6575205, 6575205, 6575205, 4271917, 6575205, 6575205, 6575205, 4271917, 6918699, 10642971, 4455314, 4267443, 2736602, 2239129]⟩,
⟨52162,119850132492,20430294143,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126430364, 126430364, 105575871, 67153152, 67153152, 67153152, 126430364, 67153152, 67153152, 67153152, 128389539, 63800913, 53795003, 95053640, 95053640, 143614755, 171236088],[3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3089436, 3089436, 3738479, 5993558, 5993558, 5993558, 3089436, 5993558, 5993558, 5993558, 3034568, 6318838, 7529934, 4171090, 4171090, 2695648, 2221449]⟩,
⟨53724,122984405457,22429286364,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138769468, 138769468, 115879659, 73707037, 73707037, 73707037, 138769468, 73707037, 73707037, 73707037, 140728643, 69932615, 58211699, 97274679, 97274679, 144147609, 171600632],[2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2802076, 2802076, 3384915, 5441498, 5441498, 5441498, 2802076, 5441498, 5441498, 5441498, 2759042, 5742032, 6939778, 4077178, 4077178, 2683944, 2217045]⟩,
⟨51492,119555672594,26043406432,0,0,0,0,[124447917, 124447917, 124447917, 124447917, 124447917, 124447917, 124447917, 124447917, 134508534, 134508534, 134508534, 85556223, 85556223, 85556223, 134508534, 85556223, 85556223, 85556223, 134508534, 81018510, 53198188, 96763878, 101290236, 143542752, 171186828],[3144955, 3144955, 3144955, 3144955, 3144955, 3144955, 3144955, 3144955, 2895668, 2895668, 2895668, 4660629, 4660629, 4660629, 2895668, 4660629, 4660629, 4660629, 2895668, 4930573, 7615144, 4098776, 3907388, 2697229, 2222045]⟩,
⟨54930,122948753056,22408313933,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138639996, 138639996, 115771543, 73638268, 73638268, 73638268, 138639996, 73638268, 73638268, 73638268, 140599171, 69868276, 58165356, 97251374, 97251374, 144142018, 171596807],[2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2804919, 2804919, 3387943, 5446974, 5446974, 5446974, 2804919, 5446974, 5446974, 5446974, 2761886, 5747155, 6945741, 4078163, 4078163, 2684066, 2217092]⟩,
⟨51440,120110310165,25924422203,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 127520553, 127520553, 127520553, 84128303, 84128303, 84128303, 127520553, 84128303, 84128303, 84128303, 127520553, 80653561, 50696888, 95519064, 101158044, 143240981, 170980377],[3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3058904, 3058904, 3058904, 4745574, 4745574, 4745574, 3058904, 4745574, 4745574, 4745574, 3058904, 4952284, 8000629, 4151410, 3912977, 2703858, 2224539]⟩,
⟨59598,123024222586,22452667080,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138914010, 138914010, 116000359, 73783810, 73783810, 73783810, 138914010, 73783810, 73783810, 73783810, 140873185, 70004443, 58263437, 97300696, 97300696, 144153851, 171604902],[2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2798901, 2798901, 3381535, 5435385, 5435385, 5435385, 2798901, 5435385, 5435385, 5435385, 2755867, 5736313, 6933120, 4076078, 4076078, 2683807, 2216994]⟩,
⟨49350,119731945324,20328363330,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125801106, 125801106, 105050408, 66818923, 66818923, 66818923, 125801106, 66818923, 66818923, 66818923, 127760281, 63488214, 66253382, 94940374, 94940374, 145117801, 171812439],[3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3107059, 3107059, 3756753, 6023903, 6023903, 6023903, 3107059, 6023903, 6023903, 6023903, 3052191, 6350948, 6075248, 4175879, 4175879, 2662633, 2214487]⟩,
⟨29424,147206847232,44781438604,0,0,0,0,[202924353, 170456466, 170456466, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 222805761, 170456466, 146990193, 146990193, 146990193, 202924353, 146990193, 146990193, 146990193, 202924353, 138495077, 84803566, 112492824, 122109526, 147355796, 173795463],[1838628, 2230868, 2230868, 2230868, 1838628, 1838628, 1838628, 1838628, 1838628, 1674866, 2230868, 2621744, 2621744, 2621744, 1838628, 2621744, 2621744, 2621744, 1838628, 2808103, 4705404, 3497919, 3210444, 2615655, 2190530]⟩,
⟨50208,121409778972,21503153458,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 133052720, 133052720, 111105880, 70670600, 70670600, 70670600, 133052720, 70670600, 70670600, 70670600, 135011895, 67091777, 56165429, 96245664, 96245664, 143900736, 171431737],[2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2927645, 2927645, 3546155, 5683271, 5683271, 5683271, 2927645, 5683271, 5683271, 5683271, 2884611, 5999131, 7203091, 4120687, 4120687, 2689366, 2219086]⟩,
⟨47855,120417094349,22544352683,0,0,0,0,[129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 139194312, 139194312, 116472672, 74084232, 74084232, 74084232, 139194312, 74084232, 74084232, 74084232, 139194312, 70285512, 54875429, 97402506, 97402506, 143745103, 171325264],[3013727, 3013727, 3013727, 3013727, 3013727, 3013727, 3013727, 3013727, 2792744, 2792744, 3368307, 5411464, 5411464, 5411464, 2792744, 5411464, 5411464, 5411464, 2792744, 5713933, 7375678, 4071773, 4071773, 2692785, 2220372]⟩,
⟨47901,119650711579,20186641525,0,0,0,0,[124611290, 124611290, 124611290, 124611290, 124611290, 124611290, 124611290, 124611290, 124926390, 124926390, 104319975, 66354320, 66354320, 66354320, 124926390, 66354320, 66354320, 66354320, 126885565, 63053539, 53256666, 94782925, 94782925, 143549807, 171191655],[3140380, 3140380, 3140380, 3140380, 3140380, 3140380, 3140380, 3140380, 3131556, 3131556, 3782156, 6066084, 6066084, 6066084, 3131556, 6066084, 6066084, 6066084, 3076688, 6395584, 7606795, 4182536, 4182536, 2697074, 2221986]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_9_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_9_1_0 lg mn ≤ 108913688533493752 := by decide +kernel
theorem cert : Cert pk2_29_9_1_0 ![5000000000000,1490000000000,0,0] 108913688533493752 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_9_1_0 108913688533493752 ≤ 111193164117491656 := by decide +kernel
end pk2_29_9_1_0_v

namespace pk2_29_9_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789090677713,0,0,355137957],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,55164755629,0,214329815],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047733786],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11729150270,0,266317919],
![0,0,0,0],
![257684531630,469718336522,63737071791,1763737468],
![5712420209263,0,0,0],
![40451025259873,0,0,0],
![0,991676920923,70312891965,0],
![35842178408498,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1941586904349,121728734852,21683254169,471544307]
  | some i => match i.val with
    | 1 => ![448961423377,122752316558,18944399168,402054329]
    | 3 => ![414257554518,122752316558,18944399168,437450629]
    | 4 => ![414257554518,122752316558,18944399168,437450629]
    | 5 => ![1829779928142,119870281853,20434616793,570608777]
    | 7 => ![2008805453508,123005051710,22433935793,455058609]
    | 9 => ![1794715786334,119416253117,26207545956,512883963]
    | 10 => ![2006927017339,122969393550,22412957215,455519426]
    | 12 => ![1704201682122,118898352194,25929636202,541187889]
    | 13 => ![2010902486176,123044875271,22457356116,454544322]
    | 15 => ![2563813530409,120019682962,20332657015,579863716]
    | 16 => ![3580786800439,150407261463,45058672178,361401685]
    | 17 => ![2135226908652,121430170871,21507644705,475401205]
    | 18 => ![1995778191747,122757704276,22288450425,458253701]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122731711124,18940261055,140361184,2767113,103142248,3829079,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 62100784, 62100784, 62100784, 85331174, 62100784, 62100784, 62100784, 85331174, 58100425, 36900977, 88500477, 91850546, 141853527, 169960505],[4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 6493420, 6493420, 6493420, 4674017, 6493420, 6493420, 6493420, 4674017, 6954097, 11065507, 4499226, 4329981, 2734334, 2239129]⟩,
⟨67524,122731711124,18940261055,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 88074389, 91850546, 141750234, 169960505],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 6493420, 6493420, 6493420, 4816310, 6493420, 6493420, 6493420, 4816310, 6954097, 11332644, 4520752, 4329981, 2736602, 2239129]⟩,
⟨67524,122731711124,18940261055,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 88074389, 91850546, 141750234, 169960505],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 6493420, 6493420, 6493420, 4816310, 6493420, 6493420, 6493420, 4816310, 6954097, 11332644, 4520752, 4329981, 2736602, 2239129]⟩,
⟨52162,119850141888,20430294466,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 105312746, 66985804, 66985804, 66985804, 126115264, 66985804, 66985804, 66985804, 126115264, 62670765, 51499358, 93506025, 93506025, 143614755, 171236088],[3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3747630, 6008752, 6008752, 6008752, 3098260, 6008752, 6008752, 6008752, 3098260, 6434890, 7874160, 4246346, 4246346, 2695648, 2221449]⟩,
⟨53724,122984405457,22429286383,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 115616534, 73539689, 73539689, 73539689, 138454368, 73539689, 73539689, 73539689, 138454368, 68802467, 55916054, 95727063, 95727063, 144147609, 171600632],[2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 3392284, 5454823, 5454823, 5454823, 2808997, 5454823, 5454823, 5454823, 2808997, 5843818, 7235180, 4142615, 4142615, 2683944, 2217045]⟩,
⟨51492,119396186481,26202294228,0,0,0,0,[123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 85909802, 85909802, 85909802, 123698508, 85909802, 85909802, 85909802, 123698508, 80375733, 50634297, 95335094, 99919157, 143510389, 171164688],[3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 3165943, 4639595, 4639595, 4639595, 3165943, 4639595, 4639595, 4639595, 3165943, 4969086, 8010493, 4159189, 3965361, 2697940, 2222312]⟩,
⟨54930,122948753056,22408313907,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 115508418, 73470920, 73470920, 73470920, 138324896, 73470920, 73470920, 73470920, 138324896, 68738128, 55869711, 95703758, 95703758, 144142018, 171596807],[2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 3395312, 5460299, 5460299, 5460299, 2811841, 5460299, 5460299, 5460299, 2811841, 5849659, 7241144, 4143601, 4143601, 2684066, 2217092]⟩,
⟨51440,118878369203,25924422010,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 84998798, 84998798, 84998798, 117459936, 84998798, 84998798, 84998798, 117459936, 79523413, 48401243, 94223777, 99610428, 143240981, 170980377],[3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 4693789, 4693789, 4693789, 3340658, 4693789, 4693789, 4693789, 3340658, 5028058, 8389387, 4210085, 3978415, 2703858, 2224539]⟩,
⟨59598,123024222586,22452667067,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 115737234, 73616462, 73616462, 73616462, 138598910, 73616462, 73616462, 73616462, 138598910, 68874295, 55967792, 95753081, 95753081, 144153851, 171604902],[2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 3388904, 5448710, 5448710, 5448710, 2805822, 5448710, 5448710, 5448710, 2805822, 5837297, 7228523, 4141515, 4141515, 2683807, 2216994]⟩,
⟨49350,119999518868,20328363085,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 104787283, 66651575, 66651575, 66651575, 125486006, 66651575, 66651575, 66651575, 125486006, 62358066, 69608536, 93392758, 93392758, 145799544, 171502717],[3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3765904, 6039096, 6039096, 6039096, 3115883, 6039096, 6039096, 6039096, 3115883, 6467000, 5770635, 4252069, 4252069, 2647659, 2218228]⟩,
⟨29424,150382189549,45050470610,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 209615595, 202924353, 202924353, 170456466, 170456466, 202924353, 202924353, 147704889, 147704889, 147704889, 246801197, 147704889, 147704889, 147704889, 246801197, 138190155, 94698049, 117264159, 120860826, 148826479, 174801607],[1838628, 1838628, 1838628, 1838628, 1783512, 1838628, 1838628, 2230868, 2230868, 1838628, 1838628, 2609840, 2609840, 2609840, 1477216, 2609840, 2609840, 2609840, 1477216, 2814800, 4186125, 3346141, 3245414, 2591157, 2178375]⟩,
⟨50208,121409778972,21503153684,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 110842755, 70503252, 70503252, 70503252, 132737620, 70503252, 70503252, 70503252, 132737620, 65961629, 59034967, 94698049, 94698049, 144523891, 171858060],[2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 3555306, 5696596, 5696596, 5696596, 2934566, 5696596, 5696596, 5696596, 2934566, 6101736, 6842652, 4186125, 4186125, 2675679, 2213935]⟩,
⟨47855,122737097971,22283842839,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 114866753, 73062779, 73062779, 73062779, 137556483, 73062779, 73062779, 73062779, 137556483, 68356279, 55594663, 95565444, 95565444, 144108834, 171574105],[2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 3415358, 5492796, 5492796, 5492796, 2828719, 5492796, 5492796, 5492796, 2828719, 5884327, 7276537, 4149449, 4149449, 2684795, 2217366]⟩,
⟨54277,121708294733,21678695288,0,0,0,0,[133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 129133695, 133821422, 111747785, 71078911, 71078911, 71078911, 133821422, 71078911, 71078911, 71078911, 133821422, 66500205, 54257724, 94893133, 94893133, 143947539, 171463757],[2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 2910760, 3013727, 2910760, 3523830, 5650759, 5650759, 5650759, 2910760, 5650759, 5650759, 5650759, 2910760, 6052839, 7463870, 4177877, 4177877, 2688338, 2218699]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_29_9_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_9_8_0 lg mn ≤ 109264185137440277 := by decide +kernel
theorem cert : Cert pk2_29_9_8_0 ![5000000000000,1490000000000,0,0] 109264185137440277 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_9_8_0 109264185137440277 ≤ 111589683459171468 := by decide +kernel
end pk2_29_9_8_0_v

namespace pk2_4_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789090677713,0,0,355137957],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1157323432755,141865954755,2804510885,125615988],
![0,0,0,0],
![0,0,0,0],
![0,0,0,963848369],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5578212563,1056260780,149982733],
![0,0,0,0],
![0,452021764211,78307586642,1343918361],
![8682538463138,0,0,0],
![38565976895637,0,0,0],
![0,911855108175,57181772983,0],
![36734465264752,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2223932332709,127577716588,24836430013,407746484]
  | some i => match i.val with
    | 1 => ![448961391759,122869767381,18917747023,402054150]
    | 3 => ![414257564013,122869767381,18917747023,437450629]
    | 4 => ![414257564013,122869767381,18917747023,437450629]
    | 5 => ![1829779924251,119870560786,20434616575,518179694]
    | 7 => ![2008805453508,123005051710,22433935727,455058609]
    | 9 => ![1856576004242,120217286608,25303433289,493540198]
    | 10 => ![2006927017339,122969393550,22412957290,455519547]
    | 12 => ![1704201682122,120130587357,24283144183,541187889]
    | 13 => ![2010902486176,123044875271,22457356286,454544388]
    | 15 => ![2859681265273,119752071347,20332657127,521724626]
    | 16 => ![3934891040365,147231406221,44052620924,361401685]
    | 17 => ![1925862275783,121430170871,21507644551,480868420]
    | 18 => ![2859681265273,125344171644,23827368814,424844984]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122849142977,18913613215,140361184,2767113,103142248,3829079,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 129133695, 134062139, 111948796, 71206714, 71206714, 71206714, 129133695, 71206714, 71206714, 71206714, 140581014, 69859219, 59095763, 111504922, 112296188, 147760845, 175818840],[4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 3013727, 2905473, 3516839, 5640583, 5640583, 5640583, 3013727, 5640583, 5640583, 5640583, 2762285, 5747876, 6835641, 3532277, 3504758, 2608908, 2166086]⟩,
⟨67524,122849142977,18913613215,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948796, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 111155610, 112296188, 147657552, 175818840],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 2905473, 2905473, 3516839, 5640583, 5640583, 5640583, 2905473, 5640583, 5640583, 5640583, 2762285, 5747876, 6936189, 3544425, 3504758, 2610628, 2166086]⟩,
⟨67524,122849142977,18913613215,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948797, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 111155610, 112296188, 147657552, 175818840],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 2905473, 2905473, 3516839, 5640583, 5640583, 5640583, 2905473, 5640583, 5640583, 5640583, 2762285, 5747876, 6936189, 3544425, 3504758, 2610628, 2166086]⟩,
⟨52162,119850420776,20430294248,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 143423731, 143423731, 119766208, 76179100, 76179100, 76179100, 143423731, 76179100, 76179100, 76179100, 149942606, 74511299, 73694145, 113981274, 113981274, 149522073, 176935477],[3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 2699844, 2699844, 3276070, 5259452, 5259452, 5259452, 2699844, 5259452, 5259452, 5259452, 2572566, 5377460, 5442525, 3446153, 3446153, 2579571, 2152596]⟩,
⟨53724,122984405457,22429286317,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 155762835, 155762835, 130069996, 82732985, 82732985, 82732985, 155762835, 82732985, 82732985, 82732985, 162281710, 80643000, 78110841, 116202313, 116202313, 150054927, 177458967],[2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2475619, 2475619, 2993161, 4828581, 4828581, 4828581, 2475619, 4828581, 4828581, 4828581, 2367034, 4952912, 5125794, 3375879, 3375879, 2570695, 2146272]⟩,
⟨51492,120197090600,25298327582,0,0,0,0,[127962154, 127962154, 127962154, 127962154, 127962154, 127962154, 127962154, 127962154, 173472377, 173472377, 144858377, 90910514, 90910514, 90910514, 173472377, 90910514, 90910514, 90910514, 179991252, 89443448, 74355226, 116427442, 116427442, 149601829, 177148987],[3046537, 3046537, 3046537, 3046537, 3046537, 3046537, 3046537, 3046537, 2194433, 2194433, 2668331, 4377471, 4377471, 4377471, 2194433, 4377471, 4377471, 4377471, 2115680, 4451587, 5389887, 3369574, 3369574, 2578242, 2150017]⟩,
⟨54930,122948753056,22408313982,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 155633363, 155633363, 129961880, 82664216, 82664216, 82664216, 155633363, 82664216, 82664216, 82664216, 162152238, 80578662, 78064498, 116179008, 116179008, 150049336, 177455142],[2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2477776, 2477776, 2995536, 4832672, 4832672, 4832672, 2477776, 4832672, 4832672, 4832672, 2369191, 4956739, 5129001, 3376531, 3376531, 2570788, 2146318]⟩,
⟨51440,120110405351,24278195912,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 167175507, 167175507, 139600166, 86314328, 86314328, 86314328, 167175507, 86314328, 86314328, 86314328, 173694382, 86314328, 70596030, 116196957, 116261593, 149148299, 176838712],[3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 2285519, 2285519, 2783829, 4615530, 4615530, 4615530, 2285519, 4615530, 4615530, 4615530, 2191751, 4615530, 5689208, 3376029, 3374219, 2585797, 2153765]⟩,
⟨59598,123024222586,22452667237,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 155907377, 155907377, 130190696, 82809758, 82809758, 82809758, 155907377, 82809758, 82809758, 82809758, 162426252, 80714828, 78162579, 116228331, 116228331, 150061169, 177463237],[2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2473211, 2473211, 2990510, 4824013, 4824013, 4824013, 2473211, 4824013, 4824013, 4824013, 2364627, 4948639, 5122214, 3375150, 3375150, 2570591, 2146220]⟩,
⟨49350,119731950474,20328363197,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 142794473, 142794473, 119240745, 75844872, 75844872, 75844872, 142794473, 75844872, 75844872, 75844872, 149313348, 74198600, 99102608, 113868008, 113868008, 152587487, 177390660],[3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 2713666, 2713666, 3290786, 5282577, 5282577, 5282577, 2713666, 5282577, 5282577, 5282577, 2583048, 5402358, 3999887, 3450093, 3450093, 2528511, 2147097]⟩,
⟨29424,147206847232,44044581841,0,0,0,0,[202924353, 170456466, 170456466, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 153600292, 153600292, 153600292, 170456466, 153600292, 153600292, 153600292, 202924353, 146945235, 125628862, 138649998, 140218456, 155787758, 181380994],[1838628, 2230868, 2230868, 1838628, 2230868, 1838628, 1838628, 1838628, 1838628, 1838628, 1838628, 2511640, 2511640, 2511640, 2230868, 2511640, 2511640, 2511640, 1838628, 2622493, 3111882, 2804700, 2770248, 2475204, 2098890]⟩,
⟨50208,121409778972,21503153530,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 150046087, 150046087, 125296217, 79696549, 79696549, 79696549, 150046087, 79696549, 79696549, 79696549, 156564962, 77802163, 76064571, 115173298, 115173298, 149808054, 177290072],[2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2570843, 2570843, 3121198, 5016079, 5016079, 5016079, 2570843, 5016079, 5016079, 5016079, 2462258, 5147152, 5267376, 3404697, 3404697, 2574807, 2148312]⟩,
⟨47855,125323147606,23822512681,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 164362620, 164362620, 137251260, 87300740, 87300740, 87300740, 164362620, 87300740, 87300740, 87300740, 170881495, 84916513, 99102608, 117750274, 117750274, 152587487, 179191578],[2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2622493, 2332373, 2332373, 2835423, 4559837, 4559837, 4559837, 2332373, 4559837, 4559837, 4559837, 2225733, 4698684, 3999887, 3332527, 3332527, 2528511, 2125340]⟩,
⟨67749,127556331815,24831291140,0,0,0,0,[153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 170590193, 170590193, 142451604, 90608500, 90608500, 90608500, 170590193, 90608500, 90608500, 90608500, 177109068, 88011197, 83418191, 118871238, 118871238, 150695234, 175818840],[2516947, 2516947, 2516947, 2516947, 2516947, 2516947, 2516947, 2516947, 2229252, 2229252, 2721197, 4392729, 4392729, 4392729, 2229252, 4392729, 4392729, 4392729, 2150499, 4523945, 4787818, 3301134, 3301134, 2560030, 2166086]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_4_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_4_0_0_0 lg mn ≤ 120963793468783874 := by decide +kernel
theorem cert : Cert pk2_4_0_0_0 ![5000000000000,1490000000000,0,0] 120963793468783874 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_4_0_0_0 120963793468783874 ≤ 123440074456551749 := by decide +kernel
end pk2_4_0_0_0_v

namespace pk2_4_4_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506240092664,0,0,419322960],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1309335719626,153466408890,1755787291,163004079],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1190462652],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5461695043,1079237242,0],
![0,0,0,0],
![0,450937228107,80207363980,1214419757],
![8813376761315,0,0,0],
![38565976895637,0,0,0],
![0,912939644281,55281995645,0],
![36734465264752,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1741566815309,118033304079,24696908631,435753407]
  | some i => match i.val with
    | 1 => ![448961397712,118336474550,19943494288,402054224]
    | 3 => ![414257559885,118336499023,19943494288,437450629]
    | 4 => ![414257559885,118336499023,19943494288,437450629]
    | 5 => ![1414335620173,111385830766,19943494288,543975797]
    | 7 => ![1542158901669,112751329145,20643686449,496065628]
    | 9 => ![1388166894703,109544981570,22466368619,554321648]
    | 10 => ![1541406588759,112735472639,20633614412,496347388]
    | 12 => ![1327493622029,109159796250,22009463238,582562706]
    | 13 => ![1562269939350,113175324329,20912895435,488527579]
    | 15 => ![1949743731744,111385830766,19943494288,520344196]
    | 16 => ![4341701050853,142811340867,50243466225,361401685]
    | 17 => ![2215790935553,111385830766,19943494288,520344196]
    | 18 => ![1949743731744,118968462892,23774561895,425617062]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,118316582307,19939194814,140361184,2767113,103142248,3829079,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 133920351, 133920351, 111830396, 68306938, 68306938, 68306938, 133920351, 68306938, 68306938, 68306938, 140581029, 68306938, 55867881, 111504922, 114406646, 147760845, 175818840],[5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 5070220, 2908587, 2908587, 3520957, 5888807, 5888807, 5888807, 2908587, 5888807, 5888807, 5888807, 2762284, 5888807, 7241379, 3532277, 3431360, 2608908, 2166086]⟩,
⟨67524,118316606775,19939194814,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 133920351, 133920351, 111830396, 67260140, 67260140, 67260140, 133920351, 67260140, 67260140, 67260140, 140581029, 67260140, 55011711, 111155610, 114406646, 147657552, 175818840],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 2908587, 2908587, 3520957, 5983845, 5983845, 5983845, 2908587, 5983845, 5983845, 5983845, 2762284, 5983845, 7356220, 3544425, 3431360, 2610628, 2166086]⟩,
⟨67524,118316606775,19939194814,129511539,3005428,95169554,4166189,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 115173298, 133920351, 111830396, 67260140, 67260140, 67260140, 133920351, 67260140, 67260140, 67260140, 140581029, 67260140, 55011711, 111155610, 114406646, 147657552, 175818840],[5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 5268593, 3404697, 2908587, 3520957, 5983845, 5983845, 5983845, 2908587, 5983845, 5983845, 5983845, 2762284, 5983845, 7356220, 3544425, 3431360, 2610628, 2166086]⟩,
⟨52162,111367061103,19939251281,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 133920351, 133920351, 111830396, 71131396, 71131396, 71131396, 133920351, 71131396, 71131396, 71131396, 140581029, 69859219, 67195071, 114406646, 114406646, 149127419, 175818840],[3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 3357868, 2908587, 2908587, 3520957, 5646580, 5646580, 5646580, 2908587, 5646580, 5646580, 5646580, 2762284, 5747876, 5989753, 3431360, 3431360, 2586145, 2166086]⟩,
⟨53724,112732338944,20639326177,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 138241693, 138241693, 115438940, 73426666, 73426666, 73426666, 138241693, 73426666, 73426666, 73426666, 144902371, 72006634, 70348574, 115184487, 115184487, 149507874, 176596682],[3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 3062124, 2813668, 2813668, 3397258, 5463822, 5463822, 5463822, 2813668, 5463822, 5463822, 5463822, 2667365, 5576891, 5708912, 3404384, 3404384, 2579807, 2156689]⟩,
⟨51492,109526509217,22461721119,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 149490657, 149490657, 124832404, 79401525, 79401525, 79401525, 149490657, 79401525, 79401525, 79401525, 156151334, 77596610, 66549468, 115862941, 115907449, 149049530, 176771140],[3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 3421731, 2580094, 2580094, 3134188, 5036491, 5036491, 5036491, 2580094, 5036491, 5036491, 5036491, 2469148, 5161374, 6048367, 3385383, 3384137, 2587442, 2154581]⟩,
⟨54930,112716484998,20629258481,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 138179533, 138179533, 115387033, 73393650, 73393650, 73393650, 138179533, 73393650, 73393650, 73393650, 144840211, 71975745, 70330012, 115173298, 115173298, 149505635, 176585493],[3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 3063865, 2815034, 2815034, 3398711, 5466451, 5466451, 5466451, 2815034, 5466451, 5466451, 5466451, 2668731, 5579350, 5710390, 3404697, 3404697, 2579845, 2156824]⟩,
⟨51440,109141386108,22004882183,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 146670795, 146670795, 122477674, 77903763, 77903763, 77903763, 146670795, 77903763, 77903763, 77903763, 153331472, 76195329, 65052611, 115173298, 115173298, 148868940, 176647593],[3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 3596058, 2628521, 2628521, 3200133, 5140122, 5140122, 5140122, 2628521, 5140122, 5140122, 5140122, 2516118, 5258329, 6190305, 3404697, 3404697, 2590450, 2156074]⟩,
⟨59598,113156265650,20908455827,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 139903159, 139903159, 116826349, 74309150, 74309150, 74309150, 139903159, 74309150, 74309150, 74309150, 146563837, 72832271, 70844726, 115483551, 115483551, 149567733, 176895745],[3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 3015594, 2777174, 2777174, 3358402, 5393555, 5393555, 5393555, 2777174, 5393555, 5393555, 5393555, 2630871, 5511150, 5669406, 3396008, 3396008, 2578810, 2153076]⟩,
⟨49350,111367061103,19939263211,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 133920351, 133920351, 111830396, 71131396, 71131396, 71131396, 133920351, 71131396, 71131396, 71131396, 140581029, 69859219, 80404006, 114406646, 114406646, 150721016, 175818840],[3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 2908587, 2908587, 3520957, 5646580, 5646580, 5646580, 2908587, 5646580, 5646580, 5646580, 2762284, 5747876, 4967129, 3431360, 3431360, 2559600, 2166086]⟩,
⟨29424,142787495752,50234427275,0,0,0,0,[170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 250671240, 250671240, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 162786048, 139415437, 145591787, 148066808, 157840474, 182785328],[2230868, 1838628, 1838628, 2230868, 1838628, 1838628, 2230868, 1838628, 1838628, 1445339, 1445339, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 2230868, 1838628, 2358634, 2787887, 2652222, 2603811, 2441012, 2081925]⟩,
⟨50208,111367061103,19939255889,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 133920351, 133920351, 111830396, 71131396, 71131396, 71131396, 133920351, 71131396, 71131396, 71131396, 140581029, 69859219, 86967597, 114406646, 114406646, 151512883, 175818840],[3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 3211992, 2908587, 2908587, 3520957, 5646580, 5646580, 5646580, 2908587, 5646580, 5646580, 5646580, 2762284, 5747876, 4576667, 3431360, 3431360, 2546410, 2166086]⟩,
⟨47855,118948468578,23769714291,0,0,0,0,[146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 157564371, 157564371, 131574371, 83689859, 83689859, 83689859, 157564371, 83689859, 83689859, 83689859, 164225048, 81608701, 80404006, 118662569, 118662569, 150721016, 177914661],[2627259, 2627259, 2627259, 2627259, 2627259, 2627259, 2627259, 2627259, 2445611, 2445611, 2960117, 4771657, 4771657, 4771657, 2445611, 4771657, 4771657, 4771657, 2334664, 4895463, 4967129, 3306978, 3306978, 2559600, 2140767]⟩,
⟨67749,118013460799,24691792292,0,0,0,0,[143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 163256773, 163256773, 136327821, 86713364, 86713364, 86713364, 163256773, 86713364, 86713364, 86713364, 169917451, 84437441, 75268121, 119420095, 119687202, 150101395, 177490757],[2689829, 2689829, 2689829, 2689829, 2689829, 2689829, 2689829, 2689829, 2350793, 2350793, 2855707, 4591791, 4591791, 4591791, 2350793, 4591791, 4591791, 4591791, 2239846, 4727184, 5322483, 3285763, 3278282, 2569921, 2145888]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_4_4_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_4_4_0_0 lg mn ≤ 115750902339754871 := by decide +kernel
theorem cert : Cert pk2_4_4_0_0 ![5000000000000,1490000000000,0,0] 115750902339754871 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_4_4_0_0 115750902339754871 ≤ 118227183327522746 := by decide +kernel
end pk2_4_4_0_0_v

namespace pk2_5_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![789090677713,0,0,355137957],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1157323432755,141865954755,2804510885,130112914],
![0,0,0,0],
![0,0,0,0],
![0,0,0,964818873],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5578212563,1056260780,149982733],
![0,0,0,0],
![0,452021764211,78307586642,1343918361],
![8682538463138,0,0,0],
![38565976895637,0,0,0],
![0,911855108175,57181772983,0],
![36734465264752,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2067502215508,124119572770,23089450644,440662951]
  | some i => match i.val with
    | 1 => ![448961391759,122869767381,18917747023,402054150]
    | 3 => ![414257564013,122869767381,18917747023,437450629]
    | 4 => ![414257564013,122869767381,18917747023,437450629]
    | 5 => ![1829779928142,119870272456,20434616575,512712264]
    | 7 => ![2008805453508,123005051710,22433935727,455058609]
    | 9 => ![1837011870890,119963975834,25589370380,499657846]
    | 10 => ![2006926898757,122969393550,22412957290,455519426]
    | 12 => ![1704201682122,120130587357,24814761713,541187889]
    | 13 => ![2010902486176,123044875271,22457356286,454544322]
    | 15 => ![2681147767157,119752071347,20332657127,516257196]
    | 16 => ![3714260100966,147231406221,42022438156,361401685]
    | 17 => ![2367803334288,121430170871,21507644551,475400990]
    | 18 => ![1995778191747,122757704276,22288450511,458253701]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122849142977,18913613215,140361184,2767113,103142248,3829079,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 134062139, 134062139, 111948797, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 59095763, 111504922, 112296188, 147760845, 175818840],[4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 4674017, 2905473, 2905473, 3516839, 5640583, 5640583, 5640583, 2905473, 5640583, 5640583, 5640583, 2762285, 5747876, 6835641, 3532277, 3504758, 2608908, 2166086]⟩,
⟨67524,122849142977,18913613215,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948797, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 111155610, 112296188, 147657552, 175818840],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 2905473, 2905473, 3516839, 5640583, 5640583, 5640583, 2905473, 5640583, 5640583, 5640583, 2762285, 5747876, 6936189, 3544425, 3504758, 2610628, 2166086]⟩,
⟨67524,122849142977,18913613215,129511539,3005428,95169554,4166189,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948796, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 111155610, 112296188, 147657552, 175818840],[4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 4816310, 2905473, 2905473, 3516839, 5640583, 5640583, 5640583, 2905473, 5640583, 5640583, 5640583, 2762285, 5747876, 6936189, 3544425, 3504758, 2610628, 2166086]⟩,
⟨52162,119850132492,20430294248,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 143423731, 143423731, 119766208, 76179100, 76179100, 76179100, 143423731, 76179100, 76179100, 76179100, 149942606, 74511299, 73694145, 113981274, 113981274, 149522073, 177094423],[3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 3098260, 2699844, 2699844, 3276070, 5259452, 5259452, 5259452, 2699844, 5259452, 5259452, 5259452, 2572566, 5377460, 5442525, 3446153, 3446153, 2579571, 2150676]⟩,
⟨53724,122984405457,22429286317,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 155762835, 155762835, 130069996, 82732985, 82732985, 82732985, 155762835, 82732985, 82732985, 82732985, 162281710, 80643000, 78110841, 116202313, 116202313, 150054927, 177458967],[2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2808997, 2475619, 2475619, 2993161, 4828581, 4828581, 4828581, 2475619, 4828581, 4828581, 4828581, 2367034, 4952912, 5125794, 3375879, 3375879, 2570695, 2146272]⟩,
⟨51492,119943820737,25584218492,0,0,0,0,[126613722, 126613722, 126613722, 126613722, 126613722, 126613722, 126613722, 126613722, 175237082, 175237082, 146331996, 90320387, 90320387, 90320387, 175237082, 90320387, 90320387, 90320387, 170456466, 90320387, 73872564, 115944772, 115944772, 149543598, 177109149],[3084301, 3084301, 3084301, 3084301, 3084301, 3084301, 3084301, 3084301, 2173114, 2173114, 2635963, 4407285, 4407285, 4407285, 2173114, 4407285, 4407285, 4407285, 2230868, 4407285, 5428318, 3383091, 3383091, 2579212, 2150498]⟩,
⟨54930,122948753056,22408313982,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 155633363, 155633363, 129961880, 82664216, 82664216, 82664216, 155633363, 82664216, 82664216, 82664216, 162152238, 80578662, 78064498, 116179008, 116179008, 150049336, 175818840],[2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2811841, 2477776, 2477776, 2995536, 4832672, 4832672, 4832672, 2477776, 4832672, 4832672, 4832672, 2369191, 4956739, 5129001, 3376531, 3376531, 2570788, 2166086]⟩,
⟨51440,120110405351,24809727581,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 170456466, 170456466, 142339935, 86314328, 86314328, 86314328, 170456466, 86314328, 86314328, 86314328, 176975341, 86314328, 70596030, 116196957, 116261593, 149148299, 176838712],[3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 3340658, 2230868, 2230868, 2723650, 4615530, 4615530, 4615530, 2230868, 4615530, 4615530, 4615530, 2152114, 4615530, 5689208, 3376029, 3374219, 2585797, 2153765]⟩,
⟨59598,123024222586,22452667237,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 155907377, 155907377, 130190696, 82809758, 82809758, 82809758, 155907377, 82809758, 82809758, 82809758, 162426252, 80714828, 78162579, 116228331, 116228331, 150061169, 177463237],[2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2805822, 2473211, 2473211, 2990510, 4824013, 4824013, 4824013, 2473211, 4824013, 4824013, 4824013, 2364627, 4948639, 5122214, 3375150, 3375150, 2570591, 2146220]⟩,
⟨49350,119731950474,20328363197,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 142794473, 142794473, 119240745, 75844872, 75844872, 75844872, 142794473, 75844872, 75844872, 75844872, 149313348, 74198600, 94698049, 113868008, 113868008, 152056097, 177390660],[3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 3115883, 2713666, 2713666, 3290786, 5282577, 5282577, 5282577, 2713666, 5282577, 5282577, 5282577, 2583048, 5402358, 4186125, 3450093, 3450093, 2537362, 2147097]⟩,
⟨29424,147206847232,42014726963,0,0,0,0,[170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 202924353, 202924353, 250671240, 170456466, 170456466, 146945235, 146945235, 146945235, 250671240, 146945235, 146945235, 146945235, 202924353, 140718878, 120185727, 136429233, 137963131, 155131069, 180931730],[2230868, 1838628, 2230868, 2230868, 2230868, 1838628, 1838628, 1838628, 1445339, 2230868, 2230868, 2622493, 2622493, 2622493, 1445339, 2622493, 2622493, 2622493, 1838628, 2759256, 3264321, 2853479, 2819787, 2486142, 2104318]⟩,
⟨50208,121409778972,21503153530,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 146945235, 150046087, 125296217, 79696549, 79696549, 79696549, 150046087, 79696549, 79696549, 79696549, 156564962, 77802163, 86967597, 115173298, 115173298, 151123454, 178189983],[2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2934566, 2622493, 2570843, 3121198, 5016079, 5016079, 5016079, 2570843, 5016079, 5016079, 5016079, 2462258, 5147152, 4576667, 3404697, 3404697, 2552897, 2137440]⟩,
⟨47855,122737097971,22283842925,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 154864950, 154864950, 129320216, 82256076, 82256076, 82256076, 154864950, 82256076, 82256076, 82256076, 161383824, 80196812, 77789449, 116040694, 116040694, 150016152, 177432440],[2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2828719, 2490575, 2490575, 3009630, 4856951, 4856951, 4856951, 2490575, 4856951, 4856951, 4856951, 2381990, 4981465, 5148031, 3380405, 3380405, 2571341, 2146592]⟩,
⟨60285,124098746513,23084633108,0,0,0,0,[142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 159808445, 159808445, 133448289, 84881801, 84881801, 84881801, 159808445, 84881801, 84881801, 84881801, 166327320, 82653396, 79558939, 116930523, 116930523, 150229633, 177578489],[2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 2720134, 2408231, 2408231, 2918956, 4700749, 4700749, 4700749, 2408231, 4700749, 4700749, 4700749, 2299647, 4833315, 5025600, 3355485, 3355485, 2567785, 2144828]⟩]  -- adjusted tangent
private theorem success : checkAll pk2_5_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_5_0_0_0 lg mn ≤ 117739504336096684 := by decide +kernel
theorem cert : Cert pk2_5_0_0_0 ![5000000000000,1490000000000,0,0] 117739504336096684 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_5_0_0_0 117739504336096684 ≤ 120132245996422619 := by decide +kernel
end pk2_5_0_0_0_v
end
end Band78A1.Early80

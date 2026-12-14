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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![788938958682,0,0,355069674],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531543713518,110793512758,1275895400,172874444],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1031233192],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8981691317,195754122,234340133],
![0,0,0,0],
![0,413376411996,70088254304,1521810625],
![6048017403776,0,0,0],
![39832643459514,0,0,0],
![0,993611798960,62743035513,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1807611512042,119750599893,20187043742,536253385]
  | some i => match i.val with
    | 1 => ![448875101376,123960617939,18662007061,401977638]
    | 3 => ![414177910492,123960617939,18662007061,437366520]
    | 4 => ![414177910492,123960617939,18662007061,437366520]
    | 5 => ![1829428115042,119847224912,20430687806,520663212]
    | 7 => ![2008419219042,122981401440,22429622360,454971114]
    | 9 => ![1822894511130,121482605637,25785619406,503865954]
    | 10 => ![2006541144042,122945750136,22408647906,455431842]
    | 12 => ![1703874014042,120107394579,25924650632,541083834]
    | 13 => ![2010515848512,123021217344,22453038206,454456926]
    | 15 => ![2334316326510,119729041380,20328747792,524972616]
    | 16 => ![3271381694042,147203097932,42434267836,361332198]
    | 17 => ![1925491988862,121406823404,21503509406,475309566]
    | 18 => ![1876727262342,120480896530,22537175168,487269378]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,123959837936,18660928642,140361184,2766584,103142248,3828346,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 121974199, 121974199, 102772617, 65370084, 65370084, 65370084, 121974199, 65370084, 65370084, 65370084, 121974199, 61759600, 43659816, 95998810, 100246476, 141853527, 169960505],[4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 3213618, 3213618, 3843972, 6156526, 6156526, 6156526, 3213618, 6156526, 6156526, 6156526, 3213618, 6527205, 9319026, 4130335, 3950765, 2733810, 2238701]⟩,
⟨67524,123959837936,18660928642,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 95572722, 100246476, 141750234, 169960505],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 3280593, 3280593, 3843972, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6527205, 9510966, 4148347, 3950765, 2736079, 2238701]⟩,
⟨67524,123959837936,18660928642,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 119582281, 119582281, 102772617, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 61759600, 42803645, 95572722, 100246476, 141750234, 169960505],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 3280593, 3280593, 3843972, 6156526, 6156526, 6156526, 3280593, 6156526, 6156526, 6156526, 3280593, 6527205, 9510966, 4148347, 3950765, 2736079, 2238701]⟩,
⟨52162,119846444909,20429665852,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 133991162, 133991162, 111889526, 71169036, 71169036, 71169036, 133991162, 71169036, 71169036, 71169036, 135199520, 67185000, 58258197, 102211677, 102211677, 143614755, 171236088],[3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 2906476, 2906476, 3518227, 5642503, 5642503, 5642503, 2906476, 5642503, 5642503, 5642503, 2879939, 5989520, 6932468, 3867686, 3867686, 2695132, 2221024]⟩,
⟨53724,122980621437,22428596228,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 146330266, 146330266, 122193314, 77722921, 77722921, 77722921, 146330266, 77722921, 77722921, 77722921, 147538624, 73316702, 62674894, 104432715, 104432715, 144147609, 171600632],[2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2635497, 2635497, 3207483, 5151648, 5151648, 5151648, 2635497, 5151648, 5151648, 5151648, 2612109, 5471531, 6433234, 3777512, 3777512, 2683430, 2216621]⟩,
⟨51492,121481825634,25784600422,0,0,0,0,[125664860, 125664860, 125664860, 125664860, 125664860, 125664860, 125664860, 125664860, 162307884, 146945235, 139492267, 88726189, 88726189, 88726189, 162307884, 88726189, 88726189, 88726189, 162307884, 83611171, 58096978, 103183706, 108161601, 143595304, 171222781],[3110279, 3110279, 3110279, 3110279, 3110279, 3110279, 3110279, 3110279, 2366145, 2621991, 2785666, 4486964, 4486964, 4486964, 2366145, 4486964, 4486964, 4486964, 2366145, 4775424, 6953209, 3826594, 3647853, 2695559, 2221185]⟩,
⟨54930,122944970133,22407624488,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 146200794, 146200794, 122085199, 77654152, 77654152, 77654152, 146200794, 77654152, 77654152, 77654152, 147409152, 73252363, 62628550, 104409410, 104409410, 144142018, 171596807],[2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2638340, 2638340, 3210510, 5156406, 5156406, 5156406, 2638340, 5156406, 5156406, 5156406, 2614265, 5476652, 6437992, 3778323, 3778323, 2683553, 2216667]⟩,
⟨51440,120106614576,25923624300,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 154102961, 154102961, 140208924, 84240938, 84240938, 84240938, 154102961, 84240938, 84240938, 84240938, 154102961, 84037648, 55160083, 101722110, 105262689, 143240981, 170980377],[3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 2502788, 2502788, 2769927, 4737967, 4737967, 4737967, 2502788, 4737967, 4737967, 4737967, 2502788, 4750058, 7333633, 3888383, 3748653, 2703340, 2224113]⟩,
⟨59598,123020437341,22451976218,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 146474808, 146474808, 122314014, 77799694, 77799694, 77799694, 146474808, 77799694, 77799694, 77799694, 147683166, 73388530, 62726632, 104458733, 104458733, 144153851, 171604902],[2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2632322, 2632322, 3204103, 5146337, 5146337, 5146337, 2632322, 5146337, 5146337, 5146337, 2609702, 5465812, 6427922, 3776608, 3776608, 2683293, 2216570]⟩,
⟨49350,119728261377,20327737768,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 133361904, 133361904, 111364064, 70834807, 70834807, 70834807, 133361904, 70834807, 70834807, 70834807, 134570262, 66872302, 70716577, 102098410, 102098410, 145117801, 171812439],[3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 2920295, 2920295, 3536498, 5669111, 5669111, 5669111, 2920295, 5669111, 5669111, 5669111, 2893758, 6017905, 5678523, 3872474, 3872474, 2662124, 2214063]⟩,
⟨29424,147202317929,42433343606,0,0,0,0,[202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 225310044, 143311922, 143311922, 143311922, 202924353, 143311922, 143311922, 143311922, 170456466, 134680645, 93839144, 120971394, 126660099, 147907433, 174172857],[1838276, 1838276, 1838276, 2230441, 1838276, 2230441, 1838276, 1838276, 1838276, 1838276, 1653921, 2701782, 2701782, 2701782, 1838276, 2701782, 2701782, 2701782, 2230441, 2891334, 4228708, 3241697, 3082412, 2605967, 2185552]⟩,
⟨50208,121406043401,21502492060,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 140613518, 140613518, 117419535, 74686484, 74686484, 74686484, 140613518, 74686484, 74686484, 74686484, 141821876, 70475864, 60628624, 103403701, 103403701, 143900736, 171431737],[2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2761042, 2761042, 3341150, 5362484, 5362484, 5362484, 2761042, 5362484, 5362484, 5362484, 2734505, 5697686, 6657601, 3817293, 3817293, 2688852, 2218661]⟩,
⟨47855,120480116527,22536167363,0,0,0,0,[129375925, 129375925, 129375925, 129375925, 129375925, 129375925, 129375925, 129375925, 146994172, 146994172, 122747710, 78075553, 78075553, 78075553, 146994172, 78075553, 78075553, 78075553, 148202531, 73646619, 59425328, 103844781, 104552218, 143755564, 171332420],[3007831, 3007831, 3007831, 3007831, 3007831, 3007831, 3007831, 3007831, 2621176, 2621176, 3191960, 5127254, 5127254, 5127254, 2621176, 5127254, 5127254, 5127254, 2601053, 5445266, 6796336, 3798647, 3773357, 2692040, 2219861]⟩,
⟨47901,119749819890,20186020373,0,0,0,0,[124611290, 124611290, 124611290, 124611290, 124611290, 124611290, 124611290, 124611290, 132487188, 132487188, 110633631, 70370204, 70370204, 70370204, 132487188, 70370204, 70370204, 70370204, 133695546, 66437627, 57719860, 101940961, 101940961, 143549807, 171191655],[3139779, 3139779, 3139779, 3139779, 3139779, 3139779, 3139779, 3139779, 2939504, 2939504, 3561897, 5706097, 5706097, 5706097, 2939504, 5706097, 5706097, 5706097, 2912968, 6057361, 7001727, 3879131, 3879131, 2696558, 2221561]⟩]
private theorem success : checkAll pk2_29_1_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_1_1_0 lg mn ≤ 110022242806802210 := by decide +kernel
theorem cert : Cert pk2_29_1_1_0 ![5000000000000,1490000000000,0,0] 110022242806802210 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_1_1_0 110022242806802210 ≤ 112301148664335730 := by decide +kernel
end pk2_29_1_1_0_v

namespace pk2_29_21_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506142757518,0,0,419242336],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![709613627018,121145537154,670954616,206203545],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1104687261],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5211525433,928894637,169531266],
![0,0,0,0],
![8075528818,362828387932,67150189174,1626853841],
![4528528526286,0,0,0],
![39972960495390,0,0,0],
![0,1070282947090,60772557840,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1505723446548,111967752732,20155951813,509515542]
  | some i => match i.val with
    | 1 => ![448875089306,120163104008,19521189913,401976957]
    | 3 => ![414177904920,120163118738,19521189913,437366520]
    | 4 => ![414177904920,120163118738,19521189913,437366520]
    | 5 => ![1414063684848,111364750251,19772800213,543871206]
    | 7 => ![1541862389670,112729650366,20639717113,495969912]
    | 9 => ![1387899990858,109523877631,22462049014,582635593]
    | 10 => ![1541110221408,112713796908,20629647013,496251954]
    | 12 => ![1327238383878,108656172821,22005231440,659519893]
    | 13 => ![1561969560588,113153564028,20908874713,488433510]
    | 15 => ![2075892713718,111364750251,19772800213,520244004]
    | 16 => ![2837167562178,142783882428,40095135013,361332198]
    | 17 => ![1735605847377,111364750251,19772800213,520244004]
    | 18 => ![1531343743298,112507892136,20498912113,499912506]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,120162324005,19520111494,140361184,2766584,103142248,3828346,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 124642790, 124642790, 104083154, 62731061, 62731061, 62731061, 124642790, 62731061, 62731061, 62731061, 130376708, 62731061, 41274909, 91141026, 98079066, 137460021, 165603660],[5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 3138897, 3138897, 3789667, 6427468, 6427468, 6427468, 3138897, 6427468, 6427468, 6427468, 2985853, 6427468, 9870641, 4364990, 4042392, 2830296, 2311258]⟩,
⟨67524,120162338735,19520111494,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 124642790, 124642790, 104083154, 61423510, 61423510, 61423510, 124642790, 61423510, 61423510, 61423510, 130376708, 61423510, 40418738, 90631074, 98079066, 137356728, 165603660],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 3138897, 3138897, 3789667, 6565955, 6565955, 6565955, 3138897, 6565955, 6565955, 6565955, 2985853, 6565955, 10081600, 4390748, 4042392, 2832564, 2311258]⟩,
⟨67524,120162338735,19520111494,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 124642790, 124642790, 104083154, 61423510, 61423510, 61423510, 124642790, 61423510, 61423510, 61423510, 130376708, 61423510, 40418738, 90631074, 98079066, 137356728, 165603660],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 3138897, 3138897, 3789667, 6565955, 6565955, 6565955, 3138897, 6565955, 6565955, 6565955, 2985853, 6565955, 10081600, 4390748, 4042392, 2832564, 2311258]⟩,
⟨52162,111363970248,19771778259,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 126195939, 126195939, 105380114, 67028615, 67028615, 67028615, 126195939, 67028615, 67028615, 67028615, 131929857, 65560191, 52602098, 97887730, 98358633, 138826595, 165883227],[3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3095408, 3095408, 3744570, 6003716, 6003716, 6003716, 3095408, 6003716, 6003716, 6003716, 2951744, 6137008, 7698894, 4050481, 4030573, 2800285, 2306603]⟩,
⟨53724,112728870363,20638690981,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 131547279, 131547279, 109848759, 69870966, 69870966, 69870966, 131547279, 69870966, 69870966, 69870966, 137281197, 68219446, 55755601, 99321874, 99321874, 139207050, 166846468],[3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 2960146, 2960146, 3589188, 5745841, 5745841, 5745841, 2960146, 5745841, 5745841, 5745841, 2834223, 5895622, 7254439, 3989852, 3989852, 2791930, 2290561]⟩,
⟨51492,109523097628,22461030030,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 142796243, 142796243, 119242223, 75845825, 75845825, 75845825, 142796243, 75845825, 75845825, 75845825, 148530160, 73809421, 51956496, 96718794, 96718794, 138748706, 166555960],[3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 2713107, 2713107, 3290114, 5281500, 5281500, 5281500, 2713107, 5281500, 5281500, 5281500, 2595596, 5432306, 7800621, 4099897, 4099897, 2801995, 2295399]⟩,
⟨54930,112713016905,20628623595,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 131485119, 131485119, 109796852, 69837950, 69837950, 69837950, 131485119, 69837950, 69837950, 69837950, 137219037, 68188556, 55737039, 99310685, 99310685, 139204811, 166835279],[3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 2961511, 2961511, 3590993, 5748707, 5748707, 5748707, 2961511, 5748707, 5748707, 5748707, 2835588, 5898425, 7256827, 3990325, 3990325, 2791979, 2290747]⟩,
⟨51440,108655392818,22004205108,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 139976381, 139976381, 116887493, 74348063, 74348063, 74348063, 129133695, 74348063, 74348063, 74348063, 145710298, 72408140, 50459638, 94698049, 94698049, 138568116, 166432413],[3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 2775034, 2775034, 3356047, 5389425, 5389425, 5389425, 3013150, 5389425, 5389425, 5389425, 2649112, 5543860, 8036481, 4185324, 4185324, 2805961, 2297457]⟩,
⟨59598,113152784025,20907812725,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 133208745, 133208745, 111236168, 70753450, 70753450, 70753450, 133208745, 70753450, 70753450, 70753450, 138942663, 69045082, 56251754, 99620938, 99620938, 139266909, 166910480],[3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 2923658, 2923658, 3540946, 5675587, 5675587, 5675587, 2923658, 5675587, 5675587, 5675587, 2797736, 5820677, 7190606, 3977209, 3977209, 2790615, 2289495]⟩,
⟨49350,111363970248,19771790189,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 126195939, 126195939, 105380114, 67028615, 67028615, 67028615, 126195939, 67028615, 67028615, 67028615, 131929857, 65560191, 68933075, 98358633, 98358633, 140796852, 165883227],[3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3095408, 3095408, 3744570, 6003716, 6003716, 6003716, 3095408, 6003716, 6003716, 6003716, 2951744, 6137008, 5830844, 4030573, 4030573, 2757016, 2306603]⟩,
⟨29424,142783102425,40094210783,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 250671240, 250671240, 210134418, 133659221, 133659221, 133659221, 202924353, 133659221, 133659221, 133659221, 202924353, 127898642, 87717925, 118803426, 120939005, 143063158, 169507625],[1838276, 2230441, 1838276, 1838276, 2230441, 1838276, 1838276, 1838276, 1445062, 1445062, 1778898, 2913765, 2913765, 2913765, 1838276, 2913765, 2913765, 2913765, 1838276, 3047732, 4537892, 3302401, 3242604, 2707246, 2246243]⟩,
⟨50208,111363970248,19771782867,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 126195939, 126195939, 105380114, 67028615, 67028615, 67028615, 126195939, 67028615, 67028615, 67028615, 131929857, 65560191, 60536321, 98358633, 98358633, 139783822, 165883227],[3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3095408, 3095408, 3744570, 6003716, 6003716, 6003716, 3095408, 6003716, 6003716, 6003716, 2951744, 6137008, 6668244, 4030573, 4030573, 2779263, 2306603]⟩,
⟨47855,112507112133,20497904308,0,0,0,0,[126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 130678113, 130678113, 109122960, 69409311, 69409311, 69409311, 130678113, 69409311, 69409311, 69409311, 136412031, 67787529, 55496048, 99165424, 99165424, 139175736, 166690018],[3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 2979234, 2979234, 3614425, 5787615, 5787615, 5787615, 2979234, 5787615, 5787615, 5787615, 2853311, 5934828, 7287831, 3996466, 3996466, 2792617, 2293166]⟩,
⟨54277,111966972729,20154894970,0,0,0,0,[124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 128561073, 128561073, 107355123, 68284850, 68284850, 68284850, 128561073, 68284850, 68284850, 68284850, 134294991, 66735503, 54863851, 98784357, 98784357, 139099465, 166308951],[3145153, 3145153, 3145153, 3145153, 3145153, 3145153, 3145153, 3145153, 3029184, 3029184, 3675896, 5889685, 5889685, 5889685, 3029184, 5889685, 5889685, 5889685, 2899803, 6030322, 7375919, 4012576, 4012576, 2794292, 2299513]⟩]
private theorem success : checkAll pk2_29_21_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_21_0_0 lg mn ≤ 104572076095489639 := by decide +kernel
theorem cert : Cert pk2_29_21_0_0 ![5000000000000,1490000000000,0,0] 104572076095489639 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_21_0_0 104572076095489639 ≤ 106896993187947715 := by decide +kernel
end pk2_29_21_0_0_v

namespace pk2_29_21_5_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227845433640,0,0,516535113],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![869899335224,133717478341,3264890340,123556379],
![0,0,0,0],
![0,0,0,0],
![0,0,0,3028466953],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9631047424,0,0],
![0,0,0,0],
![126087144490,357677315348,64950471481,0],
![4528528526286,0,0,0],
![39972960495390,0,0,0],
![0,1071290698938,63815473166,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![983632228776,99895017894,17012951219,614772474]
  | some i => match i.val with
    | 1 => ![448875089306,131247993199,17012951219,401976795]
    | 3 => ![414177904920,121223111760,19281335896,437366520]
    | 4 => ![414177904920,131247993199,17012951219,437366520]
    | 5 => ![1000409411010,98074765094,17345194913,600727074]
    | 7 => ![1080879674700,100361252442,18627934820,552504510]
    | 9 => ![982779510570,97573309721,18639871962,611291394]
    | 10 => ![1081006480536,100364851066,18630121050,552428370]
    | 12 => ![948615112200,96815361529,18042786336,635436036]
    | 13 => ![1112524087000,105992921269,19173296024,537029946]
    | 15 => ![1397259924316,98074765094,17345194913,600727074]
    | 16 => ![1982071115460,127855927154,29515168919,361332198]
    | 17 => ![1086433329000,99041368858,17827552019,580335774]
    | 18 => ![1070067808000,100053974866,18441601696,558983618]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131247213196,17011872800,140361184,2766584,103142248,3828346,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 125171801, 125171801, 104524905, 58283834, 58283834, 58283834, 125171801, 58283834, 58283834, 58283834, 125171801, 58283834, 41274909, 91141026, 94698049, 137460021, 165603660],[5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 3124085, 3124085, 3774307, 6929169, 6929169, 6929169, 3124085, 6929169, 6929169, 6929169, 3124085, 6929169, 9870641, 4364990, 4185324, 2830296, 2311258]⟩,
⟨67524,121222331757,19280257477,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 139174177, 139174177, 116217611, 56976283, 56976283, 56976283, 139174177, 56976283, 56976283, 56976283, 139174177, 56976283, 40418738, 90631074, 97218476, 137356728, 165603660],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 2792651, 2792651, 3374804, 7097392, 7097392, 7097392, 2792651, 7097392, 7097392, 7097392, 2792651, 7097392, 10081600, 4390748, 4078773, 2832564, 2311258]⟩,
⟨67524,131247213196,17011872800,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 125171801, 125171801, 104524905, 56976283, 56976283, 56976283, 125171801, 56976283, 56976283, 56976283, 125171801, 56976283, 40418738, 90631074, 94698049, 137356728, 165603660],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 3124085, 3124085, 3774307, 7097392, 7097392, 7097392, 3124085, 7097392, 7097392, 7097392, 3124085, 7097392, 10081600, 4390748, 4185324, 2832564, 2311258]⟩,
⟨52162,98073985091,17344172959,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 127222688, 127222688, 106237502, 67573961, 67573961, 67573961, 127222688, 67573961, 67573961, 67573961, 127222688, 63221037, 49262099, 95067208, 95067208, 138423639, 165972820],[3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3066659, 3066659, 3714757, 5954214, 5954214, 5954214, 3066659, 5954214, 5954214, 5954214, 3066659, 6377163, 8238745, 4169718, 4169718, 2809134, 2305111]⟩,
⟨53724,100360472439,18626908688,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 135140836, 135140836, 112849564, 71779666, 71779666, 71779666, 135140836, 71779666, 71779666, 71779666, 135140836, 67155823, 51247744, 96492475, 96492475, 138663198, 166497461],[3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 2881228, 2881228, 3484845, 5593892, 5593892, 5593892, 2881228, 5593892, 5593892, 5593892, 2881228, 5992169, 7912299, 4109465, 4109465, 2803873, 2296373]⟩,
⟨51492,97572529718,18638852978,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 135214523, 135214523, 112911096, 69817561, 69817561, 69817561, 135214523, 69817561, 69817561, 69817561, 135214523, 67192440, 48827072, 95639248, 96462228, 138371155, 166297664],[3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 2879609, 2879609, 3482706, 5750557, 5750557, 5750557, 2879609, 5750557, 5750557, 5750557, 2879609, 5988845, 8314059, 4145535, 4110744, 2810287, 2299701]⟩,
⟨54930,100364071063,18629097632,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 135154332, 135154332, 112860834, 71786834, 71786834, 71786834, 135154332, 71786834, 71786834, 71786834, 135154332, 67162529, 51250874, 96494904, 96494904, 138663575, 166497719],[3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 2880931, 2880931, 3484453, 5593321, 5593321, 5593321, 2880931, 5593321, 5593321, 5593321, 2880931, 5991560, 7911806, 4109362, 4109362, 2803865, 2296369]⟩,
⟨51440,96814581526,18041760004,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 131528809, 131528809, 109833335, 68530087, 68530087, 68530087, 131528809, 68530087, 68530087, 68530087, 131528809, 65360889, 47984048, 94698049, 94698049, 138269448, 166228083],[3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 2960551, 2960551, 3589724, 5867424, 5867424, 5867424, 2960551, 5867424, 5867424, 5867424, 2960551, 6157470, 8460008, 4185324, 4185324, 2812520, 2300859]⟩,
⟨59598,105992141266,19172234036,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 138507264, 138507264, 115660705, 73567736, 73567736, 73567736, 138507264, 73567736, 73567736, 73567736, 138507264, 68828710, 52028586, 97098432, 97098432, 138757403, 166561910],[3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 2807298, 2807298, 3390398, 5451546, 5451546, 5451546, 2807298, 5451546, 5451546, 5451546, 2807298, 5840317, 7789262, 4083848, 4083848, 2801804, 2295300]⟩,
⟨49350,98073985091,17344184889,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 127222688, 127222688, 106237502, 67573961, 67573961, 67573961, 127222688, 67573961, 67573961, 67573961, 127222688, 63221037, 59054591, 95067208, 95067208, 139605058, 165972820],[3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3066659, 3066659, 3714757, 5954214, 5954214, 5954214, 3066659, 5954214, 5954214, 5954214, 3066659, 6377163, 6839080, 4169718, 4169718, 2783189, 2305111]⟩,
⟨29424,127855147151,29514244689,0,0,0,0,[182192340, 182192340, 182192340, 170456466, 182192340, 170456466, 182192340, 182192340, 202345985, 170456466, 168969327, 107475515, 107475515, 107475515, 202345985, 107475515, 107475515, 107475515, 170456466, 100552246, 73485106, 108589402, 108589402, 141346034, 168332881],[2088689, 2088689, 2088689, 2230441, 2088689, 2230441, 2088689, 2088689, 1845262, 2230441, 2255207, 3671709, 3671709, 3671709, 1845262, 3671709, 3671709, 3671709, 2230441, 3937838, 5458124, 3632978, 3632978, 2744955, 2265807]⟩,
⟨50208,99040588855,17826534673,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 130200200, 130200200, 108723878, 69155459, 69155459, 69155459, 130200200, 69155459, 69155459, 69155459, 130200200, 64700660, 51384783, 95603161, 95603161, 138679731, 166508772],[3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 2989729, 2989729, 3628302, 5810658, 5810658, 5810658, 2989729, 5810658, 5810658, 5810658, 2989729, 6225254, 7890706, 4147061, 4147061, 2803510, 2296185]⟩,
⟨47855,100053194863,18440593891,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 133990632, 133990632, 111889084, 71168738, 71168738, 71168738, 133990632, 71168738, 71168738, 71168738, 133990632, 66584249, 50980954, 96285438, 96285438, 138631011, 166475441],[3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 2906487, 2906487, 3518243, 5642527, 5642527, 5642527, 2906487, 5642527, 5642527, 5642527, 2906487, 6044052, 7954337, 4118217, 4118217, 2804580, 2296740]⟩,
⟨47901,99894237891,17011927850,0,0,0,0,[104641724, 104641724, 104641724, 104641724, 104641724, 104641724, 104641724, 104641724, 125171801, 125171801, 104524905, 66484637, 66484637, 66484637, 125171801, 66484637, 66484637, 66484637, 125171801, 62201885, 48848114, 94698049, 94698049, 138373693, 165603660],[3770245, 3770245, 3770245, 3770245, 3770245, 3770245, 3770245, 3770245, 3124085, 3124085, 3774307, 6053094, 6053094, 6053094, 3124085, 6053094, 6053094, 6053094, 3124085, 6481797, 8310416, 4185324, 4185324, 2810231, 2311258]⟩]
private theorem success : checkAll pk2_29_21_5_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_21_5_0 lg mn ≤ 97941456307218752 := by decide +kernel
theorem cert : Cert pk2_29_21_5_0 ![5000000000000,1490000000000,0,0] 97941456307218752 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_21_5_0 97941456307218752 ≤ 100220362164752272 := by decide +kernel
end pk2_29_21_5_0_v

namespace pk2_29_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![788938958682,0,0,355069674],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![145939309546,86409607026,317355979,203253638],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1064858989],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7217351313,317386263,229906277],
![0,0,0,0],
![204728986164,385168598749,59559517515,1971795876],
![4190697935408,0,0,0],
![40395015745230,0,0,0],
![0,1068278867379,70453828829,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2067104695374,124095708210,23085011483,440578224]
  | some i => match i.val with
    | 1 => ![448875089306,125137133478,18395697383,401976952]
    | 3 => ![414177904920,125137133478,18395697383,437366520]
    | 4 => ![414177904920,125137133478,18395697383,437366520]
    | 5 => ![1829428115042,119847224912,20430687513,535400740]
    | 7 => ![2008419219042,122981401440,22429622483,454971114]
    | 9 => ![1814756250402,119657260512,25904562564,506410812]
    | 10 => ![2006541144042,122945750136,22408647983,455431842]
    | 12 => ![1703874014042,120107474118,25924650983,541083834]
    | 13 => ![2010515848512,123021217344,22453038216,454456926]
    | 15 => ![3065395855662,119729081330,20328747983,544654135]
    | 16 => ![4186893534012,148771791646,51671888783,361332198]
    | 17 => ![2593744288752,121406823404,21503509185,475309726]
    | 18 => ![2570874940042,122734101564,22284165000,458165592]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125136353475,18394618964,140361184,2766584,103142248,3828346,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 95391791, 95391791, 95391791, 61354200, 61354200, 61354200, 95391791, 61354200, 61354200, 61354200, 95391791, 58375513, 39196622, 84937980, 87322098, 137460021, 165603660],[4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4155996, 4155996, 4155996, 6573946, 6573946, 6573946, 4155996, 6573946, 6573946, 6573946, 4155996, 6917374, 10401654, 4696508, 4557885, 2830296, 2311258]⟩,
⟨67524,125136353475,18394618964,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 84428028, 87322098, 137356728, 165603660],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4271099, 4271099, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 6573946, 6573946, 4271099, 6917374, 10640934, 4726839, 4557885, 2832564, 2311258]⟩,
⟨67524,125136353475,18394618964,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 84428028, 87322098, 137356728, 165603660],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4271099, 4271099, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 6573946, 6573946, 4271099, 6917374, 10640934, 4726839, 4557885, 2832564, 2311258]⟩,
⟨52162,119846444909,20429665559,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 128074252, 128074252, 106948602, 68026299, 68026299, 68026299, 128074252, 68026299, 68026299, 68026299, 130033426, 64617814, 53795003, 89583198, 89583198, 139221249, 166879243],[3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3042815, 3042815, 3690031, 5913154, 5913154, 5913154, 3042815, 5913154, 5913154, 5913154, 2993391, 6233759, 7528493, 4443677, 4443677, 2791618, 2290015]⟩,
⟨53724,122980621437,22428596351,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 140413356, 140413356, 117252389, 74580184, 74580184, 74580184, 140413356, 74580184, 74580184, 74580184, 142372530, 70749516, 58211699, 91804237, 91804237, 139754103, 167243787],[2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2765438, 2765438, 3345830, 5370947, 5370947, 5370947, 2765438, 5370947, 5370947, 5370947, 2722412, 5675901, 6938450, 4331491, 4331491, 2779916, 2283944]⟩,
⟨51492,119656480509,25903543580,0,0,0,0,[125103835, 125103835, 125103835, 125103835, 125103835, 125103835, 125103835, 125103835, 135164452, 135164452, 135164452, 85973430, 85973430, 85973430, 135164452, 85973430, 85973430, 85973430, 135164452, 81408842, 53432969, 93417437, 95665281, 139177571, 166849361],[3125988, 3125988, 3125988, 3125988, 3125988, 3125988, 3125988, 3125988, 2880709, 2880709, 2880709, 4634922, 4634922, 4634922, 2880709, 4634922, 4634922, 4634922, 2880709, 4906413, 7580172, 4250008, 4144434, 2792577, 2290513]⟩,
⟨54930,122944970133,22407624565,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 140283884, 140283884, 117144274, 74511415, 74511415, 74511415, 140283884, 74511415, 74511415, 74511415, 142243058, 70685177, 58165356, 91780932, 91780932, 139748512, 167239962],[2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2768281, 2768281, 3348857, 5376421, 5376421, 5376421, 2768281, 5376421, 5376421, 5376421, 2725256, 5681023, 6944412, 4332668, 4332668, 2780039, 2284008]⟩,
⟨51440,120106694115,25923624651,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 127520553, 127520553, 127520553, 84128303, 84128303, 84128303, 127520553, 84128303, 84128303, 84128303, 127520553, 81470462, 50696888, 91787772, 95687602, 138847475, 166623532],[3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3058319, 3058319, 3058319, 4744666, 4744666, 4744666, 3058319, 4744666, 4744666, 4744666, 3058319, 4902748, 7999098, 4332323, 4143491, 2799826, 2294274]⟩,
⟨59598,123020437341,22451976228,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 140557898, 140557898, 117373090, 74656957, 74656957, 74656957, 140557898, 74656957, 74656957, 74656957, 142517072, 70821344, 58263437, 91830254, 91830254, 139760345, 167248057],[2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2762264, 2762264, 3342451, 5364835, 5364835, 5364835, 2762264, 5364835, 5364835, 5364835, 2719238, 5670182, 6931793, 4330177, 4330177, 2779779, 2283873]⟩,
⟨49350,119728301327,20327737959,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 127444994, 127444994, 106423139, 67692070, 67692070, 67692070, 127444994, 67692070, 67692070, 67692070, 129404168, 64305115, 84293145, 89469932, 89469932, 142900710, 167751494],[3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3060435, 3060435, 3708302, 5943493, 5943493, 5943493, 3060435, 5943493, 5943493, 5943493, 3007211, 6265863, 4734862, 4449398, 4449398, 2710813, 2275489]⟩,
⟨29424,148771011643,51670964553,0,0,0,0,[170456466, 206230076, 202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 170456466, 250671240, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 160449719, 111966681, 124295644, 124295644, 146239395, 171680598],[2230441, 1811052, 1838276, 2230441, 1838276, 1838276, 2230441, 1838276, 2230441, 1445062, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 1838276, 2397091, 3515544, 3148617, 3148617, 2637492, 2215655]⟩,
⟨50208,121406043401,21502491839,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 134696608, 134696608, 112478610, 71543747, 71543747, 71543747, 134696608, 71543747, 71543747, 71543747, 136655782, 67908678, 72654900, 90775222, 90775222, 141496609, 168435895],[2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2890983, 2890983, 3497744, 5612673, 5612673, 5612673, 2890983, 5612673, 5612673, 5612673, 2847958, 5923831, 5524216, 4383467, 4383467, 2741649, 2264091]⟩,
⟨47855,122733321561,22283157195,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 139515470, 139515470, 116502609, 74103274, 74103274, 74103274, 139515470, 74103274, 74103274, 74103274, 141474645, 70303328, 72090585, 91642617, 91642617, 141428527, 168389318],[2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2785156, 2785156, 3366824, 5408913, 5408913, 5408913, 2785156, 5408913, 5408913, 5408913, 2742131, 5711421, 5569140, 4339655, 4339655, 2743144, 2264867]⟩,
⟨60285,124094928207,23083923098,0,0,0,0,[142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 144458966, 144458966, 120630682, 76728999, 76728999, 76728999, 144458966, 76728999, 76728999, 76728999, 146418140, 72759911, 59659797, 92532447, 92532447, 139928809, 167363309],[2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 2676592, 2676592, 3251237, 5220405, 5220405, 5220405, 2676592, 5220405, 5220405, 5220405, 2633567, 5515856, 6769303, 4294709, 4294709, 2776079, 2281954]⟩]
private theorem success : checkAll pk2_29_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_24_0_0 lg mn ≤ 111074865474180610 := by decide +kernel
theorem cert : Cert pk2_29_24_0_0 ![5000000000000,1490000000000,0,0] 111074865474180610 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_24_0_0 111074865474180610 ≤ 113467009098600440 := by decide +kernel
end pk2_29_24_0_0_v

namespace pk2_29_24_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![788938958682,0,0,355069674],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![145939309546,86409607026,317355979,203253638],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1064331312],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7221259029,316631064,229983812],
![0,0,0,0],
![204728986164,335212794797,55470619938,2184758391],
![3027827669338,0,0,0],
![39858794782960,0,0,0],
![0,1142973372747,70028402105,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2067104695374,124095708210,23085011321,440578224]
  | some i => match i.val with
    | 1 => ![448875089306,125116523597,18400356799,401977079]
    | 3 => ![414177904920,125137222371,18395697314,437366520]
    | 4 => ![414177904920,125137222371,18395697314,437366520]
    | 5 => ![1829428115042,119847224912,20430687733,539118953]
    | 7 => ![2008419219042,122981401440,22429622434,454971114]
    | 9 => ![1815760639042,121318767818,25889886133,506096694]
    | 10 => ![2006541144042,122945750136,22408647957,455431842]
    | 12 => ![1703874014042,120107563011,25924650821,541083834]
    | 13 => ![2010515848512,123021217344,22453038521,454456926]
    | 15 => ![3065395855662,119729075456,20328747914,545182253]
    | 16 => ![3602057486850,168742671866,51671888621,297801493]
    | 17 => ![2593744288752,121406823404,21503509333,475309853]
    | 18 => ![2570874940042,122734101564,22284165221,458165592]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125115743594,18399278380,140361184,2766584,103142248,3828346,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 95391791, 95391791, 95391791, 61369477, 61369477, 61369477, 95391791, 61369477, 61369477, 61369477, 95391791, 58387489, 39196622, 80968007, 82783233, 132401847, 160592082],[4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4155996, 4155996, 4155996, 6572185, 6572185, 6572185, 4155996, 6572185, 6572185, 6572185, 4155996, 6915994, 10401654, 4932633, 4824668, 2941379, 2394720]⟩,
⟨67524,125136442368,18394618895,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58373196, 38340451, 80359434, 82778056, 132298554, 160586905],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4271099, 4271099, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 6573946, 6573946, 4271099, 6917672, 10640934, 4969262, 4824976, 2943647, 2394806]⟩,
⟨67524,125136442368,18394618895,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58373196, 38340451, 80359434, 82778056, 132298554, 160586905],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4271099, 4271099, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 6573946, 6573946, 4271099, 6917672, 10640934, 4969262, 4824976, 2943647, 2394806]⟩,
⟨52162,119846444909,20429665779,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 128074252, 128074252, 106948602, 68026299, 68026299, 68026299, 128074252, 68026299, 68026299, 68026299, 130028764, 64615497, 53795003, 85039152, 85039156, 134163075, 161862488],[3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3042815, 3042815, 3690031, 5913154, 5913154, 5913154, 3042815, 5913154, 5913154, 5913154, 2993494, 6233997, 7528493, 4690491, 4690491, 2902700, 2373563]⟩,
⟨53724,122980621437,22428596302,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 140413356, 140413356, 117252389, 74580184, 74580184, 74580184, 140413356, 74580184, 74580184, 74580184, 142367868, 70747199, 58211699, 87260190, 87260195, 134695929, 162227032],[2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2765438, 2765438, 3345830, 5370947, 5370947, 5370947, 2765438, 5370947, 5370947, 5370947, 2722515, 5676085, 6938450, 4561012, 4561012, 2890998, 2367492]⟩,
⟨51492,121317987815,25888867149,0,0,0,0,[125173061, 125173061, 125173061, 125173061, 125173061, 125173061, 125173061, 125173061, 135233678, 135233678, 135088799, 85925310, 85925310, 85925310, 135233678, 85925310, 85925310, 85925310, 135233678, 81361505, 53457748, 91104928, 91104932, 134122387, 161834652],[3124049, 3124049, 3124049, 3124049, 3124049, 3124049, 3124049, 3124049, 2879189, 2879189, 2882370, 4637784, 4637784, 4637784, 2879189, 4637784, 4637784, 4637784, 2879189, 4909229, 7576635, 4366814, 4366813, 2903594, 2374027]⟩,
⟨54930,122944970133,22407624539,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 140283884, 140283884, 117144274, 74511415, 74511415, 74511415, 140283884, 74511415, 74511415, 74511415, 142238396, 70682861, 58165356, 87236885, 87236890, 134690338, 162223207],[2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2768281, 2768281, 3348857, 5376421, 5376421, 5376421, 2768281, 5376421, 5376421, 5376421, 2725358, 5681207, 6944412, 4562190, 4562189, 2891121, 2367556]⟩,
⟨51440,120106783008,25923624489,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 127520553, 127520553, 127520553, 84128303, 84128303, 84128303, 127520553, 84128303, 84128303, 84128303, 127520553, 81468145, 50696888, 88262117, 91143560, 133789301, 161606777],[3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3058319, 3058319, 3058319, 4744666, 4744666, 4744666, 3058319, 4744666, 4744666, 4744666, 3058319, 4902886, 7999098, 4510405, 4364862, 2910909, 2377822]⟩,
⟨59598,123020437341,22451976533,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 140557898, 140557898, 117373090, 74656957, 74656957, 74656957, 140557898, 74656957, 74656957, 74656957, 142512410, 70819027, 58263437, 87286208, 87286213, 134702171, 162231302],[2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2762264, 2762264, 3342451, 5364835, 5364835, 5364835, 2762264, 5364835, 5364835, 5364835, 2719341, 5670367, 6931793, 4559698, 4559698, 2890861, 2367421]⟩,
⟨49350,119728295453,20327737890,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 127444994, 127444994, 106423139, 67692070, 67692070, 67692070, 127444994, 67692070, 67692070, 67692070, 129399506, 64302799, 84293145, 84925885, 84925890, 137842536, 162734739],[3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3060435, 3060435, 3708302, 5943493, 5943493, 5943493, 3060435, 5943493, 5943493, 5943493, 3007313, 6266101, 4734862, 4697228, 4697227, 2821896, 2359037]⟩,
⟨29424,168741891863,51670964391,0,0,0,0,[202924353, 248315005, 202924353, 202924353, 202924353, 202924353, 202924353, 248315005, 202924353, 202924353, 149301303, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 160447402, 97535551, 119751597, 119751602, 139440171, 165472731],[1838276, 1464467, 1838276, 1838276, 1838276, 1838276, 1838276, 1464467, 1838276, 1838276, 2582754, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 1838276, 2397129, 4065369, 3275852, 3275852, 2786810, 2313439]⟩,
⟨50208,121406043401,21502491987,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 134696608, 134696608, 112478610, 71543747, 71543747, 71543747, 134696608, 71543747, 71543747, 71543747, 136651120, 67906361, 72654900, 86231176, 86231180, 136438435, 163419140],[2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2890983, 2890983, 3497744, 5612673, 5612673, 5612673, 2890983, 5612673, 5612673, 5612673, 2848060, 5924041, 5524216, 4619592, 4619592, 2852731, 2347639]⟩,
⟨47855,122733321561,22283157416,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 139515470, 139515470, 116502609, 74103274, 74103274, 74103274, 139515470, 74103274, 74103274, 74103274, 141469983, 70301011, 72090585, 87098571, 87098576, 136370353, 163372563],[2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2785156, 2785156, 3366824, 5408913, 5408913, 5408913, 2785156, 5408913, 5408913, 5408913, 2742233, 5711605, 5569140, 4569176, 4569176, 2854226, 2348415]⟩,
⟨60285,124094928207,23083922936,0,0,0,0,[142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 144458966, 144458966, 120630682, 76728999, 76728999, 76728999, 144458966, 76728999, 76728999, 76728999, 146413478, 72757595, 59659797, 87988400, 87988405, 134870635, 162346554],[2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 2676592, 2676592, 3251237, 5220405, 5220405, 5220405, 2676592, 5220405, 5220405, 5220405, 2633669, 5516040, 6769303, 4524230, 4524230, 2887162, 2365501]⟩]
private theorem success : checkAll pk2_29_24_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_24_16_0 lg mn ≤ 109229560083162113 := by decide +kernel
theorem cert : Cert pk2_29_24_16_0 ![5000000000000,1490000000000,0,0] 109229560083162113 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_24_16_0 109229560083162113 ≤ 111621703707581943 := by decide +kernel
end pk2_29_24_16_0_v

namespace pk2_29_24_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![788938958682,0,0,355069674],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,55154149061,0,214288605],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047532337],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11726895097,0,266266713],
![0,0,0,0],
![257634986440,362229059544,51932975438,2402358498],
![2891426652988,0,0,0],
![40088229108580,0,0,0],
![0,1145115760020,73654974434,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2067104695374,124095708210,23085011464,440578224]
  | some i => match i.val with
    | 1 => ![448875096552,122728392248,18940756604,401976846]
    | 3 => ![414177915530,122728392248,18940756604,437367079]
    | 4 => ![414177915530,122728392248,18940756604,437367079]
    | 5 => ![1829428115042,119847272946,20430687876,570499065]
    | 7 => ![2008419219042,122981401440,22429622464,454971114]
    | 9 => ![1797673195212,119436064040,26154240064,511752762]
    | 10 => ![2006541144042,122945750136,22408647964,455431842]
    | 12 => ![1703874014042,119446271038,25924650964,541083834]
    | 13 => ![2010515848512,123021217344,22453038276,454456926]
    | 15 => ![3000817829982,119996606691,20328747964,579752225]
    | 16 => ![3580098319992,168799209617,51989239564,361332198]
    | 17 => ![2593744288752,121406823404,21503509476,475310053]
    | 18 => ![2570874940042,122734101564,22284165008,458165592]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122727612245,18939678185,140361184,2766584,103142248,3828346,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 62100784, 62100784, 62100784, 85331174, 62100784, 62100784, 62100784, 85331174, 58100425, 36900977, 76943832, 78748531, 132401847, 160586905],[4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 6492177, 6492177, 6492177, 4673122, 6492177, 6492177, 6492177, 4673122, 6952766, 11063389, 5205544, 5080700, 2941379, 2394806]⟩,
⟨67524,122727612245,18939678185,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 76335259, 78748531, 132298554, 160586905],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 6492177, 6492177, 6492177, 4815388, 6492177, 6492177, 6492177, 4815388, 6952766, 11330475, 5247643, 5080700, 2943647, 2394806]⟩,
⟨67524,122727612245,18939678185,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 76335259, 78748531, 132298554, 160586905],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 6492177, 6492177, 6492177, 4815388, 6492177, 6492177, 6492177, 4815388, 6952766, 11330475, 5247643, 5080700, 2943647, 2394806]⟩,
⟨52162,119846492943,20429665922,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 105312746, 66985804, 66985804, 66985804, 126115264, 66985804, 66985804, 66985804, 126115264, 62670765, 51499358, 80404006, 80404010, 134163075, 161862488],[3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3746912, 6007602, 6007602, 6007602, 3097667, 6007602, 6007602, 6007602, 3097667, 6433658, 7872652, 4966179, 4966178, 2902700, 2373563]⟩,
⟨53724,122980621437,22428596332,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 115616534, 73539689, 73539689, 73539689, 138454368, 73539689, 73539689, 73539689, 138454368, 68802467, 55916054, 82625044, 82625049, 134695929, 162227032],[2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 3391635, 5453779, 5453779, 5453779, 2808459, 5453779, 5453779, 5453779, 2808459, 5842700, 7233796, 4834076, 4834076, 2890998, 2367492]⟩,
⟨51492,119435284037,26153221080,0,0,0,0,[123926172, 123926172, 123926172, 123926172, 123926172, 123926172, 123926172, 123926172, 123926172, 123926172, 123926172, 85751549, 85751549, 85751549, 123926172, 85751549, 85751549, 85751549, 123926172, 80227674, 50715788, 86763508, 86763513, 134068541, 161797814],[3158963, 3158963, 3158963, 3158963, 3158963, 3158963, 3158963, 3158963, 3158963, 3158963, 3158963, 4648119, 4648119, 4648119, 3158963, 4648119, 4648119, 4648119, 3158963, 4978377, 7996120, 4587930, 4587930, 2904776, 2374640]⟩,
⟨54930,122944970133,22407624546,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 115508418, 73470920, 73470920, 73470920, 138324896, 73470920, 73470920, 73470920, 138324896, 68738128, 55869711, 82601739, 82601744, 134690338, 162223207],[2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 3394662, 5459253, 5459253, 5459253, 2811303, 5459253, 5459253, 5459253, 2811303, 5848540, 7239758, 4835463, 4835462, 2891121, 2367556]⟩,
⟨51440,119445491035,25923624632,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 84998798, 84998798, 84998798, 117459936, 84998798, 84998798, 84998798, 117459936, 79523413, 48401243, 85118312, 86508414, 133789301, 161606777],[3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 4692891, 4692891, 4692891, 3340019, 4692891, 4692891, 4692891, 3340019, 5027096, 8387781, 4685783, 4603103, 2910909, 2377822]⟩,
⟨59598,123020437341,22451976288,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 115737234, 73616462, 73616462, 73616462, 138598910, 73616462, 73616462, 73616462, 138598910, 68874295, 55967792, 82651062, 82651066, 134702171, 162231302],[2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 3388255, 5447667, 5447667, 5447667, 2805285, 5447667, 5447667, 5447667, 2805285, 5836180, 7227139, 4832529, 4832529, 2890861, 2367421]⟩,
⟨49350,119995826688,20327737940,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 104787283, 66651575, 66651575, 66651575, 125486006, 66651575, 66651575, 66651575, 125486006, 62358066, 80404006, 80290739, 80290744, 137650288, 162129117],[3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3765183, 6037940, 6037940, 6037940, 3115287, 6037940, 6037940, 6037940, 3115287, 6465762, 4966179, 4974014, 4974014, 2826118, 2369123]⟩,
⟨29424,168798429614,51988315334,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 202924353, 202924353, 202924353, 246801197, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 159476139, 94698049, 115469063, 115469068, 139374799, 165428007],[2230441, 2230441, 2230441, 2230441, 1838276, 1838276, 1838276, 1476934, 1838276, 1838276, 2230441, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 2230441, 1838276, 2413305, 4185324, 3395764, 3395764, 2788246, 2314184]⟩,
⟨50208,121406043401,21502492130,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 110842755, 70503252, 70503252, 70503252, 132737620, 70503252, 70503252, 70503252, 132737620, 65961629, 70359255, 81596030, 81596034, 136438435, 163419140],[2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 3554625, 5695505, 5695505, 5695505, 2934005, 5695505, 5695505, 5695505, 2934005, 6100568, 5706969, 4895280, 4895280, 2852731, 2347639]⟩,
⟨47855,122733321561,22283157203,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 114866753, 73062779, 73062779, 73062779, 137556483, 73062779, 73062779, 73062779, 137556483, 68356279, 69794940, 82463425, 82463429, 136370353, 163372563],[2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 3414704, 5491745, 5491745, 5491745, 2828178, 5491745, 5491745, 5491745, 2828178, 5883201, 5752611, 4843689, 4843689, 2854226, 2348415]⟩,
⟨60285,124094928207,23083923079,0,0,0,0,[142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 118994827, 75688504, 75688504, 75688504, 142499978, 75688504, 75688504, 75688504, 142499978, 70812862, 57364152, 83353254, 83353259, 134870635, 162346554],[2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 3297042, 5292383, 5292383, 5292383, 2719614, 5292383, 5292383, 5292383, 2719614, 5670858, 7047491, 4790764, 4790764, 2887162, 2365501]⟩]
private theorem success : checkAll pk2_29_24_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_24_24_0 lg mn ≤ 108180843263494904 := by decide +kernel
theorem cert : Cert pk2_29_24_24_0 ![5000000000000,1490000000000,0,0] 108180843263494904 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_24_24_0 108180843263494904 ≤ 110572986887914734 := by decide +kernel
end pk2_29_24_24_0_v

namespace pk2_29_24_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![788938958682,0,0,355069674],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,55154149061,0,214288605],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047532337],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11726895097,0,266266713],
![0,0,0,0],
![257634986440,411953990317,59006770341,2001707553],
![4207492229999,0,0,0],
![40471254759909,0,0,0],
![0,1070648220115,71096259031,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2067104695374,124095708210,23085011199,440578224]
  | some i => match i.val with
    | 1 => ![448875096039,122728303355,18940756899,401977024]
    | 3 => ![414177904920,122728303355,18940756899,437366520]
    | 4 => ![414177904920,122728303355,18940756899,437366520]
    | 5 => ![1829428115042,119847284801,20430687479,570499065]
    | 7 => ![2008419219042,122981401440,22429622404,454971114]
    | 9 => ![1794370715042,119393292868,26202507012,512785350]
    | 10 => ![2006541144042,122945750136,22408647859,455431842]
    | 12 => ![1703874014042,119533076945,25924650699,541083834]
    | 13 => ![2010515848512,123021217344,22453038399,454456926]
    | 15 => ![3065395855662,119996606691,20328747699,579752225]
    | 16 => ![3415394065790,196297856863,61442460629,297801468]
    | 17 => ![2593744288752,121406823404,21503509170,475309798]
    | 18 => ![2570874940042,122734101564,22284165099,458165592]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122727523352,18939678480,140361184,2766584,103142248,3828346,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 62100784, 62100784, 62100784, 85331174, 62100784, 62100784, 62100784, 85331174, 58100425, 36900977, 83817478, 86608287, 137460021, 165603660],[4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 6492177, 6492177, 6492177, 4673122, 6492177, 6492177, 6492177, 4673122, 6952766, 11063389, 4763153, 4597162, 2830296, 2311258]⟩,
⟨67524,122727523352,18939678480,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 83307525, 86608287, 137356728, 165603660],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 6492177, 6492177, 6492177, 4815388, 6492177, 6492177, 6492177, 4815388, 6952766, 11330475, 4793484, 4597162, 2832564, 2311258]⟩,
⟨67524,122727523352,18939678480,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 83307525, 86608287, 137356728, 165603660],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 6492177, 6492177, 6492177, 4815388, 6492177, 6492177, 6492177, 4815388, 6952766, 11330475, 4793484, 4597162, 2832564, 2311258]⟩,
⟨52162,119846504798,20429665525,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 105312746, 66985804, 66985804, 66985804, 126115264, 66985804, 66985804, 66985804, 126115264, 62670765, 51499358, 88263765, 88263765, 139221249, 166879243],[3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3746912, 6007602, 6007602, 6007602, 3097667, 6007602, 6007602, 6007602, 3097667, 6433658, 7872652, 4510322, 4510322, 2791618, 2290015]⟩,
⟨53724,122980621437,22428596272,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 115616534, 73539689, 73539689, 73539689, 138454368, 73539689, 73539689, 73539689, 138454368, 68802467, 55916054, 90484804, 90484804, 139754103, 167243787],[2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 3391635, 5453779, 5453779, 5453779, 2808459, 5453779, 5453779, 5453779, 2808459, 5842700, 7233796, 4398136, 4398136, 2779916, 2283944]⟩,
⟨51492,119392512865,26201488028,0,0,0,0,[123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 85909802, 85909802, 85909802, 123698508, 85909802, 85909802, 85909802, 123698508, 80375733, 50634297, 91997321, 94676898, 139116883, 166807843],[3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 4638707, 4638707, 4638707, 3165337, 4638707, 4638707, 4638707, 3165337, 4968134, 8008960, 4321739, 4186392, 2793910, 2291204]⟩,
⟨54930,122944970133,22407624441,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 115508418, 73470920, 73470920, 73470920, 138324896, 73470920, 73470920, 73470920, 138324896, 68738128, 55869711, 90461499, 90461499, 139748512, 167239962],[2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 3394662, 5459253, 5459253, 5459253, 2811303, 5459253, 5459253, 5459253, 2811303, 5848540, 7239758, 4399313, 4399313, 2780039, 2284008]⟩,
⟨51440,119532296942,25923624367,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 84998798, 84998798, 84998798, 117459936, 84998798, 84998798, 84998798, 117459936, 79523413, 48401243, 90667269, 94368169, 138847475, 166623532],[3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 4692891, 4692891, 4692891, 3340019, 4692891, 4692891, 4692891, 3340019, 5027096, 8387781, 4388920, 4201986, 2799826, 2294274]⟩,
⟨59598,123020437341,22451976411,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 115737234, 73616462, 73616462, 73616462, 138598910, 73616462, 73616462, 73616462, 138598910, 68874295, 55967792, 90510822, 90510822, 139760345, 167248057],[2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 3388255, 5447667, 5447667, 5447667, 2805285, 5447667, 5447667, 5447667, 2805285, 5836180, 7227139, 4396822, 4396822, 2779779, 2283873]⟩,
⟨49350,119995826688,20327737675,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 104787283, 66651575, 66651575, 66651575, 125486006, 66651575, 66651575, 66651575, 125486006, 62358066, 81997500, 88150499, 88150499, 142900710, 167145872],[3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3765183, 6037940, 6037940, 6037940, 3115287, 6037940, 6037940, 6037940, 3115287, 6465762, 4871401, 4516043, 4516043, 2710813, 2285575]⟩,
⟨29424,196297076860,61441536399,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 201450634, 201450634, 201450634, 170456466, 201450634, 201450634, 201450634, 170456466, 188473750, 90633889, 115821887, 133832402, 143942650, 170109316],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 1838276, 1856076, 1856076, 1856076, 2230441, 1856076, 1856076, 1856076, 2230441, 2012818, 4390606, 3385885, 2909962, 2687931, 2236222]⟩,
⟨50208,121406043401,21502491824,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 110842755, 70503252, 70503252, 70503252, 132737620, 70503252, 70503252, 70503252, 132737620, 65961629, 70359255, 89455789, 89455789, 141496609, 168435895],[2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 3554625, 5695505, 5695505, 5695505, 2934005, 5695505, 5695505, 5695505, 2934005, 6100568, 5706969, 4450112, 4450112, 2741649, 2264091]⟩,
⟨47855,122733321561,22283157294,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 114866753, 73062779, 73062779, 73062779, 137556483, 73062779, 73062779, 73062779, 137556483, 68356279, 69794940, 90323185, 90323185, 141428527, 168389318],[2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 3414704, 5491745, 5491745, 5491745, 2828178, 5491745, 5491745, 5491745, 2828178, 5883201, 5752611, 4406300, 4406300, 2743144, 2264867]⟩,
⟨60285,124094928207,23083922814,0,0,0,0,[142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 118994827, 75688504, 75688504, 75688504, 142499978, 75688504, 75688504, 75688504, 142499978, 70812862, 57364152, 91213014, 91213014, 139928809, 167363309],[2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 3297042, 5292383, 5292383, 5292383, 2719614, 5292383, 5292383, 5292383, 2719614, 5670858, 7047491, 4361354, 4361354, 2776079, 2281954]⟩]
private theorem success : checkAll pk2_29_24_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_24_8_0 lg mn ≤ 109974958882653436 := by decide +kernel
theorem cert : Cert pk2_29_24_8_0 ![5000000000000,1490000000000,0,0] 109974958882653436 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_24_8_0 109974958882653436 ≤ 112367102507073266 := by decide +kernel
end pk2_29_24_8_0_v

namespace pk2_29_25_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![788938958682,0,0,355069674],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![145939309546,86409607026,317355979,203253638],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1064858989],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7217351313,317386263,229906277],
![0,0,0,0],
![204728986164,385168598749,59559517515,1971795876],
![4190697935408,0,0,0],
![40395015745230,0,0,0],
![0,1068278867379,70453828829,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1941213594042,121705329980,21679085144,471453642]
  | some i => match i.val with
    | 1 => ![448875089306,125137133478,18395697383,401976952]
    | 3 => ![414177904920,125137133478,18395697383,437366520]
    | 4 => ![414177904920,125137133478,18395697383,437366520]
    | 5 => ![1829428115042,119847224912,20430687513,535400740]
    | 7 => ![2008419219042,122981401440,22429622483,454971114]
    | 9 => ![1814756250402,119657260512,25904562564,506410812]
    | 10 => ![2006541144042,122945750136,22408647983,455431842]
    | 12 => ![1703874014042,120107474118,25924650983,541083834]
    | 13 => ![2010515848512,123021217344,22453038216,454456926]
    | 15 => ![2563320584142,119729081330,20328747983,544654135]
    | 16 => ![3342030211042,147203097932,48064996264,361332198]
    | 17 => ![2134816367042,121406823404,21503509185,475309726]
    | 18 => ![2100932459706,122734101564,22284165000,458165592]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125136353475,18394618964,140361184,2766584,103142248,3828346,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 95391791, 95391791, 95391791, 61354200, 61354200, 61354200, 95391791, 61354200, 61354200, 61354200, 95391791, 58375513, 39196622, 84937980, 87322098, 137460021, 165603660],[4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4155996, 4155996, 4155996, 6573946, 6573946, 6573946, 4155996, 6573946, 6573946, 6573946, 4155996, 6917374, 10401654, 4696508, 4557885, 2830296, 2311258]⟩,
⟨67524,125136353475,18394618964,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 84428028, 87322098, 137356728, 165603660],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4271099, 4271099, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 6573946, 6573946, 4271099, 6917374, 10640934, 4726839, 4557885, 2832564, 2311258]⟩,
⟨67524,125136353475,18394618964,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 84428028, 87322098, 137356728, 165603660],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4271099, 4271099, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 6573946, 6573946, 4271099, 6917374, 10640934, 4726839, 4557885, 2832564, 2311258]⟩,
⟨52162,119846444909,20429665559,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 115173298, 128074252, 106948602, 68026299, 68026299, 68026299, 128074252, 68026299, 68026299, 68026299, 130033426, 64617814, 53795003, 89583198, 89583198, 139221249, 166879243],[3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3404045, 3042815, 3690031, 5913154, 5913154, 5913154, 3042815, 5913154, 5913154, 5913154, 2993391, 6233759, 7528493, 4443677, 4443677, 2791618, 2290015]⟩,
⟨53724,122980621437,22428596351,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 140413356, 140413356, 117252389, 74580184, 74580184, 74580184, 140413356, 74580184, 74580184, 74580184, 142372530, 70749516, 58211699, 91804237, 91804237, 139754103, 167243787],[2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2765438, 2765438, 3345830, 5370947, 5370947, 5370947, 2765438, 5370947, 5370947, 5370947, 2722412, 5675901, 6938450, 4331491, 4331491, 2779916, 2283944]⟩,
⟨51492,119656480509,25903543580,0,0,0,0,[125103835, 125103835, 125103835, 125103835, 125103835, 125103835, 125103835, 125103835, 135164452, 135164452, 135164452, 85973430, 85973430, 85973430, 135164452, 85973430, 85973430, 85973430, 135164452, 81408842, 53432969, 93417437, 95665281, 139177571, 166849361],[3125988, 3125988, 3125988, 3125988, 3125988, 3125988, 3125988, 3125988, 2880709, 2880709, 2880709, 4634922, 4634922, 4634922, 2880709, 4634922, 4634922, 4634922, 2880709, 4906413, 7580172, 4250008, 4144434, 2792577, 2290513]⟩,
⟨54930,122944970133,22407624565,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 140283884, 140283884, 117144274, 74511415, 74511415, 74511415, 140283884, 74511415, 74511415, 74511415, 142243058, 70685177, 58165356, 91780932, 91780932, 139748512, 167239962],[2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2768281, 2768281, 3348857, 5376421, 5376421, 5376421, 2768281, 5376421, 5376421, 5376421, 2725256, 5681023, 6944412, 4332668, 4332668, 2780039, 2284008]⟩,
⟨51440,120106694115,25923624651,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 127520553, 127520553, 127520553, 84128303, 84128303, 84128303, 127520553, 84128303, 84128303, 84128303, 127520553, 81470462, 50696888, 91787772, 95687602, 138847475, 166623532],[3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3058319, 3058319, 3058319, 4744666, 4744666, 4744666, 3058319, 4744666, 4744666, 4744666, 3058319, 4902748, 7999098, 4332323, 4143491, 2799826, 2294274]⟩,
⟨59598,123020437341,22451976228,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 140557898, 140557898, 117373090, 74656957, 74656957, 74656957, 140557898, 74656957, 74656957, 74656957, 142517072, 70821344, 58263437, 91830254, 91830254, 139760345, 167248057],[2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2762264, 2762264, 3342451, 5364835, 5364835, 5364835, 2762264, 5364835, 5364835, 5364835, 2719238, 5670182, 6931793, 4330177, 4330177, 2779779, 2283873]⟩,
⟨49350,119728301327,20327737959,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 127444994, 127444994, 106423139, 67692070, 67692070, 67692070, 127444994, 67692070, 67692070, 67692070, 129404168, 64305115, 71904181, 89469932, 89469932, 141406038, 167751494],[3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3060435, 3060435, 3708302, 5943493, 5943493, 5943493, 3060435, 5943493, 5943493, 5943493, 3007211, 6265863, 5583979, 4449398, 4449398, 2743638, 2275489]⟩,
⟨29424,147202317929,48064072034,0,0,0,0,[170456466, 202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 170456466, 170456466, 202924353, 202924353, 158630590, 158630590, 158630590, 240450118, 158630590, 158630590, 158630590, 170456466, 149385632, 91119241, 115864143, 120287985, 143724247, 169959899],[2230441, 1838276, 2230441, 1838276, 2230441, 1838276, 1838276, 2230441, 2230441, 1838276, 1838276, 2427386, 2427386, 2427386, 1529237, 2427386, 2427386, 2427386, 2230441, 2581350, 4366091, 3384702, 3260833, 2692727, 2238711]⟩,
⟨50208,121406043401,21502491839,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 134696608, 134696608, 112478610, 71543747, 71543747, 71543747, 134696608, 71543747, 71543747, 71543747, 136655782, 67908678, 61330612, 90775222, 90775222, 140130385, 167501215],[2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2890983, 2890983, 3497744, 5612673, 5612673, 5612673, 2890983, 5612673, 5612673, 5612673, 2847958, 5923831, 6576666, 4383467, 4383467, 2771652, 2279657]⟩,
⟨47855,122733321561,22283157195,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 139515470, 139515470, 116502609, 74103274, 74103274, 74103274, 139515470, 74103274, 74103274, 74103274, 141474645, 70303328, 60494515, 91642617, 91642617, 140029514, 167432205],[2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2785156, 2785156, 3366824, 5408913, 5408913, 5408913, 2785156, 5408913, 5408913, 5408913, 2742131, 5711421, 6673064, 4339655, 4339655, 2773867, 2280806]⟩,
⟨54277,121704549977,21678028301,0,0,0,0,[133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 135780410, 135780410, 113383641, 72119406, 72119406, 72119406, 135780410, 72119406, 72119406, 72119406, 137739584, 68447254, 56553369, 90970306, 90970306, 139554033, 167106912],[2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 2867182, 2867182, 3466275, 5566846, 5566846, 5566846, 2867182, 5566846, 5566846, 5566846, 2824157, 5874943, 7151802, 4373613, 4373613, 2784309, 2286224]⟩]
private theorem success : checkAll pk2_29_25_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_0_0 lg mn ≤ 108812280441395050 := by decide +kernel
theorem cert : Cert pk2_29_25_0_0 ![5000000000000,1490000000000,0,0] 108812280441395050 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_0_0 108812280441395050 ≤ 111137197533853126 := by decide +kernel
end pk2_29_25_0_0_v

namespace pk2_29_25_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![788938958682,0,0,355069674],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![145939309546,86409607026,317355979,203253638],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1064331312],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7221259029,316631064,229983812],
![0,0,0,0],
![204728986164,335212794797,55470619938,2184758391],
![3027827669338,0,0,0],
![39858794782960,0,0,0],
![0,1142973372747,70028402105,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1941213594042,121705329980,21679085321,471453642]
  | some i => match i.val with
    | 1 => ![448875089306,125116523597,18400356799,401977079]
    | 3 => ![414177904920,125137222371,18395697314,437366520]
    | 4 => ![414177904920,125137222371,18395697314,437366520]
    | 5 => ![1829428115042,119847224912,20430687733,539118953]
    | 7 => ![2008419219042,122981401440,22429622434,454971114]
    | 9 => ![1814756269376,121311224686,25904562821,506410812]
    | 10 => ![2006541144042,122945750136,22408647957,455431842]
    | 12 => ![1703874014042,120107563011,25924650821,541083834]
    | 13 => ![2010515848512,123021217344,22453038521,454456926]
    | 15 => ![2563320584142,119729075456,20328747914,545182253]
    | 16 => ![3342030211042,160236341728,48064996421,361332198]
    | 17 => ![2134816367042,121406823404,21503509333,475309853]
    | 18 => ![2100932459706,122734101564,22284165221,458165592]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125115743594,18399278380,140361184,2766584,103142248,3828346,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 95391791, 95391791, 95391791, 61369477, 61369477, 61369477, 95391791, 61369477, 61369477, 61369477, 95391791, 58387489, 39196622, 80968007, 82783233, 132401847, 160592082],[4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4155996, 4155996, 4155996, 6572185, 6572185, 6572185, 4155996, 6572185, 6572185, 6572185, 4155996, 6915994, 10401654, 4932633, 4824668, 2941379, 2394720]⟩,
⟨67524,125136442368,18394618895,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58373196, 38340451, 80359434, 82778056, 132298554, 160586905],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4271099, 4271099, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 6573946, 6573946, 4271099, 6917672, 10640934, 4969262, 4824976, 2943647, 2394806]⟩,
⟨67524,125136442368,18394618895,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58373196, 38340451, 80359434, 82778056, 132298554, 160586905],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4271099, 4271099, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 6573946, 6573946, 4271099, 6917672, 10640934, 4969262, 4824976, 2943647, 2394806]⟩,
⟨52162,119846444909,20429665779,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 128074252, 128074252, 106948602, 68026299, 68026299, 68026299, 128074252, 68026299, 68026299, 68026299, 130028764, 64615497, 53795003, 85039152, 85039156, 134163075, 161862488],[3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3042815, 3042815, 3690031, 5913154, 5913154, 5913154, 3042815, 5913154, 5913154, 5913154, 2993494, 6233997, 7528493, 4690491, 4690491, 2902700, 2373563]⟩,
⟨53724,122980621437,22428596302,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 140413356, 140413356, 117252389, 74580184, 74580184, 74580184, 140413356, 74580184, 74580184, 74580184, 142367868, 70747199, 58211699, 87260190, 87260195, 134695929, 162227032],[2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2765438, 2765438, 3345830, 5370947, 5370947, 5370947, 2765438, 5370947, 5370947, 5370947, 2722515, 5676085, 6938450, 4561012, 4561012, 2890998, 2367492]⟩,
⟨51492,121310444683,25903543837,0,0,0,0,[125103835, 125103835, 125103835, 125103835, 125103835, 125103835, 125103835, 125103835, 135164452, 135164452, 135164452, 85973430, 85973430, 85973430, 135164452, 85973430, 85973430, 85973430, 135164452, 81406525, 53432969, 91087315, 91121240, 134119397, 161832606],[3125988, 3125988, 3125988, 3125988, 3125988, 3125988, 3125988, 3125988, 2880709, 2880709, 2880709, 4634922, 4634922, 4634922, 2880709, 4634922, 4634922, 4634922, 2880709, 4906551, 7580172, 4367703, 4365990, 2903659, 2374061]⟩,
⟨54930,122944970133,22407624539,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 140283884, 140283884, 117144274, 74511415, 74511415, 74511415, 140283884, 74511415, 74511415, 74511415, 142238396, 70682861, 58165356, 87236885, 87236890, 134690338, 162223207],[2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2768281, 2768281, 3348857, 5376421, 5376421, 5376421, 2768281, 5376421, 5376421, 5376421, 2725358, 5681207, 6944412, 4562190, 4562189, 2891121, 2367556]⟩,
⟨51440,120106783008,25923624489,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 127520553, 127520553, 127520553, 84128303, 84128303, 84128303, 127520553, 84128303, 84128303, 84128303, 127520553, 81468145, 50696888, 88262117, 91143560, 133789301, 161606777],[3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3058319, 3058319, 3058319, 4744666, 4744666, 4744666, 3058319, 4744666, 4744666, 4744666, 3058319, 4902886, 7999098, 4510405, 4364862, 2910909, 2377822]⟩,
⟨59598,123020437341,22451976533,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 140557898, 140557898, 117373090, 74656957, 74656957, 74656957, 140557898, 74656957, 74656957, 74656957, 142512410, 70819027, 58263437, 87286208, 87286213, 134702171, 162231302],[2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2762264, 2762264, 3342451, 5364835, 5364835, 5364835, 2762264, 5364835, 5364835, 5364835, 2719341, 5670367, 6931793, 4559698, 4559698, 2890861, 2367421]⟩,
⟨49350,119728295453,20327737890,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 127444994, 127444994, 106423139, 67692070, 67692070, 67692070, 127444994, 67692070, 67692070, 67692070, 129399506, 64302799, 71904181, 84925885, 84925890, 136347864, 162734739],[3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3060435, 3060435, 3708302, 5943493, 5943493, 5943493, 3060435, 5943493, 5943493, 5943493, 3007313, 6266101, 5583979, 4697228, 4697227, 2854720, 2359037]⟩,
⟨29424,160235561725,48064072191,0,0,0,0,[230389501, 230389501, 170456466, 230389501, 230389501, 230389501, 170456466, 202924353, 170456466, 202924353, 202924353, 158630590, 158630590, 158630590, 202924353, 158630590, 158630590, 158630590, 202924353, 149383315, 91119241, 115743939, 115743944, 138666073, 164943144],[1612090, 1612090, 2230441, 1612090, 1612090, 1612090, 2230441, 1838276, 2230441, 1838276, 1838276, 2427386, 2427386, 2427386, 1838276, 2427386, 2427386, 2427386, 1838276, 2581388, 4366091, 3388067, 3388067, 2803810, 2322258]⟩,
⟨50208,121406043401,21502491987,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 134696608, 134696608, 112478610, 71543747, 71543747, 71543747, 134696608, 71543747, 71543747, 71543747, 136651120, 67906361, 61330612, 86231176, 86231180, 135072211, 162484460],[2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2890983, 2890983, 3497744, 5612673, 5612673, 5612673, 2890983, 5612673, 5612673, 5612673, 2848060, 5924041, 6576666, 4619592, 4619592, 2882735, 2363205]⟩,
⟨47855,122733321561,22283157416,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 139515470, 139515470, 116502609, 74103274, 74103274, 74103274, 129133695, 74103274, 74103274, 74103274, 141469983, 70301011, 60494515, 87098571, 87098576, 134971340, 162415450],[2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2785156, 2785156, 3366824, 5408913, 5408913, 5408913, 3013150, 5408913, 5408913, 5408913, 2742233, 5711605, 6673064, 4569176, 4569176, 2884950, 2364354]⟩,
⟨54277,121704549977,21678028478,0,0,0,0,[133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 135780410, 135780410, 113383641, 72119406, 72119406, 72119406, 135780410, 72119406, 72119406, 72119406, 137734922, 68444938, 56553369, 86426260, 86426265, 134495859, 162090157],[2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 2867182, 2867182, 3466275, 5566846, 5566846, 5566846, 2867182, 5566846, 5566846, 5566846, 2824259, 5875153, 7151802, 4607989, 4607989, 2895392, 2369771]⟩]
private theorem success : checkAll pk2_29_25_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_16_0 lg mn ≤ 106966975028920671 := by decide +kernel
theorem cert : Cert pk2_29_25_16_0 ![5000000000000,1490000000000,0,0] 106966975028920671 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_16_0 106966975028920671 ≤ 109291892121378747 := by decide +kernel
end pk2_29_25_16_0_v

namespace pk2_29_25_1_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![788938958682,0,0,355069674],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![145939309546,86409607026,317355979,203253638],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1074865873],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7217351313,317386263,231591922],
![0,0,0,0],
![204728986164,385168598749,59559517515,1960103347],
![4190697935408,0,0,0],
![40395015745230,0,0,0],
![0,1068278867379,70453828829,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1807611512042,119749677056,20187043883,547510016]
  | some i => match i.val with
    | 1 => ![448875089306,125137133478,18395697383,401976952]
    | 3 => ![414177904920,125137133478,18395697383,437366520]
    | 4 => ![414177904920,125137133478,18395697383,437366520]
    | 5 => ![1829428115042,119847224912,20430687513,529498726]
    | 7 => ![2008419219042,122981401440,22429622483,454971114]
    | 9 => ![1794370715042,119603386064,26202507083,512785350]
    | 10 => ![2006541144042,122945750136,22408647983,455431842]
    | 12 => ![1703874014042,120107474118,25924650983,541083834]
    | 13 => ![2010515848512,123021217344,22453038216,454456926]
    | 15 => ![2334316314513,119729081330,20328747983,534647626]
    | 16 => ![3096117176532,147203097932,44653885976,361332198]
    | 17 => ![1925491988862,121406823404,21503509185,475309726]
    | 18 => ![1876727262342,120480896530,22537175230,487269378]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125136353475,18394618964,140361184,2766584,103142248,3828346,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 95391791, 95391791, 95391791, 61354200, 61354200, 61354200, 95391791, 61354200, 61354200, 61354200, 95391791, 58375513, 39196622, 84937980, 87322098, 137460021, 165603660],[4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4155996, 4155996, 4155996, 6573946, 6573946, 6573946, 4155996, 6573946, 6573946, 6573946, 4155996, 6917374, 10401654, 4696508, 4557885, 2830296, 2311258]⟩,
⟨67524,125136353475,18394618964,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 84428028, 87322098, 137356728, 165603660],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4271099, 4271099, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 6573946, 6573946, 4271099, 6917374, 10640934, 4726839, 4557885, 2832564, 2311258]⟩,
⟨67524,125136353475,18394618964,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 84428028, 87322098, 137356728, 165603660],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4271099, 4271099, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 6573946, 6573946, 4271099, 6917374, 10640934, 4726839, 4557885, 2832564, 2311258]⟩,
⟨52162,119846444909,20429665559,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 128074252, 128074252, 106948602, 68026299, 68026299, 68026299, 128074252, 68026299, 68026299, 68026299, 130033426, 64617814, 53795003, 89583198, 89583198, 139221249, 166879243],[3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3042815, 3042815, 3690031, 5913154, 5913154, 5913154, 3042815, 5913154, 5913154, 5913154, 2993391, 6233759, 7528493, 4443677, 4443677, 2791618, 2290015]⟩,
⟨53724,122980621437,22428596351,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 140413356, 140413356, 117252389, 74580184, 74580184, 74580184, 140413356, 74580184, 74580184, 74580184, 142372530, 70749516, 58211699, 91804237, 91804237, 139754103, 167243787],[2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2765438, 2765438, 3345830, 5370947, 5370947, 5370947, 2765438, 5370947, 5370947, 5370947, 2722412, 5675901, 6938450, 4331491, 4331491, 2779916, 2283944]⟩,
⟨51492,119602606061,26201488099,0,0,0,0,[123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 133759125, 133759125, 133759125, 86950297, 86950297, 86950297, 133759125, 86950297, 86950297, 86950297, 133759125, 82322782, 52929942, 93117824, 95996331, 139116883, 166807843],[3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 2911571, 2911571, 2911571, 4576820, 4576820, 4576820, 2911571, 4576820, 4576820, 4576820, 2911571, 4852054, 7651977, 4265142, 4130439, 2793910, 2291204]⟩,
⟨54930,122944970133,22407624565,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 140283884, 140283884, 117144274, 74511415, 74511415, 74511415, 140283884, 74511415, 74511415, 74511415, 142243058, 70685177, 58165356, 91780932, 91780932, 139748512, 167239962],[2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2768281, 2768281, 3348857, 5376421, 5376421, 5376421, 2768281, 5376421, 5376421, 5376421, 2725256, 5681023, 6944412, 4332668, 4332668, 2780039, 2284008]⟩,
⟨51440,120106694115,25923624651,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 127520553, 127520553, 127520553, 84128303, 84128303, 84128303, 127520553, 84128303, 84128303, 84128303, 127520553, 81470462, 50696888, 91787772, 95687602, 138847475, 166623532],[3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3058319, 3058319, 3058319, 4744666, 4744666, 4744666, 3058319, 4744666, 4744666, 4744666, 3058319, 4902748, 7999098, 4332323, 4143491, 2799826, 2294274]⟩,
⟨59598,123020437341,22451976228,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 140557898, 140557898, 117373090, 74656957, 74656957, 74656957, 140557898, 74656957, 74656957, 74656957, 142517072, 70821344, 58263437, 91830254, 91830254, 139760345, 167248057],[2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2762264, 2762264, 3342451, 5364835, 5364835, 5364835, 2762264, 5364835, 5364835, 5364835, 2719238, 5670182, 6931793, 4330177, 4330177, 2779779, 2283873]⟩,
⟨49350,119728301327,20327737959,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 127444994, 127444994, 106423139, 67692070, 67692070, 67692070, 127444994, 67692070, 67692070, 67692070, 129404168, 64305115, 66253382, 89469932, 89469932, 140724295, 167751494],[3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3060435, 3060435, 3708302, 5943493, 5943493, 5943493, 3060435, 5943493, 5943493, 5943493, 3007211, 6265863, 6074085, 4449398, 4449398, 2758609, 2275489]⟩,
⟨29424,147202317929,44652961746,0,0,0,0,[170456466, 202924353, 170456466, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 146945235, 202924353, 147446621, 147446621, 147446621, 223497609, 147446621, 147446621, 147446621, 202924353, 138922104, 85051209, 112249900, 116497863, 142992167, 169459057],[2230441, 1838276, 2230441, 2230441, 1838276, 1838276, 1838276, 1838276, 1838276, 2621991, 1838276, 2613641, 2613641, 2613641, 1668847, 2613641, 2613641, 2613641, 1838276, 2798187, 4689774, 3505697, 3366957, 2708805, 2247052]⟩,
⟨50208,121406043401,21502491839,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 134696608, 134696608, 112478610, 71543747, 71543747, 71543747, 134696608, 71543747, 71543747, 71543747, 136655782, 67908678, 56165429, 90775222, 90775222, 139507230, 167074892],[2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2890983, 2890983, 3497744, 5612673, 5612673, 5612673, 2890983, 5612673, 5612673, 5612673, 2847958, 5923831, 7201712, 4383467, 4383467, 2785337, 2286757]⟩,
⟨47855,120480116527,22536167425,0,0,0,0,[129375925, 129375925, 129375925, 129375925, 129375925, 129375925, 129375925, 129375925, 139436542, 139436542, 117806785, 74932816, 74932816, 74932816, 139436542, 74932816, 74932816, 74932816, 139436542, 71079433, 54962134, 91923740, 91923740, 139362058, 166975575],[3007831, 3007831, 3007831, 3007831, 3007831, 3007831, 3007831, 3007831, 2786890, 2786890, 3330307, 5344660, 5344660, 5344660, 2786890, 5344660, 5344660, 5344660, 2786890, 5649636, 7361889, 4325455, 4325455, 2788525, 2288411]⟩,
⟨47901,119748897053,20186020514,0,0,0,0,[124611290, 124611290, 124611290, 124611290, 124611290, 124611290, 124611290, 124611290, 126570278, 126570278, 105692706, 67227467, 67227467, 67227467, 126570278, 67227467, 67227467, 67227467, 128529452, 63870440, 53256666, 89312483, 89312483, 139156301, 166834810],[3139779, 3139779, 3139779, 3139779, 3139779, 3139779, 3139779, 3139779, 3084927, 3084927, 3733700, 5985666, 5985666, 5985666, 3084927, 5985666, 5985666, 5985666, 3030069, 6310490, 7605339, 4457351, 4457351, 2793044, 2290755]⟩]
private theorem success : checkAll pk2_29_25_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_1_0 lg mn ≤ 107299015635077111 := by decide +kernel
theorem cert : Cert pk2_29_25_1_0 ![5000000000000,1490000000000,0,0] 107299015635077111 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_1_0 107299015635077111 ≤ 109577921492610631 := by decide +kernel
end pk2_29_25_1_0_v

namespace pk2_29_25_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![788938958682,0,0,355069674],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,55154149061,0,214288605],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047532337],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11726895097,0,266266713],
![0,0,0,0],
![257634986440,362229059544,51932975438,2402358498],
![2891426652988,0,0,0],
![40088229108580,0,0,0],
![0,1145115760020,73654974434,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1941213594042,121705329980,21679085464,471453642]
  | some i => match i.val with
    | 1 => ![448875096552,122728392248,18940756604,401976846]
    | 3 => ![414177915530,122728392248,18940756604,437367079]
    | 4 => ![414177915530,122728392248,18940756604,437367079]
    | 5 => ![1829428115042,119847272946,20430687876,570499065]
    | 7 => ![2008419219042,122981401440,22429622464,454971114]
    | 9 => ![1794370715042,119393292868,26102108076,512785350]
    | 10 => ![2006541144042,122945750136,22408647964,455431842]
    | 12 => ![1703874014042,119446271038,25924650964,541083834]
    | 13 => ![2010515848512,123021217344,22453038276,454456926]
    | 15 => ![2563320584142,119996606691,20328747964,579752225]
    | 16 => ![3255287205042,161298130745,49163545234,361332198]
    | 17 => ![2134816367042,121406823404,21503509476,475310053]
    | 18 => ![1995394462042,122734101564,22284165008,458165592]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122727612245,18939678185,140361184,2766584,103142248,3828346,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 62100784, 62100784, 62100784, 85331174, 62100784, 62100784, 62100784, 85331174, 58100425, 36900977, 76943832, 78748531, 132401847, 160586905],[4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 6492177, 6492177, 6492177, 4673122, 6492177, 6492177, 6492177, 4673122, 6952766, 11063389, 5205544, 5080700, 2941379, 2394806]⟩,
⟨67524,122727612245,18939678185,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 76335259, 78748531, 132298554, 160586905],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 6492177, 6492177, 6492177, 4815388, 6492177, 6492177, 6492177, 4815388, 6952766, 11330475, 5247643, 5080700, 2943647, 2394806]⟩,
⟨67524,122727612245,18939678185,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 76335259, 78748531, 132298554, 160586905],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 6492177, 6492177, 6492177, 4815388, 6492177, 6492177, 6492177, 4815388, 6952766, 11330475, 5247643, 5080700, 2943647, 2394806]⟩,
⟨52162,119846492943,20429665922,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 105312746, 66985804, 66985804, 66985804, 126115264, 66985804, 66985804, 66985804, 126115264, 62670765, 51499358, 80404006, 80404010, 134163075, 161862488],[3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3746912, 6007602, 6007602, 6007602, 3097667, 6007602, 6007602, 6007602, 3097667, 6433658, 7872652, 4966179, 4966178, 2902700, 2373563]⟩,
⟨53724,122980621437,22428596332,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 115616534, 73539689, 73539689, 73539689, 138454368, 73539689, 73539689, 73539689, 138454368, 68802467, 55916054, 82625044, 82625049, 134695929, 162227032],[2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 3391635, 5453779, 5453779, 5453779, 2808459, 5453779, 5453779, 5453779, 2808459, 5842700, 7233796, 4834076, 4834076, 2890998, 2367492]⟩,
⟨51492,119392512865,26101089092,0,0,0,0,[123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 85580625, 85580625, 85580625, 123698508, 85580625, 85580625, 85580625, 123698508, 80067760, 50634297, 86705584, 86705588, 134058709, 161791088],[3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 4658285, 4658285, 4658285, 3165337, 4658285, 4658285, 4658285, 3165337, 4989439, 8008960, 4591375, 4591375, 2904992, 2374752]⟩,
⟨54930,122944970133,22407624546,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 115508418, 73470920, 73470920, 73470920, 138324896, 73470920, 73470920, 73470920, 138324896, 68738128, 55869711, 82601739, 82601744, 134690338, 162223207],[2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 3394662, 5459253, 5459253, 5459253, 2811303, 5459253, 5459253, 5459253, 2811303, 5848540, 7239758, 4835463, 4835462, 2891121, 2367556]⟩,
⟨51440,119445491035,25923624632,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 84998798, 84998798, 84998798, 117459936, 84998798, 84998798, 84998798, 117459936, 79523413, 48401243, 85118312, 86508414, 133789301, 161606777],[3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 4692891, 4692891, 4692891, 3340019, 4692891, 4692891, 4692891, 3340019, 5027096, 8387781, 4685783, 4603103, 2910909, 2377822]⟩,
⟨59598,123020437341,22451976288,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 115737234, 73616462, 73616462, 73616462, 138598910, 73616462, 73616462, 73616462, 138598910, 68874295, 55967792, 82651062, 82651066, 134702171, 162231302],[2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 3388255, 5447667, 5447667, 5447667, 2805285, 5447667, 5447667, 5447667, 2805285, 5836180, 7227139, 4832529, 4832529, 2890861, 2367421]⟩,
⟨49350,119995826688,20327737940,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 104787283, 66651575, 66651575, 66651575, 125486006, 66651575, 66651575, 66651575, 125486006, 62358066, 69608536, 80290739, 80290744, 136347864, 162129117],[3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3765183, 6037940, 6037940, 6037940, 3115287, 6037940, 6037940, 6037940, 3115287, 6465762, 5769531, 4974014, 4974014, 2854720, 2369123]⟩,
⟨29424,161297350742,49162621004,0,0,0,0,[202924353, 170456466, 202924353, 224409691, 202924353, 224409691, 170456466, 224409691, 202924353, 202924353, 202924353, 161191895, 161191895, 161191895, 202924353, 161191895, 129133695, 161191895, 202924353, 150808365, 86683165, 112329403, 112329407, 138407840, 164766478],[1838276, 2230441, 1838276, 1661336, 1838276, 1661336, 2230441, 1661336, 1838276, 1838276, 1838276, 2384731, 2384731, 2384731, 1838276, 2384731, 3013150, 2384731, 1838276, 2557656, 4592709, 3502932, 3502932, 2809481, 2325201]⟩,
⟨50208,121406043401,21502492130,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 110842755, 70503252, 70503252, 70503252, 132737620, 70503252, 70503252, 70503252, 132737620, 65961629, 59034967, 81596030, 81596034, 135072211, 162484460],[2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 3554625, 5695505, 5695505, 5695505, 2934005, 5695505, 5695505, 5695505, 2934005, 6100568, 6841342, 4895280, 4895280, 2882735, 2363205]⟩,
⟨47855,122733321561,22283157203,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 114866753, 73062779, 73062779, 73062779, 137556483, 73062779, 73062779, 73062779, 137556483, 68356279, 55594663, 82463425, 82463429, 134657154, 162200505],[2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 3414704, 5491745, 5491745, 5491745, 2828178, 5491745, 5491745, 5491745, 2828178, 5883201, 7275144, 4843689, 4843689, 2891850, 2367934]⟩,
⟨54277,121704549977,21678028621,0,0,0,0,[133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 111747785, 71078911, 71078911, 71078911, 133821422, 71078911, 71078911, 71078911, 133821422, 66500205, 54257724, 81791114, 81791119, 134495859, 162090157],[2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 3523156, 5649678, 5649678, 5649678, 2910203, 5649678, 5649678, 5649678, 2910203, 6051681, 7462441, 4883677, 4883676, 2895392, 2369771]⟩]
private theorem success : checkAll pk2_29_25_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_24_0 lg mn ≤ 105918258260940482 := by decide +kernel
theorem cert : Cert pk2_29_25_24_0 ![5000000000000,1490000000000,0,0] 105918258260940482 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_24_0 105918258260940482 ≤ 108243175353398558 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![788938958682,0,0,355069674],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,55154149061,0,214288605],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047532337],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11726895097,0,267952357],
![0,0,0,0],
![257634986440,362229059544,51932975438,2400672854],
![2891426652988,0,0,0],
![40088229108580,0,0,0],
![0,1145115760020,73654974434,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1807611512042,120204261257,20187043864,592614983]
  | some i => match i.val with
    | 1 => ![448875096552,122728392248,18940756604,401976846]
    | 3 => ![414177915530,122728392248,18940756604,437367079]
    | 4 => ![414177915530,122728392248,18940756604,437367079]
    | 5 => ![1829428115042,119847272946,20430687876,570499065]
    | 7 => ![2008419219042,122981401440,22429622464,454971114]
    | 9 => ![1794370715042,119393292868,26202507064,512785350]
    | 10 => ![2006541144042,122945750136,22408647964,455431842]
    | 12 => ![1703874014042,119446271038,25924650964,541083834]
    | 13 => ![2010515848512,123021217344,22453038276,454456926]
    | 15 => ![2334316314513,119996606691,20328747964,579752155]
    | 16 => ![3025921465042,151686704025,45542871684,361332198]
    | 17 => ![1925491988862,121406823404,21503509476,475310053]
    | 18 => ![1874439170392,120437454288,22542053676,487830546]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122727612245,18939678185,140361184,2766584,103142248,3828346,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 62100784, 62100784, 62100784, 85331174, 62100784, 62100784, 62100784, 85331174, 58100425, 36900977, 76943832, 78748531, 132401847, 160586905],[4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 6492177, 6492177, 6492177, 4673122, 6492177, 6492177, 6492177, 4673122, 6952766, 11063389, 5205544, 5080700, 2941379, 2394806]⟩,
⟨67524,122727612245,18939678185,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 76335259, 78748531, 132298554, 160586905],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 6492177, 6492177, 6492177, 4815388, 6492177, 6492177, 6492177, 4815388, 6952766, 11330475, 5247643, 5080700, 2943647, 2394806]⟩,
⟨67524,122727612245,18939678185,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 76335259, 78748531, 132298554, 160586905],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 6492177, 6492177, 6492177, 4815388, 6492177, 6492177, 6492177, 4815388, 6952766, 11330475, 5247643, 5080700, 2943647, 2394806]⟩,
⟨52162,119846492943,20429665922,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 105312746, 66985804, 66985804, 66985804, 126115264, 66985804, 66985804, 66985804, 126115264, 62670765, 51499358, 80404006, 80404010, 134163075, 161862488],[3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3746912, 6007602, 6007602, 6007602, 3097667, 6007602, 6007602, 6007602, 3097667, 6433658, 7872652, 4966179, 4966178, 2902700, 2373563]⟩,
⟨53724,122980621437,22428596332,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 115616534, 73539689, 73539689, 73539689, 138454368, 73539689, 73539689, 73539689, 138454368, 68802467, 55916054, 82625044, 82625049, 134695929, 162227032],[2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 3391635, 5453779, 5453779, 5453779, 2808459, 5453779, 5453779, 5453779, 2808459, 5842700, 7233796, 4834076, 4834076, 2890998, 2367492]⟩,
⟨51492,119392512865,26201488080,0,0,0,0,[123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 85909802, 85909802, 85909802, 123698508, 85909802, 85909802, 85909802, 123698508, 80375733, 50634297, 86705584, 86817143, 134058709, 161791088],[3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 4638707, 4638707, 4638707, 3165337, 4638707, 4638707, 4638707, 3165337, 4968134, 8008960, 4591375, 4584740, 2904992, 2374752]⟩,
⟨54930,122944970133,22407624546,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 115508418, 73470920, 73470920, 73470920, 138324896, 73470920, 73470920, 73470920, 138324896, 68738128, 55869711, 82601739, 82601744, 134690338, 162223207],[2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 3394662, 5459253, 5459253, 5459253, 2811303, 5459253, 5459253, 5459253, 2811303, 5848540, 7239758, 4835463, 4835462, 2891121, 2367556]⟩,
⟨51440,119445491035,25923624632,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 84998798, 84998798, 84998798, 117459936, 84998798, 84998798, 84998798, 117459936, 79523413, 48401243, 85118312, 86508414, 133789301, 161606777],[3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 4692891, 4692891, 4692891, 3340019, 4692891, 4692891, 4692891, 3340019, 5027096, 8387781, 4685783, 4603103, 2910909, 2377822]⟩,
⟨59598,123020437341,22451976288,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 115737234, 73616462, 73616462, 73616462, 138598910, 73616462, 73616462, 73616462, 138598910, 68874295, 55967792, 82651062, 82651066, 134702171, 162231302],[2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 3388255, 5447667, 5447667, 5447667, 2805285, 5447667, 5447667, 5447667, 2805285, 5836180, 7227139, 4832529, 4832529, 2890861, 2367421]⟩,
⟨49350,119995826688,20327737940,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 104787283, 66651575, 66651575, 66651575, 125486006, 66651575, 66651575, 66651575, 125486006, 62358066, 63957737, 80290739, 80290744, 135666121, 162129117],[3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3765183, 6037940, 6037940, 6037940, 3115287, 6037940, 6037940, 6037940, 3115287, 6465762, 6301528, 4974014, 4974014, 2869692, 2369123]⟩,
⟨29424,151685924022,45541947454,0,0,0,0,[202924353, 170456466, 208597913, 208597913, 202924353, 208597913, 170456466, 208597913, 202924353, 202924353, 202924353, 149320834, 149320834, 149320834, 202924353, 149320834, 146945235, 149320834, 202924353, 139702005, 81023449, 108306432, 108306437, 137725021, 164299338],[1838276, 2230441, 1791552, 1791552, 1838276, 1791552, 2230441, 1791552, 1838276, 1838276, 1838276, 2582429, 2582429, 2582429, 1838276, 2582429, 2621991, 2582429, 1838276, 2781060, 4929336, 3642817, 3642817, 2824476, 2332980]⟩,
⟨50208,121406043401,21502492130,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 110842755, 70503252, 70503252, 70503252, 132737620, 70503252, 70503252, 70503252, 132737620, 65961629, 53869784, 81596030, 81596034, 134449056, 162058137],[2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 3554625, 5695505, 5695505, 5695505, 2934005, 5695505, 5695505, 5695505, 2934005, 6100568, 7517818, 4895280, 4895280, 2896420, 2370305]⟩,
⟨47855,120436674285,22541045871,0,0,0,0,[129218196, 129218196, 129218196, 129218196, 129218196, 129218196, 129218196, 129218196, 129218196, 129218196, 116196076, 73908315, 73908315, 73908315, 129218196, 73908315, 73908315, 73908315, 129218196, 69147348, 52610031, 82749968, 82749972, 134297072, 161954160],[3011295, 3011295, 3011295, 3011295, 3011295, 3011295, 3011295, 3011295, 3011295, 3011295, 3375407, 5424433, 5424433, 5424433, 3011295, 5424433, 5424433, 5424433, 3011295, 5811394, 7697644, 4826646, 4826646, 2899758, 2372036]⟩,
⟨47901,120203481254,20186020495,0,0,0,0,[124611290, 124611290, 124611290, 124611290, 124611290, 124611290, 124611290, 124611290, 124611290, 124611290, 104056850, 66186972, 66186972, 66186972, 124611290, 66186972, 66186972, 66186972, 124611290, 61923391, 50961021, 80133290, 80133295, 134098127, 161818055],[3139779, 3139779, 3139779, 3139779, 3139779, 3139779, 3139779, 3139779, 3139779, 3139779, 3790582, 6080113, 6080113, 6080113, 3139779, 6080113, 6080113, 6080113, 3139779, 6510389, 7957478, 4984906, 4984906, 2904127, 2374303]⟩]
private theorem success : checkAll pk2_29_25_25_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_25_0 lg mn ≤ 104407382746317814 := by decide +kernel
theorem cert : Cert pk2_29_25_25_0 ![5000000000000,1490000000000,0,0] 104407382746317814 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_25_0 104407382746317814 ≤ 106686288603851334 := by decide +kernel
end pk2_29_25_25_0_v

namespace pk2_29_25_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![788938958682,0,0,355069674],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,55154149061,0,214288605],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047532337],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11726895097,0,266266713],
![0,0,0,0],
![257634986440,411953990317,59006770341,2001707553],
![4207492230000,0,0,0],
![40471254759908,0,0,0],
![0,1070648220115,71096259031,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1941213594042,121705329980,21679085199,471453642]
  | some i => match i.val with
    | 1 => ![448875096038,122728303355,18940756899,401977024]
    | 3 => ![414177904920,122728303355,18940756899,437366520]
    | 4 => ![414177904920,122728303355,18940756899,437366520]
    | 5 => ![1829428115042,119847284801,20430687479,570499065]
    | 7 => ![2008419219042,122981401440,22429622404,454971114]
    | 9 => ![1794370715042,119393292868,26202507012,512785350]
    | 10 => ![2006541144042,122945750136,22408647859,455431842]
    | 12 => ![1703874014042,119533076945,25924650699,541083834]
    | 13 => ![2010515848512,123021217344,22453038399,454456926]
    | 15 => ![2563320584142,119996606691,20328747699,579752225]
    | 16 => ![3354729616624,160651779678,47904164669,361332198]
    | 17 => ![2134816367042,121406823404,21503509170,475309798]
    | 18 => ![1995394462042,122734101564,22284165099,458165592]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122727523352,18939678480,140361184,2766584,103142248,3828346,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 62100784, 62100784, 62100784, 85331174, 62100784, 62100784, 62100784, 85331174, 58100425, 36900977, 83817478, 86608287, 137460021, 165603660],[4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 6492177, 6492177, 6492177, 4673122, 6492177, 6492177, 6492177, 4673122, 6952766, 11063389, 4763153, 4597162, 2830296, 2311258]⟩,
⟨67524,122727523352,18939678480,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 83307525, 86608287, 137356728, 165603660],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 6492177, 6492177, 6492177, 4815388, 6492177, 6492177, 6492177, 4815388, 6952766, 11330475, 4793484, 4597162, 2832564, 2311258]⟩,
⟨67524,122727523352,18939678480,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 83307525, 86608287, 137356728, 165603660],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 6492177, 6492177, 6492177, 4815388, 6492177, 6492177, 6492177, 4815388, 6952766, 11330475, 4793484, 4597162, 2832564, 2311258]⟩,
⟨52162,119846504798,20429665525,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 105312746, 66985804, 66985804, 66985804, 126115264, 66985804, 66985804, 66985804, 126115264, 62670765, 51499358, 88263765, 88263765, 139221249, 166879243],[3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3746912, 6007602, 6007602, 6007602, 3097667, 6007602, 6007602, 6007602, 3097667, 6433658, 7872652, 4510322, 4510322, 2791618, 2290015]⟩,
⟨53724,122980621437,22428596272,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 115616534, 73539689, 73539689, 73539689, 138454368, 73539689, 73539689, 73539689, 138454368, 68802467, 55916054, 90484804, 90484804, 139754103, 167243787],[2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 3391635, 5453779, 5453779, 5453779, 2808459, 5453779, 5453779, 5453779, 2808459, 5842700, 7233796, 4398136, 4398136, 2779916, 2283944]⟩,
⟨51492,119392512865,26201488028,0,0,0,0,[123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 85909802, 85909802, 85909802, 123698508, 85909802, 85909802, 85909802, 123698508, 80375733, 50634297, 91997321, 94676898, 139116883, 166807843],[3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 4638707, 4638707, 4638707, 3165337, 4638707, 4638707, 4638707, 3165337, 4968134, 8008960, 4321739, 4186392, 2793910, 2291204]⟩,
⟨54930,122944970133,22407624441,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 115508418, 73470920, 73470920, 73470920, 138324896, 73470920, 73470920, 73470920, 138324896, 68738128, 55869711, 90461499, 90461499, 139748512, 167239962],[2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 3394662, 5459253, 5459253, 5459253, 2811303, 5459253, 5459253, 5459253, 2811303, 5848540, 7239758, 4399313, 4399313, 2780039, 2284008]⟩,
⟨51440,119532296942,25923624367,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 84998798, 84998798, 84998798, 117459936, 84998798, 84998798, 84998798, 117459936, 79523413, 48401243, 90667269, 94368169, 138847475, 166623532],[3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 4692891, 4692891, 4692891, 3340019, 4692891, 4692891, 4692891, 3340019, 5027096, 8387781, 4388920, 4201986, 2799826, 2294274]⟩,
⟨59598,123020437341,22451976411,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 115737234, 73616462, 73616462, 73616462, 138598910, 73616462, 73616462, 73616462, 138598910, 68874295, 55967792, 90510822, 90510822, 139760345, 167248057],[2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 3388255, 5447667, 5447667, 5447667, 2805285, 5447667, 5447667, 5447667, 2805285, 5836180, 7227139, 4396822, 4396822, 2779779, 2283873]⟩,
⟨49350,119995826688,20327737675,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 104787283, 66651575, 66651575, 66651575, 125486006, 66651575, 66651575, 66651575, 125486006, 62358066, 69608536, 88150499, 88150499, 141406038, 167145872],[3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3765183, 6037940, 6037940, 6037940, 3115287, 6037940, 6037940, 6037940, 3115287, 6465762, 5769531, 4516043, 4516043, 2743638, 2285575]⟩,
⟨29424,160650999675,47903240439,0,0,0,0,[170456466, 202924353, 231264966, 231264966, 231264966, 170456466, 231264966, 231264966, 231264966, 170456466, 202924353, 157062778, 157062778, 157062778, 202924353, 157062778, 157062778, 157062778, 202924353, 146945235, 89136963, 114930287, 118789851, 143762053, 169985763],[2230441, 1838276, 1604880, 1604880, 1604880, 2230441, 1604880, 1604880, 1604880, 2230441, 1838276, 2453496, 2453496, 2453496, 1838276, 2453496, 2453496, 2453496, 1838276, 2621991, 4466216, 3412495, 3302781, 2691897, 2238280]⟩,
⟨50208,121406043401,21502491824,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 110842755, 70503252, 70503252, 70503252, 132737620, 70503252, 70503252, 70503252, 132737620, 65961629, 59034967, 89455789, 89455789, 140130385, 167501215],[2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 3554625, 5695505, 5695505, 5695505, 2934005, 5695505, 5695505, 5695505, 2934005, 6100568, 6841342, 4450112, 4450112, 2771652, 2279657]⟩,
⟨47855,122733321561,22283157294,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 114866753, 73062779, 73062779, 73062779, 137556483, 73062779, 73062779, 73062779, 137556483, 68356279, 55594663, 90323185, 90323185, 139715328, 167217260],[2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 3414704, 5491745, 5491745, 5491745, 2828178, 5491745, 5491745, 5491745, 2828178, 5883201, 7275144, 4406300, 4406300, 2780767, 2284386]⟩,
⟨54277,121704549977,21678028356,0,0,0,0,[133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 111747785, 71078911, 71078911, 71078911, 133821422, 71078911, 71078911, 71078911, 133821422, 66500205, 54257724, 89650874, 89650874, 139554033, 167106912],[2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 3523156, 5649678, 5649678, 5649678, 2910203, 5649678, 5649678, 5649678, 2910203, 6051681, 7462441, 4440258, 4440258, 2784309, 2286224]⟩]
private theorem success : checkAll pk2_29_25_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_25_8_0 lg mn ≤ 107712373841534923 := by decide +kernel
theorem cert : Cert pk2_29_25_8_0 ![5000000000000,1490000000000,0,0] 107712373841534923 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_25_8_0 107712373841534923 ≤ 110037290933992999 := by decide +kernel
end pk2_29_25_8_0_v

namespace pk2_29_28_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227845433640,0,0,516535113],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![180506381612,83534017352,0,259090201],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1339256017],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12909673152,0,303154738],
![0,0,0,0],
![638222129870,406353814211,60717261915,1622544993],
![4080029354470,0,0,0],
![40598717635438,0,0,0],
![0,1069519035336,71048382093,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1151785920000,102844678922,22322405144,518083884]
  | some i => match i.val with
    | 1 => ![448875101488,130076010406,17278141966,401976795]
    | 3 => ![414177907548,120138184328,19526828625,437366799]
    | 4 => ![414177907548,130076010408,17278141892,437366799]
    | 5 => ![1000409411010,98385242534,17553644492,608417157]
    | 7 => ![1080879674700,100361252442,18627934828,552504657]
    | 9 => ![982779510570,97573249946,18639871970,622287057]
    | 10 => ![1081006480536,100364851066,18630121018,552428370]
    | 12 => ![948615112200,96815361529,18042786344,649165557]
    | 13 => ![1112524087000,101463003874,20130705225,537029946]
    | 15 => ![2230774512630,98385242534,17553644492,594170184]
    | 16 => ![2456376848000,137816860676,47437162884,297801468]
    | 17 => ![1885606161210,99041368858,17827551712,580335357]
    | 18 => ![1761096298000,105029025424,21020856989,488131056]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130075230403,17277063547,140361184,2766584,103142248,3828346,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 91194348, 91194348, 89062538, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 81944126, 86661483, 137460021, 165603660],[5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 4362297, 4362297, 4469975, 8020364, 8020364, 8020364, 4362297, 8020364, 8020364, 8020364, 4362297, 8395890, 11063389, 4874576, 4593998, 2830296, 2311258]⟩,
⟨67524,120137404325,19525750206,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 81434173, 89160024, 137356728, 165603660],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 4548740, 4548740, 4548740, 8368022, 8368022, 8368022, 4548740, 8368022, 8368022, 8368022, 4548740, 8758900, 11330475, 4904907, 4465051, 2832564, 2311258]⟩,
⟨67524,130075230405,17277063473,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 81434173, 86661483, 137356728, 165603660],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 4548740, 4548740, 4548740, 8368022, 8368022, 8368022, 4548740, 8368022, 8368022, 8368022, 4548740, 8758900, 11330475, 4904907, 4593998, 2832564, 2311258]⟩,
⟨52162,98384462531,17552622538,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 108355769, 108355769, 90482652, 57552875, 57552875, 57552875, 108355769, 57552875, 57552875, 57552875, 108355769, 53845479, 44888167, 86701458, 86967597, 138423639, 165909774],[3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3641102, 3641102, 4398245, 7023211, 7023211, 7023211, 3641102, 7023211, 7023211, 7023211, 3641102, 7521288, 9060620, 4591621, 4575791, 2809134, 2306160]⟩,
⟨53724,100360472439,18626908696,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 96020232, 61075139, 61075139, 61075139, 114987192, 61075139, 61075139, 61075139, 114987192, 57140849, 46873812, 87884148, 88161253, 138663198, 166497461],[3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 4129429, 6606120, 6606120, 6606120, 3410517, 6606120, 6606120, 6606120, 3410517, 7076220, 8668624, 4529496, 4515499, 2803873, 2296373]⟩,
⟨51492,97572469943,18638852986,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 115060878, 115060878, 96081764, 61114277, 61114277, 61114277, 115060878, 61114277, 61114277, 61114277, 115060878, 57177466, 44453140, 86442347, 88174516, 138371155, 166297664],[3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3407954, 3407954, 4126828, 6601608, 6601608, 6601608, 3407954, 6601608, 6601608, 6601608, 3407954, 7071509, 9150424, 4607032, 4514830, 2810287, 2299701]⟩,
⟨54930,100364071063,18629097600,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 96031502, 61082307, 61082307, 61082307, 115000688, 61082307, 61082307, 61082307, 115000688, 57147555, 46876942, 87886012, 88163682, 138663575, 166497719],[3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 4128952, 6605294, 6605294, 6605294, 3410047, 6605294, 6605294, 6605294, 3410047, 7075357, 8668031, 4529402, 4515377, 2803865, 2296369]⟩,
⟨51440,96814581526,18041760012,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 111375164, 111375164, 93004003, 59156619, 59156619, 59156619, 111375164, 59156619, 59156619, 59156619, 111375164, 55345915, 43610116, 85940224, 87511088, 138269448, 166228083],[3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3536112, 3536112, 4270891, 6827317, 6827317, 6827317, 3536112, 6827317, 6827317, 6827317, 3536112, 7307147, 9330168, 4636897, 4548340, 2812520, 2300859]⟩,
⟨59598,101462223871,20129643237,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 124263552, 124263552, 103766471, 66002255, 66002255, 66002255, 124263552, 66002255, 66002255, 66002255, 124263552, 61750574, 47654654, 88349233, 89830998, 138757403, 166561910],[3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3149516, 3149516, 3801957, 6096881, 6096881, 6096881, 3149516, 6096881, 6096881, 6096881, 3149516, 6528246, 8520722, 4506005, 4431160, 2801804, 2295300]⟩,
⟨49350,98384462531,17552634468,0,0,0,0,[107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 108355769, 108355769, 90482652, 57552875, 57552875, 57552875, 108355769, 57552875, 57552875, 57552875, 108355769, 53845479, 75248062, 86967597, 86967597, 142086421, 165909774],[3667712, 3667712, 3667712, 3667712, 3667712, 3667712, 3667712, 3667712, 3641102, 3641102, 4398245, 7023211, 7023211, 7023211, 3641102, 7023211, 7023211, 7023211, 3641102, 7521288, 5322852, 4575791, 4575791, 2728696, 2306160]⟩,
⟨29424,137816080673,47436238654,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 155531625, 155531625, 155531625, 202924353, 155531625, 155531625, 155531625, 170456466, 145512714, 80814916, 108100156, 120171506, 142758036, 169298881],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 1838276, 1838276, 2478996, 2478996, 2478996, 1838276, 2478996, 2478996, 2478996, 2230441, 2653451, 4941739, 3649990, 3264094, 2713946, 2249719]⟩,
⟨50208,99040588855,17826534366,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 91894547, 58450932, 58450932, 58450932, 110046556, 58450932, 58450932, 58450932, 110046556, 53372965, 66730851, 87271938, 87271938, 141058859, 166214115],[3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 4326930, 6908679, 6908679, 6908679, 3582310, 6908679, 6908679, 6908679, 3582310, 7588737, 6030744, 4560419, 4560419, 2751262, 2301092]⟩,
⟨47855,105028245421,21019849184,0,0,0,0,[129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 129758317, 129758317, 108354883, 68920786, 68920786, 68920786, 129758317, 68920786, 68920786, 68920786, 129758317, 64481101, 63658505, 90820055, 90820055, 140688194, 167882831],[3013150, 3013150, 3013150, 3013150, 3013150, 3013150, 3013150, 3013150, 2999433, 2999433, 3641132, 5831959, 5831959, 5831959, 2999433, 5831959, 5831959, 5831959, 2999433, 6247795, 6332249, 4381203, 4381203, 2759402, 2273302]⟩,
⟨60285,102843898919,22321316759,0,0,0,0,[122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 137792565, 137792565, 115063894, 73188157, 73188157, 73188157, 137792565, 73188157, 73188157, 73188157, 137792565, 68473580, 48623460, 88926274, 92266220, 138874285, 166641873],[3198044, 3198044, 3198044, 3198044, 3198044, 3198044, 3198044, 3198044, 2822993, 2822993, 3407849, 5481764, 5481764, 5481764, 2822993, 5481764, 5481764, 5481764, 2822993, 5872553, 8349310, 4476858, 4308156, 2799237, 2293968]⟩]
private theorem success : checkAll pk2_29_28_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_28_12_0 lg mn ≤ 99766812084606190 := by decide +kernel
theorem cert : Cert pk2_29_28_12_0 ![5000000000000,1490000000000,0,0] 99766812084606190 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_28_12_0 99766812084606190 ≤ 102158955709026020 := by decide +kernel
end pk2_29_28_12_0_v

namespace pk2_29_28_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227845433640,0,0,516535113],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![522469938200,109716915763,1953094264,169169594],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1209457135],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8106146184,0,203897679],
![0,0,0,0],
![389291882552,383956243642,61209242422,1805423123],
![4190697935408,0,0,0],
![40395015745230,0,0,0],
![0,1070537234462,68471441393,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1151785920000,102844678922,22322405254,518083884]
  | some i => match i.val with
    | 1 => ![448875089306,129493243227,17410008154,401976795]
    | 3 => ![414177904920,119598705333,19648899454,437366705]
    | 4 => ![414177904920,129493243227,17410008154,437366705]
    | 5 => ![1000409411010,98189580224,17721258858,606269275]
    | 7 => ![1080879674700,100361252442,18627934954,552505075]
    | 9 => ![982779510570,97573249946,18639871974,618047575]
    | 10 => ![1081006480536,100364851066,18630121124,552428423]
    | 12 => ![948615112200,96815373451,18042786454,640874275]
    | 13 => ![1112524087000,101463003874,20130705454,537029946]
    | 15 => ![2225754673590,98189580224,17721258858,598301575]
    | 16 => ![2760498536250,137816860676,43585646904,297801468]
    | 17 => ![1885606161210,99041368858,17827552021,592932175]
    | 18 => ![1761096298000,105029025424,21020857100,488131056]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129492463224,17408929735,140361184,2766584,103142248,3828346,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 119525262, 119525262, 99809755, 54538404, 54538404, 54538404, 119525262, 54538404, 54538404, 54538404, 119525262, 54538404, 39196622, 84937980, 89524751, 137460021, 165603660],[5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 3282189, 3282189, 3969227, 7422375, 7422375, 7422375, 3282189, 7422375, 7422375, 7422375, 3282189, 7422375, 10401654, 4696508, 4446629, 2830296, 2311258]⟩,
⟨67524,119597925330,19647821035,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 123882262, 123882262, 111350432, 52960399, 52960399, 52960399, 123882262, 52960399, 52960399, 52960399, 123882262, 52960399, 38340451, 84428028, 92012408, 137356728, 165603660],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 3160192, 3160192, 3536972, 7647630, 7647630, 7647630, 3160192, 7647630, 7647630, 7647630, 3160192, 7647630, 10640934, 4726839, 4320977, 2832564, 2311258]⟩,
⟨67524,129492463224,17408929735,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 119525262, 119525262, 99809755, 52960399, 52960399, 52960399, 119525262, 52960399, 52960399, 52960399, 119525262, 52960399, 38340451, 84428028, 89524751, 137356728, 165603660],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 3282189, 3282189, 3969227, 7647630, 7647630, 7647630, 3282189, 7647630, 7647630, 7647630, 3282189, 7647630, 10640934, 4726839, 4446629, 2832564, 2311258]⟩,
⟨52162,98188800221,17720236904,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 121446564, 121446564, 101414141, 64506002, 64506002, 64506002, 121446564, 64506002, 64506002, 64506002, 121446564, 60350708, 47183812, 89695312, 89870585, 138423639, 165949494],[3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3228392, 3228392, 3901402, 6245239, 6245239, 6245239, 3228392, 6245239, 6245239, 6245239, 3228392, 6689644, 8609906, 4438014, 4429161, 2809134, 2305499]⟩,
⟨53724,100360472439,18626908822,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 127043329, 127043329, 106087729, 67478710, 67478710, 67478710, 127043329, 67478710, 67478710, 67478710, 127043329, 63131922, 49169457, 90878003, 90878003, 138663198, 166497461],[3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3071681, 3071681, 3719965, 5962860, 5962860, 5962860, 3071681, 5962860, 5962860, 5962860, 3071681, 6386312, 8254783, 4378276, 4378276, 2803873, 2296373]⟩,
⟨51492,97572469943,18638852990,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 127117016, 127117016, 106149261, 67517849, 67517849, 67517849, 127117016, 67517849, 67517849, 67517849, 127117016, 63168539, 46748785, 89436202, 90891266, 138371155, 166297664],[3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3069618, 3069618, 3717825, 5959307, 5959307, 5959307, 3069618, 5959307, 5959307, 5959307, 3069618, 6382553, 8692306, 4451101, 4377606, 2810287, 2299701]⟩,
⟨54930,100364071063,18629097706,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 127056825, 127056825, 106098998, 67485879, 67485879, 67485879, 127056825, 67485879, 67485879, 67485879, 127056825, 63138629, 49172587, 90879867, 90880432, 138663575, 166497719],[3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3071303, 3071303, 3719573, 5962209, 5962209, 5962209, 3071303, 5962209, 5962209, 5962209, 3071303, 6385624, 8254242, 4378182, 4378153, 2803865, 2296369]⟩,
⟨51440,96814593448,18041760122,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 123431302, 123431302, 103071499, 65560191, 65560191, 65560191, 123431302, 65560191, 65560191, 65560191, 123431302, 61336988, 45905761, 88934079, 90227838, 138269448, 166228083],[3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3172819, 3172819, 3831337, 6137008, 6137008, 6137008, 3172819, 6137008, 6137008, 6137008, 3172819, 6575931, 8851986, 4476464, 4411116, 2812520, 2300859]⟩,
⟨59598,101462223871,20129643466,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 136319690, 136319690, 113833968, 72405826, 72405826, 72405826, 136319690, 72405826, 72405826, 72405826, 136319690, 67741647, 49950299, 91343088, 92547748, 138757403, 166561910],[3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 2855339, 2855339, 3450616, 5544044, 5544044, 5544044, 2855339, 5544044, 5544044, 5544044, 2855339, 5938992, 8119600, 4354784, 4293936, 2801804, 2295300]⟩,
⟨49350,98188800221,17720248834,0,0,0,0,[106857155, 106857155, 106857155, 106857155, 106857155, 106857155, 106857155, 106857155, 121446564, 121446564, 101414141, 64506002, 64506002, 64506002, 121446564, 64506002, 64506002, 64506002, 121446564, 60350708, 77419840, 89870585, 89870585, 142071477, 165949494],[3693211, 3693211, 3693211, 3693211, 3693211, 3693211, 3693211, 3693211, 3228392, 3228392, 3901402, 6245239, 6245239, 6245239, 3228392, 6245239, 6245239, 6245239, 3228392, 6689644, 5172615, 4429161, 4429161, 2729024, 2305499]⟩,
⟨29424,137816080673,43584722674,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 149307275, 149307275, 149307275, 202924353, 149307275, 149307275, 149307275, 202924353, 139689321, 90614919, 115563758, 118608794, 143663403, 169918273],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 1838276, 2582654, 2582654, 2582654, 1838276, 2582654, 2582654, 2582654, 1838276, 2781338, 4391564, 3393112, 3307851, 2694064, 2239404]⟩,
⟨50208,99040588855,17826534675,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 122102693, 122102693, 101962043, 64854504, 64854504, 64854504, 122102693, 64854504, 64854504, 64854504, 122102693, 60676759, 69026496, 89988688, 89988688, 141058859, 166067598],[3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3210020, 3210020, 3878239, 6209459, 6209459, 6209459, 3210020, 6209459, 6209459, 6209459, 3210020, 6652052, 5822364, 4423195, 4423195, 2751262, 2303532]⟩,
⟨47855,105028245421,21019849295,0,0,0,0,[129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 141814455, 141814455, 118422380, 75324357, 75324357, 75324357, 141814455, 75324357, 75324357, 75324357, 141814455, 70472175, 65954150, 93536805, 93536805, 140688194, 167882831],[3013150, 3013150, 3013150, 3013150, 3013150, 3013150, 3013150, 3013150, 2734668, 2734668, 3313070, 5317574, 5317574, 5317574, 2734668, 5317574, 5317574, 5317574, 2734668, 5697979, 6101247, 4243979, 4243979, 2759402, 2273302]⟩,
⟨60285,102843898919,22321316869,0,0,0,0,[122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 149848702, 149848702, 125131390, 76144069, 76144069, 76144069, 149848702, 76144069, 76144069, 76144069, 149848702, 74464653, 50919105, 91920129, 94982970, 138874285, 166641873],[3198044, 3198044, 3198044, 3198044, 3198044, 3198044, 3198044, 3198044, 2573638, 2573638, 3125216, 5260869, 5260869, 5260869, 2573638, 5260869, 5260869, 5260869, 2573638, 5380144, 7964083, 4325638, 4173279, 2799237, 2293968]⟩]
private theorem success : checkAll pk2_29_28_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_28_4_0 lg mn ≤ 100830092728004065 := by decide +kernel
theorem cert : Cert pk2_29_28_4_0 ![5000000000000,1490000000000,0,0] 100830092728004065 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_28_4_0 100830092728004065 ≤ 103222236352423895 := by decide +kernel
end pk2_29_28_4_0_v

namespace pk2_29_28_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506142757518,0,0,419242336],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![16760358303,64810675363,0,232467254],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1142811793],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11137980910,0,274956908],
![0,0,0,0],
![523670829301,414247316775,58661388201,1939602299],
![4049606005630,0,0,0],
![40629140984278,0,0,0],
![0,1069272424561,70880951695,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1610751221384,114471738774,21561877579,474027660]
  | some i => match i.val with
    | 1 => ![448875089306,120250358840,19501446039,401977516]
    | 3 => ![414177910648,120250365399,19501446039,437366619]
    | 4 => ![414177910648,120250365399,19501446039,437366619]
    | 5 => ![1414063684848,111331789561,19759030830,543871206]
    | 7 => ![1541862389670,112729650366,20639717014,495969912]
    | 9 => ![1387899990858,109523866098,22462049139,554215068]
    | 10 => ![1541110221408,112713796908,20629647339,496251954]
    | 12 => ![1327238383878,108656172821,22005231639,582450696]
    | 13 => ![1561969560588,113153564028,20908874456,488433510]
    | 15 => ![2539211788977,111331789561,19759030830,520826083]
    | 16 => ![2984017719878,142783882428,44818313939,361332198]
    | 17 => ![2158731554532,111364305984,19772799884,520243975]
    | 18 => ![2131949785328,112507892136,20498912404,499912506]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,120249578837,19500367620,140361184,2766584,103142248,3828346,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 80298973, 80298973, 80298973, 57318519, 57318519, 57318519, 80298973, 57318519, 57318519, 57318519, 80298973, 54816007, 36900977, 81496986, 86847517, 137460021, 165603660],[5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 4973444, 4973444, 4973444, 7053362, 7053362, 7053362, 4973444, 7053362, 7053362, 7053362, 4973444, 7382748, 11063389, 4901171, 4582933, 2830296, 2311258]⟩,
⟨67524,120249585396,19500367620,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 77431913, 77431913, 77431913, 55271971, 55271971, 55271971, 77431913, 55271971, 55271971, 55271971, 77431913, 52858811, 36044806, 80987034, 86847517, 137356728, 165603660],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5171779, 5171779, 5171779, 7317661, 7317661, 7317661, 5171779, 7317661, 7317661, 7317661, 5171779, 7662131, 11330475, 4931501, 4582933, 2832564, 2311258]⟩,
⟨67524,120249585396,19500367620,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 77431913, 77431913, 77431913, 55271971, 55271971, 55271971, 77431913, 55271971, 55271971, 55271971, 77431913, 52858811, 36044806, 80987034, 86847517, 137356728, 165603660],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5171779, 5171779, 5171779, 7317661, 7317661, 7317661, 5171779, 7317661, 7317661, 7317661, 5171779, 7662131, 11330475, 4931501, 4582933, 2832564, 2311258]⟩,
⟨52162,111331009558,19758008876,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 118230365, 118230365, 101850611, 64783651, 64783651, 64783651, 118230365, 64783651, 64783651, 64783651, 118230365, 60610468, 48228166, 87133722, 87133722, 138826595, 165889865],[3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3318447, 3318447, 3882950, 6216733, 6216733, 6216733, 3318447, 6216733, 6216733, 6216733, 3318447, 6659695, 8417745, 4567400, 4567400, 2800285, 2306492]⟩,
⟨53724,112728870363,20638690882,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 106390230, 67671146, 67671146, 67671146, 127405584, 67671146, 67671146, 67671146, 127405584, 63311960, 51381669, 88112262, 88112262, 139207050, 166868405],[3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3709446, 5945392, 5945392, 5945392, 3061538, 5945392, 5945392, 5945392, 3061538, 6367828, 7891197, 4517974, 4517974, 2791930, 2290196]⟩,
⟨51492,109523086095,22461030155,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 116068433, 116068433, 115783694, 73646005, 73646005, 73646005, 116068433, 73646005, 73646005, 73646005, 116068433, 68901935, 47582564, 87859156, 90137076, 138748706, 166555960],[3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3378981, 3378981, 3386954, 5445315, 5445315, 5445315, 3378981, 5445315, 5445315, 5445315, 3378981, 5833671, 8534377, 4530759, 4415700, 2801995, 2295399]⟩,
⟨54930,112713016905,20628623921,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 106338323, 67638130, 67638130, 67638130, 127343424, 67638130, 67638130, 67638130, 127343424, 63281070, 51363107, 88101074, 88101074, 139204811, 166857217],[3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3711251, 5948389, 5948389, 5948389, 3063279, 5948389, 5948389, 5948389, 3063279, 6371000, 7894122, 4518539, 4518539, 2791979, 2290382]⟩,
⟨51440,108655392818,22004205307,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 111055901, 111055901, 111055901, 72148243, 72148243, 72148243, 111055901, 72148243, 72148243, 72148243, 111055901, 67500654, 46085706, 86967597, 89629501, 138568116, 166432413],[3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3547214, 3547214, 3547214, 5564550, 5564550, 5564550, 3547214, 5564550, 5564550, 5564550, 3547214, 5960868, 8817902, 4575791, 4441338, 2805961, 2297457]⟩,
⟨59598,113152784025,20907812468,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 107777640, 68553630, 68553630, 68553630, 129067050, 68553630, 68553630, 68553630, 129067050, 64137596, 51877822, 88411326, 88411326, 139266909, 166910480],[3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3661204, 5865287, 5865287, 5865287, 3015017, 5865287, 5865287, 5865287, 3015017, 6283062, 7813018, 4502868, 4502868, 2790615, 2289495]⟩,
⟨49350,111331009558,19758020806,0,0,0,0,[121925920, 121925920, 121925920, 121925920, 121925920, 121925920, 121925920, 121925920, 121969250, 121969250, 101850611, 64783651, 64783651, 64783651, 121969250, 64783651, 64783651, 64783651, 121969250, 60610468, 75991781, 87133722, 87133722, 142176147, 165889865],[3214970, 3214970, 3214970, 3214970, 3214970, 3214970, 3214970, 3214970, 3213757, 3213757, 3882950, 6216733, 6216733, 6216733, 3213757, 6216733, 6216733, 6216733, 3213757, 6659695, 5271404, 4567400, 4567400, 2726725, 2306492]⟩,
⟨29424,142783102425,44817389709,0,0,0,0,[202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 202924353, 202924353, 146945235, 146945235, 146945235, 202924353, 146945235, 146945235, 146945235, 202924353, 137479435, 86967597, 111317678, 114977370, 143500329, 169806709],[1838276, 1838276, 1838276, 2230441, 2230441, 2230441, 2230441, 2230441, 1838276, 1838276, 1838276, 2621991, 2621991, 2621991, 1838276, 2621991, 2621991, 2621991, 1838276, 2829870, 4575791, 3538111, 3410858, 2697645, 2241262]⟩,
⟨50208,111363525981,19771782538,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 101921585, 64828795, 64828795, 64802240, 122054244, 64828795, 64828795, 64828795, 122054244, 60652705, 66603235, 87149021, 87149021, 141043462, 165905164],[3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3879950, 6212098, 6212098, 6214825, 3211377, 6212098, 6212098, 6212098, 3211377, 6654825, 6042328, 4566628, 4566628, 2751600, 2306237]⟩,
⟨47855,112507112133,20497904599,0,0,0,0,[126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 105664431, 67209491, 67209491, 67209491, 126536418, 67209491, 67209491, 67209491, 126536418, 62880043, 65942381, 87955812, 87955812, 140963733, 166711956],[3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3734684, 5987297, 5987297, 5987297, 3085875, 5987297, 5987297, 5987297, 3085875, 6412172, 6102316, 4525876, 4525876, 2753351, 2292801]⟩,
⟨60285,114470958771,21560789194,0,0,0,0,[133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 111143635, 70694624, 70694624, 70694624, 133097934, 70694624, 70694624, 70694624, 133097934, 66140673, 53081537, 89136885, 89136885, 139412131, 167009832],[2926092, 2926092, 2926092, 2926092, 2926092, 2926092, 2926092, 2926092, 2926092, 2926092, 3544163, 5680270, 5680270, 5680270, 2926092, 5680270, 5680270, 5680270, 2926092, 6084316, 7630338, 4466220, 4466220, 2787426, 2287840]⟩]
private theorem success : checkAll pk2_29_28_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_28_8_0 lg mn ≤ 104501884123182350 := by decide +kernel
theorem cert : Cert pk2_29_28_8_0 ![5000000000000,1490000000000,0,0] 104501884123182350 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_28_8_0 104501884123182350 ≤ 106894027747602180 := by decide +kernel
end pk2_29_28_8_0_v

namespace pk2_29_29_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506142757518,0,0,419242336],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![341958241598,95989532134,383996635,216233830],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1120704341],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8106146185,0,271966046],
![0,0,0,0],
![291506255276,385650488929,61921852236,1796737900],
![4190697935408,0,0,0],
![40395015745230,0,0,0],
![0,1069722230361,67527588326,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1505723446548,111967752732,20155951703,509515542]
  | some i => match i.val with
    | 1 => ![448875089306,121536831814,19210348759,401976953]
    | 3 => ![414177904920,121536849774,19210348759,437366520]
    | 4 => ![414177904920,121536849774,19210348759,437366520]
    | 5 => ![1414063684848,110542787086,19611883913,543871206]
    | 7 => ![1541862389670,112729650366,20639716937,495969912]
    | 9 => ![1387899990858,109523866098,22462049369,554215068]
    | 10 => ![1541110221408,112713796908,20629647017,496251954]
    | 12 => ![1327238383878,108656172821,22005231418,582450696]
    | 13 => ![1561969560588,113153564028,20908874453,488433510]
    | 15 => ![2080712014488,110542787086,19611883913,534850757]
    | 16 => ![2700777688968,142783882428,41822430180,361332198]
    | 17 => ![1735605847377,111364305984,19772800103,520243989]
    | 18 => ![1623303527878,112507892136,20498912058,499912506]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,121536051811,19209270340,140361184,2766584,103142248,3828346,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 107170390, 107170390, 101001717, 58985631, 58985631, 58985631, 107170390, 58985631, 58985631, 58985631, 107170390, 58985631, 39196622, 84937980, 90573476, 137460021, 165603660],[5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 3682319, 3682319, 3918837, 6847031, 6847031, 6847031, 3682319, 6847031, 6847031, 6847031, 3682319, 6847031, 10401654, 4696508, 4393657, 2830296, 2311258]⟩,
⟨67524,121536069771,19209270340,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 104303329, 104303329, 101001717, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 84428028, 90573476, 137356728, 165603660],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 3782011, 3782011, 3918837, 7041898, 7041898, 7041898, 3782011, 7041898, 7041898, 7041898, 3782011, 7041898, 10640934, 4726839, 4393657, 2832564, 2311258]⟩,
⟨67524,121536069771,19209270340,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 104303329, 104303329, 101001717, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 84428028, 90573476, 137356728, 165603660],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 3782011, 3782011, 3918837, 7041898, 7041898, 7041898, 3782011, 7041898, 7041898, 7041898, 3782011, 7041898, 10640934, 4726839, 4393657, 2832564, 2311258]⟩,
⟨52162,110542007083,19610861959,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 123431285, 123431285, 103071485, 65560191, 65560191, 65560191, 123431285, 65560191, 65560191, 65560191, 123431285, 61336988, 50523811, 91019626, 91019626, 138826595, 166049810],[3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3172819, 3172819, 3831338, 6137008, 6137008, 6137008, 3172819, 6137008, 6137008, 6137008, 3172819, 6575931, 8026369, 4371122, 4371122, 2800285, 2303828]⟩,
⟨53724,112728870363,20638690805,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 129775934, 129775934, 108369594, 68930135, 68930135, 68930135, 129775934, 68930135, 68930135, 68930135, 129775934, 64489850, 53677314, 92161663, 92161663, 139207050, 166869529],[3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 2999046, 2999046, 3640621, 5831111, 5831111, 5831111, 2999046, 5831111, 5831111, 5831111, 2999046, 6246897, 7545293, 4313438, 4313438, 2791930, 2290177]⟩,
⟨51492,109523086095,22461030385,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 141024897, 141024897, 117763058, 74904994, 74904994, 74904994, 141024897, 74904994, 74904994, 74904994, 141024897, 70079826, 49878209, 91300150, 94186477, 138748706, 166555960],[3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 2752008, 2752008, 3331531, 5346584, 5346584, 5346584, 2752008, 5346584, 5346584, 5346584, 2752008, 5729214, 8132080, 4356953, 4211164, 2801995, 2295399]⟩,
⟨54930,112713016905,20628623599,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 129713774, 129713774, 108317687, 68897119, 68897119, 68897119, 129713774, 68897119, 68897119, 68897119, 129713774, 64458961, 53658752, 92150474, 92150474, 139204811, 166867997],[3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3000411, 3000411, 3642426, 5834108, 5834108, 5834108, 3000411, 5834108, 5834108, 5834108, 3000411, 6250068, 7547942, 4314003, 4314003, 2791979, 2290202]⟩,
⟨51440,108655392818,22004205086,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 137927317, 137927317, 115408328, 73407232, 73407232, 73407232, 137927317, 73407232, 73407232, 73407232, 137927317, 68678545, 48381351, 90408591, 93678901, 138568116, 166432413],[3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 2820034, 2820034, 3397464, 5464324, 5464324, 5464324, 2820034, 5464324, 5464324, 5464324, 2820034, 5853948, 8391225, 4401986, 4236802, 2805961, 2297457]⟩,
⟨59598,113152784025,20907812465,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 131437400, 131437400, 109757004, 69812619, 69812619, 69812619, 131437400, 69812619, 69812619, 69812619, 131437400, 65315487, 54173467, 92460727, 92460727, 139266909, 166910480],[3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 2962559, 2962559, 3592378, 5751006, 5751006, 5751006, 2962559, 5751006, 5751006, 5751006, 2962559, 6162131, 7474469, 4298332, 4298332, 2790615, 2289495]⟩,
⟨49350,110542007083,19610873889,0,0,0,0,[118834108, 118834108, 118834108, 118834108, 118834108, 118834108, 118834108, 118834108, 123431285, 123431285, 103071485, 65560191, 65560191, 65560191, 123431285, 65560191, 65560191, 65560191, 123431285, 61336988, 66973705, 91019626, 91019626, 140811199, 166049810],[3301542, 3301542, 3301542, 3301542, 3301542, 3301542, 3301542, 3301542, 3172819, 3172819, 3831338, 6137008, 6137008, 6137008, 3172819, 6137008, 6137008, 6137008, 3172819, 6575931, 6008700, 4371122, 4371122, 2756701, 2303828]⟩,
⟨29424,142783102425,41821505950,0,0,0,0,[202924353, 170456466, 202924353, 170456466, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 146945235, 138381654, 138381654, 138381654, 146945235, 138381654, 138381654, 138381654, 202924353, 129467498, 82274146, 110595825, 115698011, 142657127, 169229845],[1838276, 2230441, 1838276, 2230441, 2230441, 1838276, 1838276, 2230441, 1838276, 1838276, 2621991, 2810056, 2810056, 2810056, 2621991, 2810056, 2810056, 2810056, 1838276, 3005820, 4854947, 3563211, 3389353, 2716162, 2250869]⟩,
⟨50208,111363525981,19771782757,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 124424594, 124424594, 103900949, 66087784, 66087784, 66087784, 124424594, 66087784, 66087784, 66087784, 124424594, 61830595, 58458034, 91198422, 91198422, 139783822, 166228606],[3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3145007, 3145007, 3796272, 6089117, 6089117, 6089117, 3145007, 6089117, 6089117, 6089117, 3145007, 6519916, 6907860, 4362091, 4362091, 2779263, 2300851]⟩,
⟨47855,112507112133,20497904253,0,0,0,0,[126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 128906768, 128906768, 107643795, 68468480, 68468480, 68468480, 128906768, 68468480, 68468480, 68468480, 128906768, 64057933, 55686916, 92005213, 92005213, 139449499, 167035397],[3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3019504, 3019504, 3665858, 5873016, 5873016, 5873016, 3019504, 5873016, 5873016, 5873016, 3019504, 6291241, 7263275, 4321340, 4321340, 2786605, 2287415]⟩,
⟨54277,111966972729,20154894860,0,0,0,0,[124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 126789728, 126789728, 105875958, 67344019, 67344019, 67344019, 126789728, 67344019, 67344019, 67344019, 126789728, 63005907, 52785564, 91624146, 91624146, 139099465, 166654330],[3145153, 3145153, 3145153, 3145153, 3145153, 3145153, 3145153, 3145153, 3078782, 3078782, 3727329, 5975086, 5975086, 5975086, 3078782, 5975086, 5975086, 5975086, 3078782, 6399250, 7672587, 4340588, 4340588, 2794292, 2293761]⟩]
private theorem success : checkAll pk2_29_29_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_0_0 lg mn ≤ 103546954906291828 := by decide +kernel
theorem cert : Cert pk2_29_29_0_0 ![5000000000000,1490000000000,0,0] 103546954906291828 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_0_0 103546954906291828 ≤ 105871871998749904 := by decide +kernel
end pk2_29_29_0_0_v

namespace pk2_29_29_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227845433640,0,0,516535113],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![180506381612,83534017352,0,259090201],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1339256017],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12909673152,0,303154738],
![0,0,0,0],
![638222129870,406353814211,60717261915,1622544993],
![4080029354470,0,0,0],
![40598717635438,0,0,0],
![0,1069519035336,71048382093,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1070207478090,100699171149,18444010234,559635357]
  | some i => match i.val with
    | 1 => ![448875101488,130076010406,17278141966,401976795]
    | 3 => ![414177907548,120138184328,19526828625,437366799]
    | 4 => ![414177907548,130076010408,17278141892,437366799]
    | 5 => ![1000409411010,98385242534,17553644492,608417157]
    | 7 => ![1080879674700,100361252442,18627934828,552504657]
    | 9 => ![982779510570,97573249946,18639871970,622287057]
    | 10 => ![1081006480536,100364851066,18630121018,552428370]
    | 12 => ![948615112200,96815361529,18042786344,649165557]
    | 13 => ![1112524087000,101463003874,20130705225,537029946]
    | 15 => ![1626519785940,98385242534,17553644492,594170184]
    | 16 => ![1894687265380,137162533956,37332449540,361332198]
    | 17 => ![1333279425510,99041368858,17827551712,580335357]
    | 18 => ![1296001477350,100053974866,18441601704,558983538]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130075230403,17277063547,140361184,2766584,103142248,3828346,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 91194348, 91194348, 89062538, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 81944126, 86661483, 137460021, 165603660],[5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 4362297, 4362297, 4469975, 8020364, 8020364, 8020364, 4362297, 8020364, 8020364, 8020364, 4362297, 8395890, 11063389, 4874576, 4593998, 2830296, 2311258]⟩,
⟨67524,120137404325,19525750206,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 81434173, 89160024, 137356728, 165603660],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 4548740, 4548740, 4548740, 8368022, 8368022, 8368022, 4548740, 8368022, 8368022, 8368022, 4548740, 8758900, 11330475, 4904907, 4465051, 2832564, 2311258]⟩,
⟨67524,130075230405,17277063473,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 81434173, 86661483, 137356728, 165603660],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 4548740, 4548740, 4548740, 8368022, 8368022, 8368022, 4548740, 8368022, 8368022, 8368022, 4548740, 8758900, 11330475, 4904907, 4593998, 2832564, 2311258]⟩,
⟨52162,98384462531,17552622538,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 108355769, 108355769, 90482652, 57552875, 57552875, 57552875, 108355769, 57552875, 57552875, 57552875, 108355769, 53845479, 44888167, 86701458, 86967597, 138423639, 165909774],[3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3641102, 3641102, 4398245, 7023211, 7023211, 7023211, 3641102, 7023211, 7023211, 7023211, 3641102, 7521288, 9060620, 4591621, 4575791, 2809134, 2306160]⟩,
⟨53724,100360472439,18626908696,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 96020232, 61075139, 61075139, 61075139, 114987192, 61075139, 61075139, 61075139, 114987192, 57140849, 46873812, 87884148, 88161253, 138663198, 166497461],[3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 4129429, 6606120, 6606120, 6606120, 3410517, 6606120, 6606120, 6606120, 3410517, 7076220, 8668624, 4529496, 4515499, 2803873, 2296373]⟩,
⟨51492,97572469943,18638852986,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 115060878, 115060878, 96081764, 61114277, 61114277, 61114277, 115060878, 61114277, 61114277, 61114277, 115060878, 57177466, 44453140, 86442347, 88174516, 138371155, 166297664],[3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3407954, 3407954, 4126828, 6601608, 6601608, 6601608, 3407954, 6601608, 6601608, 6601608, 3407954, 7071509, 9150424, 4607032, 4514830, 2810287, 2299701]⟩,
⟨54930,100364071063,18629097600,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 96031502, 61082307, 61082307, 61082307, 115000688, 61082307, 61082307, 61082307, 115000688, 57147555, 46876942, 87886012, 88163682, 138663575, 166497719],[3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 4128952, 6605294, 6605294, 6605294, 3410047, 6605294, 6605294, 6605294, 3410047, 7075357, 8668031, 4529402, 4515377, 2803865, 2296369]⟩,
⟨51440,96814581526,18041760012,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 111375164, 111375164, 93004003, 59156619, 59156619, 59156619, 111375164, 59156619, 59156619, 59156619, 111375164, 55345915, 43610116, 85940224, 87511088, 138269448, 166228083],[3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3536112, 3536112, 4270891, 6827317, 6827317, 6827317, 3536112, 6827317, 6827317, 6827317, 3536112, 7307147, 9330168, 4636897, 4548340, 2812520, 2300859]⟩,
⟨59598,101462223871,20129643237,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 124263552, 124263552, 103766471, 66002255, 66002255, 66002255, 124263552, 66002255, 66002255, 66002255, 124263552, 61750574, 47654654, 88349233, 89830998, 138757403, 166561910],[3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3149516, 3149516, 3801957, 6096881, 6096881, 6096881, 3149516, 6096881, 6096881, 6096881, 3149516, 6528246, 8520722, 4506005, 4431160, 2801804, 2295300]⟩,
⟨49350,98384462531,17552634468,0,0,0,0,[107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 108355769, 108355769, 90482652, 57552875, 57552875, 57552875, 108355769, 57552875, 57552875, 57552875, 108355769, 53845479, 60337763, 86967597, 86967597, 140287562, 165909774],[3667712, 3667712, 3667712, 3667712, 3667712, 3667712, 3667712, 3667712, 3641102, 3641102, 4398245, 7023211, 7023211, 7023211, 3641102, 7023211, 7023211, 7023211, 3641102, 7521288, 6691136, 4575791, 4575791, 2768200, 2306160]⟩,
⟨29424,137161753953,37331525310,0,0,0,0,[201562473, 201562473, 201562473, 201562473, 201562473, 201562473, 201562473, 170456466, 202924353, 202924353, 170456466, 122401417, 122401417, 122401417, 220765280, 122401417, 122401417, 122401417, 202924353, 114516661, 66954936, 99844871, 108944047, 141085893, 168154910],[1854726, 1854726, 1854726, 1854726, 1854726, 1854726, 1854726, 2230441, 1838276, 1838276, 2230441, 3201656, 3201656, 3201656, 1691349, 3201656, 3201656, 3201656, 1838276, 3426878, 6010404, 3967743, 3620646, 2750668, 2268771]⟩,
⟨50208,99040588855,17826534366,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 91894547, 58450932, 58450932, 58450932, 110046556, 58450932, 58450932, 58450932, 110046556, 54685686, 53101906, 87271938, 87271938, 139414589, 166214115],[3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 4326930, 6908679, 6908679, 6908679, 3582310, 6908679, 6908679, 6908679, 3582310, 7401351, 7627430, 4560419, 4560419, 2787372, 2301092]⟩,
⟨47855,100053194863,18440593899,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 95059753, 60464211, 60464211, 60464211, 113836988, 60464211, 60464211, 60464211, 113836988, 56569275, 52182053, 87954216, 87954216, 139303613, 166896393],[3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 4170033, 6676558, 6676558, 6676558, 3450511, 6676558, 6676558, 6676558, 3450511, 7149756, 7765080, 4525957, 4525957, 2789809, 2289730]⟩,
⟨54277,100698391146,18442953391,0,0,0,0,[113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 95072168, 60472108, 60472108, 60472108, 113851856, 60472108, 60472108, 60472108, 113851856, 56576663, 46610470, 87727296, 87956892, 138631427, 166475725],[3449994, 3449994, 3449994, 3449994, 3449994, 3449994, 3449994, 3449994, 3449994, 3449994, 4169508, 6675647, 6675647, 6675647, 3449994, 6675647, 6675647, 6675647, 3449994, 7148805, 8718505, 4537419, 4525822, 2804571, 2296735]⟩]
private theorem success : checkAll pk2_29_29_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_12_0 lg mn ≤ 97049329165151656 := by decide +kernel
theorem cert : Cert pk2_29_29_12_0 ![5000000000000,1490000000000,0,0] 97049329165151656 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_12_0 97049329165151656 ≤ 99374246257609732 := by decide +kernel
end pk2_29_29_12_0_v

namespace pk2_29_29_13_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227845433640,0,0,516535113],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![180506381612,83534017352,0,259090201],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1339256017],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12909673152,0,303154738],
![0,0,0,0],
![638222129870,406353814211,60717261915,1622544993],
![4080029354470,0,0,0],
![40598717635438,0,0,0],
![0,1069519035336,71048382093,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![997689547740,99895017894,17278141966,610556457]
  | some i => match i.val with
    | 1 => ![448875101488,130076010406,17278141966,401976795]
    | 3 => ![414177907548,120138184328,19526828625,437366799]
    | 4 => ![414177907548,130076010408,17278141892,437366799]
    | 5 => ![1000409411010,98385242534,17553644492,608417157]
    | 7 => ![1080879674700,100361252442,18627934828,552504657]
    | 9 => ![982779510570,97573249946,18639871970,622287057]
    | 10 => ![1081006480536,100364851066,18630121018,552428370]
    | 12 => ![948615112200,96815361529,18042786344,649165557]
    | 13 => ![1112524087000,105992921269,19173296025,537029946]
    | 15 => ![1391017128534,98385242534,17553644492,594170184]
    | 16 => ![1675774246000,125973228972,33394233156,346035672]
    | 17 => ![1118015310048,99041368858,17827551712,580335357]
    | 18 => ![1075571015128,100053974866,18441601704,558983538]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130075230403,17277063547,140361184,2766584,103142248,3828346,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 91194348, 91194348, 89062538, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 81944126, 86661483, 137460021, 165603660],[5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 4362297, 4362297, 4469975, 8020364, 8020364, 8020364, 4362297, 8020364, 8020364, 8020364, 4362297, 8395890, 11063389, 4874576, 4593998, 2830296, 2311258]⟩,
⟨67524,120137404325,19525750206,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 81434173, 89160024, 137356728, 165603660],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 4548740, 4548740, 4548740, 8368022, 8368022, 8368022, 4548740, 8368022, 8368022, 8368022, 4548740, 8758900, 11330475, 4904907, 4465051, 2832564, 2311258]⟩,
⟨67524,130075230405,17277063473,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 81434173, 86661483, 137356728, 165603660],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 4548740, 4548740, 4548740, 8368022, 8368022, 8368022, 4548740, 8368022, 8368022, 8368022, 4548740, 8758900, 11330475, 4904907, 4593998, 2832564, 2311258]⟩,
⟨52162,98384462531,17552622538,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 108355769, 108355769, 90482652, 57552875, 57552875, 57552875, 108355769, 57552875, 57552875, 57552875, 108355769, 53845479, 44888167, 86701458, 86967597, 138423639, 165909774],[3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3641102, 3641102, 4398245, 7023211, 7023211, 7023211, 3641102, 7023211, 7023211, 7023211, 3641102, 7521288, 9060620, 4591621, 4575791, 2809134, 2306160]⟩,
⟨53724,100360472439,18626908696,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 96020232, 61075139, 61075139, 61075139, 114987192, 61075139, 61075139, 61075139, 114987192, 57140849, 46873812, 87884148, 88161253, 138663198, 166497461],[3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 4129429, 6606120, 6606120, 6606120, 3410517, 6606120, 6606120, 6606120, 3410517, 7076220, 8668624, 4529496, 4515499, 2803873, 2296373]⟩,
⟨51492,97572469943,18638852986,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 115060878, 115060878, 96081764, 61114277, 61114277, 61114277, 115060878, 61114277, 61114277, 61114277, 115060878, 57177466, 44453140, 86442347, 88174516, 138371155, 166297664],[3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3407954, 3407954, 4126828, 6601608, 6601608, 6601608, 3407954, 6601608, 6601608, 6601608, 3407954, 7071509, 9150424, 4607032, 4514830, 2810287, 2299701]⟩,
⟨54930,100364071063,18629097600,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 96031502, 61082307, 61082307, 61082307, 115000688, 61082307, 61082307, 61082307, 115000688, 57147555, 46876942, 87886012, 88163682, 138663575, 166497719],[3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 4128952, 6605294, 6605294, 6605294, 3410047, 6605294, 6605294, 6605294, 3410047, 7075357, 8668031, 4529402, 4515377, 2803865, 2296369]⟩,
⟨51440,96814581526,18041760012,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 111375164, 111375164, 93004003, 59156619, 59156619, 59156619, 111375164, 59156619, 59156619, 59156619, 111375164, 55345915, 43610116, 85940224, 87511088, 138269448, 166228083],[3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3536112, 3536112, 4270891, 6827317, 6827317, 6827317, 3536112, 6827317, 6827317, 6827317, 3536112, 7307147, 9330168, 4636897, 4548340, 2812520, 2300859]⟩,
⟨59598,105992141266,19172234037,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 98831373, 62863209, 62863209, 62863209, 118353620, 62863209, 62863209, 62863209, 118353620, 58813736, 47654654, 88349233, 88767210, 138757403, 166561910],[3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 4010588, 6413900, 6413900, 6413900, 3314995, 6413900, 6413900, 6413900, 3314995, 6866849, 8520722, 4506005, 4484892, 2801804, 2295300]⟩,
⟨49350,98384462531,17552634468,0,0,0,0,[107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 108355769, 108355769, 90482652, 57552875, 57552875, 57552875, 108355769, 57552875, 57552875, 57552875, 108355769, 53845479, 54526615, 86967597, 86967597, 139586473, 165909774],[3667712, 3667712, 3667712, 3667712, 3667712, 3667712, 3667712, 3667712, 3641102, 3641102, 4398245, 7023211, 7023211, 7023211, 3641102, 7023211, 7023211, 7023211, 3641102, 7521288, 7424058, 4575791, 4575791, 2783597, 2306160]⟩,
⟨29424,125972448969,33393308926,0,0,0,0,[178273837, 178273837, 178273837, 178273837, 178273837, 178273837, 178273837, 178273837, 197476644, 197476644, 172135173, 109489232, 109489232, 109489232, 197476644, 109489232, 109489232, 109489232, 197476644, 102436242, 61553140, 96627453, 104568251, 140434191, 167709059],[2136018, 2136018, 2136018, 2136018, 2136018, 2136018, 2136018, 2136018, 1904076, 1904076, 2210165, 3601689, 3601689, 3601689, 1904076, 3601689, 3601689, 3601689, 1904076, 3858193, 6551009, 4103759, 3772800, 2764980, 2276196]⟩,
⟨50208,99040588855,17826534366,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 91894547, 58450932, 58450932, 58450932, 110046556, 58450932, 58450932, 58450932, 110046556, 54685686, 47790154, 87271938, 87271938, 138773750, 166214115],[3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 4326930, 6908679, 6908679, 6908679, 3582310, 6908679, 6908679, 6908679, 3582310, 7401351, 8495057, 4560419, 4560419, 2801445, 2301092]⟩,
⟨47855,100053194863,18440593899,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 95059753, 60464211, 60464211, 60464211, 113836988, 60464211, 60464211, 60464211, 113836988, 56569275, 46742818, 87806126, 87954216, 138647394, 166486649],[3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 4170033, 6676558, 6676558, 6676558, 3450511, 6676558, 6676558, 6676558, 3450511, 7149756, 8693436, 4533437, 4525957, 2804220, 2296553]⟩,
⟨47901,99894237891,17277118597,0,0,0,0,[106137182, 106137182, 106137182, 106137182, 106137182, 106137182, 106137182, 106137182, 106655138, 106655138, 89062538, 56166782, 56649589, 56649589, 106655138, 56649589, 56649589, 56649589, 106655138, 52758239, 44821053, 86661483, 86661483, 138415542, 165603660],[3718245, 3718245, 3718245, 3718245, 3718245, 3718245, 3718245, 3718245, 3700235, 3700235, 4469975, 7201538, 7139423, 7139423, 3700235, 7139423, 7139423, 7139423, 3700235, 7676487, 9074474, 4593998, 4593998, 2809312, 2311258]⟩]
private theorem success : checkAll pk2_29_29_13_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_13_0 lg mn ≤ 95929426223234819 := by decide +kernel
theorem cert : Cert pk2_29_29_13_0 ![5000000000000,1490000000000,0,0] 95929426223234819 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_13_0 95929426223234819 ≤ 98208332080768339 := by decide +kernel
end pk2_29_29_13_0_v

namespace pk2_29_29_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506142757518,0,0,419242336],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![341958241598,95989532134,383996635,216233830],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1120704341],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8106146185,0,271966046],
![0,0,0,0],
![291506255276,335647624144,57774774514,2009250274],
![3027827669338,0,0,0],
![39858794782960,0,0,0],
![0,1144467704278,67159586548,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1505723446548,111967752732,20155951753,509515542]
  | some i => match i.val with
    | 1 => ![448875089306,121536831814,19210348759,401977079]
    | 3 => ![414177904920,121536849774,19210348759,437366520]
    | 4 => ![414177904920,121536849774,19210348759,437366520]
    | 5 => ![1414063684848,110542875979,19611884265,543871206]
    | 7 => ![1541862389670,112729650366,20639717053,495969912]
    | 9 => ![1387899990858,109523866098,22462048955,554215068]
    | 10 => ![1541110221408,112713796908,20629647017,496251954]
    | 12 => ![1327238383878,108655770714,22005231418,582450696]
    | 13 => ![1561969560588,113153564028,20908874653,488433510]
    | 15 => ![2080712014488,110542875979,19611884265,534850757]
    | 16 => ![2700777688968,142783882428,41822430253,361332198]
    | 17 => ![1735605847377,111364305984,19772800153,520244115]
    | 18 => ![1623303527878,112507892136,20498912058,499912506]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,121536051811,19209270340,140361184,2766584,103142248,3828346,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 107170390, 107170390, 101001717, 58985631, 58985631, 58985631, 107170390, 58985631, 58985631, 58985631, 107170390, 58985631, 39196622, 80968007, 85965629, 132401847, 160586905],[5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 3682319, 3682319, 3918837, 6847031, 6847031, 6847031, 3682319, 6847031, 6847031, 6847031, 3682319, 6847031, 10401654, 4932633, 4635386, 2941379, 2394806]⟩,
⟨67524,121536069771,19209270340,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 104303329, 104303329, 101001717, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 80359434, 85965629, 132298554, 160586905],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 3782011, 3782011, 3918837, 7041898, 7041898, 7041898, 3782011, 7041898, 7041898, 7041898, 3782011, 7041898, 10640934, 4969262, 4635386, 2943647, 2394806]⟩,
⟨67524,121536069771,19209270340,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 104303329, 104303329, 101001717, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 80359434, 85965629, 132298554, 160586905],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 3782011, 3782011, 3918837, 7041898, 7041898, 7041898, 3782011, 7041898, 7041898, 7041898, 3782011, 7041898, 10640934, 4969262, 4635386, 2943647, 2394806]⟩,
⟨52162,110542095976,19610862311,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 123431285, 123431285, 103071485, 65560191, 65560191, 65560191, 123431285, 65560191, 65560191, 65560191, 123431285, 61336988, 50523811, 86411775, 86411779, 133768421, 161033055],[3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3172819, 3172819, 3831338, 6137008, 6137008, 6137008, 3172819, 6137008, 6137008, 6137008, 3172819, 6575931, 8026369, 4608850, 4608850, 2911367, 2387376]⟩,
⟨53724,112728870363,20638690921,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 129775934, 129775934, 108369594, 68930135, 68930135, 68930135, 129775934, 68930135, 68930135, 68930135, 129775934, 64489850, 53677314, 87553811, 87553816, 134148876, 161852774],[3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 2999046, 2999046, 3640621, 5831111, 5831111, 5831111, 2999046, 5831111, 5831111, 5831111, 2999046, 6246897, 7545293, 4546182, 4546181, 2903012, 2373725]⟩,
⟨51492,109523086095,22461029971,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 141024897, 141024897, 117763058, 74904994, 74904994, 74904994, 141024897, 74904994, 74904994, 74904994, 141024897, 70079826, 49878209, 88560563, 89578629, 133690532, 161539205],[3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 2752008, 2752008, 3331531, 5346584, 5346584, 5346584, 2752008, 5346584, 5346584, 5346584, 2752008, 5729214, 8132080, 4495330, 4443907, 2913078, 2378947]⟩,
⟨54930,112713016905,20628623599,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 129713774, 129713774, 108317687, 68897119, 68897119, 68897119, 129713774, 68897119, 68897119, 68897119, 129713774, 64458961, 53658752, 87542622, 87542627, 134146637, 161851242],[3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3000411, 3000411, 3642426, 5834108, 5834108, 5834108, 3000411, 5834108, 5834108, 5834108, 3000411, 6250068, 7547942, 4546747, 4546746, 2903061, 2373750]⟩,
⟨51440,108654990711,22004205086,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 137927317, 137927317, 115408328, 73407232, 73407232, 73407232, 129133695, 73407232, 73407232, 73407232, 137927317, 68678545, 48381351, 86967597, 89071054, 133509942, 161415658],[3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 2820034, 2820034, 3397464, 5464324, 5464324, 5464324, 3013150, 5464324, 5464324, 5464324, 2820034, 5853948, 8391225, 4575791, 4469545, 2917044, 2381004]⟩,
⟨59598,113152784025,20907812665,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 131437400, 131437400, 109757004, 69812619, 69812619, 69812619, 131437400, 69812619, 69812619, 69812619, 131437400, 65315487, 54173467, 87852875, 87852880, 134208735, 161893725],[3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 2962559, 2962559, 3592378, 5751006, 5751006, 5751006, 2962559, 5751006, 5751006, 5751006, 2962559, 6162131, 7474469, 4531076, 4531076, 2901698, 2373043]⟩,
⟨49350,110542095976,19610874241,0,0,0,0,[118834108, 118834108, 118834108, 118834108, 118834108, 118834108, 118834108, 118834108, 123431285, 123431285, 103071485, 65560191, 65560191, 65560191, 123431285, 65560191, 65560191, 65560191, 123431285, 61336988, 66973705, 86411775, 86411779, 135753025, 161033055],[3301542, 3301542, 3301542, 3301542, 3301542, 3301542, 3301542, 3301542, 3172819, 3172819, 3831338, 6137008, 6137008, 6137008, 3172819, 6137008, 6137008, 6137008, 3172819, 6575931, 6008700, 4608850, 4608850, 2867783, 2387376]⟩,
⟨29424,142783102425,41821506023,0,0,0,0,[202924353, 202924353, 170456466, 170456466, 202924353, 170456466, 170456466, 202924353, 202924353, 202924353, 202924353, 138381654, 138381654, 138381654, 250671240, 138381654, 138381654, 138381654, 202924353, 129467498, 82274146, 111090159, 111090164, 137598953, 164213090],[1838276, 1838276, 2230441, 2230441, 1838276, 2230441, 2230441, 1838276, 1838276, 1838276, 1838276, 2810056, 2810056, 2810056, 1445062, 2810056, 2810056, 2810056, 1838276, 3005820, 4854947, 3546023, 3546022, 2827245, 2334417]⟩,
⟨50208,111363525981,19771782807,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 124424594, 124424594, 103900949, 66087784, 66087784, 66087784, 124424594, 66087784, 66087784, 66087784, 124424594, 61830595, 58458034, 86590570, 86590575, 134725648, 161211851],[3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3145007, 3145007, 3796272, 6089117, 6089117, 6089117, 3145007, 6089117, 6089117, 6089117, 3145007, 6519916, 6907860, 4598216, 4598216, 2890346, 2384399]⟩,
⟨47855,112507112133,20497904253,0,0,0,0,[126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 128906768, 128906768, 107643795, 68468480, 68468480, 68468480, 128906768, 68468480, 68468480, 68468480, 128906768, 64057933, 55686916, 87397361, 87397366, 134391325, 162018642],[3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3019504, 3019504, 3665858, 5873016, 5873016, 5873016, 3019504, 5873016, 5873016, 5873016, 3019504, 6291241, 7263275, 4554084, 4554084, 2897688, 2370962]⟩,
⟨54277,111966972729,20154894910,0,0,0,0,[124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 126789728, 126789728, 105875958, 67344019, 67344019, 67344019, 126789728, 67344019, 67344019, 67344019, 126789728, 63005907, 52785564, 87016294, 87016299, 134041291, 161637575],[3145153, 3145153, 3145153, 3145153, 3145153, 3145153, 3145153, 3145153, 3078782, 3078782, 3727329, 5975086, 5975086, 5975086, 3078782, 5975086, 5975086, 5975086, 3078782, 6399250, 7672587, 4573332, 4573331, 2905375, 2377309]⟩]
private theorem success : checkAll pk2_29_29_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_16_0 lg mn ≤ 101708954738013542 := by decide +kernel
theorem cert : Cert pk2_29_29_16_0 ![5000000000000,1490000000000,0,0] 101708954738013542 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_16_0 101708954738013542 ≤ 104033871830471618 := by decide +kernel
end pk2_29_29_16_0_v

namespace pk2_29_29_17_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506142757518,0,0,419242336],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![341958241598,95592144125,609696252,208333595],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1115904774],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7925699884,0,275321882],
![0,0,0,0],
![291506255276,336225458454,57549074897,2018594240],
![3027827669338,0,0,0],
![39858794782960,0,0,0],
![0,1144467704278,67249505714,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1394262462168,112743249229,19120429753,574834853]
  | some i => match i.val with
    | 1 => ![448875089306,121934219823,19120429753,401977079]
    | 3 => ![414177904920,121934237783,19120429753,437366520]
    | 4 => ![414177904920,121934237783,19120429753,437366520]
    | 5 => ![1414063684848,110531886919,19523956065,543871206]
    | 7 => ![1541862389670,112729650366,20639717053,495969912]
    | 9 => ![1387899990858,109523866098,22462048936,554215068]
    | 10 => ![1541110221408,112713796908,20629647031,496251954]
    | 12 => ![1327238383878,108655770714,22005231336,582450696]
    | 13 => ![1561969560588,113153564028,20908874653,488433510]
    | 15 => ![1800535938320,110531886919,19523956065,535044615]
    | 16 => ![2405592409638,140926332528,37502155365,361332198]
    | 17 => ![1477100555448,111364305984,19772800153,520244115]
    | 18 => ![1425809449818,110282961156,20653483508,539468694]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,121933439820,19119351334,140361184,2766584,103142248,3828346,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 107170390, 107170390, 101701616, 58985631, 58985631, 58985631, 107170390, 58985631, 58985631, 58985631, 107170390, 58985631, 39196622, 80968007, 85865719, 132401847, 160586905],[5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 3682319, 3682319, 3889249, 6847031, 6847031, 6847031, 3682319, 6847031, 6847031, 6847031, 3682319, 6847031, 10401654, 4932633, 4641329, 2941379, 2394806]⟩,
⟨67524,121933457780,19119351334,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 104303329, 104303329, 101701616, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 80359434, 85865719, 132298554, 160586905],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 3782011, 3782011, 3889249, 7041898, 7041898, 7041898, 3782011, 7041898, 7041898, 7041898, 3782011, 7041898, 10640934, 4969262, 4641329, 2943647, 2394806]⟩,
⟨67524,121933457780,19119351334,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 104303329, 104303329, 101701616, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 80359434, 85865719, 132298554, 160586905],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 3782011, 3782011, 3889249, 7041898, 7041898, 7041898, 3782011, 7041898, 7041898, 7041898, 3782011, 7041898, 10640934, 4969262, 4641329, 2943647, 2394806]⟩,
⟨52162,110531106916,19522934111,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 124281727, 124281727, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 50523811, 86314077, 86314081, 133768421, 161035267],[3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3149007, 3149007, 3801316, 6096005, 6096005, 6096005, 3149007, 6096005, 6096005, 6096005, 3149007, 6527205, 8026369, 4614661, 4614661, 2911367, 2387339]⟩,
⟨53724,112728870363,20638690921,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 131169141, 131169141, 109532994, 69670134, 69670134, 69670134, 131169141, 69670134, 69670134, 69670134, 131169141, 65182180, 53677314, 87553811, 87553816, 134148876, 161852774],[3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 2968450, 2968450, 3600168, 5763940, 5763940, 5763940, 2968450, 5763940, 5763940, 5763940, 2968450, 6175817, 7545293, 4546182, 4546181, 2903012, 2373725]⟩,
⟨51492,109523086095,22461029952,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 142418104, 142418104, 118926458, 75644993, 75644993, 75644993, 142418104, 75644993, 75644993, 75644993, 142418104, 70772156, 49878209, 88560563, 89578629, 133690532, 161539205],[3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 2721412, 2721412, 3298956, 5295393, 5295393, 5295393, 2721412, 5295393, 5295393, 5295393, 2721412, 5674098, 8132080, 4495330, 4443907, 2913078, 2378947]⟩,
⟨54930,112713016905,20628623613,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 131106981, 131106981, 109481087, 69637118, 69637118, 69637118, 131106981, 69637118, 69637118, 69637118, 131106981, 65151291, 53658752, 87542622, 87542627, 134146637, 161851242],[3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 2969815, 2969815, 3601972, 5766936, 5766936, 5766936, 2969815, 5766936, 5766936, 5766936, 2969815, 6178988, 7547942, 4546747, 4546746, 2903061, 2373750]⟩,
⟨51440,108654990711,22004205004,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 137927317, 137927317, 116571728, 74147230, 74147230, 74147230, 137927317, 74147230, 74147230, 74147230, 137927317, 69370875, 48381351, 86967597, 89071054, 133509942, 161415658],[3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 2820034, 2820034, 3364889, 5405413, 5405413, 5405413, 2820034, 5405413, 5405413, 5405413, 2820034, 5791104, 8391225, 4575791, 4469545, 2917044, 2381004]⟩,
⟨59598,113152784025,20907812665,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 132830607, 132830607, 110920404, 70552617, 70552617, 70552617, 132830607, 70552617, 70552617, 70552617, 132830607, 66007817, 54173467, 87852875, 87852880, 134208735, 161893725],[3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 2931963, 2931963, 3551925, 5691575, 5691575, 5691575, 2931963, 5691575, 5691575, 5691575, 2931963, 6096376, 7474469, 4531076, 4531076, 2901698, 2373043]⟩,
⟨49350,110531106916,19522946041,0,0,0,0,[118791342, 118791342, 118791342, 118791342, 118791342, 118791342, 118791342, 118791342, 124281727, 124281727, 103781648, 66011901, 66011901, 66011901, 124281727, 66011901, 66011901, 66011901, 124281727, 61759600, 60060218, 86314077, 86314081, 134918944, 161035267],[3302739, 3302739, 3302739, 3302739, 3302739, 3302739, 3302739, 3302739, 3149007, 3149007, 3801316, 6096005, 6096005, 6096005, 3149007, 6096005, 6096005, 6096005, 3149007, 6527205, 6723136, 4614661, 4614661, 2886101, 2387339]⟩,
⟨29424,140925552525,37501231135,0,0,0,0,[198776420, 170456466, 198776420, 198776420, 198776420, 198776420, 198776420, 198776420, 202924353, 202924353, 196452778, 124956816, 124956816, 124956816, 227032762, 124956816, 124956816, 124956816, 170456466, 116907451, 74990295, 106289854, 106289858, 136720190, 163611898],[1888377, 2230441, 1888377, 1888377, 1888377, 1888377, 1888377, 1888377, 1838276, 1838276, 1916443, 3130104, 3130104, 3130104, 1639734, 3130104, 3130104, 3130104, 2230441, 3355489, 5340684, 3712937, 3712937, 2846543, 2344429]⟩,
⟨50208,111363525981,19771782807,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 125817801, 125817801, 105064349, 66827783, 66827783, 66827783, 125817801, 66827783, 66827783, 66827783, 125817801, 62522926, 52079281, 86590570, 86590575, 133956081, 161311761],[3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3105996, 3105996, 3755549, 6021946, 6021946, 6021946, 3105996, 6021946, 6021946, 6021946, 3105996, 6448837, 7781274, 4598216, 4598216, 2907246, 2382735]⟩,
⟨47855,110282181153,20652475703,0,0,0,0,[117816006, 117816006, 117816006, 117816006, 117816006, 117816006, 117816006, 117816006, 131254120, 131254120, 109603956, 69715270, 69715270, 69715270, 131254120, 69715270, 69715270, 69715270, 131254120, 65224409, 50813645, 87569107, 87569112, 133803388, 161616413],[3330049, 3330049, 3330049, 3330049, 3330049, 3330049, 3330049, 3330049, 2966584, 2966584, 3597700, 5759842, 5759842, 5759842, 2966584, 5759842, 5759842, 5759842, 2966584, 6171482, 7980700, 4545409, 4545409, 2910599, 2377661]⟩,
⟨47901,112742469226,19119406384,0,0,0,0,[115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 121790824, 121790824, 101701616, 64688864, 64688864, 64688864, 121790824, 64688864, 64688864, 64688864, 121790824, 60521790, 50035206, 85865714, 85865719, 133709473, 160586905],[3403039, 3403039, 3403039, 3403039, 3403039, 3403039, 3403039, 3403039, 3218753, 3218753, 3889249, 6226465, 6226465, 6226465, 3218753, 6226465, 6226465, 6226465, 3218753, 6669919, 8104900, 4641329, 4641329, 2912662, 2394806]⟩]
private theorem success : checkAll pk2_29_29_17_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_17_0 lg mn ≤ 100214223871475865 := by decide +kernel
theorem cert : Cert pk2_29_29_17_0 ![5000000000000,1490000000000,0,0] 100214223871475865 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_17_0 100214223871475865 ≤ 102493129729009385 := by decide +kernel
end pk2_29_29_17_0_v

namespace pk2_29_29_1_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506142757518,0,0,419242336],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![341958241598,95820924194,452916384,213785078],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1126150705],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8106146184,0,276647934],
![0,0,0,0],
![291506255276,385819096870,61852932487,1789058400],
![4190697935408,0,0,0],
![40395015745230,0,0,0],
![0,1069722230361,67565740171,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1394262462168,112743160336,19172196918,569918884]
  | some i => match i.val with
    | 1 => ![448875089306,121705439757,19172196858,401976953]
    | 3 => ![414177904920,121705457714,19172196858,437366520]
    | 4 => ![414177904920,121705457714,19172196858,437366520]
    | 5 => ![1414063684848,110711723516,19542964458,543871206]
    | 7 => ![1541862389670,112729650366,20639717019,495969912]
    | 9 => ![1387899990858,109523866098,22462049369,554215068]
    | 10 => ![1541110221408,112713796908,20629647048,496251954]
    | 12 => ![1327238383878,108656172821,22005231402,582450696]
    | 13 => ![1561969560588,113153564028,20908874369,488433510]
    | 15 => ![1799966669598,110711723516,19542964458,531853089]
    | 16 => ![2399684088648,140707703064,37576979860,361332198]
    | 17 => ![1477100555448,111364305984,19772800158,520243989]
    | 18 => ![1425809449818,110282961156,20653483499,539468694]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,121704659754,19171118439,140361184,2766584,103142248,3828346,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 107170390, 107170390, 101160314, 58985631, 58985631, 58985631, 107170390, 58985631, 58985631, 58985631, 107170390, 58985631, 39196622, 84937980, 90531085, 137460021, 165603660],[5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 3682319, 3682319, 3912132, 6847031, 6847031, 6847031, 3682319, 6847031, 6847031, 6847031, 3682319, 6847031, 10401654, 4696508, 4395799, 2830296, 2311258]⟩,
⟨67524,121704677711,19171118439,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 104303329, 104303329, 101160314, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 84428028, 90531085, 137356728, 165603660],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 3782011, 3782011, 3912132, 7041898, 7041898, 7041898, 3782011, 7041898, 7041898, 7041898, 3782011, 7041898, 10640934, 4726839, 4395799, 2832564, 2311258]⟩,
⟨67524,121704677711,19171118439,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 104303329, 104303329, 101160314, 57407626, 57407626, 57407626, 104303329, 57407626, 57407626, 57407626, 104303329, 57407626, 38340451, 84428028, 90531085, 137356728, 165603660],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 3782011, 3782011, 3912132, 7041898, 7041898, 7041898, 3782011, 7041898, 7041898, 7041898, 3782011, 7041898, 10640934, 4726839, 4395799, 2832564, 2311258]⟩,
⟨52162,110710943513,19541942504,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 123431285, 123431285, 103071485, 65560191, 65560191, 65560191, 123431285, 65560191, 65560191, 65560191, 123431285, 61336988, 50523811, 90943049, 90943049, 138826595, 166015624],[3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3172819, 3172819, 3831338, 6137008, 6137008, 6137008, 3172819, 6137008, 6137008, 6137008, 3172819, 6575931, 8026369, 4374990, 4374990, 2800285, 2304398]⟩,
⟨53724,112728870363,20638690887,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 130201364, 130201364, 108724850, 69156102, 69156102, 69156102, 130201364, 69156102, 69156102, 69156102, 130201364, 64701261, 53677314, 92161663, 92161663, 139207050, 166869529],[3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 2989703, 2989703, 3628268, 5810599, 5810599, 5810599, 2989703, 5810599, 5810599, 5810599, 2989703, 6225192, 7545293, 4313438, 4313438, 2791930, 2290177]⟩,
⟨51492,109523086095,22461030385,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 141450328, 141450328, 118118315, 75130961, 75130961, 75130961, 141450328, 75130961, 75130961, 75130961, 141450328, 70291236, 49878209, 91300150, 94186477, 138748706, 166555960],[3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 2742665, 2742665, 3321584, 5330953, 5330953, 5330953, 2742665, 5330953, 5330953, 5330953, 2742665, 5712384, 8132080, 4356953, 4211164, 2801995, 2295399]⟩,
⟨54930,112713016905,20628623630,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 130139204, 130139204, 108672944, 69123085, 69123085, 69123085, 130139204, 69123085, 69123085, 69123085, 130139204, 64670371, 53658752, 92150474, 92150474, 139204811, 166867997],[3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 2991068, 2991068, 3630073, 5813596, 5813596, 5813596, 2991068, 5813596, 5813596, 5813596, 2991068, 6228363, 7547942, 4314003, 4314003, 2791979, 2290202]⟩,
⟨51440,108655392818,22004205070,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 137927317, 137927317, 115763585, 73633198, 73633198, 73633198, 137927317, 73633198, 73633198, 73633198, 137927317, 68889955, 48381351, 90408591, 93678901, 138568116, 166432413],[3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 2820034, 2820034, 3387517, 5446335, 5446335, 5446335, 2820034, 5446335, 5446335, 5446335, 2820034, 5834758, 8391225, 4401986, 4236802, 2805961, 2297457]⟩,
⟨59598,113152784025,20907812381,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 131862830, 131862830, 110112260, 70038585, 70038585, 70038585, 131862830, 70038585, 70038585, 70038585, 131862830, 65526897, 54173467, 92460727, 92460727, 139266909, 166910480],[3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 2953216, 2953216, 3580026, 5732497, 5732497, 5732497, 2953216, 5732497, 5732497, 5732497, 2953216, 6140426, 7474469, 4298332, 4298332, 2790615, 2289495]⟩,
⟨49350,110710943513,19541954434,0,0,0,0,[119494951, 119494951, 119494951, 119494951, 119494951, 119494951, 119494951, 119494951, 123431285, 123431285, 103071485, 65560191, 65560191, 65560191, 123431285, 65560191, 65560191, 65560191, 123431285, 61336988, 60046171, 90943049, 90943049, 139975423, 166015624],[3283038, 3283038, 3283038, 3283038, 3283038, 3283038, 3283038, 3283038, 3172819, 3172819, 3831338, 6137008, 6137008, 6137008, 3172819, 6137008, 6137008, 6137008, 3172819, 6575931, 6724756, 4374990, 4374990, 2775055, 2304398]⟩,
⟨29424,140706923061,37576055630,0,0,0,0,[198288213, 170456466, 198288213, 198288213, 198288213, 198288213, 198288213, 198288213, 202924353, 226544554, 170456466, 124688111, 124688111, 124688111, 226544554, 124688111, 124688111, 124688111, 202924353, 116656055, 74844505, 106170581, 110980844, 141760775, 168616620],[1894274, 2230441, 1894274, 1894274, 1894274, 1894274, 1894274, 1894274, 1838276, 1643755, 2230441, 3137628, 3137628, 3137628, 1643755, 3137628, 3137628, 3137628, 1838276, 3362528, 5350769, 3717084, 3549824, 2735847, 2261081]⟩,
⟨50208,111363525981,19771782812,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 124850024, 124850024, 104256206, 66313750, 66313750, 66313750, 124850024, 66313750, 66313750, 66313750, 124850024, 62042006, 52079281, 91198422, 91198422, 139014255, 166270997],[3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3133094, 3133094, 3783650, 6068606, 6068606, 6068606, 3133094, 6068606, 6068606, 6068606, 3133094, 6498211, 7781274, 4362091, 4362091, 2796164, 2300145]⟩,
⟨47855,110282181153,20652475694,0,0,0,0,[117816006, 117816006, 117816006, 117816006, 117816006, 117816006, 117816006, 117816006, 130286343, 130286343, 108795812, 69201238, 69201238, 69201238, 130286343, 69201238, 69201238, 69201238, 130286343, 64743489, 50813645, 91857315, 92176959, 138861562, 166633168],[3330049, 3330049, 3330049, 3330049, 3330049, 3330049, 3330049, 3330049, 2987837, 2987837, 3625801, 5806502, 5806502, 5806502, 2987837, 5806502, 5806502, 5806502, 2987837, 6220857, 7980700, 4328810, 4312665, 2799517, 2294113]⟩,
⟨47901,112742380333,19171173549,0,0,0,0,[115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 121142599, 121142599, 101160314, 64344560, 64344560, 64344560, 121142599, 64344560, 64344560, 64344560, 121142599, 60199665, 50035206, 90531085, 90531085, 138767647, 165603660],[3403039, 3403039, 3403039, 3403039, 3403039, 3403039, 3403039, 3403039, 3236903, 3236903, 3912132, 6261814, 6261814, 6261814, 3236903, 6261814, 6261814, 6261814, 3236903, 6707058, 8104900, 4395799, 4395799, 2801579, 2311258]⟩]
private theorem success : checkAll pk2_29_29_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_1_0 lg mn ≤ 102052388854464688 := by decide +kernel
theorem cert : Cert pk2_29_29_1_0 ![5000000000000,1490000000000,0,0] 102052388854464688 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_1_0 102052388854464688 ≤ 104331294711998208 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227845433640,0,0,516535113],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![522469938200,109716915763,1953094264,172044263],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1206582466],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8305563730,0,224235615],
![0,0,0,0],
![389291882552,333665896426,58827197941,1917999370],
![3027827669338,0,0,0],
![39858794782960,0,0,0],
![0,1145370773264,66401106439,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1070207478090,100699171149,18444010312,558899784]
  | some i => match i.val with
    | 1 => ![448875089306,129770339369,17347308097,401977079]
    | 3 => ![414177904920,119855218660,19590856897,437366705]
    | 4 => ![414177904920,129770339369,17347308097,437366705]
    | 5 => ![1000409411010,98500963597,17601772297,614603792]
    | 7 => ![1080879674700,100361252442,18627934756,552504510]
    | 9 => ![982779510570,97573249946,18639871974,631156592]
    | 10 => ![1081006480536,100364851066,18630121297,552428370]
    | 12 => ![948615112200,96815450422,18042786284,663232592]
    | 13 => ![1112524087000,101463003874,20130705122,537029946]
    | 15 => ![1625078396130,98500963597,17601772297,591739292]
    | 16 => ![2111627731424,137816860676,34585030209,297801468]
    | 17 => ![1333279425510,99041368858,17827551749,580335392]
    | 18 => ![1296001477350,100053974866,18441601897,558983538]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129769559366,17346229678,140361184,2766584,103142248,3828346,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 119138225, 119138225, 99486559, 54538404, 54538404, 54538404, 119138225, 54538404, 54538404, 54538404, 119138225, 54538404, 39196622, 80968007, 86808385, 132401847, 160586905],[5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 3293026, 3293026, 3982890, 7422375, 7422375, 7422375, 3293026, 7422375, 7422375, 7422375, 3293026, 7422375, 10401654, 4932633, 4585261, 2941379, 2394806]⟩,
⟨67524,119854438657,19589778478,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 123882262, 123882262, 111051243, 52960399, 52960399, 52960399, 123882262, 52960399, 52960399, 52960399, 123882262, 52960399, 38340451, 80359434, 89301217, 132298554, 160586905],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 3160192, 3160192, 3547376, 7647630, 7647630, 7647630, 3160192, 7647630, 7647630, 7647630, 3160192, 7647630, 10640934, 4969262, 4457920, 2943647, 2394806]⟩,
⟨67524,129769559366,17346229678,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 119138225, 119138225, 99486559, 52960399, 52960399, 52960399, 119138225, 52960399, 52960399, 52960399, 119138225, 52960399, 38340451, 80359434, 86808385, 132298554, 160586905],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 3293026, 3293026, 3982890, 7647630, 7647630, 7647630, 3293026, 7647630, 7647630, 7647630, 3293026, 7647630, 10640934, 4969262, 4585261, 2943647, 2394806]⟩,
⟨52162,98500183594,17600750343,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 120708992, 120708992, 100798230, 64114242, 64114242, 64114242, 120708992, 64114242, 64114242, 64114242, 120708992, 59984184, 47183812, 86645364, 87091123, 133365465, 160869643],[3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3249044, 3249044, 3927439, 6285460, 6285460, 6285460, 3249044, 6285460, 6285460, 6285460, 3249044, 6731902, 8609906, 4594957, 4569552, 2920217, 2390098]⟩,
⟨53724,100360472439,18626908624,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 127043329, 127043329, 106087729, 67478710, 67478710, 67478710, 127043329, 67478710, 67478710, 67478710, 127043329, 63131922, 49169457, 88056776, 88231303, 133605024, 161480706],[3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3071681, 3071681, 3719965, 5962860, 5962860, 5962860, 3071681, 5962860, 5962860, 5962860, 3071681, 6386312, 8254783, 4520777, 4511961, 2914956, 2379921]⟩,
⟨51492,97572469943,18638852990,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 127117016, 127117016, 106149261, 67517849, 67517849, 67517849, 127117016, 67517849, 67517849, 67517849, 127117016, 63168539, 46748785, 86336144, 88244567, 133312981, 161280909],[3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3069618, 3069618, 3717825, 5959307, 5959307, 5959307, 3069618, 5959307, 5959307, 5959307, 3069618, 6382553, 8692306, 4613349, 4511291, 2921369, 2383248]⟩,
⟨54930,100364071063,18629097879,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 127056825, 127056825, 106098998, 67485879, 67485879, 67485879, 127056825, 67485879, 67485879, 67485879, 127056825, 63138629, 49172587, 88059001, 88233733, 133605401, 161480964],[3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3071303, 3071303, 3719573, 5962209, 5962209, 5962209, 3071303, 5962209, 5962209, 5962209, 3071303, 6385624, 8254242, 4520664, 4511839, 2914947, 2379917]⟩,
⟨51440,96814670419,18041759952,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 123431302, 123431302, 103071499, 65560191, 65560191, 65560191, 123431302, 65560191, 65560191, 65560191, 123431302, 61336988, 45905761, 85736916, 87581138, 133211274, 161211328],[3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3172819, 3172819, 3831337, 6137008, 6137008, 6137008, 3172819, 6137008, 6137008, 6137008, 3172819, 6575931, 8851986, 4648989, 4544801, 2923603, 2384407]⟩,
⟨59598,101462223871,20129643134,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 136319690, 136319690, 113833968, 72405826, 72405826, 72405826, 136319690, 72405826, 72405826, 72405826, 136319690, 67741647, 49950299, 88611805, 89901048, 133699229, 161545155],[3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 2855339, 2855339, 3450616, 5544044, 5544044, 5544044, 2855339, 5544044, 5544044, 5544044, 2855339, 5938992, 8119600, 4492742, 4427622, 2912887, 2378848]⟩,
⟨49350,98500183594,17600762273,0,0,0,0,[108022021, 108022021, 108022021, 108022021, 108022021, 108022021, 108022021, 108022021, 120708992, 120708992, 100798230, 64114242, 64114242, 64114242, 120708992, 64114242, 64114242, 64114242, 120708992, 59984184, 62597841, 87091118, 87091123, 135225097, 160869643],[3652707, 3652707, 3652707, 3652707, 3652707, 3652707, 3652707, 3652707, 3249044, 3249044, 3927439, 6285460, 6285460, 6285460, 3249044, 6285460, 6285460, 6285460, 3249044, 6731902, 6441145, 4569552, 4569552, 2879377, 2390098]⟩,
⟨29424,137816080673,34584105979,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 225543917, 202924353, 188340796, 119797055, 119797055, 119797055, 202924353, 119797055, 119797055, 119797055, 202924353, 112080067, 74603699, 105961405, 105961409, 136673548, 163579989],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1651995, 1838276, 2014424, 3274579, 3274579, 3274579, 1838276, 3274579, 3274579, 3274579, 1838276, 3511602, 5369075, 3724357, 3724357, 2847568, 2344960]⟩,
⟨50208,99040588855,17826534403,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 122102693, 122102693, 101962043, 64854504, 64854504, 64854504, 122102693, 64854504, 64854504, 64854504, 122102693, 60287598, 55397551, 87341984, 87341989, 134356415, 161120509],[3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3210020, 3210020, 3878239, 6209459, 6209459, 6209459, 3210020, 6209459, 6209459, 6209459, 3210020, 6696920, 7300503, 4556881, 4556881, 2898454, 2385920]⟩,
⟨47855,100053194863,18440594092,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 125893125, 125893125, 105127249, 66867782, 66867782, 66867782, 125893125, 66867782, 66867782, 66867782, 125893125, 62560348, 54477698, 88024262, 88024267, 134245439, 161802787],[3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3103887, 3103887, 3753362, 6018315, 6018315, 6018315, 3103887, 6018315, 6018315, 6018315, 3103887, 6444994, 7431041, 4522419, 4522419, 2900891, 2374557]⟩,
⟨54277,100698391146,18442953469,0,0,0,0,[113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 125907993, 125907993, 105139664, 66875679, 66875679, 66875679, 125907993, 66875679, 66875679, 66875679, 125907993, 62567737, 48906115, 87869591, 88026943, 133573253, 161458970],[3449994, 3449994, 3449994, 3449994, 3449994, 3449994, 3449994, 3449994, 3103471, 3103471, 3752931, 6017598, 6017598, 6017598, 3103471, 6017598, 6017598, 6017598, 3103471, 6444236, 8300375, 4530231, 4522284, 2915653, 2380283]⟩]
private theorem success : checkAll pk2_29_29_20_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_20_0 lg mn ≤ 96269787490874358 := by decide +kernel
theorem cert : Cert pk2_29_29_20_0 ![5000000000000,1490000000000,0,0] 96269787490874358 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_20_0 96269787490874358 ≤ 98594704583332434 := by decide +kernel
end pk2_29_29_20_0_v

namespace pk2_29_29_21_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227845433640,0,0,516535113],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![522469938200,108502257517,2362953812,154918132],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1223708597],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8145799544,0,180643660],
![0,0,0,0],
![389291882552,335040318858,58362708473,1964350698],
![3027827669338,0,0,0],
![39858794782960,0,0,0],
![0,1145370773264,66536990496,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![984498110956,99895106787,17266053698,626783519]
  | some i => match i.val with
    | 1 => ![448875089306,130129433218,17266053698,401976795]
    | 3 => ![414177904920,120187638872,19515638417,437366705]
    | 4 => ![414177904920,130129433218,17266053698,437366705]
    | 5 => ![1000409411010,98365196542,17545232916,611844419]
    | 7 => ![1080879674700,100361252442,18627934740,552504510]
    | 9 => ![982779510570,97573249946,18639871948,628397219]
    | 10 => ![1081006480536,100364851066,18630121217,552428451]
    | 12 => ![948615112200,96815450422,18042786617,660473219]
    | 13 => ![1112524087000,105992921269,19173296417,537029946]
    | 15 => ![1391269038374,98365196542,17545232929,594595149]
    | 16 => ![1874182198020,131908247738,30881515217,321864786]
    | 17 => ![1036665856860,99041368858,17827551919,580335419]
    | 18 => ![1075565242590,100053974866,18441601817,558983538]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130128653215,17264975279,140361184,2766584,103142248,3828346,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 121166654, 121166654, 101180401, 54538404, 54538404, 54538404, 121166654, 54538404, 54538404, 54538404, 121166654, 54538404, 39196622, 80968007, 86657402, 132401847, 160586905],[5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 3236230, 3236230, 3911283, 7422375, 7422375, 7422375, 3236230, 7422375, 7422375, 7422375, 3236230, 7422375, 10401654, 4932633, 4594241, 2941379, 2394806]⟩,
⟨67524,120186858869,19514559998,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 123882262, 123882262, 112776197, 52960399, 52960399, 52960399, 123882262, 52960399, 52960399, 52960399, 123882262, 52960399, 38340451, 80359434, 89156941, 132298554, 160586905],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 3160192, 3160192, 3487396, 7647630, 7647630, 7647630, 3160192, 7647630, 7647630, 7647630, 3160192, 7647630, 10640934, 4969262, 4465207, 2943647, 2394806]⟩,
⟨67524,130128653215,17264975279,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 121166654, 121166654, 101180401, 52960399, 52960399, 52960399, 121166654, 52960399, 52960399, 52960399, 121166654, 52960399, 38340451, 80359434, 86657402, 132298554, 160586905],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 3236230, 3236230, 3911283, 7647630, 7647630, 7647630, 3236230, 7647630, 7647630, 7647630, 3236230, 7647630, 10640934, 4969262, 4594241, 2943647, 2394806]⟩,
⟨52162,98364416539,17544210962,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 122889982, 122889982, 102619469, 65272670, 65272670, 65272670, 122889982, 65272670, 65272670, 65272670, 122889982, 61067989, 47183812, 86645364, 86967601, 133365465, 160897104],[3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3187976, 3187976, 3850447, 6166527, 6166527, 6166527, 3187976, 6166527, 6166527, 6166527, 3187976, 6606945, 8609906, 4594957, 4575791, 2920217, 2389640]⟩,
⟨53724,100360472439,18626908608,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 129573327, 129573327, 108200407, 68822512, 68822512, 68822512, 129573327, 68822512, 68822512, 68822512, 129573327, 64389160, 49169457, 88056776, 88170603, 133605024, 161480706],[3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3003496, 3003496, 3646504, 5840880, 5840880, 5840880, 3003496, 5840880, 5840880, 5840880, 3003496, 6257235, 8254783, 4520777, 4515027, 2914956, 2379921]⟩,
⟨51492,97572469943,18638852964,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 129647013, 129647013, 108261939, 68457768, 68457768, 68457768, 129647013, 68457768, 68457768, 68457768, 129647013, 64425777, 46748785, 86336144, 88183867, 133312981, 161280909],[3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3001877, 3001877, 3644364, 5873989, 5873989, 5873989, 3001877, 5873989, 5873989, 5873989, 3001877, 6253475, 8692306, 4613349, 4514357, 2921369, 2383248]⟩,
⟨54930,100364071063,18629097799,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 129586823, 129586823, 108211676, 68829680, 68829680, 68829680, 129586823, 68829680, 68829680, 68829680, 129586823, 64395867, 49172587, 88059001, 88173033, 133605401, 161480964],[3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3003199, 3003199, 3646112, 5840229, 5840229, 5840229, 3003199, 5840229, 5840229, 5840229, 3003199, 6256546, 8254242, 4520664, 4514904, 2914947, 2379917]⟩,
⟨51440,96814670419,18041760285,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 125961299, 125961299, 105184177, 66903993, 66903993, 66903993, 125961299, 66903993, 66903993, 66903993, 125961299, 62594226, 45905761, 85736916, 87520439, 133211274, 161211328],[3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3101978, 3101978, 3751383, 6015028, 6015028, 6015028, 3101978, 6015028, 6015028, 6015028, 3101978, 6441516, 8851986, 4648989, 4547867, 2923603, 2384407]⟩,
⟨59598,105992141266,19172234429,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 132939755, 132939755, 111011548, 70610582, 70610582, 70610582, 132939755, 70610582, 70610582, 70610582, 132939755, 66062048, 49950299, 88611805, 88776561, 133699229, 161545155],[3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 2929566, 2929566, 3548756, 5686961, 5686961, 5686961, 2929566, 5686961, 5686961, 5686961, 2929566, 6091453, 8119600, 4492742, 4484420, 2912887, 2378848]⟩,
⟨49350,98364416539,17544222905,0,0,0,0,[107515042, 107515042, 107515042, 107515042, 107515042, 107515042, 107515042, 107515042, 122889982, 122889982, 102619469, 65272670, 65272670, 65272670, 122889982, 65272670, 65272670, 65272670, 122889982, 61067989, 56828476, 86967597, 86967601, 134529049, 160897104],[3670335, 3670335, 3670335, 3670335, 3670335, 3670335, 3670335, 3670335, 3187976, 3187976, 3850447, 6166527, 6166527, 6166527, 3187976, 6166527, 6166527, 6166527, 3187976, 6606945, 7116408, 4575791, 4575791, 2894663, 2389640]⟩,
⟨29424,131907467735,30880590987,0,0,0,0,[190626576, 190626576, 190626576, 190626576, 190626576, 190626576, 190626576, 190626576, 205212711, 202924353, 170456466, 108998185, 108998185, 108998185, 205212711, 108998185, 108998185, 108998185, 202924353, 101976829, 68744607, 101785688, 101785693, 135966676, 163096393],[1986815, 1986815, 1986815, 1986815, 1986815, 1986815, 1986815, 1986815, 1819430, 1838276, 2230441, 3618764, 3618764, 3618764, 1819430, 3618764, 3618764, 3618764, 1838276, 3877614, 5847952, 3885695, 3885695, 2863091, 2353014]⟩,
⟨50208,99040588855,17826534573,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 124632691, 124632691, 104074721, 66198305, 66198305, 66198305, 124632691, 66198305, 66198305, 66198305, 124632691, 61933997, 48078456, 87281284, 87281289, 133473400, 161210792],[3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3139180, 3139180, 3789960, 6079085, 6079085, 6079085, 3139180, 6079085, 6079085, 6079085, 3139180, 6509300, 8443664, 4559947, 4559947, 2917846, 2384416]⟩,
⟨47855,100053194863,18440594012,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 128423123, 128423123, 107239927, 68211584, 68211584, 68211584, 128423123, 68211584, 68211584, 68211584, 128423123, 63817586, 49038318, 87963562, 87963567, 133589203, 161469882],[3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3033047, 3033047, 3679901, 5896335, 5896335, 5896335, 3033047, 5896335, 5896335, 5896335, 3033047, 6315917, 8277487, 4525485, 4525485, 2915303, 2380101]⟩,
⟨47901,99894326784,17265030329,0,0,0,0,[104733840, 104733840, 104733840, 104733840, 104733840, 104733840, 104733840, 104733840, 121166654, 121166654, 101180401, 64357328, 64357328, 64357328, 121166654, 64357328, 64357328, 64357328, 121166654, 60211611, 46791193, 86366288, 86657402, 133318097, 160586905],[3767042, 3767042, 3767042, 3767042, 3767042, 3767042, 3767042, 3767042, 3236230, 3236230, 3911283, 6260503, 6260503, 6260503, 3236230, 6260503, 6260503, 6260503, 3236230, 6705681, 8684273, 4611556, 4594241, 2921257, 2394806]⟩]
private theorem success : checkAll pk2_29_29_21_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_21_0 lg mn ≤ 95150478446056455 := by decide +kernel
theorem cert : Cert pk2_29_29_21_0 ![5000000000000,1490000000000,0,0] 95150478446056455 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_21_0 95150478446056455 ≤ 97429384303589975 := by decide +kernel
end pk2_29_29_21_0_v

namespace pk2_29_29_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506142757518,0,0,419242336],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![16896777325,64809623603,0,232467254],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1142461471],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11136299462,0,274923736],
![0,0,0,0],
![523534410279,364207239812,52602005188,2298805622],
![2815983037474,0,0,0],
![40163672724094,0,0,0],
![0,1144057843864,72423455798,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1505723446548,111967752732,20155951726,509515542]
  | some i => match i.val with
    | 1 => ![448875089306,120242406541,19503245414,401976920]
    | 3 => ![414177926586,120242420953,19503245414,437366687]
    | 4 => ![414177926586,120242420953,19503245414,437366687]
    | 5 => ![1414063684848,111327498854,19761658126,543871206]
    | 7 => ![1541862389670,112729650366,20639717026,495969912]
    | 9 => ![1387899990858,109523866098,22462049114,554215068]
    | 10 => ![1541110221408,112713796908,20629647314,496251954]
    | 12 => ![1327238383878,108655770714,22005231614,582450696]
    | 13 => ![1561969560588,113153564028,20908874626,488433510]
    | 15 => ![2076226373224,111327498854,19761658126,520907223]
    | 16 => ![2470201003128,142783882428,44742543802,361332198]
    | 17 => ![1735605847377,111364305984,19772800126,520243923]
    | 18 => ![1698669142818,112507892136,20498912414,499912506]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,120241626538,19502166995,140361184,2766584,103142248,3828346,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 80310246, 80310246, 80310246, 57326565, 57326565, 57326565, 80310246, 57326565, 57326565, 57326565, 80310246, 54823702, 36900977, 75620584, 80116885, 132401847, 160586905],[5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 4972665, 4972665, 4972665, 7052327, 7052327, 7052327, 4972665, 7052327, 7052327, 7052327, 4972665, 7381650, 11063389, 5297082, 4986041, 2941379, 2394806]⟩,
⟨67524,120241640950,19502166995,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 77443185, 77443185, 77443185, 55280018, 55280018, 55280018, 77443185, 55280018, 55280018, 55280018, 77443185, 52866506, 36044806, 75012012, 80116885, 132298554, 160586905],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5171000, 5171000, 5171000, 7316512, 7316512, 7316512, 5171000, 7316512, 7316512, 7316512, 5171000, 7661033, 11330475, 5339181, 4986041, 2943647, 2394806]⟩,
⟨67524,120241640950,19502166995,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 77443185, 77443185, 77443185, 55280018, 55280018, 55280018, 77443185, 55280018, 55280018, 55280018, 77443185, 52866506, 36044806, 75012012, 80116885, 132298554, 160586905],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5171000, 5171000, 5171000, 7316512, 7316512, 7316512, 5171000, 7316512, 7316512, 7316512, 5171000, 7661033, 11330475, 5339181, 4986041, 2943647, 2394806]⟩,
⟨52162,111326718851,19760636172,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 118241637, 118241637, 101864151, 64792264, 64792264, 64792264, 118241637, 64792264, 64792264, 64792264, 118241637, 60618526, 48228166, 80404006, 80404010, 133768421, 160874030],[3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3318131, 3318131, 3882378, 6215849, 6215849, 6215849, 3318131, 6215849, 6215849, 6215849, 3318131, 6658766, 8417745, 4966179, 4966178, 2911367, 2390025]⟩,
⟨53724,112728870363,20638690894,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 106390230, 67671146, 67671146, 67671146, 127405584, 67671146, 67671146, 67671146, 127405584, 63311960, 51381669, 81379627, 81379631, 134148876, 161849651],[3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3709446, 5945392, 5945392, 5945392, 3061538, 5945392, 5945392, 5945392, 3061538, 6367828, 7891197, 4908151, 4908151, 2903012, 2373777]⟩,
⟨51492,109523086095,22461030130,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 116079705, 116079705, 115783694, 73646005, 73646005, 73646005, 116079705, 73646005, 73646005, 73646005, 116079705, 68901935, 47582564, 83213141, 83404445, 133690532, 161539205],[3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3378666, 3378666, 3386954, 5445315, 5445315, 5445315, 3378666, 5445315, 5445315, 5445315, 3378666, 5833671, 8534377, 4799098, 4787719, 2913078, 2378947]⟩,
⟨54930,112713016905,20628623896,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 106338323, 67638130, 67638130, 67638130, 127343424, 67638130, 67638130, 67638130, 127343424, 63281070, 51363107, 81368438, 81368443, 134146637, 161838462],[3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3711251, 5948389, 5948389, 5948389, 3063279, 5948389, 5948389, 5948389, 3063279, 6371000, 7894122, 4908816, 4908816, 2903061, 2373963]⟩,
⟨51440,108654990711,22004205282,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 111067173, 111067173, 111067173, 72148243, 72148243, 72148243, 111067173, 72148243, 72148243, 72148243, 111067173, 67500654, 46085706, 82149162, 82896870, 133509942, 161415658],[3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3546822, 3546822, 3546822, 5564550, 5564550, 5564550, 3546822, 5564550, 5564550, 5564550, 3546822, 5960868, 8817902, 4862381, 4817909, 2917044, 2381004]⟩,
⟨59598,113152784025,20907812638,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 107777640, 68553630, 68553630, 68553630, 129067050, 68553630, 68553630, 68553630, 129067050, 64137596, 51877822, 81678691, 81678695, 134208735, 161893725],[3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3661204, 5865287, 5865287, 5865287, 3015017, 5865287, 5865287, 5865287, 3015017, 6283062, 7813018, 4890363, 4890363, 2901698, 2373043]⟩,
⟨49350,111326718851,19760648102,0,0,0,0,[121908146, 121908146, 121908146, 121908146, 121908146, 121908146, 121908146, 121908146, 121985466, 121985466, 101864151, 64792264, 64792264, 64792264, 121985466, 64792264, 64792264, 64792264, 121985466, 60618526, 64567377, 80404006, 80404010, 135739671, 160874030],[3215468, 3215468, 3215468, 3215468, 3215468, 3215468, 3215468, 3215468, 3213303, 3213303, 3882378, 6215849, 6215849, 6215849, 3213303, 6215849, 6215849, 6215849, 3213303, 6658766, 6238938, 4966179, 4966178, 2868077, 2390025]⟩,
⟨29424,142783102425,44741619572,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 146696808, 146696808, 146696808, 205511295, 146696808, 146696808, 146696808, 170456466, 137247011, 74288903, 102196217, 108160550, 136912529, 163743484],[1838276, 2230441, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2627447, 2627447, 2627447, 1816972, 2627447, 2627447, 2627447, 2230441, 2834974, 5394135, 3868340, 3647890, 2842320, 2342237]⟩,
⟨50208,111363525981,19771782780,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 101921585, 64813427, 64828795, 64828795, 122054244, 64828795, 64828795, 64813427, 122054244, 60652705, 56162389, 80416386, 80416390, 134725648, 160886410],[3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3879950, 6213676, 6212098, 6212098, 3211377, 6212098, 6212098, 6213676, 3211377, 6654825, 7202103, 4965442, 4965442, 2890346, 2389818]⟩,
⟨47855,112507112133,20497904609,0,0,0,0,[126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 105664431, 67209491, 67209491, 67209491, 126536418, 67209491, 67209491, 67209491, 126536418, 62880043, 55250955, 81223177, 81223182, 134615688, 161693201],[3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3734684, 5987297, 5987297, 5987297, 3085875, 5987297, 5987297, 5987297, 3085875, 6412172, 7320661, 4917456, 4917456, 2892760, 2376382]⟩,
⟨54277,111966972729,20154894883,0,0,0,0,[124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 103896594, 66085030, 66085030, 66085030, 124419378, 66085030, 66085030, 66085030, 124419378, 61828017, 50489919, 80842110, 80842114, 134041291, 161312134],[3145153, 3145153, 3145153, 3145153, 3145153, 3145153, 3145153, 3145153, 3145153, 3145153, 3796456, 6089367, 6089367, 6089367, 3145153, 6089367, 6089367, 6089367, 3145153, 6520181, 8031710, 4940121, 4940121, 2905375, 2382728]⟩]
private theorem success : checkAll pk2_29_29_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_24_0 lg mn ≤ 100637698159322926 := by decide +kernel
theorem cert : Cert pk2_29_29_24_0 ![5000000000000,1490000000000,0,0] 100637698159322926 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_24_0 100637698159322926 ≤ 102962615251781002 := by decide +kernel
end pk2_29_29_24_0_v

namespace pk2_29_29_25_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506142757518,0,0,419242336],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,64748652746,0,232467254],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1185852187],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11544168106,0,278254184],
![0,0,0,0],
![540431187604,363823800116,53239218358,2225338002],
![2840476080221,0,0,0],
![40139179681347,0,0,0],
![0,1144094385773,72165043527,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1394262462168,112743249229,19124444956,551293074]
  | some i => match i.val with
    | 1 => ![448875089306,121916476062,19124444515,401976920]
    | 3 => ![414177927197,121402093902,19240839644,437366943]
    | 4 => ![414177927197,121916476062,19124444515,437366943]
    | 5 => ![1414063684848,112743249229,19124444956,547653679]
    | 7 => ![1541862389670,112729650366,20639717014,495969912]
    | 9 => ![1387899990858,109523866098,22462048936,554215068]
    | 10 => ![1541110221408,112713796908,20629647256,496251954]
    | 12 => ![1327238383878,108655770714,22005231374,582450696]
    | 13 => ![1561969560588,113153564028,20908874456,488433510]
    | 15 => ![1812500794034,112743249229,19124444956,547653679]
    | 16 => ![2217229545515,133956115488,39887654654,361332198]
    | 17 => ![1477100555448,111364305984,19772800015,520243901]
    | 18 => ![1428066233595,110330540166,20650178056,538622730]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,121915696059,19123366096,140361184,2766584,103142248,3828346,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 56329940, 56329940, 56329940, 78914049, 56329940, 56329940, 56329940, 78914049, 53870589, 36900977, 76050181, 80404010, 132401847, 160586905],[5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 7180547, 7180547, 7180547, 5069250, 7180547, 7180547, 7180547, 5069250, 7517703, 11063389, 5267364, 4966178, 2941379, 2394806]⟩,
⟨67524,121401313899,19239761225,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 54283393, 54283393, 54283393, 76046988, 54283393, 54283393, 54283393, 76046988, 51913394, 36044806, 75441609, 80533338, 132298554, 160586905],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 7458777, 7458777, 7458777, 5267585, 7458777, 7458777, 7458777, 5267585, 7807413, 11330475, 5309463, 4958486, 2943647, 2394806]⟩,
⟨67524,121915696059,19123366096,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 54283393, 54283393, 54283393, 76046988, 54283393, 54283393, 54283393, 76046988, 51913394, 36044806, 75441609, 80404010, 132298554, 160586905],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 7458777, 7458777, 7458777, 5267585, 7458777, 7458777, 7458777, 5267585, 7807413, 11330475, 5309463, 4966178, 2943647, 2394806]⟩,
⟨52162,112742469226,19123423002,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 98579548, 62703040, 62703040, 62703040, 116845440, 62703040, 62703040, 62703040, 116845440, 58663885, 48228166, 80404006, 80404010, 133768421, 160586905],[3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 4021234, 6430345, 6430345, 6430345, 3357225, 6430345, 6430345, 6430345, 3357225, 6884126, 8417745, 4966179, 4966178, 2911367, 2394806]⟩,
⟨53724,112728870363,20638690882,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 106390230, 67671146, 67671146, 67671146, 127405584, 67671146, 67671146, 67671146, 127405584, 63311960, 51381669, 82087641, 82087646, 134148876, 161852774],[3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3709446, 5945392, 5945392, 5945392, 3061538, 5945392, 5945392, 5945392, 3061538, 6367828, 7891197, 4866040, 4866040, 2903012, 2373725]⟩,
⟨51492,109523086095,22461029952,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 73646005, 73646005, 73646005, 114683508, 73646005, 73646005, 73646005, 114683508, 68901935, 47582564, 83642738, 84112459, 133690532, 161539205],[3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 5445315, 5445315, 5445315, 3421076, 5445315, 5445315, 5445315, 3421076, 5833671, 8534377, 4773546, 4745608, 2913078, 2378947]⟩,
⟨54930,112713016905,20628623838,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 106338323, 67638130, 67638130, 67638130, 127343424, 67638130, 67638130, 67638130, 127343424, 63281070, 51363107, 82076453, 82076457, 134146637, 161851242],[3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3711251, 5948389, 5948389, 5948389, 3063279, 5948389, 5948389, 5948389, 3063279, 6371000, 7894122, 4866705, 4866705, 2903061, 2373750]⟩,
⟨51440,108654990711,22004205042,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 72148243, 72148243, 72148243, 109670976, 72148243, 72148243, 72148243, 109670976, 67500654, 46085706, 82578759, 83604884, 133509942, 161415658],[3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 5564550, 5564550, 5564550, 3595370, 5564550, 5564550, 5564550, 3595370, 5960868, 8817902, 4836829, 4775798, 2917044, 2381004]⟩,
⟨59598,113152784025,20907812468,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 107777640, 68553630, 68553630, 68553630, 129067050, 68553630, 68553630, 68553630, 129067050, 64137596, 51877822, 82386705, 82386710, 134208735, 161893725],[3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3661204, 5865287, 5865287, 5865287, 3015017, 5865287, 5865287, 5865287, 3015017, 6283062, 7813018, 4848252, 4848252, 2901698, 2373043]⟩,
⟨49350,112742469226,19123434932,0,0,0,0,[118052051, 116011718, 118052051, 118052051, 118052051, 118052051, 118052051, 118052051, 118052051, 118052051, 98579548, 62703040, 62703040, 62703040, 118052051, 62703040, 62703040, 62703040, 118052051, 58663885, 58059812, 80404006, 80404010, 134954563, 160586905],[3323439, 3380569, 3323439, 3323439, 3323439, 3323439, 3323439, 3323439, 3323439, 3323439, 4021234, 6430345, 6430345, 6430345, 3323439, 6430345, 6430345, 6430345, 3323439, 6884126, 6957991, 4966179, 4966178, 2885318, 2394806]⟩,
⟨29424,133955335485,39886730424,0,0,0,0,[170456466, 183211826, 183211826, 183211826, 183211826, 183211826, 183211826, 170456466, 183211826, 170456466, 146945235, 130779139, 130779139, 130779139, 183211826, 130779139, 130779139, 130779139, 170456466, 122354713, 68046703, 98188809, 103474243, 136159436, 163228267],[2230441, 2076375, 2076375, 2076375, 2076375, 2076375, 2076375, 2230441, 2076375, 2230441, 2621991, 2977015, 2977015, 2977015, 2076375, 2977015, 2977015, 2977015, 2230441, 3202964, 5911302, 4037753, 3814311, 2858858, 2350818]⟩,
⟨50208,111363525981,19771782669,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 101921585, 64828795, 64828795, 64828795, 122054244, 64828795, 64828795, 64828795, 122054244, 60652705, 49783636, 81124400, 81124405, 133956081, 161307300],[3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3879950, 6212098, 6212098, 6212098, 3211377, 6212098, 6212098, 6212098, 3211377, 6654825, 8148453, 4923331, 4923331, 2907246, 2382809]⟩,
⟨47855,110329760163,20649170251,0,0,0,0,[118002497, 118002497, 118002497, 118002497, 118002497, 118002497, 118002497, 118002497, 118002497, 118002497, 106444152, 67705444, 67705444, 67705444, 118002497, 67705444, 67705444, 67705444, 118002497, 63344048, 48573690, 82099265, 82099269, 133810106, 161621010],[3324827, 3324827, 3324827, 3324827, 3324827, 3324827, 3324827, 3324827, 3324827, 3324827, 3707572, 5942279, 5942279, 5942279, 3324827, 5942279, 5942279, 5942279, 3324827, 6364534, 8357926, 4865349, 4865348, 2910452, 2377585]⟩,
⟨47901,112742469226,19123421587,0,0,0,0,[115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 98579548, 62703040, 62703040, 62703040, 115209246, 62703040, 62703040, 62703040, 115209246, 58663885, 47739561, 80404006, 80404010, 133709473, 160586905],[3403039, 3403039, 3403039, 3403039, 3403039, 3403039, 3403039, 3403039, 3403039, 3403039, 4021234, 6430345, 6430345, 6430345, 3403039, 6430345, 6430345, 6430345, 3403039, 6884126, 8504640, 4966179, 4966178, 2912662, 2394806]⟩]
private theorem success : checkAll pk2_29_29_25_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_25_0 lg mn ≤ 99142842147243253 := by decide +kernel
theorem cert : Cert pk2_29_29_25_0 ![5000000000000,1490000000000,0,0] 99142842147243253 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_25_0 99142842147243253 ≤ 101421748004776773 := by decide +kernel
end pk2_29_29_25_0_v

namespace pk2_29_29_28_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227845433640,0,0,516535113],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![180506381612,83534017352,0,259090201],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1339256017],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12897128619,0,303154738],
![0,0,0,0],
![638222129870,355710852104,55187915812,1948960820],
![2816810443922,0,0,0],
![40162845317646,0,0,0],
![0,1144917151108,72056300803,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1070207478090,100699171149,18444010402,558899784]
  | some i => match i.val with
    | 1 => ![448875089306,130047956584,17284489840,401976795]
    | 3 => ![414177907548,120112214356,19532704790,437366799]
    | 4 => ![414177907548,130047956584,17284489785,437366799]
    | 5 => ![1000409411010,98320620737,17571868785,600726564]
    | 7 => ![1080879674700,100361252442,18627934828,552504510]
    | 9 => ![982779510570,97573249946,18639871970,611291394]
    | 10 => ![1081006480536,100364851066,18630121402,552428370]
    | 12 => ![948615112200,96815450422,18042786344,635436036]
    | 13 => ![1112524087000,101463003874,20130705290,537029946]
    | 15 => ![1625973932190,98320620737,17571868785,595542430]
    | 16 => ![1894687265380,137162533956,37332449540,300466368]
    | 17 => ![1333279425510,99041368858,17827551802,580335130]
    | 18 => ![1296001477350,100053974866,18441602002,558983538]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130047176581,17283411421,140361184,2766584,103142248,3828346,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 91194348, 91194348, 89095259, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 75635097, 80524835, 132401847, 160586905],[5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 4362297, 4362297, 4468323, 8020364, 8020364, 8020364, 4362297, 8020364, 8020364, 8020364, 4362297, 8395890, 11063389, 5296078, 4958992, 2941379, 2394806]⟩,
⟨67524,120111434353,19531626371,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 75026524, 83022852, 132298554, 160586905],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 4548740, 4548740, 4548740, 8368022, 8368022, 8368022, 4548740, 8368022, 8368022, 8368022, 4548740, 8758900, 11330475, 5338177, 4810416, 2943647, 2394806]⟩,
⟨67524,130047176581,17283411366,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 75026524, 80524835, 132298554, 160586905],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 4548740, 4548740, 4548740, 8368022, 8368022, 8368022, 4548740, 8368022, 8368022, 8368022, 4548740, 8758900, 11330475, 5338177, 4958992, 2943647, 2394806]⟩,
⟨52162,98319840734,17570846831,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 108468264, 108468264, 90576592, 57612627, 57612627, 57612627, 108468264, 57612627, 57612627, 57612627, 108468264, 53901381, 44888167, 80844140, 80844145, 133365465, 160906215],[3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3637190, 3637190, 4393500, 7015523, 7015523, 7015523, 3637190, 7015523, 7015523, 7015523, 3637190, 7513308, 9060620, 4940000, 4940000, 2920217, 2389489]⟩,
⟨53724,100360472439,18626908696,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 96020232, 61075139, 61075139, 61075139, 114987192, 61075139, 61075139, 61075139, 114987192, 57140849, 46873812, 82017547, 82017552, 133605024, 161480706],[3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 4129429, 6606120, 6606120, 6606120, 3410517, 6606120, 6606120, 6606120, 3410517, 7076220, 8668624, 4870209, 4870209, 2914956, 2379921]⟩,
⟨51492,97572469943,18638852986,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 115060878, 115060878, 96081764, 61114277, 61114277, 61114277, 115060878, 61114277, 61114277, 61114277, 115060878, 57177466, 44453140, 81003234, 82030815, 133312981, 161280909],[3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3407954, 3407954, 4126828, 6601608, 6601608, 6601608, 3407954, 6601608, 6601608, 6601608, 3407954, 7071509, 9150424, 4930538, 4869420, 2921369, 2383248]⟩,
⟨54930,100364071063,18629097984,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 96031502, 61082307, 61082307, 61082307, 115000688, 61082307, 61082307, 61082307, 115000688, 57147555, 46876942, 82019977, 82019981, 133605401, 161480964],[3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 4128952, 6605294, 6605294, 6605294, 3410047, 6605294, 6605294, 6605294, 3410047, 7075357, 8668031, 4870064, 4870064, 2914947, 2379917]⟩,
⟨51440,96814670419,18041760012,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 111375164, 111375164, 93004003, 59156619, 59156619, 59156619, 111375164, 59156619, 59156619, 59156619, 111375164, 55345915, 43610116, 80404006, 81367387, 133211274, 161211328],[3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3536112, 3536112, 4270891, 6827317, 6827317, 6827317, 3536112, 6827317, 6827317, 6827317, 3536112, 7307147, 9330168, 4966179, 4908879, 2923603, 2384407]⟩,
⟨59598,101462223871,20129643302,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 124263552, 124263552, 103766471, 66002255, 66002255, 66002255, 124263552, 66002255, 66002255, 66002255, 124263552, 61750574, 47654654, 83278895, 83687297, 133699229, 161545155],[3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3149516, 3149516, 3801957, 6096881, 6096881, 6096881, 3149516, 6096881, 6096881, 6096881, 3149516, 6528246, 8520722, 4795187, 4770896, 2912887, 2378848]⟩,
⟨49350,98319840734,17570858761,0,0,0,0,[107346847, 107346847, 107346847, 107346847, 107346847, 107346847, 107346847, 107346847, 108468264, 108468264, 90576592, 57612627, 57612627, 57612627, 108468264, 57612627, 57612627, 57612627, 108468264, 53901381, 60324295, 80844140, 80844145, 135227763, 160906215],[3676183, 3676183, 3676183, 3676183, 3676183, 3676183, 3676183, 3676183, 3637190, 3637190, 4393500, 7015523, 7015523, 7015523, 3637190, 7015523, 7015523, 7015523, 3637190, 7513308, 6692689, 4940000, 4940000, 2879319, 2389489]⟩,
⟨29424,137161753953,37331525310,0,0,0,0,[201562473, 201562473, 201562473, 201562473, 201562473, 201562473, 201562473, 201562473, 202924353, 202924353, 170456466, 122401417, 122401417, 122401417, 220765280, 122401417, 122401417, 122401417, 202924353, 114516661, 66954936, 96997687, 102800346, 136027719, 163138155],[1854726, 1854726, 1854726, 1854726, 1854726, 1854726, 1854726, 1854726, 1838276, 1838276, 2230441, 3201656, 3201656, 3201656, 1691349, 3201656, 3201656, 3201656, 1838276, 3426878, 6010404, 4088107, 3842800, 2861751, 2352318]⟩,
⟨50208,99040588855,17826534456,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 91894547, 58450932, 58450932, 58450932, 110046556, 58450932, 58450932, 58450932, 110046556, 54685686, 53101906, 81128233, 81128237, 134356415, 161190307],[3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 4326930, 6908679, 6908679, 6908679, 3582310, 6908679, 6908679, 6908679, 3582310, 7401351, 7627430, 4923103, 4923103, 2898454, 2384757]⟩,
⟨47855,100053194863,18440594197,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 95059753, 60464211, 60464211, 60464211, 113836988, 60464211, 60464211, 60464211, 113836988, 56569275, 52182053, 81810511, 81810515, 134245439, 161872585],[3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 4170033, 6676558, 6676558, 6676558, 3450511, 6676558, 6676558, 6676558, 3450511, 7149756, 7765080, 4882523, 4882523, 2900891, 2373395]⟩,
⟨54277,100698391146,18442953559,0,0,0,0,[113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 95072168, 60472108, 60472108, 60472108, 113851856, 60472108, 60472108, 60472108, 113851856, 56576663, 46610470, 81813187, 81813191, 133573253, 161458970],[3449994, 3449994, 3449994, 3449994, 3449994, 3449994, 3449994, 3449994, 3449994, 3449994, 4169508, 6675647, 6675647, 6675647, 3449994, 6675647, 6675647, 6675647, 3449994, 7148805, 8718505, 4882364, 4882364, 2915653, 2380283]⟩]
private theorem success : checkAll pk2_29_29_28_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_28_0 lg mn ≤ 95256504998225960 := by decide +kernel
theorem cert : Cert pk2_29_29_28_0 ![5000000000000,1490000000000,0,0] 95256504998225960 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_28_0 95256504998225960 ≤ 97581422090684036 := by decide +kernel
end pk2_29_29_28_0_v

namespace pk2_29_29_29_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227845433640,0,0,516535113],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![180506381612,83534017352,0,259090201],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1339256017],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12909673152,0,303154738],
![0,0,0,0],
![638222129870,355698307571,55229212623,1948960820],
![2816810443922,0,0,0],
![40162845317646,0,0,0],
![0,1144917151108,72021351885,0],
![34407763235950,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![984006040600,99895106787,17278141991,610557130]
  | some i => match i.val with
    | 1 => ![448875089306,130076010406,17278141966,401976795]
    | 3 => ![414177907548,120138184328,19526828379,437366799]
    | 4 => ![414177907548,130076010408,17278141892,437366799]
    | 5 => ![1000409411010,98385328717,17553644591,600726564]
    | 7 => ![1080879674700,100361252442,18627934991,552504510]
    | 9 => ![982779510570,97573249946,18639872079,611291394]
    | 10 => ![1081006480536,100364851066,18630121091,552428370]
    | 12 => ![948615112200,96815450422,18042786344,635436036]
    | 13 => ![1112524087000,105992921269,19173296291,537029946]
    | 15 => ![1391017128534,98385328717,17553644591,594170830]
    | 16 => ![1675774246000,125973228972,33394233091,361332198]
    | 17 => ![1118015310048,99041368858,17827551879,580335074]
    | 18 => ![1075570986788,100053974866,18441601704,558983538]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130075230403,17277063547,140361184,2766584,103142248,3828346,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 91194348, 91194348, 89062538, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 75635097, 80563667, 132401847, 160586905],[5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 4362297, 4362297, 4469975, 8020364, 8020364, 8020364, 4362297, 8020364, 8020364, 8020364, 4362297, 8395890, 11063389, 5296078, 4956682, 2941379, 2394806]⟩,
⟨67524,120137404325,19525749960,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 75026524, 83062208, 132298554, 160586905],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 4548740, 4548740, 4548740, 8368022, 8368022, 8368022, 4548740, 8368022, 8368022, 8368022, 4548740, 8758900, 11330475, 5338177, 4808075, 2943647, 2394806]⟩,
⟨67524,130075230405,17277063473,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 87503161, 87503161, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 75026524, 80563667, 132298554, 160586905],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 4548740, 4548740, 4548740, 8368022, 8368022, 8368022, 4548740, 8368022, 8368022, 8368022, 4548740, 8758900, 11330475, 5338177, 4956682, 2943647, 2394806]⟩,
⟨52162,98384548714,17552622637,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 108355769, 108355769, 90482652, 57552875, 57552875, 57552875, 108355769, 57552875, 57552875, 57552875, 108355769, 53845479, 44888167, 80869777, 80869781, 133365465, 160893019],[3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3641102, 3641102, 4398245, 7023211, 7023211, 7023211, 3641102, 7023211, 7023211, 7023211, 3641102, 7521288, 9060620, 4938476, 4938475, 2920217, 2389708]⟩,
⟨53724,100360472439,18626908859,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 96020232, 61075139, 61075139, 61075139, 114987192, 61075139, 61075139, 61075139, 114987192, 57140849, 46873812, 82063433, 82063437, 133605024, 161480706],[3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 4129429, 6606120, 6606120, 6606120, 3410517, 6606120, 6606120, 6606120, 3410517, 7076220, 8668624, 4867480, 4867479, 2914956, 2379921]⟩,
⟨51492,97572469943,18638853095,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 115060878, 115060878, 96081764, 61114277, 61114277, 61114277, 115060878, 61114277, 61114277, 61114277, 115060878, 57177466, 44453140, 81003234, 82076701, 133312981, 161280909],[3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3407954, 3407954, 4126828, 6601608, 6601608, 6601608, 3407954, 6601608, 6601608, 6601608, 3407954, 7071509, 9150424, 4930538, 4866691, 2921369, 2383248]⟩,
⟨54930,100364071063,18629097673,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 96031502, 61082307, 61082307, 61082307, 115000688, 61082307, 61082307, 61082307, 115000688, 57147555, 46876942, 82065862, 82065866, 133605401, 161480964],[3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 4128952, 6605294, 6605294, 6605294, 3410047, 6605294, 6605294, 6605294, 3410047, 7075357, 8668031, 4867335, 4867335, 2914947, 2379917]⟩,
⟨51440,96814670419,18041760012,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 111375164, 111375164, 93004003, 59156619, 59156619, 59156619, 111375164, 59156619, 59156619, 59156619, 111375164, 55345915, 43610116, 80404006, 81413272, 133211274, 161211328],[3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3536112, 3536112, 4270891, 6827317, 6827317, 6827317, 3536112, 6827317, 6827317, 6827317, 3536112, 7307147, 9330168, 4966179, 4906150, 2923603, 2384407]⟩,
⟨59598,105992141266,19172234303,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 98831373, 62863209, 62863209, 62863209, 118353620, 62863209, 62863209, 62863209, 118353620, 58813736, 47654654, 82669390, 82669394, 133699229, 161545155],[3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 4010588, 6413900, 6413900, 6413900, 3314995, 6413900, 6413900, 6413900, 3314995, 6866849, 8520722, 4831439, 4831439, 2912887, 2378848]⟩,
⟨49350,98384548714,17552634567,0,0,0,0,[107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 107590466, 108355769, 108355769, 90482652, 57552875, 57552875, 57552875, 108355769, 57552875, 57552875, 57552875, 108355769, 53845479, 54526615, 80869777, 80869781, 134528299, 160893019],[3667712, 3667712, 3667712, 3667712, 3667712, 3667712, 3667712, 3667712, 3641102, 3641102, 4398245, 7023211, 7023211, 7023211, 3641102, 7023211, 7023211, 7023211, 3641102, 7521288, 7424058, 4938476, 4938475, 2894680, 2389708]⟩,
⟨29424,125972448969,33393308861,0,0,0,0,[178273837, 178273837, 178273837, 170456466, 170456466, 178273837, 178273837, 178273837, 197476644, 197476644, 170456466, 109489232, 109489232, 109489232, 197476644, 109489232, 109489232, 109489232, 197476644, 102436242, 61553140, 93158048, 98470435, 135376017, 162692304],[2136018, 2136018, 2136018, 2230441, 2230441, 2136018, 2136018, 2136018, 1904076, 1904076, 2230441, 3601689, 3601689, 3601689, 1904076, 3601689, 3601689, 3601689, 1904076, 3858193, 6551009, 4263110, 4025847, 2876063, 2359743]⟩,
⟨50208,99040588855,17826534533,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 91894547, 58450932, 58450932, 58450932, 110046556, 58450932, 58450932, 58450932, 110046556, 54685686, 47790154, 81174118, 81174123, 133715576, 161197360],[3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 4326930, 6908679, 6908679, 6908679, 3582310, 6908679, 6908679, 6908679, 3582310, 7401351, 8495057, 4920374, 4920374, 2912528, 2384640]⟩,
⟨47855,100053194863,18440593899,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 95059753, 60464211, 60464211, 60464211, 113836988, 60464211, 60464211, 60464211, 113836988, 56569275, 46742818, 81856396, 81856400, 133589220, 161469894],[3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 4170033, 6676558, 6676558, 6676558, 3450511, 6676558, 6676558, 6676558, 3450511, 7149756, 8693436, 4879794, 4879794, 2915303, 2380101]⟩,
⟨47901,99894326784,17277118622,0,0,0,0,[104681491, 104681491, 104681491, 104681491, 104681491, 104681491, 104681491, 104681491, 106655138, 106655138, 89062538, 56649589, 56649589, 56649589, 106655138, 56649589, 56649589, 56649589, 106655138, 52758239, 44483406, 80563663, 80563667, 133316632, 160586905],[3768862, 3768862, 3768862, 3768862, 3768862, 3768862, 3768862, 3768862, 3700235, 3700235, 4469975, 7139423, 7139423, 7139423, 3700235, 7139423, 7139423, 7139423, 3700235, 7676487, 9144176, 4956683, 4956682, 2921289, 2394806]⟩]
private theorem success : checkAll pk2_29_29_29_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_29_0 lg mn ≤ 94136434318383089 := by decide +kernel
theorem cert : Cert pk2_29_29_29_0 ![5000000000000,1490000000000,0,0] 94136434318383089 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_29_0 94136434318383089 ≤ 96415340175916609 := by decide +kernel
end pk2_29_29_29_0_v

namespace pk2_29_29_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227845433640,0,0,516535113],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![522469938200,109716915763,1953094264,172044263],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1206582466],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8106146184,0,222298352],
![0,0,0,0],
![389291882552,383956243642,61458637098,1787022450],
![4190697935408,0,0,0],
![40395015745230,0,0,0],
![0,1070537234462,68241772299,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1070207478090,100699171149,18444010312,559634875]
  | some i => match i.val with
    | 1 => ![448875089306,129580418299,17390282678,401976795]
    | 3 => ![414177904920,119679405005,19630639178,437366705]
    | 4 => ![414177904920,129580418299,17390282678,437366705]
    | 5 => ![1000409411010,98572566324,17631675278,606269275]
    | 7 => ![1080879674700,100361252442,18627934778,552505075]
    | 9 => ![982779510570,97573249946,18639871974,618047575]
    | 10 => ![1081006480536,100364851066,18630121124,552428370]
    | 12 => ![948615112200,96815373451,18042786284,640874275]
    | 13 => ![1112524087000,101463003874,20130705278,537029946]
    | 15 => ![1624182860070,98572566324,17631675278,590229475]
    | 16 => ![2111627733960,137816860676,34585030178,297801468]
    | 17 => ![1333279425510,99041368858,17827551749,580335775]
    | 18 => ![1296001477350,100053974866,18441601939,558983538]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129579638296,17389204259,140361184,2766584,103142248,3828346,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 119403500, 119403500, 99708077, 54538404, 54538404, 54538404, 119403500, 54538404, 54538404, 54538404, 119403500, 54538404, 39196622, 84937980, 89779939, 137460021, 165603660],[5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 3285599, 3285599, 3973526, 7422375, 7422375, 7422375, 3285599, 7422375, 7422375, 7422375, 3285599, 7422375, 10401654, 4696508, 4433739, 2830296, 2311258]⟩,
⟨67524,119678625002,19629560759,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 123882262, 123882262, 111256307, 52960399, 52960399, 52960399, 123882262, 52960399, 52960399, 52960399, 123882262, 52960399, 38340451, 84428028, 92269224, 137356728, 165603660],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 3160192, 3160192, 3540245, 7647630, 7647630, 7647630, 3160192, 7647630, 7647630, 7647630, 3160192, 7647630, 10640934, 4726839, 4308005, 2832564, 2311258]⟩,
⟨67524,129579638296,17389204259,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 119403500, 119403500, 99708077, 52960399, 52960399, 52960399, 119403500, 52960399, 52960399, 52960399, 119403500, 52960399, 38340451, 84428028, 89779939, 137356728, 165603660],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 3285599, 3285599, 3973526, 7647630, 7647630, 7647630, 3285599, 7647630, 7647630, 7647630, 3285599, 7647630, 10640934, 4726839, 4433739, 2832564, 2311258]⟩,
⟨52162,98571786321,17630653324,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 120893578, 120893578, 100952369, 64212285, 64212285, 64212285, 120893578, 64212285, 64212285, 64212285, 120893578, 60075911, 47183812, 89695312, 90048153, 138423639, 165871874],[3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3243876, 3243876, 3920923, 6275394, 6275394, 6275394, 3243876, 6275394, 6275394, 6275394, 3243876, 6721327, 8609906, 4438014, 4420192, 2809134, 2306792]⟩,
⟨53724,100360472439,18626908646,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 127043329, 127043329, 106087729, 67478710, 67478710, 67478710, 127043329, 67478710, 67478710, 67478710, 127043329, 63131922, 49169457, 90878003, 91155108, 138663198, 166497461],[3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3071681, 3071681, 3719965, 5962860, 5962860, 5962860, 3071681, 5962860, 5962860, 5962860, 3071681, 6386312, 8254783, 4378276, 4364279, 2803873, 2296373]⟩,
⟨51492,97572469943,18638852990,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 127117016, 127117016, 106149261, 67517849, 67517849, 67517849, 127117016, 67517849, 67517849, 67517849, 127117016, 63168539, 46748785, 89436202, 91168371, 138371155, 166297664],[3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3069618, 3069618, 3717825, 5959307, 5959307, 5959307, 3069618, 5959307, 5959307, 5959307, 3069618, 6382553, 8692306, 4451101, 4363609, 2810287, 2299701]⟩,
⟨54930,100364071063,18629097706,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 127056825, 127056825, 106098998, 67485879, 67485879, 67485879, 127056825, 67485879, 67485879, 67485879, 127056825, 63138629, 49172587, 90879867, 91157537, 138663575, 166497719],[3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3071303, 3071303, 3719573, 5962209, 5962209, 5962209, 3071303, 5962209, 5962209, 5962209, 3071303, 6385624, 8254242, 4378182, 4364156, 2803865, 2296369]⟩,
⟨51440,96814593448,18041759952,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 123431302, 123431302, 103071499, 65560191, 65560191, 65560191, 123431302, 65560191, 65560191, 65560191, 123431302, 61336988, 45905761, 88934079, 90504943, 138269448, 166228083],[3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3172819, 3172819, 3831337, 6137008, 6137008, 6137008, 3172819, 6137008, 6137008, 6137008, 3172819, 6575931, 8851986, 4476464, 4397119, 2812520, 2300859]⟩,
⟨59598,101462223871,20129643290,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 136319690, 136319690, 113833968, 72405826, 72405826, 72405826, 136319690, 72405826, 72405826, 72405826, 136319690, 67741647, 49950299, 91343088, 92824853, 138757403, 166561910],[3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 2855339, 2855339, 3450616, 5544044, 5544044, 5544044, 2855339, 5544044, 5544044, 5544044, 2855339, 5938992, 8119600, 4354784, 4279940, 2801804, 2295300]⟩,
⟨49350,98571786321,17630665254,0,0,0,0,[108290157, 108290157, 108290157, 108290157, 108290157, 108290157, 108290157, 108290157, 120893578, 120893578, 100952369, 64212285, 64212285, 64212285, 120893578, 64212285, 64212285, 64212285, 120893578, 60075911, 62575743, 90048153, 90048153, 140280605, 165871874],[3643383, 3643383, 3643383, 3643383, 3643383, 3643383, 3643383, 3643383, 3243876, 3243876, 3920923, 6275394, 6275394, 6275394, 3243876, 6275394, 6275394, 6275394, 3243876, 6721327, 6443414, 4420192, 4420192, 2768353, 2306792]⟩,
⟨29424,137816080673,34584105948,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 188340796, 119797055, 119797055, 119797055, 202924353, 119797055, 119797055, 119797055, 202924353, 112080067, 74603699, 106027152, 108885214, 141731722, 168596744],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 2230441, 2014424, 3274579, 3274579, 3274579, 1838276, 3274579, 3274579, 3274579, 1838276, 3511602, 5369075, 3722071, 3622692, 2736485, 2261412]⟩,
⟨50208,99040588855,17826534403,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 122102693, 122102693, 101962043, 64854504, 64854504, 64854504, 122102693, 64854504, 64854504, 64854504, 122102693, 60676759, 55397551, 90265793, 90265793, 139414589, 166089515],[3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3210020, 3210020, 3878239, 6209459, 6209459, 6209459, 3210020, 6209459, 6209459, 6209459, 3210020, 6652052, 7300503, 4409199, 4409199, 2787372, 2303167]⟩,
⟨47855,100053194863,18440594134,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 125893125, 125893125, 105127249, 66867782, 66867782, 66867782, 125893125, 66867782, 66867782, 66867782, 125893125, 62560348, 54477698, 90948071, 90948071, 139303613, 166771793],[3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3103887, 3103887, 3753362, 6018315, 6018315, 6018315, 3103887, 6018315, 6018315, 6018315, 3103887, 6444994, 7431041, 4374737, 4374737, 2789809, 2291805]⟩,
⟨54277,100698391146,18442953469,0,0,0,0,[113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 125907993, 125907993, 105139664, 66875679, 66875679, 66875679, 125907993, 66875679, 66875679, 66875679, 125907993, 62567737, 48906115, 90721151, 90950747, 138631427, 166475725],[3449994, 3449994, 3449994, 3449994, 3449994, 3449994, 3449994, 3449994, 3103471, 3103471, 3752931, 6017598, 6017598, 6017598, 3103471, 6017598, 6017598, 6017598, 3103471, 6444236, 8300375, 4386198, 4374601, 2804571, 2296735]⟩]
private theorem success : checkAll pk2_29_29_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_4_0 lg mn ≤ 98113237563995343 := by decide +kernel
theorem cert : Cert pk2_29_29_4_0 ![5000000000000,1490000000000,0,0] 98113237563995343 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_4_0 98113237563995343 ≤ 100438154656453419 := by decide +kernel
end pk2_29_29_4_0_v

namespace pk2_29_29_5_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227845433640,0,0,516535113],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![522469938200,108581506828,2336212886,155847956],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1222778773],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8156223218,0,192420679],
![0,0,0,0],
![389291882552,385041575543,61075518476,1816900123],
![4190697935408,0,0,0],
![40395015745230,0,0,0],
![0,1070537234462,68360699564,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![983632241280,99895017894,17271355082,617478124]
  | some i => match i.val with
    | 1 => ![448875089306,130106004455,17271354980,401976795]
    | 3 => ![414177904920,120165950407,19520545778,437366705]
    | 4 => ![414177904920,130106004455,17271354980,437366705]
    | 5 => ![1000409411010,98374022609,17548922078,606269275]
    | 7 => ![1080879674700,100361252442,18627934786,552505075]
    | 9 => ![982779510570,97573249946,18639871928,618047575]
    | 10 => ![1081006480536,100364851066,18630121086,552428469]
    | 12 => ![948615112200,96815373451,18042786302,640874275]
    | 13 => ![1112524087000,105992921269,19173296078,537029946]
    | 15 => ![1391158564274,98374022609,17548922078,594409075]
    | 16 => ![1873174468020,131946103658,30894277377,321710724]
    | 17 => ![1118015310048,99041368858,17827551648,580335775]
    | 18 => ![1075571019120,100053974866,18441601662,558983538]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130105224452,17270276561,140361184,2766584,103142248,3828346,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 121034310, 121034310, 101069888, 54538404, 54538404, 54538404, 121034310, 54538404, 54538404, 54538404, 121034310, 54538404, 39196622, 84937980, 89647797, 137460021, 165603660],[5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 3239935, 3239935, 3915955, 7422375, 7422375, 7422375, 3239935, 7422375, 7422375, 7422375, 3239935, 7422375, 10401654, 4696508, 4440414, 2830296, 2311258]⟩,
⟨67524,120165170404,19519467359,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 123882262, 123882262, 112663654, 52960399, 52960399, 52960399, 123882262, 52960399, 52960399, 52960399, 123882262, 52960399, 38340451, 84428028, 92146898, 137356728, 165603660],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 3160192, 3160192, 3491310, 7647630, 7647630, 7647630, 3160192, 7647630, 7647630, 7647630, 3160192, 7647630, 10640934, 4726839, 4314183, 2832564, 2311258]⟩,
⟨67524,130105224452,17270276561,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 121034310, 121034310, 101069888, 52960399, 52960399, 52960399, 121034310, 52960399, 52960399, 52960399, 121034310, 52307976, 38340451, 84428028, 89647797, 137356728, 165603660],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 3239935, 3239935, 3915955, 7647630, 7647630, 7647630, 3239935, 7647630, 7647630, 7647630, 3239935, 7745238, 10640934, 4726839, 4440414, 2832564, 2311258]⟩,
⟨52162,98373242606,17547900124,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 122747685, 122747685, 102500644, 65197089, 65197089, 65197089, 122747685, 65197089, 65197089, 65197089, 122747685, 60997277, 47183812, 89695312, 89956205, 138423639, 165912067],[3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3191960, 3191960, 3855470, 6174287, 6174287, 6174287, 3191960, 6174287, 6174287, 6174287, 3191960, 6615098, 8609906, 4438014, 4424836, 2809134, 2306122]⟩,
⟨53724,100360472439,18626908654,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 129408259, 129408259, 108062567, 68734837, 68734837, 68734837, 129408259, 68734837, 68734837, 68734837, 129408259, 64307133, 49169457, 90878003, 91155108, 138663198, 166497461],[3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3007121, 3007121, 3651297, 5848838, 5848838, 5848838, 3007121, 5848838, 5848838, 5848838, 3007121, 6265656, 8254783, 4378276, 4364279, 2803873, 2296373]⟩,
⟨51492,97572469943,18638852944,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 129481946, 129481946, 108124099, 68457768, 68457768, 68457768, 129481946, 68457768, 68457768, 68457768, 129481946, 64343750, 46748785, 89436202, 91168371, 138371155, 166297664],[3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3005503, 3005503, 3649157, 5873989, 5873989, 5873989, 3005503, 5873989, 5873989, 5873989, 3005503, 6261897, 8692306, 4451101, 4363609, 2810287, 2299701]⟩,
⟨54930,100364071063,18629097668,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 129421755, 129421755, 108073837, 68742005, 68742005, 68742005, 129421755, 68742005, 68742005, 68742005, 129421755, 64313839, 49172587, 90879867, 91157537, 138663575, 166497719],[3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3006824, 3006824, 3650905, 5848188, 5848188, 5848188, 3006824, 5848188, 5848188, 5848188, 3006824, 6264968, 8254242, 4378182, 4364156, 2803865, 2296369]⟩,
⟨51440,96814593448,18041759970,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 125796232, 125796232, 105046338, 66816317, 66816317, 66816317, 125796232, 66816317, 66816317, 66816317, 125796232, 62512199, 45905761, 88934079, 90504943, 138269448, 166228083],[3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3106600, 3106600, 3756176, 6022987, 6022987, 6022987, 3106600, 6022987, 6022987, 6022987, 3106600, 6449938, 8851986, 4476464, 4397119, 2812520, 2300859]⟩,
⟨59598,105992141266,19172234090,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 132774687, 132774687, 110873708, 70522907, 70522907, 70522907, 132774687, 70522907, 70522907, 70522907, 132774687, 65980020, 49950299, 91343088, 91761065, 138757403, 166561910],[3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 2933191, 2933191, 3553549, 5693941, 5693941, 5693941, 2933191, 5693941, 5693941, 5693941, 2933191, 6098899, 8119600, 4354784, 4333672, 2801804, 2295300]⟩,
⟨49350,98373242606,17547912054,0,0,0,0,[107548119, 107548119, 107548119, 107548119, 107548119, 107548119, 107548119, 107548119, 122747685, 122747685, 102500644, 65197089, 65197089, 65197089, 122747685, 65197089, 65197089, 65197089, 122747685, 60997277, 56825750, 89956205, 89956205, 139586894, 165912067],[3669185, 3669185, 3669185, 3669185, 3669185, 3669185, 3669185, 3669185, 3191960, 3191960, 3855470, 6174287, 6174287, 6174287, 3191960, 6174287, 6174287, 6174287, 3191960, 6615098, 7116759, 4424836, 4424836, 2783588, 2306122]⟩,
⟨29424,131945323655,30893353147,0,0,0,0,[190705356, 190705356, 190705356, 190705356, 190705356, 190705356, 190705356, 190705356, 202924353, 202924353, 171291137, 108952354, 108952354, 108952354, 202924353, 108952354, 108952354, 108952354, 202924353, 101933950, 68719741, 102522547, 104784377, 141021850, 168111096],[1985864, 1985864, 1985864, 1985864, 1985864, 1985864, 1985864, 1985864, 1838276, 1838276, 2220359, 3620357, 3620357, 3620357, 1838276, 3620357, 3620357, 3620357, 1838276, 3879427, 5850209, 3854544, 3765284, 2752075, 2269500]⟩,
⟨50208,99040588855,17826534302,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 124467623, 124467623, 103936881, 66110630, 66110630, 66110630, 124467623, 66110630, 66110630, 66110630, 124467623, 61851970, 50085799, 90265793, 90265793, 138773750, 166221656],[3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3143802, 3143802, 3794753, 6087043, 6087043, 6087043, 3143802, 6087043, 6087043, 6087043, 3143802, 6517722, 8096141, 4409199, 4409199, 2801445, 2300966]⟩,
⟨47855,100053194863,18440593857,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 128258055, 128258055, 107102087, 68123909, 68123909, 68123909, 128258055, 68123909, 68123909, 68123909, 128258055, 63735559, 49038463, 90799981, 90948071, 138647394, 166486649],[3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3037669, 3037669, 3684694, 5904294, 5904294, 5904294, 3037669, 5904294, 5904294, 5904294, 3037669, 6324338, 8277462, 4382217, 4374737, 2804220, 2296553]⟩,
⟨47901,99894237891,17270331713,0,0,0,0,[104641724, 104641724, 104641724, 104641724, 104641724, 104641724, 104641724, 104641724, 121034310, 121034310, 101069888, 64287035, 64287035, 64287035, 121034310, 64287035, 64287035, 64287035, 121034310, 60145845, 46769827, 89448735, 89647797, 138373693, 165603660],[3770245, 3770245, 3770245, 3770245, 3770245, 3770245, 3770245, 3770245, 3239935, 3239935, 3915955, 6267720, 6267720, 6267720, 3239935, 6267720, 6267720, 6267720, 3239935, 6713264, 8688320, 4450468, 4440414, 2810231, 2311258]⟩]
private theorem success : checkAll pk2_29_29_5_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_5_0 lg mn ≤ 96993894114676358 := by decide +kernel
theorem cert : Cert pk2_29_29_5_0 ![5000000000000,1490000000000,0,0] 96993894114676358 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_5_0 96993894114676358 ≤ 99272799972209878 := by decide +kernel
end pk2_29_29_5_0_v

namespace pk2_29_29_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506142757518,0,0,419242336],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![16760358303,64810675363,0,232467254],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1142811793],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11137980910,0,274956908],
![0,0,0,0],
![523670829301,414247316775,58661388201,1939602299],
![4049606005630,0,0,0],
![40629140984278,0,0,0],
![0,1069272424561,70880951695,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1505723446548,111967752732,20155951596,509515542]
  | some i => match i.val with
    | 1 => ![448875089306,120250358840,19501446039,401977516]
    | 3 => ![414177910648,120250365399,19501446039,437366619]
    | 4 => ![414177910648,120250365399,19501446039,437366619]
    | 5 => ![1414063684848,111331789561,19759030830,543871206]
    | 7 => ![1541862389670,112729650366,20639717014,495969912]
    | 9 => ![1387899990858,109523866098,22462049139,554215068]
    | 10 => ![1541110221408,112713796908,20629647339,496251954]
    | 12 => ![1327238383878,108656172821,22005231639,582450696]
    | 13 => ![1561969560588,113153564028,20908874456,488433510]
    | 15 => ![2076305037055,111331789561,19759030830,520826083]
    | 16 => ![2489358296878,142783882428,44499927939,361332198]
    | 17 => ![1735605847377,111364305984,19772799792,520243901]
    | 18 => ![1698669142818,112507892136,20498912404,499912506]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,120249578837,19500367620,140361184,2766584,103142248,3828346,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 80298973, 80298973, 80298973, 57318519, 57318519, 57318519, 80298973, 57318519, 57318519, 57318519, 80298973, 54816007, 36900977, 81496986, 86847517, 137460021, 165603660],[5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 4973444, 4973444, 4973444, 7053362, 7053362, 7053362, 4973444, 7053362, 7053362, 7053362, 4973444, 7382748, 11063389, 4901171, 4582933, 2830296, 2311258]⟩,
⟨67524,120249585396,19500367620,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 77431913, 77431913, 77431913, 55271971, 55271971, 55271971, 77431913, 55271971, 55271971, 55271971, 77431913, 52858811, 36044806, 80987034, 86847517, 137356728, 165603660],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5171779, 5171779, 5171779, 7317661, 7317661, 7317661, 5171779, 7317661, 7317661, 7317661, 5171779, 7662131, 11330475, 4931501, 4582933, 2832564, 2311258]⟩,
⟨67524,120249585396,19500367620,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 77431913, 77431913, 77431913, 55271971, 55271971, 55271971, 77431913, 55271971, 55271971, 55271971, 77431913, 52858811, 36044806, 80987034, 86847517, 137356728, 165603660],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5171779, 5171779, 5171779, 7317661, 7317661, 7317661, 5171779, 7317661, 7317661, 7317661, 5171779, 7662131, 11330475, 4931501, 4582933, 2832564, 2311258]⟩,
⟨52162,111331009558,19758008876,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 118230365, 118230365, 101850611, 64783651, 64783651, 64783651, 118230365, 64783651, 64783651, 64783651, 118230365, 60610468, 48228166, 87133722, 87133722, 138826595, 165889865],[3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3318447, 3318447, 3882950, 6216733, 6216733, 6216733, 3318447, 6216733, 6216733, 6216733, 3318447, 6659695, 8417745, 4567400, 4567400, 2800285, 2306492]⟩,
⟨53724,112728870363,20638690882,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 106390230, 67671146, 67671146, 67671146, 127405584, 67671146, 67671146, 67671146, 127405584, 63311960, 51381669, 88112262, 88112262, 139207050, 166868405],[3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3709446, 5945392, 5945392, 5945392, 3061538, 5945392, 5945392, 5945392, 3061538, 6367828, 7891197, 4517974, 4517974, 2791930, 2290196]⟩,
⟨51492,109523086095,22461030155,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 116068433, 116068433, 115783694, 73646005, 73646005, 73646005, 116068433, 73646005, 73646005, 73646005, 116068433, 68901935, 47582564, 87859156, 90137076, 138748706, 166555960],[3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3378981, 3378981, 3386954, 5445315, 5445315, 5445315, 3378981, 5445315, 5445315, 5445315, 3378981, 5833671, 8534377, 4530759, 4415700, 2801995, 2295399]⟩,
⟨54930,112713016905,20628623921,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 106338323, 67638130, 67638130, 67638130, 127343424, 67638130, 67638130, 67638130, 127343424, 63281070, 51363107, 88101074, 88101074, 139204811, 166857217],[3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3711251, 5948389, 5948389, 5948389, 3063279, 5948389, 5948389, 5948389, 3063279, 6371000, 7894122, 4518539, 4518539, 2791979, 2290382]⟩,
⟨51440,108655392818,22004205307,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 111055901, 111055901, 111055901, 72148243, 72148243, 72148243, 111055901, 72148243, 72148243, 72148243, 111055901, 67500654, 46085706, 86967597, 89629501, 138568116, 166432413],[3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3547214, 3547214, 3547214, 5564550, 5564550, 5564550, 3547214, 5564550, 5564550, 5564550, 3547214, 5960868, 8817902, 4575791, 4441338, 2805961, 2297457]⟩,
⟨59598,113152784025,20907812468,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 107777640, 68553630, 68553630, 68553630, 129067050, 68553630, 68553630, 68553630, 129067050, 64137596, 51877822, 88411326, 88411326, 139266909, 166910480],[3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3661204, 5865287, 5865287, 5865287, 3015017, 5865287, 5865287, 5865287, 3015017, 6283062, 7813018, 4502868, 4502868, 2790615, 2289495]⟩,
⟨49350,111331009558,19758020806,0,0,0,0,[121925920, 121925920, 121925920, 121925920, 121925920, 121925920, 121925920, 121925920, 121969250, 121969250, 101850611, 64783651, 64783651, 64783651, 121969250, 64783651, 64783651, 64783651, 121969250, 60610468, 64569318, 87133722, 87133722, 140798079, 165889865],[3214970, 3214970, 3214970, 3214970, 3214970, 3214970, 3214970, 3214970, 3213757, 3213757, 3882950, 6216733, 6216733, 6216733, 3213757, 6216733, 6216733, 6216733, 3213757, 6659695, 6238738, 4567400, 4567400, 2756989, 2306492]⟩,
⟨29424,142783102425,44499003709,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 202924353, 202924353, 146945235, 170456466, 202924353, 145901346, 145901346, 145901346, 202924353, 145901346, 145901346, 145901346, 202924353, 136502791, 74761620, 104047551, 114623608, 142027734, 168799256],[2230441, 2230441, 2230441, 2230441, 2230441, 1838276, 1838276, 1838276, 2621991, 2230441, 1838276, 2644916, 2644916, 2644916, 1838276, 2644916, 2644916, 2644916, 1838276, 2851318, 5356503, 3790905, 3423159, 2729985, 2258040]⟩,
⟨50208,111363525981,19771782446,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 101921585, 64828795, 64828795, 64828795, 122054244, 64828795, 64828795, 64828795, 122054244, 60625955, 56162389, 87149021, 87149021, 139783822, 165905164],[3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3879950, 6212098, 6212098, 6212098, 3211377, 6212098, 6212098, 6212098, 3211377, 6657909, 7202103, 4566628, 4566628, 2779263, 2306237]⟩,
⟨47855,112507112133,20497904599,0,0,0,0,[126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 105664431, 67209491, 67209491, 67209491, 126536418, 67209491, 67209491, 67209491, 126536418, 62880043, 55250955, 87955812, 87955812, 139673862, 166711956],[3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3734684, 5987297, 5987297, 5987297, 3085875, 5987297, 5987297, 5987297, 3085875, 6412172, 7320661, 4525876, 4525876, 2781678, 2292801]⟩,
⟨54277,111966972729,20154894753,0,0,0,0,[124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 103896594, 66085030, 66085030, 66085030, 124419378, 66085030, 66085030, 66085030, 124419378, 61828017, 50489919, 87574745, 87574745, 139099465, 166330888],[3145153, 3145153, 3145153, 3145153, 3145153, 3145153, 3145153, 3145153, 3145153, 3145153, 3796456, 6089367, 6089367, 6089367, 3145153, 6089367, 6089367, 6089367, 3145153, 6520181, 8031710, 4545124, 4545124, 2794292, 2299147]⟩]
private theorem success : checkAll pk2_29_29_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_8_0 lg mn ≤ 102423666944948532 := by decide +kernel
theorem cert : Cert pk2_29_29_8_0 ![5000000000000,1490000000000,0,0] 102423666944948532 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_8_0 102423666944948532 ≤ 104748584037406608 := by decide +kernel
end pk2_29_29_8_0_v

namespace pk2_29_29_9_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506142757518,0,0,419242336],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,64748652746,0,232467254],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1185852187],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11544168106,0,278254184],
![0,0,0,0],
![540431187604,413856082425,59146461579,1873989488],
![4074105960074,0,0,0],
![40604641029834,0,0,0],
![0,1069319494332,70772879806,0],
![35171898712610,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1394262462168,112743160336,19124444661,551293074]
  | some i => match i.val with
    | 1 => ![448875089306,121916476060,19124444661,401977357]
    | 3 => ![414177935484,121402093902,19240839861,437366605]
    | 4 => ![414177935484,121916476060,19124444661,437366605]
    | 5 => ![1414063684848,112743160336,19124444661,547652997]
    | 7 => ![1541862389670,112729650366,20639717061,495969912]
    | 9 => ![1387899990858,109523866098,22248612861,554215068]
    | 10 => ![1541110221408,112713796908,20629646961,496251954]
    | 12 => ![1327238383878,108656172821,22005231374,582450696]
    | 13 => ![1561969560588,113153564028,20908874661,488433510]
    | 15 => ![1812500794034,112743160336,19124444661,547652997]
    | 16 => ![2256857220762,135422505654,39385794561,361332198]
    | 17 => ![1477100555448,111364305984,19772800161,520243901]
    | 18 => ![1425809449818,110282961156,20653483574,539468694]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,121915696057,19123366242,140361184,2766584,103142248,3828346,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 56329940, 56329940, 56329940, 78914049, 56329940, 56329940, 56329940, 78914049, 53870589, 36900977, 81857068, 86967597, 137460021, 165603660],[5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 7180547, 7180547, 7180547, 5069250, 7180547, 7180547, 7180547, 5069250, 7517703, 11063389, 4879754, 4575791, 2830296, 2311258]⟩,
⟨67524,121401313899,19239761442,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 54283393, 54283393, 54283393, 76046988, 54283393, 54283393, 54283393, 76046988, 51913394, 36044806, 81347116, 87096925, 137356728, 165603660],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 7458777, 7458777, 7458777, 5267585, 7458777, 7458777, 7458777, 5267585, 7807413, 11330475, 4910085, 4569259, 2832564, 2311258]⟩,
⟨67524,121915696057,19123366242,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 54283393, 54283393, 54283393, 76046988, 54283393, 54283393, 54283393, 76046988, 51913394, 36044806, 81347116, 86967597, 137356728, 165603660],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 7458777, 7458777, 7458777, 5267585, 7458777, 7458777, 7458777, 5267585, 7807413, 11330475, 4910085, 4575791, 2832564, 2311258]⟩,
⟨52162,112742380333,19123422707,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 98579548, 62703040, 62703040, 62703040, 116845440, 62703040, 62703040, 62703040, 116845440, 58663885, 48228166, 86967597, 86967597, 138826595, 165603660],[3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 4021234, 6430345, 6430345, 6430345, 3357225, 6430345, 6430345, 6430345, 3357225, 6884126, 8417745, 4575791, 4575791, 2800285, 2311258]⟩,
⟨53724,112728870363,20638690929,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 106390230, 67671146, 67671146, 67671146, 127405584, 67671146, 67671146, 67671146, 127405584, 63311960, 51381669, 88651233, 88651233, 139207050, 166869529],[3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3709446, 5945392, 5945392, 5945392, 3061538, 5945392, 5945392, 5945392, 3061538, 6367828, 7891197, 4490750, 4490750, 2791930, 2290177]⟩,
⟨51492,109523086095,22247593877,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 72946215, 72946215, 72946215, 114683508, 72946215, 72946215, 72946215, 114683508, 68247223, 47582564, 88219237, 90438895, 138748706, 166555960],[3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 5501024, 5501024, 5501024, 3421076, 5501024, 5501024, 5501024, 3421076, 5893100, 8534377, 4512571, 4400455, 2801995, 2295399]⟩,
⟨54930,112713016905,20628623543,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 106338323, 67638130, 67638130, 67638130, 127343424, 67638130, 67638130, 67638130, 127343424, 63281070, 51363107, 88640044, 88640044, 139204811, 166867997],[3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3711251, 5948389, 5948389, 5948389, 3063279, 5948389, 5948389, 5948389, 3063279, 6371000, 7894122, 4491316, 4491316, 2791979, 2290202]⟩,
⟨51440,108655392818,22004205042,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 72148243, 72148243, 72148243, 109670976, 72148243, 72148243, 72148243, 109670976, 67500654, 46085706, 87327678, 90168471, 138568116, 166432413],[3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 5564550, 5564550, 5564550, 3595370, 5564550, 5564550, 5564550, 3595370, 5960868, 8817902, 4557604, 4414114, 2805961, 2297457]⟩,
⟨59598,113152784025,20907812673,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 107777640, 68553630, 68553630, 68553630, 129067050, 68553630, 68553630, 68553630, 129067050, 64137596, 51877822, 88950297, 88950297, 139266909, 166910480],[3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3661204, 5865287, 5865287, 5865287, 3015017, 5865287, 5865287, 5865287, 3015017, 6283062, 7813018, 4475645, 4475645, 2790615, 2289495]⟩,
⟨49350,112742380333,19123434637,0,0,0,0,[116011718, 118052051, 118052051, 118052051, 118052051, 118052051, 118052051, 118052051, 118052051, 118052051, 98579548, 62703040, 62703040, 62703040, 118052051, 62703040, 62703040, 62703040, 118052051, 58663885, 58059812, 86967597, 86967597, 140012737, 165603660],[3380569, 3323439, 3323439, 3323439, 3323439, 3323439, 3323439, 3323439, 3323439, 3323439, 4021234, 6430345, 6430345, 6430345, 3323439, 6430345, 6430345, 6430345, 3323439, 6884126, 6957991, 4575791, 4575791, 2774236, 2311258]⟩,
⟨29424,135421725651,39384870331,0,0,0,0,[170456466, 186486298, 170456466, 186486298, 186486298, 186486298, 186486298, 170456466, 186486298, 186486298, 146945235, 129133695, 129133695, 129133695, 186486298, 129133695, 129133695, 129133695, 186486298, 120815265, 69024536, 100990510, 109480208, 141335581, 168325730],[2230441, 2036824, 2230441, 2036824, 2036824, 2036824, 2036824, 2230441, 2036824, 2036824, 2621991, 3013150, 3013150, 3013150, 2036824, 3013150, 3013150, 3013150, 2036824, 3246069, 5822542, 3919311, 3602003, 2745185, 2265926]⟩,
⟨50208,111363525981,19771782815,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 101921585, 64828795, 64828795, 64828795, 122054244, 64828795, 64828795, 64828795, 122054244, 60652705, 49783636, 87687992, 87687992, 139014255, 166324055],[3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3879950, 6212098, 6212098, 6212098, 3211377, 6212098, 6212098, 6212098, 3211377, 6654825, 8148453, 4539404, 4539404, 2796164, 2299261]⟩,
⟨47855,110282181153,20652475769,0,0,0,0,[117816006, 117816006, 117816006, 117816006, 117816006, 117816006, 117816006, 117816006, 117816006, 117816006, 106461191, 67716283, 67716283, 67716283, 117816006, 67716283, 67716283, 67716283, 117816006, 63354188, 48518000, 88666529, 88666529, 138861562, 166633168],[3330049, 3330049, 3330049, 3330049, 3330049, 3330049, 3330049, 3330049, 3330049, 3330049, 3706979, 5941295, 5941295, 5941295, 3330049, 5941295, 5941295, 5941295, 3330049, 6363493, 8367567, 4489978, 4489978, 2799517, 2294113]⟩,
⟨47901,112742380333,19123421292,0,0,0,0,[115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 115209246, 98579548, 62703040, 62703040, 62703040, 115209246, 62703040, 62703040, 62703040, 115209246, 58663885, 47739561, 86967597, 86967597, 138767647, 165603660],[3403039, 3403039, 3403039, 3403039, 3403039, 3403039, 3403039, 3403039, 3403039, 3403039, 4021234, 6430345, 6430345, 6430345, 3403039, 6430345, 6430345, 6430345, 3403039, 6884126, 8504640, 4575791, 4575791, 2801579, 2311258]⟩]
private theorem success : checkAll pk2_29_29_9_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_29_9_0 lg mn ≤ 100928871459019435 := by decide +kernel
theorem cert : Cert pk2_29_29_9_0 ![5000000000000,1490000000000,0,0] 100928871459019435 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_29_9_0 100928871459019435 ≤ 103207777316552955 := by decide +kernel
end pk2_29_29_9_0_v

namespace pk2_29_4_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506142757518,0,0,419242336],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![709613627018,121748439621,531301475,211059505],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1112507909],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,4608622966,1068547778,156854658],
![0,0,0,0],
![8075528818,418076574787,70936429293,1466791436],
![6144668162622,0,0,0],
![39832643459514,0,0,0],
![0,994294415769,60771056170,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1610751237558,114471738774,21561877691,474027660]
  | some i => match i.val with
    | 1 => ![448875101376,119560201541,19657611689,401976920]
    | 3 => ![414177904920,119560216271,19657611689,437366520]
    | 4 => ![414177904920,119560216271,19657611689,437366520]
    | 5 => ![1414063684848,111364485642,19772799984,555612298]
    | 7 => ![1541862389670,112729650366,20639717005,495969912]
    | 9 => ![1387899990858,109523866098,22462049186,567836998]
    | 10 => ![1541110221408,112713796908,20629647386,496251954]
    | 12 => ![1327238383878,108655803312,22005231486,596179798]
    | 13 => ![1561969560588,113153564028,20908874417,488433510]
    | 15 => ![2538799535598,111364485642,19772799984,520244098]
    | 16 => ![3377390481046,142783882428,46444013486,361332198]
    | 17 => ![2158731554532,111364485642,19772799984,520244098]
    | 18 => ![2131949785328,112507892136,20498912126,499912506]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,119559421538,19656533270,140361184,2766584,103142248,3828346,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 124622845, 124622845, 104066499, 62731061, 62731061, 62731061, 124622845, 62731061, 62731061, 62731061, 131218819, 62731061, 41274909, 95998810, 102437564, 141853527, 169960505],[5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 3139455, 3139455, 3790246, 6427468, 6427468, 6427468, 3139455, 6427468, 6427468, 6427468, 2967359, 6427468, 9870641, 4130335, 3858137, 2733810, 2238701]⟩,
⟨67524,119559436268,19656533270,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 124622845, 124622845, 104066499, 61423510, 61423510, 61423510, 124622845, 61423510, 61423510, 61423510, 131218819, 61423510, 40418738, 95572722, 102437564, 141750234, 169960505],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 3139455, 3139455, 3790246, 6565955, 6565955, 6565955, 3139455, 6565955, 6565955, 6565955, 2967359, 6565955, 10081600, 4148347, 3858137, 2736079, 2238701]⟩,
⟨67524,119559436268,19656533270,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 124622845, 124622845, 104066499, 61423510, 61423510, 61423510, 124622845, 61423510, 61423510, 61423510, 131218819, 61423510, 40418738, 95572722, 102437564, 141750234, 169960505],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 3139455, 3139455, 3790246, 6565955, 6565955, 6565955, 3139455, 6565955, 6565955, 6565955, 2967359, 6565955, 10081600, 4148347, 3858137, 2736079, 2238701]⟩,
⟨52162,111363705639,19771778030,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 125333883, 125333883, 104660252, 66570736, 66570736, 66570736, 125333883, 66570736, 66570736, 66570736, 131929857, 65560191, 52602098, 101635976, 102565551, 143220101, 170088492],[3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3119546, 3119546, 3769601, 6045278, 6045278, 6045278, 3119546, 6045278, 6045278, 6045278, 2951744, 6137008, 7698894, 3892024, 3852726, 2703799, 2236569]⟩,
⟨53724,112728870363,20638690873,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 130685223, 130685223, 109128897, 69413087, 69413087, 69413087, 130685223, 69413087, 69413087, 69413087, 137281197, 68219446, 55755601, 103205369, 103528792, 143600556, 171051733],[3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 2979077, 2979077, 3614219, 5787272, 5787272, 5787272, 2979077, 5787272, 5787272, 5787272, 2834223, 5895622, 7254439, 3825678, 3812005, 2695444, 2223251]⟩,
⟨51492,109523086095,22461030202,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 141934186, 141934186, 118522361, 75387946, 75387946, 75387946, 141934186, 75387946, 75387946, 75387946, 148530160, 73809421, 51956496, 101314681, 105553606, 143142212, 170912805],[3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 2732039, 2732039, 3310271, 5313175, 5313175, 5313175, 2732039, 5313175, 5313175, 5313175, 2595596, 5432306, 7800621, 3905607, 3738537, 2705509, 2224929]⟩,
⟨54930,112713016905,20628623968,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 130623063, 130623063, 109076990, 69380071, 69380071, 69380071, 130623063, 69380071, 69380071, 69380071, 137219037, 68188556, 55737039, 103196131, 103517604, 143598317, 171040544],[3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 2980442, 2980442, 3616024, 5790269, 5790269, 5790269, 2980442, 5790269, 5790269, 5790269, 2835588, 5898425, 7256827, 3826068, 3812478, 2695493, 2223386]⟩,
⟨51440,108655023309,22004205154,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 139114324, 139114324, 116167632, 73890184, 73890184, 73890184, 139114324, 73890184, 73890184, 73890184, 145710298, 72408140, 50459638, 100569744, 104905766, 142961622, 170789258],[3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 2793966, 2793966, 3376204, 5425876, 5425876, 5425876, 2793966, 5425876, 5425876, 5425876, 2649112, 5543860, 8036481, 3937099, 3761064, 2709475, 2226421]⟩,
⟨59598,113152784025,20907812429,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 132346689, 132346689, 110516307, 70295570, 70295570, 70295570, 132346689, 70295570, 70295570, 70295570, 138942663, 69045082, 56251754, 103452288, 103827856, 143660415, 171267325],[3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 2942590, 2942590, 3565976, 5712039, 5712039, 5712039, 2942590, 5712039, 5712039, 5712039, 2797736, 5820677, 7190606, 3815239, 3799362, 2694129, 2220647]⟩,
⟨49350,111363705639,19771789960,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 125333883, 125333883, 104660252, 66570736, 66570736, 66570736, 125333883, 66570736, 66570736, 66570736, 131929857, 65560191, 80355538, 102565551, 102565551, 146568426, 170088492],[3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3119546, 3119546, 3769601, 6045278, 6045278, 6045278, 3119546, 6045278, 6045278, 6045278, 2951744, 6137008, 4969531, 3852726, 3852726, 2630266, 2236569]⟩,
⟨29424,142783102425,46443089256,0,0,0,0,[202924353, 202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 170456466, 154017338, 154017338, 154017338, 202924353, 154017338, 154017338, 154017338, 170456466, 147373729, 101048206, 125745993, 132200233, 149064901, 174964720],[1838276, 1838276, 2230441, 1838276, 1838276, 2230441, 1838276, 2230441, 1838276, 1838276, 2230441, 2504214, 2504214, 2504214, 1838276, 2504214, 2504214, 2504214, 2230441, 2614855, 3916872, 3108007, 2945806, 2586691, 2175988]⟩,
⟨50208,111363705639,19771782638,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 125333883, 125333883, 104660252, 66570736, 66570736, 66570736, 125333883, 66570736, 66570736, 66570736, 131929857, 65560191, 70977167, 102565551, 102565551, 145436968, 170088492],[3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3119546, 3119546, 3769601, 6045278, 6045278, 6045278, 3119546, 6045278, 6045278, 6045278, 2951744, 6137008, 5657778, 3852726, 3852726, 2655114, 2236569]⟩,
⟨47855,112507112133,20497904321,0,0,0,0,[126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 129816057, 129816057, 108403099, 68951432, 68951432, 68951432, 129816057, 68951432, 68951432, 68951432, 136412031, 67787529, 70316313, 103372342, 103372342, 145357239, 170895283],[3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 2998165, 2998165, 3639456, 5829178, 5829178, 5829178, 2998165, 5829178, 5829178, 5829178, 2853311, 5934828, 5710387, 3818619, 3818619, 2656865, 2225141]⟩,
⟨60285,114470958771,21560789306,0,0,0,0,[133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 133097934, 136377573, 136377573, 113882303, 72436565, 72436565, 72436565, 136377573, 72436565, 72436565, 72436565, 142973547, 71048159, 57455469, 104051337, 104553415, 143805637, 171366677],[2926092, 2926092, 2926092, 2926092, 2926092, 2926092, 2926092, 2926092, 2854068, 2854068, 3448935, 5541597, 5541597, 5541597, 2854068, 5541597, 5541597, 5541597, 2709214, 5652126, 7035742, 3790773, 3773315, 2690940, 2219447]⟩]
private theorem success : checkAll pk2_29_4_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_4_0_0 lg mn ≤ 108291296985016398 := by decide +kernel
theorem cert : Cert pk2_29_4_0_0 ![5000000000000,1490000000000,0,0] 108291296985016398 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_4_0_0 108291296985016398 ≤ 110683440609436228 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227845433640,0,0,516535113],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![869899335224,133717478341,2858917077,137672708],
![0,0,0,0],
![0,0,0,0],
![0,0,0,2839583806],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9474503906,0,0],
![0,0,0,0],
![126087144490,413250254138,69348453900,0],
![6144668162622,0,0,0],
![39832643459514,0,0,0],
![0,994761032944,63247920833,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1151785920000,102844678922,22322405059,518083992]
  | some i => match i.val with
    | 1 => ![448875101376,129052865127,17509654615,401976795]
    | 3 => ![414177904920,119191038699,19741144245,437366520]
    | 4 => ![414177904920,129052865127,17509654615,437366520]
    | 5 => ![1000409411010,98494873681,17696847390,600726564]
    | 7 => ![1080879674700,100361252442,18627934755,552504510]
    | 9 => ![982779510570,97573249946,18639871915,611291394]
    | 10 => ![1081006480536,100364851066,18630121139,552428439]
    | 12 => ![948615112200,96815813801,18042786299,635436036]
    | 13 => ![1112524087000,101463003874,20130705255,537029946]
    | 15 => ![2226485745446,98494873681,17696847390,591866892]
    | 16 => ![2955769511000,137816860676,41112657255,361332198]
    | 17 => ![1885606161210,99041368858,17827551764,586340892]
    | 18 => ![1761096298000,105029025424,21020857033,488131056]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129052085124,17508576196,140361184,2766584,103142248,3828346,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 125731865, 125731865, 104992588, 58283834, 58283834, 58283834, 125731865, 58283834, 58283834, 58283834, 125731865, 58283834, 41274909, 95998810, 99685492, 141853527, 169960505],[5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 3108403, 3108403, 3758045, 6929169, 6929169, 6929169, 3108403, 6929169, 6929169, 6929169, 3108403, 6929169, 9870641, 4130335, 3974480, 2733810, 2238701]⟩,
⟨67524,119190258696,19740065826,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 139506492, 139506492, 116495112, 56976283, 56976283, 56976283, 139506492, 56976283, 56976283, 56976283, 139506492, 56976283, 40418738, 95572722, 102164925, 141750234, 169960505],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 2785354, 2785354, 3367034, 7097392, 7097392, 7097392, 2785354, 7097392, 7097392, 7097392, 2785354, 7097392, 10081600, 4148347, 3869663, 2736079, 2238701]⟩,
⟨67524,129052085124,17508576196,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 125731865, 125731865, 104992588, 56976283, 56976283, 56976283, 125731865, 56976283, 56976283, 56976283, 125731865, 56976283, 40418738, 95572722, 99685492, 141750234, 169960505],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 3108403, 3108403, 3758045, 7097392, 7097392, 7097392, 3108403, 7097392, 7097392, 7097392, 3108403, 7097392, 10081600, 4148347, 3974480, 2736079, 2238701]⟩,
⟨52162,98494093678,17695825436,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 126887374, 126887374, 105957497, 67395860, 67395860, 67395860, 126887374, 67395860, 67395860, 67395860, 126887374, 63054409, 49262099, 99893484, 99893484, 142817145, 170168497],[3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3076048, 3076048, 3724493, 5970380, 5970380, 5970380, 3076048, 5970380, 5970380, 5970380, 3076048, 6394270, 8238745, 3965688, 3965688, 2712648, 2235237]⟩,
⟨53724,100360472439,18626908623,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 132634828, 132634828, 110756918, 70448606, 70448606, 70448606, 132634828, 70448606, 70448606, 70448606, 132634828, 65910506, 51247744, 100928026, 100928026, 143056704, 170854306],[3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 2936262, 2936262, 3557610, 5699856, 5699856, 5699856, 2936262, 5699856, 5699856, 5699856, 2936262, 6105209, 7912299, 3921952, 3921952, 2707387, 2225636]⟩,
⟨51492,97572469943,18638852931,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 132708515, 132708515, 110818450, 69817561, 69817561, 69817561, 132708515, 69817561, 69817561, 69817561, 132708515, 65947123, 48827072, 99757270, 100941289, 142764661, 170654509],[3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 2934644, 2934644, 3555470, 5750557, 5750557, 5750557, 2934644, 5750557, 5750557, 5750557, 2934644, 6101885, 8314059, 3971446, 3921392, 2713801, 2228049]⟩,
⟨54930,100364071063,18629097721,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 129133695, 129133695, 110768188, 70455775, 70455775, 70455775, 132648324, 70455775, 70455775, 70455775, 129133695, 65917212, 51250874, 100930455, 100930455, 143057081, 170854564],[3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3013150, 3013150, 3557218, 5699285, 5699285, 5699285, 2935966, 5699285, 5699285, 5699285, 3013150, 6104600, 7911806, 3921850, 3921850, 2707379, 2225633]⟩,
⟨51440,96815033798,18041759967,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 129022801, 129022801, 107740689, 68530087, 68530087, 68530087, 129022801, 68530087, 68530087, 68530087, 129022801, 64115572, 47984048, 99337725, 100277861, 142662954, 170552873],[3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3016256, 3016256, 3662489, 5867424, 5867424, 5867424, 3016256, 5867424, 5867424, 5867424, 3016256, 6285323, 8460008, 3989182, 3949438, 2716034, 2229277]⟩,
⟨59598,101462223871,20129643267,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 141911189, 141911189, 118503157, 74706939, 74706939, 74706939, 141911189, 74706939, 74706939, 74706939, 141911189, 70520231, 52028586, 101350557, 102597771, 143150909, 170918755],[3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 2732544, 2732544, 3310808, 5360856, 5360856, 5360856, 2732544, 5360856, 5360856, 5360856, 2732544, 5694154, 7789262, 3904090, 3851364, 2705318, 2224857]⟩,
⟨49350,98494093678,17695837366,0,0,0,0,[107999498, 107999498, 107999498, 107999498, 107999498, 107999498, 107999498, 107999498, 126887374, 126887374, 105957497, 67395860, 67395860, 67395860, 126887374, 67395860, 67395860, 67395860, 126887374, 63054409, 79516167, 99893484, 99893484, 146467159, 170168497],[3653490, 3653490, 3653490, 3653490, 3653490, 3653490, 3653490, 3653490, 3076048, 3076048, 3724493, 5970380, 5970380, 5970380, 3076048, 5970380, 5970380, 5970380, 3076048, 6394270, 5027597, 3965688, 3965688, 2632490, 2235237]⟩,
⟨29424,137816080673,41111733025,0,0,0,0,[170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 226657550, 144169008, 144169008, 144169008, 170456466, 144169008, 144169008, 144169008, 170456466, 134882047, 97511620, 123985952, 125911051, 148638228, 174672819],[2230441, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 1838276, 1838276, 1838276, 1642824, 2682960, 2682960, 2682960, 2230441, 2682960, 2682960, 2682960, 2230441, 2886911, 4066381, 3157289, 3103385, 2593797, 2179514]⟩,
⟨50208,99040588855,17826534418,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 127694192, 127694192, 106631233, 67824400, 67824400, 67824400, 127694192, 67824400, 67824400, 67824400, 127694192, 63455343, 71104783, 100038711, 100038711, 145452365, 170313724],[3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3053457, 3053457, 3701066, 5931481, 5931481, 5931481, 3053457, 5931481, 5931481, 5931481, 3053457, 6353107, 5647618, 3959548, 3959548, 2654776, 2232818]⟩,
⟨47855,105028245421,21019849228,0,0,0,0,[129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 147405954, 147405954, 123091569, 78294253, 78294253, 78294253, 147405954, 78294253, 78294253, 78294253, 147405954, 73250758, 68032437, 103586828, 103586828, 145081700, 172239676],[3013150, 3013150, 3013150, 3013150, 3013150, 3013150, 3013150, 3013150, 2614319, 2614319, 3182332, 5112125, 5112125, 5112125, 2614319, 5112125, 5112125, 5112125, 2614319, 5476780, 5912597, 3809552, 3809552, 2662916, 2208902]⟩,
⟨60285,102843898919,22321316674,0,0,0,0,[122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 122530412, 155440201, 155440201, 129800580, 76186509, 76186509, 76186509, 146945235, 76186509, 76186509, 76186509, 155440201, 76186509, 52997392, 101832700, 105032993, 143267791, 170998718],[3198044, 3198044, 3198044, 3198044, 3198044, 3198044, 3198044, 3198044, 2480518, 2480518, 2998505, 5257933, 5257933, 5257933, 2621991, 5257933, 5257933, 5257933, 2480518, 5257933, 7642349, 3883707, 3756640, 2702752, 2223891]⟩]
private theorem success : checkAll pk2_29_4_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_4_4_0 lg mn ≤ 103426134737296288 := by decide +kernel
theorem cert : Cert pk2_29_4_4_0 ![5000000000000,1490000000000,0,0] 103426134737296288 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_4_4_0 103426134737296288 ≤ 105818278361716118 := by decide +kernel
end pk2_29_4_4_0_v

namespace pk2_29_5_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506142757518,0,0,419242336],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![709613627018,121748439621,531301475,211059505],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1112507909],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,4608622966,1068547778,156854658],
![0,0,0,0],
![8075528818,418076574787,70936429293,1466791436],
![6144668162622,0,0,0],
![39832643459514,0,0,0],
![0,994294415769,60771056170,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1505723446548,111967752732,20155951587,512785798]
  | some i => match i.val with
    | 1 => ![448875101376,119560201541,19657611689,401976920]
    | 3 => ![414177904920,119560216271,19657611689,437366520]
    | 4 => ![414177904920,119560216271,19657611689,437366520]
    | 5 => ![1414063684848,111364485642,19772799984,555612298]
    | 7 => ![1541862389670,112729650366,20639717005,495969912]
    | 9 => ![1387899990858,109523866098,22462049186,567836998]
    | 10 => ![1541110221408,112713796908,20629647386,496251954]
    | 12 => ![1327238383878,108655803312,22005231486,596179798]
    | 13 => ![1561969560588,113153564028,20908874417,488433510]
    | 15 => ![2075892713718,111364485642,19772799984,520244098]
    | 16 => ![2831386932878,142783882428,40168344986,361332198]
    | 17 => ![1735605847377,111364485642,19772799984,520244098]
    | 18 => ![1555459370654,112507892136,20498912126,499912506]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,119559421538,19656533270,140361184,2766584,103142248,3828346,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 124622845, 124622845, 104066499, 62731061, 62731061, 62731061, 124622845, 62731061, 62731061, 62731061, 131218819, 62731061, 41274909, 95998810, 102437564, 141853527, 169960505],[5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 3139455, 3139455, 3790246, 6427468, 6427468, 6427468, 3139455, 6427468, 6427468, 6427468, 2967359, 6427468, 9870641, 4130335, 3858137, 2733810, 2238701]⟩,
⟨67524,119559436268,19656533270,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 124622845, 124622845, 104066499, 61423510, 61423510, 61423510, 124622845, 61423510, 61423510, 61423510, 131218819, 61423510, 40418738, 95572722, 102437564, 141750234, 169960505],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 3139455, 3139455, 3790246, 6565955, 6565955, 6565955, 3139455, 6565955, 6565955, 6565955, 2967359, 6565955, 10081600, 4148347, 3858137, 2736079, 2238701]⟩,
⟨67524,119559436268,19656533270,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 124622845, 124622845, 104066499, 61423510, 61423510, 61423510, 124622845, 61423510, 61423510, 61423510, 131218819, 61423510, 40418738, 95572722, 102437564, 141750234, 169960505],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 3139455, 3139455, 3790246, 6565955, 6565955, 6565955, 3139455, 6565955, 6565955, 6565955, 2967359, 6565955, 10081600, 4148347, 3858137, 2736079, 2238701]⟩,
⟨52162,111363705639,19771778030,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 125333883, 125333883, 104660252, 66570736, 66570736, 66570736, 125333883, 66570736, 66570736, 66570736, 131929857, 65560191, 52602098, 101635976, 102565551, 143220101, 170088492],[3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3119546, 3119546, 3769601, 6045278, 6045278, 6045278, 3119546, 6045278, 6045278, 6045278, 2951744, 6137008, 7698894, 3892024, 3852726, 2703799, 2236569]⟩,
⟨53724,112728870363,20638690873,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 130685223, 130685223, 109128897, 69413087, 69413087, 69413087, 130685223, 69413087, 69413087, 69413087, 137281197, 68219446, 55755601, 103205369, 103528792, 143600556, 171051733],[3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 2979077, 2979077, 3614219, 5787272, 5787272, 5787272, 2979077, 5787272, 5787272, 5787272, 2834223, 5895622, 7254439, 3825678, 3812005, 2695444, 2223251]⟩,
⟨51492,109523086095,22461030202,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 141934186, 141934186, 118522361, 75387946, 75387946, 75387946, 141934186, 75387946, 75387946, 75387946, 148530160, 73809421, 51956496, 101314681, 105553606, 143142212, 170912805],[3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 2732039, 2732039, 3310271, 5313175, 5313175, 5313175, 2732039, 5313175, 5313175, 5313175, 2595596, 5432306, 7800621, 3905607, 3738537, 2705509, 2224929]⟩,
⟨54930,112713016905,20628623968,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 130623063, 130623063, 109076990, 69380071, 69380071, 69380071, 130623063, 69380071, 69380071, 69380071, 137219037, 68188556, 55737039, 103196131, 103517604, 143598317, 171040544],[3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 2980442, 2980442, 3616024, 5790269, 5790269, 5790269, 2980442, 5790269, 5790269, 5790269, 2835588, 5898425, 7256827, 3826068, 3812478, 2695493, 2223386]⟩,
⟨51440,108655023309,22004205154,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 139114324, 139114324, 116167632, 73890184, 73890184, 73890184, 139114324, 73890184, 73890184, 73890184, 145710298, 72408140, 50459638, 100569744, 104905766, 142961622, 170789258],[3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 2793966, 2793966, 3376204, 5425876, 5425876, 5425876, 2793966, 5425876, 5425876, 5425876, 2649112, 5543860, 8036481, 3937099, 3761064, 2709475, 2226421]⟩,
⟨59598,113152784025,20907812429,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 132346689, 132346689, 110516307, 70295570, 70295570, 70295570, 132346689, 70295570, 70295570, 70295570, 138942663, 69045082, 56251754, 103452288, 103827856, 143660415, 171267325],[3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 2942590, 2942590, 3565976, 5712039, 5712039, 5712039, 2942590, 5712039, 5712039, 5712039, 2797736, 5820677, 7190606, 3815239, 3799362, 2694129, 2220647]⟩,
⟨49350,111363705639,19771789960,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 125333883, 125333883, 104660252, 66570736, 66570736, 66570736, 125333883, 66570736, 66570736, 66570736, 131929857, 65560191, 68933075, 102565551, 102565551, 145190358, 170088492],[3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3119546, 3119546, 3769601, 6045278, 6045278, 6045278, 3119546, 6045278, 6045278, 6045278, 2951744, 6137008, 5830844, 3852726, 3852726, 2660530, 2236569]⟩,
⟨29424,142783102425,40167420756,0,0,0,0,[202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 133441375, 133441375, 133441375, 202924353, 133441375, 133441375, 133441375, 170456466, 128123212, 87575281, 119040966, 125227268, 147439455, 173852697],[1838276, 2230441, 1838276, 1838276, 2230441, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 2918550, 2918550, 2918550, 1838276, 2918550, 2918550, 2918550, 2230441, 3041444, 4545097, 3295750, 3122531, 2613761, 2189419]⟩,
⟨50208,111363705639,19771782638,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 125333883, 125333883, 104660252, 66570736, 66570736, 66570736, 125333883, 66570736, 66570736, 66570736, 131929857, 65560191, 60536321, 102565551, 102565551, 144177328, 170088492],[3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3119546, 3119546, 3769601, 6045278, 6045278, 6045278, 3119546, 6045278, 6045278, 6045278, 2951744, 6137008, 6668244, 3852726, 3852726, 2682777, 2236569]⟩,
⟨47855,112507112133,20497904321,0,0,0,0,[126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 126536418, 129816057, 129816057, 108403099, 68951432, 68951432, 68951432, 129816057, 68951432, 68951432, 68951432, 136412031, 67787529, 56091114, 103372342, 103372342, 143641034, 170895283],[3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 3085875, 2998165, 2998165, 3639456, 5829178, 5829178, 5829178, 2998165, 5829178, 5829178, 5829178, 2853311, 5934828, 7211273, 3818619, 3818619, 2694555, 2225141]⟩,
⟨54277,111966972729,20154894744,0,0,0,0,[124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 124419378, 127699017, 127699017, 106635261, 67826971, 67826971, 67826971, 127699017, 67826971, 67826971, 67826971, 134294991, 66735503, 54863851, 102761575, 102991275, 143492971, 170514216],[3145153, 3145153, 3145153, 3145153, 3145153, 3145153, 3145153, 3145153, 3053322, 3053322, 3700926, 5931247, 5931247, 5931247, 3053322, 5931247, 5931247, 5931247, 2899803, 6030322, 7375919, 3844439, 3834729, 2697806, 2229743]⟩]
private theorem success : checkAll pk2_29_5_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_5_0_0 lg mn ≤ 106213248152065996 := by decide +kernel
theorem cert : Cert pk2_29_5_0_0 ![5000000000000,1490000000000,0,0] 106213248152065996 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_5_0_0 106213248152065996 ≤ 108538165244524072 := by decide +kernel
end pk2_29_5_0_0_v

namespace pk2_29_5_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![227845433640,0,0,516535113],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![869899335224,133717478341,2858917077,137672708],
![0,0,0,0],
![0,0,0,0],
![0,0,0,2838309521],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9474503906,0,0],
![0,0,0,0],
![126087144490,413250254138,69520656022,0],
![6144668162622,0,0,0],
![39832643459514,0,0,0],
![0,994729954485,63086133867,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1070207478090,100699171149,18444010234,558899891]
  | some i => match i.val with
    | 1 => ![448875101376,129098893784,17499239633,401976795]
    | 3 => ![414177904920,119233648328,19731502672,437366520]
    | 4 => ![414177904920,129098893784,17499239633,437366520]
    | 5 => ![1000409411010,98696107225,17655322133,600726564]
    | 7 => ![1080879674700,100361252442,18627935033,552504510]
    | 9 => ![982779510570,97573249946,18639871915,611291394]
    | 10 => ![1081006480536,100364851066,18630121139,552428777]
    | 12 => ![948615112200,96815706645,18042786533,635436036]
    | 13 => ![1112524087000,101463003874,20130705103,537702977]
    | 15 => ![1623474588742,98696107225,17655322133,587616077]
    | 16 => ![2238958120000,137816860676,32873755133,361332198]
    | 17 => ![1333279425510,99041368858,17827551764,580335077]
    | 18 => ![1296001477350,100053974866,18441601733,558983538]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129098113781,17498161214,140361184,2766584,103142248,3828346,[71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 71991542, 125667574, 125667574, 104938902, 58283834, 58283834, 58283834, 125667574, 58283834, 58283834, 58283834, 125667574, 58283834, 41274909, 95998810, 99865256, 141853527, 169960505],[5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 5577025, 3110203, 3110203, 3759911, 6929169, 6929169, 6929169, 3110203, 6929169, 6929169, 6929169, 3110203, 6929169, 9870641, 4130335, 3966881, 2733810, 2238701]⟩,
⟨67524,119232868325,19730424253,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 139446976, 139446976, 116445413, 56976283, 56976283, 56976283, 139446976, 56976283, 56976283, 56976283, 139446976, 56976283, 40418738, 95572722, 102345548, 141750234, 169960505],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 2786661, 2786661, 3368426, 7097392, 7097392, 7097392, 2786661, 7097392, 7097392, 7097392, 2786661, 7097392, 10081600, 4148347, 3862027, 2736079, 2238701]⟩,
⟨67524,129098113781,17498161214,129511539,3004853,95169554,4165391,[68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 68300354, 125667574, 125667574, 104938902, 56976283, 56976283, 56976283, 125667574, 56976283, 56976283, 56976283, 125667574, 56976283, 40418738, 95572722, 99865256, 141750234, 169960505],[5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 5888277, 3110203, 3110203, 3759911, 7097392, 7097392, 7097392, 3110203, 7097392, 7097392, 7097392, 3110203, 7097392, 10081600, 4148347, 3966881, 2736079, 2238701]⟩,
⟨52162,98695327222,17654300179,0,0,0,0,[106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 106426528, 126631045, 126631045, 105743450, 67259712, 67259712, 67259712, 126631045, 67259712, 67259712, 67259712, 126631045, 62927031, 49262099, 99973769, 100038681, 142817145, 170133930],[3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3708184, 3083225, 3083225, 3731936, 5982739, 5982739, 5982739, 3083225, 5982739, 5982739, 5982739, 3083225, 6407348, 8238745, 3962293, 3959549, 2712648, 2235812]⟩,
⟨53724,100360472439,18626908901,0,0,0,0,[114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 114987192, 132634828, 132634828, 110756918, 70448606, 70448606, 70448606, 132634828, 70448606, 70448606, 70448606, 132634828, 65910506, 51247744, 100961958, 101119362, 143056704, 170854306],[3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 3410517, 2936262, 2936262, 3557610, 5699856, 5699856, 5699856, 2936262, 5699856, 5699856, 5699856, 2936262, 6105209, 7912299, 3920518, 3913864, 2707387, 2225636]⟩,
⟨51492,97572469943,18638852931,0,0,0,0,[104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 104551008, 132708515, 132708515, 110818450, 69817561, 69817561, 69817561, 132708515, 69817561, 69817561, 69817561, 132708515, 65947123, 48827072, 99757270, 101132625, 142764661, 170654509],[3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 3773399, 2934644, 2934644, 3555470, 5750557, 5750557, 5750557, 2934644, 5750557, 5750557, 5750557, 2934644, 6101885, 8314059, 3971446, 3913303, 2713801, 2228049]⟩,
⟨54930,100364071063,18629097721,0,0,0,0,[115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 115000688, 132648324, 132648324, 110768188, 70455775, 70455775, 70455775, 132648324, 70455775, 70455775, 70455775, 132648324, 65917212, 51250874, 100963516, 101121791, 143057081, 170854564],[3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 3410047, 2935966, 2935966, 3557218, 5699285, 5699285, 5699285, 2935966, 5699285, 5699285, 5699285, 2935966, 6104600, 7911806, 3920452, 3913761, 2707379, 2225633]⟩,
⟨51440,96814926642,18041760201,0,0,0,0,[100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 100916496, 129022801, 129022801, 107740689, 68530087, 68530087, 68530087, 129022801, 68530087, 68530087, 68530087, 129022801, 64115572, 47984048, 99337725, 100469197, 142662954, 170564446],[3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3922440, 3016256, 3016256, 3662489, 5867424, 5867424, 5867424, 3016256, 5867424, 5867424, 5867424, 3016256, 6285323, 8460008, 3989182, 3941349, 2716034, 2229137]⟩,
⟨59598,101462223871,20129643115,0,0,0,0,[118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 118353620, 141911189, 141911189, 118503157, 74706939, 74706939, 74706939, 141911189, 74706939, 74706939, 74706939, 141911189, 70520231, 52028586, 101350557, 102789106, 143150909, 170918755],[3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 3314995, 2732544, 2732544, 3310808, 5360856, 5360856, 5360856, 2732544, 5360856, 5360856, 5360856, 2732544, 5694154, 7789262, 3904090, 3843275, 2705318, 2224857]⟩,
⟨49350,98695327222,17654312109,0,0,0,0,[108753993, 108753993, 108753993, 108753993, 108753993, 108753993, 108753993, 108753993, 126631045, 126631045, 105743450, 67259712, 67259712, 67259712, 126631045, 67259712, 67259712, 67259712, 126631045, 62927031, 64636555, 100038681, 100038681, 144672002, 170133930],[3627255, 3627255, 3627255, 3627255, 3627255, 3627255, 3627255, 3627255, 3083225, 3083225, 3731936, 5982739, 5982739, 5982739, 3083225, 5982739, 5982739, 5982739, 3083225, 6407348, 6231835, 3959549, 3959549, 2671914, 2235812]⟩,
⟨29424,137816080673,32872830903,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 202924353, 202924353, 202924353, 170456466, 117156213, 117156213, 117156213, 170456466, 117156213, 117156213, 117156213, 170456466, 109609340, 79823925, 115183374, 116948051, 146504289, 173212918],[2230441, 2230441, 2230441, 2230441, 1838276, 2230441, 2230441, 1838276, 1838276, 1838276, 2230441, 3348523, 3348523, 3348523, 2230441, 3348523, 3348523, 3348523, 2230441, 3597513, 5006307, 3403763, 3354352, 2631675, 2197147]⟩,
⟨50208,99040588855,17826534418,0,0,0,0,[110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 110046556, 127694192, 127694192, 106631233, 67824400, 67824400, 67824400, 127694192, 67824400, 67824400, 67824400, 127694192, 63455343, 57475838, 100230047, 100230047, 143808095, 170325296],[3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3582310, 3053457, 3053457, 3701066, 5931481, 5931481, 5931481, 3053457, 5931481, 5931481, 5931481, 3053457, 6353107, 7033122, 3951459, 3951459, 2690886, 2232625]⟩,
⟨47855,100053194863,18440593928,0,0,0,0,[113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 113836988, 131484624, 131484624, 109796439, 69837678, 69837678, 69837678, 131484624, 69837678, 69837678, 69837678, 131484624, 65338932, 56555985, 100912325, 100912325, 143697119, 170456466],[3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 3450511, 2961522, 2961522, 3591007, 5748731, 5748731, 5748731, 2961522, 5748731, 5748731, 5748731, 2961522, 6159724, 7151465, 3922616, 3922616, 2693323, 2230441]⟩,
⟨54277,100698391146,18442953391,0,0,0,0,[113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 113851856, 131499492, 131499492, 109808854, 69845575, 69845575, 69845575, 131499492, 69845575, 69845575, 69845575, 131499492, 65346320, 50984402, 100830902, 100915001, 143024933, 170832570],[3449994, 3449994, 3449994, 3449994, 3449994, 3449994, 3449994, 3449994, 2961195, 2961195, 3590576, 5748014, 5748014, 5748014, 2961195, 5748014, 5748014, 5748014, 2961195, 6158965, 7953794, 3926058, 3922503, 2708085, 2225898]⟩]
private theorem success : checkAll pk2_29_5_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_5_4_0 lg mn ≤ 100708828496617867 := by decide +kernel
theorem cert : Cert pk2_29_5_4_0 ![5000000000000,1490000000000,0,0] 100708828496617867 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_5_4_0 100708828496617867 ≤ 103033745589075943 := by decide +kernel
end pk2_29_5_4_0_v

namespace pk2_29_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![788938958682,0,0,355069674],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![145939309546,87586534092,51046232,212513647],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1052431083],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7217351312,317386263,233074174],
![0,0,0,0],
![204728986164,439427783770,64749238552,1734584320],
![5723766379712,0,0,0],
![40337769901386,0,0,0],
![0,992531745857,69185268292,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2067104695374,124095708210,23085011385,440578224]
  | some i => match i.val with
    | 1 => ![448875101376,123960617939,18662007285,401977308]
    | 3 => ![414177904920,123960617939,18662007285,437366520]
    | 4 => ![414177904920,123960617939,18662007285,437366520]
    | 5 => ![1829428115042,119847224912,20430687491,562742022]
    | 7 => ![2008419219042,122981401440,22429622385,454971114]
    | 9 => ![1805241583422,119552774074,26043624105,509386104]
    | 10 => ![2006541144042,122945750136,22408647885,455431842]
    | 12 => ![1703874014042,120107394579,25924650885,541083834]
    | 13 => ![2010515848512,123021217344,22453038237,454456926]
    | 15 => ![3065395855662,119729041380,20328747885,571995522]
    | 16 => ![4165865363042,147594864580,51938198213,297801468]
    | 17 => ![2480446548492,121406823404,21503509188,475310082]
    | 18 => ![2570874940042,122734101564,22284165285,458165592]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,123959837936,18660928866,140361184,2766584,103142248,3828346,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 95391791, 95391791, 95391791, 61354200, 61354200, 61354200, 95391791, 61354200, 61354200, 61354200, 95391791, 58375513, 39196622, 89795764, 93088440, 141853527, 169960505],[4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4155996, 4155996, 4155996, 6573946, 6573946, 6573946, 4155996, 6573946, 6573946, 6573946, 4155996, 6917374, 10401654, 4432940, 4266626, 2733810, 2238701]⟩,
⟨67524,123959837936,18660928866,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 89369676, 93088440, 141750234, 169960505],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4271099, 4271099, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 6573946, 6573946, 4271099, 6917374, 10640934, 4454462, 4266626, 2736079, 2238701]⟩,
⟨67524,123959837936,18660928866,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 89369676, 93088440, 141750234, 169960505],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4271099, 4271099, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 6573946, 6573946, 4271099, 6917374, 10640934, 4454462, 4266626, 2736079, 2238701]⟩,
⟨52162,119846444909,20429665537,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126430364, 126430364, 105575871, 67153152, 67153152, 67153152, 126430364, 67153152, 67153152, 67153152, 128389539, 63800913, 53795003, 95053640, 95053640, 143614755, 171236088],[3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3088844, 3088844, 3737763, 5992411, 5992411, 5992411, 3088844, 5992411, 5992411, 5992411, 3033987, 6317629, 7528493, 4170292, 4170292, 2695132, 2221024]⟩,
⟨53724,122980621437,22428596253,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138769468, 138769468, 115879659, 73707037, 73707037, 73707037, 138769468, 73707037, 73707037, 73707037, 140728643, 69932615, 58211699, 97274679, 97274679, 144147609, 171600632],[2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2801539, 2801539, 3384267, 5440457, 5440457, 5440457, 2801539, 5440457, 5440457, 5440457, 2758514, 5740933, 6938450, 4076397, 4076397, 2683430, 2216621]⟩,
⟨51492,119551994071,26042605121,0,0,0,0,[124447917, 124447917, 124447917, 124447917, 124447917, 124447917, 124447917, 124447917, 134508534, 134508534, 134508534, 85556223, 85556223, 85556223, 134508534, 85556223, 85556223, 85556223, 134508534, 81018510, 53198188, 96763878, 101290236, 143542752, 171186828],[3144354, 3144354, 3144354, 3144354, 3144354, 3144354, 3144354, 3144354, 2895114, 2895114, 2895114, 4659737, 4659737, 4659737, 2895114, 4659737, 4659737, 4659737, 2895114, 4929629, 7613686, 4097991, 3906640, 2696713, 2221619]⟩,
⟨54930,122944970133,22407624467,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138639996, 138639996, 115771543, 73638268, 73638268, 73638268, 138639996, 73638268, 73638268, 73638268, 140599171, 69868276, 58165356, 97251374, 97251374, 144142018, 171596807],[2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2804383, 2804383, 3387294, 5445931, 5445931, 5445931, 2804383, 5445931, 5445931, 5445931, 2761357, 5746055, 6944412, 4077382, 4077382, 2683553, 2216667]⟩,
⟨51440,120106614576,25923624553,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 127520553, 127520553, 127520553, 84128303, 84128303, 84128303, 127520553, 84128303, 84128303, 84128303, 127520553, 80653561, 50696888, 95519064, 101158044, 143240981, 170980377],[3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3058319, 3058319, 3058319, 4744666, 4744666, 4744666, 3058319, 4744666, 4744666, 4744666, 3058319, 4951336, 7999098, 4150616, 3912228, 2703340, 2224113]⟩,
⟨59598,123020437341,22451976249,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138914010, 138914010, 116000359, 73783810, 73783810, 73783810, 138914010, 73783810, 73783810, 73783810, 140873185, 70004443, 58263437, 97300696, 97300696, 144153851, 171604902],[2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2798365, 2798365, 3380887, 5434345, 5434345, 5434345, 2798365, 5434345, 5434345, 5434345, 2755340, 5735215, 6931793, 4075297, 4075297, 2683293, 2216570]⟩,
⟨49350,119728261377,20327737861,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125801106, 125801106, 105050408, 66818923, 66818923, 66818923, 125801106, 66818923, 66818923, 66818923, 127760281, 63488214, 84293145, 94940374, 94940374, 147294216, 171812439],[3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3106464, 3106464, 3756034, 6022750, 6022750, 6022750, 3106464, 6022750, 6022750, 6022750, 3051606, 6349733, 4734862, 4175080, 4175080, 2616179, 2214063]⟩,
⟨29424,147594084577,51937273983,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 250671240, 250671240, 250671240, 170456466, 170456466, 170456466, 202924353, 170456466, 146945235, 170456466, 250671240, 160449719, 111447799, 125752773, 130061985, 150570300, 175994616],[1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1445062, 1445062, 1445062, 2230441, 2230441, 2230441, 1838276, 2230441, 2621991, 2230441, 1445062, 2397091, 3533587, 3107817, 2992764, 2561620, 2163548]⟩,
⟨50208,121406043401,21502491842,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 133052720, 133052720, 111105880, 70670600, 70670600, 70670600, 133052720, 70670600, 70670600, 70670600, 135011895, 67091777, 69859219, 96245664, 96245664, 145552829, 172561991],[2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2927085, 2927085, 3545476, 5682183, 5682183, 5682183, 2927085, 5682183, 5682183, 5682183, 2884059, 5997982, 5746776, 4119899, 4119899, 2652570, 2205009]⟩,
⟨47855,122733321561,22283157480,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137871583, 137871583, 115129878, 73230127, 73230127, 73230127, 137871583, 73230127, 73230127, 73230127, 139830757, 69486427, 72090585, 97113060, 97113060, 145822033, 172746163],[2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2821258, 2821258, 3405555, 5478423, 5478423, 5478423, 2821258, 5478423, 5478423, 5478423, 2778232, 5780615, 5569140, 4083230, 4083230, 2646658, 2202785]⟩,
⟨60285,124094928207,23083923000,0,0,0,0,[142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142815078, 142815078, 119257952, 75855853, 75855853, 75855853, 142815078, 75855853, 75855853, 75855853, 144774253, 71943010, 59659797, 98002889, 98002889, 144322315, 171720154],[2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 2712694, 2712694, 3289674, 5280807, 5280807, 5280807, 2712694, 5280807, 5280807, 5280807, 2669668, 5580888, 6769303, 4045612, 4045612, 2679593, 2215177]⟩]
private theorem success : checkAll pk2_29_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_8_0_0 lg mn ≤ 112668925530199314 := by decide +kernel
theorem cert : Cert pk2_29_8_0_0 ![5000000000000,1490000000000,0,0] 112668925530199314 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_8_0_0 112668925530199314 ≤ 115061069154619144 := by decide +kernel
end pk2_29_8_0_0_v

namespace pk2_29_8_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![788938958682,0,0,355069674],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,55154149061,0,214288605],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047532337],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11726895097,0,266266713],
![0,0,0,0],
![257634986440,469628023440,63724817018,1763398352],
![5711321878132,0,0,0],
![40443247712236,0,0,0],
![0,991486250490,70299372854,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2067104695374,124095708210,23085011138,440578224]
  | some i => match i.val with
    | 1 => ![448875101242,122728714882,18940756714,401977025]
    | 3 => ![414177904920,122728714882,18940756714,437366520]
    | 4 => ![414177904920,122728714882,18940756714,437366520]
    | 5 => ![1829428115042,119847234307,20430687814,570499065]
    | 7 => ![2008419219042,122981401440,22429622404,454971114]
    | 9 => ![1794370715042,119393292868,26202507012,512785350]
    | 10 => ![2006541144042,122945750136,22408647859,455431842]
    | 12 => ![1703874014042,118875491522,25924650692,541083834]
    | 13 => ![2010515848512,123021217344,22453038224,454456926]
    | 15 => ![3065395855662,119996606691,20328747640,579752225]
    | 16 => ![4319816565844,163488040382,49988498614,361332198]
    | 17 => ![2593744288752,121406823404,21503509414,475309799]
    | 18 => ![2570874940042,122734101564,22284165008,458165592]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122727934879,18939678295,140361184,2766584,103142248,3828346,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 62100784, 62100784, 62100784, 85331174, 62100784, 62100784, 62100784, 85331174, 58100425, 36900977, 88500477, 91850546, 141853527, 169960505],[4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 6492177, 6492177, 6492177, 4673122, 6492177, 6492177, 6492177, 4673122, 6952766, 11063389, 4498365, 4329152, 2733810, 2238701]⟩,
⟨67524,122727934879,18939678295,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 88074389, 91850546, 141750234, 169960505],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 6492177, 6492177, 6492177, 4815388, 6492177, 6492177, 6492177, 4815388, 6952766, 11330475, 4519887, 4329152, 2736079, 2238701]⟩,
⟨67524,122727934879,18939678295,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 88074389, 91850546, 141750234, 169960505],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 6492177, 6492177, 6492177, 4815388, 6492177, 6492177, 6492177, 4815388, 6952766, 11330475, 4519887, 4329152, 2736079, 2238701]⟩,
⟨52162,119846454304,20429665860,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 105312746, 66985804, 66985804, 66985804, 126115264, 66985804, 66985804, 66985804, 126115264, 62670765, 51499358, 93506025, 93506025, 143614755, 171236088],[3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3746912, 6007602, 6007602, 6007602, 3097667, 6007602, 6007602, 6007602, 3097667, 6433658, 7872652, 4245534, 4245534, 2695132, 2221024]⟩,
⟨53724,122980621437,22428596272,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 115616534, 73539689, 73539689, 73539689, 138454368, 73539689, 73539689, 73539689, 138454368, 68802467, 55916054, 95727063, 95727063, 144147609, 171600632],[2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 3391635, 5453779, 5453779, 5453779, 2808459, 5453779, 5453779, 5453779, 2808459, 5842700, 7233796, 4141823, 4141823, 2683430, 2216621]⟩,
⟨51492,119392512865,26201488028,0,0,0,0,[123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 85909802, 85909802, 85909802, 123698508, 85909802, 85909802, 85909802, 123698508, 80375733, 50634297, 95335094, 99919157, 143510389, 171164688],[3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 4638707, 4638707, 4638707, 3165337, 4638707, 4638707, 4638707, 3165337, 4968134, 8008960, 4158393, 3964602, 2697424, 2221887]⟩,
⟨54930,122944970133,22407624441,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 115508418, 73470920, 73470920, 73470920, 138324896, 73470920, 73470920, 73470920, 138324896, 68738128, 55869711, 95703758, 95703758, 144142018, 171596807],[2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 3394662, 5459253, 5459253, 5459253, 2811303, 5459253, 5459253, 5459253, 2811303, 5848540, 7239758, 4142808, 4142808, 2683553, 2216667]⟩,
⟨51440,118874711519,25923624360,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 84998798, 84998798, 84998798, 117459936, 84998798, 84998798, 84998798, 117459936, 79523413, 48401243, 94223777, 99610428, 143240981, 170980377],[3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 4692891, 4692891, 4692891, 3340019, 4692891, 4692891, 4692891, 3340019, 5027096, 8387781, 4209280, 3977654, 2703340, 2224113]⟩,
⟨59598,123020437341,22451976236,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 115737234, 73616462, 73616462, 73616462, 138598910, 73616462, 73616462, 73616462, 138598910, 68874295, 55967792, 95753081, 95753081, 144153851, 171604902],[2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 3388255, 5447667, 5447667, 5447667, 2805285, 5447667, 5447667, 5447667, 2805285, 5836180, 7227139, 4140723, 4140723, 2683293, 2216570]⟩,
⟨49350,119995826688,20327737616,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 104787283, 66651575, 66651575, 66651575, 125486006, 66651575, 66651575, 66651575, 125486006, 62358066, 81997500, 93392758, 93392758, 147294216, 171502717],[3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3765183, 6037940, 6037940, 6037940, 3115287, 6037940, 6037940, 6037940, 3115287, 6465762, 4871401, 4251255, 4251255, 2616179, 2217804]⟩,
⟨29424,163487260379,49987574384,0,0,0,0,[237241860, 170456466, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 163896659, 163896659, 163896659, 250671240, 163896659, 163896659, 163896659, 202924353, 153338896, 112950982, 126348037, 126348037, 151028611, 176308162],[1555658, 2230441, 2230441, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2230441, 2339686, 2339686, 2339686, 1445062, 2339686, 2339686, 2339686, 1838276, 2515513, 3481319, 3091150, 3091150, 2553988, 2159761]⟩,
⟨50208,121406043401,21502492068,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 110842755, 70503252, 70503252, 70503252, 132737620, 70503252, 70503252, 70503252, 132737620, 65961629, 70359255, 94698049, 94698049, 145890115, 172792740],[2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 3554625, 5695505, 5695505, 5695505, 2934005, 5695505, 5695505, 5695505, 2934005, 6100568, 5706969, 4185324, 4185324, 2645163, 2202222]⟩,
⟨47855,122733321561,22283157203,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 114866753, 73062779, 73062779, 73062779, 137556483, 73062779, 73062779, 73062779, 137556483, 68356279, 69794940, 95565444, 95565444, 145822033, 172746163],[2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 3414704, 5491745, 5491745, 5491745, 2828178, 5491745, 5491745, 5491745, 2828178, 5883201, 5752611, 4148655, 4148655, 2646658, 2202785]⟩,
⟨60285,124094928207,23083922753,0,0,0,0,[142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 118994827, 75688504, 75688504, 75688504, 142499978, 75688504, 75688504, 75688504, 142499978, 70812862, 57364152, 96455273, 96455273, 144322315, 170456466],[2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 3297042, 5292383, 5292383, 5292383, 2719614, 5292383, 5292383, 5292383, 2719614, 5670858, 7047491, 4111038, 4111038, 2679593, 2230441]⟩]
private theorem success : checkAll pk2_29_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_8_8_0 lg mn ≤ 111505680745428844 := by decide +kernel
theorem cert : Cert pk2_29_8_8_0 ![5000000000000,1490000000000,0,0] 111505680745428844 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_8_8_0 111505680745428844 ≤ 113897824369848674 := by decide +kernel
end pk2_29_8_8_0_v

namespace pk2_29_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![788938958682,0,0,355069674],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![145939309546,87586534092,51046232,212513647],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1052431083],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7217351312,317386263,233074174],
![0,0,0,0],
![204728986164,439427783770,64749238552,1734584320],
![5723766379712,0,0,0],
![40337769901386,0,0,0],
![0,992531745857,69185268292,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1941213594042,121705329980,21679085385,471453642]
  | some i => match i.val with
    | 1 => ![448875101376,123960617939,18662007285,401977308]
    | 3 => ![414177904920,123960617939,18662007285,437366520]
    | 4 => ![414177904920,123960617939,18662007285,437366520]
    | 5 => ![1829428115042,119847224912,20430687491,562742022]
    | 7 => ![2008419219042,122981401440,22429622385,454971114]
    | 9 => ![1818948211042,119711532080,25843295775,505099908]
    | 10 => ![2006541144042,122945750136,22408647885,455431842]
    | 12 => ![1703874014042,120107394579,25924650885,541083834]
    | 13 => ![2010515848512,123021217344,22453038237,454456926]
    | 15 => ![2563320584142,119729041380,20328747885,571995522]
    | 16 => ![3331994208066,159908039204,48192095385,297801468]
    | 17 => ![2134816367042,121406823404,21503509188,475310082]
    | 18 => ![2100932459706,122734101564,22284165285,458165592]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,123959837936,18660928866,140361184,2766584,103142248,3828346,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 95391791, 95391791, 95391791, 61354200, 61354200, 61354200, 95391791, 61354200, 61354200, 61354200, 95391791, 58375513, 39196622, 89795764, 93088440, 141853527, 169960505],[4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4155996, 4155996, 4155996, 6573946, 6573946, 6573946, 4155996, 6573946, 6573946, 6573946, 4155996, 6917374, 10401654, 4432940, 4266626, 2733810, 2238701]⟩,
⟨67524,123959837936,18660928866,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 89369676, 93088440, 141750234, 169960505],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4271099, 4271099, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 6573946, 6573946, 4271099, 6917374, 10640934, 4454462, 4266626, 2736079, 2238701]⟩,
⟨67524,123959837936,18660928866,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 89369676, 93088440, 141750234, 169960505],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4271099, 4271099, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 6573946, 6573946, 4271099, 6917374, 10640934, 4454462, 4266626, 2736079, 2238701]⟩,
⟨52162,119846444909,20429665537,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126430364, 126430364, 105575871, 67153152, 67153152, 67153152, 126430364, 67153152, 67153152, 67153152, 128389539, 63800913, 53795003, 95053640, 95053640, 143614755, 171236088],[3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3088844, 3088844, 3737763, 5992411, 5992411, 5992411, 3088844, 5992411, 5992411, 5992411, 3033987, 6317629, 7528493, 4170292, 4170292, 2695132, 2221024]⟩,
⟨53724,122980621437,22428596253,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138769468, 138769468, 115879659, 73707037, 73707037, 73707037, 138769468, 73707037, 73707037, 73707037, 140728643, 69932615, 58211699, 97274679, 97274679, 144147609, 171600632],[2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2801539, 2801539, 3384267, 5440457, 5440457, 5440457, 2801539, 5440457, 5440457, 5440457, 2758514, 5740933, 6938450, 4076397, 4076397, 2683430, 2216621]⟩,
⟨51492,119710752077,25842276791,0,0,0,0,[125392815, 125392815, 125392815, 125392815, 125392815, 125392815, 125392815, 125392815, 135453432, 135453432, 133475913, 84899408, 84899408, 84899408, 135453432, 84899408, 84899408, 84899408, 135453432, 80404006, 53536407, 96932198, 101067649, 143583556, 171214744],[3117896, 3117896, 3117896, 3117896, 3117896, 3117896, 3117896, 3117896, 2874363, 2874363, 2917791, 4698803, 4698803, 4698803, 2874363, 4698803, 4698803, 4698803, 2874363, 4966179, 7565407, 4090876, 3916050, 2695817, 2221282]⟩,
⟨54930,122944970133,22407624467,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138639996, 138639996, 115771543, 73638268, 73638268, 73638268, 138639996, 73638268, 73638268, 73638268, 140599171, 69868276, 58165356, 97251374, 97251374, 144142018, 171596807],[2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2804383, 2804383, 3387294, 5445931, 5445931, 5445931, 2804383, 5445931, 5445931, 5445931, 2761357, 5746055, 6944412, 4077382, 4077382, 2683553, 2216667]⟩,
⟨51440,120106614576,25923624553,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 127520553, 127520553, 127520553, 84128303, 84128303, 84128303, 127520553, 84128303, 84128303, 84128303, 127520553, 80653561, 50696888, 95519064, 101158044, 143240981, 170980377],[3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3058319, 3058319, 3058319, 4744666, 4744666, 4744666, 3058319, 4744666, 4744666, 4744666, 3058319, 4951336, 7999098, 4150616, 3912228, 2703340, 2224113]⟩,
⟨59598,123020437341,22451976249,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138914010, 138914010, 116000359, 73783810, 73783810, 73783810, 138914010, 73783810, 73783810, 73783810, 140873185, 70004443, 58263437, 97300696, 97300696, 144153851, 171604902],[2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2798365, 2798365, 3380887, 5434345, 5434345, 5434345, 2798365, 5434345, 5434345, 5434345, 2755340, 5735215, 6931793, 4075297, 4075297, 2683293, 2216570]⟩,
⟨49350,119728261377,20327737861,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125801106, 125801106, 105050408, 66818923, 66818923, 66818923, 125801106, 66818923, 66818923, 66818923, 127760281, 63488214, 71904181, 94940374, 94940374, 145799544, 171812439],[3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3106464, 3106464, 3756034, 6022750, 6022750, 6022750, 3106464, 6022750, 6022750, 6022750, 3051606, 6349733, 5583979, 4175080, 4175080, 2647152, 2214063]⟩,
⟨29424,159907259201,48191171155,0,0,0,0,[202924353, 202924353, 229697653, 229697653, 229697653, 229697653, 202924353, 202924353, 202924353, 202924353, 146945235, 158174161, 158174161, 158174161, 239758270, 158174161, 158174161, 158174161, 202924353, 148958606, 90871599, 115512683, 125899649, 148087876, 174296304],[1838276, 1838276, 1617788, 1617788, 1617788, 1617788, 1838276, 1838276, 1838276, 1838276, 2621991, 2434987, 2434987, 2434987, 1534935, 2434987, 2434987, 2434987, 1838276, 2588461, 4378599, 3394542, 3103705, 2602962, 2184061]⟩,
⟨50208,121406043401,21502491842,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 133052720, 133052720, 111105880, 70670600, 70670600, 70670600, 133052720, 70670600, 70670600, 70670600, 135011895, 67091777, 61330612, 96245664, 96245664, 144523891, 171858060],[2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2927085, 2927085, 3545476, 5682183, 5682183, 5682183, 2927085, 5682183, 5682183, 5682183, 2884059, 5997982, 6576666, 4119899, 4119899, 2675166, 2213512]⟩,
⟨47855,122733321561,22283157480,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137871583, 137871583, 115129878, 73230127, 73230127, 73230127, 137871583, 73230127, 73230127, 73230127, 139830757, 69486427, 60494515, 97113060, 97113060, 144423020, 171789050],[2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2821258, 2821258, 3405555, 5478423, 5478423, 5478423, 2821258, 5478423, 5478423, 5478423, 2778232, 5780615, 6673064, 4083230, 4083230, 2677382, 2214345]⟩,
⟨54277,121704549977,21678028542,0,0,0,0,[133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 134136522, 134136522, 112010910, 71246259, 71246259, 71246259, 134136522, 71246259, 71246259, 71246259, 136095697, 67630353, 56553369, 96440749, 96440749, 143947539, 171463757],[2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 2903283, 2903283, 3514007, 5636356, 5636356, 5636356, 2903283, 5636356, 5636356, 5636356, 2860258, 5949095, 7151802, 4111652, 4111652, 2687824, 2218274]⟩]
private theorem success : checkAll pk2_29_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_9_0_0 lg mn ≤ 110406340471785606 := by decide +kernel
theorem cert : Cert pk2_29_9_0_0 ![5000000000000,1490000000000,0,0] 110406340471785606 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_9_0_0 110406340471785606 ≤ 112731257564243682 := by decide +kernel
end pk2_29_9_0_0_v

namespace pk2_29_9_1_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![788938958682,0,0,355069674],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![145939309546,87586534092,51046232,212513647],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1099453955],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7217351312,317386263,234759819],
![0,0,0,0],
![204728986164,439427783770,64749238552,1685875803],
![5723766379712,0,0,0],
![40337769901386,0,0,0],
![0,992531745857,69185268292,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1807611512042,119647810134,20187043785,537835407]
  | some i => match i.val with
    | 1 => ![448875101376,123960617939,18662007285,401977308]
    | 3 => ![414177904920,123960617939,18662007285,437366520]
    | 4 => ![414177904920,123960617939,18662007285,437366520]
    | 5 => ![1829428115042,119847224912,20430687491,520663782]
    | 7 => ![2008419219042,122981401440,22429622385,454971114]
    | 9 => ![1805241583422,119552774074,26043624105,509386104]
    | 10 => ![2006541144042,122945750136,22408647885,455431842]
    | 12 => ![1703874014042,120107394579,25924650885,541083834]
    | 13 => ![2010515848512,123021217344,22453038237,454456926]
    | 15 => ![2334316314513,119729041380,20328747885,524972982]
    | 16 => ![3086081240042,147203097932,44780984985,361332198]
    | 17 => ![1925491988862,121406823404,21503509188,475310082]
    | 18 => ![1873213531042,120414169324,22544666836,488131056]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,123959837936,18660928866,140361184,2766584,103142248,3828346,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 95391791, 95391791, 95391791, 61354200, 61354200, 61354200, 95391791, 61354200, 61354200, 61354200, 95391791, 58375513, 39196622, 89795764, 93088440, 141853527, 169960505],[4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4155996, 4155996, 4155996, 6573946, 6573946, 6573946, 4155996, 6573946, 6573946, 6573946, 4155996, 6917374, 10401654, 4432940, 4266626, 2733810, 2238701]⟩,
⟨67524,123959837936,18660928866,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 89369676, 93088440, 141750234, 169960505],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4271099, 4271099, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 6573946, 6573946, 4271099, 6917374, 10640934, 4454462, 4266626, 2736079, 2238701]⟩,
⟨67524,123959837936,18660928866,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 92999873, 92999873, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 58375513, 38340451, 89369676, 93088440, 141750234, 169960505],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4271099, 4271099, 4271099, 6573946, 6573946, 6573946, 4271099, 6573946, 6573946, 6573946, 4271099, 6917374, 10640934, 4454462, 4266626, 2736079, 2238701]⟩,
⟨52162,119846444909,20429665537,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126430364, 126430364, 105575871, 67153152, 67153152, 67153152, 126430364, 67153152, 67153152, 67153152, 128389539, 63800913, 53795003, 95053640, 95053640, 143614755, 171236088],[3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3088844, 3088844, 3737763, 5992411, 5992411, 5992411, 3088844, 5992411, 5992411, 5992411, 3033987, 6317629, 7528493, 4170292, 4170292, 2695132, 2221024]⟩,
⟨53724,122980621437,22428596253,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138769468, 138769468, 115879659, 73707037, 73707037, 73707037, 138769468, 73707037, 73707037, 73707037, 140728643, 69932615, 58211699, 97274679, 97274679, 144147609, 171600632],[2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2801539, 2801539, 3384267, 5440457, 5440457, 5440457, 2801539, 5440457, 5440457, 5440457, 2758514, 5740933, 6938450, 4076397, 4076397, 2683430, 2216621]⟩,
⟨51492,119551994071,26042605121,0,0,0,0,[124447917, 124447917, 124447917, 124447917, 124447917, 124447917, 124447917, 124447917, 134508534, 134508534, 134508534, 85556223, 85556223, 85556223, 134508534, 85556223, 85556223, 85556223, 134508534, 81018510, 53198188, 96763878, 101290236, 143542752, 171186828],[3144354, 3144354, 3144354, 3144354, 3144354, 3144354, 3144354, 3144354, 2895114, 2895114, 2895114, 4659737, 4659737, 4659737, 2895114, 4659737, 4659737, 4659737, 2895114, 4929629, 7613686, 4097991, 3906640, 2696713, 2221619]⟩,
⟨54930,122944970133,22407624467,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138639996, 138639996, 115771543, 73638268, 73638268, 73638268, 138639996, 73638268, 73638268, 73638268, 140599171, 69868276, 58165356, 97251374, 97251374, 144142018, 171596807],[2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2804383, 2804383, 3387294, 5445931, 5445931, 5445931, 2804383, 5445931, 5445931, 5445931, 2761357, 5746055, 6944412, 4077382, 4077382, 2683553, 2216667]⟩,
⟨51440,120106614576,25923624553,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 127520553, 127520553, 127520553, 84128303, 84128303, 84128303, 127520553, 84128303, 84128303, 84128303, 127520553, 80653561, 50696888, 95519064, 101158044, 143240981, 170980377],[3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3058319, 3058319, 3058319, 4744666, 4744666, 4744666, 3058319, 4744666, 4744666, 4744666, 3058319, 4951336, 7999098, 4150616, 3912228, 2703340, 2224113]⟩,
⟨59598,123020437341,22451976249,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138914010, 138914010, 116000359, 73783810, 73783810, 73783810, 138914010, 73783810, 73783810, 73783810, 140873185, 70004443, 58263437, 97300696, 97300696, 144153851, 171604902],[2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2798365, 2798365, 3380887, 5434345, 5434345, 5434345, 2798365, 5434345, 5434345, 5434345, 2755340, 5735215, 6931793, 4075297, 4075297, 2683293, 2216570]⟩,
⟨49350,119728261377,20327737861,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125801106, 125801106, 105050408, 66818923, 66818923, 66818923, 125801106, 66818923, 66818923, 66818923, 127760281, 63488214, 66253382, 94940374, 94940374, 145117801, 171812439],[3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3106464, 3106464, 3756034, 6022750, 6022750, 6022750, 3106464, 6022750, 6022750, 6022750, 3051606, 6349733, 6074085, 4175080, 4175080, 2662124, 2214063]⟩,
⟨29424,147202317929,44780060755,0,0,0,0,[202924353, 170456466, 170456466, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 222805761, 170456466, 146990193, 146990193, 146990193, 202924353, 146990193, 146990193, 146990193, 202924353, 138495077, 84803566, 112492824, 122109526, 147355796, 173795463],[1838276, 2230441, 2230441, 2230441, 1838276, 1838276, 1838276, 1838276, 1838276, 1674545, 2230441, 2621243, 2621243, 2621243, 1838276, 2621243, 2621243, 2621243, 1838276, 2807565, 4704503, 3497250, 3209829, 2615154, 2190111]⟩,
⟨50208,121406043401,21502491842,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 133052720, 133052720, 111105880, 70670600, 70670600, 70670600, 133052720, 70670600, 70670600, 70670600, 135011895, 67091777, 56165429, 96245664, 96245664, 143900736, 171431737],[2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2927085, 2927085, 3545476, 5682183, 5682183, 5682183, 2927085, 5682183, 5682183, 5682183, 2884059, 5997982, 7201712, 4119899, 4119899, 2688852, 2218661]⟩,
⟨47855,120413389321,22543659031,0,0,0,0,[129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 129133695, 139194312, 139194312, 116472672, 74084232, 74084232, 74084232, 139194312, 74084232, 74084232, 74084232, 139194312, 70285512, 54875429, 97402506, 97402506, 143745103, 171325264],[3013150, 3013150, 3013150, 3013150, 3013150, 3013150, 3013150, 3013150, 2792209, 2792209, 3367663, 5410429, 5410429, 5410429, 2792209, 5410429, 5410429, 5410429, 2792209, 5712839, 7374266, 4070993, 4070993, 2692269, 2219947]⟩,
⟨47901,119647030131,20186020416,0,0,0,0,[124611290, 124611290, 124611290, 124611290, 124611290, 124611290, 124611290, 124611290, 124926390, 124926390, 104319975, 66354320, 66354320, 66354320, 124926390, 66354320, 66354320, 66354320, 126885565, 63053539, 53256666, 94782925, 94782925, 143549807, 171191655],[3139779, 3139779, 3139779, 3139779, 3139779, 3139779, 3139779, 3139779, 3130956, 3130956, 3781432, 6064923, 6064923, 6064923, 3130956, 6064923, 6064923, 6064923, 3076099, 6394360, 7605339, 4181736, 4181736, 2696558, 2221561]⟩]
private theorem success : checkAll pk2_29_9_1_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_9_1_0 lg mn ≤ 108892666783149514 := by decide +kernel
theorem cert : Cert pk2_29_9_1_0 ![5000000000000,1490000000000,0,0] 108892666783149514 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_9_1_0 108892666783149514 ≤ 111171572640683034 := by decide +kernel
end pk2_29_9_1_0_v

namespace pk2_29_9_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![788938958682,0,0,355069674],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,55154149061,0,214288605],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1047532337],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11726895097,0,266266713],
![0,0,0,0],
![257634986440,469628023440,63724817018,1763398352],
![5711321878132,0,0,0],
![40443247712236,0,0,0],
![0,991486250490,70299372854,0],
![35835287007150,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1941213594042,121705329980,21679085114,471453642]
  | some i => match i.val with
    | 1 => ![448875101242,122728714882,18940756714,401977025]
    | 3 => ![414177904920,122728714882,18940756714,437366520]
    | 4 => ![414177904920,122728714882,18940756714,437366520]
    | 5 => ![1829428115042,119847234307,20430687814,570499065]
    | 7 => ![2008419219042,122981401440,22429622404,454971114]
    | 9 => ![1794370715042,119393292868,26202507012,512785350]
    | 10 => ![2006541144042,122945750136,22408647859,455431842]
    | 12 => ![1703874014042,118875491522,25924650692,541083834]
    | 13 => ![2010515848512,123021217344,22453038224,454456926]
    | 15 => ![2563320584142,119996606691,20328747640,579752225]
    | 16 => ![3580098319992,150378342550,45050008714,361332198]
    | 17 => ![2134816367042,121406823404,21503509414,475309799]
    | 18 => ![1995394462042,122734101564,22284165008,458165592]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122727934879,18939678295,140361184,2766584,103142248,3828346,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 62100784, 62100784, 62100784, 85331174, 62100784, 62100784, 62100784, 85331174, 58100425, 36900977, 88500477, 91850546, 141853527, 169960505],[4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 6492177, 6492177, 6492177, 4673122, 6492177, 6492177, 6492177, 4673122, 6952766, 11063389, 4498365, 4329152, 2733810, 2238701]⟩,
⟨67524,122727934879,18939678295,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 88074389, 91850546, 141750234, 169960505],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 6492177, 6492177, 6492177, 4815388, 6492177, 6492177, 6492177, 4815388, 6952766, 11330475, 4519887, 4329152, 2736079, 2238701]⟩,
⟨67524,122727934879,18939678295,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 62100784, 62100784, 62100784, 82939256, 62100784, 62100784, 62100784, 82939256, 58100425, 36044806, 88074389, 91850546, 141750234, 169960505],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 6492177, 6492177, 6492177, 4815388, 6492177, 6492177, 6492177, 4815388, 6952766, 11330475, 4519887, 4329152, 2736079, 2238701]⟩,
⟨52162,119846454304,20429665860,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 105312746, 66985804, 66985804, 66985804, 126115264, 66985804, 66985804, 66985804, 126115264, 62670765, 51499358, 93506025, 93506025, 143614755, 171236088],[3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3746912, 6007602, 6007602, 6007602, 3097667, 6007602, 6007602, 6007602, 3097667, 6433658, 7872652, 4245534, 4245534, 2695132, 2221024]⟩,
⟨53724,122980621437,22428596272,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 115616534, 73539689, 73539689, 73539689, 138454368, 73539689, 73539689, 73539689, 138454368, 68802467, 55916054, 95727063, 95727063, 144147609, 171600632],[2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 3391635, 5453779, 5453779, 5453779, 2808459, 5453779, 5453779, 5453779, 2808459, 5842700, 7233796, 4141823, 4141823, 2683430, 2216621]⟩,
⟨51492,119392512865,26201488028,0,0,0,0,[123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 123698508, 85909802, 85909802, 85909802, 123698508, 85909802, 85909802, 85909802, 123698508, 80375733, 50634297, 95335094, 99919157, 143510389, 171164688],[3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 3165337, 4638707, 4638707, 4638707, 3165337, 4638707, 4638707, 4638707, 3165337, 4968134, 8008960, 4158393, 3964602, 2697424, 2221887]⟩,
⟨54930,122944970133,22407624441,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 115508418, 73470920, 73470920, 73470920, 138324896, 73470920, 73470920, 73470920, 138324896, 68738128, 55869711, 95703758, 95703758, 144142018, 171596807],[2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 3394662, 5459253, 5459253, 5459253, 2811303, 5459253, 5459253, 5459253, 2811303, 5848540, 7239758, 4142808, 4142808, 2683553, 2216667]⟩,
⟨51440,118874711519,25923624360,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 84998798, 84998798, 84998798, 117459936, 84998798, 84998798, 84998798, 117459936, 79523413, 48401243, 94223777, 99610428, 143240981, 170980377],[3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 4692891, 4692891, 4692891, 3340019, 4692891, 4692891, 4692891, 3340019, 5027096, 8387781, 4209280, 3977654, 2703340, 2224113]⟩,
⟨59598,123020437341,22451976236,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 115737234, 73616462, 73616462, 73616462, 138598910, 73616462, 73616462, 73616462, 138598910, 68874295, 55967792, 95753081, 95753081, 144153851, 171604902],[2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 3388255, 5447667, 5447667, 5447667, 2805285, 5447667, 5447667, 5447667, 2805285, 5836180, 7227139, 4140723, 4140723, 2683293, 2216570]⟩,
⟨49350,119995826688,20327737616,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 104787283, 66651575, 66651575, 66651575, 125486006, 66651575, 66651575, 66651575, 125486006, 62358066, 69608536, 93392758, 93392758, 145799544, 171502717],[3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3765183, 6037940, 6037940, 6037940, 3115287, 6037940, 6037940, 6037940, 3115287, 6465762, 5769531, 4251255, 4251255, 2647152, 2217804]⟩,
⟨29424,150377562547,45049084484,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 209615595, 202924353, 202924353, 170456466, 170456466, 202924353, 202924353, 147704889, 147704889, 147704889, 246801197, 147704889, 147704889, 147704889, 246801197, 138190155, 94698049, 117264159, 120860826, 148826479, 174801607],[1838276, 1838276, 1838276, 1838276, 1783171, 1838276, 1838276, 2230441, 2230441, 1838276, 1838276, 2609340, 2609340, 2609340, 1476934, 2609340, 2609340, 2609340, 1476934, 2814262, 4185324, 3345501, 3244793, 2590662, 2177958]⟩,
⟨50208,121406043401,21502492068,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 110842755, 70503252, 70503252, 70503252, 132737620, 70503252, 70503252, 70503252, 132737620, 65961629, 59034967, 94698049, 94698049, 144523891, 171858060],[2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 3554625, 5695505, 5695505, 5695505, 2934005, 5695505, 5695505, 5695505, 2934005, 6100568, 6841342, 4185324, 4185324, 2675166, 2213512]⟩,
⟨47855,122733321561,22283157203,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 114866753, 73062779, 73062779, 73062779, 137556483, 73062779, 73062779, 73062779, 137556483, 68356279, 55594663, 95565444, 95565444, 144108834, 171574105],[2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 3414704, 5491745, 5491745, 5491745, 2828178, 5491745, 5491745, 5491745, 2828178, 5883201, 7275144, 4148655, 4148655, 2684281, 2216942]⟩,
⟨54277,121704549977,21678028271,0,0,0,0,[133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 133821422, 129133695, 133821422, 111747785, 71078911, 71078911, 71078911, 133821422, 71078911, 71078911, 71078911, 133821422, 66500205, 54257724, 94893133, 94893133, 143947539, 171463757],[2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 2910203, 3013150, 2910203, 3523156, 5649678, 5649678, 5649678, 2910203, 5649678, 5649678, 5649678, 2910203, 6051681, 7462441, 4177077, 4177077, 2687824, 2218274]⟩]
private theorem success : checkAll pk2_29_9_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_29_9_8_0 lg mn ≤ 109243095736718902 := by decide +kernel
theorem cert : Cert pk2_29_9_8_0 ![5000000000000,1490000000000,0,0] 109243095736718902 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_29_9_8_0 109243095736718902 ≤ 111568012829176978 := by decide +kernel
end pk2_29_9_8_0_v

namespace pk2_4_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![788938958682,0,0,355069674],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1157100913348,141838678086,2803971659,125591835],
![0,0,0,0],
![0,0,0,0],
![0,0,0,963663049],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5577140036,1056057691,149953895],
![0,0,0,0],
![0,451934853662,78292530386,1343659964],
![8680869065240,0,0,0],
![38558561787600,0,0,0],
![0,911679785139,57170778602,0],
![36727402302770,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2223504735644,127553187128,24831654694,407668086]
  | some i => match i.val with
    | 1 => ![448875069630,122846143122,18914109694,401976846]
    | 3 => ![414177914414,122846143122,18914109694,437366520]
    | 4 => ![414177914414,122846143122,18914109694,437366520]
    | 5 => ![1829428111152,119847513187,20430687596,518080063]
    | 7 => ![2008419219042,122981401440,22429622338,454971114]
    | 9 => ![1856219039042,120194172344,25298568179,493445304]
    | 10 => ![2006541144042,122945750136,22408647934,455431963]
    | 12 => ![1703874014042,120107489762,24278475245,541083834]
    | 13 => ![2010515848512,123021217344,22453038394,454456992]
    | 15 => ![2859131432305,119729046530,20328747752,521624313]
    | 16 => ![3934134476042,147203097932,44044150894,361332198]
    | 17 => ![1925491988862,121406823404,21503509260,480775963]
    | 18 => ![2859131432305,125320071630,23822787508,424763298]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122845363119,18913031275,140361184,2766584,103142248,3828346,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 129133695, 134062139, 111948796, 71206714, 71206714, 71206714, 129133695, 71206714, 71206714, 71206714, 140581014, 69859219, 59095763, 111504922, 112296188, 147760845, 175818840],[4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 3013150, 2904917, 3516166, 5639504, 5639504, 5639504, 3013150, 5639504, 5639504, 5639504, 2761756, 5746776, 6834333, 3531601, 3504087, 2608408, 2165671]⟩,
⟨67524,122845363119,18913031275,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948796, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 111155610, 112296188, 147657552, 175818840],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 2904917, 2904917, 3516166, 5639504, 5639504, 5639504, 2904917, 5639504, 5639504, 5639504, 2761756, 5746776, 6934861, 3543747, 3504087, 2610129, 2165671]⟩,
⟨67524,122845363119,18913031275,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948797, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 111155610, 112296188, 147657552, 175818840],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 2904917, 2904917, 3516166, 5639504, 5639504, 5639504, 2904917, 5639504, 5639504, 5639504, 2761756, 5746776, 6934861, 3543747, 3504087, 2610129, 2165671]⟩,
⟨52162,119846733184,20429665642,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 143423731, 143423731, 119766208, 76179100, 76179100, 76179100, 143423731, 76179100, 76179100, 76179100, 149942606, 74511299, 73694145, 113981274, 113981274, 149522073, 176935477],[3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 2699327, 2699327, 3275443, 5258445, 5258445, 5258445, 2699327, 5258445, 5258445, 5258445, 2572074, 5376430, 5441483, 3445494, 3445494, 2579077, 2152184]⟩,
⟨53724,122980621437,22428596206,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 155762835, 155762835, 130069996, 82732985, 82732985, 82732985, 155762835, 82732985, 82732985, 82732985, 162281710, 80643000, 78110841, 116202313, 116202313, 150054927, 177458967],[2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2475145, 2475145, 2992588, 4827656, 4827656, 4827656, 2475145, 4827656, 4827656, 4827656, 2366581, 4951964, 5124813, 3375233, 3375233, 2570203, 2145861]⟩,
⟨51492,120193392341,25297549195,0,0,0,0,[127962154, 127962154, 127962154, 127962154, 127962154, 127962154, 127962154, 127962154, 173472377, 173472377, 144858377, 90910514, 90910514, 90910514, 173472377, 90910514, 90910514, 90910514, 179991252, 89443448, 74355226, 116427442, 116427442, 149601829, 177148987],[3045954, 3045954, 3045954, 3045954, 3045954, 3045954, 3045954, 3045954, 2194013, 2194013, 2667821, 4376634, 4376634, 4376634, 2194013, 4376634, 4376634, 4376634, 2115275, 4450735, 5388855, 3368929, 3368929, 2577749, 2149605]⟩,
⟨54930,122944970133,22407624516,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 155633363, 155633363, 129961880, 82664216, 82664216, 82664216, 155633363, 82664216, 82664216, 82664216, 162152238, 80578662, 78064498, 116179008, 116179008, 150049336, 177455142],[2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2477301, 2477301, 2994963, 4831747, 4831747, 4831747, 2477301, 4831747, 4831747, 4831747, 2368738, 4955790, 5128019, 3375885, 3375885, 2570296, 2145907]⟩,
⟨51440,120106709759,24277448913,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 167175507, 167175507, 139600166, 86314328, 86314328, 86314328, 167175507, 86314328, 86314328, 86314328, 173694382, 86314328, 70596030, 116196957, 116261593, 149148299, 176838712],[3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 2285081, 2285081, 2783296, 4614646, 4614646, 4614646, 2285081, 4614646, 4614646, 4614646, 2191332, 4614646, 5688119, 3375383, 3373573, 2585302, 2153353]⟩,
⟨59598,123020437341,22451976406,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 155907377, 155907377, 130190696, 82809758, 82809758, 82809758, 155907377, 82809758, 82809758, 82809758, 162426252, 80714828, 78162579, 116228331, 116228331, 150061169, 177463237],[2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2472738, 2472738, 2989938, 4823090, 4823090, 4823090, 2472738, 4823090, 4823090, 4823090, 2364174, 4947692, 5121234, 3374504, 3374504, 2570099, 2145809]⟩,
⟨49350,119728266527,20327737728,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 142794473, 142794473, 119240745, 75844872, 75844872, 75844872, 142794473, 75844872, 75844872, 75844872, 149313348, 74198600, 99102608, 113868008, 113868008, 152587487, 177390660],[3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 2713146, 2713146, 3290156, 5281566, 5281566, 5281566, 2713146, 5281566, 5281566, 5281566, 2582553, 5401324, 3999122, 3449432, 3449432, 2528027, 2146686]⟩,
⟨29424,147202317929,44043226664,0,0,0,0,[202924353, 170456466, 170456466, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 153600292, 153600292, 153600292, 170456466, 153600292, 153600292, 153600292, 202924353, 146945235, 125628862, 138649998, 140218456, 155787758, 181380994],[1838276, 2230441, 2230441, 1838276, 2230441, 1838276, 1838276, 1838276, 1838276, 1838276, 1838276, 2511160, 2511160, 2511160, 2230441, 2511160, 2511160, 2511160, 1838276, 2621991, 3111287, 2804163, 2769718, 2474730, 2098489]⟩,
⟨50208,121406043401,21502491914,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 150046087, 150046087, 125296217, 79696549, 79696549, 79696549, 150046087, 79696549, 79696549, 79696549, 156564962, 77802163, 76064571, 115173298, 115173298, 149808054, 177290072],[2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2570350, 2570350, 3120601, 5015118, 5015118, 5015118, 2570350, 5015118, 5015118, 5015118, 2461787, 5146167, 5266368, 3404045, 3404045, 2574315, 2147901]⟩,
⟨47855,125319291627,23821779703,0,0,0,0,[146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 146945235, 164362620, 164362620, 137251260, 87300740, 87300740, 87300740, 164362620, 87300740, 87300740, 87300740, 170881495, 84916513, 99102608, 117750274, 117750274, 152587487, 179191578],[2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2621991, 2331926, 2331926, 2834881, 4558964, 4558964, 4558964, 2331926, 4558964, 4558964, 4558964, 2225307, 4697785, 3999122, 3331889, 3331889, 2528027, 2124933]⟩,
⟨67749,127552407125,24830527123,0,0,0,0,[153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 153281726, 170590193, 170590193, 142451604, 90608500, 90608500, 90608500, 170590193, 90608500, 90608500, 90608500, 177109068, 88011197, 83418191, 118871238, 118871238, 150695234, 175818840],[2516465, 2516465, 2516465, 2516465, 2516465, 2516465, 2516465, 2516465, 2228826, 2228826, 2720676, 4391888, 4391888, 4391888, 2228826, 4391888, 4391888, 4391888, 2150087, 4523079, 4786902, 3300502, 3300502, 2559540, 2165671]⟩]
private theorem success : checkAll pk2_4_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_4_0_0_0 lg mn ≤ 120940445892356778 := by decide +kernel
theorem cert : Cert pk2_4_0_0_0 ![5000000000000,1490000000000,0,0] 120940445892356778 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_4_0_0_0 120940445892356778 ≤ 123416107964606590 := by decide +kernel
end pk2_4_0_0_0_v

namespace pk2_4_4_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![506142757518,0,0,419242336],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1309083972708,153436901793,1755449704,162972738],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1190233760],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5460644918,1079029736,0],
![0,0,0,0],
![0,450850526082,80191942452,1214186259],
![8811682207044,0,0,0],
![38558561787600,0,0,0],
![0,912764112720,55271366536,0],
![36727402302770,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1741231963008,118010609730,24692160138,435669624]
  | some i => match i.val with
    | 1 => ![448875075582,118313721911,19939659738,401976920]
    | 3 => ![414177910286,118313746379,19939659738,437366520]
    | 4 => ![414177910286,118313746379,19939659738,437366520]
    | 5 => ![1414063684848,111364414532,19939659738,543871206]
    | 7 => ![1541862389670,112729650366,20639717272,495970249]
    | 9 => ![1387899990858,109523919277,22462048994,554215068]
    | 10 => ![1541110221408,112713796908,20629647172,496251954]
    | 12 => ![1327238383878,109138808017,22005231462,582450696]
    | 13 => ![1561969560588,113153564028,20908874497,488433649]
    | 15 => ![1949368853118,111364414532,19939659738,520244149]
    | 16 => ![4340866268878,142783882428,50233805877,361332198]
    | 17 => ![2215364903840,111364414532,19939659738,520244149]
    | 18 => ![1949368853118,118945588740,23769990742,425535228]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,118312941908,19938581319,140361184,2766584,103142248,3828346,[78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 78914049, 133920351, 133920351, 111830396, 68306938, 68306938, 68306938, 133920351, 68306938, 68306938, 68306938, 140581029, 68306938, 55867881, 111504922, 114406646, 147760845, 175818840],[5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 5069250, 2908031, 2908031, 3520283, 5887680, 5887680, 5887680, 2908031, 5887680, 5887680, 5887680, 2761756, 5887680, 7239993, 3531601, 3430703, 2608408, 2165671]⟩,
⟨67524,118312966376,19938581319,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 133920351, 133920351, 111830396, 67260140, 67260140, 67260140, 133920351, 67260140, 67260140, 67260140, 140581029, 67260140, 55011711, 111155610, 114406646, 147657552, 175818840],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 2908031, 2908031, 3520283, 5982700, 5982700, 5982700, 2908031, 5982700, 5982700, 5982700, 2761756, 5982700, 7354812, 3543747, 3430703, 2610129, 2165671]⟩,
⟨67524,118312966376,19938581319,129511539,3004853,95169554,4165391,[76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 76046988, 115173298, 133920351, 111830396, 67260140, 67260140, 67260140, 133920351, 67260140, 67260140, 67260140, 140581029, 67260140, 55011711, 111155610, 114406646, 147657552, 175818840],[5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 5267585, 3404045, 2908031, 3520283, 5982700, 5982700, 5982700, 2908031, 5982700, 5982700, 5982700, 2761756, 5982700, 7354812, 3543747, 3430703, 2610129, 2165671]⟩,
⟨52162,111363634529,19938637784,0,0,0,0,[116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 116845440, 133920351, 133920351, 111830396, 71131396, 71131396, 71131396, 133920351, 71131396, 71131396, 71131396, 140581029, 69859219, 67195071, 114406646, 114406646, 149127419, 175818840],[3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 3357225, 2908031, 2908031, 3520283, 5645500, 5645500, 5645500, 2908031, 5645500, 5645500, 5645500, 2761756, 5746776, 5988606, 3430703, 3430703, 2585650, 2165671]⟩,
⟨53724,112728870363,20638691140,0,0,0,0,[127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 127405584, 138241693, 138241693, 115438940, 73426666, 73426666, 73426666, 138241693, 73426666, 73426666, 73426666, 144902371, 72006634, 70348574, 115184487, 115184487, 149507874, 176596682],[3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 3061538, 2813130, 2813130, 3396607, 5462776, 5462776, 5462776, 2813130, 5462776, 5462776, 5462776, 2666855, 5575823, 5707819, 3403732, 3403732, 2579314, 2156276]⟩,
⟨51492,109523139274,22461030010,0,0,0,0,[114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 114683508, 149490657, 149490657, 124832404, 79401525, 79401525, 79401525, 149490657, 79401525, 79401525, 79401525, 156151334, 77596610, 66549468, 115862941, 115907449, 149049530, 176771140],[3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 3421076, 2579600, 2579600, 3133588, 5035527, 5035527, 5035527, 2579600, 5035527, 5035527, 5035527, 2468675, 5160386, 6047209, 3384735, 3383489, 2586947, 2154169]⟩,
⟨54930,112713016905,20628623754,0,0,0,0,[127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 127343424, 138179533, 138179533, 115387033, 73393650, 73393650, 73393650, 138179533, 73393650, 73393650, 73393650, 144840211, 71975745, 70330012, 115173298, 115173298, 149505635, 176585493],[3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 3063279, 2814495, 2814495, 3398061, 5465405, 5465405, 5465405, 2814495, 5465405, 5465405, 5465405, 2668220, 5578282, 5709297, 3404045, 3404045, 2579351, 2156411]⟩,
⟨51440,109138028014,22004205130,0,0,0,0,[109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 109670976, 146670795, 146670795, 122477674, 77903763, 77903763, 77903763, 146670795, 77903763, 77903763, 77903763, 153331472, 76195329, 65052611, 115173298, 115173298, 148868940, 176647593],[3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 3595370, 2628018, 2628018, 3199521, 5139138, 5139138, 5139138, 2628018, 5139138, 5139138, 5139138, 2515636, 5257323, 6189120, 3404045, 3404045, 2589954, 2155661]⟩,
⟨59598,113152784025,20907812509,0,0,0,0,[129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 129067050, 139903159, 139903159, 116826349, 74309150, 74309150, 74309150, 139903159, 74309150, 74309150, 74309150, 146563837, 72832271, 70844726, 115483551, 115483551, 149567733, 176895745],[3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 3015017, 2776642, 2776642, 3357759, 5392523, 5392523, 5392523, 2776642, 5392523, 5392523, 5392523, 2630367, 5510095, 5668321, 3395358, 3395358, 2578317, 2152664]⟩,
⟨49350,111363634529,19938649714,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 133920351, 133920351, 111830396, 71131396, 71131396, 71131396, 133920351, 71131396, 71131396, 71131396, 140581029, 69859219, 80404006, 114406646, 114406646, 150721016, 175818840],[3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 2908031, 2908031, 3520283, 5645500, 5645500, 5645500, 2908031, 5645500, 5645500, 5645500, 2761756, 5746776, 4966179, 3430703, 3430703, 2559110, 2165671]⟩,
⟨29424,142783102425,50232881647,0,0,0,0,[170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 170456466, 202924353, 202924353, 250671240, 250671240, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 162786048, 139415437, 145591787, 148066808, 157840474, 182785328],[2230441, 1838276, 1838276, 2230441, 1838276, 1838276, 2230441, 1838276, 1838276, 1445062, 1445062, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 2230441, 1838276, 2358182, 2787353, 2651714, 2603313, 2440545, 2081526]⟩,
⟨50208,111363634529,19938642392,0,0,0,0,[122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 122054244, 133920351, 133920351, 111830396, 71131396, 71131396, 71131396, 133920351, 71131396, 71131396, 71131396, 140581029, 69859219, 86967597, 114406646, 114406646, 151512883, 175818840],[3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 3211377, 2908031, 2908031, 3520283, 5645500, 5645500, 5645500, 2908031, 5645500, 5645500, 5645500, 2761756, 5746776, 4575791, 3430703, 3430703, 2545923, 2165671]⟩,
⟨47855,118944808737,23768982937,0,0,0,0,[146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 146728261, 157564371, 157564371, 131574371, 83689859, 83689859, 83689859, 157564371, 83689859, 83689859, 83689859, 164225048, 81608701, 80404006, 118662569, 118662569, 150721016, 177914661],[2626756, 2626756, 2626756, 2626756, 2626756, 2626756, 2626756, 2626756, 2445143, 2445143, 2959551, 4770744, 4770744, 4770744, 2445143, 4770744, 4770744, 4770744, 2334217, 4894526, 4966179, 3306345, 3306345, 2559110, 2140357]⟩,
⟨67749,118009829727,24691032567,0,0,0,0,[143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 143879682, 163256773, 163256773, 136327821, 86713364, 86713364, 86713364, 163256773, 86713364, 86713364, 86713364, 169917451, 84437441, 75268121, 119420095, 119687202, 150101395, 177490757],[2689314, 2689314, 2689314, 2689314, 2689314, 2689314, 2689314, 2689314, 2350343, 2350343, 2855160, 4590913, 4590913, 4590913, 2350343, 4590913, 4590913, 4590913, 2239418, 4726279, 5321464, 3285134, 3277655, 2569429, 2145477]⟩]
private theorem success : checkAll pk2_4_4_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_4_4_0_0 lg mn ≤ 115728560918728089 := by decide +kernel
theorem cert : Cert pk2_4_4_0_0 ![5000000000000,1490000000000,0,0] 115728560918728089 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_4_4_0_0 115728560918728089 ≤ 118204222990977901 := by decide +kernel
end pk2_4_4_0_0_v

namespace pk2_5_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![788938958682,0,0,355069674],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1157100913348,141838678086,2803971659,130087897],
![0,0,0,0],
![0,0,0,0],
![0,0,0,964633366],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5577140036,1056057691,149953895],
![0,0,0,0],
![0,451934853662,78292530386,1343659964],
![8680869065240,0,0,0],
![38558561787600,0,0,0],
![0,911679785139,57170778602,0],
![36727402302770,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2067104695374,124095708210,23085011218,440578224]
  | some i => match i.val with
    | 1 => ![448875069630,122846143122,18914109694,401976846]
    | 3 => ![414177914414,122846143122,18914109694,437366520]
    | 4 => ![414177914414,122846143122,18914109694,437366520]
    | 5 => ![1829428115042,119847224912,20430687596,512613684]
    | 7 => ![2008419219042,122981401440,22429622338,454971114]
    | 9 => ![1836658667300,119940910274,25584450293,499561776]
    | 10 => ![2006541025482,122945750136,22408647934,455431842]
    | 12 => ![1703874014042,120107489762,24809990560,541083834]
    | 13 => ![2010515848512,123021217344,22453038394,454456926]
    | 15 => ![2680632260952,119729046530,20328747752,516157934]
    | 16 => ![3713545957512,147203097932,42014358471,361332198]
    | 17 => ![2367348075042,121406823404,21503509260,475309584]
    | 18 => ![1995394462042,122734101564,22284165094,458165592]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,122845363119,18913031275,140361184,2766584,103142248,3828346,[85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 85331174, 134062139, 134062139, 111948797, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 59095763, 111504922, 112296188, 147760845, 175818840],[4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 4673122, 2904917, 2904917, 3516166, 5639504, 5639504, 5639504, 2904917, 5639504, 5639504, 5639504, 2761756, 5746776, 6834333, 3531601, 3504087, 2608408, 2165671]⟩,
⟨67524,122845363119,18913031275,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948797, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 111155610, 112296188, 147657552, 175818840],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 2904917, 2904917, 3516166, 5639504, 5639504, 5639504, 2904917, 5639504, 5639504, 5639504, 2761756, 5746776, 6934861, 3543747, 3504087, 2610129, 2165671]⟩,
⟨67524,122845363119,18913031275,129511539,3004853,95169554,4165391,[82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 82939256, 134062139, 134062139, 111948796, 71206714, 71206714, 71206714, 134062139, 71206714, 71206714, 71206714, 140581014, 69859219, 58239593, 111155610, 112296188, 147657552, 175818840],[4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 4815388, 2904917, 2904917, 3516166, 5639504, 5639504, 5639504, 2904917, 5639504, 5639504, 5639504, 2761756, 5746776, 6934861, 3543747, 3504087, 2610129, 2165671]⟩,
⟨52162,119846444909,20429665642,0,0,0,0,[126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 126115264, 143423731, 143423731, 119766208, 76179100, 76179100, 76179100, 143423731, 76179100, 76179100, 76179100, 149942606, 74511299, 73694145, 113981274, 113981274, 149522073, 177094423],[3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 3097667, 2699327, 2699327, 3275443, 5258445, 5258445, 5258445, 2699327, 5258445, 5258445, 5258445, 2572074, 5376430, 5441483, 3445494, 3445494, 2579077, 2150264]⟩,
⟨53724,122980621437,22428596206,0,0,0,0,[138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 138454368, 155762835, 155762835, 130069996, 82732985, 82732985, 82732985, 155762835, 82732985, 82732985, 82732985, 162281710, 80643000, 78110841, 116202313, 116202313, 150054927, 177458967],[2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2808459, 2475145, 2475145, 2992588, 4827656, 4827656, 4827656, 2475145, 4827656, 4827656, 4827656, 2366581, 4951964, 5124813, 3375233, 3375233, 2570203, 2145861]⟩,
⟨51492,119940130271,25583431309,0,0,0,0,[126613722, 126613722, 126613722, 126613722, 126613722, 126613722, 126613722, 126613722, 175237082, 175237082, 146331996, 90320387, 90320387, 90320387, 175237082, 90320387, 90320387, 90320387, 170456466, 90320387, 73872564, 115944772, 115944772, 149543598, 177109149],[3083710, 3083710, 3083710, 3083710, 3083710, 3083710, 3083710, 3083710, 2172698, 2172698, 2635459, 4406441, 4406441, 4406441, 2172698, 4406441, 4406441, 4406441, 2230441, 4406441, 5427279, 3382444, 3382444, 2578719, 2150086]⟩,
⟨54930,122944970133,22407624516,0,0,0,0,[138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 138324896, 155633363, 155633363, 129961880, 82664216, 82664216, 82664216, 155633363, 82664216, 82664216, 82664216, 162152238, 80578662, 78064498, 116179008, 116179008, 150049336, 175818840],[2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2811303, 2477301, 2477301, 2994963, 4831747, 4831747, 4831747, 2477301, 4831747, 4831747, 4831747, 2368738, 4955790, 5128019, 3375885, 3375885, 2570296, 2165671]⟩,
⟨51440,120106709759,24808964228,0,0,0,0,[117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 117459936, 170456466, 170456466, 142339935, 86314328, 86314328, 86314328, 170456466, 86314328, 86314328, 86314328, 176975341, 86314328, 70596030, 116196957, 116261593, 149148299, 176838712],[3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 3340019, 2230441, 2230441, 2723128, 4614646, 4614646, 4614646, 2230441, 4614646, 4614646, 4614646, 2151702, 4614646, 5688119, 3375383, 3373573, 2585302, 2153353]⟩,
⟨59598,123020437341,22451976406,0,0,0,0,[138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 138598910, 155907377, 155907377, 130190696, 82809758, 82809758, 82809758, 155907377, 82809758, 82809758, 82809758, 162426252, 80714828, 78162579, 116228331, 116228331, 150061169, 177463237],[2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2805285, 2472738, 2472738, 2989938, 4823090, 4823090, 4823090, 2472738, 4823090, 4823090, 4823090, 2364174, 4947692, 5121234, 3374504, 3374504, 2570099, 2145809]⟩,
⟨49350,119728266527,20327737728,0,0,0,0,[125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 125486006, 142794473, 142794473, 119240745, 75844872, 75844872, 75844872, 142794473, 75844872, 75844872, 75844872, 149313348, 74198600, 94698049, 113868008, 113868008, 152056097, 177390660],[3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 3115287, 2713146, 2713146, 3290156, 5281566, 5281566, 5281566, 2713146, 5281566, 5281566, 5281566, 2582553, 5401324, 4185324, 3449432, 3449432, 2536876, 2146686]⟩,
⟨29424,147202317929,42013434241,0,0,0,0,[170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 202924353, 202924353, 250671240, 170456466, 170456466, 146945235, 146945235, 146945235, 250671240, 146945235, 146945235, 146945235, 202924353, 140718878, 120185727, 136429233, 137963131, 155131069, 180931730],[2230441, 1838276, 2230441, 2230441, 2230441, 1838276, 1838276, 1838276, 1445062, 2230441, 2230441, 2621991, 2621991, 2621991, 1445062, 2621991, 2621991, 2621991, 1838276, 2758728, 3263696, 2852933, 2819247, 2485666, 2103915]⟩,
⟨50208,121406043401,21502491914,0,0,0,0,[132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 132737620, 146945235, 150046087, 125296217, 79696549, 79696549, 79696549, 150046087, 79696549, 79696549, 79696549, 156564962, 77802163, 86967597, 115173298, 115173298, 151123454, 178189983],[2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2934005, 2621991, 2570350, 3120601, 5015118, 5015118, 5015118, 2570350, 5015118, 5015118, 5015118, 2461787, 5146167, 4575791, 3404045, 3404045, 2552408, 2137031]⟩,
⟨47855,122733321561,22283157289,0,0,0,0,[137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 137556483, 154864950, 154864950, 129320216, 82256076, 82256076, 82256076, 154864950, 82256076, 82256076, 82256076, 161383824, 80196812, 77789449, 116040694, 116040694, 150016152, 177432440],[2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2828178, 2490098, 2490098, 3009054, 4856022, 4856022, 4856022, 2490098, 4856022, 4856022, 4856022, 2381535, 4980512, 5147046, 3379758, 3379758, 2570849, 2146181]⟩,
⟨60285,124094928207,23083922833,0,0,0,0,[142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 142499978, 159808445, 159808445, 133448289, 84881801, 84881801, 84881801, 159808445, 84881801, 84881801, 84881801, 166327320, 82653396, 79558939, 116930523, 116930523, 150229633, 177578489],[2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 2719614, 2407771, 2407771, 2918398, 4699850, 4699850, 4699850, 2407771, 4699850, 4699850, 4699850, 2299207, 4832390, 5024638, 3354843, 3354843, 2567294, 2144417]⟩]
private theorem success : checkAll pk2_5_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_5_0_0_0 lg mn ≤ 117716779089168273 := by decide +kernel
theorem cert : Cert pk2_5_0_0_0 ![5000000000000,1490000000000,0,0] 117716779089168273 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_5_0_0_0 117716779089168273 ≤ 120108922713588103 := by decide +kernel
end pk2_5_0_0_0_v
end
end Band78A1.Early80

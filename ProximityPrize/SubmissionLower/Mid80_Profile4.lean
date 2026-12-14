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
def pk1_18_2_0_0 : Profile := ⟨HS176, ML348, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk1_18_2_0_0_seedTab (i : ℕ) : Mass := ML349.getD i (fun _ => 0)
private theorem pk1_18_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_2_0_0.cutWeight 0) i k = pk1_18_2_0_0_seedTab i k := running_eq_table_fast 25 (pk1_18_2_0_0.cutWeight 0) pk1_18_2_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_2_0_0_seedLimit_eq : pk1_18_2_0_0.seedLimit = (64148847281492 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_2_0_0.cutWeight 0) pk1_18_2_0_0.history pk1_18_2_0_0_seedTab pk1_18_2_0_0_seedRun]; decide +kernel
private def pk1_18_2_0_0_pointTab (i : ℕ) : Mass := ML350.getD i (fun _ => 0)
private theorem pk1_18_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_2_0_0.cutWeight 2) i k = pk1_18_2_0_0_pointTab i k := running_eq_table_fast 25 (pk1_18_2_0_0.cutWeight 2) pk1_18_2_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_2_0_0_pointLimit_eq : pk1_18_2_0_0.pointLimit = 545787794896 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_2_0_0.cutWeight 2) (fun _ => pk1_18_2_0_0.initialMass) pk1_18_2_0_0_pointTab pk1_18_2_0_0_pointRun]; decide +kernel
theorem pk1_18_2_0_0_valid : pk1_18_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_18_2_0_0 W121 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_18_2_0_0

section Prof_pk1_18_2_2_0
def pk1_18_2_2_0 : Profile := ⟨HS177, ML351, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk1_18_2_2_0_seedTab (i : ℕ) : Mass := ML352.getD i (fun _ => 0)
private theorem pk1_18_2_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_2_2_0.cutWeight 0) i k = pk1_18_2_2_0_seedTab i k := running_eq_table_fast 25 (pk1_18_2_2_0.cutWeight 0) pk1_18_2_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_2_2_0_seedLimit_eq : pk1_18_2_2_0.seedLimit = (59882716953494 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_2_2_0.cutWeight 0) pk1_18_2_2_0.history pk1_18_2_2_0_seedTab pk1_18_2_2_0_seedRun]; decide +kernel
private def pk1_18_2_2_0_pointTab (i : ℕ) : Mass := ML353.getD i (fun _ => 0)
private theorem pk1_18_2_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_2_2_0.cutWeight 2) i k = pk1_18_2_2_0_pointTab i k := running_eq_table_fast 25 (pk1_18_2_2_0.cutWeight 2) pk1_18_2_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_2_2_0_pointLimit_eq : pk1_18_2_2_0.pointLimit = 519663806096 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_2_2_0.cutWeight 2) (fun _ => pk1_18_2_2_0.initialMass) pk1_18_2_2_0_pointTab pk1_18_2_2_0_pointRun]; decide +kernel
theorem pk1_18_2_2_0_valid : pk1_18_2_2_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_18_2_2_0 W122 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_2_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_18_2_2_0

section Prof_pk1_22_18_0_0
def pk1_22_18_0_0 : Profile := ⟨HS178, ML354, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk1_22_18_0_0_seedTab (i : ℕ) : Mass := ML355.getD i (fun _ => 0)
private theorem pk1_22_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_22_18_0_0.cutWeight 0) i k = pk1_22_18_0_0_seedTab i k := running_eq_table_fast 25 (pk1_22_18_0_0.cutWeight 0) pk1_22_18_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_22_18_0_0_seedLimit_eq : pk1_22_18_0_0.seedLimit = (63678652009849 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_22_18_0_0.cutWeight 0) pk1_22_18_0_0.history pk1_22_18_0_0_seedTab pk1_22_18_0_0_seedRun]; decide +kernel
private def pk1_22_18_0_0_pointTab (i : ℕ) : Mass := ML356.getD i (fun _ => 0)
private theorem pk1_22_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_22_18_0_0.cutWeight 2) i k = pk1_22_18_0_0_pointTab i k := running_eq_table_fast 25 (pk1_22_18_0_0.cutWeight 2) pk1_22_18_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_22_18_0_0_pointLimit_eq : pk1_22_18_0_0.pointLimit = 545787794896 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_22_18_0_0.cutWeight 2) (fun _ => pk1_22_18_0_0.initialMass) pk1_22_18_0_0_pointTab pk1_22_18_0_0_pointRun]; decide +kernel
theorem pk1_22_18_0_0_valid : pk1_22_18_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_22_18_0_0 W123 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_22_18_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_22_18_0_0

section Prof_pk1_22_22_4_0
def pk1_22_22_4_0 : Profile := ⟨HS179, ML357, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk1_22_22_4_0_seedTab (i : ℕ) : Mass := ML358.getD i (fun _ => 0)
private theorem pk1_22_22_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_22_22_4_0.cutWeight 0) i k = pk1_22_22_4_0_seedTab i k := running_eq_table_fast 25 (pk1_22_22_4_0.cutWeight 0) pk1_22_22_4_0_seedTab (by decide) (by decide +kernel)
theorem pk1_22_22_4_0_seedLimit_eq : pk1_22_22_4_0.seedLimit = (62904659016421 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_22_22_4_0.cutWeight 0) pk1_22_22_4_0.history pk1_22_22_4_0_seedTab pk1_22_22_4_0_seedRun]; decide +kernel
private def pk1_22_22_4_0_pointTab (i : ℕ) : Mass := ML359.getD i (fun _ => 0)
private theorem pk1_22_22_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_22_22_4_0.cutWeight 2) i k = pk1_22_22_4_0_pointTab i k := running_eq_table_fast 25 (pk1_22_22_4_0.cutWeight 2) pk1_22_22_4_0_pointTab (by decide) (by decide +kernel)
theorem pk1_22_22_4_0_pointLimit_eq : pk1_22_22_4_0.pointLimit = 545787794896 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_22_22_4_0.cutWeight 2) (fun _ => pk1_22_22_4_0.initialMass) pk1_22_22_4_0_pointTab pk1_22_22_4_0_pointRun]; decide +kernel
theorem pk1_22_22_4_0_valid : pk1_22_22_4_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_22_22_4_0 W124 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_22_22_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_22_22_4_0

section Prof_pk1_26_10_0_0
def pk1_26_10_0_0 : Profile := ⟨HS180, ML360, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk1_26_10_0_0_seedTab (i : ℕ) : Mass := ML144.getD i (fun _ => 0)
private theorem pk1_26_10_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_0_0.cutWeight 0) i k = pk1_26_10_0_0_seedTab i k := running_eq_table_fast 25 (pk1_26_10_0_0.cutWeight 0) pk1_26_10_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_10_0_0_seedLimit_eq : pk1_26_10_0_0.seedLimit = (61686034236721 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_0_0.cutWeight 0) pk1_26_10_0_0.history pk1_26_10_0_0_seedTab pk1_26_10_0_0_seedRun]; decide +kernel
private def pk1_26_10_0_0_pointTab (i : ℕ) : Mass := ML145.getD i (fun _ => 0)
private theorem pk1_26_10_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_0_0.cutWeight 2) i k = pk1_26_10_0_0_pointTab i k := running_eq_table_fast 25 (pk1_26_10_0_0.cutWeight 2) pk1_26_10_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_10_0_0_pointLimit_eq : pk1_26_10_0_0.pointLimit = 545787794896 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_0_0.cutWeight 2) (fun _ => pk1_26_10_0_0.initialMass) pk1_26_10_0_0_pointTab pk1_26_10_0_0_pointRun]; decide +kernel
theorem pk1_26_10_0_0_valid : pk1_26_10_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_26_10_0_0 W125 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_10_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_10_0_0

section Prof_pk1_26_10_2_0
def pk1_26_10_2_0 : Profile := ⟨HS181, ML361, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk1_26_10_2_0_seedTab (i : ℕ) : Mass := ML141.getD i (fun _ => 0)
private theorem pk1_26_10_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_2_0.cutWeight 0) i k = pk1_26_10_2_0_seedTab i k := running_eq_table_fast 25 (pk1_26_10_2_0.cutWeight 0) pk1_26_10_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_10_2_0_seedLimit_eq : pk1_26_10_2_0.seedLimit = (57419903908723 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_2_0.cutWeight 0) pk1_26_10_2_0.history pk1_26_10_2_0_seedTab pk1_26_10_2_0_seedRun]; decide +kernel
private def pk1_26_10_2_0_pointTab (i : ℕ) : Mass := ML142.getD i (fun _ => 0)
private theorem pk1_26_10_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_2_0.cutWeight 2) i k = pk1_26_10_2_0_pointTab i k := running_eq_table_fast 25 (pk1_26_10_2_0.cutWeight 2) pk1_26_10_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_10_2_0_pointLimit_eq : pk1_26_10_2_0.pointLimit = 519663806096 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_2_0.cutWeight 2) (fun _ => pk1_26_10_2_0.initialMass) pk1_26_10_2_0_pointTab pk1_26_10_2_0_pointRun]; decide +kernel
theorem pk1_26_10_2_0_valid : pk1_26_10_2_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_26_10_2_0 W126 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_10_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_10_2_0

section Prof_pk1_26_10_8_0
def pk1_26_10_8_0 : Profile := ⟨HS182, ML362, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk1_26_10_8_0_seedTab (i : ℕ) : Mass := ML144.getD i (fun _ => 0)
private theorem pk1_26_10_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_8_0.cutWeight 0) i k = pk1_26_10_8_0_seedTab i k := running_eq_table_fast 25 (pk1_26_10_8_0.cutWeight 0) pk1_26_10_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_10_8_0_seedLimit_eq : pk1_26_10_8_0.seedLimit = (60037902978119 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_8_0.cutWeight 0) pk1_26_10_8_0.history pk1_26_10_8_0_seedTab pk1_26_10_8_0_seedRun]; decide +kernel
private def pk1_26_10_8_0_pointTab (i : ℕ) : Mass := ML145.getD i (fun _ => 0)
private theorem pk1_26_10_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_8_0.cutWeight 2) i k = pk1_26_10_8_0_pointTab i k := running_eq_table_fast 25 (pk1_26_10_8_0.cutWeight 2) pk1_26_10_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_10_8_0_pointLimit_eq : pk1_26_10_8_0.pointLimit = 545787794896 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_8_0.cutWeight 2) (fun _ => pk1_26_10_8_0.initialMass) pk1_26_10_8_0_pointTab pk1_26_10_8_0_pointRun]; decide +kernel
theorem pk1_26_10_8_0_valid : pk1_26_10_8_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_26_10_8_0 W48 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_10_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_10_8_0

section Prof_pk1_26_18_0_0
def pk1_26_18_0_0 : Profile := ⟨HS183, ML363, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk1_26_18_0_0_seedTab (i : ℕ) : Mass := ML364.getD i (fun _ => 0)
private theorem pk1_26_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_0_0.cutWeight 0) i k = pk1_26_18_0_0_seedTab i k := running_eq_table_fast 25 (pk1_26_18_0_0.cutWeight 0) pk1_26_18_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_18_0_0_seedLimit_eq : pk1_26_18_0_0.seedLimit = (62624277875751 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_0_0.cutWeight 0) pk1_26_18_0_0.history pk1_26_18_0_0_seedTab pk1_26_18_0_0_seedRun]; decide +kernel
private def pk1_26_18_0_0_pointTab (i : ℕ) : Mass := ML365.getD i (fun _ => 0)
private theorem pk1_26_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_0_0.cutWeight 2) i k = pk1_26_18_0_0_pointTab i k := running_eq_table_fast 25 (pk1_26_18_0_0.cutWeight 2) pk1_26_18_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_18_0_0_pointLimit_eq : pk1_26_18_0_0.pointLimit = 545787794896 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_0_0.cutWeight 2) (fun _ => pk1_26_18_0_0.initialMass) pk1_26_18_0_0_pointTab pk1_26_18_0_0_pointRun]; decide +kernel
theorem pk1_26_18_0_0_valid : pk1_26_18_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_26_18_0_0 W127 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_18_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_18_0_0

section Prof_pk1_26_18_16_0
def pk1_26_18_16_0 : Profile := ⟨HS184, ML366, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk1_26_18_16_0_seedTab (i : ℕ) : Mass := ML367.getD i (fun _ => 0)
private theorem pk1_26_18_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_16_0.cutWeight 0) i k = pk1_26_18_16_0_seedTab i k := running_eq_table_fast 25 (pk1_26_18_16_0.cutWeight 0) pk1_26_18_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_18_16_0_seedLimit_eq : pk1_26_18_16_0.seedLimit = (62624277875751 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_16_0.cutWeight 0) pk1_26_18_16_0.history pk1_26_18_16_0_seedTab pk1_26_18_16_0_seedRun]; decide +kernel
private def pk1_26_18_16_0_pointTab (i : ℕ) : Mass := ML368.getD i (fun _ => 0)
private theorem pk1_26_18_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_16_0.cutWeight 2) i k = pk1_26_18_16_0_pointTab i k := running_eq_table_fast 25 (pk1_26_18_16_0.cutWeight 2) pk1_26_18_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_18_16_0_pointLimit_eq : pk1_26_18_16_0.pointLimit = 545787794896 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_16_0.cutWeight 2) (fun _ => pk1_26_18_16_0.initialMass) pk1_26_18_16_0_pointTab pk1_26_18_16_0_pointRun]; decide +kernel
theorem pk1_26_18_16_0_valid : pk1_26_18_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_26_18_16_0 W128 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_18_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_18_16_0

section Prof_pk1_26_18_18_0
def pk1_26_18_18_0 : Profile := ⟨HS185, ML369, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk1_26_18_18_0_seedTab (i : ℕ) : Mass := ML370.getD i (fun _ => 0)
private theorem pk1_26_18_18_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_18_0.cutWeight 0) i k = pk1_26_18_18_0_seedTab i k := running_eq_table_fast 25 (pk1_26_18_18_0.cutWeight 0) pk1_26_18_18_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_18_18_0_seedLimit_eq : pk1_26_18_18_0.seedLimit = (58358147547753 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_18_0.cutWeight 0) pk1_26_18_18_0.history pk1_26_18_18_0_seedTab pk1_26_18_18_0_seedRun]; decide +kernel
private def pk1_26_18_18_0_pointTab (i : ℕ) : Mass := ML371.getD i (fun _ => 0)
private theorem pk1_26_18_18_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_18_0.cutWeight 2) i k = pk1_26_18_18_0_pointTab i k := running_eq_table_fast 25 (pk1_26_18_18_0.cutWeight 2) pk1_26_18_18_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_18_18_0_pointLimit_eq : pk1_26_18_18_0.pointLimit = 519663806096 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_18_0.cutWeight 2) (fun _ => pk1_26_18_18_0.initialMass) pk1_26_18_18_0_pointTab pk1_26_18_18_0_pointRun]; decide +kernel
theorem pk1_26_18_18_0_valid : pk1_26_18_18_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_26_18_18_0 W129 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_18_18_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_18_18_0

section Prof_pk1_26_18_2_0
def pk1_26_18_2_0 : Profile := ⟨HS186, ML372, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk1_26_18_2_0_seedTab (i : ℕ) : Mass := ML373.getD i (fun _ => 0)
private theorem pk1_26_18_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_2_0.cutWeight 0) i k = pk1_26_18_2_0_seedTab i k := running_eq_table_fast 25 (pk1_26_18_2_0.cutWeight 0) pk1_26_18_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_18_2_0_seedLimit_eq : pk1_26_18_2_0.seedLimit = (58358147547753 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_2_0.cutWeight 0) pk1_26_18_2_0.history pk1_26_18_2_0_seedTab pk1_26_18_2_0_seedRun]; decide +kernel
private def pk1_26_18_2_0_pointTab (i : ℕ) : Mass := ML374.getD i (fun _ => 0)
private theorem pk1_26_18_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_2_0.cutWeight 2) i k = pk1_26_18_2_0_pointTab i k := running_eq_table_fast 25 (pk1_26_18_2_0.cutWeight 2) pk1_26_18_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_18_2_0_pointLimit_eq : pk1_26_18_2_0.pointLimit = 519663806096 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_2_0.cutWeight 2) (fun _ => pk1_26_18_2_0.initialMass) pk1_26_18_2_0_pointTab pk1_26_18_2_0_pointRun]; decide +kernel
theorem pk1_26_18_2_0_valid : pk1_26_18_2_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_26_18_2_0 W130 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_18_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_18_2_0

section Prof_pk1_26_26_10_0
def pk1_26_26_10_0 : Profile := ⟨HS187, ML375, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk1_26_26_10_0_seedTab (i : ℕ) : Mass := ML180.getD i (fun _ => 0)
private theorem pk1_26_26_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_10_0.cutWeight 0) i k = pk1_26_26_10_0_seedTab i k := running_eq_table_fast 25 (pk1_26_26_10_0.cutWeight 0) pk1_26_26_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_26_10_0_seedLimit_eq : pk1_26_26_10_0.seedLimit = (55718668511649 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_10_0.cutWeight 0) pk1_26_26_10_0.history pk1_26_26_10_0_seedTab pk1_26_26_10_0_seedRun]; decide +kernel
private def pk1_26_26_10_0_pointTab (i : ℕ) : Mass := ML181.getD i (fun _ => 0)
private theorem pk1_26_26_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_10_0.cutWeight 2) i k = pk1_26_26_10_0_pointTab i k := running_eq_table_fast 25 (pk1_26_26_10_0.cutWeight 2) pk1_26_26_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_26_10_0_pointLimit_eq : pk1_26_26_10_0.pointLimit = 519663806096 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_10_0.cutWeight 2) (fun _ => pk1_26_26_10_0.initialMass) pk1_26_26_10_0_pointTab pk1_26_26_10_0_pointRun]; decide +kernel
theorem pk1_26_26_10_0_valid : pk1_26_26_10_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_26_26_10_0 W64 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_26_10_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_26_10_0

section Prof_pk1_26_26_18_0
def pk1_26_26_18_0 : Profile := ⟨HS188, ML376, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk1_26_26_18_0_seedTab (i : ℕ) : Mass := ML183.getD i (fun _ => 0)
private theorem pk1_26_26_18_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_18_0.cutWeight 0) i k = pk1_26_26_18_0_seedTab i k := running_eq_table_fast 25 (pk1_26_26_18_0.cutWeight 0) pk1_26_26_18_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_26_18_0_seedLimit_eq : pk1_26_26_18_0.seedLimit = (57366799770251 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_18_0.cutWeight 0) pk1_26_26_18_0.history pk1_26_26_18_0_seedTab pk1_26_26_18_0_seedRun]; decide +kernel
private def pk1_26_26_18_0_pointTab (i : ℕ) : Mass := ML184.getD i (fun _ => 0)
private theorem pk1_26_26_18_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_18_0.cutWeight 2) i k = pk1_26_26_18_0_pointTab i k := running_eq_table_fast 25 (pk1_26_26_18_0.cutWeight 2) pk1_26_26_18_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_26_18_0_pointLimit_eq : pk1_26_26_18_0.pointLimit = 519663806096 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_18_0.cutWeight 2) (fun _ => pk1_26_26_18_0.initialMass) pk1_26_26_18_0_pointTab pk1_26_26_18_0_pointRun]; decide +kernel
theorem pk1_26_26_18_0_valid : pk1_26_26_18_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_26_26_18_0 W65 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_26_18_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_26_18_0

section Prof_pk1_26_26_24_0
def pk1_26_26_24_0 : Profile := ⟨HS189, ML377, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk1_26_26_24_0_seedTab (i : ℕ) : Mass := ML174.getD i (fun _ => 0)
private theorem pk1_26_26_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_24_0.cutWeight 0) i k = pk1_26_26_24_0_seedTab i k := running_eq_table_fast 25 (pk1_26_26_24_0.cutWeight 0) pk1_26_26_24_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_26_24_0_seedLimit_eq : pk1_26_26_24_0.seedLimit = (59984798839647 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_24_0.cutWeight 0) pk1_26_26_24_0.history pk1_26_26_24_0_seedTab pk1_26_26_24_0_seedRun]; decide +kernel
private def pk1_26_26_24_0_pointTab (i : ℕ) : Mass := ML175.getD i (fun _ => 0)
private theorem pk1_26_26_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_24_0.cutWeight 2) i k = pk1_26_26_24_0_pointTab i k := running_eq_table_fast 25 (pk1_26_26_24_0.cutWeight 2) pk1_26_26_24_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_26_24_0_pointLimit_eq : pk1_26_26_24_0.pointLimit = 545787794896 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_24_0.cutWeight 2) (fun _ => pk1_26_26_24_0.initialMass) pk1_26_26_24_0_pointTab pk1_26_26_24_0_pointRun]; decide +kernel
theorem pk1_26_26_24_0_valid : pk1_26_26_24_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_26_26_24_0 W62 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_26_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_26_24_0

section Prof_pk1_26_26_2_0
def pk1_26_26_2_0 : Profile := ⟨HS190, ML378, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk1_26_26_2_0_seedTab (i : ℕ) : Mass := ML180.getD i (fun _ => 0)
private theorem pk1_26_26_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_2_0.cutWeight 0) i k = pk1_26_26_2_0_seedTab i k := running_eq_table_fast 25 (pk1_26_26_2_0.cutWeight 0) pk1_26_26_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_26_2_0_seedLimit_eq : pk1_26_26_2_0.seedLimit = (57366799770251 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_2_0.cutWeight 0) pk1_26_26_2_0.history pk1_26_26_2_0_seedTab pk1_26_26_2_0_seedRun]; decide +kernel
private def pk1_26_26_2_0_pointTab (i : ℕ) : Mass := ML181.getD i (fun _ => 0)
private theorem pk1_26_26_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_2_0.cutWeight 2) i k = pk1_26_26_2_0_pointTab i k := running_eq_table_fast 25 (pk1_26_26_2_0.cutWeight 2) pk1_26_26_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_26_2_0_pointLimit_eq : pk1_26_26_2_0.pointLimit = 519663806096 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_2_0.cutWeight 2) (fun _ => pk1_26_26_2_0.initialMass) pk1_26_26_2_0_pointTab pk1_26_26_2_0_pointRun]; decide +kernel
theorem pk1_26_26_2_0_valid : pk1_26_26_2_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_26_26_2_0 W66 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_26_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_26_2_0

section Prof_pk1_26_26_8_0
def pk1_26_26_8_0 : Profile := ⟨HS191, ML379, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk1_26_26_8_0_seedTab (i : ℕ) : Mass := ML177.getD i (fun _ => 0)
private theorem pk1_26_26_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_8_0.cutWeight 0) i k = pk1_26_26_8_0_seedTab i k := running_eq_table_fast 25 (pk1_26_26_8_0.cutWeight 0) pk1_26_26_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_26_8_0_seedLimit_eq : pk1_26_26_8_0.seedLimit = (59984798839647 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_8_0.cutWeight 0) pk1_26_26_8_0.history pk1_26_26_8_0_seedTab pk1_26_26_8_0_seedRun]; decide +kernel
private def pk1_26_26_8_0_pointTab (i : ℕ) : Mass := ML178.getD i (fun _ => 0)
private theorem pk1_26_26_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_26_8_0.cutWeight 2) i k = pk1_26_26_8_0_pointTab i k := running_eq_table_fast 25 (pk1_26_26_8_0.cutWeight 2) pk1_26_26_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_26_8_0_pointLimit_eq : pk1_26_26_8_0.pointLimit = 545787794896 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_26_8_0.cutWeight 2) (fun _ => pk1_26_26_8_0.initialMass) pk1_26_26_8_0_pointTab pk1_26_26_8_0_pointRun]; decide +kernel
theorem pk1_26_26_8_0_valid : pk1_26_26_8_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_26_26_8_0 W131 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_26_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_26_8_0

section Prof_pk1_26_2_0_0
def pk1_26_2_0_0 : Profile := ⟨HS192, ML380, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk1_26_2_0_0_seedTab (i : ℕ) : Mass := ML137.getD i (fun _ => 0)
private theorem pk1_26_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_2_0_0.cutWeight 0) i k = pk1_26_2_0_0_seedTab i k := running_eq_table_fast 25 (pk1_26_2_0_0.cutWeight 0) pk1_26_2_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_2_0_0_seedLimit_eq : pk1_26_2_0_0.seedLimit = (62677382014223 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_2_0_0.cutWeight 0) pk1_26_2_0_0.history pk1_26_2_0_0_seedTab pk1_26_2_0_0_seedRun]; decide +kernel
private def pk1_26_2_0_0_pointTab (i : ℕ) : Mass := ML138.getD i (fun _ => 0)
private theorem pk1_26_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_2_0_0.cutWeight 2) i k = pk1_26_2_0_0_pointTab i k := running_eq_table_fast 25 (pk1_26_2_0_0.cutWeight 2) pk1_26_2_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_2_0_0_pointLimit_eq : pk1_26_2_0_0.pointLimit = 545787794896 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_2_0_0.cutWeight 2) (fun _ => pk1_26_2_0_0.initialMass) pk1_26_2_0_0_pointTab pk1_26_2_0_0_pointRun]; decide +kernel
theorem pk1_26_2_0_0_valid : pk1_26_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_26_2_0_0 W45 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_2_0_0

section Prof_pk1_2_2_0_0
def pk1_2_2_0_0 : Profile := ⟨HS193, ML381, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def pk1_2_2_0_0_seedTab (i : ℕ) : Mass := ML382.getD i (fun _ => 0)
private theorem pk1_2_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_0_0.cutWeight 0) i k = pk1_2_2_0_0_seedTab i k := running_eq_table_fast 25 (pk1_2_2_0_0.cutWeight 0) pk1_2_2_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_2_2_0_0_seedLimit_eq : pk1_2_2_0_0.seedLimit = (64237461908908 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_2_2_0_0.cutWeight 0) pk1_2_2_0_0.history pk1_2_2_0_0_seedTab pk1_2_2_0_0_seedRun]; decide +kernel
private def pk1_2_2_0_0_pointTab (i : ℕ) : Mass := ML383.getD i (fun _ => 0)
private theorem pk1_2_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_0_0.cutWeight 2) i k = pk1_2_2_0_0_pointTab i k := running_eq_table_fast 25 (pk1_2_2_0_0.cutWeight 2) pk1_2_2_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_2_2_0_0_pointLimit_eq : pk1_2_2_0_0.pointLimit = 545787794896 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_2_2_0_0.cutWeight 2) (fun _ => pk1_2_2_0_0.initialMass) pk1_2_2_0_0_pointTab pk1_2_2_0_0_pointRun]; decide +kernel
theorem pk1_2_2_0_0_valid : pk1_2_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_2_2_0_0 W132 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_2_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_2_2_0_0

section Prof_pk1_2_2_2_0
def pk1_2_2_2_0 : Profile := ⟨HS194, ML384, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def pk1_2_2_2_0_seedTab (i : ℕ) : Mass := ML385.getD i (fun _ => 0)
private theorem pk1_2_2_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_2_0.cutWeight 0) i k = pk1_2_2_2_0_seedTab i k := running_eq_table_fast 25 (pk1_2_2_2_0.cutWeight 0) pk1_2_2_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_2_2_2_0_seedLimit_eq : pk1_2_2_2_0.seedLimit = (59971331580910 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_2_2_2_0.cutWeight 0) pk1_2_2_2_0.history pk1_2_2_2_0_seedTab pk1_2_2_2_0_seedRun]; decide +kernel
private def pk1_2_2_2_0_pointTab (i : ℕ) : Mass := ML386.getD i (fun _ => 0)
private theorem pk1_2_2_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_2_0.cutWeight 2) i k = pk1_2_2_2_0_pointTab i k := running_eq_table_fast 25 (pk1_2_2_2_0.cutWeight 2) pk1_2_2_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_2_2_2_0_pointLimit_eq : pk1_2_2_2_0.pointLimit = 519663806096 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_2_2_2_0.cutWeight 2) (fun _ => pk1_2_2_2_0.initialMass) pk1_2_2_2_0_pointTab pk1_2_2_2_0_pointRun]; decide +kernel
theorem pk1_2_2_2_0_valid : pk1_2_2_2_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_2_2_2_0 W133 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_2_2_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_2_2_2_0

section Prof_pk1_30_10_0_0
def pk1_30_10_0_0 : Profile := ⟨HS195, ML387, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk1_30_10_0_0_seedTab (i : ℕ) : Mass := ML213.getD i (fun _ => 0)
private theorem pk1_30_10_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_0_0.cutWeight 0) i k = pk1_30_10_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_10_0_0.cutWeight 0) pk1_30_10_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_10_0_0_seedLimit_eq : pk1_30_10_0_0.seedLimit = (61191134622724 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_0_0.cutWeight 0) pk1_30_10_0_0.history pk1_30_10_0_0_seedTab pk1_30_10_0_0_seedRun]; decide +kernel
private def pk1_30_10_0_0_pointTab (i : ℕ) : Mass := ML214.getD i (fun _ => 0)
private theorem pk1_30_10_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_0_0.cutWeight 2) i k = pk1_30_10_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_10_0_0.cutWeight 2) pk1_30_10_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_10_0_0_pointLimit_eq : pk1_30_10_0_0.pointLimit = 545787794896 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_0_0.cutWeight 2) (fun _ => pk1_30_10_0_0.initialMass) pk1_30_10_0_0_pointTab pk1_30_10_0_0_pointRun]; decide +kernel
theorem pk1_30_10_0_0_valid : pk1_30_10_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_10_0_0 W76 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_10_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_10_0_0

section Prof_pk1_30_10_10_0
def pk1_30_10_10_0 : Profile := ⟨HS196, ML388, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk1_30_10_10_0_seedTab (i : ℕ) : Mass := ML389.getD i (fun _ => 0)
private theorem pk1_30_10_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_10_0.cutWeight 0) i k = pk1_30_10_10_0_seedTab i k := running_eq_table_fast 25 (pk1_30_10_10_0.cutWeight 0) pk1_30_10_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_10_10_0_seedLimit_eq : pk1_30_10_10_0.seedLimit = (55165853857153 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_10_0.cutWeight 0) pk1_30_10_10_0.history pk1_30_10_10_0_seedTab pk1_30_10_10_0_seedRun]; decide +kernel
private def pk1_30_10_10_0_pointTab (i : ℕ) : Mass := ML390.getD i (fun _ => 0)
private theorem pk1_30_10_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_10_0.cutWeight 2) i k = pk1_30_10_10_0_pointTab i k := running_eq_table_fast 25 (pk1_30_10_10_0.cutWeight 2) pk1_30_10_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_10_10_0_pointLimit_eq : pk1_30_10_10_0.pointLimit = 519663806096 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_10_0.cutWeight 2) (fun _ => pk1_30_10_10_0.initialMass) pk1_30_10_10_0_pointTab pk1_30_10_10_0_pointRun]; decide +kernel
theorem pk1_30_10_10_0_valid : pk1_30_10_10_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_10_10_0 W134 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_10_10_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_10_10_0

section Prof_pk1_30_10_2_0
def pk1_30_10_2_0 : Profile := ⟨HS197, ML391, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk1_30_10_2_0_seedTab (i : ℕ) : Mass := ML392.getD i (fun _ => 0)
private theorem pk1_30_10_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_2_0.cutWeight 0) i k = pk1_30_10_2_0_seedTab i k := running_eq_table_fast 25 (pk1_30_10_2_0.cutWeight 0) pk1_30_10_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_10_2_0_seedLimit_eq : pk1_30_10_2_0.seedLimit = (56743025096674 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_2_0.cutWeight 0) pk1_30_10_2_0.history pk1_30_10_2_0_seedTab pk1_30_10_2_0_seedRun]; decide +kernel
private def pk1_30_10_2_0_pointTab (i : ℕ) : Mass := ML393.getD i (fun _ => 0)
private theorem pk1_30_10_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_2_0.cutWeight 2) i k = pk1_30_10_2_0_pointTab i k := running_eq_table_fast 25 (pk1_30_10_2_0.cutWeight 2) pk1_30_10_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_10_2_0_pointLimit_eq : pk1_30_10_2_0.pointLimit = 519663806096 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_2_0.cutWeight 2) (fun _ => pk1_30_10_2_0.initialMass) pk1_30_10_2_0_pointTab pk1_30_10_2_0_pointRun]; decide +kernel
theorem pk1_30_10_2_0_valid : pk1_30_10_2_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_10_2_0 W135 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_10_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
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
def pk1_30_10_8_0 : Profile := ⟨HS198, ML394, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk1_30_10_8_0_seedTab (i : ℕ) : Mass := ML217.getD i (fun _ => 0)
private theorem pk1_30_10_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_8_0.cutWeight 0) i k = pk1_30_10_8_0_seedTab i k := running_eq_table_fast 25 (pk1_30_10_8_0.cutWeight 0) pk1_30_10_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_10_8_0_seedLimit_eq : pk1_30_10_8_0.seedLimit = (59613963383203 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_8_0.cutWeight 0) pk1_30_10_8_0.history pk1_30_10_8_0_seedTab pk1_30_10_8_0_seedRun]; decide +kernel
private def pk1_30_10_8_0_pointTab (i : ℕ) : Mass := ML218.getD i (fun _ => 0)
private theorem pk1_30_10_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_10_8_0.cutWeight 2) i k = pk1_30_10_8_0_pointTab i k := running_eq_table_fast 25 (pk1_30_10_8_0.cutWeight 2) pk1_30_10_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_10_8_0_pointLimit_eq : pk1_30_10_8_0.pointLimit = 545787794896 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_10_8_0.cutWeight 2) (fun _ => pk1_30_10_8_0.initialMass) pk1_30_10_8_0_pointTab pk1_30_10_8_0_pointRun]; decide +kernel
theorem pk1_30_10_8_0_valid : pk1_30_10_8_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_10_8_0 W77 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_10_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_10_8_0

section Prof_pk1_30_12_12_0
def pk1_30_12_12_0 : Profile := ⟨HS199, ML395, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk1_30_12_12_0_seedTab (i : ℕ) : Mass := ML396.getD i (fun _ => 0)
private theorem pk1_30_12_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_12_12_0.cutWeight 0) i k = pk1_30_12_12_0_seedTab i k := running_eq_table_fast 25 (pk1_30_12_12_0.cutWeight 0) pk1_30_12_12_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_12_12_0_seedLimit_eq : pk1_30_12_12_0.seedLimit = (63280860805983 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_12_12_0.cutWeight 0) pk1_30_12_12_0.history pk1_30_12_12_0_seedTab pk1_30_12_12_0_seedRun]; decide +kernel
private def pk1_30_12_12_0_pointTab (i : ℕ) : Mass := ML397.getD i (fun _ => 0)
private theorem pk1_30_12_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_12_12_0.cutWeight 2) i k = pk1_30_12_12_0_pointTab i k := running_eq_table_fast 25 (pk1_30_12_12_0.cutWeight 2) pk1_30_12_12_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_12_12_0_pointLimit_eq : pk1_30_12_12_0.pointLimit = 569640132496 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_12_12_0.cutWeight 2) (fun _ => pk1_30_12_12_0.initialMass) pk1_30_12_12_0_pointTab pk1_30_12_12_0_pointRun]; decide +kernel
theorem pk1_30_12_12_0_valid : pk1_30_12_12_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_12_12_0 W136 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_12_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_12_12_0

section Prof_pk1_30_14_12_0
def pk1_30_14_12_0 : Profile := ⟨HS200, ML398, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk1_30_14_12_0_seedTab (i : ℕ) : Mass := ML399.getD i (fun _ => 0)
private theorem pk1_30_14_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_12_0.cutWeight 0) i k = pk1_30_14_12_0_seedTab i k := running_eq_table_fast 25 (pk1_30_14_12_0.cutWeight 0) pk1_30_14_12_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_14_12_0_seedLimit_eq : pk1_30_14_12_0.seedLimit = (58633473178233 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_12_0.cutWeight 0) pk1_30_14_12_0.history pk1_30_14_12_0_seedTab pk1_30_14_12_0_seedRun]; decide +kernel
private def pk1_30_14_12_0_pointTab (i : ℕ) : Mass := ML400.getD i (fun _ => 0)
private theorem pk1_30_14_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_12_0.cutWeight 2) i k = pk1_30_14_12_0_pointTab i k := running_eq_table_fast 25 (pk1_30_14_12_0.cutWeight 2) pk1_30_14_12_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_14_12_0_pointLimit_eq : pk1_30_14_12_0.pointLimit = 545787794896 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_12_0.cutWeight 2) (fun _ => pk1_30_14_12_0.initialMass) pk1_30_14_12_0_pointTab pk1_30_14_12_0_pointRun]; decide +kernel
theorem pk1_30_14_12_0_valid : pk1_30_14_12_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_14_12_0 W137 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_14_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_14_12_0

section Prof_pk1_30_14_4_0
def pk1_30_14_4_0 : Profile := ⟨HS201, ML401, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk1_30_14_4_0_seedTab (i : ℕ) : Mass := ML402.getD i (fun _ => 0)
private theorem pk1_30_14_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_4_0.cutWeight 0) i k = pk1_30_14_4_0_seedTab i k := running_eq_table_fast 25 (pk1_30_14_4_0.cutWeight 0) pk1_30_14_4_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_14_4_0_seedLimit_eq : pk1_30_14_4_0.seedLimit = (60306064892432 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_4_0.cutWeight 0) pk1_30_14_4_0.history pk1_30_14_4_0_seedTab pk1_30_14_4_0_seedRun]; decide +kernel
private def pk1_30_14_4_0_pointTab (i : ℕ) : Mass := ML403.getD i (fun _ => 0)
private theorem pk1_30_14_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_4_0.cutWeight 2) i k = pk1_30_14_4_0_pointTab i k := running_eq_table_fast 25 (pk1_30_14_4_0.cutWeight 2) pk1_30_14_4_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_14_4_0_pointLimit_eq : pk1_30_14_4_0.pointLimit = 545787794896 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_4_0.cutWeight 2) (fun _ => pk1_30_14_4_0.initialMass) pk1_30_14_4_0_pointTab pk1_30_14_4_0_pointRun]; decide +kernel
theorem pk1_30_14_4_0_valid : pk1_30_14_4_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_14_4_0 W138 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_14_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_14_4_0

section Prof_pk1_30_14_8_0
def pk1_30_14_8_0 : Profile := ⟨HS202, ML404, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk1_30_14_8_0_seedTab (i : ℕ) : Mass := ML405.getD i (fun _ => 0)
private theorem pk1_30_14_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_8_0.cutWeight 0) i k = pk1_30_14_8_0_seedTab i k := running_eq_table_fast 25 (pk1_30_14_8_0.cutWeight 0) pk1_30_14_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_14_8_0_seedLimit_eq : pk1_30_14_8_0.seedLimit = (59215121709143 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_8_0.cutWeight 0) pk1_30_14_8_0.history pk1_30_14_8_0_seedTab pk1_30_14_8_0_seedRun]; decide +kernel
private def pk1_30_14_8_0_pointTab (i : ℕ) : Mass := ML406.getD i (fun _ => 0)
private theorem pk1_30_14_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_14_8_0.cutWeight 2) i k = pk1_30_14_8_0_pointTab i k := running_eq_table_fast 25 (pk1_30_14_8_0.cutWeight 2) pk1_30_14_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_14_8_0_pointLimit_eq : pk1_30_14_8_0.pointLimit = 545787794896 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_14_8_0.cutWeight 2) (fun _ => pk1_30_14_8_0.initialMass) pk1_30_14_8_0_pointTab pk1_30_14_8_0_pointRun]; decide +kernel
theorem pk1_30_14_8_0_valid : pk1_30_14_8_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_14_8_0 W139 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_14_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_14_8_0

section Prof_pk1_30_18_0_0
def pk1_30_18_0_0 : Profile := ⟨HS203, ML407, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk1_30_18_0_0_seedTab (i : ℕ) : Mass := ML238.getD i (fun _ => 0)
private theorem pk1_30_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_0_0.cutWeight 0) i k = pk1_30_18_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_18_0_0.cutWeight 0) pk1_30_18_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_18_0_0_seedLimit_eq : pk1_30_18_0_0.seedLimit = (62207186742580 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_0_0.cutWeight 0) pk1_30_18_0_0.history pk1_30_18_0_0_seedTab pk1_30_18_0_0_seedRun]; decide +kernel
private def pk1_30_18_0_0_pointTab (i : ℕ) : Mass := ML239.getD i (fun _ => 0)
private theorem pk1_30_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_0_0.cutWeight 2) i k = pk1_30_18_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_18_0_0.cutWeight 2) pk1_30_18_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_18_0_0_pointLimit_eq : pk1_30_18_0_0.pointLimit = 545787794896 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_0_0.cutWeight 2) (fun _ => pk1_30_18_0_0.initialMass) pk1_30_18_0_0_pointTab pk1_30_18_0_0_pointRun]; decide +kernel
theorem pk1_30_18_0_0_valid : pk1_30_18_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_18_0_0 W84 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_18_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_18_0_0

section Prof_pk1_30_18_16_0
def pk1_30_18_16_0 : Profile := ⟨HS204, ML408, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk1_30_18_16_0_seedTab (i : ℕ) : Mass := ML241.getD i (fun _ => 0)
private theorem pk1_30_18_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_16_0.cutWeight 0) i k = pk1_30_18_16_0_seedTab i k := running_eq_table_fast 25 (pk1_30_18_16_0.cutWeight 0) pk1_30_18_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_18_16_0_seedLimit_eq : pk1_30_18_16_0.seedLimit = (62207186742580 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_16_0.cutWeight 0) pk1_30_18_16_0.history pk1_30_18_16_0_seedTab pk1_30_18_16_0_seedRun]; decide +kernel
private def pk1_30_18_16_0_pointTab (i : ℕ) : Mass := ML242.getD i (fun _ => 0)
private theorem pk1_30_18_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_16_0.cutWeight 2) i k = pk1_30_18_16_0_pointTab i k := running_eq_table_fast 25 (pk1_30_18_16_0.cutWeight 2) pk1_30_18_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_18_16_0_pointLimit_eq : pk1_30_18_16_0.pointLimit = 545787794896 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_16_0.cutWeight 2) (fun _ => pk1_30_18_16_0.initialMass) pk1_30_18_16_0_pointTab pk1_30_18_16_0_pointRun]; decide +kernel
theorem pk1_30_18_16_0_valid : pk1_30_18_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_18_16_0 W85 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_18_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_18_16_0

section Prof_pk1_30_18_2_0
def pk1_30_18_2_0 : Profile := ⟨HS205, ML409, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk1_30_18_2_0_seedTab (i : ℕ) : Mass := ML246.getD i (fun _ => 0)
private theorem pk1_30_18_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_2_0.cutWeight 0) i k = pk1_30_18_2_0_seedTab i k := running_eq_table_fast 25 (pk1_30_18_2_0.cutWeight 0) pk1_30_18_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_18_2_0_seedLimit_eq : pk1_30_18_2_0.seedLimit = (57759077216530 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_2_0.cutWeight 0) pk1_30_18_2_0.history pk1_30_18_2_0_seedTab pk1_30_18_2_0_seedRun]; decide +kernel
private def pk1_30_18_2_0_pointTab (i : ℕ) : Mass := ML247.getD i (fun _ => 0)
private theorem pk1_30_18_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_18_2_0.cutWeight 2) i k = pk1_30_18_2_0_pointTab i k := running_eq_table_fast 25 (pk1_30_18_2_0.cutWeight 2) pk1_30_18_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_18_2_0_pointLimit_eq : pk1_30_18_2_0.pointLimit = 519663806096 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_18_2_0.cutWeight 2) (fun _ => pk1_30_18_2_0.initialMass) pk1_30_18_2_0_pointTab pk1_30_18_2_0_pointRun]; decide +kernel
theorem pk1_30_18_2_0_valid : pk1_30_18_2_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_18_2_0 W86 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_18_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_18_2_0

section Prof_pk1_30_22_16_0
def pk1_30_22_16_0 : Profile := ⟨HS206, ML410, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk1_30_22_16_0_seedTab (i : ℕ) : Mass := ML411.getD i (fun _ => 0)
private theorem pk1_30_22_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_22_16_0.cutWeight 0) i k = pk1_30_22_16_0_seedTab i k := running_eq_table_fast 25 (pk1_30_22_16_0.cutWeight 0) pk1_30_22_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_22_16_0_seedLimit_eq : pk1_30_22_16_0.seedLimit = (61874724829378 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_22_16_0.cutWeight 0) pk1_30_22_16_0.history pk1_30_22_16_0_seedTab pk1_30_22_16_0_seedRun]; decide +kernel
private def pk1_30_22_16_0_pointTab (i : ℕ) : Mass := ML412.getD i (fun _ => 0)
private theorem pk1_30_22_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_22_16_0.cutWeight 2) i k = pk1_30_22_16_0_pointTab i k := running_eq_table_fast 25 (pk1_30_22_16_0.cutWeight 2) pk1_30_22_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_22_16_0_pointLimit_eq : pk1_30_22_16_0.pointLimit = 545787794896 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_22_16_0.cutWeight 2) (fun _ => pk1_30_22_16_0.initialMass) pk1_30_22_16_0_pointTab pk1_30_22_16_0_pointRun]; decide +kernel
theorem pk1_30_22_16_0_valid : pk1_30_22_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_22_16_0 W140 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_22_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_22_16_0

section Prof_pk1_30_24_0_0
def pk1_30_24_0_0 : Profile := ⟨HS207, ML413, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk1_30_24_0_0_seedTab (i : ℕ) : Mass := ML255.getD i (fun _ => 0)
private theorem pk1_30_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_24_0_0.cutWeight 0) i k = pk1_30_24_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_24_0_0.cutWeight 0) pk1_30_24_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_24_0_0_seedLimit_eq : pk1_30_24_0_0.seedLimit = (65762693823002 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_24_0_0.cutWeight 0) pk1_30_24_0_0.history pk1_30_24_0_0_seedTab pk1_30_24_0_0_seedRun]; decide +kernel
private def pk1_30_24_0_0_pointTab (i : ℕ) : Mass := ML256.getD i (fun _ => 0)
private theorem pk1_30_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_24_0_0.cutWeight 2) i k = pk1_30_24_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_24_0_0.cutWeight 2) pk1_30_24_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_24_0_0_pointLimit_eq : pk1_30_24_0_0.pointLimit = 569640132496 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_24_0_0.cutWeight 2) (fun _ => pk1_30_24_0_0.initialMass) pk1_30_24_0_0_pointTab pk1_30_24_0_0_pointRun]; decide +kernel
theorem pk1_30_24_0_0_valid : pk1_30_24_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_24_0_0 W141 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_24_0_0

section Prof_pk1_30_26_0_0
def pk1_30_26_0_0 : Profile := ⟨HS208, ML414, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk1_30_26_0_0_seedTab (i : ℕ) : Mass := ML415.getD i (fun _ => 0)
private theorem pk1_30_26_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_0_0.cutWeight 0) i k = pk1_30_26_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_0_0.cutWeight 0) pk1_30_26_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_0_0_seedLimit_eq : pk1_30_26_0_0.seedLimit = (61138030484252 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_0_0.cutWeight 0) pk1_30_26_0_0.history pk1_30_26_0_0_seedTab pk1_30_26_0_0_seedRun]; decide +kernel
private def pk1_30_26_0_0_pointTab (i : ℕ) : Mass := ML416.getD i (fun _ => 0)
private theorem pk1_30_26_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_0_0.cutWeight 2) i k = pk1_30_26_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_0_0.cutWeight 2) pk1_30_26_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_0_0_pointLimit_eq : pk1_30_26_0_0.pointLimit = 545787794896 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_0_0.cutWeight 2) (fun _ => pk1_30_26_0_0.initialMass) pk1_30_26_0_0_pointTab pk1_30_26_0_0_pointRun]; decide +kernel
theorem pk1_30_26_0_0_valid : pk1_30_26_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_0_0 W142 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_0_0

section Prof_pk1_30_26_10_0
def pk1_30_26_10_0 : Profile := ⟨HS209, ML417, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk1_30_26_10_0_seedTab (i : ℕ) : Mass := ML418.getD i (fun _ => 0)
private theorem pk1_30_26_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_10_0.cutWeight 0) i k = pk1_30_26_10_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_10_0.cutWeight 0) pk1_30_26_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_10_0_seedLimit_eq : pk1_30_26_10_0.seedLimit = (55112749718681 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_10_0.cutWeight 0) pk1_30_26_10_0.history pk1_30_26_10_0_seedTab pk1_30_26_10_0_seedRun]; decide +kernel
private def pk1_30_26_10_0_pointTab (i : ℕ) : Mass := ML419.getD i (fun _ => 0)
private theorem pk1_30_26_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_10_0.cutWeight 2) i k = pk1_30_26_10_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_10_0.cutWeight 2) pk1_30_26_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_10_0_pointLimit_eq : pk1_30_26_10_0.pointLimit = 519663806096 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_10_0.cutWeight 2) (fun _ => pk1_30_26_10_0.initialMass) pk1_30_26_10_0_pointTab pk1_30_26_10_0_pointRun]; decide +kernel
theorem pk1_30_26_10_0_valid : pk1_30_26_10_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_10_0 W143 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_10_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_10_0

section Prof_pk1_30_26_16_0
def pk1_30_26_16_0 : Profile := ⟨HS210, ML420, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk1_30_26_16_0_seedTab (i : ℕ) : Mass := ML421.getD i (fun _ => 0)
private theorem pk1_30_26_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_16_0.cutWeight 0) i k = pk1_30_26_16_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_16_0.cutWeight 0) pk1_30_26_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_16_0_seedLimit_eq : pk1_30_26_16_0.seedLimit = (61138030484252 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_16_0.cutWeight 0) pk1_30_26_16_0.history pk1_30_26_16_0_seedTab pk1_30_26_16_0_seedRun]; decide +kernel
private def pk1_30_26_16_0_pointTab (i : ℕ) : Mass := ML422.getD i (fun _ => 0)
private theorem pk1_30_26_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_16_0.cutWeight 2) i k = pk1_30_26_16_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_16_0.cutWeight 2) pk1_30_26_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_16_0_pointLimit_eq : pk1_30_26_16_0.pointLimit = 545787794896 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_16_0.cutWeight 2) (fun _ => pk1_30_26_16_0.initialMass) pk1_30_26_16_0_pointTab pk1_30_26_16_0_pointRun]; decide +kernel
theorem pk1_30_26_16_0_valid : pk1_30_26_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_16_0 W144 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_16_0

section Prof_pk1_30_26_24_0
def pk1_30_26_24_0 : Profile := ⟨HS211, ML423, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk1_30_26_24_0_seedTab (i : ℕ) : Mass := ML262.getD i (fun _ => 0)
private theorem pk1_30_26_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_24_0.cutWeight 0) i k = pk1_30_26_24_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_24_0.cutWeight 0) pk1_30_26_24_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_24_0_seedLimit_eq : pk1_30_26_24_0.seedLimit = (59560859244731 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_24_0.cutWeight 0) pk1_30_26_24_0.history pk1_30_26_24_0_seedTab pk1_30_26_24_0_seedRun]; decide +kernel
private def pk1_30_26_24_0_pointTab (i : ℕ) : Mass := ML263.getD i (fun _ => 0)
private theorem pk1_30_26_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_24_0.cutWeight 2) i k = pk1_30_26_24_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_24_0.cutWeight 2) pk1_30_26_24_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_24_0_pointLimit_eq : pk1_30_26_24_0.pointLimit = 545787794896 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_24_0.cutWeight 2) (fun _ => pk1_30_26_24_0.initialMass) pk1_30_26_24_0_pointTab pk1_30_26_24_0_pointRun]; decide +kernel
theorem pk1_30_26_24_0_valid : pk1_30_26_24_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_24_0 W92 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_24_0

section Prof_pk1_30_26_26_0
def pk1_30_26_26_0 : Profile := ⟨HS212, ML424, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk1_30_26_26_0_seedTab (i : ℕ) : Mass := ML425.getD i (fun _ => 0)
private theorem pk1_30_26_26_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_26_0.cutWeight 0) i k = pk1_30_26_26_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_26_0.cutWeight 0) pk1_30_26_26_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_26_0_seedLimit_eq : pk1_30_26_26_0.seedLimit = (55112749718681 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_26_0.cutWeight 0) pk1_30_26_26_0.history pk1_30_26_26_0_seedTab pk1_30_26_26_0_seedRun]; decide +kernel
private def pk1_30_26_26_0_pointTab (i : ℕ) : Mass := ML426.getD i (fun _ => 0)
private theorem pk1_30_26_26_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_26_0.cutWeight 2) i k = pk1_30_26_26_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_26_0.cutWeight 2) pk1_30_26_26_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_26_0_pointLimit_eq : pk1_30_26_26_0.pointLimit = 519663806096 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_26_0.cutWeight 2) (fun _ => pk1_30_26_26_0.initialMass) pk1_30_26_26_0_pointTab pk1_30_26_26_0_pointRun]; decide +kernel
theorem pk1_30_26_26_0_valid : pk1_30_26_26_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_26_0 W145 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_26_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_26_0

section Prof_pk1_30_26_2_0
def pk1_30_26_2_0 : Profile := ⟨HS213, ML427, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk1_30_26_2_0_seedTab (i : ℕ) : Mass := ML265.getD i (fun _ => 0)
private theorem pk1_30_26_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_2_0.cutWeight 0) i k = pk1_30_26_2_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_2_0.cutWeight 0) pk1_30_26_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_2_0_seedLimit_eq : pk1_30_26_2_0.seedLimit = (56689920958202 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_2_0.cutWeight 0) pk1_30_26_2_0.history pk1_30_26_2_0_seedTab pk1_30_26_2_0_seedRun]; decide +kernel
private def pk1_30_26_2_0_pointTab (i : ℕ) : Mass := ML266.getD i (fun _ => 0)
private theorem pk1_30_26_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_2_0.cutWeight 2) i k = pk1_30_26_2_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_2_0.cutWeight 2) pk1_30_26_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_2_0_pointLimit_eq : pk1_30_26_2_0.pointLimit = 519663806096 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_2_0.cutWeight 2) (fun _ => pk1_30_26_2_0.initialMass) pk1_30_26_2_0_pointTab pk1_30_26_2_0_pointRun]; decide +kernel
theorem pk1_30_26_2_0_valid : pk1_30_26_2_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_2_0 W93 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_2_0

section Prof_pk1_30_26_8_0
def pk1_30_26_8_0 : Profile := ⟨HS214, ML428, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk1_30_26_8_0_seedTab (i : ℕ) : Mass := ML268.getD i (fun _ => 0)
private theorem pk1_30_26_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_8_0.cutWeight 0) i k = pk1_30_26_8_0_seedTab i k := running_eq_table_fast 25 (pk1_30_26_8_0.cutWeight 0) pk1_30_26_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_26_8_0_seedLimit_eq : pk1_30_26_8_0.seedLimit = (59560859244731 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_8_0.cutWeight 0) pk1_30_26_8_0.history pk1_30_26_8_0_seedTab pk1_30_26_8_0_seedRun]; decide +kernel
private def pk1_30_26_8_0_pointTab (i : ℕ) : Mass := ML269.getD i (fun _ => 0)
private theorem pk1_30_26_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_26_8_0.cutWeight 2) i k = pk1_30_26_8_0_pointTab i k := running_eq_table_fast 25 (pk1_30_26_8_0.cutWeight 2) pk1_30_26_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_26_8_0_pointLimit_eq : pk1_30_26_8_0.pointLimit = 545787794896 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_26_8_0.cutWeight 2) (fun _ => pk1_30_26_8_0.initialMass) pk1_30_26_8_0_pointTab pk1_30_26_8_0_pointRun]; decide +kernel
theorem pk1_30_26_8_0_valid : pk1_30_26_8_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_26_8_0 W94 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_26_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_26_8_0

section Prof_pk1_30_2_0_0
def pk1_30_2_0_0 : Profile := ⟨HS215, ML429, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk1_30_2_0_0_seedTab (i : ℕ) : Mass := ML297.getD i (fun _ => 0)
private theorem pk1_30_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_2_0_0.cutWeight 0) i k = pk1_30_2_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_2_0_0.cutWeight 0) pk1_30_2_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_2_0_0_seedLimit_eq : pk1_30_2_0_0.seedLimit = (62260290881052 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_2_0_0.cutWeight 0) pk1_30_2_0_0.history pk1_30_2_0_0_seedTab pk1_30_2_0_0_seedRun]; decide +kernel
private def pk1_30_2_0_0_pointTab (i : ℕ) : Mass := ML298.getD i (fun _ => 0)
private theorem pk1_30_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_2_0_0.cutWeight 2) i k = pk1_30_2_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_2_0_0.cutWeight 2) pk1_30_2_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_2_0_0_pointLimit_eq : pk1_30_2_0_0.pointLimit = 545787794896 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_2_0_0.cutWeight 2) (fun _ => pk1_30_2_0_0.initialMass) pk1_30_2_0_0_pointTab pk1_30_2_0_0_pointRun]; decide +kernel
theorem pk1_30_2_0_0_valid : pk1_30_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_2_0_0 W103 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_2_0_0

section Prof_pk1_30_2_2_0
def pk1_30_2_2_0 : Profile := ⟨HS216, ML430, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk1_30_2_2_0_seedTab (i : ℕ) : Mass := ML301.getD i (fun _ => 0)
private theorem pk1_30_2_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_2_2_0.cutWeight 0) i k = pk1_30_2_2_0_seedTab i k := running_eq_table_fast 25 (pk1_30_2_2_0.cutWeight 0) pk1_30_2_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_2_2_0_seedLimit_eq : pk1_30_2_2_0.seedLimit = (57812181355002 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_2_2_0.cutWeight 0) pk1_30_2_2_0.history pk1_30_2_2_0_seedTab pk1_30_2_2_0_seedRun]; decide +kernel
private def pk1_30_2_2_0_pointTab (i : ℕ) : Mass := ML302.getD i (fun _ => 0)
private theorem pk1_30_2_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_2_2_0.cutWeight 2) i k = pk1_30_2_2_0_pointTab i k := running_eq_table_fast 25 (pk1_30_2_2_0.cutWeight 2) pk1_30_2_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_2_2_0_pointLimit_eq : pk1_30_2_2_0.pointLimit = 519663806096 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_2_2_0.cutWeight 2) (fun _ => pk1_30_2_2_0.initialMass) pk1_30_2_2_0_pointTab pk1_30_2_2_0_pointRun]; decide +kernel
theorem pk1_30_2_2_0_valid : pk1_30_2_2_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_2_2_0 W104 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_2_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_2_2_0

section Prof_pk1_30_30_0_0
def pk1_30_30_0_0 : Profile := ⟨HS217, ML431, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk1_30_30_0_0_seedTab (i : ℕ) : Mass := ML271.getD i (fun _ => 0)
private theorem pk1_30_30_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_0_0.cutWeight 0) i k = pk1_30_30_0_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_0_0.cutWeight 0) pk1_30_30_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_0_0_seedLimit_eq : pk1_30_30_0_0.seedLimit = (60805568571050 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_0_0.cutWeight 0) pk1_30_30_0_0.history pk1_30_30_0_0_seedTab pk1_30_30_0_0_seedRun]; decide +kernel
private def pk1_30_30_0_0_pointTab (i : ℕ) : Mass := ML272.getD i (fun _ => 0)
private theorem pk1_30_30_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_0_0.cutWeight 2) i k = pk1_30_30_0_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_0_0.cutWeight 2) pk1_30_30_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_0_0_pointLimit_eq : pk1_30_30_0_0.pointLimit = 545787794896 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_0_0.cutWeight 2) (fun _ => pk1_30_30_0_0.initialMass) pk1_30_30_0_0_pointTab pk1_30_30_0_0_pointRun]; decide +kernel
theorem pk1_30_30_0_0_valid : pk1_30_30_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_0_0 W95 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_0_0

section Prof_pk1_30_30_10_0
def pk1_30_30_10_0 : Profile := ⟨HS218, ML432, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk1_30_30_10_0_seedTab (i : ℕ) : Mass := ML274.getD i (fun _ => 0)
private theorem pk1_30_30_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_10_0.cutWeight 0) i k = pk1_30_30_10_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_10_0.cutWeight 0) pk1_30_30_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_10_0_seedLimit_eq : pk1_30_30_10_0.seedLimit = (54713908044621 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_10_0.cutWeight 0) pk1_30_30_10_0.history pk1_30_30_10_0_seedTab pk1_30_30_10_0_seedRun]; decide +kernel
private def pk1_30_30_10_0_pointTab (i : ℕ) : Mass := ML275.getD i (fun _ => 0)
private theorem pk1_30_30_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_10_0.cutWeight 2) i k = pk1_30_30_10_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_10_0.cutWeight 2) pk1_30_30_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_10_0_pointLimit_eq : pk1_30_30_10_0.pointLimit = 519663806096 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_10_0.cutWeight 2) (fun _ => pk1_30_30_10_0.initialMass) pk1_30_30_10_0_pointTab pk1_30_30_10_0_pointRun]; decide +kernel
theorem pk1_30_30_10_0_valid : pk1_30_30_10_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_10_0 W96 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_10_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_10_0

section Prof_pk1_30_30_12_0
def pk1_30_30_12_0 : Profile := ⟨HS219, ML433, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk1_30_30_12_0_seedTab (i : ℕ) : Mass := ML434.getD i (fun _ => 0)
private theorem pk1_30_30_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_12_0.cutWeight 0) i k = pk1_30_30_12_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_12_0.cutWeight 0) pk1_30_30_12_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_12_0_seedLimit_eq : pk1_30_30_12_0.seedLimit = (58580369039761 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_12_0.cutWeight 0) pk1_30_30_12_0.history pk1_30_30_12_0_seedTab pk1_30_30_12_0_seedRun]; decide +kernel
private def pk1_30_30_12_0_pointTab (i : ℕ) : Mass := ML435.getD i (fun _ => 0)
private theorem pk1_30_30_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_12_0.cutWeight 2) i k = pk1_30_30_12_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_12_0.cutWeight 2) pk1_30_30_12_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_12_0_pointLimit_eq : pk1_30_30_12_0.pointLimit = 545787794896 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_12_0.cutWeight 2) (fun _ => pk1_30_30_12_0.initialMass) pk1_30_30_12_0_pointTab pk1_30_30_12_0_pointRun]; decide +kernel
theorem pk1_30_30_12_0_valid : pk1_30_30_12_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_12_0 W146 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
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

namespace pk1_18_2_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258630296743,0,0,418418387],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1103817139645,3899053712,0,22797390],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1669505019160,12372917159,13025866069,0],
![0,91193253442,0,446077494],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1068785731253,207107088951,0,1520945327],
![6701189126324,209083221175,81290402216,0],
![0,0,0,0],
![41617060137217,631452895927,20225281737,0],
![17337171977006,215163843487,24637257991,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448377269395,130573780049,26099667027,382478868]
  | some i => match i.val with
    | 1 => ![440467563418,121734484174,18738339375,406520032]
    | 3 => ![415724972652,121922108814,18738339375,432399505]
    | 4 => ![415724972652,121922108814,18738339375,432399505]
    | 5 => ![1106728727561,119821360557,18708331887,508037042]
    | 7 => ![1293550851461,119821360557,18708331887,487891237]
    | 9 => ![1126814137761,119821360557,18708331887,498837492]
    | 10 => ![1172989062321,119878544046,18708331887,487891237]
    | 12 => ![1010306069395,119821360557,20123631017,559181882]
    | 13 => ![1375532894561,119821360557,18708331887,487891237]
    | 15 => ![1108680326261,119821360557,18708331887,507143117]
    | 16 => ![1090948421601,119821360557,18708331887,515264751]
    | 17 => ![1197915231841,119821360557,18708331887,487891237]
    | 18 => ![1010306069395,119821360557,21744435465,559181882]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121600164590,18737263663,135946600,2863339,100334165,3946792,[67220893, 67220893, 67220893, 67220893, 67220893, 100095183, 100095183, 135353936, 100095183, 100095183, 169402842, 104761342, 192783669, 192783669, 192783669, 192783669, 104761342, 104761342, 104761342, 104761342, 70722064, 137165290, 133283254, 159667295, 175429710],[5985859, 5985859, 5985859, 5985859, 5985859, 3956894, 3956894, 2876354, 3956894, 3956894, 2247836, 3765832, 1960629, 1960629, 1960629, 1960629, 3765832, 3765832, 3765832, 3765832, 5677703, 2836578, 2921825, 2409959, 2170225]⟩,
⟨66736,121600164590,18737263663,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 133496387, 98721512, 98721512, 168195770, 104014871, 191409999, 191409999, 191409999, 191409999, 104014871, 104014871, 104014871, 104014871, 70336738, 137165290, 133283254, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 4014962, 4014962, 2917145, 4014962, 4014962, 2267937, 3791786, 1977219, 1977219, 1977219, 1977219, 3791786, 3791786, 3791786, 3791786, 5708377, 2836578, 2921825, 2411203, 2170225]⟩,
⟨66736,121600164590,18737263663,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 133496387, 98721512, 98721512, 168195770, 104014871, 191409999, 191409999, 191409999, 191409999, 104014871, 104014871, 104014871, 104014871, 70336739, 137165291, 133283254, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 4014962, 4014962, 2917145, 4014962, 4014962, 2267937, 3791786, 1977219, 1977219, 1977219, 1977219, 3791786, 3791786, 3791786, 3791786, 5708377, 2836577, 2921825, 2411203, 2170225]⟩,
⟨53888,119727726151,10810776181,0,61995776,0,61995776,[106416165, 106416165, 106416165, 106416165, 106416165, 122726252, 122726253, 136554239, 122726253, 122726252, 170456466, 114150348, 214417546, 170456466, 170456466, 214417546, 114150348, 114150348, 114150348, 114150348, 77070268, 137165290, 133283254, 160898585, 175429710],[3708295, 3708295, 3708295, 3708295, 3708295, 3192346, 3192345, 2849996, 3192345, 3192346, 2230291, 3439383, 1743508, 2230291, 2230291, 1743508, 3439383, 3439383, 3439383, 3439383, 5196447, 2836578, 2921825, 2389455, 2170225]⟩,
⟨49888,119727726151,8758675583,0,61995776,0,61995776,[124379841, 124379841, 124379841, 124379841, 124379841, 122726253, 122726253, 136554239, 122726253, 122726253, 198403381, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 79979728, 137165290, 133283254, 161462900, 175429710],[3146048, 3146048, 3146048, 3146048, 3146048, 3192345, 3192345, 2849996, 3192345, 3192345, 1892755, 3439383, 1743508, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 4995192, 2836578, 2921825, 2380057, 2170225]⟩,
⟨53272,119766639938,11923940638,0,61995776,0,61995776,[108347467, 108347467, 108347467, 108347467, 108347467, 123841372, 123841372, 136554239, 123841372, 123841372, 170456466, 114150348, 170456466, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 77383068, 137165290, 133283254, 160959255, 175429710],[3641145, 3641145, 3641145, 3641145, 3641145, 3161124, 3161124, 2849996, 3161124, 3161124, 2230291, 3439383, 2230291, 1743508, 1743508, 2230291, 3439383, 3439383, 3439383, 3439383, 5174810, 2836578, 2921825, 2388444, 2170225]⟩,
⟨58946,119856099389,14365038003,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 126404937, 126404937, 136554239, 126404937, 126404937, 192521746, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 78102169, 137165290, 133283254, 161098731, 175429710],[3486773, 3486773, 3486773, 3486773, 3486773, 3089348, 3089348, 2849996, 3089348, 3089348, 1963792, 3439383, 1743508, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 5125068, 2836578, 2921825, 2386122, 2170225]⟩,
⟨51784,119727726151,9171609506,0,61995776,0,61995776,[97144739, 97144739, 97144739, 97144739, 97144739, 117372997, 117372997, 146887212, 117372997, 117372997, 170456466, 114150348, 210061484, 210061484, 210061484, 210061484, 114150348, 114150348, 114150348, 114150348, 75568635, 137165290, 134952614, 160607330, 176269587],[4081615, 4081615, 4081615, 4081615, 4081615, 3342228, 3342228, 2623089, 3342228, 3342228, 2230291, 3439383, 1779379, 1779379, 1779379, 1779379, 3439383, 3439383, 3439383, 3439383, 5300319, 2836578, 2885167, 2394305, 2160081]⟩,
⟨46746,119727726151,6719338410,0,61995776,0,61995776,[132262741, 132262741, 132262741, 132262741, 132262741, 122726253, 122726253, 136554239, 122726253, 122726253, 170456466, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 81256470, 137165290, 133283254, 161710535, 175429710],[2944235, 2944235, 2944235, 2944235, 2944235, 3192345, 3192345, 2849996, 3192345, 3192345, 2230291, 3439383, 1743508, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 4915145, 2836578, 2921825, 2375933, 2170225]⟩,
⟨49416,119727726151,8604012346,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 122726253, 122726253, 136554239, 122726253, 122726253, 189384429, 114150348, 214417546, 214417546, 170456466, 214417546, 114150348, 114150348, 114150348, 114150348, 77100663, 137165290, 133283254, 160904480, 175429710],[3701770, 3701770, 3701770, 3701770, 3701770, 3192345, 3192345, 2849996, 3192345, 3192345, 2001684, 3439383, 1743508, 1743508, 2230291, 1743508, 3439383, 3439383, 3439383, 3439383, 5194344, 2836578, 2921825, 2389356, 2170225]⟩,
⟨48940,119727726151,9298290865,0,61995776,0,61995776,[104898824, 104898824, 104898824, 104898824, 104898824, 121850151, 121850151, 136554239, 121850151, 121850151, 188519365, 114150348, 214417546, 214417546, 170456466, 170456466, 114150348, 114150348, 114150348, 114150348, 76824514, 137165290, 133283254, 160850919, 175429710],[3761052, 3761052, 3761052, 3761052, 3761052, 3216875, 3216875, 2849996, 3216875, 3216875, 2012132, 3439383, 1743508, 1743508, 2230291, 2230291, 3439383, 3439383, 3439383, 3439383, 5213446, 2836578, 2921825, 2390248, 2170225]⟩,
⟨54848,119752020711,11337910177,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 136554239, 123422442, 123422442, 170456466, 114150349, 214417546, 170456466, 170456466, 170456466, 114150349, 114150349, 114150349, 114150349, 78490356, 137165290, 133283254, 161174023, 175429710],[3403513, 3403513, 3403513, 3403513, 3403513, 3172853, 3172853, 2849996, 3172853, 3172853, 2230291, 3439383, 1743508, 2230291, 2230291, 2230291, 3439383, 3439383, 3439383, 3439383, 5098216, 2836578, 2921825, 2384868, 2170225]⟩,
⟨50132,119727726151,8724993758,0,61995776,0,61995776,[97144739, 97144739, 97144739, 97144739, 97144739, 117372997, 117372997, 158717900, 117372997, 117372997, 184585201, 114150348, 210061484, 210061484, 170456466, 210061484, 114150348, 114150348, 114150348, 114150348, 75568635, 137165290, 136863940, 160607330, 176269587],[4081615, 4081615, 4081615, 4081615, 4081615, 3342228, 3342228, 2425769, 3342228, 3342228, 2059648, 3439383, 1779379, 1779379, 2230291, 1779379, 3439383, 3439383, 3439383, 3439383, 5300319, 2836578, 2843195, 2394305, 2160081]⟩,
⟨72374,130486617596,26098508590,0,61995776,0,61995776,[139266981, 139266981, 139266981, 139266981, 139266981, 141694079, 141694079, 190263359, 141694079, 141694079, 205956619, 127366765, 234382566, 234382566, 170456466, 234382566, 127366765, 127366765, 127366765, 127366765, 82390901, 146095083, 141960317, 161930568, 177364765],[2790425, 2790425, 2790425, 2790425, 2790425, 2737128, 2737128, 1991068, 2737128, 2737128, 1813182, 3062419, 1579099, 1579099, 2230291, 1579099, 3062419, 3062419, 3062419, 3062419, 4847676, 2640484, 2731281, 2372269, 2146854]⟩]
private theorem success : checkAll pk1_18_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_18_2_0_0 lg mn ≤ 125239420389174449 := by decide +kernel
theorem cert : Cert pk1_18_2_0_0 ![5000000000000,1490000000000,0,0] 125239420389174449 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_18_2_0_0 125239420389174449 ≤ 127781260482359961 := by decide +kernel
end pk1_18_2_0_0_v

namespace pk1_18_2_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54870994443,0,0,520726979],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1425895431312,3184155680,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1694279204196,103699245793,13621443821,0],
![0,0,0,426702144],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![925692556849,416190310126,0,1437604707],
![6701189126324,0,81290402216,0],
![41617060137217,0,0,83340621],
![0,846616739413,19932757799,0],
![17337171977006,0,24929781930,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942321967096,121096394571,21211537165,462653064]
  | some i => match i.val with
    | 1 => ![440467563419,124239956609,18142761623,406520032]
    | 3 => ![415724972653,124239956609,18142761623,431777519]
    | 4 => ![415724972653,124239956609,18142761623,431777519]
    | 5 => ![757044136342,120403183397,18112754134,581903058]
    | 7 => ![990685427562,120403183397,18112754134,530063976]
    | 9 => ![742028910042,120403183397,18112754134,594729820]
    | 10 => ![828644137842,120453842344,18112754134,530063976]
    | 12 => ![663453567096,120403183397,18589731089,668068934]
    | 13 => ![1054245968022,120403183397,18112754134,530063976]
    | 15 => ![853301486642,120403183397,18112754134,530063976]
    | 16 => ![663453143282,120403183397,18112754134,668068934]
    | 17 => ![835221637922,120403183397,18112754134,530063976]
    | 18 => ![663453567096,120403183397,18546683734,668068934]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124239176606,18141685911,135946600,2863339,100334165,3946792,[61152837, 61152837, 61152837, 61152837, 61152837, 106664081, 106664081, 132206956, 106664081, 106664081, 176383678, 109078400, 200727994, 200727994, 200727994, 200727994, 109078400, 109078400, 109078400, 109078400, 70722064, 137165290, 133283254, 159667295, 175429710],[6596718, 6596718, 6596718, 6596718, 6596718, 3699675, 3699675, 2945460, 3699675, 3699675, 2158703, 3615731, 1864679, 1864679, 1864679, 1864679, 3615731, 3615731, 3615731, 3615731, 5677703, 2836578, 2921825, 2409959, 2170225]⟩,
⟨66736,124239176606,18141685911,128310011,3036009,94698049,4185042,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 175176606, 108331928, 199354323, 170456466, 199354323, 199354323, 108331928, 108331928, 108331928, 108331928, 70336738, 137165290, 133283254, 159592557, 175429710],[6952583, 6952583, 6952583, 6952583, 6952583, 3747436, 3747436, 2945460, 3747436, 3747436, 2173282, 3641685, 1881270, 2230291, 1881270, 1881270, 3641685, 3641685, 3641685, 3641685, 5708377, 2836578, 2921825, 2411203, 2170225]⟩,
⟨66736,124239176606,18141685911,128310011,3036009,94698049,4185042,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 175176606, 108331928, 199354323, 199354323, 199354323, 199354323, 108331928, 108331928, 108331928, 108331928, 70336738, 137165291, 133283254, 159592557, 175429710],[6952583, 6952583, 6952583, 6952583, 6952583, 3747436, 3747436, 2945460, 3747436, 3747436, 2173282, 3641685, 1881270, 1881270, 1881270, 1881270, 3641685, 3641685, 3641685, 3641685, 5708377, 2836577, 2921825, 2411203, 2170225]⟩,
⟨53888,120309548990,10681707891,0,61995776,0,61995776,[93462160, 93462160, 93462160, 93462160, 93462160, 118912827, 118912828, 132206956, 118912828, 118912828, 170456466, 114150348, 214417546, 170456466, 170456466, 214417546, 114150348, 114150348, 114150348, 114150348, 74797713, 137165290, 133283254, 160457803, 175429710],[4247463, 4247463, 4247463, 4247463, 4247463, 3299115, 3299115, 2945460, 3299115, 3299115, 2230291, 3439383, 1743508, 2230291, 2230291, 1743508, 3439383, 3439383, 3439383, 3439383, 5353645, 2836578, 2921825, 2396795, 2170225]⟩,
⟨49888,120309548990,8632624748,0,61995776,0,61995776,[122306794, 122306794, 122306794, 122306794, 122306794, 118912827, 118912827, 132206956, 118912827, 118912827, 200549306, 114150348, 214417546, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 78436309, 137165290, 133283254, 161163540, 175429710],[3204090, 3204090, 3204090, 3204090, 3204090, 3299115, 3299115, 2945460, 3299115, 3299115, 1866837, 3439383, 1743508, 1743508, 1743508, 2230291, 3439383, 3439383, 3439383, 3439383, 5101954, 2836578, 2921825, 2385042, 2170225]⟩,
⟨53272,120360049253,11798842295,0,61995776,0,61995776,[91608441, 91608441, 91608441, 91608441, 91608441, 120359971, 120359971, 132206956, 120359971, 120359971, 188418529, 114150348, 214417546, 214417546, 170456466, 170456466, 114150348, 114150348, 114150348, 114150348, 74563876, 137165290, 133283254, 160412448, 175429710],[4341089, 4341089, 4341089, 4341089, 4341089, 3258598, 3258598, 2945460, 3258598, 3258598, 2013350, 3439383, 1743508, 1743508, 2230291, 2230291, 3439383, 3439383, 3439383, 3439383, 5371883, 2836578, 2921825, 2397550, 2170225]⟩,
⟨58946,120430567825,14237903172,0,61995776,0,61995776,[102301664, 102301664, 102301664, 102301664, 102301664, 122380763, 122380763, 132206956, 122380763, 122380763, 192644069, 114150348, 214417546, 170456466, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 75912769, 137165290, 133283254, 160674078, 175429710],[3863622, 3863622, 3863622, 3863622, 3863622, 3202019, 3202019, 2945460, 3202019, 3202019, 1962315, 3439383, 1743508, 2230291, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 5276514, 2836578, 2921825, 2393193, 2170225]⟩,
⟨51784,120309548990,9041792436,0,61995776,0,61995776,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 135690864, 115997570, 115997570, 184585201, 114150348, 210061484, 170456466, 210061484, 210061484, 114150348, 114150348, 114150348, 114150348, 73340186, 137165290, 133846102, 160175102, 175911854],[4876411, 4876411, 4876411, 4876411, 4876411, 3380738, 3380738, 2868955, 3380738, 3380738, 2059648, 3439383, 1779379, 2230291, 1779379, 1779379, 3439383, 3439383, 3439383, 3439383, 5469293, 2836578, 2909465, 2401503, 2164402]⟩,
⟨46746,120309548990,6593903086,0,61995776,0,61995776,[130153744, 130153744, 130153744, 130153744, 130153744, 118912827, 118912827, 132206956, 118912827, 118912827, 203650111, 114150348, 214417546, 170456466, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 79426159, 137165290, 133283254, 161355531, 175429710],[2990548, 2990548, 2990548, 2990548, 2990548, 3299115, 3299115, 2945460, 3299115, 3299115, 1832176, 3439383, 1743508, 2230291, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 5033484, 2836578, 2921825, 2381845, 2170225]⟩,
⟨49416,120309548990,8478688230,0,61995776,0,61995776,[105345816, 105345816, 105345816, 105345816, 105345816, 118912827, 118912827, 132206956, 118912827, 118912827, 193846997, 114150348, 214417546, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 76296772, 137165290, 133283254, 160748558, 175429710],[3745510, 3745510, 3745510, 3745510, 3745510, 3299115, 3299115, 2945460, 3299115, 3299115, 1947786, 3439383, 1743508, 1743508, 1743508, 2230291, 3439383, 3439383, 3439383, 3439383, 5249952, 2836578, 2921825, 2391953, 2170225]⟩,
⟨48940,120309548990,9177265304,0,61995776,0,61995776,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 132206956, 115997570, 115997570, 184585201, 114150348, 210061484, 210061484, 170456466, 210061484, 114150348, 114150348, 114150348, 114150348, 73340186, 137165290, 133283254, 160175102, 175429710],[4876411, 4876411, 4876411, 4876411, 4876411, 3380738, 3380738, 2945460, 3380738, 3380738, 2059648, 3439383, 1779379, 1779379, 2230291, 1779379, 3439383, 3439383, 3439383, 3439383, 5469293, 2836578, 2921825, 2401503, 2170225]⟩,
⟨54848,120326489148,11209931116,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 119398267, 119398268, 132206956, 119398268, 119398268, 192964961, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 76015205, 137165290, 133283254, 160693946, 175429710],[3829294, 3829294, 3829294, 3829294, 3829294, 3285524, 3285524, 2945460, 3285524, 3285524, 1958439, 3439383, 1743508, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 5269428, 2836578, 2921825, 2392862, 2170225]⟩,
⟨50132,120309548990,8598093304,0,61995776,0,61995776,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 135374322, 115997570, 115997570, 184585201, 114150348, 170456466, 170456466, 210061484, 210061484, 114150348, 114150348, 114150348, 114150348, 73340186, 137165290, 133794963, 160175102, 175911854],[4876411, 4876411, 4876411, 4876411, 4876411, 3380738, 3380738, 2875906, 3380738, 3380738, 2059648, 3439383, 2230291, 2230291, 1779379, 1779379, 3439383, 3439383, 3439383, 3439383, 5469293, 2836578, 2910588, 2401503, 2164402]⟩,
⟨63174,121003201781,21210429328,0,61995776,0,61995776,[116335981, 116335981, 116335981, 116335981, 116335981, 131479951, 131479951, 154614204, 131479951, 131479951, 170456466, 122563691, 225543865, 225543865, 225543865, 225543865, 122563691, 122563691, 122563691, 122563691, 77683123, 137741017, 136903293, 161017453, 176609025],[3371263, 3371263, 3371263, 3371263, 3371263, 2961425, 2961425, 2494106, 2961425, 2961425, 2230291, 3196897, 1651884, 1651884, 1651884, 1651884, 3196897, 3196897, 3196897, 3196897, 5154054, 2823935, 2842331, 2387475, 2155982]⟩]
private theorem success : checkAll pk1_18_2_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_18_2_2_0 lg mn ≤ 117273282745716611 := by decide +kernel
theorem cert : Cert pk1_18_2_2_0 ![5000000000000,1490000000000,0,0] 117273282745716611 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_18_2_2_0 117273282745716611 ≤ 119707282968840023 := by decide +kernel
end pk1_18_2_2_0_v

namespace pk1_22_18_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258630296743,0,0,418418387],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,45524540],
![543811349731,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2043957035789,115479329066,13535306761,466905666],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1254339504538,192320964903,79025180268,452546102],
![4974723732660,187743605792,0,964764764],
![41607336782235,0,0,140311248],
![0,678998321329,19192604627,0],
![16790647291951,203157764052,23817934611,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448377216267,127970043775,26595725566,382678890]
  | some i => match i.val with
    | 1 => ![440467429084,128372963888,17210015895,406520032]
    | 3 => ![415725206353,128520055043,17210015895,432399505]
    | 4 => ![415725206353,128520055043,17210015895,432399505]
    | 5 => ![1118581203347,112384120573,17180008933,502608280]
    | 7 => ![1263110743307,112384120573,17180008933,479776440]
    | 9 => ![1135073950427,112384120573,17180008933,495054374]
    | 10 => ![1172988927987,112533903152,17180008933,479776440]
    | 12 => ![1074378072147,112631122750,18173334991,523503109]
    | 13 => ![1377360211427,112384120573,17180008933,479776440]
    | 15 => ![1108680191927,112384120573,17180008933,507143117]
    | 16 => ![1163461352247,112453430714,17180008933,482052389]
    | 17 => ![1197915428567,112384120573,17180008933,479776440]
    | 18 => ![1074378072147,112631122750,18080059333,523503109]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128372183885,17208940183,135946600,2863339,100334165,3946792,[67220893, 67220893, 67220893, 67220893, 67220893, 84037095, 84037095, 93311459, 84037095, 84037095, 160350555, 99163268, 207533203, 207533203, 207533203, 207533203, 99163268, 99163268, 99163268, 99163268, 70722064, 133179727, 129410489, 154422962, 169722927],[5985859, 5985859, 5985859, 5985859, 5985859, 4749771, 4749771, 4255074, 4749771, 4749771, 2398581, 3996288, 1800199, 1800199, 1800199, 1800199, 3996288, 3996288, 3996288, 3996288, 5677703, 2924099, 3006869, 2497291, 2242506]⟩,
⟨66736,128372183885,17208940183,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 159143484, 98416796, 207533203, 207533203, 207533203, 207533203, 98416796, 98416796, 98416796, 98416796, 70336738, 133179726, 129410489, 154348225, 169722927],[6210345, 6210345, 6210345, 6210345, 6210345, 4849266, 4849266, 4348893, 4849266, 4849266, 2418682, 4027843, 1800199, 1800199, 1800199, 1800199, 4027843, 4027843, 4027843, 4027843, 5708377, 2924099, 3006869, 2498535, 2242506]⟩,
⟨66736,128372183885,17208940183,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 159143484, 98416796, 207533203, 207533203, 207533203, 207533203, 98416796, 98416796, 98416796, 98416796, 70336738, 133179726, 129410489, 154348225, 169722927],[6210345, 6210345, 6210345, 6210345, 6210345, 4849266, 4849266, 4348893, 4849266, 4849266, 2418682, 4027843, 1800199, 1800199, 1800199, 1800199, 4027843, 4027843, 4027843, 4027843, 5708377, 2924099, 3006869, 2498535, 2242506]⟩,
⟨53888,112331280479,12451561890,0,61995776,0,61995776,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 124804219, 112399742, 112399742, 180815164, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 77254855, 133179726, 129410489, 155690054, 169722927],[3668669, 3668669, 3668669, 3668669, 3668669, 3500250, 3500250, 3134166, 3500250, 3500250, 2105181, 3566814, 1800199, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 5183679, 2924099, 3006869, 2476190, 2242506]⟩,
⟨49888,112300014861,10367875402,0,61995776,0,61995776,[121452922, 121452922, 121452922, 121452922, 121452922, 111147637, 111147637, 125398593, 111147637, 111147637, 170456466, 110485302, 207533203, 207533203, 202924354, 207533203, 110485302, 110485302, 110485302, 110485302, 79505673, 133179726, 129410489, 156126620, 169722927],[3227997, 3227997, 3227997, 3227997, 3227997, 3543785, 3543785, 3117524, 3543785, 3543785, 2230291, 3566814, 1800199, 1800199, 1838152, 1800199, 3566814, 3566814, 3566814, 3566814, 5027984, 2924099, 3006869, 2468920, 2242506]⟩,
⟨53272,112359125512,13485540288,0,61995776,0,61995776,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 125398593, 113514862, 113514862, 181619761, 110485302, 202924354, 202924354, 202924354, 207533203, 110485302, 110485302, 110485302, 110485302, 77511702, 133179726, 129410489, 155739872, 169722927],[3613531, 3613531, 3613531, 3613531, 3613531, 3461479, 3461479, 3117524, 3461479, 3461479, 2095463, 3566814, 1838152, 1838152, 1838152, 1800199, 3566814, 3566814, 3566814, 3566814, 5165912, 2924099, 3006869, 2475361, 2242506]⟩,
⟨58946,112513742644,15989965019,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 125398593, 116078427, 116078427, 183469460, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 78102169, 133179726, 129410489, 155854398, 169722927],[3486773, 3486773, 3486773, 3486773, 3486773, 3378474, 3378474, 3117524, 3378474, 3378474, 2073123, 3566814, 1800199, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 5125068, 2924099, 3006869, 2473454, 2242506]⟩,
⟨51784,112300014861,10828890124,0,61995776,0,61995776,[103305523, 103305523, 103305523, 103305523, 103305523, 109411007, 109411007, 121485645, 109411007, 109411007, 178658690, 110485302, 214247110, 214247110, 214247110, 214247110, 110485302, 110485302, 110485302, 110485302, 76566457, 133179726, 130582256, 155556534, 170722983],[3821186, 3821186, 3821186, 3821186, 3821186, 3604166, 3604166, 3227081, 3604166, 3604166, 2131226, 3566814, 1744911, 1744911, 1744911, 1744911, 3566814, 3566814, 3566814, 3566814, 5231297, 2924099, 2981138, 2478414, 2227072]⟩,
⟨46746,112300014861,8320680451,0,61995776,0,61995776,[125398593, 125398593, 125398593, 125398593, 125398593, 111147637, 111147637, 125398593, 111147637, 111147637, 170456466, 110485302, 207533203, 207533203, 202924354, 207533203, 110485302, 110485302, 110485302, 110485302, 81284928, 133179726, 129410489, 156471722, 169722927],[3117524, 3117524, 3117524, 3117524, 3117524, 3543785, 3543785, 3117524, 3543785, 3543785, 2230291, 3566814, 1800199, 1800199, 1838152, 1800199, 3566814, 3566814, 3566814, 3566814, 4913452, 2924099, 3006869, 2463174, 2242506]⟩,
⟨49416,112300014861,10203934676,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 111147637, 111147637, 124060902, 111147637, 111147637, 180332142, 110485302, 202924354, 202924354, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 77100663, 133179726, 129410489, 155660147, 169722927],[3701770, 3701770, 3701770, 3701770, 3701770, 3543785, 3543785, 3154977, 3543785, 3543785, 2111015, 3566814, 1838152, 1838152, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 5194344, 2924099, 3006869, 2476688, 2242506]⟩,
⟨48940,112433171694,10815638555,0,61995776,0,61995776,[111871235, 111871235, 111871235, 111871235, 111871235, 115434225, 115434225, 125398593, 115434225, 115434225, 183004646, 110485302, 207533203, 202924354, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 77953790, 133179726, 129410489, 155825619, 169722927],[3518626, 3518626, 3518626, 3518626, 3518626, 3396510, 3396510, 3117524, 3396510, 3396510, 2078737, 3566814, 1800199, 1838152, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 5135332, 2924099, 3006869, 2473933, 2242506]⟩,
⟨54848,112348664622,12987216736,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095932, 125398593, 113095932, 113095932, 184685493, 110485303, 207533203, 207533203, 207533203, 202924354, 110485303, 110485303, 110485303, 110485303, 78490356, 133179726, 129410489, 155929691, 169722927],[3403513, 3403513, 3403513, 3403513, 3403513, 3476044, 3476044, 3117524, 3476044, 3476044, 2058436, 3566814, 1800199, 1800199, 1800199, 1838152, 3566814, 3566814, 3566814, 3566814, 5098216, 2924099, 3006869, 2472200, 2242506]⟩,
⟨50132,112300014861,10345040060,0,61995776,0,61995776,[103305523, 103305523, 103305523, 103305523, 103305523, 109411007, 109411007, 121485645, 109411007, 109411007, 178658690, 110485302, 202924354, 213614629, 213614629, 213614629, 110485302, 110485302, 110485302, 110485302, 76566457, 133179726, 130471870, 155556534, 170722983],[3821186, 3821186, 3821186, 3821186, 3821186, 3604166, 3604166, 3227081, 3604166, 3604166, 2131226, 3566814, 1838152, 1750120, 1750120, 1750120, 3566814, 3566814, 3566814, 3566814, 5231297, 2924099, 2983562, 2478414, 2227072]⟩,
⟨72374,127892800469,26594567129,0,61995776,0,61995776,[139266981, 139266981, 139266981, 139266981, 139266981, 134698307, 134698307, 149563661, 134698307, 134698307, 196904332, 121768690, 250671240, 250671240, 202924354, 250671240, 121768690, 121768690, 121768690, 121768690, 82390901, 144040752, 140474795, 156686236, 171657981],[2790425, 2790425, 2790425, 2790425, 2790425, 2890751, 2890751, 2578211, 2890751, 2890751, 1910860, 3219156, 1444965, 1444965, 1838152, 1444965, 3219156, 3219156, 3219156, 3219156, 4847676, 2685596, 2763902, 2459601, 2215779]⟩]
private theorem success : checkAll pk1_22_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_22_18_0_0 lg mn ≤ 121112074006460472 := by decide +kernel
theorem cert : Cert pk1_22_18_0_0 ![5000000000000,1490000000000,0,0] 121112074006460472 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_22_18_0_0 121112074006460472 ≤ 123653914099645984 := by decide +kernel
end pk1_22_18_0_0_v

namespace pk1_22_22_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258630296743,0,0,418418387],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![10538504121,16470778393,0,555893015],
![0,0,0,0],
![0,0,0,0],
![2392070230832,25135011552,4694819597,0],
![0,99285917714,1605281001,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1439499155105,184097704838,82897964908,1302861257],
![4974723732660,191902782672,0,0],
![41607336782235,0,0,104769380],
![0,679550777702,19182598235,0],
![16790647291951,202605307679,23827941003,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448377216267,106753587932,30640323909,382513935]
  | some i => match i.val with
    | 1 => ![440467429084,113474034616,20572437418,406520032]
    | 3 => ![415725206353,113750791807,20572437418,432399505]
    | 4 => ![415725206353,113750792297,20572437418,432399505]
    | 5 => ![1071753428467,91035825165,20542430456,586305108]
    | 7 => ![1243555360167,91035825165,20542430456,586305108]
    | 9 => ![1001533947167,91283275809,20542430456,586305108]
    | 10 => ![1172988927987,91528248050,20638520079,584779556]
    | 12 => ![985723903096,91639330395,21884912034,572870511]
    | 13 => ![1373340149847,91035825165,20542430456,586305108]
    | 15 => ![1108680191927,91035825165,20542430456,586305108]
    | 16 => ![1003927510967,92240189518,20542430456,586305108]
    | 17 => ![1197915428567,91836754490,20542430456,586305108]
    | 18 => ![1197803103096,93909162145,23811164386,514518516]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,113473254613,20571361706,135946600,2863339,100334165,3946792,[67220893, 67220893, 67220893, 67220893, 67220893, 74737790, 74737790, 53275960, 75864421, 75864421, 151317496, 93577084, 181365739, 181365739, 181365739, 181365739, 93577084, 93577084, 93577084, 93577084, 70722064, 133179726, 129410489, 154422962, 169722927],[5985859, 5985859, 5985859, 5985859, 5985859, 5358039, 5358039, 7602072, 5279858, 5279858, 2549005, 4241659, 2098531, 2098531, 2098531, 2098531, 4241659, 4241659, 4241659, 4241659, 5677703, 2924099, 3006869, 2497291, 2242506]⟩,
⟨66736,113473254613,20571361706,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 72092659, 72092659, 51418411, 73219290, 73219290, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 133179726, 129410489, 154348225, 169722927],[6210345, 6210345, 6210345, 6210345, 6210345, 5568600, 5568600, 7884876, 5478916, 5478916, 2569106, 4279361, 2098531, 2098531, 2098531, 2098531, 4279361, 4279361, 4279361, 4279361, 5708377, 2924099, 3006869, 2498535, 2242506]⟩,
⟨66736,113473254613,20571361706,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 72092659, 72092659, 51418412, 73219290, 73219290, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 133179726, 129410489, 154348225, 169722927],[6210345, 6210345, 6210345, 6210345, 6210345, 5568600, 5568600, 7884876, 5478916, 5478916, 2569106, 4279361, 2098531, 2098531, 2098531, 2098531, 4279361, 4279361, 4279361, 4279361, 5708377, 2924099, 3006869, 2498535, 2242506]⟩,
⟨53888,90951719454,17194282887,0,61995776,0,61995776,[103053160, 103053160, 103053160, 103053160, 103053160, 100112987, 100112987, 81253106, 115703589, 115703589, 169497590, 96554423, 181365739, 181365739, 181365739, 181365739, 96554423, 96554423, 96554423, 96554423, 76525584, 133179726, 129410489, 155548606, 169722927],[3831854, 3831854, 3831854, 3831854, 3831854, 3956141, 3956141, 4915345, 3388969, 3388969, 2246259, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 5234124, 2924099, 3006869, 2478546, 2242506]⟩,
⟨49888,90951719454,14992943849,0,61995776,0,61995776,[108416157, 108416157, 108416157, 108416157, 108416157, 100112987, 100112987, 94151142, 134070260, 134070260, 177878985, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 79201125, 133179726, 129410489, 156067551, 169722927],[3638757, 3638757, 3638757, 3638757, 3638757, 3956141, 3956141, 4212665, 2904543, 2904543, 2140643, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 5049050, 2924099, 3006869, 2469904, 2242506]⟩,
⟨53272,90951719454,17998497793,0,61995776,0,61995776,[96301306, 96301306, 96301306, 96301306, 96301306, 100112987, 100112987, 75981388, 108196717, 108196717, 166071925, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 75432030, 133179726, 129410489, 155336501, 169722927],[4117269, 4117269, 4117269, 4117269, 4117269, 3956141, 3956141, 5271767, 3646386, 3646386, 2303305, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 5309768, 2924099, 3006869, 2482078, 2242506]⟩,
⟨58946,91513619847,20637473723,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 103994052, 103994052, 88853386, 126526309, 126526309, 174436400, 96804322, 181835146, 181835146, 181835146, 181835146, 96804322, 96804322, 96804322, 96804322, 78102169, 133264037, 129492414, 155854398, 169800118],[3486773, 3486773, 3486773, 3486773, 3486773, 3792510, 3792510, 4480238, 3085950, 3085950, 2182222, 4096006, 2092862, 2092862, 2092862, 2092862, 4096006, 4096006, 4096006, 4096006, 5125068, 2922247, 3005070, 2473454, 2241221]⟩,
⟨51784,91501391156,15469506137,0,61995776,0,61995776,[94781093, 94781093, 94781093, 94781093, 94781093, 103936882, 103936882, 74794435, 106506508, 106506508, 165300620, 101384689, 190438808, 190438808, 190438808, 190438808, 101384689, 101384689, 101384689, 101384689, 75185811, 133562596, 130993996, 155288745, 170501348],[4181532, 4181532, 4181532, 4181532, 4181532, 3794498, 3794498, 5353872, 3705154, 3705154, 2316149, 3902384, 1988949, 1988949, 1988949, 1988949, 3902384, 3902384, 3902384, 3902384, 5326799, 2915691, 2972096, 2482873, 2229749]⟩,
⟨46746,90951719454,12923164526,0,61995776,0,61995776,[108416157, 108416157, 108416157, 108416157, 108416157, 100112987, 100112987, 103894750, 138797492, 138797492, 184210572, 96554423, 181365739, 181365739, 181365739, 181365739, 96554423, 96554423, 96554423, 96554423, 81222318, 133179726, 129410489, 156459579, 169722927],[3638757, 3638757, 3638757, 3638757, 3638757, 3956141, 3956141, 3796279, 2800735, 2800735, 2064172, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 4917176, 2924099, 3006869, 2463376, 2242506]⟩,
⟨49416,90951719454,14802338300,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 100112987, 100112987, 84025403, 119651311, 119651311, 171299083, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 77100663, 133179726, 129410489, 155660147, 169722927],[3701770, 3701770, 3701770, 3701770, 3701770, 3956141, 3956141, 4750466, 3278439, 3278439, 2220114, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 5194344, 2924099, 3006869, 2476688, 2242506]⟩,
⟨48940,92226310603,15018888278,0,61995776,0,61995776,[96531430, 96531430, 96531430, 96531430, 96531430, 107325943, 107325943, 76161064, 108452574, 108452574, 166188682, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 75469302, 133179726, 129410489, 155343731, 169722927],[4107541, 4107541, 4107541, 4107541, 4107541, 3676663, 3676663, 5259339, 3637490, 3637490, 2301361, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 5307190, 2924099, 3006869, 2481958, 2242506]⟩,
⟨54848,91822474499,17560005021,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 105437974, 105437974, 90724727, 129191079, 129191079, 175652434, 96554423, 181365739, 181365739, 181365739, 181365739, 96554423, 96554423, 96554423, 96554423, 78490356, 133179726, 129410489, 155929691, 169722927],[3403513, 3403513, 3403513, 3403513, 3403513, 3742306, 3742306, 4385722, 3011687, 3011687, 2167535, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 5098216, 2924099, 3006869, 2472200, 2242506]⟩,
⟨50132,93826351031,14374301511,0,61995776,0,61995776,[115173299, 115173299, 115173299, 115173299, 115173299, 114806271, 114806271, 90716277, 129179048, 129179048, 175646944, 108313655, 203454027, 203454027, 203454027, 203454027, 108313655, 108313655, 108313655, 108313655, 78488604, 135182027, 133265520, 155929351, 171031546],[3403816, 3403816, 3403816, 3403816, 3403816, 3416577, 3416577, 4386149, 3011952, 3011952, 2167601, 3642321, 1833790, 1833790, 1833790, 1833790, 3642321, 3642321, 3642321, 3642321, 5098337, 2880129, 2922215, 2472205, 2223345]⟩,
⟨72374,106744190678,30639165472,0,61995776,0,61995776,[139266981, 139266981, 139266981, 139266981, 139266981, 154840347, 154840347, 109528162, 155966978, 155966978, 187871273, 116182506, 202924354, 249370525, 249370525, 249370525, 116182506, 116182506, 116182506, 116182506, 82390901, 144040752, 141279249, 156686236, 171657981],[2790425, 2790425, 2790425, 2790425, 2790425, 2490340, 2490340, 3600093, 2471579, 2471579, 2019959, 3375560, 1838152, 1455676, 1455676, 1455676, 3375560, 3375560, 3375560, 3375560, 4847676, 2685596, 2746237, 2459601, 2215779]⟩]
private theorem success : checkAll pk1_22_22_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_22_22_4_0 lg mn ≤ 117981538092724900 := by decide +kernel
theorem cert : Cert pk1_22_22_4_0 ![5000000000000,1490000000000,0,0] 117981538092724900 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_22_22_4_0 117981538092724900 ≤ 120523378185910412 := by decide +kernel
end pk1_22_22_4_0_v

namespace pk1_26_10_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258630296743,0,0,418418387],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,22797390],
![1103817139645,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![207213029612,5840953268,9962950365,478077804],
![0,58430538971,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2150577186096,438896952133,70635432134,1770085526],
![5632854796917,0,0,0],
![43065895001329,0,0,0],
![0,863180481207,34323704241,0],
![17337171977006,0,25136667871,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448377269395,130481457610,26119710857,382491648]
  | some i => match i.val with
    | 1 => ![440467563418,125499998305,17858392777,406520032]
    | 3 => ![415724972652,125533070766,17858392777,432399505]
    | 4 => ![415724972652,125533070766,17858392777,432399505]
    | 5 => ![1106728727561,123759429008,18328924789,580202296]
    | 7 => ![1284456302201,123759429008,18328924789,580202296]
    | 9 => ![1126814137761,123773993576,18328924789,580202296]
    | 10 => ![1172989062321,123863339372,18708332389,569579400]
    | 12 => ![1008439669395,123759429008,20146198931,579485506]
    | 13 => ![1375986777821,123759429008,18328924789,580202296]
    | 15 => ![1108680326261,123759429008,18328924789,580202296]
    | 16 => ![1108949809101,124190833752,18328924789,580202296]
    | 17 => ![1197915231841,123759429008,18328924789,580202296]
    | 18 => ![975823269395,123776842338,20131580259,579364037]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125499218302,17857317065,135946600,2863339,100334165,3946792,[67220893, 67220893, 67220893, 67220893, 67220893, 100095183, 100095183, 130131271, 100095183, 100095183, 98064565, 89785933, 111599348, 111599348, 111599348, 111599348, 89785933, 89785933, 89785933, 89785933, 64796372, 119449474, 116068829, 159667295, 175429710],[5985859, 5985859, 5985859, 5985859, 5985859, 3956894, 3956894, 2991041, 3956894, 3956894, 4042733, 4433138, 3528080, 3528080, 3528080, 3528080, 4433138, 4433138, 4433138, 4433138, 6215008, 3284090, 3378743, 2409959, 2170225]⟩,
⟨66736,125499218302,17857317065,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 130131271, 98721512, 98721512, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 119449474, 116068829, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 4014962, 4014962, 2991041, 4014962, 4014962, 4093758, 4488957, 3575841, 3575841, 3575841, 3575841, 4488957, 4488957, 4488957, 4488957, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨66736,125499218302,17857317065,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 130131271, 98721512, 98721512, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 119449475, 116068829, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 4014962, 4014962, 2991041, 4014962, 4014962, 4093758, 4488957, 3575841, 3575841, 3575841, 3575841, 4488957, 4488957, 4488957, 4488957, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨53888,123651074423,9940442772,0,61995776,0,61995776,[106416165, 106416165, 106416165, 106416165, 106416165, 122726252, 122726252, 133784840, 122726252, 122726252, 117950936, 101767890, 134230418, 134230418, 134230418, 134230418, 101767891, 101767890, 101767890, 101767890, 71144576, 119449474, 116659087, 160898585, 175985865],[3708295, 3708295, 3708295, 3708295, 3708295, 3192346, 3192346, 2910811, 3192346, 3192346, 3326047, 3886185, 2901026, 2901026, 2901026, 2901026, 3886185, 3886185, 3886185, 3886185, 5644070, 3284090, 3362216, 2389455, 2163508]⟩,
⟨49888,123651074423,7908689486,0,61995776,0,61995776,[123505358, 123505358, 123505358, 123505358, 123505358, 123422441, 123422441, 133784840, 123422441, 123422441, 126621422, 101767890, 144097596, 144097596, 144097596, 144097596, 101767890, 101767890, 101767890, 101767890, 73912401, 119449474, 116659087, 161435429, 175985865],[3170532, 3170532, 3170532, 3170532, 3170532, 3172853, 3172853, 2910811, 3172853, 3172853, 3083287, 3886185, 2684347, 2684347, 2684347, 2684347, 3886185, 3886185, 3886185, 3886185, 5423742, 3284090, 3362216, 2380515, 2163508]⟩,
⟨53272,123665693650,11101969790,0,61995776,0,61995776,[108347467, 108347467, 108347467, 108347467, 108347467, 123841372, 123841373, 133784840, 123841373, 123841373, 118930814, 101767890, 135345538, 135345538, 135345538, 135345538, 101767890, 101767890, 101767890, 101767890, 71457376, 119470031, 116659087, 160959255, 175985865],[3641145, 3641145, 3641145, 3641145, 3641145, 3161124, 3161124, 2910811, 3161124, 3161124, 3298612, 3886185, 2876538, 2876538, 2876538, 2876538, 3886185, 3886185, 3886185, 3886185, 5619170, 3283514, 3362216, 2388444, 2163508]⟩,
⟨58946,123755153101,13502143712,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 126404937, 126404937, 136554239, 126404937, 126404937, 121183470, 103132666, 137909103, 137909103, 137909103, 137909103, 103132666, 103132666, 103132666, 103132666, 72176477, 119595825, 117106502, 161098731, 176407429],[3486773, 3486773, 3486773, 3486773, 3486773, 3089348, 3089348, 2849996, 3089348, 3089348, 3235541, 3828493, 2820244, 2820244, 2820244, 2820244, 3828493, 3828493, 3828493, 3828493, 5561928, 3279992, 3349689, 2386122, 2158417]⟩,
⟨51784,123651074423,8296226929,0,61995776,0,61995776,[96965310, 96965310, 96965310, 96965310, 96965310, 117269396, 117269396, 147051938, 117269396, 117269396, 113155888, 101767890, 128773562, 128773562, 128773562, 128773562, 101767891, 101767891, 101767891, 101767891, 69613882, 119449474, 118802475, 160601693, 176264921],[4089200, 4089200, 4089200, 4089200, 4089200, 3345129, 3345129, 2620038, 3345129, 3345129, 3473960, 3886185, 3023031, 3023031, 3023031, 3023031, 3886185, 3886185, 3886185, 3886185, 5768657, 3284090, 3302205, 2394399, 2160138]⟩,
⟨46746,123651074423,5873502825,0,61995776,0,61995776,[132306361, 132306361, 132306361, 132306361, 132306361, 123422441, 123422441, 133784840, 123422441, 123422441, 131086756, 101767890, 149179232, 149179232, 149179232, 149179232, 101767890, 101767890, 101767890, 101767890, 75337842, 119449474, 116659087, 161711906, 175985865],[2943277, 2943277, 2943277, 2943277, 2943277, 3172853, 3172853, 2910811, 3172853, 3172853, 2970059, 3886185, 2584613, 2584613, 2584613, 2584613, 3886185, 3886185, 3886185, 3886185, 5316283, 3284090, 3362216, 2375911, 2163508]⟩,
⟨49416,123651074423,7758926658,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 122834610, 122834610, 133784840, 122834610, 122834610, 118046152, 101767890, 134338776, 134338776, 134338776, 134338776, 101767891, 101767890, 101767890, 101767890, 71174971, 119449474, 116659087, 160904480, 175985865],[3701770, 3701770, 3701770, 3701770, 3701770, 3189312, 3189312, 2910811, 3189312, 3189312, 3323381, 3886185, 2898646, 2898646, 2898646, 2898646, 3886185, 3886185, 3886185, 3886185, 5641651, 3284090, 3362216, 2389356, 2163508]⟩,
⟨48940,124083068510,8392331672,0,61995776,0,61995776,[106629731, 106629731, 106629731, 106629731, 106629731, 122849564, 122849564, 133784840, 122849564, 122849564, 118059292, 101767890, 134353729, 134353729, 134353729, 134353729, 101767890, 101767890, 101767890, 101767890, 71179166, 120056925, 116659087, 160905294, 175985865],[3700869, 3700869, 3700869, 3700869, 3700869, 3188893, 3188893, 2910811, 3188893, 3188893, 3323013, 3886185, 2898318, 2898318, 2898318, 2898318, 3886185, 3886185, 3886185, 3886185, 5641317, 3267082, 3362216, 2389343, 2163508]⟩,
⟨54848,123651074423,10469285896,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 133784840, 123422442, 123422442, 122399504, 101767890, 139292973, 139292973, 139292973, 139292973, 101767890, 101767890, 101767890, 101767890, 72564664, 119449474, 116659087, 161174023, 175985865],[3403513, 3403513, 3403513, 3403513, 3403513, 3172853, 3172853, 2910811, 3172853, 3172853, 3201494, 3886185, 2789855, 2789855, 2789855, 2789855, 3886185, 3886185, 3886185, 3886185, 5531027, 3284090, 3362216, 2384868, 2163508]⟩,
⟨50132,123668482055,7865481753,0,61995776,0,61995776,[93829092, 93829092, 93829092, 93829092, 93829092, 115458567, 115458567, 146945236, 115458567, 115458567, 111564676, 102146361, 126962732, 126962732, 126962732, 126962732, 102146361, 102146361, 102146361, 102146361, 69105929, 119473952, 118785236, 160503171, 176183380],[4228930, 4228930, 4228930, 4228930, 4228930, 3395829, 3395829, 2621815, 3395829, 3395829, 3529285, 3870187, 3073731, 3073731, 3073731, 3073731, 3870187, 3870187, 3870187, 3870187, 5814762, 3283405, 3302688, 2396039, 2161123]⟩,
⟨72374,130381811359,26118552420,0,61995776,0,61995776,[139266981, 139266981, 139266981, 139266981, 139266981, 141694079, 141694079, 190409664, 141694079, 141694079, 134618342, 123253832, 153198245, 153198245, 153198245, 153198245, 123253832, 123253832, 123253832, 123253832, 76465209, 128913927, 125807201, 161930568, 177364765],[2790425, 2790425, 2790425, 2790425, 2790425, 2737128, 2737128, 1989301, 2737128, 2737128, 2892507, 3177574, 2517686, 2517686, 2517686, 2517686, 3177574, 3177574, 3177574, 3177574, 5238300, 3019101, 3106084, 2372269, 2146854]⟩]
private theorem success : checkAll pk1_26_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_10_0_0 lg mn ≤ 120742325595728675 := by decide +kernel
theorem cert : Cert pk1_26_10_0_0 ![5000000000000,1490000000000,0,0] 120742325595728675 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_10_0_0 120742325595728675 ≤ 123284165688914187 := by decide +kernel
end pk1_26_10_0_0_v

namespace pk1_26_10_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54870994443,0,0,520726979],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1425895431312,12014377366,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![189031290708,3579024863,10179120496,493373965],
![0,60849837130,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2050439935632,438896952133,70134893156,599811168],
![5632854796916,0,0,1075546408],
![0,0,0,108736582],
![43065895001329,863180481207,34530590183,0],
![17337171977006,0,24929781930,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942321967097,113884860750,22603553516,462785821]
  | some i => match i.val with
    | 1 => ![440467563420,124239956609,18142761623,406520032]
    | 3 => ![415724972654,124239956609,18142761623,431777519]
    | 4 => ![415724972654,124239956609,18142761623,431777519]
    | 5 => ![757044136343,111587684888,18112754135,587709789]
    | 7 => ![990685427563,111587681888,18112754135,587709789]
    | 9 => ![742028910043,111587684888,18112754135,594729820]
    | 10 => ![828644137843,111623621197,18112754135,587709789]
    | 12 => ![663453567097,111587681888,18589731074,668068934]
    | 13 => ![1054245968023,111587681888,18112754135,587709789]
    | 15 => ![853301486643,111587681888,18112754135,587709789]
    | 16 => ![663453143283,111587684888,18112754135,668068934]
    | 17 => ![835221637923,111587684888,18112754135,587709789]
    | 18 => ![663453567097,111587684888,21010555260,668068934]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124239176606,18141685911,135946600,2863339,100334165,3946792,[61152837, 61152837, 61152837, 61152837, 61152837, 106664081, 106664081, 132206956, 106664081, 106664081, 102949786, 94258742, 117158822, 117158822, 117158822, 117158822, 94258742, 94258742, 94258742, 94258742, 64796372, 119449474, 116068829, 159667295, 175429710],[6596718, 6596718, 6596718, 6596718, 6596718, 3699675, 3699675, 2945460, 3699675, 3699675, 3836224, 4207230, 3348225, 3348225, 3348225, 3348225, 4207230, 4207230, 4207230, 4207230, 6215008, 3284090, 3378743, 2409959, 2170225]⟩,
⟨66736,124239176606,18141685911,128310011,3036009,94698049,4185042,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 101742714, 93153572, 115785152, 115785152, 115785152, 115785152, 93153572, 93153572, 93153572, 93153572, 64411046, 119449474, 116068829, 159592557, 175429710],[6952583, 6952583, 6952583, 6952583, 6952583, 3747436, 3747436, 2945460, 3747436, 3747436, 3887250, 4263049, 3386685, 3386685, 3386685, 3386685, 4263049, 4263049, 4263049, 4263049, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨66736,124239176606,18141685911,128310011,3036009,94698049,4185042,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 101742714, 93153572, 115785152, 115785152, 115785152, 115785152, 93153572, 93153572, 93153572, 93153572, 64411046, 119449474, 116068829, 159592557, 175429710],[6952583, 6952583, 6952583, 6952583, 6952583, 3747436, 3747436, 2945460, 3747436, 3747436, 3887250, 4263049, 3386685, 3386685, 3386685, 3386685, 4263049, 4263049, 4263049, 4263049, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨53888,111479327304,12640554368,0,61995776,0,61995776,[93462160, 93462160, 93462160, 93462160, 93462160, 118912827, 118912828, 132206956, 118912828, 118912828, 115717154, 101767890, 131688332, 131688332, 131688332, 131688332, 101767890, 101767890, 101767890, 101767890, 68872021, 119449475, 116068829, 160457803, 175429710],[4247463, 4247463, 4247463, 4247463, 4247463, 3299115, 3299115, 2945460, 3299115, 3299115, 3388589, 3886185, 2956849, 2956849, 2956849, 2956849, 3886185, 3886185, 3886185, 3886185, 5835993, 3284090, 3378743, 2396795, 2170225]⟩,
⟨49888,111479327304,10545675833,0,61995776,0,61995776,[122306794, 122306794, 122306794, 122306794, 122306794, 118912827, 118912827, 132206956, 118912827, 118912827, 127115414, 101767890, 144659769, 144659769, 144659769, 144659769, 101767890, 101767890, 101767890, 101767890, 72510617, 119449474, 116068829, 161163540, 175429710],[3204090, 3204090, 3204090, 3204090, 3204090, 3299115, 3299115, 2945460, 3299115, 3299115, 3069456, 3886185, 2672002, 2672002, 2672002, 2672002, 3886185, 3886185, 3886185, 3886185, 5535329, 3284090, 3378743, 2385042, 2170225]⟩,
⟨53272,111529827567,13660366999,0,61995776,0,61995776,[91608441, 91608441, 91608441, 91608441, 91608441, 120359971, 120359971, 132206956, 120359971, 120359971, 114984637, 101767890, 130854713, 130854713, 130854713, 130854713, 101767890, 101767890, 101767890, 101767890, 68638184, 119449475, 116068829, 160412448, 175429710],[4341089, 4341089, 4341089, 4341089, 4341089, 3258598, 3258598, 2945460, 3258598, 3258598, 3410376, 3886185, 2975155, 2975155, 2975155, 2975155, 3886185, 3886185, 3886185, 3886185, 5857217, 3284090, 3378743, 2397550, 2170225]⟩,
⟨58946,111600346139,16192107561,0,61995776,0,61995776,[102301664, 102301664, 102301664, 102301664, 102301664, 122380763, 122380764, 132206956, 122380764, 122380764, 119210177, 101767890, 135663458, 135663458, 135663458, 135663458, 101767890, 101767890, 101767890, 101767890, 69987077, 119449474, 116068829, 160674078, 175429710],[3863622, 3863622, 3863622, 3863622, 3863622, 3202019, 3202019, 2945460, 3202019, 3202019, 3290790, 3886185, 2869557, 2869557, 2869557, 2869557, 3886185, 3886185, 3886185, 3886185, 5736211, 3284090, 3378743, 2393193, 2170225]⟩,
⟨51784,111479327304,11012003001,0,61995776,0,61995776,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 135690864, 115997570, 115997570, 111151309, 101767890, 126492312, 126492312, 126492312, 126492312, 101767890, 101767890, 101767890, 101767890, 67414494, 119449474, 116631677, 160175102, 175911854],[4876411, 4876411, 4876411, 4876411, 4876411, 3380738, 3380738, 2868955, 3380738, 3380738, 3543657, 3886185, 3086902, 3086902, 3086902, 3086902, 3886185, 3886185, 3886185, 3886185, 5968287, 3284090, 3362984, 2401503, 2164402]⟩,
⟨46746,111479327304,8497612676,0,61995776,0,61995776,[130153744, 130153744, 130153744, 130153744, 130153744, 118912828, 118912828, 132206956, 118912828, 118912828, 130216219, 101767891, 148188544, 148188544, 148188544, 148188544, 101767891, 101767890, 101767890, 101767890, 73500467, 119449474, 116068829, 161355531, 175429710],[2990548, 2990548, 2990548, 2990548, 2990548, 3299115, 3299115, 2945460, 3299115, 3299115, 2989176, 3886185, 2601110, 2601110, 2601110, 2601110, 3886185, 3886185, 3886185, 3886185, 5456534, 3284090, 3378743, 2381845, 2170225]⟩,
⟨49416,111479327304,10380710037,0,61995776,0,61995776,[105345816, 105345816, 105345816, 105345816, 105345816, 118912828, 118912828, 132206956, 118912828, 118912828, 120413106, 101767890, 137032414, 137032414, 137032414, 137032414, 101767890, 101767890, 101767891, 101767891, 70371080, 119449474, 116068829, 160748558, 175429710],[3745510, 3745510, 3745510, 3745510, 3745510, 3299115, 3299115, 2945460, 3299115, 3299115, 3257110, 3886185, 2839495, 2839495, 2839495, 2839495, 3886185, 3886185, 3886185, 3886185, 5705643, 3284090, 3378743, 2391953, 2170225]⟩,
⟨48940,111479327304,11014048696,0,61995776,0,61995776,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 132206956, 115997570, 115997570, 111151309, 101767890, 126492312, 126492312, 126492312, 126492312, 101767890, 101767890, 101767890, 101767890, 67414494, 119449475, 116068829, 160175102, 175429710],[4876411, 4876411, 4876411, 4876411, 4876411, 3380738, 3380738, 2945460, 3380738, 3380738, 3543657, 3886185, 3086902, 3086902, 3086902, 3086902, 3886185, 3886185, 3886185, 3886185, 5968287, 3284090, 3378743, 2401503, 2170225]⟩,
⟨54848,111496267462,13177112266,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 119398267, 119398268, 132206956, 119398268, 119398268, 119531070, 101767890, 136028640, 136028640, 136028640, 136028640, 101767890, 101767890, 101767890, 101767890, 70089513, 119449475, 116068829, 160693946, 175429710],[3829294, 3829294, 3829294, 3829294, 3829294, 3285524, 3285524, 2945460, 3285524, 3285524, 3281805, 3886185, 2861538, 2861538, 2861538, 2861538, 3886185, 3886185, 3886185, 3886185, 5728057, 3284090, 3378743, 2392862, 2170225]⟩,
⟨50132,111479327304,10524038919,0,61995776,0,61995776,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 153361619, 115997570, 115997570, 111151309, 101767890, 126492312, 126492312, 126492312, 126492312, 101767890, 101767890, 101767890, 101767890, 67414494, 119449475, 119449475, 160175102, 175911854],[4876411, 4876411, 4876411, 4876411, 4876411, 3380738, 3380738, 2514965, 3380738, 3380738, 3543657, 3886185, 3086902, 3086902, 3086902, 3086902, 3886185, 3886185, 3886185, 3886185, 5968287, 3284090, 3284090, 2401503, 2164402]⟩,
⟨63174,113779519627,22602445679,0,61995776,0,61995776,[116335981, 116335981, 116335981, 116335981, 116335981, 131479951, 131479951, 164774907, 131479951, 131479951, 124755985, 114224057, 141974693, 141974693, 141974693, 141974693, 114224057, 114224057, 114224057, 114224057, 71757431, 122683899, 121330397, 161017453, 176609025],[3371263, 3371263, 3371263, 3371263, 3371263, 2961425, 2961425, 2324904, 2961425, 2961425, 3135516, 3436820, 2730965, 2730965, 2730965, 2730965, 3436820, 3436820, 3436820, 3436820, 5595285, 3193531, 3231427, 2387475, 2155982]⟩]
private theorem success : checkAll pk1_26_10_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_10_2_0 lg mn ≤ 112823118027355422 := by decide +kernel
theorem cert : Cert pk1_26_10_2_0 ![5000000000000,1490000000000,0,0] 112823118027355422 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_10_2_0 112823118027355422 ≤ 115257118250478834 := by decide +kernel
end pk1_26_10_2_0_v

namespace pk1_26_10_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258630296743,0,0,418418387],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1071147661835,3105037647,0,28689754],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41478442260,0,477881262],
![0,0,8105930025,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2129916549766,321822743529,0,651773107],
![4903369256140,136211679087,66234047691,1225431147],
![326650320336,0,1636762611,0],
![43729273365521,867000915024,63472174802,0],
![17337171977006,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448377269396,131088656751,25988705936,383254338]
  | some i => match i.val with
    | 1 => ![440467563419,122797792400,18468232258,406520032]
    | 3 => ![415724972653,122970234208,18468232258,432399505]
    | 4 => ![415724972653,122970234208,18468232258,432399505]
    | 5 => ![1139398059422,120638716915,18438224771,647669574]
    | 7 => ![1311578392702,120499167915,18438224771,648429810]
    | 9 => ![1159483469622,120677296009,18438224771,647669574]
    | 10 => ![1205658725242,120766111149,18708331871,636251558]
    | 12 => ![1041109324962,120499167915,19263421271,648429810]
    | 13 => ![1375856009122,120499167915,18438224771,648429810]
    | 15 => ![1108680326262,120499167915,18438224771,648429810]
    | 16 => ![1103763754202,120869305401,18438224771,647669574]
    | 17 => ![1197915231842,120662843959,18438224771,647669574]
    | 18 => ![1007095669396,120499167915,19186890671,648429810]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,122797012397,18467156546,135946600,2863339,100334165,3946792,[67220893, 67220893, 67220893, 67220893, 67220893, 98281421, 98281421, 132901272, 98281421, 98281421, 86361838, 95481128, 98281421, 98281421, 98281421, 98281421, 95481128, 95481128, 95481128, 95481128, 60738826, 107646313, 111337930, 159667295, 175429710],[5985859, 5985859, 5985859, 5985859, 5985859, 4033566, 4033566, 2930213, 4033566, 4033566, 4611510, 4151940, 4033566, 4033566, 4033566, 4033566, 4151940, 4151940, 4151940, 4151940, 6644448, 3665523, 3537169, 2409959, 2170225]⟩,
⟨66736,122797012397,18467156546,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 96907750, 96907750, 131043724, 96907750, 96907750, 85154766, 95481128, 96907750, 96907750, 96907750, 96907750, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 111337930, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 4091633, 4091633, 2971004, 4091633, 4091633, 4683299, 4151940, 4091633, 4091633, 4091633, 4091633, 4151940, 4151940, 4151940, 4151940, 6688871, 3676043, 3537169, 2411203, 2170225]⟩,
⟨66736,122797012397,18467156546,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 96907750, 96907750, 131043724, 96907750, 96907750, 85154766, 95481128, 96907750, 96907750, 96907750, 96907750, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 111337930, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 4091633, 4091633, 2971004, 4091633, 4091633, 4683299, 4151940, 4091633, 4091633, 4091633, 4091633, 4151940, 4151940, 4151940, 4151940, 6688871, 3676043, 3537169, 2411203, 2170225]⟩,
⟨53888,120521742216,10634636145,0,61995776,0,61995776,[109557461, 109557461, 109557461, 109557461, 109557461, 122726252, 122726253, 134582654, 122726253, 122726253, 107841997, 95481128, 122726252, 122726252, 122726252, 122726252, 95481128, 95481128, 95481128, 95481128, 67595805, 111121075, 111121075, 160997266, 175429710],[3599074, 3599074, 3599074, 3599074, 3599074, 3192346, 3192345, 2893291, 3192345, 3192345, 3658720, 4151940, 3192346, 3192346, 3192346, 3192346, 4151940, 4151940, 4151940, 4151940, 5951830, 3544709, 3544709, 2387811, 2170225]⟩,
⟨49888,120381182456,8617105491,0,61995776,0,61995776,[126113253, 126113253, 126113253, 126113253, 126113253, 118698348, 118698349, 134582654, 118698349, 118698349, 116241853, 95481128, 132285448, 132285448, 132285448, 132285448, 95481128, 95481128, 95481128, 95481128, 70277239, 110229478, 110229478, 161517354, 175429710],[3097515, 3097515, 3097515, 3097515, 3097515, 3305120, 3305120, 2893291, 3305120, 3305120, 3373898, 4151940, 2943736, 2943736, 2943736, 2943736, 4151940, 4151940, 4151940, 4151940, 5713113, 3575709, 3575709, 2379150, 2170225]⟩,
⟨53272,120560656003,11756551803,0,61995776,0,61995776,[111488763, 111488763, 111488763, 111488763, 111488763, 123841372, 123841372, 134582654, 123841373, 123841373, 108821875, 95481128, 123841372, 123841372, 123841372, 123841372, 95481128, 95481128, 95481128, 95481128, 67908605, 111367913, 111337930, 161057936, 175429710],[3531924, 3531924, 3531924, 3531924, 3531924, 3161124, 3161124, 2893291, 3161124, 3161124, 3624650, 4151940, 3161124, 3161124, 3161124, 3161124, 4151940, 4151940, 4151940, 4151940, 5923438, 3536126, 3537169, 2386801, 2170225]⟩,
⟨58946,120650115454,14189315384,0,61995776,0,61995776,[115928660, 115928660, 115928660, 115928660, 115928660, 126404937, 126404937, 136554239, 126404937, 126404937, 111074531, 96452737, 126404937, 126404937, 126404937, 126404937, 96452737, 96452737, 96452737, 96452737, 68627707, 111935371, 111656452, 161197413, 175729829],[3382667, 3382667, 3382667, 3382667, 3382667, 3089348, 3089348, 2849996, 3089348, 3089348, 3546327, 4110868, 3089348, 3089348, 3089348, 3089348, 4110868, 4110868, 4110868, 4110868, 5858168, 3516396, 3526094, 2384478, 2166600]⟩,
⟨51784,120381182456,9025809484,0,61995776,0,61995776,[100106606, 100106606, 100106606, 100106606, 100106606, 117269396, 117269396, 140605986, 117269396, 117269396, 103046950, 95481128, 117269396, 117269396, 117269396, 117269396, 95481128, 95481128, 95481128, 95481128, 66065112, 110229478, 110229478, 160700375, 176346595],[3956411, 3956411, 3956411, 3956411, 3956411, 3345129, 3345129, 2761021, 3345129, 3345129, 3832117, 4151940, 3345129, 3345129, 3345129, 3345129, 4151940, 4151940, 4151940, 4151940, 6090765, 3575709, 3575709, 2392755, 2159151]⟩,
⟨46746,120381182456,6578459610,0,61995776,0,61995776,[132293795, 132293795, 132293795, 132293795, 132293795, 118698348, 118698348, 134582654, 118698348, 118698348, 119377653, 95481128, 135854049, 135854049, 135854049, 135854049, 95481128, 95481128, 95481128, 95481128, 71278261, 110229478, 110229478, 161711511, 175429710],[2943553, 2943553, 2943553, 2943553, 2943553, 3305120, 3305120, 2893291, 3305120, 3305120, 3286101, 4151940, 2865372, 2865372, 2865372, 2865372, 4151940, 4151940, 4151940, 4151940, 5633428, 3575709, 3575709, 2375917, 2170225]⟩,
⟨49416,120381182456,8463258446,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 118698348, 118698348, 134582654, 118698348, 118698348, 106343425, 95481128, 121020849, 121020849, 121020849, 121020849, 95481128, 95481128, 95481128, 95481128, 67117425, 110229478, 110229478, 160904480, 175429710],[3701770, 3701770, 3701770, 3701770, 3701770, 3305120, 3305120, 2893291, 3305120, 3305120, 3710824, 4151940, 3240094, 3240094, 3240094, 3240094, 4151940, 4151940, 4151940, 4151940, 5995250, 3575709, 3575709, 2389356, 2170225]⟩,
⟨48940,120754014032,9084811679,0,61995776,0,61995776,[106131088, 106131088, 106131088, 106131088, 106131088, 120747889, 120747889, 134582654, 120747889, 120747889, 106103570, 95481128, 120747889, 120747889, 120747889, 120747889, 95481128, 95481128, 95481128, 95481128, 67040858, 112594420, 111337930, 160889629, 175429710],[3718207, 3718207, 3718207, 3718207, 3718207, 3247736, 3247736, 2893291, 3247736, 3247736, 3719163, 4151940, 3247736, 3247736, 3247736, 3247736, 4151940, 4151940, 4151940, 4151940, 6002200, 3493482, 3537169, 2389604, 2170225]⟩,
⟨54848,120546036776,11161020684,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 134582654, 123422442, 123422442, 110696776, 95481128, 125975045, 125975045, 125975045, 125975045, 95481128, 95481128, 95481128, 95481128, 68507118, 111275180, 111275180, 161174023, 175429710],[3403513, 3403513, 3403513, 3403513, 3403513, 3172853, 3172853, 2893291, 3172853, 3172853, 3559461, 4151940, 3101385, 3101385, 3101385, 3101385, 4151940, 4151940, 4151940, 4151940, 5869114, 3539351, 3539351, 2384868, 2170225]⟩,
⟨50132,120381182456,8582469443,0,61995776,0,61995776,[96836056, 96836056, 96836056, 96836056, 96836056, 115381004, 115381004, 140047366, 115381004, 115381004, 101387582, 95481128, 115381004, 115381004, 115381004, 115381004, 95481128, 95481128, 95481128, 95481128, 65535402, 110229478, 110229478, 160597633, 176261561],[4094664, 4094664, 4094664, 4094664, 4094664, 3398001, 3398001, 2773289, 3398001, 3398001, 3902262, 4151940, 3398001, 3398001, 3398001, 3398001, 4151940, 4151940, 4151940, 4151940, 6139139, 3575709, 3575709, 2394466, 2160178]⟩,
⟨72374,131066816822,25987547499,0,61995776,0,61995776,[139266981, 139266981, 139266981, 139266981, 139266981, 139880317, 139880317, 189153474, 139880317, 139880317, 122915615, 122521760, 139880317, 139880317, 139880317, 139880317, 122521760, 122521760, 122521760, 122521760, 72407663, 116808223, 120202665, 161930568, 177364765],[2790425, 2790425, 2790425, 2790425, 2790425, 2776957, 2776957, 2004473, 2776957, 2776957, 3187044, 3198071, 2776957, 2776957, 2776957, 2776957, 3198071, 3198071, 3198071, 3198071, 5543524, 3358041, 3263002, 2372269, 2146854]⟩]
private theorem success : checkAll pk1_26_10_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_10_8_0 lg mn ≤ 118524725789914952 := by decide +kernel
theorem cert : Cert pk1_26_10_8_0 ![5000000000000,1490000000000,0,0] 118524725789914952 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_10_8_0 118524725789914952 ≤ 121066565883100464 := by decide +kernel
end pk1_26_10_8_0_v

namespace pk1_26_18_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258630296743,0,0,418418387],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1103817139645,3899053712,0,22797390],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![787997368912,82356403084,2581706587,477366028],
![0,0,8503172934,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1736213141981,244090796082,0,1753985218],
![4478572147332,146008903853,71735359356,0],
![0,0,0,0],
![42317568607083,893917117122,27399981088,0],
![16790647291951,0,23822482823,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448377216267,130207213205,26169296949,382491466]
  | some i => match i.val with
    | 1 => ![440467429084,121600944593,18738339375,406520032]
    | 3 => ![415725206353,121755687954,18738339375,432399505]
    | 4 => ![415725206353,121755687954,18738339375,432399505]
    | 5 => ![1106728593227,119819118139,18708332412,524183052]
    | 7 => ![1293550717127,119819118139,18708332412,524183052]
    | 9 => ![1126814003427,119819118139,18708332412,524183052]
    | 10 => ![1172988927987,119878544046,18708332412,524183052]
    | 12 => ![1010305903096,119819121139,20123617703,559181882]
    | 13 => ![1375533091287,119819118139,18708332412,524183052]
    | 15 => ![1108680191927,119819118139,18708332412,524183052]
    | 16 => ![1090948287267,119819118139,18708332412,524183052]
    | 17 => ![1197915428567,119819118139,18708332412,524183052]
    | 18 => ![1010305903096,119819118139,24654562263,559181882]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121600164590,18737263663,135946600,2863339,100334165,3946792,[67220893, 67220893, 67220893, 67220893, 67220893, 100095183, 100095183, 135353936, 100095183, 100095183, 126398273, 95676211, 143843649, 143843649, 143843649, 143843649, 95676211, 95676211, 95676211, 95676211, 67388104, 123213798, 119726616, 154422962, 169722927],[5985859, 5985859, 5985859, 5985859, 5985859, 3956894, 3956894, 2876354, 3956894, 3956894, 3089535, 4143693, 2689924, 2689924, 2689924, 2689924, 4143693, 4143693, 4143693, 4143693, 5970682, 3178695, 3276330, 2497291, 2242506]⟩,
⟨66736,121600164590,18737263663,128310011,3036009,94698049,4185042,[64841801, 64841802, 64841801, 64841801, 64841801, 98721512, 98721512, 133496387, 98721512, 98721512, 125191202, 94762528, 142469978, 142469978, 142469978, 142469978, 94762528, 94762528, 94762528, 94762528, 67002779, 123213798, 119726616, 154348225, 169722927],[6210345, 6210345, 6210345, 6210345, 6210345, 4014962, 4014962, 2917145, 4014962, 4014962, 3123331, 4182316, 2720089, 2720089, 2720089, 2720089, 4182316, 4182316, 4182316, 4182316, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨66736,121600164590,18737263663,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 133496387, 98721512, 98721512, 125191202, 94762528, 142469978, 142469978, 142469978, 142469978, 94762528, 94762528, 94762528, 94762528, 67002779, 123213798, 119726616, 154348225, 169722927],[6210345, 6210345, 6210345, 6210345, 6210345, 4014962, 4014962, 2917145, 4014962, 4014962, 3123331, 4182316, 2720089, 2720089, 2720089, 2720089, 4182316, 4182316, 4182316, 4182316, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨53888,119727726151,10810776181,0,61995776,0,61995776,[106416165, 106416165, 106416165, 106416165, 106416165, 122726252, 122726253, 136554239, 122726253, 122726253, 146284644, 107168382, 166474718, 166474718, 166474718, 166474718, 107168383, 107168383, 107168383, 107168383, 73736308, 123213798, 119726616, 155654252, 169722927],[3708295, 3708295, 3708295, 3708295, 3708295, 3192346, 3192345, 2849996, 3192345, 3192345, 2636321, 3682141, 2296597, 2296597, 2296597, 2296597, 3682141, 3682141, 3682141, 3682141, 5437760, 3178695, 3276330, 2476787, 2242506]⟩,
⟨49888,119727726151,8758675583,0,61995776,0,61995776,[124379841, 124379841, 124379841, 124379841, 124379841, 122726253, 122726253, 136554239, 122726253, 122726253, 155398813, 107168383, 176846817, 176846817, 176846817, 176846817, 107168382, 107168383, 107168383, 107168383, 76645768, 123213798, 119726616, 156218567, 169722927],[3146048, 3146048, 3146048, 3146048, 3146048, 3192345, 3192345, 2849996, 3192345, 3192345, 2481040, 3682141, 2153110, 2153110, 2153110, 2153110, 3682141, 3682141, 3682141, 3682141, 5225811, 3178695, 3276330, 2467389, 2242506]⟩,
⟨53272,119766639938,11923940638,0,61995776,0,61995776,[108347467, 108347467, 108347467, 108347467, 108347467, 123841372, 123841373, 136554239, 123841373, 123841373, 147264522, 107168382, 167589838, 167589838, 167589838, 167589838, 107168383, 107168383, 107168383, 107168383, 74049108, 123213798, 119726616, 155714922, 169722927],[3641145, 3641145, 3641145, 3641145, 3641145, 3161124, 3161124, 2849996, 3161124, 3161124, 2616498, 3682141, 2278028, 2278028, 2278028, 2278028, 3682141, 3682141, 3682141, 3682141, 5412860, 3178695, 3276330, 2475776, 2242506]⟩,
⟨58946,119856099389,14365038003,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 126404937, 126404937, 136554239, 126404937, 126404937, 149517178, 107168382, 170153403, 170153403, 170153403, 170153403, 107168382, 107168382, 107168382, 107168382, 74768209, 123213798, 119726616, 155854398, 169722927],[3486773, 3486773, 3486773, 3486773, 3486773, 3089348, 3089348, 2849996, 3089348, 3089348, 2578985, 3682141, 2235337, 2235337, 2235337, 2235337, 3682141, 3682141, 3682141, 3682141, 5355686, 3178695, 3276330, 2473454, 2242506]⟩,
⟨51784,119727726151,9171609506,0,61995776,0,61995776,[97144739, 97144739, 97144739, 97144739, 97144739, 117372997, 117372997, 146887212, 117372997, 117372997, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168382, 107168382, 107168382, 72234675, 123213799, 121395976, 155362997, 170562803],[4081615, 4081615, 4081615, 4081615, 4081615, 3342228, 3342228, 2623089, 3342228, 3342228, 2739619, 3682141, 2385743, 2385743, 2385743, 2385743, 3682141, 3682141, 3682141, 3682141, 5557295, 3178695, 3229591, 2481637, 2229006]⟩,
⟨46746,119727726151,6719338410,0,61995776,0,61995776,[132262741, 132262741, 132262741, 132262741, 132262741, 122726253, 122726253, 136554239, 122726253, 122726253, 155398813, 107168383, 181398347, 181398347, 181398347, 181398347, 107168382, 107168383, 107168383, 107168383, 77922510, 123213798, 119726616, 156466203, 169722927],[2944235, 2944235, 2944235, 2944235, 2944235, 3192345, 3192345, 2849996, 3192345, 3192345, 2481040, 3682141, 2098138, 2098138, 2098138, 2098138, 3682141, 3682141, 3682141, 3682141, 5137495, 3178695, 3276330, 2463265, 2242506]⟩,
⟨49416,119727726151,8604012346,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 122726253, 122726253, 136554239, 122726253, 122726253, 146379860, 107168383, 166583076, 166583076, 166583076, 166583076, 107168382, 107168383, 107168383, 107168383, 73766703, 123213798, 119726616, 155660147, 169722927],[3701770, 3701770, 3701770, 3701770, 3701770, 3192345, 3192345, 2849996, 3192345, 3192345, 2634230, 3682141, 2294793, 2294793, 2294793, 2294793, 3682141, 3682141, 3682141, 3682141, 5435340, 3178695, 3276330, 2476688, 2242506]⟩,
⟨48940,119727726151,9298290865,0,61995776,0,61995776,[104898824, 104898824, 104898824, 104898824, 104898824, 121850151, 121850151, 136554239, 121850151, 121850151, 145514796, 107168382, 165598617, 165598617, 165598617, 165598617, 107168383, 107168383, 107168383, 107168383, 73490554, 123213798, 119726616, 155606586, 169722927],[3761052, 3761052, 3761052, 3761052, 3761052, 3216875, 3216875, 2849996, 3216875, 3216875, 2653226, 3682141, 2311187, 2311187, 2311187, 2311187, 3682141, 3682141, 3682141, 3682141, 5457323, 3178695, 3276330, 2477580, 2242506]⟩,
⟨54848,119752020711,11337910177,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 136554239, 123422442, 123422442, 150733211, 107168382, 171537273, 171537273, 171537273, 170456466, 107168383, 107168383, 107168383, 107168383, 75156396, 123213798, 119726616, 155929691, 169722927],[3403513, 3403513, 3403513, 3403513, 3403513, 3172853, 3172853, 2849996, 3172853, 3172853, 2558735, 3682141, 2217237, 2217237, 2217237, 2230291, 3682141, 3682141, 3682141, 3682141, 5328834, 3178695, 3276330, 2472200, 2242506]⟩,
⟨50132,119727726151,8724993758,0,61995776,0,61995776,[97144739, 97144739, 97144739, 97144739, 97144739, 117372997, 117372997, 158717900, 117372997, 117372997, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168383, 107168383, 107168383, 72234675, 123213798, 126739071, 155362997, 170562803],[4081615, 4081615, 4081615, 4081615, 4081615, 3342228, 3342228, 2425769, 3342228, 3342228, 2739619, 3682141, 2385743, 2385743, 2385743, 2385743, 3682141, 3682141, 3682141, 3682141, 5557295, 3178695, 3079993, 2481637, 2229006]⟩,
⟨72374,130122532978,26168138512,0,61995776,0,61995776,[139266981, 139266981, 139266981, 139266981, 139266981, 141694079, 141694079, 190771607, 141694079, 141694079, 162952050, 123345315, 170456466, 185442545, 185442545, 185442545, 123345315, 123345315, 123345315, 123345315, 79056941, 132228094, 128485789, 156686236, 171657981],[2790425, 2790425, 2790425, 2790425, 2790425, 2737128, 2737128, 1984930, 2737128, 2737128, 2355259, 3175013, 2230291, 2049293, 2049293, 2049293, 3175013, 3175013, 3175013, 3175013, 5059024, 2944996, 3031088, 2459601, 2215779]⟩]
private theorem success : checkAll pk1_26_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_18_0_0 lg mn ≤ 120660077654795921 := by decide +kernel
theorem cert : Cert pk1_26_18_0_0 ![5000000000000,1490000000000,0,0] 120660077654795921 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_18_0_0 120660077654795921 ≤ 123201917747981433 := by decide +kernel
end pk1_26_18_0_0_v

namespace pk1_26_18_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258630296743,0,0,418418387],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1103817139645,3899053712,0,22797390],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![787997368912,3949579669,11084879521,477366028],
![0,78406823415,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1736213141981,390099699934,71735359356,1753985218],
![4478572147332,0,0,0],
![40230093928486,0,0,0],
![0,893917117122,22204309200,0],
![16133335159506,0,22842384386,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448377232244,130207213206,26169296949,382491466]
  | some i => match i.val with
    | 1 => ![440467445061,121600944593,18738339375,406520032]
    | 3 => ![415725217395,121629337339,18738339375,432399505]
    | 4 => ![415725217395,121629337339,18738339375,432399505]
    | 5 => ![1106728609204,119819118140,18708332437,524183052]
    | 7 => ![1293550733104,119819121140,18708332437,524183052]
    | 9 => ![1126814019404,119819118140,18708332437,524183052]
    | 10 => ![1172988943964,119878544046,18708332437,524183052]
    | 12 => ![1010305914138,119819121140,20123601569,559181882]
    | 13 => ![1375533107264,119819118140,18708332437,524183052]
    | 15 => ![1108680207904,119819118140,18708332437,524183052]
    | 16 => ![1090948303244,119819118140,18708332437,524183052]
    | 17 => ![1197915444544,119819118140,18708332437,524183052]
    | 18 => ![1010305914138,119819118140,21744405169,559181882]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121600164590,18737263663,135946600,2863339,100334165,3946792,[67220893, 67220893, 67220893, 67220893, 67220893, 100095183, 100095183, 135353936, 100095183, 100095183, 126398273, 95676211, 143843649, 143843649, 143843649, 143843649, 95676211, 95676211, 95676211, 95676211, 67388104, 123213798, 119726616, 148117535, 162860960],[5985859, 5985859, 5985859, 5985859, 5985859, 3956894, 3956894, 2876354, 3956894, 3956894, 3089535, 4143693, 2689924, 2689924, 2689924, 2689924, 4143693, 4143693, 4143693, 4143693, 5970682, 3178695, 3276330, 2602293, 2356776]⟩,
⟨66736,121600164590,18737263663,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 133496387, 98721512, 98721512, 125191202, 94762528, 142469978, 142469978, 142469978, 142469978, 94762528, 94762528, 94762528, 94762528, 67002779, 123213798, 119726616, 148042798, 162860960],[6210345, 6210345, 6210345, 6210345, 6210345, 4014962, 4014962, 2917145, 4014962, 4014962, 3123331, 4182316, 2720089, 2720089, 2720089, 2720089, 4182316, 4182316, 4182316, 4182316, 6005656, 3178695, 3276330, 2603537, 2356776]⟩,
⟨66736,121600164590,18737263663,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 133496387, 98721512, 98721512, 125191202, 94762528, 142469978, 142469978, 142469978, 142469978, 94762528, 94762528, 94762528, 94762528, 67002779, 123213798, 119726616, 148042798, 162860960],[6210345, 6210345, 6210345, 6210345, 6210345, 4014962, 4014962, 2917145, 4014962, 4014962, 3123331, 4182316, 2720089, 2720089, 2720089, 2720089, 4182316, 4182316, 4182316, 4182316, 6005656, 3178695, 3276330, 2603537, 2356776]⟩,
⟨53888,119727726151,10810776181,0,61995776,0,61995776,[106416165, 106416165, 106416165, 106416165, 106416165, 122726252, 122726253, 136554239, 122726253, 122726253, 146284644, 107168382, 166474718, 166474718, 166474718, 166474718, 107168382, 107168383, 107168383, 107168383, 73736308, 123213798, 119726616, 149348825, 162860960],[3708295, 3708295, 3708295, 3708295, 3708295, 3192346, 3192345, 2849996, 3192345, 3192345, 2636321, 3682141, 2296597, 2296597, 2296597, 2296597, 3682141, 3682141, 3682141, 3682141, 5437760, 3178695, 3276330, 2581789, 2356776]⟩,
⟨49888,119727726151,8758675583,0,61995776,0,61995776,[124379841, 124379841, 124379841, 124379841, 124379841, 122726253, 122726253, 136554239, 122726253, 122726253, 155398813, 107168382, 176846817, 176846817, 176846817, 176846817, 107168382, 107168383, 107168383, 107168383, 76645768, 123213799, 119726616, 149913140, 162860960],[3146048, 3146048, 3146048, 3146048, 3146048, 3192345, 3192345, 2849996, 3192345, 3192345, 2481040, 3682141, 2153110, 2153110, 2153110, 2153110, 3682141, 3682141, 3682141, 3682141, 5225811, 3178695, 3276330, 2572391, 2356776]⟩,
⟨53272,119766639938,11923940638,0,61995776,0,61995776,[108347467, 108347467, 108347467, 108347467, 108347467, 123841372, 123841373, 136554239, 123841373, 123841373, 147264522, 107168382, 167589838, 167589838, 167589838, 167589838, 107168382, 107168382, 107168382, 107168382, 74049108, 123213798, 119726616, 149409495, 162860960],[3641145, 3641145, 3641145, 3641145, 3641145, 3161124, 3161124, 2849996, 3161124, 3161124, 2616498, 3682141, 2278028, 2278028, 2278028, 2278028, 3682141, 3682141, 3682141, 3682141, 5412860, 3178695, 3276330, 2580778, 2356776]⟩,
⟨58946,119856099389,14365038003,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 126404937, 126404937, 136554239, 126404937, 126404937, 149517178, 107168382, 170153403, 170153403, 170153403, 170153403, 107168382, 107168382, 107168382, 107168382, 74768209, 123213798, 119726616, 149548971, 162860960],[3486773, 3486773, 3486773, 3486773, 3486773, 3089348, 3089348, 2849996, 3089348, 3089348, 2578985, 3682141, 2235337, 2235337, 2235337, 2235337, 3682141, 3682141, 3682141, 3682141, 5355686, 3178695, 3276330, 2578456, 2356776]⟩,
⟨51784,119727726151,9171609506,0,61995776,0,61995776,[97144739, 97144739, 97144739, 97144739, 97144739, 117372997, 117372997, 146887212, 117372997, 117372997, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168383, 107168383, 107168383, 72234675, 123213799, 121395976, 149057570, 163700836],[4081615, 4081615, 4081615, 4081615, 4081615, 3342228, 3342228, 2623089, 3342228, 3342228, 2739619, 3682141, 2385743, 2385743, 2385743, 2385743, 3682141, 3682141, 3682141, 3682141, 5557295, 3178695, 3229591, 2586639, 2342790]⟩,
⟨46746,119727726151,6719338410,0,61995776,0,61995776,[132262741, 132262741, 132262741, 132262741, 132262741, 122726252, 122726252, 136554239, 122726252, 122726252, 159398333, 107168382, 181398347, 181398347, 170456466, 170456466, 107168382, 107168383, 107168382, 107168382, 77922510, 123213798, 119726616, 150160776, 162860960],[2944235, 2944235, 2944235, 2944235, 2944235, 3192346, 3192346, 2849996, 3192346, 3192346, 2414438, 3682141, 2098138, 2098138, 2230291, 2230291, 3682141, 3682141, 3682141, 3682141, 5137495, 3178695, 3276330, 2568267, 2356776]⟩,
⟨49416,119727726151,8604012346,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 122726253, 122726253, 136554239, 122726253, 122726253, 146379860, 107168382, 166583076, 166583076, 166583076, 166583076, 107168382, 107168383, 107168383, 107168383, 73766703, 123213798, 119726616, 149354720, 162860960],[3701770, 3701770, 3701770, 3701770, 3701770, 3192345, 3192345, 2849996, 3192345, 3192345, 2634230, 3682141, 2294793, 2294793, 2294793, 2294793, 3682141, 3682141, 3682141, 3682141, 5435340, 3178695, 3276330, 2581690, 2356776]⟩,
⟨48940,119727726151,9298290865,0,61995776,0,61995776,[104898824, 104898824, 104898824, 104898824, 104898824, 121850151, 121850151, 136554239, 121850151, 121850151, 145514796, 107168382, 165598617, 165598617, 165598617, 165598617, 107168382, 107168382, 107168382, 107168382, 73490554, 123213798, 119726616, 149301159, 162860960],[3761052, 3761052, 3761052, 3761052, 3761052, 3216875, 3216875, 2849996, 3216875, 3216875, 2653226, 3682141, 2311187, 2311187, 2311187, 2311187, 3682141, 3682141, 3682141, 3682141, 5457323, 3178695, 3276330, 2582582, 2356776]⟩,
⟨54848,119752020711,11337910177,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 136554239, 123422442, 123422442, 150733211, 107168382, 171537273, 171537273, 171537273, 171537273, 107168382, 107168382, 107168382, 107168382, 75156396, 123213798, 119726616, 149624264, 162860960],[3403513, 3403513, 3403513, 3403513, 3403513, 3172853, 3172853, 2849996, 3172853, 3172853, 2558735, 3682141, 2217237, 2217237, 2217237, 2217237, 3682141, 3682141, 3682141, 3682141, 5328834, 3178695, 3276330, 2577202, 2356776]⟩,
⟨50132,119727726151,8724993758,0,61995776,0,61995776,[97144739, 97144739, 97144739, 97144739, 97144739, 117372997, 117372997, 158717900, 117372997, 117372997, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168382, 107168382, 107168382, 72234675, 123213798, 123307301, 149057570, 163700836],[4081615, 4081615, 4081615, 4081615, 4081615, 3342228, 3342228, 2425769, 3342228, 3342228, 2739619, 3682141, 2385743, 2385743, 2385743, 2385743, 3682141, 3682141, 3682141, 3682141, 5557295, 3178695, 3176077, 2586639, 2342790]⟩,
⟨72374,130122532978,26168138512,0,61995776,0,61995776,[139266981, 139266981, 139266981, 139266981, 139266981, 141694079, 141694079, 190771607, 141694079, 141694079, 162952050, 123345315, 185442545, 170456466, 185442545, 185442545, 123345315, 123345315, 123345315, 123345315, 79056941, 132228094, 128485789, 150380809, 164796014],[2790425, 2790425, 2790425, 2790425, 2790425, 2737128, 2737128, 1984930, 2737128, 2737128, 2355259, 3175013, 2049293, 2230291, 2049293, 2049293, 3175013, 3175013, 3175013, 3175013, 5059024, 2944996, 3031088, 2564603, 2324552]⟩]
private theorem success : checkAll pk1_26_18_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_18_16_0 lg mn ≤ 118646110400178024 := by decide +kernel
theorem cert : Cert pk1_26_18_16_0 ![5000000000000,1490000000000,0,0] 118646110400178024 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_18_16_0 118646110400178024 ≤ 121187950493363536 := by decide +kernel
end pk1_26_18_16_0_v

namespace pk1_26_18_18_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54870994443,0,0,520726979],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1425895431312,5152920769,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![812771553948,4268229524,11680457273,466361643],
![0,78221248753,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1593119967577,390099699934,71735359356,569492371],
![4478572147332,0,0,1099012671],
![0,0,0,85480176],
![40230093928486,893917117122,21911785261,0],
![16133335159506,0,23134908324,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942322211839,119375151942,21542736465,462762907]
  | some i => match i.val with
    | 1 => ![440467445062,124239956609,18142761623,406520032]
    | 3 => ![415725217396,124239956609,18142761623,431777519]
    | 4 => ![415725217396,124239956609,18142761623,431777519]
    | 5 => ![757044017985,118432178890,18112754686,581903058]
    | 7 => ![990685640265,118432175890,18112754686,557984827]
    | 9 => ![742028791685,118432178890,18112754686,594729820]
    | 10 => ![828644019485,118485077794,18112754686,557984827]
    | 12 => ![663453411839,118432175890,18589701641,668068934]
    | 13 => ![1054245849665,118432175890,18112754686,557984827]
    | 15 => ![853301699345,118432175890,18112754686,557984827]
    | 16 => ![663453355985,118432175890,18112754686,668068934]
    | 17 => ![835221519565,118432175890,18112754686,557984827]
    | 18 => ![663453411839,118432175890,21010594937,668068934]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124239176606,18141685911,135946600,2863339,100334165,3946792,[61152837, 61152837, 61152837, 61152837, 61152837, 106664081, 106664081, 132206956, 106664081, 106664081, 133379109, 100960302, 151787973, 151787973, 151787973, 151787973, 100960302, 100960302, 100960302, 100960302, 67388104, 123213798, 119726616, 148117535, 162860960],[6596718, 6596718, 6596718, 6596718, 6596718, 3699675, 3699675, 2945460, 3699675, 3699675, 2919720, 3920324, 2541170, 2541170, 2541170, 2541170, 3920324, 3920324, 3920324, 3920324, 5970682, 3178695, 3276330, 2602293, 2356776]⟩,
⟨66736,124239176606,18141685911,128310011,3036009,94698049,4185042,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 132172037, 100046618, 150414303, 150414303, 150414303, 150414303, 100046618, 100046618, 100046618, 100046618, 67002779, 123213798, 119726616, 148042798, 162860960],[6952583, 6952583, 6952583, 6952583, 6952583, 3747436, 3747436, 2945460, 3747436, 3747436, 2946227, 3958947, 2564046, 2564046, 2564046, 2564046, 3958947, 3958947, 3958947, 3958947, 6005656, 3178695, 3276330, 2603537, 2356776]⟩,
⟨66736,124239176606,18141685911,128310011,3036009,94698049,4185042,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 132172037, 100046618, 150414303, 150414303, 150414303, 150414303, 100046618, 100046618, 100046618, 100046618, 67002779, 123213798, 119726616, 148042798, 162860960],[6952583, 6952583, 6952583, 6952583, 6952583, 3747436, 3747436, 2945460, 3747436, 3747436, 2946227, 3958947, 2564046, 2564046, 2564046, 2564046, 3958947, 3958947, 3958947, 3958947, 6005656, 3178695, 3276330, 2603537, 2356776]⟩,
⟨53888,118340783902,11118447612,0,61995776,0,61995776,[93462160, 93462160, 93462160, 93462160, 93462160, 118912827, 118912828, 132206956, 118912828, 118912828, 146146477, 107168382, 166317482, 166317482, 166317482, 166317482, 107168382, 107168382, 107168382, 107168382, 71463753, 123213799, 119726616, 148908043, 162860960],[4247463, 4247463, 4247463, 4247463, 4247463, 3299115, 3299115, 2945460, 3299115, 3299115, 2639355, 3682141, 2299216, 2299216, 2299216, 2299216, 3682141, 3682141, 3682141, 3682141, 5618663, 3178695, 3276330, 2589129, 2356776]⟩,
⟨49888,118340783902,9059154038,0,61995776,0,61995776,[122306794, 122306794, 122306794, 122306794, 122306794, 118912828, 118912828, 132206956, 118912828, 118912828, 157544737, 107168382, 170456466, 179288920, 179288920, 179288920, 107168382, 107168382, 107168382, 107168382, 75102349, 123213798, 119726616, 149613781, 162860960],[3204090, 3204090, 3204090, 3204090, 3204090, 3299115, 3299115, 2945460, 3299115, 3299115, 2445305, 3682141, 2230291, 2123615, 2123615, 2123615, 3682141, 3682141, 3682141, 3682141, 5332573, 3178695, 3276330, 2577376, 2356776]⟩,
⟨53272,118391284165,12213883387,0,61995776,0,61995776,[91608441, 91608441, 91608441, 91608441, 91608441, 120359971, 120359971, 132206956, 120359971, 120359971, 145413960, 107168382, 165483864, 165483864, 165483864, 165483864, 107168382, 107168382, 107168382, 107168382, 71229916, 123213799, 119726616, 148862688, 162860960],[4341089, 4341089, 4341089, 4341089, 4341089, 3258598, 3258598, 2945460, 3258598, 3258598, 2655441, 3682141, 2313098, 2313098, 2313098, 2313098, 3682141, 3682141, 3682141, 3682141, 5637277, 3178695, 3276330, 2589884, 2356776]⟩,
⟨58946,118461802737,14673607904,0,61995776,0,61995776,[102301664, 102301664, 102301664, 102301664, 102301664, 122380763, 122380764, 132206956, 122380764, 122380764, 149639500, 107168382, 170292609, 170292609, 170292609, 170292609, 107168382, 107168382, 107168382, 107168382, 72578809, 123213799, 119726616, 149124318, 162860960],[3863622, 3863622, 3863622, 3863622, 3863622, 3202019, 3202019, 2945460, 3202019, 3202019, 2576948, 3682141, 2233019, 2233019, 2233019, 2233019, 3682141, 3682141, 3682141, 3682141, 5529901, 3178695, 3276330, 2585527, 2356776]⟩,
⟨51784,118340783902,9481065867,0,61995776,0,61995776,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 135690864, 115997570, 115997570, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168383, 107168383, 107168383, 70006226, 123213798, 120289464, 148625343, 163343103],[4876411, 4876411, 4876411, 4876411, 4876411, 3380738, 3380738, 2868955, 3380738, 3380738, 2739619, 3682141, 2385743, 2385743, 2385743, 2385743, 3682141, 3682141, 3682141, 3682141, 5734687, 3178695, 3260572, 2593836, 2348747]⟩,
⟨46746,118340783902,7018349619,0,61995776,0,61995776,[130153744, 130153744, 130153744, 130153744, 130153744, 118912828, 118912828, 132206956, 118912828, 118912828, 160645542, 107168382, 182817695, 170456466, 182817695, 170456466, 107168382, 107168382, 107168382, 107168382, 76092199, 123213798, 119726616, 149805771, 162860960],[2990548, 2990548, 2990548, 2990548, 2990548, 3299115, 3299115, 2945460, 3299115, 3299115, 2393668, 3682141, 2080995, 2230291, 2080995, 2230291, 3682141, 3682141, 3682141, 3682141, 5264102, 3178695, 3276330, 2574179, 2356776]⟩,
⟨49416,118340783902,8902758459,0,61995776,0,61995776,[105345816, 105345816, 105345816, 105345816, 105345816, 118912828, 118912828, 132206956, 118912828, 118912828, 150842429, 107168382, 171661565, 171661565, 171661565, 170456466, 107168382, 107168382, 107168382, 107168382, 72962812, 123213798, 119726616, 149198799, 162860960],[3745510, 3745510, 3745510, 3745510, 3745510, 3299115, 3299115, 2945460, 3299115, 3299115, 2556916, 3682141, 2215736, 2215736, 2215736, 2230291, 3682141, 3682141, 3682141, 3682141, 5499333, 3178695, 3276330, 2584287, 2356776]⟩,
⟨48940,118340783902,9586790132,0,61995776,0,61995776,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 132206956, 115997570, 115997570, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168382, 107168382, 107168382, 70006226, 123213798, 119726616, 148625343, 162860960],[4876411, 4876411, 4876411, 4876411, 4876411, 3380738, 3380738, 2945460, 3380738, 3380738, 2739619, 3682141, 2385743, 2385743, 2385743, 2385743, 3682141, 3682141, 3682141, 3682141, 5734687, 3178695, 3276330, 2593836, 2356776]⟩,
⟨54848,118357724060,11648529116,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 119398267, 119398268, 132206956, 119398268, 119398268, 149960393, 107168382, 170657791, 170657791, 170657791, 170657791, 107168382, 107168382, 107168382, 107168382, 72681245, 123213798, 119726616, 149144186, 162860960],[3829294, 3829294, 3829294, 3829294, 3829294, 3285524, 3285524, 2945460, 3285524, 3285524, 2571604, 3682141, 2227859, 2227859, 2227859, 2227859, 3682141, 3682141, 3682141, 3682141, 5521746, 3178695, 3276330, 2585196, 2356776]⟩,
⟨50132,118340783902,9027497528,0,61995776,0,61995776,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 153361619, 115997570, 115997570, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168383, 107168383, 107168383, 70006226, 123213798, 123144291, 148625343, 163343103],[4876411, 4876411, 4876411, 4876411, 4876411, 3380738, 3380738, 2514965, 3380738, 3380738, 2739619, 3682141, 2385743, 2385743, 2385743, 2385743, 3682141, 3682141, 3682141, 3682141, 5734687, 3178695, 3180641, 2593836, 2348747]⟩,
⟨63174,119284487434,21541628628,0,61995776,0,61995776,[116335981, 116335981, 116335981, 116335981, 116335981, 131479951, 131479951, 157031717, 131479951, 131479951, 155185308, 117466338, 176603844, 176603844, 170456466, 176603844, 117466338, 117466338, 117466338, 117466338, 74349163, 124152366, 123737220, 149467694, 164040275],[3371263, 3371263, 3371263, 3371263, 3371263, 2961425, 2961425, 2453848, 2961425, 2961425, 2484596, 3339615, 2156044, 2156044, 2230291, 2156044, 3339615, 3339615, 3339615, 3339615, 5388975, 3152417, 3164040, 2579809, 2337137]⟩]
private theorem success : checkAll pk1_26_18_18_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_18_18_0 lg mn ≤ 110719368326587353 := by decide +kernel
theorem cert : Cert pk1_26_18_18_0 ![5000000000000,1490000000000,0,0] 110719368326587353 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_18_18_0 110719368326587353 ≤ 113153368549710765 := by decide +kernel
end pk1_26_18_18_0_v

namespace pk1_26_18_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54870994443,0,0,520726979],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5152920769,0,0],
![1425895431312,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![812771553948,4268229524,3896086241,466361643],
![0,78221248753,7784371032,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1593119967576,240064841817,71735359356,1668505042],
![4478572147332,150034858118,0,0],
![0,0,0,85480176],
![42317568607083,893917117122,51222463910,0],
![16790647291951,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942322200798,119375151941,21542736465,462762907]
  | some i => match i.val with
    | 1 => ![440467429086,124239956609,18142761623,406520032]
    | 3 => ![415725206355,124394699969,18142761623,431777519]
    | 4 => ![415725206355,124394698977,18142761623,431777519]
    | 5 => ![757044002009,118432175889,18112754661,581903058]
    | 7 => ![990685624289,118432175889,18112754661,557984827]
    | 9 => ![742028775709,118432175889,18112754661,594729820]
    | 10 => ![828644003509,118485077794,18112754661,557984827]
    | 12 => ![663453400798,118432178889,18589717775,668068934]
    | 13 => ![1054245833689,118432175889,18112754661,557984827]
    | 15 => ![853301683369,118432175889,18112754661,557984827]
    | 16 => ![663453340009,118432175889,18112754661,668068934]
    | 17 => ![835221503589,118432175889,18112754661,557984827]
    | 18 => ![663453400798,118432178889,21010611071,668068934]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124239176606,18141685911,135946600,2863339,100334165,3946792,[61152837, 61152837, 61152837, 61152837, 61152837, 106664081, 106664081, 132206956, 106664081, 106664081, 133379109, 100960302, 151787973, 151787973, 151787973, 151787973, 100960302, 100960302, 100960302, 100960302, 67388104, 123213798, 119726616, 154422962, 169722927],[6596718, 6596718, 6596718, 6596718, 6596718, 3699675, 3699675, 2945460, 3699675, 3699675, 2919720, 3920324, 2541170, 2541170, 2541170, 2541170, 3920324, 3920324, 3920324, 3920324, 5970682, 3178695, 3276330, 2497291, 2242506]⟩,
⟨66736,124239176606,18141685911,128310011,3036009,94698049,4185042,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 132172037, 100046618, 150414303, 150414303, 150414303, 150414303, 100046618, 100046618, 100046618, 100046618, 67002779, 123213798, 119726616, 154348225, 169722927],[6952583, 6952583, 6952583, 6952583, 6952583, 3747436, 3747436, 2945460, 3747436, 3747436, 2946227, 3958947, 2564046, 2564046, 2564046, 2564046, 3958947, 3958947, 3958947, 3958947, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨66736,124239176606,18141685911,128310011,3036009,94698049,4185042,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 132172037, 100046618, 150414303, 150414303, 150414303, 150414303, 100046618, 100046618, 100046618, 100046618, 67002778, 123213798, 119726616, 154348225, 169722927],[6952583, 6952583, 6952583, 6952583, 6952583, 3747436, 3747436, 2945460, 3747436, 3747436, 2946227, 3958947, 2564046, 2564046, 2564046, 2564046, 3958947, 3958947, 3958947, 3958947, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨53888,118340783902,11118447612,0,61995776,0,61995776,[93462160, 93462160, 93462160, 93462160, 93462160, 118912827, 118912828, 132206956, 118912828, 118912828, 146146477, 107168382, 166317482, 166317482, 166317482, 166317482, 107168382, 107168382, 107168382, 107168382, 71463753, 123213798, 119726616, 155213470, 169722927],[4247463, 4247463, 4247463, 4247463, 4247463, 3299115, 3299115, 2945460, 3299115, 3299115, 2639355, 3682141, 2299216, 2299216, 2299216, 2299216, 3682141, 3682141, 3682141, 3682141, 5618663, 3178695, 3276330, 2484127, 2242506]⟩,
⟨49888,118340783902,9059154038,0,61995776,0,61995776,[122306794, 122306794, 122306794, 122306794, 122306794, 118912828, 118912828, 132206956, 118912828, 118912828, 157544737, 107168382, 179288920, 179288920, 179288920, 179288920, 107168382, 107168382, 107168382, 107168382, 75102349, 123213798, 119726616, 155919208, 169722927],[3204090, 3204090, 3204090, 3204090, 3204090, 3299115, 3299115, 2945460, 3299115, 3299115, 2445305, 3682141, 2123615, 2123615, 2123615, 2123615, 3682141, 3682141, 3682141, 3682141, 5332573, 3178695, 3276330, 2472374, 2242506]⟩,
⟨53272,118391284165,12213883387,0,61995776,0,61995776,[91608441, 91608441, 91608441, 91608441, 91608441, 120359971, 120359971, 132206956, 120359971, 120359971, 145413960, 107168382, 165483864, 165483864, 165483864, 165483864, 107168382, 107168382, 107168382, 107168382, 71229916, 123213798, 119726616, 155168115, 169722927],[4341089, 4341089, 4341089, 4341089, 4341089, 3258598, 3258598, 2945460, 3258598, 3258598, 2655441, 3682141, 2313098, 2313098, 2313098, 2313098, 3682141, 3682141, 3682141, 3682141, 5637277, 3178695, 3276330, 2484882, 2242506]⟩,
⟨58946,118461802737,14673607904,0,61995776,0,61995776,[102301664, 102301664, 102301664, 102301664, 102301664, 122380763, 122380764, 132206956, 122380763, 122380763, 149639500, 107168382, 170292609, 170292609, 170292609, 170292609, 107168382, 107168382, 107168382, 107168382, 72578809, 123213798, 119726616, 155429745, 169722927],[3863622, 3863622, 3863622, 3863622, 3863622, 3202019, 3202019, 2945460, 3202019, 3202019, 2576948, 3682141, 2233019, 2233019, 2233019, 2233019, 3682141, 3682141, 3682141, 3682141, 5529901, 3178695, 3276330, 2480525, 2242506]⟩,
⟨51784,118340783902,9481065867,0,61995776,0,61995776,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 135690864, 115997570, 115997570, 141580632, 107168383, 161121463, 161121463, 161121463, 161121463, 107168382, 107168382, 107168382, 107168382, 70006226, 123213799, 120289464, 154930770, 170205070],[4876411, 4876411, 4876411, 4876411, 4876411, 3380738, 3380738, 2868955, 3380738, 3380738, 2739619, 3682141, 2385743, 2385743, 2385743, 2385743, 3682141, 3682141, 3682141, 3682141, 5734687, 3178695, 3260572, 2488834, 2234477]⟩,
⟨46746,118340783902,7018349619,0,61995776,0,61995776,[130153744, 130153744, 130153744, 130153744, 130153744, 118912828, 118912828, 132206956, 118912828, 118912828, 160645542, 107168382, 170456466, 170456466, 182817695, 182817695, 107168382, 107168382, 107168382, 107168382, 76092199, 123213798, 119726616, 156111198, 169722927],[2990548, 2990548, 2990548, 2990548, 2990548, 3299115, 3299115, 2945460, 3299115, 3299115, 2393668, 3682141, 2230291, 2230291, 2080995, 2080995, 3682141, 3682141, 3682141, 3682141, 5264102, 3178695, 3276330, 2469177, 2242506]⟩,
⟨49416,118340783902,8902758459,0,61995776,0,61995776,[105345816, 105345816, 105345816, 105345816, 105345816, 118912828, 118912828, 132206956, 118912828, 118912828, 150842429, 107168382, 171661565, 171661565, 171661565, 171661565, 107168382, 107168382, 107168382, 107168382, 72962812, 123213798, 119726616, 155504226, 169722927],[3745510, 3745510, 3745510, 3745510, 3745510, 3299115, 3299115, 2945460, 3299115, 3299115, 2556916, 3682141, 2215736, 2215736, 2215736, 2215736, 3682141, 3682141, 3682141, 3682141, 5499333, 3178695, 3276330, 2479285, 2242506]⟩,
⟨48940,118340783902,9586790132,0,61995776,0,61995776,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 132206956, 115997570, 115997570, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168382, 107168382, 107168382, 70006226, 123213798, 119726616, 154930770, 169722927],[4876411, 4876411, 4876411, 4876411, 4876411, 3380738, 3380738, 2945460, 3380738, 3380738, 2739619, 3682141, 2385743, 2385743, 2385743, 2385743, 3682141, 3682141, 3682141, 3682141, 5734687, 3178695, 3276330, 2488834, 2242506]⟩,
⟨54848,118357724060,11648529116,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 119398267, 119398268, 132206956, 119398268, 119398268, 149960393, 107168382, 170657791, 170657791, 170657791, 170657791, 107168382, 107168382, 107168382, 107168382, 72681245, 123213798, 119726616, 155449613, 169722927],[3829294, 3829294, 3829294, 3829294, 3829294, 3285524, 3285524, 2945460, 3285524, 3285524, 2571604, 3682141, 2227859, 2227859, 2227859, 2227859, 3682141, 3682141, 3682141, 3682141, 5521746, 3178695, 3276330, 2480194, 2242506]⟩,
⟨50132,118340783902,9027497528,0,61995776,0,61995776,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 153361619, 115997570, 115997570, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168383, 107168382, 107168382, 70006226, 123213799, 123144291, 154930770, 170205070],[4876411, 4876411, 4876411, 4876411, 4876411, 3380738, 3380738, 2514965, 3380738, 3380738, 2739619, 3682141, 2385743, 2385743, 2385743, 2385743, 3682141, 3682141, 3682141, 3682141, 5734687, 3178695, 3180641, 2488834, 2234477]⟩,
⟨63174,119284487434,21541628628,0,61995776,0,61995776,[116335981, 116335981, 116335981, 116335981, 116335981, 131479951, 131479951, 157031717, 131479951, 131479951, 155185308, 117466338, 176603844, 176603844, 176603844, 176603844, 117466338, 117466338, 117466338, 117466338, 74349163, 124152366, 123737220, 155773121, 170902242],[3371263, 3371263, 3371263, 3371263, 3371263, 2961425, 2961425, 2453848, 2961425, 2961425, 2484596, 3339615, 2156044, 2156044, 2156044, 2156044, 3339615, 3339615, 3339615, 3339615, 5388975, 3152417, 3164040, 2474807, 2224907]⟩]
private theorem success : checkAll pk1_26_18_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_18_2_0 lg mn ≤ 112735074527659155 := by decide +kernel
theorem cert : Cert pk1_26_18_2_0 ![5000000000000,1490000000000,0,0] 112735074527659155 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_18_2_0 112735074527659155 ≤ 115169074750782567 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54870994443,0,0,520726979],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1425895431312,20808512907,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6214515966,8431400661,489289733],
![0,35321764629,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1978928082588,307539226233,59244022212,2001447135],
![3490506966796,109616332762,0,0],
![43732597226555,0,0,160543992],
![0,706380171418,66962857667,0],
![16790647291951,201499607228,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942322200798,109307657228,23469792501,462936844]
  | some i => match i.val with
    | 1 => ![440467429086,124239956609,18142761623,406520032]
    | 3 => ![415725206355,124239956609,18142761623,431777519]
    | 4 => ![415725206355,124239956609,18142761623,431777519]
    | 5 => ![757044002009,102794157999,18112754660,665825932]
    | 7 => ![990685624289,102728990971,18112754660,665825932]
    | 9 => ![742028775709,102820039883,18112754660,665825932]
    | 10 => ![828644003509,102829485117,18139372130,665825932]
    | 12 => ![663453400798,102865173125,18589717851,668068934]
    | 13 => ![1033982313209,102728990971,18112754660,665825932]
    | 15 => ![837230375669,102728990971,18112754660,665825932]
    | 16 => ![634772619029,104034259557,18112754660,699626062]
    | 17 => ![835221503589,102811058483,18112754660,665825932]
    | 18 => ![651983400798,102952253745,21136806267,679606800]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124239176606,18141685911,135946600,2863339,100334165,3946792,[61152837, 61152837, 61152837, 61152837, 61152837, 106664081, 106664081, 132206956, 106664081, 106664081, 93727848, 95481128, 106664081, 106664081, 106664081, 106664081, 95481128, 95481128, 95481128, 95481128, 60738826, 103705392, 101164830, 154422962, 169722927],[6596718, 6596718, 6596718, 6596718, 6596718, 3699675, 3699675, 2945460, 3699675, 3699675, 4234044, 4151940, 3699675, 3699675, 3699675, 3699675, 4151940, 4151940, 4151940, 4151940, 6644448, 3804283, 3911678, 2497291, 2242506]⟩,
⟨66736,124239176606,18141685911,128310011,3036009,94698049,4185042,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 92520776, 95481128, 105290410, 105290410, 105290410, 105290410, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 101164830, 154348225, 169722927],[6952583, 6952583, 6952583, 6952583, 6952583, 3747436, 3747436, 2945460, 3747436, 3747436, 4295009, 4151940, 3747436, 3747436, 3747436, 3747436, 4151940, 4151940, 4151940, 4151940, 6688871, 3818959, 3911678, 2498535, 2242506]⟩,
⟨66736,124239176606,18141685911,128310011,3036009,94698049,4185042,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 92520776, 95481128, 105290410, 105290410, 105290410, 105290410, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 101164830, 154348225, 169722927],[6952583, 6952583, 6952583, 6952583, 6952583, 3747436, 3747436, 2945460, 3747436, 3747436, 4295009, 4151940, 3747436, 3747436, 3747436, 3747436, 4151940, 4151940, 4151940, 4151940, 6688871, 3818959, 3911678, 2498535, 2242506]⟩,
⟨53888,102685191764,14591395698,0,61995776,0,61995776,[93462160, 93462160, 93462160, 93462160, 93462160, 118912827, 118912828, 132206956, 118912828, 118912828, 106495216, 95481128, 121193590, 121193590, 121193590, 121193590, 95481128, 95481128, 95481128, 95481128, 64814475, 104061750, 101164830, 155213470, 169722927],[4247463, 4247463, 4247463, 4247463, 4247463, 3299115, 3299115, 2945460, 3299115, 3299115, 3705546, 4151940, 3235258, 3235258, 3235258, 3235258, 4151940, 4151940, 4151940, 4151940, 6213150, 3790156, 3911678, 2484127, 2242506]⟩,
⟨49888,102619868862,12465061007,0,61995776,0,61995776,[122306794, 122306794, 122306794, 122306794, 122306794, 117040923, 117040924, 132206956, 117040924, 117040924, 117893476, 95481128, 134165027, 134165027, 134165027, 134165027, 95481128, 95481128, 95481128, 95481128, 68453071, 103936882, 101164830, 155919208, 169722927],[3204090, 3204090, 3204090, 3204090, 3204090, 3351526, 3351526, 2945460, 3351526, 3351526, 3327655, 4151940, 2902462, 2902462, 2902462, 2902462, 4151940, 4151940, 4151940, 4151940, 5874019, 3794498, 3911678, 2472374, 2242506]⟩,
⟨53272,102735692027,15514284278,0,61995776,0,61995776,[91608441, 91608441, 91608441, 91608441, 91608441, 120359971, 120359971, 132206956, 120359971, 120359971, 105762699, 95481128, 120359971, 120359971, 120359971, 120359971, 95481128, 95481128, 95481128, 95481128, 64580638, 104111379, 101164830, 155168115, 169722927],[4341089, 4341089, 4341089, 4341089, 4341089, 3258598, 3258598, 2945460, 3258598, 3258598, 3731015, 4151940, 3258598, 3258598, 3258598, 3258598, 4151940, 4151940, 4151940, 4151940, 6237156, 3788430, 3911678, 2484882, 2242506]⟩,
⟨58946,102806210599,18138325774,0,61995776,0,61995776,[102301664, 102301664, 102301664, 102301664, 102301664, 122380763, 122380763, 132206956, 122380763, 122380763, 109988239, 95481128, 125168716, 125168716, 125168716, 125168716, 95481128, 95481128, 95481128, 95481128, 65929531, 104111379, 101164830, 155429745, 169722927],[3863622, 3863622, 3863622, 3863622, 3863622, 3202019, 3202019, 2945460, 3202019, 3202019, 3584097, 4151940, 3123960, 3123960, 3123960, 3123960, 4151940, 4151940, 4151940, 4151940, 6103071, 3788430, 3911678, 2480525, 2242506]⟩,
⟨51784,102619868862,12988736909,0,61995776,0,61995776,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 135690864, 115997570, 115997570, 101929371, 95481128, 115997570, 115997570, 115997570, 115997570, 95481128, 95481128, 95481128, 95481128, 63356948, 103936882, 101727679, 154930770, 170205070],[4876411, 4876411, 4876411, 4876411, 4876411, 3380738, 3380738, 2868955, 3380738, 3380738, 3879359, 4151940, 3380738, 3380738, 3380738, 3380738, 4151940, 4151940, 4151940, 4151940, 6362781, 3794498, 3887885, 2488834, 2234477]⟩,
⟨46746,102619868862,10407625425,0,61995776,0,61995776,[127652063, 127652063, 127652063, 127652063, 127652063, 117040923, 117040923, 132206956, 117040923, 117040923, 120005715, 95481128, 136568795, 136568795, 136568795, 136568795, 95481128, 95481128, 95481128, 95481128, 69127348, 103936882, 101164830, 156049990, 169722927],[3054431, 3054431, 3054431, 3054431, 3054431, 3351526, 3351526, 2945460, 3351526, 3351526, 3268516, 4151940, 2849676, 2849676, 2849676, 2849676, 4151940, 4151940, 4151940, 4151940, 5812818, 3794498, 3911678, 2470196, 2242506]⟩,
⟨49416,102619868862,12289029415,0,61995776,0,61995776,[103361724, 103361724, 103361724, 103361724, 103361724, 117040923, 117040923, 132206956, 117040923, 117040923, 110407133, 95481128, 125645425, 125645425, 125645425, 125645425, 95481128, 95481128, 95481128, 95481128, 66063252, 103936882, 101164830, 155455681, 169722927],[3818811, 3818811, 3818811, 3818811, 3818811, 3351526, 3351526, 2945460, 3351526, 3351526, 3569532, 4151940, 3110613, 3110613, 3110613, 3110613, 4151940, 4151940, 4151940, 4151940, 6090933, 3794498, 3911678, 2480093, 2242506]⟩,
⟨48940,102935689927,12791219395,0,61995776,0,61995776,[78366912, 78366912, 78366912, 78366912, 78366912, 114405254, 114405254, 132206956, 114405254, 114405254, 100530170, 95481128, 114405254, 114405254, 114405254, 114405254, 95481128, 95481128, 95481128, 95481128, 62910290, 104111379, 101164830, 154844137, 169722927],[5106755, 5106755, 5106755, 5106755, 5106755, 3430520, 3430520, 2945460, 3430520, 3430520, 3938506, 4151940, 3430520, 3430520, 3430520, 3430520, 4151940, 4151940, 4151940, 4151940, 6408635, 3788430, 3911678, 2490277, 2242506]⟩,
⟨54848,102702131922,15136254208,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 119398267, 119398268, 132206956, 119398268, 119398268, 110309131, 95481128, 125533898, 125533898, 125533898, 125533898, 95481128, 95481128, 95481128, 95481128, 66031967, 104094132, 101164830, 155449613, 169722927],[3829294, 3829294, 3829294, 3829294, 3829294, 3285524, 3285524, 2945460, 3285524, 3285524, 3572939, 4151940, 3113736, 3113736, 3113736, 3113736, 4151940, 4151940, 4151940, 4151940, 6093773, 3789030, 3911678, 2480194, 2242506]⟩,
⟨50132,102619868862,12456361315,0,61995776,0,61995776,[80491693, 80491693, 80491693, 80491693, 80491693, 115360768, 115360768, 154282749, 115360768, 115360768, 101369800, 95481128, 115360768, 115360768, 115360768, 115360768, 95481128, 95481128, 95481128, 95481128, 63178320, 103936882, 104731321, 154896123, 170176395],[4960629, 4960629, 4960629, 4960629, 4960629, 3398567, 3398567, 2499626, 3398567, 3398567, 3903013, 4151940, 3398567, 3398567, 3398567, 3398567, 4151940, 4151940, 4151940, 4151940, 6381119, 3794498, 3766876, 2489411, 2234955]⟩,
⟨63174,109284288597,23468684664,0,61995776,0,61995776,[116335981, 116335981, 116335981, 116335981, 116335981, 131479951, 131479951, 171097819, 131479951, 131479951, 115534047, 114646770, 131479951, 131479951, 131479951, 131479951, 114646770, 114646770, 114646770, 114646770, 67699885, 109977436, 107447906, 155773121, 170902242],[3371263, 3371263, 3371263, 3371263, 3371263, 2961425, 2961425, 2222545, 2961425, 2961425, 3393716, 3422123, 2961425, 2961425, 2961425, 2961425, 3422123, 3422123, 3422123, 3422123, 5942383, 3584472, 3672422, 2474807, 2224907]⟩]
private theorem success : checkAll pk1_26_26_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_26_10_0 lg mn ≤ 108679233888662688 := by decide +kernel
theorem cert : Cert pk1_26_26_10_0 ![5000000000000,1490000000000,0,0] 108679233888662688 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_26_10_0 108679233888662688 ≤ 111113234111786100 := by decide +kernel
end pk1_26_26_10_0_v

namespace pk1_26_26_18_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54870994443,0,0,520726979],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8846025171,0,0],
![1425895431312,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![189031290708,3579024863,0,0],
![0,60849837130,10179120497,493373965],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2050439935632,400368021502,66850788420,1789103468],
![4092688924308,0,0,0],
![0,0,0,103990667],
![40782397446694,715954468482,28297692973,0],
![16133335159506,185754943357,23134908324,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942322211840,117043650382,21993006434,462830164]
  | some i => match i.val with
    | 1 => ![440467445063,124239956609,18142761623,406520032]
    | 3 => ![415725217397,124239956609,18142761623,431777519]
    | 4 => ![415725217397,124239956609,18142761623,431777519]
    | 5 => ![757044017986,114745283948,18112754686,587753284]
    | 7 => ![990685640266,114745283948,18112754686,587753284]
    | 9 => ![742028791686,114745283948,18112754686,594729820]
    | 10 => ![828644019486,114791972853,18112754686,587753284]
    | 12 => ![663453411840,114994001012,18589701257,668068934]
    | 13 => ![1054245849666,114745283948,18112754686,587753284]
    | 15 => ![853301699346,114745283948,18112754686,587753284]
    | 16 => ![663453355986,114994001012,18112754686,668068934]
    | 17 => ![835221519566,114745283948,18112754686,587753284]
    | 18 => ![663453411840,114994001012,20637101433,668068934]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124239176606,18141685911,135946600,2863339,100334165,3946792,[61152837, 61152837, 61152837, 61152837, 61152837, 106664081, 106664081, 132206956, 106664081, 106664081, 102949786, 94258742, 117158822, 117158822, 117158822, 117158822, 94258742, 94258742, 94258742, 94258742, 64796372, 115463910, 112196064, 148117535, 162860960],[6596718, 6596718, 6596718, 6596718, 6596718, 3699675, 3699675, 2945460, 3699675, 3699675, 3836224, 4207230, 3348225, 3348225, 3348225, 3348225, 4207230, 4207230, 4207230, 4207230, 6215008, 3395679, 3507332, 2602293, 2356776]⟩,
⟨66736,124239176606,18141685911,128310011,3036009,94698049,4185042,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 101742714, 93153572, 115785152, 115785152, 115785152, 115785152, 93153572, 93153572, 93153572, 93153572, 64411046, 115463910, 112196064, 148042798, 162860960],[6952583, 6952583, 6952583, 6952583, 6952583, 3747436, 3747436, 2945460, 3747436, 3747436, 3887250, 4263049, 3386685, 3386685, 3386685, 3386685, 4263049, 4263049, 4263049, 4263049, 6254566, 3395679, 3507332, 2603537, 2356776]⟩,
⟨66736,124239176606,18141685911,128310011,3036009,94698049,4185042,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 101742714, 93153572, 115785152, 115785152, 115785152, 115785152, 93153572, 93153572, 93153572, 93153572, 64411046, 115463910, 112196064, 148042798, 162860960],[6952583, 6952583, 6952583, 6952583, 6952583, 3747436, 3747436, 2945460, 3747436, 3747436, 3887250, 4263049, 3386685, 3386685, 3386685, 3386685, 4263049, 4263049, 4263049, 4263049, 6254566, 3395679, 3507332, 2603537, 2356776]⟩,
⟨53888,114647679500,11937705022,0,61995776,0,61995776,[93462160, 93462160, 93462160, 93462160, 93462160, 118912827, 118912828, 132206956, 118912828, 118912828, 115717154, 101767890, 131688332, 131688332, 131688332, 131688332, 101767891, 101767890, 101767890, 101767890, 68872021, 115463910, 112196064, 148908043, 162860960],[4247463, 4247463, 4247463, 4247463, 4247463, 3299115, 3299115, 2945460, 3299115, 3299115, 3388589, 3886185, 2956849, 2956849, 2956849, 2956849, 3886185, 3886185, 3886185, 3886185, 5835993, 3395679, 3507332, 2589129, 2356776]⟩,
⟨49888,114647679500,9859258230,0,61995776,0,61995776,[122306794, 122306794, 122306794, 122306794, 122306794, 118912828, 118912828, 132206956, 118912828, 118912828, 127115414, 101767890, 144659769, 144659769, 144659769, 144659769, 101767890, 101767890, 101767890, 101767890, 72510617, 115463910, 112196064, 149613781, 162860960],[3204090, 3204090, 3204090, 3204090, 3204090, 3299115, 3299115, 2945460, 3299115, 3299115, 3069456, 3886185, 2672002, 2672002, 2672002, 2672002, 3886185, 3886185, 3886185, 3886185, 5535329, 3395679, 3507332, 2577376, 2356776]⟩,
⟨53272,114698179763,12992437462,0,61995776,0,61995776,[91608441, 91608441, 91608441, 91608441, 91608441, 120359971, 120359971, 132206956, 120359971, 120359971, 114984637, 101767890, 130854713, 130854713, 130854713, 130854713, 101767890, 101767890, 101767890, 101767890, 68638184, 115463910, 112196064, 148862688, 162860960],[4341089, 4341089, 4341089, 4341089, 4341089, 3258598, 3258598, 2945460, 3258598, 3258598, 3410376, 3886185, 2975155, 2975155, 2975155, 2975155, 3886185, 3886185, 3886185, 3886185, 5857217, 3395679, 3507332, 2589884, 2356776]⟩,
⟨58946,114768698335,15490923832,0,61995776,0,61995776,[102301664, 102301664, 102301664, 102301664, 102301664, 122380763, 122380763, 132206956, 122380763, 122380763, 119210177, 101767890, 135663458, 135663458, 135663458, 135663458, 101767890, 101767890, 101767890, 101767890, 69987077, 115463910, 112196064, 149124318, 162860960],[3863622, 3863622, 3863622, 3863622, 3863622, 3202019, 3202019, 2945460, 3202019, 3202019, 3290790, 3886185, 2869557, 2869557, 2869557, 2869557, 3886185, 3886185, 3886185, 3886185, 5736211, 3395679, 3507332, 2585527, 2356776]⟩,
⟨51784,114647679500,10305076132,0,61995776,0,61995776,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 135690864, 115997570, 115997570, 111151309, 101767890, 126492312, 126492312, 126492312, 126492312, 101767891, 101767891, 101767891, 101767891, 67414494, 115463910, 112758912, 148625343, 163343103],[4876411, 4876411, 4876411, 4876411, 4876411, 3380738, 3380738, 2868955, 3380738, 3380738, 3543657, 3886185, 3086902, 3086902, 3086902, 3086902, 3886185, 3886185, 3886185, 3886185, 5968287, 3395679, 3487762, 2593836, 2348747]⟩,
⟨46746,114647679500,7814546874,0,61995776,0,61995776,[130153744, 130153744, 130153744, 130153744, 130153744, 118912828, 118912828, 132206956, 118912828, 118912828, 130216219, 101767890, 148188544, 148188544, 148188544, 148188544, 101767890, 101767890, 101767890, 101767890, 73500467, 115463910, 112196064, 149805771, 162860960],[2990548, 2990548, 2990548, 2990548, 2990548, 3299115, 3299115, 2945460, 3299115, 3299115, 2989176, 3886185, 2601110, 2601110, 2601110, 2601110, 3886185, 3886185, 3886185, 3886185, 5456534, 3395679, 3507332, 2574179, 2356776]⟩,
⟨49416,114647679500,9698249825,0,61995776,0,61995776,[105345816, 105345816, 105345816, 105345816, 105345816, 118912827, 118912827, 132206956, 118912827, 118912827, 120413106, 101767890, 137032414, 137032414, 137032414, 137032414, 101767890, 101767890, 101767890, 101767890, 70371080, 115463910, 112196064, 149198799, 162860960],[3745510, 3745510, 3745510, 3745510, 3745510, 3299115, 3299115, 2945460, 3299115, 3299115, 3257110, 3886185, 2839495, 2839495, 2839495, 2839495, 3886185, 3886185, 3886185, 3886185, 5705643, 3395679, 3507332, 2584287, 2356776]⟩,
⟨48940,114647679500,10354996534,0,61995776,0,61995776,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 132206956, 115997570, 115997570, 111151309, 101767890, 126492312, 126492312, 126492312, 126492312, 101767890, 101767890, 101767890, 101767890, 67414494, 115463910, 112196064, 148625343, 162860960],[4876411, 4876411, 4876411, 4876411, 4876411, 3380738, 3380738, 2945460, 3380738, 3380738, 3543657, 3886185, 3086902, 3086902, 3086902, 3086902, 3886185, 3886185, 3886185, 3886185, 5968287, 3395679, 3507332, 2593836, 2356776]⟩,
⟨54848,114664619657,12471272375,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 119398267, 119398268, 132206956, 119398268, 119398268, 119531070, 101767890, 136028640, 136028640, 136028640, 136028640, 101767890, 101767890, 101767890, 101767890, 70089513, 115463910, 112196064, 149144186, 162860960],[3829294, 3829294, 3829294, 3829294, 3829294, 3285524, 3285524, 2945460, 3285524, 3285524, 3281805, 3886185, 2861538, 2861538, 2861538, 2861538, 3886185, 3886185, 3886185, 3886185, 5728057, 3395679, 3507332, 2585196, 2356776]⟩,
⟨50132,114647679500,9832994658,0,61995776,0,61995776,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 150635389, 115997570, 115997570, 111151309, 101767890, 126492312, 126492312, 126492312, 126492312, 101767891, 101767891, 101767891, 101767891, 67414494, 115463910, 115173299, 148625343, 163343103],[4876411, 4876411, 4876411, 4876411, 4876411, 3380738, 3380738, 2560364, 3380738, 3380738, 3543657, 3886185, 3086902, 3086902, 3086902, 3086902, 3886185, 3886185, 3886185, 3886185, 5968287, 3395679, 3403816, 2593836, 2348747]⟩,
⟨63174,116947871823,21991898597,0,61995776,0,61995776,[116335981, 116335981, 116335981, 116335981, 116335981, 131479951, 131479951, 160318359, 131479951, 131479951, 124755985, 114224057, 141974693, 141974693, 141974693, 141974693, 114224057, 114224057, 114224057, 114224057, 71757431, 117751585, 116737647, 149467694, 164040275],[3371263, 3371263, 3371263, 3371263, 3371263, 2961425, 2961425, 2399117, 2961425, 2961425, 3135516, 3436820, 2730965, 2730965, 2730965, 2730965, 3436820, 3436820, 3436820, 3436820, 5595285, 3331628, 3360017, 2579809, 2337137]⟩]
private theorem success : checkAll pk1_26_26_18_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_26_18_0 lg mn ≤ 108779125061748680 := by decide +kernel
theorem cert : Cert pk1_26_26_18_0 ![5000000000000,1490000000000,0,0] 108779125061748680 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_26_18_0 108779125061748680 ≤ 111213125284872092 := by decide +kernel
end pk1_26_26_18_0_v

namespace pk1_26_26_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258630296743,0,0,418418387],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1071147661835,3105037647,0,28689754],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41478442260,8105930025,477881262],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2129916549766,417162124691,0,2188215184],
![3490506966796,0,58623408160,0],
![0,0,0,0],
![41645122547958,721165092718,61407701393,0],
![16133335159506,186708120231,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448377232245,131088656751,25988705936,382493992]
  | some i => match i.val with
    | 1 => ![440467445062,122957031264,18468232258,406520032]
    | 3 => ![415725217396,123144658904,18468232258,432399505]
    | 4 => ![415725217396,123144658904,18468232258,432399505]
    | 5 => ![1139397941065,120544948872,18438225322,648555168]
    | 7 => ![1311578274345,120490951496,18438225322,648555168]
    | 9 => ![1159483682325,120583628427,18438225322,648555168]
    | 10 => ![1205658606885,120678187957,18708332422,637136848]
    | 12 => ![1041109206605,120490245628,20251115957,647669574]
    | 13 => ![1375855890765,120490951496,18438225322,648555168]
    | 15 => ![1108680207905,120490951496,18438225322,648555168]
    | 16 => ![1103763966905,120490951496,18438225322,648555168]
    | 17 => ![1197915444545,120569087366,18438225322,648555168]
    | 18 => ![1007095514139,120618932684,24510276517,647669574]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,122797012397,18467156546,135946600,2863339,100334165,3946792,[67220893, 67220893, 67220893, 67220893, 67220893, 98281421, 98281421, 132901272, 98281421, 98281421, 86361838, 95481128, 98281421, 98281421, 98281421, 98281421, 95481128, 95481128, 95481128, 95481128, 60738826, 103358207, 100432974, 148117535, 162860960],[5985859, 5985859, 5985859, 5985859, 5985859, 4033566, 4033566, 2930213, 4033566, 4033566, 4611510, 4151940, 4033566, 4033566, 4033566, 4033566, 4151940, 4151940, 4151940, 4151940, 6644448, 3818959, 3942615, 2602293, 2356776]⟩,
⟨66736,122797012397,18467156546,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 96907750, 96907750, 131043724, 96907750, 96907750, 85154766, 95481128, 96907750, 96907750, 96907750, 96907750, 95481128, 95481128, 95481128, 95481128, 60353500, 103358207, 100432974, 148042798, 162860960],[6210345, 6210345, 6210345, 6210345, 6210345, 4091633, 4091633, 2971004, 4091633, 4091633, 4683299, 4151940, 4091633, 4091633, 4091633, 4091633, 4151940, 4151940, 4151940, 4151940, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,122797012397,18467156546,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 96907750, 96907750, 131043724, 96907750, 96907750, 85154766, 95481128, 96907750, 96907750, 96907750, 96907750, 95481128, 95481128, 95481128, 95481128, 60353501, 103358206, 100432974, 148042798, 162860960],[6210345, 6210345, 6210345, 6210345, 6210345, 4091633, 4091633, 2971004, 4091633, 4091633, 4683299, 4151940, 4091633, 4091633, 4091633, 4091633, 4151940, 4151940, 4151940, 4151940, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨53888,120521742216,10634636145,0,61995776,0,61995776,[109557461, 109557461, 109557461, 109557461, 109557461, 122726252, 122726253, 134582654, 122726253, 122726253, 107841997, 95481128, 122726252, 122726252, 122726252, 122726252, 95481128, 95481128, 95481128, 95481128, 67595805, 103358207, 100432974, 149447506, 162860960],[3599074, 3599074, 3599074, 3599074, 3599074, 3192346, 3192345, 2893291, 3192345, 3192345, 3658720, 4151940, 3192346, 3192346, 3192346, 3192346, 4151940, 4151940, 4151940, 4151940, 5951830, 3818959, 3942615, 2580145, 2356776]⟩,
⟨49888,120381182456,8617105491,0,61995776,0,61995776,[126113253, 126113253, 126113253, 126113253, 126113253, 118698348, 118698349, 134582654, 118698349, 118698349, 116241853, 95481128, 132285448, 132285448, 132285448, 132285448, 95481128, 95481128, 95481128, 95481128, 70277239, 103358207, 100432974, 149967594, 162860960],[3097515, 3097515, 3097515, 3097515, 3097515, 3305120, 3305120, 2893291, 3305120, 3305120, 3373898, 4151940, 2943736, 2943736, 2943736, 2943736, 4151940, 4151940, 4151940, 4151940, 5713113, 3818959, 3942615, 2571484, 2356776]⟩,
⟨53272,120560656003,11756551803,0,61995776,0,61995776,[111488763, 111488763, 111488763, 111488763, 111488763, 123841372, 123841373, 134582654, 123841373, 123841373, 108821875, 95481128, 123841372, 123841372, 123841372, 123841372, 95481128, 95481128, 95481128, 95481128, 67908605, 103358207, 100432974, 149508177, 162860960],[3531924, 3531924, 3531924, 3531924, 3531924, 3161124, 3161124, 2893291, 3161124, 3161124, 3624650, 4151940, 3161124, 3161124, 3161124, 3161124, 4151940, 4151940, 4151940, 4151940, 5923438, 3818959, 3942615, 2579135, 2356776]⟩,
⟨58946,120650115454,14189315384,0,61995776,0,61995776,[115928660, 115928660, 115928660, 115928660, 115928660, 126404937, 126404937, 136554239, 126404937, 126404937, 111074531, 96452737, 126404937, 126404937, 126404937, 126404937, 96452737, 96452737, 96452737, 96452737, 68627707, 103686006, 100751497, 149647653, 163161079],[3382667, 3382667, 3382667, 3382667, 3382667, 3089348, 3089348, 2849996, 3089348, 3089348, 3546327, 4110868, 3089348, 3089348, 3089348, 3089348, 4110868, 4110868, 4110868, 4110868, 5858168, 3805103, 3929150, 2576812, 2351778]⟩,
⟨51784,120381182456,9025809484,0,61995776,0,61995776,[100106606, 100106606, 100106606, 100106606, 100106606, 117269396, 117269396, 147817977, 117269396, 117269396, 103046950, 95481128, 117269396, 117269396, 117269396, 117269396, 95481128, 95481128, 95481128, 95481128, 66065112, 103949432, 102571228, 149150615, 163777844],[3956411, 3956411, 3956411, 3956411, 3956411, 3345129, 3345129, 2607281, 3345129, 3345129, 3832117, 4151940, 3345129, 3345129, 3345129, 3345129, 4151940, 4151940, 4151940, 4151940, 6090765, 3794061, 3852227, 2585089, 2341507]⟩,
⟨46746,120381182456,6578459610,0,61995776,0,61995776,[132293795, 132293795, 132293795, 132293795, 132293795, 118698349, 118698349, 134582654, 118698349, 118698349, 119377653, 95481128, 135854049, 135854049, 135854049, 135854049, 95481128, 95481129, 95481129, 95481129, 71278261, 103358207, 100432974, 150161751, 162860960],[2943553, 2943553, 2943553, 2943553, 2943553, 3305120, 3305120, 2893291, 3305120, 3305120, 3286101, 4151940, 2865372, 2865372, 2865372, 2865372, 4151940, 4151940, 4151940, 4151940, 5633428, 3818959, 3942615, 2568251, 2356776]⟩,
⟨49416,120381182456,8463258446,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 118698349, 118698349, 134582654, 118698349, 118698349, 106343425, 95481128, 121020849, 121020849, 121020849, 121020849, 95481128, 95481129, 95481129, 95481129, 67117425, 103358207, 100432974, 149354720, 162860960],[3701770, 3701770, 3701770, 3701770, 3701770, 3305120, 3305120, 2893291, 3305120, 3305120, 3710824, 4151940, 3240094, 3240094, 3240094, 3240094, 4151940, 4151940, 4151940, 4151940, 5995250, 3818959, 3942615, 2581690, 2356776]⟩,
⟨48940,120452704256,9147487432,0,61995776,0,61995776,[106131088, 106131088, 106131088, 106131088, 106131088, 120747889, 120747889, 134582654, 120747889, 120747889, 106103570, 95481129, 120747889, 120747889, 120747889, 120747889, 95481129, 95481129, 95481129, 95481129, 67040858, 103358207, 100432974, 149339870, 162860960],[3718207, 3718207, 3718207, 3718207, 3718207, 3247736, 3247736, 2893291, 3247736, 3247736, 3719163, 4151940, 3247736, 3247736, 3247736, 3247736, 4151940, 4151940, 4151940, 4151940, 6002200, 3818959, 3942615, 2581938, 2356776]⟩,
⟨54848,120546036776,11161020684,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 134582654, 123422442, 123422442, 110696776, 95481128, 125975045, 125975045, 125975045, 125975045, 95481128, 95481128, 95481128, 95481128, 68507118, 103358207, 100432974, 149624264, 162860960],[3403513, 3403513, 3403513, 3403513, 3403513, 3172853, 3172853, 2893291, 3172853, 3172853, 3559461, 4151940, 3101385, 3101385, 3101385, 3101385, 4151940, 4151940, 4151940, 4151940, 5869114, 3818959, 3942615, 2577202, 2356776]⟩,
⟨50132,120381182456,8582469443,0,61995776,0,61995776,[96836056, 96836056, 96836056, 96836056, 96836056, 115381004, 115381004, 156024223, 115381004, 115381004, 101387582, 95481128, 115381004, 115381004, 115381004, 115381004, 95481128, 95481128, 95481128, 95481128, 65535402, 103949432, 107593823, 149047873, 163692810],[4094664, 4094664, 4094664, 4094664, 4094664, 3398001, 3398001, 2470626, 3398001, 3398001, 3902262, 4151940, 3398001, 3398001, 3398001, 3398001, 4151940, 4151940, 4151940, 4151940, 6139139, 3794061, 3667349, 2586800, 2342923]⟩,
⟨72374,131066816822,25987547499,0,61995776,0,61995776,[139266981, 139266981, 139266981, 139266981, 139266981, 139880317, 139880317, 189153474, 139880317, 139880317, 122915615, 122521760, 139880317, 139880317, 139880317, 139880317, 122521760, 122521760, 122521760, 122521760, 72407663, 112481138, 109297709, 150380809, 164796014],[2790425, 2790425, 2790425, 2790425, 2790425, 2776957, 2776957, 2004473, 2776957, 2776957, 3187044, 3198071, 2776957, 2776957, 2776957, 2776957, 3198071, 3198071, 3198071, 3198071, 5543524, 3497420, 3608106, 2564603, 2324552]⟩]
private theorem success : checkAll pk1_26_26_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_26_24_0 lg mn ≤ 114514579373722808 := by decide +kernel
theorem cert : Cert pk1_26_26_24_0 ![5000000000000,1490000000000,0,0] 114514579373722808 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_26_24_0 114514579373722808 ≤ 117056419466908320 := by decide +kernel
end pk1_26_26_24_0_v

namespace pk1_26_26_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54870994443,0,0,520726979],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8846025171,0,0],
![1425895431312,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![189031290708,64428861992,10179120497,493373965],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2050439935632,266960565505,0,1789103468],
![4092688924308,133407455997,66850788420,0],
![0,0,0,103990667],
![42869872125291,700122814125,33493364861,0],
![16790647291951,201586597714,24115006761,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942322200798,117043650383,21993006434,462830164]
  | some i => match i.val with
    | 1 => ![440467429086,124239956609,18142761623,406520032]
    | 3 => ![415725206355,125278497948,18142761623,431777519]
    | 4 => ![415725206355,125278497948,18142761623,431777519]
    | 5 => ![757044002009,114745286949,18112754661,587753284]
    | 7 => ![990685624289,114745286949,18112754661,587753284]
    | 9 => ![742028775709,114745283949,18112754661,594729820]
    | 10 => ![828644003509,114791972853,18112754661,587753284]
    | 12 => ![663453400798,114979974250,18589717391,668068934]
    | 13 => ![1054245833689,114745286949,18112754661,587753284]
    | 15 => ![853301683369,114745283949,18112754661,587753284]
    | 16 => ![663453340009,114979974250,18112754661,668068934]
    | 17 => ![835221503589,114745283949,18112754661,587753284]
    | 18 => ![663453400798,114979974250,21010610687,668068934]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124239176606,18141685911,135946600,2863339,100334165,3946792,[61152837, 61152837, 61152837, 61152837, 61152837, 106664081, 106664081, 132206956, 106664081, 106664081, 102949786, 94258742, 117158822, 117158822, 117158822, 117158822, 94258742, 94258742, 94258742, 94258742, 64796372, 115463911, 112196064, 154422962, 169722927],[6596718, 6596718, 6596718, 6596718, 6596718, 3699675, 3699675, 2945460, 3699675, 3699675, 3836224, 4207230, 3348225, 3348225, 3348225, 3348225, 4207230, 4207230, 4207230, 4207230, 6215008, 3395679, 3507332, 2497291, 2242506]⟩,
⟨66736,124239176606,18141685911,128310011,3036009,94698049,4185042,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 101742714, 93153572, 115785152, 115785152, 115785152, 115785152, 93153572, 93153572, 93153572, 93153572, 64411046, 115463911, 112196064, 154348225, 169722927],[6952583, 6952583, 6952583, 6952583, 6952583, 3747436, 3747436, 2945460, 3747436, 3747436, 3887250, 4263049, 3386685, 3386685, 3386685, 3386685, 4263049, 4263049, 4263049, 4263049, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨66736,124239176606,18141685911,128310011,3036009,94698049,4185042,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 101742714, 93153572, 115785152, 115785152, 115785152, 115785152, 93153572, 93153572, 93153572, 93153572, 64411046, 115463910, 112196064, 154348225, 169722927],[6952583, 6952583, 6952583, 6952583, 6952583, 3747436, 3747436, 2945460, 3747436, 3747436, 3887250, 4263049, 3386685, 3386685, 3386685, 3386685, 4263049, 4263049, 4263049, 4263049, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨53888,114647679500,11937705022,0,61995776,0,61995776,[93462160, 93462160, 93462160, 93462160, 93462160, 118912827, 118912828, 132206956, 118912828, 118912828, 115717154, 101767891, 131688332, 131688332, 131688332, 131688332, 101767891, 101767891, 101767891, 101767891, 68872021, 115463911, 112196064, 155213470, 169722927],[4247463, 4247463, 4247463, 4247463, 4247463, 3299115, 3299115, 2945460, 3299115, 3299115, 3388589, 3886185, 2956849, 2956849, 2956849, 2956849, 3886185, 3886185, 3886185, 3886185, 5835993, 3395679, 3507332, 2484127, 2242506]⟩,
⟨49888,114647679500,9859258230,0,61995776,0,61995776,[122306794, 122306794, 122306794, 122306794, 122306794, 118912827, 118912827, 132206956, 118912827, 118912827, 127115414, 101767891, 144659769, 144659769, 144659769, 144659769, 101767891, 101767891, 101767891, 101767891, 72510617, 115463911, 112196064, 155919208, 169722927],[3204090, 3204090, 3204090, 3204090, 3204090, 3299115, 3299115, 2945460, 3299115, 3299115, 3069456, 3886185, 2672002, 2672002, 2672002, 2672002, 3886185, 3886185, 3886185, 3886185, 5535329, 3395679, 3507332, 2472374, 2242506]⟩,
⟨53272,114698179763,12992437462,0,61995776,0,61995776,[91608441, 91608441, 91608441, 91608441, 91608441, 120359971, 120359971, 132206956, 120359971, 120359971, 114984637, 101767890, 130854713, 130854713, 130854713, 130854713, 101767890, 101767890, 101767890, 101767890, 68638184, 115463910, 112196064, 155168115, 169722927],[4341089, 4341089, 4341089, 4341089, 4341089, 3258598, 3258598, 2945460, 3258598, 3258598, 3410376, 3886185, 2975155, 2975155, 2975155, 2975155, 3886185, 3886185, 3886185, 3886185, 5857217, 3395679, 3507332, 2484882, 2242506]⟩,
⟨58946,114768698335,15490923832,0,61995776,0,61995776,[102301664, 102301664, 102301664, 102301664, 102301664, 122380763, 122380763, 132206956, 122380763, 122380763, 119210177, 101767890, 135663458, 135663458, 135663458, 135663458, 101767890, 101767890, 101767890, 101767890, 69987077, 115463910, 112196064, 155429745, 169722927],[3863622, 3863622, 3863622, 3863622, 3863622, 3202019, 3202019, 2945460, 3202019, 3202019, 3290790, 3886185, 2869557, 2869557, 2869557, 2869557, 3886185, 3886185, 3886185, 3886185, 5736211, 3395679, 3507332, 2480525, 2242506]⟩,
⟨51784,114647679500,10305076132,0,61995776,0,61995776,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 135690864, 115997570, 115997570, 111151309, 101767890, 126492312, 126492312, 126492312, 126492312, 101767890, 101767890, 101767890, 101767890, 67414494, 115463910, 112758912, 154930770, 170205070],[4876411, 4876411, 4876411, 4876411, 4876411, 3380738, 3380738, 2868955, 3380738, 3380738, 3543657, 3886185, 3086902, 3086902, 3086902, 3086902, 3886185, 3886185, 3886185, 3886185, 5968287, 3395679, 3487762, 2488834, 2234477]⟩,
⟨46746,114647679500,7814546874,0,61995776,0,61995776,[130153744, 130153744, 130153744, 130153744, 130153744, 118912827, 118912827, 132206956, 118912827, 118912827, 130216219, 101767891, 148188544, 148188544, 148188544, 148188544, 101767891, 101767891, 101767891, 101767891, 73500467, 115463911, 112196064, 156111198, 169722927],[2990548, 2990548, 2990548, 2990548, 2990548, 3299115, 3299115, 2945460, 3299115, 3299115, 2989176, 3886185, 2601110, 2601110, 2601110, 2601110, 3886185, 3886185, 3886185, 3886185, 5456534, 3395679, 3507332, 2469177, 2242506]⟩,
⟨49416,114647679500,9698249825,0,61995776,0,61995776,[105345816, 105345816, 105345816, 105345816, 105345816, 118912827, 118912827, 132206956, 118912827, 118912827, 120413106, 101767890, 137032414, 137032414, 137032414, 137032414, 101767890, 101767890, 101767890, 101767890, 70371080, 115463910, 112196064, 155504226, 169722927],[3745510, 3745510, 3745510, 3745510, 3745510, 3299115, 3299115, 2945460, 3299115, 3299115, 3257110, 3886185, 2839495, 2839495, 2839495, 2839495, 3886185, 3886185, 3886185, 3886185, 5705643, 3395679, 3507332, 2479285, 2242506]⟩,
⟨48940,114647679500,10354996534,0,61995776,0,61995776,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 132206956, 115997570, 115997570, 111151309, 101767890, 126492312, 126492312, 126492312, 126492312, 101767890, 101767890, 101767890, 101767890, 67414494, 115463910, 112196064, 154930770, 169722927],[4876411, 4876411, 4876411, 4876411, 4876411, 3380738, 3380738, 2945460, 3380738, 3380738, 3543657, 3886185, 3086902, 3086902, 3086902, 3086902, 3886185, 3886185, 3886185, 3886185, 5968287, 3395679, 3507332, 2488834, 2242506]⟩,
⟨54848,114664619657,12471272375,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 119398267, 119398268, 132206956, 119398268, 119398268, 119531070, 101767890, 136028640, 136028640, 136028640, 136028640, 101767890, 101767890, 101767890, 101767890, 70089513, 115463910, 112196064, 155449613, 169722927],[3829294, 3829294, 3829294, 3829294, 3829294, 3285524, 3285524, 2945460, 3285524, 3285524, 3281805, 3886185, 2861538, 2861538, 2861538, 2861538, 3886185, 3886185, 3886185, 3886185, 5728057, 3395679, 3507332, 2480194, 2242506]⟩,
⟨50132,114647679500,9832994658,0,61995776,0,61995776,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 153361619, 115997570, 115997570, 111151309, 101767890, 126492312, 126492312, 126492312, 126492312, 101767890, 101767890, 101767891, 101767890, 67414494, 115463910, 115613739, 154930770, 170205070],[4876411, 4876411, 4876411, 4876411, 4876411, 3380738, 3380738, 2514965, 3380738, 3380738, 3543657, 3886185, 3086902, 3086902, 3086902, 3086902, 3886185, 3886185, 3886185, 3886185, 5968287, 3395679, 3391484, 2488834, 2234477]⟩,
⟨63174,116947871823,21991898597,0,61995776,0,61995776,[116335981, 116335981, 116335981, 116335981, 116335981, 131479951, 131479951, 160318359, 131479951, 131479951, 124755985, 114224057, 141974693, 141974693, 141974693, 141974693, 114224057, 114224057, 114224057, 114224057, 71757431, 117751585, 116737647, 155773121, 170902242],[3371263, 3371263, 3371263, 3371263, 3371263, 2961425, 2961425, 2399117, 2961425, 2961425, 3135516, 3436820, 2730965, 2730965, 2730965, 2730965, 3436820, 3436820, 3436820, 3436820, 5595285, 3331628, 3360017, 2474807, 2224907]⟩]
private theorem success : checkAll pk1_26_26_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_26_2_0 lg mn ≤ 110885445451206609 := by decide +kernel
theorem cert : Cert pk1_26_26_2_0 ![5000000000000,1490000000000,0,0] 110885445451206609 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_26_2_0 110885445451206609 ≤ 113319445674330021 := by decide +kernel
end pk1_26_26_2_0_v

namespace pk1_26_26_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258630296743,0,0,418418387],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,28656048],
![1071334536837,3043548453,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41491741177,0,25623787],
![0,0,8119287003,452205752],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2129729674764,321811748878,61090344336,2083974752],
![3490506966796,95343810117,0,0],
![43732597226555,0,0,0],
![0,705329009407,41294896294,0],
![16790647291951,202550769239,23821639248,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448377216268,131142542906,25978401371,383337893]
  | some i => match i.val with
    | 1 => ![440467429085,123002189428,18454875280,406520032]
    | 3 => ![415725206354,123189817068,18454875280,432399505]
    | 4 => ![415725206354,123189817068,18454875280,432399505]
    | 5 => ![1139211207248,120692052727,18424868319,648598229]
    | 7 => ![1311118084968,120551758699,18424868319,648598229]
    | 9 => ![1159296617448,120730845585,18424868319,648598229]
    | 10 => ![1205471542008,120820190215,18708332319,636615989]
    | 12 => ![1040922472788,120538494843,20250531705,647755003]
    | 13 => ![1375871765668,120538494843,18424868319,648598229]
    | 15 => ![1108680191928,120538494843,18424868319,648598229]
    | 16 => ![1104397599768,121799540759,18424868319,648598229]
    | 17 => ![1197915428568,120716281137,18424868319,648598229]
    | 18 => ![1006908706268,120665709448,21375387593,647755003]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,122856197325,18453799568,135946600,2863339,100334165,3946792,[67220893, 67220893, 67220893, 67220893, 67220893, 98291796, 98291796, 132915302, 98291796, 98291796, 86370955, 95481129, 98291796, 98291796, 98291796, 98291796, 95481129, 95481129, 95481129, 95481129, 60738826, 103705392, 103342097, 154422962, 169722927],[5985859, 5985859, 5985859, 5985859, 5985859, 4033127, 4033127, 2929905, 4033127, 4033127, 4610968, 4151940, 4033127, 4033127, 4033127, 4033127, 4151940, 4151940, 4151940, 4151940, 6644448, 3804283, 3819640, 2497291, 2242506]⟩,
⟨66736,122856197325,18453799568,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 96918125, 96918125, 131057753, 96918125, 96918125, 85163883, 95481129, 96918125, 96918125, 96918125, 96918125, 95481129, 95481129, 95481129, 95481129, 60353501, 103358206, 103342097, 154348225, 169722927],[6210345, 6210345, 6210345, 6210345, 6210345, 4091195, 4091195, 2970696, 4091195, 4091195, 4682757, 4151940, 4091195, 4091195, 4091195, 4091195, 4151940, 4151940, 4151940, 4151940, 6688871, 3818959, 3819640, 2498535, 2242506]⟩,
⟨66736,122856197325,18453799568,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 96918125, 96918125, 131057753, 96918125, 96918125, 85163883, 95481128, 96918125, 96918125, 96918125, 96918125, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 103342097, 154348225, 169722927],[6210345, 6210345, 6210345, 6210345, 6210345, 4091195, 4091195, 2970696, 4091195, 4091195, 4682757, 4151940, 4091195, 4091195, 4091195, 4091195, 4151940, 4151940, 4151940, 4151940, 6688871, 3818959, 3819640, 2498535, 2242506]⟩,
⟨53888,120583231410,10620995729,0,61995776,0,61995776,[109539492, 109539492, 109539492, 109539492, 109539492, 122726252, 122726252, 134485158, 122726252, 122726252, 107841997, 95481128, 122726252, 122726252, 122726252, 122726252, 95481128, 95481128, 95481128, 95481128, 67592895, 104230990, 103342097, 155752369, 169722927],[3599699, 3599699, 3599699, 3599699, 3599699, 3192346, 3192346, 2895432, 3192346, 3192346, 3658720, 4151940, 3192346, 3192346, 3192346, 3192346, 4151940, 4151940, 4151940, 4151940, 5952094, 3784272, 3819640, 2475153, 2242506]⟩,
⟨49888,120442671650,8603783972,0,61995776,0,61995776,[126068990, 126068990, 126068990, 126068990, 126068990, 118698348, 118698349, 134485158, 118698349, 118698349, 116228512, 95481128, 132270266, 132270266, 132270266, 132270266, 95481128, 95481128, 95481128, 95481128, 70270070, 103962303, 103342097, 156271631, 169722927],[3098754, 3098754, 3098754, 3098754, 3098754, 3305120, 3305120, 2895432, 3305120, 3305120, 3374272, 4151940, 2944070, 2944070, 2944070, 2944070, 4151940, 4151940, 4151940, 4151940, 5713684, 3793614, 3819640, 2466506, 2242506]⟩,
⟨53272,120622145197,11743589087,0,61995776,0,61995776,[111470794, 111470794, 111470794, 111470794, 111470794, 123841372, 123841372, 134485158, 123841372, 123841372, 108821875, 95481128, 123841372, 123841372, 123841372, 123841372, 95481128, 95481128, 95481128, 95481128, 67905695, 104305376, 103342097, 155813039, 169722927],[3532549, 3532549, 3532549, 3532549, 3532549, 3161124, 3161124, 2895432, 3161124, 3161124, 3624650, 4151940, 3161124, 3161124, 3161124, 3161124, 4151940, 4151940, 4151940, 4151940, 5923702, 3781685, 3819640, 2474142, 2242506]⟩,
⟨58946,120711604648,14175707294,0,61995776,0,61995776,[115910692, 115910692, 115910692, 115910692, 115910692, 126404937, 126404937, 136554239, 126404937, 126404937, 111074531, 96500784, 126404937, 126404937, 126404937, 126404937, 96500784, 96500784, 96500784, 96500784, 68624796, 104476383, 103676371, 155952515, 170037887],[3383170, 3383170, 3383170, 3383170, 3383170, 3089348, 3089348, 2849996, 3089348, 3089348, 3546327, 4108837, 3089348, 3089348, 3089348, 3089348, 4108837, 4108837, 4108837, 4108837, 5858432, 3775740, 3805510, 2471820, 2237261]⟩,
⟨51784,120429372733,9015057206,0,61995776,0,61995776,[100088637, 100088637, 100088637, 100088637, 100088637, 117269396, 117269396, 147813595, 117269396, 117269396, 103046950, 95481128, 117269396, 117269396, 117269396, 117269396, 95481129, 95481129, 95481129, 95481129, 66062201, 103936882, 105495394, 155455478, 170639344],[3957171, 3957171, 3957171, 3957171, 3957171, 3345129, 3345129, 2607354, 3345129, 3345129, 3832117, 4151940, 3345129, 3345129, 3345129, 3345129, 4151940, 4151940, 4151940, 4151940, 6091029, 3794498, 3740309, 2480097, 2228082]⟩,
⟨46746,120429372733,6568070257,0,61995776,0,61995776,[132295330, 132295330, 132295330, 132295330, 132295330, 118317253, 118317253, 134485158, 118317253, 118317253, 119387549, 95481128, 135865311, 135865311, 135865311, 135865311, 95481128, 95481128, 95481128, 95481128, 71278510, 103936882, 103342097, 156467226, 169722927],[2943519, 2943519, 2943519, 2943519, 2943519, 3315790, 3315790, 2895432, 3315790, 3315790, 3285824, 4151940, 2865124, 2865124, 2865124, 2865124, 4151940, 4151940, 4151940, 4151940, 5633409, 3794498, 3819640, 2463248, 2242506]⟩,
⟨49416,120429372733,8452878304,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 118317252, 118317253, 134485158, 118317253, 118317253, 106352542, 95481128, 121031224, 121031224, 121031224, 121031224, 95481128, 95481128, 95481128, 95481128, 67117425, 103936882, 103342097, 155660147, 169722927],[3701770, 3701770, 3701770, 3701770, 3701770, 3315790, 3315790, 2895432, 3315790, 3315790, 3710507, 4151940, 3239804, 3239804, 3239804, 3239804, 4151940, 4151940, 4151940, 4151940, 5995250, 3794498, 3819640, 2476688, 2242506]⟩,
⟨48940,121692838066,8889525937,0,61995776,0,61995776,[106192024, 106192024, 106192024, 106192024, 106192024, 120793448, 120793448, 134485158, 120793448, 120793448, 106143604, 95481128, 120793448, 120793448, 120793448, 120793448, 95481128, 95481128, 95481128, 95481128, 67050727, 106352061, 103342097, 155647211, 169722927],[3716088, 3716088, 3716088, 3716088, 3716088, 3246461, 3246461, 2895432, 3246461, 3246461, 3717772, 4151940, 3246461, 3246461, 3246461, 3246461, 4151940, 4151940, 4151940, 4151940, 6001304, 3710524, 3819640, 2476904, 2242506]⟩,
⟨54848,120607525971,11147322230,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 134485158, 123422442, 123422442, 110705893, 95481128, 125985420, 125985420, 125985420, 125985420, 95481128, 95481128, 95481128, 95481128, 68507118, 104277431, 103342097, 155929691, 169722927],[3403513, 3403513, 3403513, 3403513, 3403513, 3172853, 3172853, 2895432, 3172853, 3172853, 3559144, 4151940, 3101094, 3101094, 3101094, 3101094, 4151940, 4151940, 4151940, 4151940, 5869114, 3782657, 3819640, 2472200, 2242506]⟩,
⟨50132,120429372733,8571958738,0,61995776,0,61995776,[96818088, 96818088, 96818088, 96818088, 96818088, 115381004, 115381004, 156024223, 115381004, 115381004, 101387582, 95481128, 115381004, 115381004, 115381004, 115381004, 95481128, 95481128, 95481128, 95481128, 65532492, 103936882, 106821875, 155352736, 170554310],[4095424, 4095424, 4095424, 4095424, 4095424, 3398001, 3398001, 2470626, 3398001, 3398001, 3902262, 4151940, 3398001, 3398001, 3398001, 3398001, 4151940, 4151940, 4151940, 4151940, 6139438, 3794498, 3694189, 2481808, 2229109]⟩,
⟨72374,131120697878,25977242934,0,61995776,0,61995776,[139266981, 139266981, 139266981, 139266981, 139266981, 139890692, 139890692, 189167503, 139890692, 139890692, 122924732, 122532740, 139890692, 139890692, 139890692, 139890692, 122532740, 122532740, 122532740, 122532740, 72407663, 114219232, 112210432, 156686236, 171657981],[2790425, 2790425, 2790425, 2790425, 2790425, 2776729, 2776729, 2004304, 2776729, 2776729, 3186788, 3197764, 2776729, 2776729, 2776729, 2776729, 3197764, 3197764, 3197764, 3197764, 5543524, 3436988, 3506833, 2459601, 2215779]⟩]
private theorem success : checkAll pk1_26_26_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_26_8_0 lg mn ≤ 116605495692801652 := by decide +kernel
theorem cert : Cert pk1_26_26_8_0 ![5000000000000,1490000000000,0,0] 116605495692801652 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_26_8_0 116605495692801652 ≤ 119147335785987164 := by decide +kernel
end pk1_26_26_8_0_v

namespace pk1_26_2_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258630296743,0,0,418418387],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1103817139645,3899053712,0,22797390],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![787997368912,3949579669,11084879521,0],
![0,78406823415,0,477366028],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1736213141981,244090796082,75019464092,1503053272],
![6100235842148,182256947450,0,0],
![0,0,0,159019405],
![42432093660913,857669073525,53074464400,0],
![17337171977006,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448377269395,129834579786,26242384279,382491466]
  | some i => match i.val with
    | 1 => ![440467563418,121600944593,18738339375,406520032]
    | 3 => ![415724972652,121755687954,18738339375,432399505]
    | 4 => ![415724972652,121755687954,18738339375,432399505]
    | 5 => ![1106728727561,119828951564,18708331887,524146105]
    | 7 => ![1293550851461,119828951564,18708331887,524146105]
    | 9 => ![1126814137761,119828951564,18708331887,524146105]
    | 10 => ![1172989062321,119878544046,18708331887,524146105]
    | 12 => ![1010306069395,119828954564,20123631385,559181882]
    | 13 => ![1375532894561,119828951564,18708331887,524146105]
    | 15 => ![1108680326261,119828951564,18708331887,524146105]
    | 16 => ![1090948421601,119828951564,18708331887,524146105]
    | 17 => ![1197915231841,119828951564,18708331887,524146105]
    | 18 => ![1010306069395,119828951564,21744434985,559181882]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121600164590,18737263663,135946600,2863339,100334165,3946792,[67220893, 67220893, 67220893, 67220893, 67220893, 100095183, 100095183, 135353936, 100095183, 100095183, 126398273, 95676211, 143843649, 143843649, 143843649, 143843649, 95676211, 95676211, 95676211, 95676211, 67388104, 127199362, 123599381, 159667295, 175429710],[5985859, 5985859, 5985859, 5985859, 5985859, 3956894, 3956894, 2876354, 3956894, 3956894, 3089535, 4143693, 2689924, 2689924, 2689924, 2689924, 4143693, 4143693, 4143693, 4143693, 5970682, 3067106, 3167899, 2409959, 2170225]⟩,
⟨66736,121600164590,18737263663,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 133496387, 98721512, 98721512, 125191202, 94762528, 142469978, 142469978, 142469978, 142469978, 94762528, 94762528, 94762528, 94762528, 67002779, 127199362, 123599381, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 4014962, 4014962, 2917145, 4014962, 4014962, 3123331, 4182316, 2720089, 2720089, 2720089, 2720089, 4182316, 4182316, 4182316, 4182316, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨66736,121600164590,18737263663,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 133496387, 98721512, 98721512, 125191202, 94762528, 142469978, 142469978, 142469978, 142469978, 94762528, 94762528, 94762528, 94762528, 67002779, 127199362, 123599381, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 4014962, 4014962, 2917145, 4014962, 4014962, 3123331, 4182316, 2720089, 2720089, 2720089, 2720089, 4182316, 4182316, 4182316, 4182316, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨53888,119727726151,10810776181,0,61995776,0,61995776,[106416165, 106416165, 106416165, 106416165, 106416165, 122726252, 122726252, 136554239, 122726252, 122726252, 146284644, 107168382, 166474718, 166474718, 166474718, 166474718, 107168382, 107168382, 107168382, 107168382, 73736308, 127199362, 123599381, 160898585, 175429710],[3708295, 3708295, 3708295, 3708295, 3708295, 3192346, 3192346, 2849996, 3192346, 3192346, 2636321, 3682141, 2296597, 2296597, 2296597, 2296597, 3682141, 3682141, 3682141, 3682141, 5437760, 3067106, 3167899, 2389455, 2170225]⟩,
⟨49888,119727726151,8758675583,0,61995776,0,61995776,[124379841, 124379841, 124379841, 124379841, 124379841, 122726253, 122726253, 136554239, 122726253, 122726253, 155398813, 107168382, 176846817, 170456466, 170456466, 176846817, 107168382, 107168382, 107168382, 107168382, 76645768, 127199362, 123599381, 161462900, 175429710],[3146048, 3146048, 3146048, 3146048, 3146048, 3192345, 3192345, 2849996, 3192345, 3192345, 2481040, 3682141, 2153110, 2230291, 2230291, 2153110, 3682141, 3682141, 3682141, 3682141, 5225811, 3067106, 3167899, 2380057, 2170225]⟩,
⟨53272,119766639938,11923940638,0,61995776,0,61995776,[108347467, 108347467, 108347467, 108347467, 108347467, 123841372, 123841372, 136554239, 123841373, 123841373, 147264522, 107168382, 167589838, 167589838, 167589838, 167589838, 107168382, 107168382, 107168382, 107168382, 74049108, 127199362, 123599381, 160959255, 175429710],[3641145, 3641145, 3641145, 3641145, 3641145, 3161124, 3161124, 2849996, 3161124, 3161124, 2616498, 3682141, 2278028, 2278028, 2278028, 2278028, 3682141, 3682141, 3682141, 3682141, 5412860, 3067106, 3167899, 2388444, 2170225]⟩,
⟨58946,119856099389,14365038003,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 126404937, 126404937, 136554239, 126404937, 126404937, 149517178, 107168382, 170153403, 170153403, 170153403, 170153403, 107168382, 107168382, 107168382, 107168382, 74768209, 127199362, 123599381, 161098731, 175429710],[3486773, 3486773, 3486773, 3486773, 3486773, 3089348, 3089348, 2849996, 3089348, 3089348, 2578985, 3682141, 2235337, 2235337, 2235337, 2235337, 3682141, 3682141, 3682141, 3682141, 5355686, 3067106, 3167899, 2386122, 2170225]⟩,
⟨51784,119727726151,9171609506,0,61995776,0,61995776,[97144739, 97144739, 97144739, 97144739, 97144739, 117372997, 117372997, 146887212, 117372997, 117372997, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168382, 107168382, 107168382, 72234675, 127199363, 125268741, 160607330, 176269587],[4081615, 4081615, 4081615, 4081615, 4081615, 3342228, 3342228, 2623089, 3342228, 3342228, 2739619, 3682141, 2385743, 2385743, 2385743, 2385743, 3682141, 3682141, 3682141, 3682141, 5557295, 3067106, 3121160, 2394305, 2160081]⟩,
⟨46746,119727726151,6719338410,0,61995776,0,61995776,[132262741, 132262741, 132262741, 132262741, 132262741, 122726252, 122726252, 136554239, 122726252, 122726252, 159398333, 107168382, 170456466, 170456466, 181398347, 181398347, 107168382, 107168382, 107168382, 107168382, 77922510, 127199362, 123599381, 161710535, 175429710],[2944235, 2944235, 2944235, 2944235, 2944235, 3192346, 3192346, 2849996, 3192346, 3192346, 2414438, 3682141, 2230291, 2230291, 2098138, 2098138, 3682141, 3682141, 3682141, 3682141, 5137495, 3067106, 3167899, 2375933, 2170225]⟩,
⟨49416,119727726151,8604012346,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 122726252, 122726252, 136554239, 122726252, 122726252, 146379860, 107168382, 166583076, 166583076, 166583076, 166583076, 107168382, 107168382, 107168382, 107168382, 73766703, 127199362, 123599381, 160904480, 175429710],[3701770, 3701770, 3701770, 3701770, 3701770, 3192346, 3192346, 2849996, 3192346, 3192346, 2634230, 3682141, 2294793, 2294793, 2294793, 2294793, 3682141, 3682141, 3682141, 3682141, 5435340, 3067106, 3167899, 2389356, 2170225]⟩,
⟨48940,119727726151,9298290865,0,61995776,0,61995776,[104898824, 104898824, 104898824, 104898824, 104898824, 121850151, 121850151, 136554239, 121850151, 121850151, 145514796, 107168382, 165598617, 165598617, 165598617, 165598617, 107168382, 107168382, 107168382, 107168382, 73490554, 127199362, 123599381, 160850919, 175429710],[3761052, 3761052, 3761052, 3761052, 3761052, 3216875, 3216875, 2849996, 3216875, 3216875, 2653226, 3682141, 2311187, 2311187, 2311187, 2311187, 3682141, 3682141, 3682141, 3682141, 5457323, 3067106, 3167899, 2390248, 2170225]⟩,
⟨54848,119752020711,11337910177,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 136554239, 123422442, 123422442, 150733211, 107168382, 170456466, 171537273, 171537273, 171537273, 107168382, 107168382, 107168382, 107168382, 75156396, 127199362, 123599381, 161174023, 175429710],[3403513, 3403513, 3403513, 3403513, 3403513, 3172853, 3172853, 2849996, 3172853, 3172853, 2558735, 3682141, 2230291, 2217237, 2217237, 2217237, 3682141, 3682141, 3682141, 3682141, 5328834, 3067106, 3167899, 2384868, 2170225]⟩,
⟨50132,119727726151,8724993758,0,61995776,0,61995776,[97144739, 97144739, 97144739, 97144739, 97144739, 117372997, 117372997, 158717900, 117372997, 117372997, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168382, 107168382, 107168382, 72234675, 127199362, 127180066, 160607330, 176269587],[4081615, 4081615, 4081615, 4081615, 4081615, 3342228, 3342228, 2425769, 3342228, 3342228, 2739619, 3682141, 2385743, 2385743, 2385743, 2385743, 3682141, 3682141, 3682141, 3682141, 5557295, 3067106, 3067646, 2394305, 2160081]⟩,
⟨72374,129740370081,26241225842,0,61995776,0,61995776,[139266981, 139266981, 139266981, 139266981, 139266981, 141694079, 141694079, 191305091, 141694079, 141694079, 162952050, 123345315, 185442545, 185442545, 185442545, 185442545, 123345315, 123345315, 123345315, 123345315, 79056941, 136302356, 132444742, 161930568, 177364765],[2790425, 2790425, 2790425, 2790425, 2790425, 2737128, 2737128, 1978487, 2737128, 2737128, 2355259, 3175013, 2049293, 2049293, 2049293, 2049293, 3175013, 3175013, 3175013, 3175013, 5059024, 2855527, 2940238, 2372269, 2146854]⟩]
private theorem success : checkAll pk1_26_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_2_0_0 lg mn ≤ 122690892305299255 := by decide +kernel
theorem cert : Cert pk1_26_2_0_0 ![5000000000000,1490000000000,0,0] 122690892305299255 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_2_0_0 122690892305299255 ≤ 125232732398484767 := by decide +kernel
end pk1_26_2_0_0_v

namespace pk1_2_2_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258630296743,0,0,418418387],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1103817139645,3899053712,0,22797390],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1669505019160,103566170600,13025866069,446077494],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1068785731253,471397668808,86770572424,496101424],
![9768778871604,0,0,764239295],
![0,0,0,140311248],
![40821032811375,559017739732,20398973167,0],
![18052455836401,232391640999,25703800481,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448377390562,128673752680,26465861943,382678890]
  | some i => match i.val with
    | 1 => ![440467374900,121719149968,18738339375,406520032]
    | 3 => ![415725093819,121907108668,18738339375,432399505]
    | 4 => ![415725093819,121907108668,18738339375,432399505]
    | 5 => ![1106728539043,119835599440,18708332159,508037042]
    | 7 => ![1293550994003,119835599440,18708332159,487843221]
    | 9 => ![1126814280303,119835599440,18708332159,498837492]
    | 10 => ![1172989204863,119878544046,18708332159,487843221]
    | 12 => ![1010305790562,119835602440,20123648677,559181882]
    | 13 => ![1375533037103,119835599440,18708332159,487843221]
    | 15 => ![1108680468803,119835599440,18708332159,507143117]
    | 16 => ![1090948233083,119835599440,18708332159,515264751]
    | 17 => ![1197915374383,119835599440,18708332159,487843221]
    | 18 => ![1010305790562,119835602440,20131597829,559181882]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121600164590,18737263663,135946600,2863339,100334165,3946792,[67220893, 67220893, 67220893, 67220893, 67220893, 100095183, 100095183, 135353936, 100095183, 100095183, 169402842, 104761342, 192783669, 192783669, 192783669, 192783669, 104761342, 104761342, 104761342, 104761342, 70722064, 143815982, 139745719, 166528777, 182896826],[5985859, 5985859, 5985859, 5985859, 5985859, 3956894, 3956894, 2876354, 3956894, 3956894, 2247836, 3765832, 1960629, 1960629, 1960629, 1960629, 3765832, 3765832, 3765832, 3765832, 5677703, 2690532, 2779913, 2295697, 2080039]⟩,
⟨66736,121600164590,18737263663,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 133496387, 98721512, 98721512, 168195770, 104014871, 191409999, 191409999, 191409999, 191409999, 104014871, 104014871, 104014871, 104014871, 70336738, 143815982, 139745719, 166454040, 182896826],[6210345, 6210345, 6210345, 6210345, 6210345, 4014962, 4014962, 2917145, 4014962, 4014962, 2267937, 3791786, 1977219, 1977219, 1977219, 1977219, 3791786, 3791786, 3791786, 3791786, 5708377, 2690532, 2779913, 2296942, 2080039]⟩,
⟨66736,121600164590,18737263663,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 133496387, 98721512, 98721512, 168195770, 104014871, 191409999, 191409999, 191409999, 191409999, 104014871, 104014871, 104014871, 104014871, 70336738, 143815982, 139745719, 166454040, 182896826],[6210345, 6210345, 6210345, 6210345, 6210345, 4014962, 4014962, 2917145, 4014962, 4014962, 2267937, 3791786, 1977219, 1977219, 1977219, 1977219, 3791786, 3791786, 3791786, 3791786, 5708377, 2690532, 2779913, 2296942, 2080039]⟩,
⟨53888,119727726151,10810776181,0,61995776,0,61995776,[106416165, 106416165, 106416165, 106416165, 106416165, 122726252, 122726252, 136554239, 122726253, 122726252, 189289213, 114150348, 170456466, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 77070268, 143815982, 139745719, 167760067, 182896826],[3708295, 3708295, 3708295, 3708295, 3708295, 3192346, 3192346, 2849996, 3192345, 3192346, 2002834, 3439383, 2230291, 1743508, 1743508, 2230291, 3439383, 3439383, 3439383, 3439383, 5196447, 2690532, 2779913, 2275193, 2080039]⟩,
⟨49888,119727726151,8758675583,0,61995776,0,61995776,[124379841, 124379841, 124379841, 124379841, 124379841, 122726253, 122726253, 136554239, 122726253, 122726253, 198403381, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 79979728, 143815982, 139745719, 168324383, 182896826],[3146048, 3146048, 3146048, 3146048, 3146048, 3192345, 3192345, 2849996, 3192345, 3192345, 1892755, 3439383, 1743508, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 4995192, 2690532, 2779913, 2265796, 2080039]⟩,
⟨53272,119766639938,11923940638,0,61995776,0,61995776,[108347467, 108347467, 108347467, 108347467, 108347467, 123841372, 123841372, 136554239, 123841373, 123841372, 190269091, 114150348, 170456466, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 77383068, 143815982, 139745719, 167820738, 182896826],[3641145, 3641145, 3641145, 3641145, 3641145, 3161124, 3161124, 2849996, 3161124, 3161124, 1990999, 3439383, 2230291, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 5174810, 2690532, 2779913, 2274183, 2080039]⟩,
⟨58946,119856099389,14365038003,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 126404937, 126404937, 136554239, 126404937, 126404937, 170456466, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 78102169, 143815982, 139745719, 167960214, 182896826],[3486773, 3486773, 3486773, 3486773, 3486773, 3089348, 3089348, 2849996, 3089348, 3089348, 2230291, 3439383, 1743508, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 5125068, 2690532, 2779913, 2271860, 2080039]⟩,
⟨51784,119727726151,9171609506,0,61995776,0,61995776,[97144739, 97144739, 97144739, 97144739, 97144739, 117372997, 117372997, 146887212, 117372997, 117372997, 184585201, 114150348, 210061484, 210061484, 170456466, 210061484, 114150348, 114150348, 114150348, 114150348, 75568635, 143815983, 141415079, 167468812, 183736702],[4081615, 4081615, 4081615, 4081615, 4081615, 3342228, 3342228, 2623089, 3342228, 3342228, 2059648, 3439383, 1779379, 1779379, 2230291, 1779379, 3439383, 3439383, 3439383, 3439383, 5300319, 2690532, 2743254, 2280043, 2069896]⟩,
⟨46746,119727726151,6719338410,0,61995776,0,61995776,[132262741, 132262741, 132262741, 132262741, 132262741, 122726253, 122726253, 136554239, 122726253, 122726253, 202402902, 114150348, 214417546, 170456466, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 81256470, 143815982, 139745719, 168572018, 182896826],[2944235, 2944235, 2944235, 2944235, 2944235, 3192345, 3192345, 2849996, 3192345, 3192345, 1844450, 3439383, 1743508, 2230291, 1743508, 2230291, 3439383, 3439383, 3439383, 3439383, 4915145, 2690532, 2779913, 2261672, 2080039]⟩,
⟨49416,119727726151,8604012346,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 122726253, 122726253, 136554239, 122726253, 122726253, 189384429, 114150348, 170456466, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 77100663, 143815982, 139745719, 167765963, 182896826],[3701770, 3701770, 3701770, 3701770, 3701770, 3192345, 3192345, 2849996, 3192345, 3192345, 2001684, 3439383, 2230291, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 5194344, 2690532, 2779913, 2275095, 2080039]⟩,
⟨48940,119727726151,9298290865,0,61995776,0,61995776,[104898824, 104898824, 104898824, 104898824, 104898824, 121850151, 121850151, 136554239, 121850151, 121850151, 188519365, 114150348, 170456466, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 76824514, 143815982, 139745719, 167712401, 182896826],[3761052, 3761052, 3761052, 3761052, 3761052, 3216875, 3216875, 2849996, 3216875, 3216875, 2012132, 3439383, 2230291, 1743508, 1743508, 2230291, 3439383, 3439383, 3439383, 3439383, 5213446, 2690532, 2779913, 2275987, 2080039]⟩,
⟨54848,119752020711,11337910177,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 136554239, 123422442, 123422442, 170456466, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 78490356, 143815982, 139745719, 168035506, 182896826],[3403513, 3403513, 3403513, 3403513, 3403513, 3172853, 3172853, 2849996, 3172853, 3172853, 2230291, 3439383, 1743508, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 5098216, 2690532, 2779913, 2270606, 2080039]⟩,
⟨50132,119727726151,8724993758,0,61995776,0,61995776,[97144739, 97144739, 97144739, 97144739, 97144739, 117372997, 117372997, 146945236, 117372997, 117372997, 170456466, 114150348, 210061484, 210061484, 210061484, 210061484, 114150348, 114150348, 114150348, 114150348, 75568635, 143815983, 141424453, 167468812, 183736702],[4081615, 4081615, 4081615, 4081615, 4081615, 3342228, 3342228, 2621815, 3342228, 3342228, 2230291, 3439383, 1779379, 1779379, 1779379, 1779379, 3439383, 3439383, 3439383, 3439383, 5300319, 2690532, 2743048, 2280043, 2069896]⟩,
⟨72374,128571838251,26464703506,0,61995776,0,61995776,[139266981, 139266981, 139266981, 139266981, 139266981, 141694079, 141694079, 191606137, 141694079, 141694079, 170456466, 127366765, 234382566, 234382566, 234382566, 170456466, 127366765, 127366765, 127366765, 127366765, 82390901, 151608410, 148854615, 168792051, 184831881],[2790425, 2790425, 2790425, 2790425, 2790425, 2737128, 2737128, 1974851, 2737128, 2737128, 2230291, 3062419, 1579099, 1579099, 1579099, 2230291, 3062419, 3062419, 3062419, 3062419, 4847676, 2544160, 2590018, 2258008, 2056668]⟩]
private theorem success : checkAll pk1_2_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_2_2_0_0 lg mn ≤ 128019975864099746 := by decide +kernel
theorem cert : Cert pk1_2_2_0_0 ![5000000000000,1490000000000,0,0] 128019975864099746 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_2_2_0_0 128019975864099746 ≤ 130561815957285258 := by decide +kernel
end pk1_2_2_0_0_v

namespace pk1_2_2_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54870994443,0,0,520726979],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1425895431312,3184155680,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1694279204196,103699245793,8323846713,0],
![0,0,5297597108,426702144],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![925692556849,205049899775,86770572424,1400651966],
![9768778871604,266347769034,0,0],
![0,0,0,0],
![40821032811375,791409380731,20106449228,0],
![18052455836401,0,25996324420,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942322088263,121110241228,21211537165,462604202]
  | some i => match i.val with
    | 1 => ![440467374901,124239956609,18142761623,406520032]
    | 3 => ![415725093820,124387047764,18142761623,431777519]
    | 4 => ![415725093820,124387047764,18142761623,431777519]
    | 5 => ![757043947824,120417422278,18112754407,581903058]
    | 7 => ![990685570104,120417422278,18112754407,530015962]
    | 9 => ![742028721524,120417422278,18112754407,594729820]
    | 10 => ![828643949324,120453842883,18112754407,530015962]
    | 12 => ![663453288263,120417422278,18589748749,668068934]
    | 13 => ![1054245779504,120417422278,18112754407,530015962]
    | 15 => ![853301629184,120417422278,18112754407,530015962]
    | 16 => ![663453285824,120417422278,18112754407,668068934]
    | 17 => ![835221780464,120417422278,18112754407,530015962]
    | 18 => ![663453288263,120417422278,20131597613,668068934]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124239176606,18141685911,135946600,2863339,100334165,3946792,[61152837, 61152837, 61152837, 61152837, 61152837, 106664081, 106664081, 132206956, 106664081, 106664081, 176383678, 109078400, 200727994, 200727994, 200727994, 200727994, 109078400, 109078400, 109078400, 109078400, 70722064, 143815982, 139745719, 166528777, 182896826],[6596718, 6596718, 6596718, 6596718, 6596718, 3699675, 3699675, 2945460, 3699675, 3699675, 2158703, 3615731, 1864679, 1864679, 1864679, 1864679, 3615731, 3615731, 3615731, 3615731, 5677703, 2690532, 2779913, 2295697, 2080039]⟩,
⟨66736,124239176606,18141685911,128310011,3036009,94698049,4185042,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 175176606, 108331928, 199354323, 199354323, 199354323, 199354323, 108331928, 108331928, 108331928, 108331928, 70336738, 143815982, 139745719, 166454040, 182896826],[6952583, 6952583, 6952583, 6952583, 6952583, 3747436, 3747436, 2945460, 3747436, 3747436, 2173282, 3641685, 1881270, 1881270, 1881270, 1881270, 3641685, 3641685, 3641685, 3641685, 5708377, 2690532, 2779913, 2296942, 2080039]⟩,
⟨66736,124239176606,18141685911,128310011,3036009,94698049,4185042,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 175176606, 108331928, 199354323, 199354323, 199354323, 199354323, 108331928, 108331928, 108331928, 108331928, 70336738, 143815982, 139745719, 166454040, 182896826],[6952583, 6952583, 6952583, 6952583, 6952583, 3747436, 3747436, 2945460, 3747436, 3747436, 2173282, 3641685, 1881270, 1881270, 1881270, 1881270, 3641685, 3641685, 3641685, 3641685, 5708377, 2690532, 2779913, 2296942, 2080039]⟩,
⟨53888,120309548990,10681707891,0,61995776,0,61995776,[93462160, 93462160, 93462160, 93462160, 93462160, 118912827, 118912828, 132206956, 118912828, 118912828, 189151046, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 74797713, 143815982, 139745719, 167319285, 182896826],[4247463, 4247463, 4247463, 4247463, 4247463, 3299115, 3299115, 2945460, 3299115, 3299115, 2004502, 3439383, 1743508, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 5353645, 2690532, 2779913, 2282533, 2080039]⟩,
⟨49888,120309548990,8632624748,0,61995776,0,61995776,[122306794, 122306794, 122306794, 122306794, 122306794, 118912828, 118912828, 132206956, 118912828, 118912828, 170456466, 114150348, 214417546, 170456466, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 78436309, 143815982, 139745719, 168025023, 182896826],[3204090, 3204090, 3204090, 3204090, 3204090, 3299115, 3299115, 2945460, 3299115, 3299115, 2230291, 3439383, 1743508, 2230291, 1743508, 2230291, 3439383, 3439383, 3439383, 3439383, 5101954, 2690532, 2779913, 2270781, 2080039]⟩,
⟨53272,120360049253,11798842295,0,61995776,0,61995776,[91608441, 91608441, 91608441, 91608441, 91608441, 120359971, 120359971, 132206956, 120359971, 120359971, 188418529, 114150348, 214417546, 170456466, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 74563876, 143815982, 139745719, 167273930, 182896826],[4341089, 4341089, 4341089, 4341089, 4341089, 3258598, 3258598, 2945460, 3258598, 3258598, 2013350, 3439383, 1743508, 2230291, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 5371883, 2690532, 2779913, 2283288, 2080039]⟩,
⟨58946,120430567825,14237903172,0,61995776,0,61995776,[102301664, 102301664, 102301664, 102301664, 102301664, 122380763, 122380764, 132206956, 122380764, 122380764, 192644069, 114150348, 214417546, 214417546, 170456466, 214417546, 114150348, 114150348, 114150348, 114150348, 75912769, 143815982, 139745719, 167535560, 182896826],[3863622, 3863622, 3863622, 3863622, 3863622, 3202019, 3202019, 2945460, 3202019, 3202019, 1962315, 3439383, 1743508, 1743508, 2230291, 1743508, 3439383, 3439383, 3439383, 3439383, 5276514, 2690532, 2779913, 2278931, 2080039]⟩,
⟨51784,120309548990,9041792436,0,61995776,0,61995776,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 135690864, 115997570, 115997570, 170456466, 114150348, 210061484, 170456466, 170456466, 210061484, 114150348, 114150348, 114150348, 114150348, 73340186, 143815982, 140308567, 167036585, 183378969],[4876411, 4876411, 4876411, 4876411, 4876411, 3380738, 3380738, 2868955, 3380738, 3380738, 2230291, 3439383, 1779379, 2230291, 2230291, 1779379, 3439383, 3439383, 3439383, 3439383, 5469293, 2690532, 2767553, 2287241, 2074216]⟩,
⟨46746,120309548990,6593903086,0,61995776,0,61995776,[130153744, 130153744, 130153744, 130153744, 130153744, 118912828, 118912828, 132206956, 118912828, 118912828, 192964961, 114150348, 214417546, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 79426159, 143815982, 139745719, 168217013, 182896826],[2990548, 2990548, 2990548, 2990548, 2990548, 3299115, 3299115, 2945460, 3299115, 3299115, 1958439, 3439383, 1743508, 1743508, 1743508, 2230291, 3439383, 3439383, 3439383, 3439383, 5033484, 2690532, 2779913, 2267583, 2080039]⟩,
⟨49416,120309548990,8478688230,0,61995776,0,61995776,[105345816, 105345816, 105345816, 105345816, 105345816, 118912828, 118912828, 132206956, 118912828, 118912828, 170456466, 114150348, 214417546, 214417546, 170456466, 214417546, 114150348, 114150348, 114150348, 114150348, 76296772, 143815982, 139745719, 167610041, 182896826],[3745510, 3745510, 3745510, 3745510, 3745510, 3299115, 3299115, 2945460, 3299115, 3299115, 2230291, 3439383, 1743508, 1743508, 2230291, 1743508, 3439383, 3439383, 3439383, 3439383, 5249952, 2690532, 2779913, 2277691, 2080039]⟩,
⟨48940,120309548990,9177265304,0,61995776,0,61995776,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 132206956, 115997570, 115997570, 184585201, 114150348, 210061484, 210061484, 210061484, 210061484, 114150348, 114150348, 114150348, 114150348, 73340186, 143815982, 139745719, 167036585, 182896826],[4876411, 4876411, 4876411, 4876411, 4876411, 3380738, 3380738, 2945460, 3380738, 3380738, 2059648, 3439383, 1779379, 1779379, 1779379, 1779379, 3439383, 3439383, 3439383, 3439383, 5469293, 2690532, 2779913, 2287241, 2080039]⟩,
⟨54848,120326489148,11209931116,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 119398267, 119398268, 132206956, 119398268, 119398268, 192964961, 114150348, 170456466, 170456466, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 76015205, 143815982, 139745719, 167555429, 182896826],[3829294, 3829294, 3829294, 3829294, 3829294, 3285524, 3285524, 2945460, 3285524, 3285524, 1958439, 3439383, 2230291, 2230291, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 5269428, 2690532, 2779913, 2278601, 2080039]⟩,
⟨50132,120309548990,8598093304,0,61995776,0,61995776,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 146945236, 115997570, 115997570, 184585201, 114150348, 210061484, 210061484, 210061484, 170456466, 114150348, 114150348, 114150348, 114150348, 73340186, 143815982, 142126785, 167036585, 183378969],[4876411, 4876411, 4876411, 4876411, 4876411, 3380738, 3380738, 2621815, 3380738, 3380738, 2059648, 3439383, 1779379, 1779379, 1779379, 2230291, 3439383, 3439383, 3439383, 3439383, 5469293, 2690532, 2727625, 2287241, 2074216]⟩,
⟨63174,121003201781,21210429328,0,61995776,0,61995776,[116335981, 116335981, 116335981, 116335981, 116335981, 131479951, 131479951, 154614204, 131479951, 131479951, 170456466, 122563691, 225543865, 225543865, 170456466, 225543865, 122563691, 122563691, 122563691, 122563691, 77683123, 144662271, 143365758, 167878936, 184076141],[3371263, 3371263, 3371263, 3371263, 3371263, 2961425, 2961425, 2494106, 2961425, 2961425, 2230291, 3196897, 1651884, 1651884, 2230291, 1651884, 3196897, 3196897, 3196897, 3196897, 5154054, 2671947, 2700418, 2273213, 2065796]⟩]
private theorem success : checkAll pk1_2_2_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_2_2_2_0 lg mn ≤ 120064110231198213 := by decide +kernel
theorem cert : Cert pk1_2_2_2_0 ![5000000000000,1490000000000,0,0] 120064110231198213 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_2_2_2_0 120064110231198213 ≤ 122498110454321625 := by decide +kernel
end pk1_2_2_2_0_v

namespace pk1_30_10_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258630296743,0,0,418418387],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,45524540],
![543811349731,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![698615539782,14642526002,329944137,479192076],
![0,60780187616,9763039300,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2219180465840,439065524698,0,1634106916],
![5632854796916,0,71153775944,0],
![14855699696,0,0,106934331],
![43051039301633,863180481207,59460372112,0],
![17337171977006,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448377269396,119290670414,28259876589,382501236]
  | some i => match i.val with
    | 1 => ![440467563419,128372963888,17210015895,406520032]
    | 3 => ![415724972653,128372963888,17210015895,432399505]
    | 4 => ![415724972653,128372963888,17210015895,432399505]
    | 5 => ![1118581337682,112439638064,17180008407,599420049]
    | 7 => ![1263110877642,112439638064,17180008407,599420049]
    | 9 => ![1135074084762,112439638064,17180008407,599420049]
    | 10 => ![1172989062322,112533903152,17180008407,599420049]
    | 12 => ![1045070126802,112439635064,18527789761,598714346]
    | 13 => ![1377360345762,112439635064,17180008407,599420049]
    | 15 => ![1108680326262,112439638064,17180008407,599420049]
    | 16 => ![1163461486582,112453430714,17180008407,599420049]
    | 17 => ![1197915231842,112439635064,17180008407,599420049]
    | 18 => ![1067604469396,112672911010,20325024001,539692124]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128372183885,17208940183,135946600,2863339,100334165,3946792,[67220893, 67220893, 67220893, 67220893, 67220893, 84037095, 84037095, 93311459, 84037095, 84037095, 94717737, 86721645, 131272764, 131272764, 131272764, 131272764, 86721645, 86721645, 86721645, 86721645, 64796372, 119449475, 116068829, 159667295, 175429710],[5985859, 5985859, 5985859, 5985859, 5985859, 4749771, 4749771, 4255074, 4749771, 4749771, 4184210, 4590111, 2965975, 2965975, 2965975, 2965975, 4590111, 4590111, 4590111, 4590111, 6215008, 3284090, 3378743, 2409959, 2170225]⟩,
⟨66736,128372183885,17208940183,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449474, 116068829, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 4849266, 4849266, 4348893, 4849266, 4849266, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨66736,128372183885,17208940183,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449474, 116068829, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 4849266, 4849266, 4348893, 4849266, 4849266, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨53888,112331280479,12451561890,0,61995776,0,61995776,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 124804219, 112399742, 112399742, 115182346, 98102844, 159635411, 159635411, 159635411, 159635411, 98102844, 98102844, 98102844, 98102844, 71329163, 119449475, 116068829, 160934387, 175429710],[3668669, 3668669, 3668669, 3668669, 3668669, 3500250, 3500250, 3134166, 3500250, 3500250, 3403563, 4041114, 2410490, 2410490, 2410490, 2410490, 4041114, 4041114, 4041114, 4041114, 5629376, 3284090, 3378743, 2388858, 2170225]⟩,
⟨49888,112331280479,10361101764,0,61995776,0,61995776,[121452922, 121452922, 121452922, 121452922, 121452922, 112399742, 112399742, 125398593, 112399742, 112399742, 122233256, 98102844, 169407524, 169407524, 169407524, 169407524, 98102844, 98102844, 98102844, 98102844, 73579981, 119449475, 116068829, 161370953, 175429710],[3227997, 3227997, 3227997, 3227997, 3227997, 3500250, 3500250, 3117524, 3500250, 3500250, 3206149, 4041114, 2247758, 2247758, 2247758, 2247758, 4041114, 4041114, 4041114, 4041114, 5450204, 3284090, 3378743, 2381588, 2170225]⟩,
⟨53272,112359125512,13485540288,0,61995776,0,61995776,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 125398593, 113514862, 113514862, 115986943, 98102844, 160750531, 160750531, 160750531, 160750531, 98102844, 98102844, 98102844, 98102844, 71586010, 119449475, 116068829, 160984205, 175429710],[3613531, 3613531, 3613531, 3613531, 3613531, 3461479, 3461479, 3117524, 3461479, 3461479, 3381035, 4041114, 2391920, 2391920, 2391920, 2391920, 4041114, 4041114, 4041114, 4041114, 5608931, 3284090, 3378743, 2388029, 2170225]⟩,
⟨58946,112513742644,15989965019,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 125398593, 116078427, 116078427, 117836642, 98102844, 163314096, 163314096, 163314096, 163314096, 98102844, 98102844, 98102844, 98102844, 72176477, 119449475, 116068829, 161098731, 175429710],[3486773, 3486773, 3486773, 3486773, 3486773, 3378474, 3378474, 3117524, 3378474, 3378474, 3329247, 4041114, 2349230, 2349230, 2349230, 2349230, 4041114, 4041114, 4041114, 4041114, 5561928, 3284090, 3378743, 2386122, 2170225]⟩,
⟨51784,112331280479,10821914099,0,61995776,0,61995776,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 111596082, 98102844, 154665077, 154665077, 154665077, 154665077, 98102844, 98102844, 98102844, 98102844, 70184342, 119449474, 117658569, 160712339, 176356497],[3940312, 3940312, 3940312, 3940312, 3940312, 3673065, 3673065, 3288685, 3673065, 3673065, 3528193, 4041114, 2493259, 2493259, 2493259, 2493259, 4041114, 4041114, 4041114, 4041114, 5720508, 3284090, 3334232, 2392556, 2159032]⟩,
⟨46746,112331280479,8313939889,0,61995776,0,61995776,[125398593, 125398593, 125398593, 125398593, 125398593, 112399742, 112399742, 125398593, 112399742, 112399742, 127806945, 98102844, 177132302, 177132302, 177132302, 177132302, 98102844, 98102844, 98102844, 98102844, 75359236, 119449474, 116068829, 161716055, 175429710],[3117524, 3117524, 3117524, 3117524, 3117524, 3500250, 3500250, 3117524, 3500250, 3500250, 3050094, 4041114, 2149662, 2149662, 2149662, 2149662, 4041114, 4041114, 4041114, 4041114, 5314803, 3284090, 3378743, 2375842, 2170225]⟩,
⟨49416,112331280479,10197200090,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 124060902, 111730305, 111730305, 114699324, 98102844, 158965974, 158965974, 158965974, 158965974, 98102844, 98102844, 98102844, 98102844, 71174971, 119449475, 116068829, 160904480, 175429710],[3701770, 3701770, 3701770, 3701770, 3701770, 3523526, 3523526, 3154977, 3523526, 3523526, 3420296, 4041114, 2421638, 2421638, 2421638, 2421638, 4041114, 4041114, 4041114, 4041114, 5641651, 3284090, 3378743, 2389356, 2170225]⟩,
⟨48940,112433171694,10815638555,0,61995776,0,61995776,[111871235, 111871235, 111871235, 111871235, 111871235, 115434225, 115434225, 125398593, 115434225, 115434225, 117371828, 98102844, 162669894, 162669894, 162669894, 162669894, 98102844, 98102844, 98102844, 98102844, 72028098, 119449475, 116068829, 161069952, 175429710],[3518626, 3518626, 3518626, 3518626, 3518626, 3396510, 3396510, 3117524, 3396510, 3396510, 3342261, 4041114, 2359958, 2359958, 2359958, 2359958, 4041114, 4041114, 4041114, 4041114, 5573739, 3284090, 3378743, 2386601, 2170225]⟩,
⟨54848,112348664622,12987216736,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095932, 125398593, 113095932, 113095932, 119052676, 98102844, 164999442, 164999442, 164999442, 164999442, 98102844, 98102844, 98102844, 98102844, 72564664, 119449474, 116068829, 161174023, 175429710],[3403513, 3403513, 3403513, 3403513, 3403513, 3476044, 3476044, 3117524, 3476044, 3476044, 3295200, 4041114, 2321165, 2321165, 2321165, 2321165, 4041114, 4041114, 4041114, 4041114, 5531027, 3284090, 3378743, 2384868, 2170225]⟩,
⟨50132,112564878237,10287271130,0,61995776,0,61995776,[102654210, 102654210, 102654210, 102654210, 102654210, 108953018, 108953018, 120977112, 108953018, 108953018, 112695418, 103181646, 156188687, 156188687, 156188687, 156188687, 103181646, 103181646, 103181646, 103181646, 70535276, 119777949, 119777949, 160780406, 176412833],[3848719, 3848719, 3848719, 3848719, 3848719, 3620090, 3620090, 3241319, 3620090, 3620090, 3489970, 3826423, 2467887, 2467887, 2467887, 2467887, 3826423, 3826423, 3826423, 3826423, 5692572, 3274893, 3274893, 2391423, 2158351]⟩,
⟨72374,119191199561,28258718152,0,61995776,0,61995776,[139266981, 139266981, 139266981, 139266981, 139266981, 134698307, 134698307, 149563661, 134698307, 134698307, 131271514, 120189544, 181933976, 181933976, 181933976, 181933976, 120189544, 120189544, 120189544, 120189544, 76465209, 128913927, 129095577, 161930568, 177364765],[2790425, 2790425, 2790425, 2790425, 2790425, 2890751, 2890751, 2578211, 2890751, 2890751, 2966002, 3263369, 2091668, 2091668, 2091668, 2091668, 3263369, 3263369, 3263369, 3263369, 5238300, 3019101, 3014015, 2372269, 2146854]⟩]
private theorem success : checkAll pk1_30_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_10_0_0 lg mn ≤ 118870672933412705 := by decide +kernel
theorem cert : Cert pk1_30_10_0_0 ![5000000000000,1490000000000,0,0] 118870672933412705 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_10_0_0 118870672933412705 ≤ 121412513026598217 := by decide +kernel
end pk1_30_10_0_0_v

namespace pk1_30_10_10_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54870994443,0,0,520726979],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,17114580],
![849537946291,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![22601330922,33194331233,0,544129152],
![0,18968095682,8940841353,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2532684236688,458582233242,0,628395703],
![4903369256140,0,65660835238,1211332841],
![44055923685857,0,1938665122,0],
![0,867066024511,39742128042,0],
![17337171977006,0,25020239492,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942321967096,116485132063,22087021752,462836132]
  | some i => match i.val with
    | 1 => ![440467563419,131011975903,16614438143,406520032]
    | 3 => ![415724972653,131011975903,16614438143,431777519]
    | 4 => ![415724972653,131011975903,16614438143,431777519]
    | 5 => ![757044136342,112354188163,16584430653,643410084]
    | 7 => ![980922137102,112307793801,16584430653,643410084]
    | 9 => ![777857547482,112390033623,16584430653,643410084]
    | 10 => ![828644137842,112440115745,16584430653,643410084]
    | 12 => ![699715469322,112307793801,16584430653,643410084]
    | 13 => ![1017902532282,112307793801,16584430653,643410084]
    | 15 => ![823028367062,112307793801,16584430653,643410084]
    | 16 => ![681940195802,112325245205,16584430653,649472691]
    | 17 => ![835221637922,112366173095,16584430653,643410084]
    | 18 => ![686719167096,112307793801,17070707853,644665635]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,131011195900,16613362431,135946600,2863339,100334165,3946792,[61152837, 61152837, 61152837, 61152837, 61152837, 90931436, 90931436, 100966662, 90931436, 90931436, 66712717, 80791520, 92459585, 92459585, 92459585, 92459585, 80791520, 80791520, 80791520, 80791520, 60738826, 107646313, 109816476, 159667295, 175429710],[6596718, 6596718, 6596718, 6596718, 6596718, 4375282, 4375282, 3920055, 4375282, 4375282, 6031984, 4942797, 4298100, 4298100, 4298100, 4298100, 4942797, 4942797, 4942797, 4942797, 6644448, 3665523, 3590069, 2409959, 2170225]⟩,
⟨66736,131011195900,16613362431,128310011,3036009,94698049,4185042,[58098201, 58098201, 58098201, 58098201, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353501, 107343770, 109816476, 159592557, 175429710],[6952583, 6952583, 6952583, 6952583, 6952583, 4459776, 4459776, 3998577, 4459776, 4459776, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3676043, 3590069, 2411203, 2170225]⟩,
⟨66736,131011195900,16613362431,128310011,3036009,94698049,4185042,[58098201, 58098201, 58098201, 58098201, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 107343770, 109816476, 159592557, 175429710],[6952583, 6952583, 6952583, 6952583, 6952583, 4459776, 4459776, 3998577, 4459776, 4459776, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3676043, 3590069, 2411203, 2170225]⟩,
⟨53888,112236057594,12472685597,0,61995776,0,61995776,[93462160, 93462160, 93462160, 93462160, 93462160, 108586317, 108586318, 120614223, 108586318, 108586318, 79480085, 91816082, 110154346, 110154346, 110154346, 110154346, 91816082, 91816082, 91816082, 91816082, 64814475, 110112971, 109816476, 160457803, 175429710],[4247463, 4247463, 4247463, 4247463, 4247463, 3632840, 3632840, 3251479, 3632840, 3632840, 5029754, 4330601, 3578321, 3578321, 3578321, 3578321, 4330601, 4330601, 4330601, 4330601, 6213150, 3579760, 3590069, 2396795, 2170225]⟩,
⟨49888,112189315334,10391858249,0,61995776,0,61995776,[121051310, 121051310, 121051310, 121051310, 121051310, 106714413, 106714413, 121051310, 106714413, 106714413, 90402036, 91816082, 125291476, 125291476, 125291476, 125291476, 91816082, 91816082, 91816082, 91816082, 68301022, 109816476, 109816476, 161134049, 175429710],[3239241, 3239241, 3239241, 3239241, 3239241, 3697925, 3697925, 3239241, 3697925, 3697925, 4402020, 4330601, 3120523, 3120523, 3120523, 3120523, 4330601, 4330601, 4330601, 4330601, 5887820, 3590069, 3590069, 2385534, 2170225]⟩,
⟨53272,112272193411,13503866697,0,61995776,0,61995776,[96031722, 96031722, 96031722, 96031722, 96031722, 110033461, 110033461, 121051310, 110033461, 110033461, 80495474, 91816083, 111561611, 111561611, 111561611, 111561611, 91816083, 91816083, 91816083, 91816083, 65138611, 110342187, 109816476, 160520672, 175429710],[4128665, 4128665, 4128665, 4128665, 4128665, 3582524, 3582524, 3239241, 3582524, 3582524, 4960404, 4330601, 3529392, 3529392, 3529392, 3529392, 4330601, 4330601, 4330601, 4330601, 6179874, 3571790, 3590069, 2395748, 2170225]⟩,
⟨58946,112322653468,16032254706,0,61995776,0,61995776,[102301664, 102301664, 102301664, 102301664, 102301664, 112054253, 112054253, 121051310, 112054253, 112054253, 82973108, 91816082, 114995454, 114995454, 114995454, 114995454, 91816082, 91816082, 91816082, 91816082, 65929531, 110662265, 109816476, 160674078, 175429710],[3863622, 3863622, 3863622, 3863622, 3863622, 3512263, 3512263, 3239241, 3512263, 3512263, 4813050, 4330601, 3410000, 3410000, 3410000, 3410000, 4330601, 4330601, 4330601, 4330601, 6103071, 3560661, 3590069, 2393193, 2170225]⟩,
⟨51784,112189315334,10853589547,0,61995776,0,61995776,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 76683307, 91816082, 106278189, 106278189, 106278189, 106278189, 91816083, 91816082, 91816083, 91816083, 63921676, 109816476, 109816476, 160284636, 175429710],[4610157, 4610157, 4610157, 4610157, 4610157, 3766225, 3766225, 3371982, 3766225, 3766225, 5223214, 4330601, 3713092, 3713092, 3713092, 3713092, 4330601, 4330601, 4330601, 4330601, 6304805, 3590069, 3590069, 2399678, 2170225]⟩,
⟨46746,112189315334,8344546188,0,61995776,0,61995776,[121051310, 121051310, 121051310, 121051310, 121051310, 106714414, 106714413, 121051310, 106714413, 106714413, 92206133, 91816083, 127791839, 127791839, 127791839, 127791839, 91816083, 91816083, 91816083, 91816083, 68876932, 109816476, 109816476, 161245752, 175429710],[3239241, 3239241, 3239241, 3239241, 3239241, 3697925, 3697925, 3239241, 3697925, 3697925, 4310901, 4330601, 3050517, 3050517, 3050517, 3050517, 4330601, 4330601, 4330601, 4330601, 5835547, 3590069, 3590069, 2383673, 2170225]⟩,
⟨49416,112189315334,10227779254,0,61995776,0,61995776,[101608375, 101608375, 101608375, 101608375, 101608375, 106714413, 106714413, 121051310, 106714413, 106714413, 82699147, 91816082, 114615762, 114615762, 114615762, 114615762, 91816082, 91816083, 91816083, 91816083, 65842076, 109816476, 109816476, 160657115, 175429710],[3892928, 3892928, 3892928, 3892928, 3892928, 3697925, 3697925, 3239241, 3697925, 3697925, 4829344, 4330601, 3423201, 3423201, 3423201, 3423201, 4330601, 4330601, 4330601, 4330601, 6111009, 3590069, 3590069, 2393476, 2170225]⟩,
⟨48940,112206898658,10862705839,0,61995776,0,61995776,[84190090, 84190090, 84190090, 84190090, 84190090, 103548187, 103548187, 114975802, 103548187, 103548187, 75816129, 91816082, 105076336, 105076336, 105076336, 105076336, 91816082, 91816082, 91816082, 91816082, 63644853, 109928010, 109816476, 160230944, 175429710],[4740672, 4740672, 4740672, 4740672, 4740672, 3810928, 3810928, 3410683, 3810928, 3810928, 5283199, 4330601, 3754880, 3754880, 3754880, 3754880, 4330601, 4330601, 4330601, 4330601, 6333224, 3586191, 3590069, 2400573, 2170225]⟩,
⟨54848,112248179242,13009602691,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 109071757, 109071757, 121051310, 109071757, 109071757, 83294000, 91816082, 115440190, 115440190, 115440190, 115440190, 91816082, 91816082, 91816082, 91816082, 66031967, 110189861, 109816476, 160693946, 175429710],[3829294, 3829294, 3829294, 3829294, 3829294, 3615962, 3615962, 3239241, 3615962, 3615962, 4793965, 4330601, 3396343, 3396343, 3396343, 3396343, 4330601, 4330601, 4330601, 4330601, 6093773, 3577086, 3590069, 2392862, 2170225]⟩,
⟨50132,112189315334,10369184558,0,61995776,0,61995776,[84780052, 84780052, 84780052, 84780052, 84780052, 103871289, 103871289, 115334562, 103871289, 103871289, 76049259, 91816082, 105399439, 105399439, 105399439, 105399439, 91816083, 91816083, 91816083, 91816083, 63719273, 109816476, 109816476, 160245379, 175970018],[4705584, 4705584, 4705584, 4705584, 4705584, 3797270, 3797270, 3399301, 3797270, 3797270, 5267073, 4330601, 3743646, 3743646, 3743646, 3743646, 4330601, 4330601, 4330601, 4330601, 6325584, 3590069, 3590069, 2400332, 2163699]⟩,
⟨63174,116459991940,22085913915,0,61995776,0,61995776,[116335981, 116335981, 116335981, 116335981, 116335981, 121153441, 121153441, 134523979, 121153441, 121153441, 88518916, 107199618, 122681591, 122681591, 122681591, 122681591, 107199618, 107199618, 107199618, 107199618, 67699885, 113111861, 116271194, 161017453, 176609025],[3371263, 3371263, 3371263, 3371263, 3371263, 3236382, 3236382, 2894579, 3236382, 3236382, 4497131, 3681055, 3193596, 3193596, 3193596, 3193596, 3681055, 3681055, 3681055, 3681055, 5942383, 3475491, 3373077, 2387475, 2155982]⟩]
private theorem success : checkAll pk1_30_10_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_10_10_0 lg mn ≤ 108467120132215775 := by decide +kernel
theorem cert : Cert pk1_30_10_10_0 ![5000000000000,1490000000000,0,0] 108467120132215775 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_10_10_0 108467120132215775 ≤ 110901120355339187 := by decide +kernel
end pk1_30_10_10_0_v

namespace pk1_30_10_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54870994443,0,0,520726979],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,17114580],
![849537946291,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![647073394663,15773725839,305856085,0],
![0,59790952924,10382705104,527320540],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2168755316700,439065524698,71153775944,548750013],
![5632854796916,0,0,1033271829],
![0,0,0,159019405],
![43065895001329,648151405293,34471390931,0],
![17337171977006,215029075914,24988981181,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942321967095,116394395265,22119519556,462305367]
  | some i => match i.val with
    | 1 => ![440467563418,131011975903,16614438143,406520032]
    | 3 => ![415724972652,131011975903,16614438143,431777519]
    | 4 => ![415724972652,131011975903,16614438143,431777519]
    | 5 => ![757044136341,112297669919,16584430655,581903058]
    | 7 => ![980922137101,112297669919,16584430655,579701545]
    | 9 => ![777857547481,112297669919,16584430655,579701545]
    | 10 => ![828644137841,112343612676,16584430655,579701545]
    | 12 => ![699715469321,112509700926,16976091755,631592136]
    | 13 => ![1030461293381,112297669919,16584430655,579701545]
    | 15 => ![832988638221,112297672919,16584430655,579701545]
    | 16 => ![699715469321,112509700926,16584430655,631592136]
    | 17 => ![835221637921,112297669919,16584430655,579701545]
    | 18 => ![699715567095,112509700926,19450900297,631592136]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,131011195900,16613362431,135946600,2863339,100334165,3946792,[61152837, 61152837, 61152837, 61152837, 61152837, 90931436, 90931436, 100966662, 90931436, 90931436, 97177741, 88973974, 134682172, 134682172, 134682172, 134682172, 88973974, 88973974, 88973974, 88973974, 64796372, 119449475, 116068829, 159667295, 175429710],[6596718, 6596718, 6596718, 6596718, 6596718, 4375282, 4375282, 3920055, 4375282, 4375282, 4080220, 4474147, 2891106, 2891106, 2891106, 2891106, 4474147, 4474147, 4474147, 4474147, 6215008, 3284090, 3378743, 2409959, 2170225]⟩,
⟨66736,131011195900,16613362431,128310011,3036009,94698049,4185042,[58098201, 58098201, 58098201, 58098201, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 95970669, 87868804, 133009248, 133009248, 133009248, 133009248, 87868804, 87868804, 87868804, 87868804, 64411046, 119449475, 116068829, 159592557, 175429710],[6952583, 6952583, 6952583, 6952583, 6952583, 4459776, 4459776, 3998577, 4459776, 4459776, 4131246, 4529966, 2927842, 2927842, 2927842, 2927842, 4529966, 4529966, 4529966, 4529966, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨66736,131011195900,16613362431,128310011,3036009,94698049,4185042,[58098201, 58098201, 58098201, 58098201, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 95970669, 87868804, 133009248, 133009248, 133009248, 133009248, 87868804, 87868804, 87868804, 87868804, 64411046, 119449474, 116068829, 159592557, 175429710],[6952583, 6952583, 6952583, 6952583, 6952583, 4459776, 4459776, 3998577, 4459776, 4459776, 4131246, 4529966, 2927842, 2927842, 2927842, 2927842, 4529966, 4529966, 4529966, 4529966, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨53888,112236057594,12472685597,0,61995776,0,61995776,[93462160, 93462160, 93462160, 93462160, 93462160, 108586317, 108586318, 120614223, 108586318, 108586318, 109945109, 98102844, 152376933, 152376933, 152376933, 152376933, 98102845, 98102845, 98102845, 98102845, 68872021, 119449474, 116068829, 160457803, 175429710],[4247463, 4247463, 4247463, 4247463, 4247463, 3632840, 3632840, 3251479, 3632840, 3632840, 3585596, 4041114, 2531363, 2531363, 2531363, 2531363, 4041114, 4041114, 4041114, 4041114, 5835993, 3284090, 3378743, 2396795, 2170225]⟩,
⟨49888,112189315334,10391858249,0,61995776,0,61995776,[121051310, 121051310, 121051310, 121051310, 121051310, 106714413, 106714413, 121051310, 106714413, 106714413, 120867060, 98102844, 167514063, 167514063, 167514063, 167514063, 98102845, 98102844, 98102845, 98102845, 72358568, 119449474, 116068829, 161134049, 175429710],[3239241, 3239241, 3239241, 3239241, 3239241, 3697925, 3697925, 3239241, 3697925, 3697925, 3244400, 4041114, 2279289, 2279289, 2279289, 2279289, 4041114, 4041114, 4041114, 4041114, 5547432, 3284090, 3378743, 2385534, 2170225]⟩,
⟨53272,112272193411,13503866697,0,61995776,0,61995776,[96031722, 96031722, 96031722, 96031722, 96031722, 110033461, 110033461, 121051310, 110033461, 110033461, 110960498, 98102844, 153784198, 153784198, 153784198, 153784198, 98102845, 98102845, 98102845, 98102845, 69196157, 119449474, 116068829, 160520672, 175429710],[4128665, 4128665, 4128665, 4128665, 4128665, 3582524, 3582524, 3239241, 3582524, 3582524, 3550292, 4041114, 2507928, 2507928, 2507928, 2507928, 4041114, 4041114, 4041114, 4041114, 5806572, 3284090, 3378743, 2395748, 2170225]⟩,
⟨58946,112322653468,16032254706,0,61995776,0,61995776,[102301664, 102301664, 102301664, 102301664, 102301664, 112054253, 112054253, 121051310, 112054253, 112054253, 113438132, 98102844, 157218041, 157218041, 157218041, 157218041, 98102844, 98102844, 98102844, 98102844, 69987077, 119449474, 116068829, 160674078, 175429710],[3863622, 3863622, 3863622, 3863622, 3863622, 3512263, 3512263, 3239241, 3512263, 3512263, 3464146, 4041114, 2450745, 2450745, 2450745, 2450745, 4041114, 4041114, 4041114, 4041114, 5736211, 3284090, 3378743, 2393193, 2170225]⟩,
⟨51784,112189315334,10853589547,0,61995776,0,61995776,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 107148331, 98102844, 148500776, 148500776, 148500776, 148500776, 98102844, 98102845, 98102845, 98102845, 67979222, 119449475, 116530693, 160284636, 175864889],[4610157, 4610157, 4610157, 4610157, 4610157, 3766225, 3766225, 3371982, 3766225, 3766225, 3682838, 4041114, 2595911, 2595911, 2595911, 2595911, 4041114, 4041114, 4041114, 4041114, 5917029, 3284090, 3365811, 2399678, 2164969]⟩,
⟨46746,112189315334,8344546188,0,61995776,0,61995776,[121051310, 121051310, 121051310, 121051310, 121051310, 106714413, 106714413, 121051310, 106714413, 106714413, 123283836, 98102845, 170863562, 170863562, 170863562, 170863562, 98102844, 98102844, 98102845, 98102845, 73130060, 119449474, 116068829, 161283687, 175429710],[3239241, 3239241, 3239241, 3239241, 3239241, 3697925, 3697925, 3239241, 3697925, 3697925, 3176734, 4041114, 2225374, 2225374, 2225374, 2225374, 4041114, 4041114, 4041114, 4041114, 5486019, 3284090, 3378743, 2383042, 2170225]⟩,
⟨49416,112189315334,10227779254,0,61995776,0,61995776,[102838049, 102838049, 102838049, 102838049, 102838049, 106714413, 106714413, 121051310, 106714413, 106714413, 113650090, 98102845, 157511801, 157511801, 157511801, 157511801, 98102845, 98102845, 98102845, 98102845, 70054739, 119449475, 116068829, 160687201, 175429710],[3840947, 3840947, 3840947, 3840947, 3840947, 3697925, 3697925, 3239241, 3697925, 3697925, 3456777, 4041114, 2445853, 2445853, 2445853, 2445853, 4041114, 4041114, 4041114, 4041114, 5730825, 3284090, 3378743, 2392975, 2170225]⟩,
⟨48940,112189315334,10866363364,0,61995776,0,61995776,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 107148331, 98102844, 148500776, 148500776, 148500776, 148500776, 98102844, 98102844, 98102844, 98102844, 67979222, 119449474, 116068829, 160284636, 175429710],[4610157, 4610157, 4610157, 4610157, 4610157, 3766225, 3766225, 3371982, 3766225, 3766225, 3682838, 4041114, 2595911, 2595911, 2595911, 2595911, 4041114, 4041114, 4041114, 4041114, 5917029, 3284090, 3378743, 2399678, 2170225]⟩,
⟨54848,112248179242,13009602691,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 109071757, 109071757, 121051310, 109071757, 109071757, 113759024, 98102845, 157662778, 157662778, 157662778, 157662778, 98102844, 98102845, 98102845, 98102845, 70089513, 119449474, 116068829, 160693946, 175429710],[3829294, 3829294, 3829294, 3829294, 3829294, 3615962, 3615962, 3239241, 3615962, 3615962, 3452989, 4041114, 2443339, 2443339, 2443339, 2443339, 4041114, 4041114, 4041114, 4041114, 5728057, 3284090, 3378743, 2392862, 2170225]⟩,
⟨50132,112189315334,10369184558,0,61995776,0,61995776,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 107148331, 98102844, 148500776, 148500776, 148500776, 148500776, 98102844, 98102844, 98102844, 98102844, 67979222, 119449475, 119449475, 160284636, 176002509],[4610157, 4610157, 4610157, 4610157, 4610157, 3766225, 3766225, 3371982, 3766225, 3766225, 3682838, 4041114, 2595911, 2595911, 2595911, 2595911, 4041114, 4041114, 4041114, 4041114, 5917029, 3284090, 3284090, 2399678, 2163307]⟩,
⟨63174,116291348943,22118411719,0,61995776,0,61995776,[116335981, 116335981, 116335981, 116335981, 116335981, 121153441, 121153441, 134523979, 121153441, 121153441, 118983940, 108939289, 164904178, 164904178, 164904178, 164904178, 108939289, 108939289, 108939289, 108939289, 71757431, 125217565, 122561870, 161017453, 176609025],[3371263, 3371263, 3371263, 3371263, 3371263, 3236382, 3236382, 2894579, 3236382, 3236382, 3297124, 3620568, 2322751, 2322751, 2322751, 2322751, 3620568, 3620568, 3620568, 3620568, 5595285, 3122593, 3196948, 2387475, 2155982]⟩]
private theorem success : checkAll pk1_30_10_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_10_2_0 lg mn ≤ 110892153675423452 := by decide +kernel
theorem cert : Cert pk1_30_10_2_0 ![5000000000000,1490000000000,0,0] 110892153675423452 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_10_2_0 110892153675423452 ≤ 113326153898546864 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258630296743,0,0,418418387],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,45524540],
![543811349731,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![124568625182,52020461769,0,95858713],
![0,0,8345263601,409910977],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2532684236688,308810590179,67808030329,607049893],
![4903369256140,149810410303,0,1225431147],
![407540157982,0,0,0],
![43648383527876,867027257272,64553837564,0],
![17337171977006,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448377269395,124966457057,27159461922,383254338]
  | some i => match i.val with
    | 1 => ![440467563418,128372963888,17210015895,406520032]
    | 3 => ![415724972652,128545405696,17210015895,432399505]
    | 4 => ![415724972652,128545405696,17210015895,432399505]
    | 5 => ![1118581337681,112449479607,17180008406,653356690]
    | 7 => ![1263110877641,112449479607,17180008406,653356690]
    | 9 => ![1135074084761,112477052563,17180008406,653356690]
    | 10 => ![1172989062321,112630584363,17180008406,653356690]
    | 12 => ![1045070126801,112449479607,18014116706,653356690]
    | 13 => ![1377360345761,112449479607,17180008406,653356690]
    | 15 => ![1108680326261,112449479607,17180008406,653356690]
    | 16 => ![1163461486581,112951157887,17180008406,653356690]
    | 17 => ![1197915231841,112466740419,17180008406,653356690]
    | 18 => ![1063446869395,112842729357,19310700764,612148716]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128372183885,17208940183,135946600,2863339,100334165,3946792,[67220893, 67220893, 67220893, 67220893, 67220893, 84037095, 84037095, 93311459, 84037095, 84037095, 66712717, 80791520, 92459585, 92459585, 92459585, 92459585, 80791520, 80791520, 80791520, 80791520, 60738826, 107646313, 110062384, 159667295, 175429710],[5985859, 5985859, 5985859, 5985859, 5985859, 4749771, 4749771, 4255074, 4749771, 4749771, 6031984, 4942797, 4298100, 4298100, 4298100, 4298100, 4942797, 4942797, 4942797, 4942797, 6644448, 3665523, 3581519, 2409959, 2170225]⟩,
⟨66736,128372183885,17208940183,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329713, 79329712, 79329713, 79329713, 60353500, 107343770, 110062384, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 4849266, 4849266, 4348893, 4849266, 4849266, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3676043, 3581519, 2411203, 2170225]⟩,
⟨66736,128372183885,17208940183,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 107343770, 110062384, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 4849266, 4849266, 4348893, 4849266, 4849266, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3676043, 3581519, 2411203, 2170225]⟩,
⟨53888,112331280479,12451561890,0,61995776,0,61995776,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 124804219, 112399742, 112399742, 87177326, 91816082, 120822232, 120822232, 120822232, 120822232, 91816082, 91816082, 91816082, 91816082, 67271617, 110062384, 110062384, 160934387, 175429710],[3668669, 3668669, 3668669, 3668669, 3668669, 3500250, 3500250, 3134166, 3500250, 3500250, 4564890, 4330601, 3245655, 3245655, 3245655, 3245655, 4330601, 4330601, 4330601, 4330601, 5981255, 3581519, 3581519, 2388858, 2170225]⟩,
⟨49888,112331280479,10361101764,0,61995776,0,61995776,[121452922, 121452922, 121452922, 121452922, 121452922, 112399743, 112399743, 125398593, 112399743, 112399743, 94228235, 91816082, 130594345, 130594345, 130594345, 130594345, 91816082, 91816082, 91816082, 91816082, 69522435, 110062384, 110062384, 161370953, 175429710],[3227997, 3227997, 3227997, 3227997, 3227997, 3500250, 3500250, 3117524, 3500250, 3500250, 4208771, 4330601, 2980872, 2980872, 2980872, 2980872, 4330601, 4330601, 4330601, 4330601, 5776957, 3581519, 3581519, 2381588, 2170225]⟩,
⟨53272,112359125512,13485540288,0,61995776,0,61995776,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 125398593, 113514862, 113514862, 87981922, 91816082, 121937352, 121937352, 121937352, 121937352, 91816082, 91816082, 91816082, 91816082, 67528464, 110239010, 110062384, 160984205, 175429710],[3613531, 3613531, 3613531, 3613531, 3613531, 3461479, 3461479, 3117524, 3461479, 3461479, 4524253, 4330601, 3214433, 3214433, 3214433, 3214433, 4330601, 4330601, 4330601, 4330601, 5957942, 3575377, 3581519, 2388029, 2170225]⟩,
⟨58946,112513742644,15989965019,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 125398593, 116078427, 116078427, 89831621, 91816082, 124500917, 124500917, 124500917, 124500917, 91816082, 91816082, 91816082, 91816082, 68118931, 111219776, 110062384, 161098731, 175429710],[3486773, 3486773, 3486773, 3486773, 3486773, 3378474, 3378474, 3117524, 3378474, 3378474, 4430830, 4330601, 3142658, 3142658, 3142658, 3142658, 4330601, 4330601, 4330601, 4330601, 5904348, 3541277, 3581519, 2386122, 2170225]⟩,
⟨51784,112331280479,10821914099,0,61995776,0,61995776,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 83591062, 91816082, 115851898, 115851898, 115851898, 115851898, 91816083, 91816083, 91816083, 91816083, 66126796, 110062384, 110062384, 160712339, 176356497],[3940312, 3940312, 3940312, 3940312, 3940312, 3673065, 3673065, 3288685, 3673065, 3673065, 4776298, 4330601, 3384816, 3384816, 3384816, 3384816, 4330601, 4330601, 4330601, 4330601, 6085166, 3581519, 3581519, 2392556, 2159032]⟩,
⟨46746,112331280479,8313939889,0,61995776,0,61995776,[125398593, 125398593, 125398593, 125398593, 125398593, 112399743, 112399743, 125398593, 112399743, 112399743, 99801924, 91816083, 138319123, 138319123, 138319123, 138319123, 91816083, 91816083, 91816083, 91816083, 71301690, 110062384, 110062384, 161716055, 175429710],[3117524, 3117524, 3117524, 3117524, 3117524, 3500250, 3500250, 3117524, 3500250, 3500250, 3969291, 4330601, 2811240, 2811240, 2811240, 2811240, 4330601, 4330601, 4330601, 4330601, 5631563, 3581519, 3581519, 2375842, 2170225]⟩,
⟨49416,112331280479,10197200090,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 124060902, 111730305, 111730305, 86694304, 91816083, 120152795, 120152795, 120152795, 120152795, 91816083, 91816083, 91816083, 91816083, 67117425, 110062384, 110062384, 160904480, 175429710],[3701770, 3701770, 3701770, 3701770, 3701770, 3523526, 3523526, 3154977, 3523526, 3523526, 4591737, 4330601, 3264398, 3264398, 3264398, 3264398, 4330601, 4330601, 4330601, 4330601, 5995250, 3581519, 3581519, 2389356, 2170225]⟩,
⟨48940,112836657147,10731709135,0,61995776,0,61995776,[111871235, 111871235, 111871235, 111871235, 111871235, 115434225, 115434225, 125398593, 115434225, 115434225, 89366808, 91816082, 123856715, 123856715, 123856715, 123856715, 91816082, 91816082, 91816082, 91816082, 67970552, 113268084, 110062384, 161069952, 175429710],[3518626, 3518626, 3518626, 3518626, 3518626, 3396510, 3396510, 3117524, 3396510, 3396510, 4454306, 4330601, 3160694, 3160694, 3160694, 3160694, 4330601, 4330601, 4330601, 4330601, 5917815, 3470059, 3581519, 2386601, 2170225]⟩,
⟨54848,112348664622,12987216736,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095932, 125398593, 113095932, 113095932, 91047655, 91816083, 126186263, 126186263, 126186263, 126186263, 91816083, 91816083, 91816083, 91816083, 68507118, 110172655, 110062384, 161174023, 175429710],[3403513, 3403513, 3403513, 3403513, 3403513, 3476044, 3476044, 3117524, 3476044, 3476044, 4369412, 4330601, 3095471, 3095471, 3095471, 3095471, 4330601, 4330601, 4330601, 4330601, 5869114, 3577685, 3581519, 2384868, 2170225]⟩,
⟨50132,112727450834,10251812680,0,61995776,0,61995776,[102254436, 102254436, 102254436, 102254436, 102254436, 108671906, 108671906, 120664976, 108671906, 108671906, 84487565, 94698049, 117094395, 117094395, 117094395, 117094395, 94698049, 94698049, 94698049, 94698049, 66412982, 112101436, 112575368, 160767847, 176402439],[3865618, 3865618, 3865618, 3865618, 3865618, 3629864, 3629864, 3250058, 3629864, 3629864, 4722980, 4185042, 3350028, 3350028, 3350028, 3350028, 4185042, 4185042, 4185042, 4185042, 6059190, 3510622, 3494144, 2391632, 2158477]⟩,
⟨72374,124945105985,27158303485,0,61995776,0,61995776,[139266981, 139266981, 139266981, 139266981, 139266981, 134698307, 134698307, 149563661, 134698307, 134698307, 103266494, 125059470, 143120797, 143120797, 143120797, 143120797, 125059470, 125059470, 125059470, 125059470, 72407663, 116808223, 121791473, 161930568, 177364765],[2790425, 2790425, 2790425, 2790425, 2790425, 2890751, 2890751, 2578211, 2890751, 2890751, 3822836, 3127019, 2705797, 2705797, 2705797, 2705797, 3127019, 3127019, 3127019, 3127019, 5543524, 3358041, 3218518, 2372269, 2146854]⟩]
private theorem success : checkAll pk1_30_10_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_10_8_0 lg mn ≤ 116498541762771820 := by decide +kernel
theorem cert : Cert pk1_30_10_8_0 ![5000000000000,1490000000000,0,0] 116498541762771820 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_10_8_0 116498541762771820 ≤ 119040381855957332 := by decide +kernel
end pk1_30_10_8_0_v

namespace pk1_30_12_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![471763078843,0,0,346579130],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,1478464010,0,51075246],
![0,0,0,0],
![0,0,0,0],
![367768208492,62776561194,2912703002,84475978],
![0,0,0,588668504],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2620163221008,303487412340,0,378535880],
![4903369256141,155208295875,71416798054,1238177922],
![44055923685857,0,0,0],
![0,867076339938,64817854478,0],
![17337171977006,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2002550451496,118205983982,34531149017,329888310]
  | some i => match i.val with
    | 1 => ![440467563419,121461578292,18769791853,406680649]
    | 3 => ![415724972653,121634020100,18769791853,431492728]
    | 4 => ![415724972653,121634020100,18769791853,431492728]
    | 5 => ![1397627503662,100091475589,18739784366,705378030]
    | 7 => ![1419370200222,100091475589,18739784366,705378030]
    | 9 => ![1293568062342,100491829381,18739784366,705378030]
    | 10 => ![1529516179642,100091475589,18766402361,705378030]
    | 12 => ![1354666051496,101541564314,21440273110,611473054]
    | 13 => ![1819943199482,100091475589,18739784366,705378030]
    | 15 => ![1461173477482,100091475589,18739784366,705378030]
    | 16 => ![1530539251496,101142553727,20600952390,640655278]
    | 17 => ![1577561924262,100591714199,18739784366,705378030]
    | 18 => ![1749596851496,103272146530,23935997318,528750654]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121460798289,18768716141,135946600,2863339,100334165,3946792,[72978406, 72978406, 72978406, 72978406, 72978406, 97522992, 97522992, 68485741, 97522992, 97522992, 62445033, 75623200, 136839670, 136839670, 136839670, 136839670, 75623200, 75623200, 75623200, 75623200, 60738826, 107646313, 109751043, 159667295, 175429710],[5498091, 5498091, 5498091, 5498091, 5498091, 4065626, 4065626, 5871054, 4065626, 4065626, 6456399, 5296544, 2843728, 2843728, 2843728, 2843728, 5296544, 5296544, 5296544, 5296544, 6644448, 3665523, 3592344, 2409959, 2170225]⟩,
⟨66736,121460798289,18768716141,128310011,3036009,94698049,4185042,[70999001, 70999001, 70999001, 70999001, 70999001, 94877862, 94877862, 66628192, 94877862, 94877862, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 107343770, 109751043, 159592557, 175429710],[5655658, 5655658, 5655658, 5655658, 5655658, 4177441, 4177441, 6039656, 4177441, 4177441, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3676043, 3592344, 2411203, 2170225]⟩,
⟨66736,121460798289,18768716141,128310011,3036009,94698049,4185042,[70999001, 70999001, 70999001, 70999001, 70999001, 94877862, 94877862, 66628192, 94877862, 94877862, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 107343770, 109751043, 159592557, 175429710],[5655658, 5655658, 5655658, 5655658, 5655658, 4177441, 4177441, 6039656, 4177441, 4177441, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3676043, 3592344, 2411203, 2170225]⟩,
⟨53888,99972926646,15193069264,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 126617454, 126617454, 103936882, 126617454, 126617454, 86125242, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 68298113, 109751043, 109751043, 161133485, 175429710],[3520750, 3520750, 3520750, 3520750, 3520750, 3083398, 3083398, 3794498, 3083398, 3083398, 4625581, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5888084, 3592344, 3592344, 2385543, 2170225]⟩,
⟨49888,99972926646,13038516109,0,61995776,0,61995776,[113549578, 113549578, 113549578, 113549578, 113549578, 126617454, 126617454, 103936882, 126617454, 126617454, 87185966, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 68636722, 109751043, 109751043, 161199161, 175429710],[3460272, 3460272, 3460272, 3460272, 3460272, 3083398, 3083398, 3794498, 3083398, 3083398, 4564454, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5857350, 3592344, 3592344, 2384449, 2170225]⟩,
⟨53272,100469833972,15991956401,0,61995776,0,61995776,[103485406, 103485406, 103485406, 103485406, 103485406, 126617454, 126617454, 97114683, 126617454, 126617454, 81048678, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66677553, 112309167, 109751043, 160819163, 175429710],[3813582, 3813582, 3813582, 3813582, 3813582, 3083398, 3083398, 4082886, 3083398, 3083398, 4927503, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6035176, 3503400, 3592344, 2390777, 2170225]⟩,
⟨58946,99972926646,18765356005,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 126617454, 126617454, 103936882, 126617454, 126617454, 92559470, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 70352072, 109751043, 109751043, 161531868, 175429710],[3202565, 3202565, 3202565, 3202565, 3202565, 3083398, 3083398, 3794498, 3083398, 3083398, 4293055, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5707156, 3592344, 3592344, 2378909, 2170225]⟩,
⟨51784,101531123436,13231659206,0,61995776,0,61995776,[108373230, 108373230, 108373230, 108373230, 108373230, 140391171, 140391171, 101701605, 144822041, 144822041, 84029348, 87600335, 164546575, 164546575, 164546575, 164546575, 87600335, 87600335, 87600335, 87600335, 67629054, 113056248, 112935957, 161003715, 176597655],[3640249, 3640249, 3640249, 3640249, 3640249, 2765739, 2765739, 3888987, 2668439, 2668439, 4750232, 4543525, 2328706, 2328706, 2328706, 2328706, 4543525, 4543525, 4543525, 4543525, 5948812, 3477424, 3481607, 2387704, 2156119]⟩,
⟨46746,99972926646,10978280326,0,61995776,0,61995776,[122361265, 122361265, 122361265, 122361265, 122361265, 126617454, 126617454, 103936882, 126617454, 126617454, 106728016, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 74875010, 109751043, 109751043, 162409132, 175429710],[3202565, 3202565, 3202565, 3202565, 3202565, 3083398, 3083398, 3794498, 3083398, 3083398, 3697452, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5348298, 3592344, 3592344, 2364300, 2170225]⟩,
⟨49416,99972926646,12859178387,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 126617454, 126617454, 103936882, 126617454, 126617454, 89225345, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 69287740, 109751043, 109751043, 161325432, 175429710],[3355644, 3355644, 3355644, 3355644, 3355644, 3083398, 3083398, 3794498, 3083398, 3083398, 4461451, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5798260, 3592344, 3592344, 2382346, 2170225]⟩,
⟨48940,101132013446,13166403974,0,61995776,0,61995776,[122443084, 122443084, 122443084, 122443084, 122443084, 139195062, 139195062, 114905297, 139195062, 139195062, 92609365, 84581195, 158875487, 158875487, 158875487, 158875487, 84581195, 84581195, 84581195, 84581195, 70368000, 115206760, 111946192, 161534958, 177037338],[3200274, 3200274, 3200274, 3200274, 3200274, 2792005, 2792005, 3413134, 2792005, 2792005, 4290535, 4717411, 2423145, 2423145, 2423145, 2423145, 4717411, 4717411, 4717411, 4717411, 5705888, 3402879, 3516020, 2378857, 2150809]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 126617454, 126617454, 117175381, 126617454, 126617454, 94903391, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 71100308, 112947676, 109751043, 161676995, 175429710],[3094948, 3094948, 3094948, 3094948, 3094948, 3083398, 3083398, 3347761, 3083398, 3083398, 4176362, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5647594, 3481199, 3592344, 2376492, 2170225]⟩,
⟨50132,103258151587,12317146485,0,61995776,0,61995776,[139967696, 139967696, 139967696, 139967696, 139967696, 145566973, 145566973, 131351067, 149602658, 149602658, 103296147, 96577760, 181409576, 181409576, 181409576, 181409576, 96577760, 96577760, 96577760, 96577760, 73779475, 117885316, 115879028, 162196643, 177584982],[2775038, 2775038, 2775038, 2775038, 2775038, 2652081, 2652081, 2964255, 2577562, 2577562, 3821583, 4105583, 2098002, 2098002, 2098002, 2098002, 4105583, 4105583, 4105583, 4105583, 5434324, 3327884, 3384057, 2367839, 2144194]⟩,
⟨80774,118186217391,34529944380,0,61995776,0,61995776,[160203981, 160203981, 160203981, 160203981, 160203981, 183262943, 183262943, 150341574, 186732942, 186732942, 115636549, 134555521, 250671240, 252746180, 250671240, 250671240, 134555521, 134555521, 134555521, 134555521, 77718826, 120978339, 128329284, 162960715, 178217366],[2401022, 2401022, 2401022, 2401022, 2401022, 2075617, 2075617, 2565257, 2033708, 2033708, 3390846, 2893887, 1444965, 1434333, 1444965, 1444965, 2893887, 2893887, 2893887, 2893887, 5151585, 3241284, 3035470, 2355115, 2136557]⟩]
private theorem success : checkAll pk1_30_12_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_12_12_0 lg mn ≤ 123076201328660486 := by decide +kernel
theorem cert : Cert pk1_30_12_12_0 ![5000000000000,1490000000000,0,0] 123076201328660486 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_12_12_0 123076201328660486 ≤ 125716503911902698 := by decide +kernel
end pk1_30_12_12_0_v

namespace pk1_30_14_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258630296743,0,0,418418387],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,228069628],
![10538504121,16703745132,0,0],
![0,0,0,0],
![0,0,0,0],
![570362486472,36695931833,1057481016,484291188],
![0,20109522170,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2620163221009,458403111827,0,1671414452],
![4903369256141,0,69859632486,0],
![277604223127,0,0,0],
![43778319462730,867368936326,41732147410,0],
![17337171977006,0,24642872636,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448377269394,104620521987,31048332761,383254340]
  | some i => match i.val with
    | 1 => ![440467563417,113241067876,20625013840,406520032]
    | 3 => ![415724972651,113517825558,20625013840,433740624]
    | 4 => ![415724972651,113517825068,20625013840,433740624]
    | 5 => ![1071753231740,90839390288,20595006352,717258580]
    | 7 => ![1244815508860,90839390288,20595006352,717258580]
    | 9 => ![1001534081500,90839390288,20595006352,717258580]
    | 10 => ![1172989062320,91528248050,20638520079,716090036]
    | 12 => ![991888648400,91360784228,21810371624,674409140]
    | 13 => ![1373277051720,90839390288,20595006352,717258580]
    | 15 => ![1108680326260,90839390288,20595006352,717258580]
    | 16 => ![1001432777140,92183177669,20595006352,716677700]
    | 17 => ![1197915231840,91836754490,20595006352,716677700]
    | 18 => ![1232252869394,92493187370,23467114312,616805348]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,113240287873,20623938128,135946600,2863339,100334165,3946792,[67220893, 67220893, 67220893, 67220893, 67220893, 74737790, 74737790, 53275960, 75864421, 75864421, 62445033, 75623200, 136839670, 136839670, 136839670, 136839670, 75623200, 75623200, 75623200, 75623200, 60738826, 107646313, 107914763, 159667295, 175429710],[5985859, 5985859, 5985859, 5985859, 5985859, 5358039, 5358039, 7602072, 5279858, 5279858, 6456399, 5296544, 2843728, 2843728, 2843728, 2843728, 5296544, 5296544, 5296544, 5296544, 6644448, 3665523, 3656190, 2409959, 2170225]⟩,
⟨66736,113240287873,20623938128,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 72092659, 72092659, 51418412, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353501, 107343771, 107914763, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 5568600, 5568600, 7884876, 5478916, 5478916, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3676043, 3656190, 2411203, 2170225]⟩,
⟨66736,113240287873,20623938128,128310011,3036009,94698049,4185042,[64841801, 64841801, 64841801, 64841801, 64841801, 72092659, 72092659, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 107343770, 107914763, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 5568600, 5568600, 7884876, 5478916, 5478916, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3676043, 3656190, 2411203, 2170225]⟩,
⟨53888,90718752715,17245962911,0,61995776,0,61995776,[103053160, 103053160, 103053160, 103053160, 103053160, 98492310, 98492310, 81253106, 115703589, 115703589, 80625128, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66542346, 107895049, 107895049, 160792938, 175429710],[3831854, 3831854, 3831854, 3831854, 3831854, 4024651, 4024651, 4915345, 3388969, 3388969, 4952693, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6047448, 3656875, 3656875, 2391214, 2170225]⟩,
⟨49888,90718752715,15043415659,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 98492310, 98492310, 94245758, 134204992, 134204992, 89068006, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 69237514, 107895049, 107895049, 161315690, 175429710],[3701770, 3701770, 3701770, 3701770, 3701770, 4024651, 4024651, 4207886, 2901584, 2901584, 4469398, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5802818, 3656875, 3656875, 2382509, 2170225]⟩,
⟨53272,90718752715,18047610188,0,61995776,0,61995776,[96301306, 96301306, 96301306, 96301306, 96301306, 98492310, 98492310, 75981388, 108196717, 108196717, 77199463, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65448792, 107895049, 107895049, 160580834, 175429710],[4117269, 4117269, 4117269, 4117269, 4117269, 4024651, 4024651, 5271767, 3646386, 3646386, 5187510, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6148031, 3656875, 3656875, 2394746, 2170225]⟩,
⟨58946,91513619847,20637473723,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 103994052, 103994052, 88853386, 126526309, 126526309, 85563937, 77945979, 146412040, 146412040, 146412040, 146412040, 77945979, 77945979, 77945979, 77945979, 68118931, 111078416, 107934687, 161098731, 175448483],[3486773, 3486773, 3486773, 3486773, 3486773, 3792510, 3792510, 4480238, 3085950, 3085950, 4658964, 5135872, 2633523, 2633523, 2633523, 2633523, 5135872, 5135872, 5135872, 5135872, 5904348, 3546192, 3655497, 2386122, 2169998]⟩,
⟨51784,91243946134,15526947606,0,61995776,0,61995776,[95373853, 95373853, 95373853, 95373853, 95373853, 102145917, 102145917, 75257250, 107165552, 107165552, 76728904, 82258165, 154511958, 154511958, 154511958, 154511958, 82258165, 82258165, 82258165, 82258165, 65298578, 111226450, 109348352, 160551699, 176223543],[4156474, 4156474, 4156474, 4156474, 4156474, 3870205, 3870205, 5321858, 3682239, 3682239, 5220060, 4855570, 2495809, 2495809, 2495809, 2495809, 4855570, 4855570, 4855570, 4855570, 6163452, 3541045, 3606345, 2395231, 2160637]⟩,
⟨46746,90718752715,12973389881,0,61995776,0,61995776,[106603833, 106603833, 106603833, 106603833, 106603833, 98492310, 98492310, 103890031, 139152738, 139152738, 95335042, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 71238101, 107895049, 107895049, 161703721, 175429710],[3701770, 3701770, 3701770, 3701770, 3701770, 4024651, 4024651, 3796478, 2792934, 2792934, 4158115, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5636625, 3656875, 3656875, 2376047, 2170225]⟩,
⟨49416,90718752715,14852519126,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 98492310, 98492310, 84025403, 119651311, 119651311, 82426620, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67117425, 107895049, 107895049, 160904480, 175429710],[3701770, 3701770, 3701770, 3701770, 3701770, 4024651, 4024651, 4750466, 3278439, 3278439, 4845552, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5995250, 3656875, 3656875, 2389356, 2170225]⟩,
⟨48940,92169267260,15030753921,0,61995776,0,61995776,[96291570, 96291570, 96291570, 96291570, 96291570, 107059260, 107059260, 75973786, 108185891, 108185891, 77194522, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 65447215, 111057911, 107914763, 160580528, 175429710],[4117681, 4117681, 4117681, 4117681, 4117681, 3685935, 3685935, 5272293, 3646763, 3646763, 5187852, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6148192, 3546905, 3656190, 2394751, 2170225]⟩,
⟨54848,91822474499,17560005021,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 105437974, 105437974, 90724727, 129191079, 129191079, 86779971, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 68507118, 111057911, 107914763, 161174023, 175429710],[3403513, 3403513, 3403513, 3403513, 3403513, 3742306, 3742306, 4385722, 3011687, 3011687, 4586642, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5869114, 3546905, 3656190, 2384868, 2170225]⟩,
⟨50132,92479290094,14668106830,0,61995776,0,61995776,[118485792, 118485792, 118485792, 118485792, 118485792, 108508644, 108508644, 93302609, 132861957, 132861957, 88455129, 88217671, 165706166, 165706166, 165706166, 165706166, 88217671, 88217671, 88217671, 88217671, 69041869, 114165535, 111302058, 161277743, 176824454],[3311072, 3311072, 3311072, 3311072, 3311072, 3635541, 3635541, 4255521, 2931077, 2931077, 4500353, 4512346, 2309396, 2309396, 2309396, 2309396, 4512346, 4512346, 4512346, 4512346, 5820576, 3438855, 3538416, 2383141, 2153380]⟩,
⟨72374,104610772411,31047174324,0,61995776,0,61995776,[139266981, 139266981, 139266981, 139266981, 139266981, 149274338, 149274338, 109528162, 155966978, 155966978, 98998810, 115367723, 216704236, 216704236, 216704236, 216704236, 115367723, 115367723, 115367723, 115367723, 72407663, 116808223, 120202665, 161930568, 177364765],[2790425, 2790425, 2790425, 2790425, 2790425, 2583029, 2583029, 3600093, 2471579, 2471579, 4003240, 3398372, 1724677, 1724677, 1724677, 1724677, 3398372, 3398372, 3398372, 3398372, 5543524, 3358041, 3263002, 2372269, 2146854]⟩]
private theorem success : checkAll pk1_30_14_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_14_12_0 lg mn ≤ 113905257085392979 := by decide +kernel
theorem cert : Cert pk1_30_14_12_0 ![5000000000000,1490000000000,0,0] 113905257085392979 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_14_12_0 113905257085392979 ≤ 116447097178578491 := by decide +kernel
end pk1_30_14_12_0_v

namespace pk1_30_14_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258630296743,0,0,418418387],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![10538504121,16703745132,0,228069628],
![0,0,0,0],
![0,0,0,0],
![1116180037232,21296024957,2805200852,415309993],
![0,60895536121,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2334888814000,437205459871,0,1461221605],
![5632854796917,0,75026560584,0],
![43065895001329,0,0,85653156],
![0,647407713129,34817499476,0],
![17337171977006,215772768079,24642872636,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448377269395,104620521987,31048332761,383175914]
  | some i => match i.val with
    | 1 => ![440467563418,113241067876,20625013840,406520032]
    | 3 => ![415724972652,113517825068,20625013840,433740624]
    | 4 => ![415724972652,113517825068,20625013840,433740624]
    | 5 => ![1071753231741,90827107299,20595006352,674923530]
    | 7 => ![1244815508861,90827107299,20595006352,674923530]
    | 9 => ![1001534081501,91038636550,20595006352,674923530]
    | 10 => ![1172989062321,91528248050,20638520079,674450346]
    | 12 => ![985724069395,91608691533,21884926122,638798730]
    | 13 => ![1373277051721,90827107299,20595006352,674923530]
    | 15 => ![1108680326261,90827107299,20595006352,674923530]
    | 16 => ![1001432777141,92183177669,20595006352,674923530]
    | 17 => ![1197915231841,91836754490,20595006352,674923530]
    | 18 => ![1197802869395,93839241866,23846135714,583888186]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,113240287873,20623938128,135946600,2863339,100334165,3946792,[67220893, 67220893, 67220893, 67220893, 67220893, 74737790, 74737790, 53275960, 75864421, 75864421, 89072877, 81553325, 158106798, 158106798, 158106798, 158106798, 81553325, 81553325, 81553325, 81553325, 64796372, 119449474, 116068829, 159667295, 175429710],[5985859, 5985859, 5985859, 5985859, 5985859, 5358039, 5358039, 7602072, 5279858, 5279858, 4469152, 4897490, 2435945, 2435945, 2435945, 2435945, 4897490, 4897490, 4897490, 4897490, 6215008, 3284090, 3378743, 2409959, 2170225]⟩,
⟨66736,113240287873,20623938128,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 72092659, 72092659, 51418411, 73219290, 73219290, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 119449474, 116068829, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 5568600, 5568600, 7884876, 5478916, 5478916, 4530117, 4963218, 2435945, 2435945, 2435945, 2435945, 4963218, 4963218, 4963218, 4963218, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨66736,113240287873,20623938128,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 72092659, 72092659, 51418411, 73219290, 73219290, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 119449474, 116068829, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 5568600, 5568600, 7884876, 5478916, 5478916, 4530117, 4963218, 2435945, 2435945, 2435945, 2435945, 4963218, 4963218, 4963218, 4963218, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨53888,90718752715,17245962911,0,61995776,0,61995776,[103053160, 103053160, 103053160, 103053160, 103053160, 98492310, 98492310, 81253106, 115703589, 115703589, 107252972, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70599892, 119449474, 116068829, 160792938, 175429710],[3831854, 3831854, 3831854, 3831854, 3831854, 4024651, 4024651, 4915345, 3388969, 3388969, 3679200, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5687429, 3284090, 3378743, 2391214, 2170225]⟩,
⟨49888,90718752715,15043415659,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 98492310, 98492310, 94245758, 134204992, 134204992, 115695850, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 73295060, 119449474, 116068829, 161315690, 175429710],[3701770, 3701770, 3701770, 3701770, 3701770, 4024651, 4024651, 4207886, 2901584, 2901584, 3389185, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5472885, 3284090, 3378743, 2382509, 2170225]⟩,
⟨53272,90718752715,18047610188,0,61995776,0,61995776,[96301306, 96301306, 96301306, 96301306, 96301306, 98492310, 98492310, 75981388, 108196717, 108196717, 103827307, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 69506338, 119449474, 116068829, 160580834, 175429710],[4117269, 4117269, 4117269, 4117269, 4117269, 4024651, 4024651, 5271767, 3646386, 3646386, 3799130, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5778418, 3284090, 3378743, 2394746, 2170225]⟩,
⟨58946,91513619847,20637473723,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 103994052, 103994052, 88853386, 126526309, 126526309, 112191782, 84232741, 158220958, 158220958, 158220958, 158220958, 84232741, 84232741, 84232741, 84232741, 72176477, 119469979, 116088753, 161098731, 175448483],[3486773, 3486773, 3486773, 3486773, 3486773, 3792510, 3792510, 4480238, 3085950, 3085950, 3507481, 4738135, 2434044, 2434044, 2434044, 2434044, 4738135, 4738135, 4738135, 4738135, 5561928, 3283516, 3378185, 2386122, 2169998]⟩,
⟨51784,91501391156,15469506137,0,61995776,0,61995776,[94781093, 94781093, 94781093, 94781093, 94781093, 103936882, 103936882, 74794435, 106506508, 106506508, 103056001, 88813108, 166824621, 166824621, 166824621, 166824621, 88813108, 88813108, 88813108, 88813108, 69260119, 120549985, 117590336, 160533078, 176208132],[4181532, 4181532, 4181532, 4181532, 4181532, 3794498, 3794498, 5353872, 3705154, 3705154, 3831734, 4482272, 2290770, 2290770, 2290770, 2290770, 4482272, 4482272, 4482272, 4482272, 5800767, 3253277, 3336143, 2395541, 2160824]⟩,
⟨46746,90718752715,12973389881,0,61995776,0,61995776,[106603833, 106603833, 106603833, 106603833, 106603833, 98492310, 98492310, 103890031, 139152738, 139152738, 121962887, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 75295647, 119449474, 116068829, 161703721, 175429710],[3701770, 3701770, 3701770, 3701770, 3701770, 4024651, 4024651, 3796478, 2792934, 2792934, 3213718, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5319202, 3284090, 3378743, 2376047, 2170225]⟩,
⟨49416,90718752715,14852519126,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 98492310, 98492310, 84025403, 119651311, 119651311, 109054464, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 71174971, 119449474, 116068829, 160904480, 175429710],[3701770, 3701770, 3701770, 3701770, 3701770, 4024651, 4024651, 4750466, 3278439, 3278439, 3616563, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5641651, 3284090, 3378743, 2389356, 2170225]⟩,
⟨48940,92169267260,15030753921,0,61995776,0,61995776,[96291570, 96291570, 96291570, 96291570, 96291570, 107059260, 107059260, 75973786, 108185891, 108185891, 103822367, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 69504761, 119449474, 116068829, 160580528, 175429710],[4117681, 4117681, 4117681, 4117681, 4117681, 3685935, 3685935, 5272293, 3646763, 3646763, 3799338, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5778561, 3284090, 3378743, 2394751, 2170225]⟩,
⟨54848,91822474499,17560005021,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 105437974, 105437974, 90724727, 129191079, 129191079, 113407815, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 72564664, 119449474, 116068829, 161174023, 175429710],[3403513, 3403513, 3403513, 3403513, 3403513, 3742306, 3742306, 4385722, 3011687, 3011687, 3465200, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5531027, 3284090, 3378743, 2384868, 2170225]⟩,
⟨50132,93826351031,14374301511,0,61995776,0,61995776,[115173299, 115173299, 115173299, 115173299, 115173299, 114806271, 114806271, 90716277, 129179048, 129179048, 113402325, 95867818, 180076036, 180076036, 180076036, 180076036, 95867818, 95867818, 95867818, 95867818, 72562912, 123395406, 119903083, 161173683, 176738329],[3403816, 3403816, 3403816, 3403816, 3403816, 3416577, 3416577, 4386149, 3011952, 3011952, 3465391, 4135594, 2114108, 2114108, 2114108, 2114108, 4135594, 4135594, 4135594, 4135594, 5531166, 3173610, 3271390, 2384873, 2154420]⟩,
⟨72374,104610772411,31047174324,0,61995776,0,61995776,[139266981, 139266981, 139266981, 139266981, 139266981, 149274338, 149274338, 109528162, 155966978, 155966978, 125626654, 115021224, 228513154, 228513154, 228513154, 228513154, 115021224, 115021224, 115021224, 115021224, 76465209, 128913927, 128356731, 161930568, 177364765],[2790425, 2790425, 2790425, 2790425, 2790425, 2583029, 2583029, 3600093, 2471579, 2471579, 3111139, 3409104, 1627433, 1627433, 1627433, 1627433, 3409104, 3409104, 3409104, 3409104, 5238300, 3019101, 3034701, 2372269, 2146854]⟩]
private theorem success : checkAll pk1_30_14_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_14_4_0 lg mn ≤ 116113417122126370 := by decide +kernel
theorem cert : Cert pk1_30_14_4_0 ![5000000000000,1490000000000,0,0] 116113417122126370 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_14_4_0 116113417122126370 ≤ 118655257215311882 := by decide +kernel
end pk1_30_14_4_0_v

namespace pk1_30_14_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258630296743,0,0,418418387],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![228687835844,0,0,39953221],
![0,0,0,0],
![0,0,0,2896742],
![0,0,0,0],
![0,0,0,0],
![399529043004,61120809079,0,109875941],
![0,0,6416251542,444179970],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2572847332752,303540012504,0,561438250],
![4903369256141,155563912133,68638481335,1225431147],
![44055923685857,0,0,0],
![0,867070806169,40152806271,0],
![17337171977006,0,24635281922,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448377269396,121992892730,27724211651,383254337]
  | some i => match i.val with
    | 1 => ![440467563419,124543194252,18074326317,406520032]
    | 3 => ![415724972653,124715636061,18074326317,432399505]
    | 4 => ![415724972653,124715636061,18074326317,432399505]
    | 5 => ![1071753231742,102822925470,18044318830,661500881]
    | 7 => ![1233910723522,102822925470,18044318830,661500881]
    | 9 => ![1068516458122,102946597238,18044318830,661500881]
    | 10 => ![1172989062322,103230907208,18070936825,661500881]
    | 12 => ![998335379782,102822925470,18044318830,661500881]
    | 13 => ![1376326776442,102822925470,18044318830,661500881]
    | 15 => ![1108680326262,102822925470,18044318830,661500881]
    | 16 => ![1122453084382,103336971829,18044318830,661500881]
    | 17 => ![1197915231842,102900117042,18044318830,661500881]
    | 18 => ![1133514869396,103655677413,20754448697,567260945]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124542414249,18073250605,135946600,2863339,100334165,3946792,[67220893, 67220893, 67220893, 67220893, 67220893, 75466498, 75466498, 69653538, 75466498, 75466498, 64753350, 78418656, 107964386, 107964386, 107964386, 107964386, 78418656, 78418656, 78418656, 78418656, 60738826, 107646313, 109786145, 159667295, 175429710],[5985859, 5985859, 5985859, 5985859, 5985859, 5307384, 5307384, 5765058, 5307384, 5307384, 6219425, 5103176, 3654464, 3654464, 3654464, 3654464, 5103176, 5103176, 5103176, 5103176, 6644448, 3665523, 3591123, 2409959, 2170225]⟩,
⟨66736,124542414249,18073250605,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 107343770, 109786145, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 5460238, 5460238, 5933660, 5460238, 5460238, 6343344, 5204292, 3724440, 3724440, 3724440, 3724440, 5204292, 5204292, 5204292, 5204292, 6688871, 3676043, 3591123, 2411203, 2170225]⟩,
⟨66736,124542414249,18073250605,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 107343770, 109786145, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 5460238, 5460238, 5933660, 5460238, 5460238, 6343344, 5204292, 3724440, 3724440, 3724440, 3724440, 5204292, 5204292, 5204292, 5204292, 6688871, 3676043, 3591123, 2411203, 2170225]⟩,
⟨53888,102704460117,14587121316,0,61995776,0,61995776,[103053160, 103053160, 103053160, 103053160, 103053160, 104400062, 104400062, 97630684, 104400062, 104400062, 82933445, 87986220, 138276375, 138276375, 138276375, 138276375, 87986220, 87986220, 87986220, 87986220, 66542346, 109786145, 109786145, 160792938, 175429710],[3831854, 3831854, 3831854, 3831854, 3831854, 3778393, 3778393, 4061074, 3778393, 3778393, 4815409, 4524036, 2812179, 2812179, 2812179, 2812179, 4524036, 4524036, 4524036, 4524036, 6047448, 3591123, 3591123, 2391214, 2170225]⟩,
⟨49888,102704460117,12446734469,0,61995776,0,61995776,[118645210, 118645210, 118645210, 118645210, 118645210, 104400063, 104400063, 109804656, 104400063, 104400063, 90844330, 87986221, 151466330, 151466330, 151466330, 151466330, 87986221, 87986221, 87986221, 87986221, 69067689, 109786145, 109786145, 161282751, 175429710],[3306608, 3306608, 3306608, 3306608, 3306608, 3778393, 3778393, 3590480, 3778393, 3778393, 4379681, 4524036, 2546527, 2546527, 2546527, 2546527, 4524036, 4524036, 4524036, 4524036, 5818233, 3591123, 3591123, 2383057, 2170225]⟩,
⟨53272,102829040700,15494605172,0,61995776,0,61995776,[102741905, 102741905, 102741905, 102741905, 102741905, 105515182, 105515183, 97387662, 105515183, 105515183, 82775524, 87986220, 138013071, 138013071, 138013071, 138013071, 87986220, 87986220, 87986220, 87986220, 66491934, 110576383, 109786145, 160783161, 175429710],[3845012, 3845012, 3845012, 3845012, 3845012, 3739621, 3739621, 4071347, 3739621, 3739621, 4824801, 4524036, 2817961, 2817961, 2817961, 2817961, 4524036, 4524036, 4524036, 4524036, 6052024, 3563647, 3591123, 2391377, 2170225]⟩,
⟨58946,103115440751,18069890469,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 108078747, 108078748, 105230963, 108078748, 108078748, 87872255, 87986220, 146510938, 146510938, 146510938, 146510938, 87986220, 87986220, 87986220, 87986220, 68118931, 112393073, 109786145, 161098731, 175429710],[3486773, 3486773, 3486773, 3486773, 3486773, 3650488, 3650488, 3749503, 3650488, 3650488, 4529792, 4524036, 2631352, 2631352, 2631352, 2631352, 4524036, 4524036, 4524036, 4524036, 5904348, 3500482, 3591123, 2386122, 2170225]⟩,
⟨51784,102704460117,12969862798,0,61995776,0,61995776,[95993731, 95993731, 95993731, 95993731, 95993731, 99806624, 99806624, 92118817, 99806624, 99806624, 79351726, 87986220, 132304513, 132304513, 132304513, 132304513, 87986220, 87986220, 87986220, 87986220, 65398976, 109786145, 109786145, 160571172, 175429710],[4130271, 4130271, 4130271, 4130271, 4130271, 3969092, 3969092, 4315311, 3969092, 3969092, 5038633, 4524036, 2943318, 2943318, 2943318, 2943318, 4524036, 4524036, 4524036, 4524036, 6153145, 3591123, 3591123, 2394907, 2170225]⟩,
⟨46746,102704460117,10389388376,0,61995776,0,61995776,[131707428, 131707428, 131707428, 131707428, 131707428, 104400062, 104400062, 120496567, 104400062, 104400062, 97792142, 87986220, 163050538, 163050538, 163050538, 163050538, 87986220, 87986220, 87986220, 87986220, 71285596, 109786145, 109786145, 161712933, 175429710],[2956430, 2956430, 2956430, 2956430, 2956430, 3778393, 3778393, 3254773, 3778393, 3778393, 4054248, 4524036, 2353619, 2353619, 2353619, 2353619, 4524036, 4524036, 4524036, 4524036, 5632845, 3591123, 3591123, 2375894, 2170225]⟩,
⟨49416,102704460117,12270808535,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 104400063, 104400063, 100402980, 104400063, 104400063, 84734937, 87986220, 141280034, 141280034, 141280034, 141280034, 87986220, 87986220, 87986220, 87986220, 67117425, 109786145, 109786145, 160904480, 175429710],[3701770, 3701770, 3701770, 3701770, 3701770, 3778393, 3778393, 3943883, 3778393, 3778393, 4708268, 4524036, 2746220, 2746220, 2746220, 2746220, 4524036, 4524036, 4524036, 4524036, 5995250, 3591123, 3591123, 2389356, 2170225]⟩,
⟨48940,103319181525,12711448917,0,61995776,0,61995776,[107928138, 107928138, 107928138, 107928138, 107928138, 109902430, 109902430, 101436972, 109902430, 109902430, 85406846, 87986220, 142400318, 142400318, 142400318, 142400318, 87986220, 87986220, 87986220, 87986220, 67331914, 112822946, 109786145, 160946082, 175429710],[3655725, 3655725, 3655725, 3655725, 3655725, 3587080, 3587080, 3900174, 3587080, 3587080, 4668307, 4524036, 2721619, 2721619, 2721619, 2721619, 4524036, 4524036, 4524036, 4524036, 5975782, 3485536, 3591123, 2388664, 2170225]⟩,
⟨54848,102782237963,15118408326,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 105096251, 105096252, 107102304, 105096252, 105096252, 89088288, 87986221, 148538452, 148538452, 148538452, 148538452, 87986221, 87986221, 87986221, 87986221, 68507118, 110279505, 109786145, 161174023, 175429710],[3403513, 3403513, 3403513, 3403513, 3403513, 3754187, 3754187, 3684438, 3754187, 3754187, 4468374, 4524036, 2595283, 2595283, 2595283, 2595283, 4524036, 4524036, 4524036, 4524036, 5869114, 3573969, 3591123, 2384868, 2170225]⟩,
⟨50132,103627103524,12236674965,0,61995776,0,61995776,[108991740, 108991740, 108991740, 108991740, 108991740, 110802175, 110802175, 102267413, 110802175, 110802175, 85946482, 94698049, 143300063, 143300063, 143300063, 143300063, 94698049, 94698049, 94698049, 94698049, 67504179, 112958201, 112982428, 160979494, 176577609],[3618744, 3618744, 3618744, 3618744, 3618744, 3555797, 3555797, 3865069, 3555797, 3555797, 4636213, 4185042, 2701861, 2701861, 2701861, 2701861, 4185042, 4185042, 4185042, 4185042, 5960146, 3480833, 3479991, 2388107, 2156361]⟩,
⟨72374,121992112727,27723053214,0,61995776,0,61995776,[139266981, 139266981, 139266981, 139266981, 139266981, 136413246, 136413246, 125905739, 136413246, 136413246, 101307127, 122686606, 168911134, 168911134, 168911134, 168911134, 122686606, 122686606, 122686606, 122686606, 72407663, 116808223, 121161979, 161930568, 177364765],[2790425, 2790425, 2790425, 2790425, 2790425, 2853092, 2853092, 3103325, 2853092, 2853092, 3905663, 3193456, 2256025, 2256025, 2256025, 2256025, 3193456, 3193456, 3193456, 3193456, 5543524, 3358041, 3236143, 2372269, 2146854]⟩]
private theorem success : checkAll pk1_30_14_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_14_8_0 lg mn ≤ 115176181917335138 := by decide +kernel
theorem cert : Cert pk1_30_14_8_0 ![5000000000000,1490000000000,0,0] 115176181917335138 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_14_8_0 115176181917335138 ≤ 117718022010520650 := by decide +kernel
end pk1_30_14_8_0_v

namespace pk1_30_18_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258630296743,0,0,418418387],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![543811349731,0,0,45524540],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1246573359150,14522079595,3992263449,0],
![0,79031583360,7602056764,483780886],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1837642941657,390197939447,0,494401867],
![4478572147332,0,72754242144,1069800158],
![0,0,0,153467790],
![42317568607083,690981627188,51222463910,0],
![16790647291951,202935489934,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448377216267,125460907436,27076792507,382702649]
  | some i => match i.val with
    | 1 => ![440467429084,128372963888,17210015895,406520032]
    | 3 => ![415725206353,128372963888,17210015895,432399505]
    | 4 => ![415725206353,128372963888,17210015895,432399505]
    | 5 => ![1118581203347,112422672468,17180008933,531356447]
    | 7 => ![1263110743307,112422672468,17180008933,531356447]
    | 9 => ![1135073950427,112422672468,17180008933,531356447]
    | 10 => ![1172988927987,112533903152,17180008933,531356447]
    | 12 => ![1045070303096,112662512690,18527775615,539823371]
    | 13 => ![1377360211427,112422672468,17180008933,531356447]
    | 15 => ![1108680191927,112422672468,17180008933,531356447]
    | 16 => ![1163461352247,112453430714,17180008933,531356447]
    | 17 => ![1197915428567,112422672468,17180008933,531356447]
    | 18 => ![1072928703096,112451147630,22949423151,525158485]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128372183885,17208940183,135946600,2863339,100334165,3946792,[67220893, 67220893, 67220893, 67220893, 67220893, 84037095, 84037095, 93311459, 84037095, 84037095, 121449995, 91930650, 168321974, 168321974, 168321974, 168321974, 91930650, 91930650, 91930650, 91930650, 67388104, 123213799, 119726616, 154422962, 169722927],[5985859, 5985859, 5985859, 5985859, 5985859, 4749771, 4749771, 4255074, 4749771, 4749771, 3228079, 4324815, 2265836, 2265836, 2265836, 2265836, 4324815, 4324815, 4324815, 4324815, 5970682, 3178695, 3276330, 2497291, 2242506]⟩,
⟨66736,128372183885,17208940183,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 154348225, 169722927],[6210345, 6210345, 6210345, 6210345, 6210345, 4849266, 4849266, 4348893, 4849266, 4849266, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨66736,128372183885,17208940183,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 154348225, 169722927],[6210345, 6210345, 6210345, 6210345, 6210345, 4849266, 4849266, 4348893, 4849266, 4849266, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨53888,112331280479,12451561890,0,61995776,0,61995776,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 124804219, 112399742, 112399742, 141914604, 103503336, 194418429, 194418429, 170456466, 194418429, 103503336, 103503336, 103503336, 103503336, 73920895, 123213798, 119726616, 155690054, 169722927],[3668669, 3668669, 3668669, 3668669, 3668669, 3500250, 3500250, 3134166, 3500250, 3500250, 2732285, 3812824, 1940884, 1940884, 2230291, 1940884, 3812824, 3812824, 3812824, 3812824, 5423066, 3178695, 3276330, 2476190, 2242506]⟩,
⟨49888,112331280479,10361101764,0,61995776,0,61995776,[121452922, 121452922, 121452922, 121452922, 121452922, 112399743, 112399743, 125398593, 112399743, 112399743, 148965514, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 76171713, 123213798, 119726616, 156126620, 169722927],[3227997, 3227997, 3227997, 3227997, 3227997, 3500250, 3500250, 3117524, 3500250, 3500250, 2588172, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5258602, 3178695, 3276330, 2468920, 2242506]⟩,
⟨53272,112359125512,13485540288,0,61995776,0,61995776,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 125398593, 113514862, 113514862, 142719201, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74177742, 123213798, 119726616, 155739872, 169722927],[3613531, 3613531, 3613531, 3613531, 3613531, 3461479, 3461479, 3117524, 3461479, 3461479, 2714616, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5402620, 3178695, 3276330, 2475361, 2242506]⟩,
⟨58946,112513742644,15989965019,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 125398593, 116078427, 116078427, 144568900, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74768209, 123213798, 119726616, 155854398, 169722927],[3486773, 3486773, 3486773, 3486773, 3486773, 3378474, 3378474, 3117524, 3378474, 3378474, 2673998, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5355686, 3178695, 3276330, 2473454, 2242506]⟩,
⟨51784,112331280479,10821914099,0,61995776,0,61995776,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 138328340, 104706585, 191714287, 191714287, 191714287, 191714287, 104706585, 104706585, 104706585, 104706585, 72776074, 123213798, 121316355, 155468006, 170649714],[3940312, 3940312, 3940312, 3940312, 3940312, 3673065, 3673065, 3288685, 3673065, 3673065, 2811038, 3767736, 1973544, 1973544, 1973544, 1973544, 3767736, 3767736, 3767736, 3767736, 5514198, 3178695, 3231820, 2479888, 2227957]⟩,
⟨46746,112331280479,8313939889,0,61995776,0,61995776,[125398593, 125398593, 125398593, 125398593, 125398593, 112399743, 112399743, 125398593, 112399743, 112399743, 154539202, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 77950968, 123213798, 119726616, 156471722, 169722927],[3117524, 3117524, 3117524, 3117524, 3117524, 3500250, 3500250, 3117524, 3500250, 3500250, 2495355, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5135527, 3178695, 3276330, 2463174, 2242506]⟩,
⟨49416,112331280479,10197200090,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 124060902, 111730305, 111730305, 141431582, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 73766703, 123213798, 119726616, 155660147, 169722927],[3701770, 3701770, 3701770, 3701770, 3701770, 3523526, 3523526, 3154977, 3523526, 3523526, 2742892, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5435340, 3178695, 3276330, 2476688, 2242506]⟩,
⟨48940,112433171694,10815638555,0,61995776,0,61995776,[111871235, 111871235, 111871235, 111871235, 111871235, 115434225, 115434225, 125398593, 115434225, 115434225, 144104086, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 74619830, 123213798, 119726616, 155825619, 169722927],[3518626, 3518626, 3518626, 3518626, 3518626, 3396510, 3396510, 3117524, 3396510, 3396510, 2684205, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5367429, 3178695, 3276330, 2473933, 2242506]⟩,
⟨54848,112348664622,12987216736,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095932, 125398593, 113095932, 113095932, 145784934, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 75156396, 123213798, 119726616, 155929691, 169722927],[3403513, 3403513, 3403513, 3403513, 3403513, 3476044, 3476044, 3117524, 3476044, 3476044, 2647294, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5328834, 3178695, 3276330, 2472200, 2242506]⟩,
⟨50132,112356679996,10332680918,0,61995776,0,61995776,[103166181, 103166181, 103166181, 103166181, 103166181, 109313024, 109313024, 121376849, 109313024, 109313024, 139687432, 105735340, 193597903, 193597903, 193597903, 193597903, 105735340, 105735340, 105735340, 105735340, 73209929, 123239060, 126530562, 155552156, 170719360],[3827077, 3827077, 3827077, 3827077, 3827077, 3607573, 3607573, 3230127, 3607573, 3607573, 2781192, 3731967, 1950795, 1950795, 1950795, 1950795, 3731967, 3731967, 3731967, 3731967, 5479661, 3177988, 3085831, 2478487, 2227116]⟩,
⟨72374,125377372197,27075634070,0,61995776,0,61995776,[139266981, 139266981, 139266981, 139266981, 139266981, 134698307, 134698307, 149563661, 134698307, 134698307, 158003772, 119599754, 218983186, 218983186, 202924354, 202924354, 119599754, 119599754, 119599754, 119599754, 79056941, 134074824, 131358217, 156686236, 171657981],[2790425, 2790425, 2790425, 2790425, 2790425, 2890751, 2890751, 2578211, 2890751, 2890751, 2437661, 3279882, 1705910, 1705910, 1838152, 1838152, 3279882, 3279882, 3279882, 3279882, 5059024, 2904443, 2964098, 2459601, 2215779]⟩]
private theorem success : checkAll pk1_30_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_18_0_0 lg mn ≤ 118705811328518374 := by decide +kernel
theorem cert : Cert pk1_30_18_0_0 ![5000000000000,1490000000000,0,0] 118705811328518374 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_18_0_0 118705811328518374 ≤ 121247651421703886 := by decide +kernel
end pk1_30_18_0_0_v

namespace pk1_30_18_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258630296743,0,0,418418387],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![543811349731,0,0,45524540],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1246573359150,13990626504,11594320213,0],
![0,79563036451,0,483780886],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1837642941657,230020570628,0,1564202024],
![4478572147332,160177368819,72754242144,0],
![0,0,0,153467790],
![40230093928486,706813281545,22026628401,0],
![16133335159506,187103835577,23020065184,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448377232244,149284153287,22504852632,383198976]
  | some i => match i.val with
    | 1 => ![440467445061,128372963888,17210015895,406520032]
    | 3 => ![415725217395,128527707249,17210015895,432399505]
    | 4 => ![415725217395,128527707249,17210015895,432399505]
    | 5 => ![1118581219324,112422675468,17180008958,531356448]
    | 7 => ![1263110759284,112422675468,17180008958,531356448]
    | 9 => ![1135073966404,112422675468,17180008958,531356448]
    | 10 => ![1172988943964,112533903152,17180008958,531356448]
    | 12 => ![1045070314138,112676539453,18527759481,539823371]
    | 13 => ![1304145977344,112422672468,17180008958,531356448]
    | 15 => ![1108680207904,112422672468,17180008958,531356448]
    | 16 => ![1163461368224,112453430714,17180008958,531356448]
    | 17 => ![1197915444544,112422675468,17180008958,531356448]
    | 18 => ![1072928714138,112465174393,18076798658,525158486]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128372183885,17208940183,135946600,2863339,100334165,3946792,[67220893, 67220893, 67220893, 67220893, 67220893, 84037095, 84037095, 93311459, 84037095, 84037095, 121449995, 91930650, 168321974, 168321974, 168321974, 168321974, 91930650, 91930650, 91930650, 91930650, 67388104, 123213799, 119726616, 148117535, 162860960],[5985859, 5985859, 5985859, 5985859, 5985859, 4749771, 4749771, 4255074, 4749771, 4749771, 3228079, 4324815, 2265836, 2265836, 2265836, 2265836, 4324815, 4324815, 4324815, 4324815, 5970682, 3178695, 3276330, 2602293, 2356776]⟩,
⟨66736,128372183885,17208940183,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 148042798, 162860960],[6210345, 6210345, 6210345, 6210345, 6210345, 4849266, 4849266, 4348893, 4849266, 4849266, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3178695, 3276330, 2603537, 2356776]⟩,
⟨66736,128372183885,17208940183,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213799, 119726616, 148042798, 162860960],[6210345, 6210345, 6210345, 6210345, 6210345, 4849266, 4849266, 4348893, 4849266, 4849266, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3178695, 3276330, 2603537, 2356776]⟩,
⟨53888,112331280479,12451561890,0,61995776,0,61995776,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 124804219, 112399742, 112399742, 141914604, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 73920895, 123213799, 119726616, 149384627, 162860960],[3668669, 3668669, 3668669, 3668669, 3668669, 3500250, 3500250, 3134166, 3500250, 3500250, 2732285, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5423066, 3178695, 3276330, 2581192, 2356776]⟩,
⟨49888,112331280479,10361101764,0,61995776,0,61995776,[121452922, 121452922, 121452922, 121452922, 121452922, 112399742, 112399742, 125398593, 112399742, 112399742, 148965514, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 76171713, 123213799, 119726616, 149821193, 162860960],[3227997, 3227997, 3227997, 3227997, 3227997, 3500250, 3500250, 3117524, 3500250, 3500250, 2588172, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5258602, 3178695, 3276330, 2573922, 2356776]⟩,
⟨53272,112359125512,13485540288,0,61995776,0,61995776,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 125398593, 113514862, 113514862, 142719201, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74177742, 123213799, 119726616, 149434445, 162860960],[3613531, 3613531, 3613531, 3613531, 3613531, 3461479, 3461479, 3117524, 3461479, 3461479, 2714616, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5402620, 3178695, 3276330, 2580363, 2356776]⟩,
⟨58946,112513742644,15989965019,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 125398593, 116078427, 116078427, 144568900, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74768209, 123213798, 119726616, 149548971, 162860960],[3486773, 3486773, 3486773, 3486773, 3486773, 3378474, 3378474, 3117524, 3378474, 3378474, 2673998, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5355686, 3178695, 3276330, 2578456, 2356776]⟩,
⟨51784,112331280479,10821914099,0,61995776,0,61995776,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 138328340, 104706585, 191714287, 191714287, 191714287, 191714287, 104706585, 104706585, 104706585, 104706585, 72776074, 123213798, 121316355, 149162579, 163787747],[3940312, 3940312, 3940312, 3940312, 3940312, 3673065, 3673065, 3288685, 3673065, 3673065, 2811038, 3767736, 1973544, 1973544, 1973544, 1973544, 3767736, 3767736, 3767736, 3767736, 5514198, 3178695, 3231820, 2584890, 2341342]⟩,
⟨46746,112331280479,8313939889,0,61995776,0,61995776,[125398593, 125398593, 125398593, 125398593, 125398593, 112399743, 112399743, 125398593, 112399743, 112399743, 150967415, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 76810768, 123213798, 119726616, 149945144, 162860960],[3117524, 3117524, 3117524, 3117524, 3117524, 3500250, 3500250, 3117524, 3500250, 3500250, 2554835, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5214397, 3178695, 3276330, 2571858, 2356776]⟩,
⟨49416,112331280479,10197200090,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 124060902, 111730305, 111730305, 141431582, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 73766703, 123213798, 119726616, 149354720, 162860960],[3701770, 3701770, 3701770, 3701770, 3701770, 3523526, 3523526, 3154977, 3523526, 3523526, 2742892, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5435340, 3178695, 3276330, 2581690, 2356776]⟩,
⟨48940,112433171694,10815638555,0,61995776,0,61995776,[111871235, 111871235, 111871235, 111871235, 111871235, 115434225, 115434225, 125398593, 115434225, 115434225, 144104086, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74619830, 123213799, 119726616, 149520192, 162860960],[3518626, 3518626, 3518626, 3518626, 3518626, 3396510, 3396510, 3117524, 3396510, 3396510, 2684205, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5367429, 3178695, 3276330, 2578935, 2356776]⟩,
⟨54848,112348664622,12987216736,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095932, 125398593, 113095932, 113095932, 145784934, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 75156396, 123213799, 119726616, 149624264, 162860960],[3403513, 3403513, 3403513, 3403513, 3403513, 3476044, 3476044, 3117524, 3476044, 3476044, 2647294, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5328834, 3178695, 3276330, 2577202, 2356776]⟩,
⟨50132,112356679996,10332680918,0,61995776,0,61995776,[103166181, 103166181, 103166181, 103166181, 103166181, 109313024, 109313024, 121376849, 109313024, 109313024, 139687432, 105735340, 193597903, 193597903, 193597903, 193597903, 105735340, 105735340, 105735340, 105735340, 73209929, 123239060, 120784151, 149246729, 163857393],[3827077, 3827077, 3827077, 3827077, 3827077, 3607573, 3607573, 3230127, 3607573, 3607573, 2781192, 3731967, 1950795, 1950795, 1950795, 1950795, 3731967, 3731967, 3731967, 3731967, 5479661, 3177988, 3246721, 2583489, 2340183]⟩,
⟨72374,149283373284,22503694195,0,61995776,0,61995776,[139266981, 139266981, 139266981, 139266981, 139266981, 134698307, 134698307, 149563661, 134698307, 134698307, 158003772, 119599754, 218983186, 218983186, 218983186, 202924354, 119599754, 119599754, 119599754, 119599754, 79056941, 129635714, 125966779, 150380809, 164796014],[2790425, 2790425, 2790425, 2790425, 2790425, 2890751, 2890751, 2578211, 2890751, 2890751, 2437661, 3279882, 1705910, 1705910, 1705910, 1838152, 3279882, 3279882, 3279882, 3279882, 5059024, 3001923, 3101616, 2564603, 2324552]⟩]
private theorem success : checkAll pk1_30_18_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_18_16_0 lg mn ≤ 116704415006943152 := by decide +kernel
theorem cert : Cert pk1_30_18_16_0 ![5000000000000,1490000000000,0,0] 116704415006943152 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_18_16_0 116704415006943152 ≤ 119246255100128664 := by decide +kernel
end pk1_30_18_16_0_v

namespace pk1_30_18_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54870994443,0,0,520726979],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,17114580],
![849537946291,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1253617262070,13390091947,3054840623,0],
![0,80305536152,9135057342,493282250],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1728631744477,390197939447,0,1558650409],
![4478572147332,0,72754242144,0],
![42317568607083,0,0,159019405],
![0,692055501608,27048257898,0],
![16790647291951,201861615514,24174206013,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942322200796,128647698797,19738579353,462765860]
  | some i => match i.val with
    | 1 => ![440467429084,131011975903,16614438143,406520032]
    | 3 => ![415725206353,131011975903,16614438143,431777519]
    | 4 => ![415725206353,131011975903,16614438143,431777519]
    | 5 => ![757044002007,112280707324,16584431180,581903058]
    | 7 => ![980922002767,112280707324,16584431180,550265044]
    | 9 => ![777857413147,112293565978,16584431180,565627732]
    | 10 => ![828644003507,112343612676,16584431180,550265044]
    | 12 => ![699715666047,112521376446,16976091380,631592136]
    | 13 => ![1030461159047,112280707324,16584431180,550265044]
    | 15 => ![832988834947,112280707324,16584431180,550265044]
    | 16 => ![699715666047,112521376446,16584431180,631592136]
    | 17 => ![835221503587,112280707324,16584431180,550265044]
    | 18 => ![699715800796,112521376446,17099950280,631592136]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,131011195900,16613362431,135946600,2863339,100334165,3946792,[61152837, 61152837, 61152837, 61152837, 61152837, 90931436, 90931436, 100966662, 90931436, 90931436, 126768133, 95956174, 175692576, 175692576, 175692576, 175692576, 95956174, 95956174, 95956174, 95956174, 67388104, 123213798, 119726616, 154422962, 169722927],[6596718, 6596718, 6596718, 6596718, 6596718, 4375282, 4375282, 3920055, 4375282, 4375282, 3079179, 4131859, 2167050, 2167050, 2167050, 2167050, 4131859, 4131859, 4131859, 4131859, 5970682, 3178695, 3276330, 2497291, 2242506]⟩,
⟨66736,131011195900,16613362431,128310011,3036009,94698049,4185042,[58098201, 58098201, 58098201, 58098201, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 125561062, 95042491, 174019651, 174019651, 174019651, 174019651, 95042491, 95042491, 95042491, 95042491, 67002779, 123213798, 119726616, 154348225, 169722927],[6952583, 6952583, 6952583, 6952583, 6952583, 4459776, 4459776, 3998577, 4459776, 4459776, 3112975, 4170482, 2187255, 2187255, 2187255, 2187255, 4170482, 4170482, 4170482, 4170482, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨66736,131011195900,16613362431,128310011,3036009,94698049,4185042,[58098201, 58098201, 58098201, 58098201, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 125561062, 95042491, 174019651, 174019651, 174019651, 174019651, 95042491, 95042491, 95042491, 95042491, 67002779, 123213799, 119726616, 154348225, 169722927],[6952583, 6952583, 6952583, 6952583, 6952583, 4459776, 4459776, 3998577, 4459776, 4459776, 3112975, 4170482, 2187255, 2187255, 2187255, 2187255, 4170482, 4170482, 4170482, 4170482, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨53888,112236057594,12472685597,0,61995776,0,61995776,[93462160, 93462160, 93462160, 93462160, 93462160, 108586317, 108586318, 120614223, 108586318, 108586318, 139535502, 103503336, 193387337, 193387337, 193387337, 193387337, 103503336, 103503336, 103503336, 103503336, 71463753, 123213798, 119726616, 155213470, 169722927],[4247463, 4247463, 4247463, 4247463, 4247463, 3632840, 3632840, 3251479, 3632840, 3632840, 2784529, 3812824, 1953338, 1953338, 1953338, 1953338, 3812824, 3812824, 3812824, 3812824, 5618663, 3178695, 3276330, 2484127, 2242506]⟩,
⟨49888,112189315334,10391858249,0,61995776,0,61995776,[121051310, 121051310, 121051310, 121051310, 121051310, 106714413, 106714413, 121051310, 106714413, 106714413, 143349417, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74950300, 123213798, 119726616, 155889716, 169722927],[3239241, 3239241, 3239241, 3239241, 3239241, 3697925, 3697925, 3239241, 3697925, 3697925, 2700777, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5343090, 3178695, 3276330, 2472865, 2242506]⟩,
⟨53272,112272193411,13503866697,0,61995776,0,61995776,[96031722, 96031722, 96031722, 96031722, 96031722, 110033461, 110033461, 121051310, 110033461, 110033461, 140550891, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 71787889, 123213798, 119726616, 155276339, 169722927],[4128665, 4128665, 4128665, 4128665, 4128665, 3582524, 3582524, 3239241, 3582524, 3582524, 2762231, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5592860, 3178695, 3276330, 2483080, 2242506]⟩,
⟨58946,112322653468,16032254706,0,61995776,0,61995776,[102301664, 102301664, 102301664, 102301664, 102301664, 112054253, 112054253, 121051310, 112054253, 112054253, 143028525, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 72578809, 123213798, 119726616, 155429745, 169722927],[3863622, 3863622, 3863622, 3863622, 3863622, 3512263, 3512263, 3239241, 3512263, 3512263, 2707824, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5529901, 3178695, 3276330, 2480525, 2242506]⟩,
⟨51784,112189315334,10853589547,0,61995776,0,61995776,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 70570954, 123213798, 120188480, 155040304, 170158105],[4610157, 4610157, 4610157, 4610157, 4610157, 3766225, 3766225, 3371982, 3766225, 3766225, 2845945, 3812824, 2000153, 2000153, 2000153, 2000153, 3812824, 3812824, 3812824, 3812824, 5689732, 3178695, 3263399, 2487010, 2235259]⟩,
⟨46746,112189315334,8344546188,0,61995776,0,61995776,[121051310, 121051310, 121051310, 121051310, 121051310, 106714414, 106714414, 121051310, 106714414, 106714414, 143349417, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503336, 103503336, 103503336, 75721792, 123213798, 119726616, 156039354, 169722927],[3239241, 3239241, 3239241, 3239241, 3239241, 3697925, 3697925, 3239241, 3697925, 3697925, 2700777, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5289724, 3178695, 3276330, 2470374, 2242506]⟩,
⟨49416,112189315334,10227779254,0,61995776,0,61995776,[102838049, 102838049, 102838049, 102838049, 102838049, 106714413, 106714413, 121051310, 106714413, 106714413, 143240483, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 72646471, 123213798, 119726616, 155442869, 169722927],[3840947, 3840947, 3840947, 3840947, 3840947, 3697925, 3697925, 3239241, 3697925, 3697925, 2703169, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5524514, 3178695, 3276330, 2480307, 2242506]⟩,
⟨48940,112189315334,10866363364,0,61995776,0,61995776,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 70570954, 123213798, 119726616, 155040304, 169722927],[4610157, 4610157, 4610157, 4610157, 4610157, 3766225, 3766225, 3371982, 3766225, 3766225, 2845945, 3812824, 2000153, 2000153, 2000153, 2000153, 3812824, 3812824, 3812824, 3812824, 5689732, 3178695, 3276330, 2487010, 2242506]⟩,
⟨54848,112248179242,13009602691,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 109071757, 109071757, 121051310, 109071757, 109071757, 143349417, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 72681245, 123213798, 119726616, 155449613, 169722927],[3829294, 3829294, 3829294, 3829294, 3829294, 3615962, 3615962, 3239241, 3615962, 3615962, 2700777, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5521746, 3178695, 3276330, 2480194, 2242506]⟩,
⟨50132,112189315334,10369184558,0,61995776,0,61995776,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 70570954, 123213798, 120334539, 155040304, 170295726],[4610157, 4610157, 4610157, 4610157, 4610157, 3766225, 3766225, 3371982, 3766225, 3766225, 2845945, 3812824, 2000153, 2000153, 2000153, 2000153, 3812824, 3812824, 3812824, 3812824, 5689732, 3178695, 3259310, 2487010, 2232967]⟩,
⟨63174,128646918794,19737471516,0,61995776,0,61995776,[116335981, 116335981, 116335981, 116335981, 116335981, 121153441, 121153441, 134523979, 121153441, 121153441, 148574332, 112462211, 205914582, 205914582, 205914582, 205914582, 112462211, 112462211, 112462211, 112462211, 74349163, 127006467, 123411944, 155773121, 170902242],[3371263, 3371263, 3371263, 3371263, 3371263, 3236382, 3236382, 2894579, 3236382, 3236382, 2594686, 3498078, 1813528, 1813528, 1813528, 1813528, 3498078, 3498078, 3498078, 3498078, 5388975, 3072506, 3173147, 2474807, 2224907]⟩]
private theorem success : checkAll pk1_30_18_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_18_2_0 lg mn ≤ 110738702547435612 := by decide +kernel
theorem cert : Cert pk1_30_18_2_0 ![5000000000000,1490000000000,0,0] 110738702547435612 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_18_2_0 110738702547435612 ≤ 113172702770559024 := by decide +kernel
end pk1_30_18_2_0_v

namespace pk1_30_22_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258630296743,0,0,418418387],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![228687835844,0,0,39953221],
![0,0,0,0],
![0,0,0,2896742],
![0,0,0,0],
![0,0,0,0],
![1497439715917,23674965381,9665308154,504917322],
![0,80088675233,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1901900098776,389614782151,0,1672680827],
![4478572147332,0,73818943780,0],
![0,0,0,0],
![40230093928486,707167723747,22206285268,0],
![16133335159506,186749393375,22840408317,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448377232245,115834087073,28917888545,382510667]
  | some i => match i.val with
    | 1 => ![440467445062,124543194252,18074326317,406520032]
    | 3 => ![415725217396,124543194252,18074326317,432399505]
    | 4 => ![415725217396,124543194252,18074326317,432399505]
    | 5 => ![1071753444445,102795855105,18044319381,557883576]
    | 7 => ![1233910605165,102795852105,18044319381,557883576]
    | 9 => ![1068516339765,102847584211,18044319381,557883576]
    | 10 => ![1172988943965,103133545183,18070936825,557883576]
    | 12 => ![998335514139,103050097948,19757685952,565847754]
    | 13 => ![1376326989145,102795852105,18044319381,557883576]
    | 15 => ![1108680207905,102795855105,18044319381,557883576]
    | 16 => ![1122452966025,103336971829,18044319381,557883576]
    | 17 => ![1197915444545,102800855345,18044319381,557883576]
    | 18 => ![1137818714139,103549579509,22810150144,493797262]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124542414249,18073250605,135946600,2863339,100334165,3946792,[67220893, 67220893, 67220893, 67220893, 67220893, 75466498, 75466498, 69653538, 75466498, 75466498, 118315194, 89557786, 187224499, 187224499, 187224499, 187224499, 89557786, 89557786, 89557786, 89557786, 67388104, 123213798, 119726616, 148117535, 162860960],[5985859, 5985859, 5985859, 5985859, 5985859, 5307384, 5307384, 5765058, 5307384, 5307384, 3315848, 4444661, 2027771, 2027771, 2027771, 2027771, 4444661, 4444661, 4444661, 4444661, 5970682, 3178695, 3276330, 2602293, 2356776]⟩,
⟨66736,124542414249,18073250605,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 73453926, 73453926, 67795989, 73453926, 73453926, 117108122, 88644102, 187224499, 187224499, 187224499, 187224499, 88644102, 88644102, 88644102, 88644102, 67002779, 123213798, 119726616, 148042798, 162860960],[6210345, 6210345, 6210345, 6210345, 6210345, 5460238, 5460238, 5933660, 5460238, 5460238, 3349644, 4490808, 2027771, 2027771, 2027771, 2027771, 4490808, 4490808, 4490808, 4490808, 6005656, 3178695, 3276330, 2603537, 2356776]⟩,
⟨66736,124542414249,18073250605,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 73453926, 73453926, 67795989, 73453926, 73453926, 117108122, 88644102, 187224499, 187224499, 187224499, 187224499, 88644102, 88644102, 88644102, 88644102, 67002779, 123213798, 119726616, 148042798, 162860960],[6210345, 6210345, 6210345, 6210345, 6210345, 5460238, 5460238, 5933660, 5460238, 5460238, 3349644, 4490808, 2027771, 2027771, 2027771, 2027771, 4490808, 4490808, 4490808, 4490808, 6005656, 3178695, 3276330, 2603537, 2356776]⟩,
⟨53888,102704460117,14587121316,0,61995776,0,61995776,[103053160, 103053160, 103053160, 103053160, 103053160, 104400062, 104400062, 97630684, 104400062, 104400062, 136495289, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 73191624, 123213799, 119726616, 149243179, 162860960],[3831854, 3831854, 3831854, 3831854, 3831854, 3778393, 3778393, 4061074, 3778393, 3778393, 2851290, 3974721, 2027771, 2027771, 2027771, 2027771, 3974721, 3974721, 3974721, 3974721, 5481119, 3178695, 3276330, 2583548, 2356776]⟩,
⟨49888,102704460117,12446734469,0,61995776,0,61995776,[118645210, 118645210, 118645210, 118645210, 118645210, 104400062, 104400062, 109804656, 104400062, 104400062, 144406173, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 75716967, 123213798, 119726616, 149732991, 162860960],[3306608, 3306608, 3306608, 3306608, 3306608, 3778393, 3778393, 3590480, 3778393, 3778393, 2677571, 3974721, 2027771, 2027771, 2027771, 2027771, 3974721, 3974721, 3974721, 3974721, 5290058, 3178695, 3276330, 2575391, 2356776]⟩,
⟨53272,102829040700,15494605172,0,61995776,0,61995776,[102741905, 102741905, 102741905, 102741905, 102741905, 105515182, 105515182, 97387662, 105515182, 105515182, 136337368, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 73141212, 123213798, 119726616, 149233401, 162860960],[3845012, 3845012, 3845012, 3845012, 3845012, 3739621, 3739621, 4071347, 3739621, 3739621, 2854758, 3974721, 2027771, 2027771, 2027771, 2027771, 3974721, 3974721, 3974721, 3974721, 5485131, 3178695, 3276330, 2583711, 2356776]⟩,
⟨58946,103115440751,18069890469,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 108078747, 108078748, 105230963, 108078748, 108078748, 141434098, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 74768209, 123213799, 119726616, 149548971, 162860960],[3486773, 3486773, 3486773, 3486773, 3486773, 3650488, 3650488, 3749503, 3650488, 3650488, 2742837, 3974721, 2027771, 2027771, 2027771, 2027771, 3974721, 3974721, 3974721, 3974721, 5355686, 3178695, 3276330, 2578456, 2356776]⟩,
⟨51784,102704460117,12969862798,0,61995776,0,61995776,[95993731, 95993731, 95993731, 95993731, 95993731, 99806624, 99806624, 92118817, 99806624, 99806624, 132913570, 100607916, 198803656, 198803656, 198803656, 198803656, 100607916, 100607916, 100607916, 100607916, 72048254, 123213798, 121747506, 149021412, 163670910],[4130271, 4130271, 4130271, 4130271, 4130271, 3969092, 3969092, 4315311, 3969092, 3969092, 2929943, 3935220, 1887921, 1887921, 1887921, 1887921, 3935220, 3935220, 3935220, 3935220, 5572134, 3178695, 3219749, 2587241, 2343288]⟩,
⟨46746,102704460117,10389388376,0,61995776,0,61995776,[131707428, 131707428, 131707428, 131707428, 131707428, 104400062, 104400062, 120496567, 104400062, 104400062, 151353986, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 77934874, 123213798, 119726616, 150163174, 162860960],[2956430, 2956430, 2956430, 2956430, 2956430, 3778393, 3778393, 3254773, 3778393, 3778393, 2548397, 3974721, 2027771, 2027771, 2027771, 2027771, 3974721, 3974721, 3974721, 3974721, 5136640, 3178695, 3276330, 2568227, 2356776]⟩,
⟨49416,102704460117,12270808535,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 104400063, 104400063, 100402980, 104400063, 104400063, 138296781, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 73766703, 123213799, 119726616, 149354720, 162860960],[3701770, 3701770, 3701770, 3701770, 3701770, 3778393, 3778393, 3943883, 3778393, 3778393, 2811731, 3974721, 2027771, 2027771, 2027771, 2027771, 3974721, 3974721, 3974721, 3974721, 5435340, 3178695, 3276330, 2581690, 2356776]⟩,
⟨48940,103319181525,12711448917,0,61995776,0,61995776,[107928138, 107928138, 107928138, 107928138, 107928138, 109902430, 109902430, 101436972, 109902430, 109902430, 138968689, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 73981192, 123213799, 119726616, 149396322, 162860960],[3655725, 3655725, 3655725, 3655725, 3655725, 3587080, 3587080, 3900174, 3587080, 3587080, 2796976, 3974721, 2027771, 2027771, 2027771, 2027771, 3974721, 3974721, 3974721, 3974721, 5418266, 3178695, 3276330, 2580998, 2356776]⟩,
⟨54848,102782237963,15118408326,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 105096251, 105096252, 107102304, 105096252, 105096252, 142650132, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 75156396, 123213799, 119726616, 149624264, 162860960],[3403513, 3403513, 3403513, 3403513, 3403513, 3754187, 3754187, 3684438, 3754187, 3754187, 2716133, 3974721, 2027771, 2027771, 2027771, 2027771, 3974721, 3974721, 3974721, 3974721, 5328834, 3178695, 3276330, 2577202, 2356776]⟩,
⟨50132,103458811614,12273380846,0,61995776,0,61995776,[109405579, 109405579, 109405579, 109405579, 109405579, 111152258, 111152258, 102590530, 111152258, 111152258, 139718293, 105758699, 219428413, 219428413, 219428413, 219428413, 105758699, 105758699, 105758699, 105758699, 74220484, 123964045, 125347110, 149442735, 164019618],[3604355, 3604355, 3604355, 3604355, 3604355, 3543624, 3543624, 3851411, 3543624, 3543624, 2780515, 3731154, 1702244, 1702244, 1702244, 1702244, 3731154, 3731154, 3731154, 3731154, 5399218, 3157689, 3118966, 2580225, 2337481]⟩,
⟨72374,115750551835,28916730108,0,61995776,0,61995776,[139266981, 139266981, 139266981, 139266981, 139266981, 136413246, 136413246, 125905739, 136413246, 136413246, 154868971, 117226890, 250671240, 250671240, 202924354, 258215728, 117226890, 117226890, 117226890, 117226890, 79056941, 134074824, 132510087, 150380809, 164796014],[2790425, 2790425, 2790425, 2790425, 2790425, 2853092, 2853092, 3103325, 2853092, 2853092, 2489864, 3346319, 1444965, 1444965, 1838152, 1406308, 3346319, 3346319, 3346319, 3346319, 5059024, 2904443, 2938804, 2564603, 2324552]⟩]
private theorem success : checkAll pk1_30_22_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_22_16_0 lg mn ≤ 115259574580995046 := by decide +kernel
theorem cert : Cert pk1_30_22_16_0 ![5000000000000,1490000000000,0,0] 115259574580995046 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_22_16_0 115259574580995046 ≤ 117801414674180558 := by decide +kernel
end pk1_30_22_16_0_v

namespace pk1_30_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447020528500,0,0,368157098],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,36350548],
![307133295920,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![722160811492,75397671266,9720687513,482938029],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2219180465841,262354421735,0,1788397390],
![4092688924308,138182172332,67869671208,0],
![0,0,0,61643835],
![42869872125291,697909949170,34365066218,0],
![16790647291951,203799462669,23243305404,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2002550285197,139473460416,30482022444,328955283]
  | some i => match i.val with
    | 1 => ![440467756697,127761857615,17582311819,406878837]
    | 3 => ![440467756697,127761857615,17582311819,406878837]
    | 4 => ![440467756697,127761857615,17582311819,406878837]
    | 5 => ![1397627369328,112493241997,17552304857,604891582]
    | 7 => ![1449543536408,112453930281,17552304857,604891582]
    | 9 => ![1371752050788,112689474057,17552304857,604891582]
    | 10 => ![1529516376368,112848105498,17552304857,604891582]
    | 12 => ![1320535885197,113078503677,20939745203,525700237]
    | 13 => ![1821362981488,112453927281,17552304857,604891582]
    | 15 => ![1461173343148,112453927281,17552304857,604891582]
    | 16 => ![1614171728968,114394047193,19143538157,549565518]
    | 17 => ![1577562120988,112453927281,17552304857,604891582]
    | 18 => ![1628932685197,115946526235,23895770595,410181454]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126722536272,17581236107,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 80772198, 80772198, 89686247, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 4943946, 4943946, 4438173, 4943946, 4943946, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨66736,126722536272,17581236107,135946601,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 80772198, 80772198, 89686247, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 4943946, 4943946, 4438173, 4943946, 4943946, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨66736,126722536272,17581236107,135946601,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 80772198, 80772198, 89686247, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 4943946, 4943946, 4438173, 4943946, 4943946, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨53888,112356322830,12446006636,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 113402623, 113402623, 127985008, 113402623, 113402623, 118397947, 98102844, 164092029, 164092029, 164092029, 164092029, 98102844, 98102845, 98102845, 98102845, 72355659, 115463910, 112196064, 155889152, 169722927],[3520750, 3520750, 3520750, 3520750, 3520750, 3465381, 3465381, 3045109, 3465381, 3465381, 3313531, 4041114, 2336275, 2336275, 2336275, 2336275, 4041114, 4041114, 4041114, 4041114, 5547664, 3395679, 3507332, 2472875, 2242506]⟩,
⟨49888,112356322830,10355676386,0,61995776,0,61995776,[115963447, 115963447, 115963447, 115963447, 115963447, 113402623, 113402623, 128116082, 113402623, 113402623, 120930686, 98102844, 167602244, 167602244, 167602244, 167602244, 98102844, 98102844, 98102844, 98102844, 73164170, 115463911, 112196064, 156045970, 169722927],[3381693, 3381693, 3381693, 3381693, 3381693, 3465381, 3465381, 3041439, 3465381, 3465381, 3242618, 4041114, 2277821, 2277821, 2277821, 2277821, 4041114, 4041114, 4041114, 4041114, 5483304, 3395679, 3507332, 2470263, 2242506]⟩,
⟨53272,112359125512,13485540288,0,61995776,0,61995776,[109740122, 109740122, 109740122, 109740122, 109740122, 113514862, 113514862, 126042404, 113514862, 113514862, 117135605, 98102844, 162342504, 162342504, 162342504, 162342504, 98102844, 98102844, 98102844, 98102844, 71952690, 115463910, 112196064, 155810993, 169722927],[3592723, 3592723, 3592723, 3592723, 3592723, 3461479, 3461479, 3099499, 3461479, 3461479, 3348875, 4041114, 2365410, 2365410, 2365410, 2365410, 4041114, 4041114, 4041114, 4041114, 5579742, 3395679, 3507332, 2474176, 2242506]⟩,
⟨58946,112828360149,15920337446,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 118593940, 118593940, 128116082, 118593941, 118593941, 124832175, 98102844, 173009460, 173009460, 173009460, 173009460, 98102844, 98102844, 98102844, 98102844, 74409618, 115463910, 112196064, 156287536, 169722927],[3202565, 3202565, 3202565, 3202565, 3202565, 3308044, 3308044, 3041439, 3308044, 3308044, 3133383, 4041114, 2199456, 2199456, 2199456, 2199456, 4041114, 4041114, 4041114, 4041114, 5384162, 3395679, 3507332, 2466241, 2242506]⟩,
⟨51784,112843359218,10707658423,0,61995776,0,61995776,[105642827, 105642827, 105642827, 105642827, 105642827, 110051970, 110051970, 122197345, 110051970, 110051970, 114637011, 104959329, 158879611, 158879611, 158879611, 158879611, 104959329, 104959329, 104959329, 104959329, 71155079, 115948296, 116191079, 155656289, 170805546],[3735183, 3735183, 3735183, 3735183, 3735183, 3581881, 3581881, 3207154, 3581881, 3581881, 3422462, 3758948, 2423076, 2423076, 2423076, 2423076, 3758948, 3758948, 3758948, 3758948, 5643234, 3382117, 3375320, 2476753, 2226075]⟩,
⟨46746,112356322830,8308541003,0,61995776,0,61995776,[128116082, 128116082, 128116082, 128116082, 128116082, 113402623, 113402623, 128116082, 113402623, 113402623, 139069987, 98102844, 184274262, 184274262, 184274262, 184274262, 98102844, 98102844, 98102844, 98102844, 78954667, 115463910, 112196064, 157169088, 169722927],[3041439, 3041439, 3041439, 3041439, 3041439, 3465381, 3465381, 3041439, 3465381, 3465381, 2794751, 4041114, 2063403, 2063403, 2063403, 2063403, 4041114, 4041114, 4041114, 4041114, 5066098, 3395679, 3507332, 2451561, 2242506]⟩,
⟨49416,112356322830,10191805990,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 113402623, 113402623, 128116082, 113402623, 113402623, 121498049, 98102845, 168388574, 168388574, 168388574, 168388574, 98102845, 98102845, 98102845, 98102845, 73345286, 115463910, 112196064, 156081099, 169722927],[3355644, 3355644, 3355644, 3355644, 3355644, 3465381, 3465381, 3041439, 3465381, 3465381, 3226733, 4041114, 2264727, 2264727, 2264727, 2264727, 4041114, 4041114, 4041114, 4041114, 5468887, 3395679, 3507332, 2469678, 2242506]⟩,
⟨48940,114297998879,10427733956,0,61995776,0,61995776,[129133696, 129133696, 129133696, 129133696, 129133696, 129345521, 129345521, 139730928, 129345521, 129345521, 128962109, 103826708, 178733286, 178733286, 178733286, 178733286, 103826708, 103826708, 103826708, 103826708, 75727992, 117395020, 114072519, 156543246, 171490964],[3012947, 3012947, 3012947, 3012947, 3012947, 3008296, 3008296, 2780237, 3008296, 3008296, 3017752, 3799155, 2130325, 2130325, 2130325, 2130325, 3799155, 3799155, 3799155, 3799155, 5289295, 3341611, 3442089, 2461982, 2217796]⟩,
⟨54848,112356322830,12985510654,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 113402622, 113402622, 128116082, 113402622, 113402622, 127176096, 98102844, 176257986, 176257986, 176257986, 176257986, 98102844, 98102844, 98102844, 98102844, 75157854, 115463910, 112196064, 156432663, 169722927],[3094948, 3094948, 3094948, 3094948, 3094948, 3465381, 3465381, 3041439, 3465381, 3465381, 3067757, 4041114, 2160221, 2160221, 2160221, 2160221, 4041114, 4041114, 4041114, 4041114, 5328733, 3395679, 3507332, 2463824, 2242506]⟩,
⟨50132,115851674194,9570393289,0,61995776,0,61995776,[130314557, 130314557, 130314557, 130314557, 130314557, 130903669, 130903669, 145350245, 130903669, 130903669, 129682217, 117426958, 179731310, 179731310, 179731310, 179731310, 117426958, 117426958, 117426958, 117426958, 75957867, 118940240, 119676958, 156587832, 171576538],[2987016, 2987016, 2987016, 2987016, 2987016, 2974080, 2974080, 2656840, 2974080, 2974080, 3000902, 3340717, 2118272, 2118272, 2118272, 2118272, 3340717, 3340717, 3340717, 3340717, 5273394, 3298348, 3277721, 2461240, 2216763]⟩,
⟨80774,139472680413,30480817807,0,61995776,0,61995776,[160203981, 160203981, 160203981, 160203981, 160203981, 156165184, 156165184, 170456466, 156165184, 156165184, 147909254, 135422721, 204992825, 204992825, 202924354, 204992825, 135422721, 135422721, 135422721, 135422721, 81776372, 131110393, 127399722, 157716382, 172510582],[2401022, 2401022, 2401022, 2401022, 2401022, 2468278, 2468278, 2230291, 2468278, 2468278, 2605761, 2874843, 1821119, 1821119, 1838152, 1821119, 2874843, 2874843, 2874843, 2874843, 4884224, 2969540, 3061496, 2442447, 2205482]⟩]
private theorem success : checkAll pk1_30_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_24_0_0 lg mn ≤ 125527681916587205 := by decide +kernel
theorem cert : Cert pk1_30_24_0_0 ![5000000000000,1490000000000,0,0] 125527681916587205 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_24_0_0 125527681916587205 ≤ 128167984499829417 := by decide +kernel
end pk1_30_24_0_0_v

namespace pk1_30_26_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258630296743,0,0,418418387],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![543811349731,0,0,45524540],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![698615539782,75422713617,329944137,0],
![0,0,9763039300,479192076],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2219180465840,260679731772,67869671208,548809443],
![4092688924308,139856862296,0,1179427318],
![42869872125291,0,0,121804465],
![0,698773921905,33790437011,0],
![16790647291951,202935489934,23817934611,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448377216268,130157914858,26162679460,382722611]
  | some i => match i.val with
    | 1 => ![440467429085,128372963888,17210015895,406520032]
    | 3 => ![415725206354,129411505227,17210015895,432399505]
    | 4 => ![415725206354,129411505227,17210015895,432399505]
    | 5 => ![1118581203348,112428884929,17180008933,599463542]
    | 7 => ![1263110743308,112428887929,17180008933,599463542]
    | 9 => ![1135073950428,112428884929,17180008933,599463542]
    | 10 => ![1172988927988,112533903152,17180008933,599463542]
    | 12 => ![1045070303097,112662512690,18527776079,598714346]
    | 13 => ![1377360211428,112428884929,17180008933,599463542]
    | 15 => ![1108680191928,112428884929,17180008933,599463542]
    | 16 => ![1163461352248,112453430714,17180008933,599463542]
    | 17 => ![1197915428568,112428887929,17180008933,599463542]
    | 18 => ![1067604303097,112662351865,18896257519,539779606]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128372183885,17208940183,135946600,2863339,100334165,3946792,[67220893, 67220893, 67220893, 67220893, 67220893, 84037095, 84037095, 93311459, 84037095, 84037095, 94717737, 86721645, 131272764, 131272764, 131272764, 131272764, 86721645, 86721645, 86721645, 86721645, 64796372, 115463910, 112196064, 154422962, 169722927],[5985859, 5985859, 5985859, 5985859, 5985859, 4749771, 4749771, 4255074, 4749771, 4749771, 4184210, 4590111, 2965975, 2965975, 2965975, 2965975, 4590111, 4590111, 4590111, 4590111, 6215008, 3395679, 3507332, 2497291, 2242506]⟩,
⟨66736,128372183885,17208940183,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[6210345, 6210345, 6210345, 6210345, 6210345, 4849266, 4849266, 4348893, 4849266, 4849266, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨66736,128372183885,17208940183,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[6210345, 6210345, 6210345, 6210345, 6210345, 4849266, 4849266, 4348893, 4849266, 4849266, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨53888,112331280479,12451561890,0,61995776,0,61995776,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 124804219, 112399742, 112399742, 115182346, 98102844, 159635411, 159635411, 159635411, 159635411, 98102845, 98102845, 98102845, 98102845, 71329163, 115463910, 112196064, 155690054, 169722927],[3668669, 3668669, 3668669, 3668669, 3668669, 3500250, 3500250, 3134166, 3500250, 3500250, 3403563, 4041114, 2410490, 2410490, 2410490, 2410490, 4041114, 4041114, 4041114, 4041114, 5629376, 3395679, 3507332, 2476190, 2242506]⟩,
⟨49888,112331280479,10361101764,0,61995776,0,61995776,[121452922, 121452922, 121452922, 121452922, 121452922, 112399742, 112399742, 125398593, 112399742, 112399742, 122233256, 98102844, 169407524, 169407524, 169407524, 169407524, 98102845, 98102845, 98102845, 98102845, 73579981, 115463911, 112196064, 156126620, 169722927],[3227997, 3227997, 3227997, 3227997, 3227997, 3500250, 3500250, 3117524, 3500250, 3500250, 3206149, 4041114, 2247758, 2247758, 2247758, 2247758, 4041114, 4041114, 4041114, 4041114, 5450204, 3395679, 3507332, 2468920, 2242506]⟩,
⟨53272,112359125512,13485540288,0,61995776,0,61995776,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 125398593, 113514862, 113514862, 115986943, 98102844, 160750531, 160750531, 160750531, 160750531, 98102844, 98102844, 98102844, 98102844, 71586010, 115463910, 112196064, 155739872, 169722927],[3613531, 3613531, 3613531, 3613531, 3613531, 3461479, 3461479, 3117524, 3461479, 3461479, 3381035, 4041114, 2391920, 2391920, 2391920, 2391920, 4041114, 4041114, 4041114, 4041114, 5608931, 3395679, 3507332, 2475361, 2242506]⟩,
⟨58946,112513742644,15989965019,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 125398593, 116078427, 116078427, 117836642, 98102844, 163314096, 163314096, 163314096, 163314096, 98102844, 98102844, 98102844, 98102844, 72176477, 115463910, 112196064, 155854398, 169722927],[3486773, 3486773, 3486773, 3486773, 3486773, 3378474, 3378474, 3117524, 3378474, 3378474, 3329247, 4041114, 2349230, 2349230, 2349230, 2349230, 4041114, 4041114, 4041114, 4041114, 5561928, 3395679, 3507332, 2473454, 2242506]⟩,
⟨51784,112331280479,10821914099,0,61995776,0,61995776,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 111596082, 98102844, 154665077, 154665077, 154665077, 154665077, 98102845, 98102845, 98102845, 98102845, 70184342, 115463910, 113785804, 155468006, 170649714],[3940312, 3940312, 3940312, 3940312, 3940312, 3673065, 3673065, 3288685, 3673065, 3673065, 3528193, 4041114, 2493259, 2493259, 2493259, 2493259, 4041114, 4041114, 4041114, 4041114, 5720508, 3395679, 3452058, 2479888, 2227957]⟩,
⟨46746,112331280479,8313939889,0,61995776,0,61995776,[125398593, 125398593, 125398593, 125398593, 125398593, 112399742, 112399742, 125398593, 112399742, 112399742, 127806945, 98102844, 177132302, 177132302, 177132302, 177132302, 98102844, 98102844, 98102844, 98102844, 75359236, 115463910, 112196064, 156471722, 169722927],[3117524, 3117524, 3117524, 3117524, 3117524, 3500250, 3500250, 3117524, 3500250, 3500250, 3050094, 4041114, 2149662, 2149662, 2149662, 2149662, 4041114, 4041114, 4041114, 4041114, 5314803, 3395679, 3507332, 2463174, 2242506]⟩,
⟨49416,112331280479,10197200090,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 124060902, 111730305, 111730305, 114699324, 98102844, 158965974, 158965974, 158965974, 158965974, 98102845, 98102845, 98102845, 98102845, 71174971, 115463910, 112196064, 155660147, 169722927],[3701770, 3701770, 3701770, 3701770, 3701770, 3523526, 3523526, 3154977, 3523526, 3523526, 3420296, 4041114, 2421638, 2421638, 2421638, 2421638, 4041114, 4041114, 4041114, 4041114, 5641651, 3395679, 3507332, 2476688, 2242506]⟩,
⟨48940,112433171694,10815638555,0,61995776,0,61995776,[111871235, 111871235, 111871235, 111871235, 111871235, 115434225, 115434225, 125398593, 115434225, 115434225, 117371828, 98102845, 162669894, 162669894, 162669894, 162669894, 98102845, 98102845, 98102845, 98102845, 72028098, 115463911, 112196064, 155825619, 169722927],[3518626, 3518626, 3518626, 3518626, 3518626, 3396510, 3396510, 3117524, 3396510, 3396510, 3342261, 4041114, 2359958, 2359958, 2359958, 2359958, 4041114, 4041114, 4041114, 4041114, 5573739, 3395679, 3507332, 2473933, 2242506]⟩,
⟨54848,112348664622,12987216736,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095932, 125398593, 113095932, 113095932, 119052676, 98102845, 164999442, 164999442, 164999442, 164999442, 98102845, 98102845, 98102845, 98102845, 72564664, 115463911, 112196064, 155929691, 169722927],[3403513, 3403513, 3403513, 3403513, 3403513, 3476044, 3476044, 3117524, 3476044, 3476044, 3295200, 4041114, 2321165, 2321165, 2321165, 2321165, 4041114, 4041114, 4041114, 4041114, 5531027, 3395679, 3507332, 2472200, 2242506]⟩,
⟨50132,112564878237,10287271130,0,61995776,0,61995776,[102654210, 102654210, 102654210, 102654210, 102654210, 108953018, 108953018, 120977112, 108953018, 108953018, 112695418, 103181646, 156188687, 156188687, 156188687, 156188687, 103181646, 103181646, 103181646, 103181646, 70535276, 115696237, 114220334, 155536073, 170706049],[3848719, 3848719, 3848719, 3848719, 3848719, 3620090, 3620090, 3241319, 3620090, 3620090, 3489970, 3826423, 2467887, 2467887, 2467887, 2467887, 3826423, 3826423, 3826423, 3826423, 5692572, 3389175, 3436950, 2478755, 2227276]⟩,
⟨72374,130157134855,26161521023,0,61995776,0,61995776,[139266981, 139266981, 139266981, 139266981, 139266981, 134698307, 134698307, 149563661, 134698307, 134698307, 131271514, 120189544, 181933976, 181933976, 181933976, 181933976, 120189544, 120189544, 120189544, 120189544, 76465209, 126324936, 122749702, 156686236, 171657981],[2790425, 2790425, 2790425, 2790425, 2790425, 2890751, 2890751, 2578211, 2890751, 2890751, 2966002, 3263369, 2091668, 2091668, 2091668, 2091668, 3263369, 3263369, 3263369, 3263369, 5238300, 3091588, 3191689, 2459601, 2215779]⟩]
private theorem success : checkAll pk1_30_26_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_0_0 lg mn ≤ 116931025905791363 := by decide +kernel
theorem cert : Cert pk1_30_26_0_0 ![5000000000000,1490000000000,0,0] 116931025905791363 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_0_0 116931025905791363 ≤ 119472865998976875 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54870994443,0,0,520726979],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![849537946291,0,0,17114580],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![22601330922,32995727528,0,544129152],
![0,19166699386,8940841353,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2532684236688,306029613019,62613604354,2013014408],
![3490506966796,111738866091,0,0],
![43732597226555,0,0,0],
![0,706116731733,40406693989,0],
![16790647291951,201763046912,24205464324,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942322200797,116485132064,22087021752,462090828]
  | some i => match i.val with
    | 1 => ![440467429085,131011975903,16614438143,406520032]
    | 3 => ![415725206354,131184417711,16614438143,431777519]
    | 4 => ![415725206354,131184417711,16614438143,431777519]
    | 5 => ![757044002008,112345063982,16584431180,643480012]
    | 7 => ![980922002768,112298437444,16584431180,643480012]
    | 9 => ![777857413148,112381108050,16584431180,643480012]
    | 10 => ![828644003508,112431524152,16584431180,643480012]
    | 12 => ![699715666048,112422807843,16976091380,642664616]
    | 13 => ![1017902397948,112298437444,16584431180,643480012]
    | 15 => ![823028232728,112298437444,16584431180,643480012]
    | 16 => ![681940061468,113544682838,16584431180,649472691]
    | 17 => ![835221503588,112357136586,16584431180,643480012]
    | 18 => ![686719000797,112521547083,17070707480,644665635]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,131011195900,16613362431,135946600,2863339,100334165,3946792,[61152837, 61152837, 61152837, 61152837, 61152837, 90931436, 90931436, 100966662, 90931436, 90931436, 66712717, 80791520, 92459585, 92459585, 92459585, 92459585, 80791520, 80791520, 80791520, 80791520, 60738826, 103705392, 103936882, 154422962, 169722927],[6596718, 6596718, 6596718, 6596718, 6596718, 4375282, 4375282, 3920055, 4375282, 4375282, 6031984, 4942797, 4298100, 4298100, 4298100, 4298100, 4942797, 4942797, 4942797, 4942797, 6644448, 3804283, 3794498, 2497291, 2242506]⟩,
⟨66736,131011195900,16613362431,128310011,3036009,94698049,4185042,[58098201, 58098201, 58098201, 58098201, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358206, 103936882, 154348225, 169722927],[6952583, 6952583, 6952583, 6952583, 6952583, 4459776, 4459776, 3998577, 4459776, 4459776, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨66736,131011195900,16613362431,128310011,3036009,94698049,4185042,[58098201, 58098201, 58098201, 58098201, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358206, 103936882, 154348225, 169722927],[6952583, 6952583, 6952583, 6952583, 6952583, 4459776, 4459776, 3998577, 4459776, 4459776, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨53888,112236057594,12472685597,0,61995776,0,61995776,[93462160, 93462160, 93462160, 93462160, 93462160, 108586317, 108586318, 120614223, 108586318, 108586318, 79480085, 91816082, 110154346, 110154346, 110154346, 110154346, 91816082, 91816082, 91816082, 91816082, 64814475, 104026232, 103936882, 155213470, 169722927],[4247463, 4247463, 4247463, 4247463, 4247463, 3632840, 3632840, 3251479, 3632840, 3632840, 5029754, 4330601, 3578321, 3578321, 3578321, 3578321, 4330601, 4330601, 4330601, 4330601, 6213150, 3791391, 3794498, 2484127, 2242506]⟩,
⟨49888,112189315334,10391858249,0,61995776,0,61995776,[121051310, 121051310, 121051310, 121051310, 121051310, 106714413, 106714413, 121051310, 106714413, 106714413, 90402036, 91816082, 125291476, 125291476, 125291476, 125291476, 91816082, 91816082, 91816082, 91816082, 68301022, 103936882, 103936882, 155889716, 169722927],[3239241, 3239241, 3239241, 3239241, 3239241, 3697925, 3697925, 3239241, 3697925, 3697925, 4402020, 4330601, 3120523, 3120523, 3120523, 3120523, 4330601, 4330601, 4330601, 4330601, 5887820, 3794498, 3794498, 2472865, 2242506]⟩,
⟨53272,112272193411,13503866697,0,61995776,0,61995776,[96031722, 96031722, 96031722, 96031722, 96031722, 110033461, 110033461, 121051310, 110033461, 110033461, 80495474, 91816082, 111561611, 111561611, 111561611, 111561611, 91816082, 91816082, 91816082, 91816082, 65138611, 104095307, 103936882, 155276339, 169722927],[4128665, 4128665, 4128665, 4128665, 4128665, 3582524, 3582524, 3239241, 3582524, 3582524, 4960404, 4330601, 3529392, 3529392, 3529392, 3529392, 4330601, 4330601, 4330601, 4330601, 6179874, 3788989, 3794498, 2483080, 2242506]⟩,
⟨58946,112322653468,16032254706,0,61995776,0,61995776,[102301664, 102301664, 102301664, 102301664, 102301664, 112054253, 112054253, 121051310, 112054253, 112054253, 82973108, 91816082, 114995454, 114995454, 114995454, 114995454, 91816082, 91816082, 91816082, 91816082, 65929531, 104191764, 103936882, 155429745, 169722927],[3863622, 3863622, 3863622, 3863622, 3863622, 3512263, 3512263, 3239241, 3512263, 3512263, 4813050, 4330601, 3410000, 3410000, 3410000, 3410000, 4330601, 4330601, 4330601, 4330601, 6103071, 3785636, 3794498, 2480525, 2242506]⟩,
⟨51784,112189315334,10853589547,0,61995776,0,61995776,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 76683307, 91816082, 106278189, 106278189, 106278189, 106278189, 91816082, 91816082, 91816082, 91816082, 63921676, 103936882, 104398746, 155040304, 170158105],[4610157, 4610157, 4610157, 4610157, 4610157, 3766225, 3766225, 3371982, 3766225, 3766225, 5223214, 4330601, 3713092, 3713092, 3713092, 3713092, 4330601, 4330601, 4330601, 4330601, 6304805, 3794498, 3778439, 2487010, 2235259]⟩,
⟨46746,112189315334,8344546188,0,61995776,0,61995776,[121051310, 121051310, 121051310, 121051310, 121051310, 106714413, 106714413, 121051310, 106714413, 106714413, 92206133, 91816082, 127791839, 127791839, 127791839, 127791839, 91816083, 91816082, 91816082, 91816082, 68876932, 103936882, 103936882, 156001419, 169722927],[3239241, 3239241, 3239241, 3239241, 3239241, 3697925, 3697925, 3239241, 3697925, 3697925, 4310901, 4330601, 3050517, 3050517, 3050517, 3050517, 4330601, 4330601, 4330601, 4330601, 5835547, 3794498, 3794498, 2471005, 2242506]⟩,
⟨49416,112189315334,10227779254,0,61995776,0,61995776,[101608375, 101608375, 101608375, 101608375, 101608375, 106714413, 106714413, 121051310, 106714413, 106714413, 82699147, 91816082, 114615762, 114615762, 114615762, 114615762, 91816082, 91816082, 91816083, 91816083, 65842076, 103936882, 103936882, 155412782, 169722927],[3892928, 3892928, 3892928, 3892928, 3892928, 3697925, 3697925, 3239241, 3697925, 3697925, 4829344, 4330601, 3423201, 3423201, 3423201, 3423201, 4330601, 4330601, 4330601, 4330601, 6111009, 3794498, 3794498, 2480808, 2242506]⟩,
⟨48940,113437983913,10606626543,0,61995776,0,61995776,[84190090, 84190090, 84190090, 84190090, 84190090, 103548187, 103548187, 114975802, 103548187, 103548187, 75816129, 91816082, 105076336, 105076336, 105076336, 105076336, 91816083, 91816083, 91816083, 91816083, 63644853, 106323776, 103936882, 154986611, 169722927],[4740672, 4740672, 4740672, 4740672, 4740672, 3810928, 3810928, 3410683, 3810928, 3810928, 5283199, 4330601, 3754880, 3754880, 3754880, 3754880, 4330601, 4330601, 4330601, 4330601, 6333224, 3711507, 3794498, 2487905, 2242506]⟩,
⟨54848,112248179242,13009602691,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 109071757, 109071757, 121051310, 109071757, 109071757, 83294000, 91816082, 115440190, 115440190, 115440190, 115440190, 91816082, 91816082, 91816082, 91816082, 66031967, 104049403, 103936882, 155449613, 169722927],[3829294, 3829294, 3829294, 3829294, 3829294, 3615962, 3615962, 3239241, 3615962, 3615962, 4793965, 4330601, 3396343, 3396343, 3396343, 3396343, 4330601, 4330601, 4330601, 4330601, 6093773, 3790585, 3794498, 2480194, 2242506]⟩,
⟨50132,112189315334,10369184558,0,61995776,0,61995776,[84780052, 84780052, 84780052, 84780052, 84780052, 103871289, 103871289, 115334562, 103871289, 103871289, 76049259, 91816082, 105399439, 105399439, 105399439, 105399439, 91816083, 91816083, 91816083, 91816083, 63719273, 103936882, 104510321, 155001046, 170263234],[4705584, 4705584, 4705584, 4705584, 4705584, 3797270, 3797270, 3399301, 3797270, 3797270, 5267073, 4330601, 3743646, 3743646, 3743646, 3743646, 4330601, 4330601, 4330601, 4330601, 6325584, 3794498, 3774560, 2487664, 2233509]⟩,
⟨63174,116459991940,22085913915,0,61995776,0,61995776,[116335981, 116335981, 116335981, 116335981, 116335981, 121153441, 121153441, 134523979, 121153441, 121153441, 88518916, 107199618, 122681591, 122681591, 122681591, 122681591, 107199618, 107199618, 107199618, 107199618, 67699885, 109977436, 110391600, 155773121, 170902242],[3371263, 3371263, 3371263, 3371263, 3371263, 3236382, 3236382, 2894579, 3236382, 3236382, 4497131, 3681055, 3193596, 3193596, 3193596, 3193596, 3681055, 3681055, 3681055, 3681055, 5942383, 3584472, 3570072, 2474807, 2224907]⟩]
private theorem success : checkAll pk1_30_26_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_10_0 lg mn ≤ 106543700315352312 := by decide +kernel
theorem cert : Cert pk1_30_26_10_0 ![5000000000000,1490000000000,0,0] 106543700315352312 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_10_0 106543700315352312 ≤ 108977700538475724 := by decide +kernel
end pk1_30_26_10_0_v

namespace pk1_30_26_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258630296743,0,0,418418387],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![543811349731,0,0,45524540],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![698615539782,14642526002,10092983437,479192076],
![0,60780187616,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2219180465840,400536594067,0,1850041225],
![4092688924309,0,67869671208,0],
![0,0,0,0],
![40782397446694,714605576262,28594765123,0],
![16133335159506,187103835577,22837836174,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448377232244,123340613723,27483312878,382501236]
  | some i => match i.val with
    | 1 => ![440467445061,128372963888,17210015895,406520032]
    | 3 => ![415725217395,128372963888,17210015895,432399505]
    | 4 => ![415725217395,128372963888,17210015895,432399505]
    | 5 => ![1118581219324,112428884929,17180008958,599463543]
    | 7 => ![1263110759284,112428884929,17180008958,599463543]
    | 9 => ![1135073966404,112428884929,17180008958,599463543]
    | 10 => ![1172988943964,112533903152,17180008958,599463543]
    | 12 => ![1045070314138,112676539453,18527759945,598714346]
    | 13 => ![1377360227404,112428884929,17180008958,599463543]
    | 15 => ![1108680207904,112428884929,17180008958,599463543]
    | 16 => ![1163461368224,112453430714,17180008958,599463543]
    | 17 => ![1197915444544,112428884929,17180008958,599463543]
    | 18 => ![1067604314138,112662351865,23007988169,539030248]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128372183885,17208940183,135946600,2863339,100334165,3946792,[67220893, 67220893, 67220893, 67220893, 67220893, 84037095, 84037095, 93311459, 84037095, 84037095, 94717737, 86721645, 131272764, 131272764, 131272764, 131272764, 86721645, 86721645, 86721645, 86721645, 64796372, 115463910, 112196064, 148117535, 162860960],[5985859, 5985859, 5985859, 5985859, 5985859, 4749771, 4749771, 4255074, 4749771, 4749771, 4184210, 4590111, 2965975, 2965975, 2965975, 2965975, 4590111, 4590111, 4590111, 4590111, 6215008, 3395679, 3507332, 2602293, 2356776]⟩,
⟨66736,128372183885,17208940183,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 148042798, 162860960],[6210345, 6210345, 6210345, 6210345, 6210345, 4849266, 4849266, 4348893, 4849266, 4849266, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3395679, 3507332, 2603537, 2356776]⟩,
⟨66736,128372183885,17208940183,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463911, 112196064, 148042798, 162860960],[6210345, 6210345, 6210345, 6210345, 6210345, 4849266, 4849266, 4348893, 4849266, 4849266, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3395679, 3507332, 2603537, 2356776]⟩,
⟨53888,112331280479,12451561890,0,61995776,0,61995776,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 124804219, 112399742, 112399742, 115182346, 98102844, 159635411, 159635411, 159635411, 159635411, 98102845, 98102845, 98102845, 98102845, 71329163, 115463910, 112196064, 149384627, 162860960],[3668669, 3668669, 3668669, 3668669, 3668669, 3500250, 3500250, 3134166, 3500250, 3500250, 3403563, 4041114, 2410490, 2410490, 2410490, 2410490, 4041114, 4041114, 4041114, 4041114, 5629376, 3395679, 3507332, 2581192, 2356776]⟩,
⟨49888,112331280479,10361101764,0,61995776,0,61995776,[121452922, 121452922, 121452922, 121452922, 121452922, 112399742, 112399742, 125398593, 112399742, 112399742, 122233256, 98102844, 169407524, 169407524, 169407524, 169407524, 98102844, 98102844, 98102844, 98102844, 73579981, 115463910, 112196064, 149821193, 162860960],[3227997, 3227997, 3227997, 3227997, 3227997, 3500250, 3500250, 3117524, 3500250, 3500250, 3206149, 4041114, 2247758, 2247758, 2247758, 2247758, 4041114, 4041114, 4041114, 4041114, 5450204, 3395679, 3507332, 2573922, 2356776]⟩,
⟨53272,112359125512,13485540288,0,61995776,0,61995776,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 125398593, 113514862, 113514862, 115986943, 98102844, 160750531, 160750531, 160750531, 160750531, 98102844, 98102844, 98102844, 98102844, 71586010, 115463910, 112196064, 149434445, 162860960],[3613531, 3613531, 3613531, 3613531, 3613531, 3461479, 3461479, 3117524, 3461479, 3461479, 3381035, 4041114, 2391920, 2391920, 2391920, 2391920, 4041114, 4041114, 4041114, 4041114, 5608931, 3395679, 3507332, 2580363, 2356776]⟩,
⟨58946,112513742644,15989965019,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 125398593, 116078427, 116078427, 117836642, 98102844, 163314096, 163314096, 163314096, 163314096, 98102844, 98102844, 98102844, 98102844, 72176477, 115463910, 112196064, 149548971, 162860960],[3486773, 3486773, 3486773, 3486773, 3486773, 3378474, 3378474, 3117524, 3378474, 3378474, 3329247, 4041114, 2349230, 2349230, 2349230, 2349230, 4041114, 4041114, 4041114, 4041114, 5561928, 3395679, 3507332, 2578456, 2356776]⟩,
⟨51784,112331280479,10821914099,0,61995776,0,61995776,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 111596082, 98102844, 154665077, 154665077, 154665077, 154665077, 98102845, 98102845, 98102845, 98102845, 70184342, 115463910, 113785804, 149162579, 163787747],[3940312, 3940312, 3940312, 3940312, 3940312, 3673065, 3673065, 3288685, 3673065, 3673065, 3528193, 4041114, 2493259, 2493259, 2493259, 2493259, 4041114, 4041114, 4041114, 4041114, 5720508, 3395679, 3452058, 2584890, 2341342]⟩,
⟨46746,112331280479,8313939889,0,61995776,0,61995776,[125398593, 125398593, 125398593, 125398593, 125398593, 112399742, 112399742, 125398593, 112399742, 112399742, 127806945, 98102845, 177132302, 177132302, 177132302, 177132302, 98102845, 98102845, 98102844, 98102844, 75359236, 115463910, 112196064, 150166295, 162860960],[3117524, 3117524, 3117524, 3117524, 3117524, 3500250, 3500250, 3117524, 3500250, 3500250, 3050094, 4041114, 2149662, 2149662, 2149662, 2149662, 4041114, 4041114, 4041114, 4041114, 5314803, 3395679, 3507332, 2568176, 2356776]⟩,
⟨49416,112331280479,10197200090,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 124060902, 111730305, 111730305, 114699324, 98102844, 158965974, 158965974, 158965974, 158965974, 98102844, 98102844, 98102844, 98102844, 71174971, 115463910, 112196064, 149354720, 162860960],[3701770, 3701770, 3701770, 3701770, 3701770, 3523526, 3523526, 3154977, 3523526, 3523526, 3420296, 4041114, 2421638, 2421638, 2421638, 2421638, 4041114, 4041114, 4041114, 4041114, 5641651, 3395679, 3507332, 2581690, 2356776]⟩,
⟨48940,112433171694,10815638555,0,61995776,0,61995776,[111871235, 111871235, 111871235, 111871235, 111871235, 115434225, 115434225, 125398593, 115434225, 115434225, 117371828, 98102845, 162669894, 162669894, 162669894, 162669894, 98102845, 98102845, 98102845, 98102845, 72028098, 115463910, 112196064, 149520192, 162860960],[3518626, 3518626, 3518626, 3518626, 3518626, 3396510, 3396510, 3117524, 3396510, 3396510, 3342261, 4041114, 2359958, 2359958, 2359958, 2359958, 4041114, 4041114, 4041114, 4041114, 5573739, 3395679, 3507332, 2578935, 2356776]⟩,
⟨54848,112348664622,12987216736,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095932, 125398593, 113095932, 113095932, 119052676, 98102844, 164999442, 164999442, 164999442, 164999442, 98102844, 98102844, 98102844, 98102844, 72564664, 115463910, 112196064, 149624264, 162860960],[3403513, 3403513, 3403513, 3403513, 3403513, 3476044, 3476044, 3117524, 3476044, 3476044, 3295200, 4041114, 2321165, 2321165, 2321165, 2321165, 4041114, 4041114, 4041114, 4041114, 5531027, 3395679, 3507332, 2577202, 2356776]⟩,
⟨50132,112564878237,10287271130,0,61995776,0,61995776,[102654210, 102654210, 102654210, 102654210, 102654210, 108953018, 108953018, 120977112, 108953018, 108953018, 112695418, 103181646, 156188687, 156188687, 156188687, 156188687, 103181646, 103181646, 103181646, 103181646, 70535276, 115696237, 119069092, 149230646, 163844082],[3848719, 3848719, 3848719, 3848719, 3848719, 3620090, 3620090, 3241319, 3620090, 3620090, 3489970, 3826423, 2467887, 2467887, 2467887, 2467887, 3826423, 3826423, 3826423, 3826423, 5692572, 3389175, 3294740, 2583757, 2340404]⟩,
⟨72374,123251736976,27482154441,0,61995776,0,61995776,[139266981, 139266981, 139266981, 139266981, 139266981, 134698307, 134698307, 149563661, 134698307, 134698307, 131271514, 120189544, 181933976, 181933976, 181933976, 181933976, 120189544, 120189544, 120189544, 120189544, 76465209, 126324936, 124307053, 150380809, 164796014],[2790425, 2790425, 2790425, 2790425, 2790425, 2890751, 2890751, 2578211, 2890751, 2890751, 2966002, 3263369, 2091668, 2091668, 2091668, 2091668, 3263369, 3263369, 3263369, 3263369, 5238300, 3091588, 3148086, 2564603, 2324552]⟩]
private theorem success : checkAll pk1_30_26_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_16_0 lg mn ≤ 114830462709091721 := by decide +kernel
theorem cert : Cert pk1_30_26_16_0 ![5000000000000,1490000000000,0,0] 114830462709091721 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_16_0 114830462709091721 ≤ 117372302802277233 := by decide +kernel
end pk1_30_26_16_0_v

namespace pk1_30_26_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258630296743,0,0,418418387],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![543811349731,0,0,45524540],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![124568625182,52020461769,0,95858713],
![0,0,8345263601,409910977],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2532684236688,308810590179,59642290948,1942131589],
![3490506966797,108964454627,0,0],
![41645122547958,0,0,196435720],
![0,907873212948,61407701393,0],
![16133335159506,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448377232244,124966457057,27159461922,382345906]
  | some i => match i.val with
    | 1 => ![440467445061,128372963888,17210015895,406520032]
    | 3 => ![415725217395,128545405696,17210015895,432399505]
    | 4 => ![415725217395,128545405696,17210015895,432399505]
    | 5 => ![1118581219324,112441046519,17180008958,653479829]
    | 7 => ![1263110759284,112441049519,17180008958,653479829]
    | 9 => ![1135073966404,112441049519,17180008958,653479829]
    | 10 => ![1172988943964,112533903152,17180008958,653479829]
    | 12 => ![1045070314138,112440343651,18527759721,652614118]
    | 13 => ![1377360227404,112441049519,17180008958,653479829]
    | 15 => ![1108680207904,112441049519,17180008958,653479829]
    | 16 => ![1163461368224,112453430714,17180008958,653479829]
    | 17 => ![1197915444544,112441049519,17180008958,653479829]
    | 18 => ![1063446714138,112835738605,23053730761,612148716]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128372183885,17208940183,135946600,2863339,100334165,3946792,[67220893, 67220893, 67220893, 67220893, 67220893, 84037095, 84037095, 93311459, 84037095, 84037095, 66712717, 80791520, 92459585, 92459585, 92459585, 92459585, 80791520, 80791520, 80791520, 80791520, 60738826, 103358207, 100432974, 148117535, 162860960],[5985859, 5985859, 5985859, 5985859, 5985859, 4749771, 4749771, 4255074, 4749771, 4749771, 6031984, 4942797, 4298100, 4298100, 4298100, 4298100, 4942797, 4942797, 4942797, 4942797, 6644448, 3818959, 3942615, 2602293, 2356776]⟩,
⟨66736,128372183885,17208940183,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358207, 100432974, 148042798, 162860960],[6210345, 6210345, 6210345, 6210345, 6210345, 4849266, 4849266, 4348893, 4849266, 4849266, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,128372183885,17208940183,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 100432974, 148042798, 162860960],[6210345, 6210345, 6210345, 6210345, 6210345, 4849266, 4849266, 4348893, 4849266, 4849266, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨53888,112331280479,12451561890,0,61995776,0,61995776,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 124804219, 112399742, 112399742, 87177326, 91816082, 120822232, 120822232, 120822232, 120822232, 91816082, 91816082, 91816082, 91816082, 67271617, 103358206, 100432974, 149384627, 162860960],[3668669, 3668669, 3668669, 3668669, 3668669, 3500250, 3500250, 3134166, 3500250, 3500250, 4564890, 4330601, 3245655, 3245655, 3245655, 3245655, 4330601, 4330601, 4330601, 4330601, 5981255, 3818959, 3942615, 2581192, 2356776]⟩,
⟨49888,112331280479,10361101764,0,61995776,0,61995776,[121452922, 121452922, 121452922, 121452922, 121452922, 112399742, 112399742, 125398593, 112399742, 112399742, 94228235, 91816082, 130594345, 130594345, 130594345, 130594345, 91816083, 91816083, 91816083, 91816083, 69522435, 103358207, 100432974, 149821193, 162860960],[3227997, 3227997, 3227997, 3227997, 3227997, 3500250, 3500250, 3117524, 3500250, 3500250, 4208771, 4330601, 2980872, 2980872, 2980872, 2980872, 4330601, 4330601, 4330601, 4330601, 5776957, 3818959, 3942615, 2573922, 2356776]⟩,
⟨53272,112359125512,13485540288,0,61995776,0,61995776,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 125398593, 113514862, 113514862, 87981922, 91816082, 121937352, 121937352, 121937352, 121937352, 91816082, 91816082, 91816082, 91816082, 67528464, 103358207, 100432974, 149434445, 162860960],[3613531, 3613531, 3613531, 3613531, 3613531, 3461479, 3461479, 3117524, 3461479, 3461479, 4524253, 4330601, 3214433, 3214433, 3214433, 3214433, 4330601, 4330601, 4330601, 4330601, 5957942, 3818959, 3942615, 2580363, 2356776]⟩,
⟨58946,112513742644,15989965019,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 125398593, 116078427, 116078427, 89831621, 91816082, 124500917, 124500917, 124500917, 124500917, 91816082, 91816082, 91816082, 91816082, 68118931, 103358207, 100432974, 149548971, 162860960],[3486773, 3486773, 3486773, 3486773, 3486773, 3378474, 3378474, 3117524, 3378474, 3378474, 4430830, 4330601, 3142658, 3142658, 3142658, 3142658, 4330601, 4330601, 4330601, 4330601, 5904348, 3818959, 3942615, 2578456, 2356776]⟩,
⟨51784,112331280479,10821914099,0,61995776,0,61995776,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 83591062, 91816082, 115851898, 115851898, 115851898, 115851898, 91816083, 91816083, 91816083, 91816083, 66126796, 103949432, 102022714, 149162579, 163787747],[3940312, 3940312, 3940312, 3940312, 3940312, 3673065, 3673065, 3288685, 3673065, 3673065, 4776298, 4330601, 3384816, 3384816, 3384816, 3384816, 4330601, 4330601, 4330601, 4330601, 6085166, 3794061, 3875413, 2584890, 2341342]⟩,
⟨46746,112331280479,8313939889,0,61995776,0,61995776,[125398593, 125398593, 125398593, 125398593, 125398593, 112399743, 112399743, 125398593, 112399743, 112399743, 99801924, 91816083, 138319123, 138319123, 138319123, 138319123, 91816083, 91816083, 91816083, 91816083, 71301690, 103358207, 100432974, 150166295, 162860960],[3117524, 3117524, 3117524, 3117524, 3117524, 3500250, 3500250, 3117524, 3500250, 3500250, 3969291, 4330601, 2811240, 2811240, 2811240, 2811240, 4330601, 4330601, 4330601, 4330601, 5631563, 3818959, 3942615, 2568176, 2356776]⟩,
⟨49416,112331280479,10197200090,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 124060902, 111730305, 111730305, 86694304, 91816083, 120152795, 120152795, 120152795, 120152795, 91816083, 91816083, 91816083, 91816083, 67117425, 103358207, 100432974, 149354720, 162860960],[3701770, 3701770, 3701770, 3701770, 3701770, 3523526, 3523526, 3154977, 3523526, 3523526, 4591737, 4330601, 3264398, 3264398, 3264398, 3264398, 4330601, 4330601, 4330601, 4330601, 5995250, 3818959, 3942615, 2581690, 2356776]⟩,
⟨48940,112433171694,10815638555,0,61995776,0,61995776,[111871235, 111871235, 111871235, 111871235, 111871235, 115434225, 115434225, 125398593, 115434225, 115434225, 89366808, 91816083, 123856715, 123856715, 123856715, 123856715, 91816083, 91816083, 91816083, 91816083, 67970552, 103358207, 100432974, 149520192, 162860960],[3518626, 3518626, 3518626, 3518626, 3518626, 3396510, 3396510, 3117524, 3396510, 3396510, 4454306, 4330601, 3160694, 3160694, 3160694, 3160694, 4330601, 4330601, 4330601, 4330601, 5917815, 3818959, 3942615, 2578935, 2356776]⟩,
⟨54848,112348664622,12987216736,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095932, 125398593, 113095932, 113095932, 91047655, 91816082, 126186263, 126186263, 126186263, 126186263, 91816082, 91816082, 91816082, 91816082, 68507118, 103358207, 100432974, 149624264, 162860960],[3403513, 3403513, 3403513, 3403513, 3403513, 3476044, 3476044, 3117524, 3476044, 3476044, 4369412, 4330601, 3095471, 3095471, 3095471, 3095471, 4330601, 4330601, 4330601, 4330601, 5869114, 3818959, 3942615, 2577202, 2356776]⟩,
⟨50132,112727450834,10251812680,0,61995776,0,61995776,[102254436, 102254436, 102254436, 102254436, 102254436, 108671906, 108671906, 120664976, 108671906, 108671906, 84487565, 94698049, 117094395, 117094395, 117094395, 117094395, 94698049, 94698049, 94698049, 94698049, 66412982, 104706732, 107359944, 149218087, 163833688],[3865618, 3865618, 3865618, 3865618, 3865618, 3629864, 3629864, 3250058, 3629864, 3629864, 4722980, 4185042, 3350028, 3350028, 3350028, 3350028, 4185042, 4185042, 4185042, 4185042, 6059190, 3767730, 3675480, 2583966, 2340577]⟩,
⟨72374,124945105985,27158303485,0,61995776,0,61995776,[139266981, 139266981, 139266981, 139266981, 139266981, 134698307, 134698307, 149563661, 134698307, 134698307, 103266494, 125059470, 143120797, 143120797, 143120797, 143120797, 125059470, 125059470, 125059470, 125059470, 72407663, 114219232, 112162064, 150380809, 164796014],[2790425, 2790425, 2790425, 2790425, 2790425, 2890751, 2890751, 2578211, 2890751, 2890751, 3822836, 3127019, 2705797, 2705797, 2705797, 2705797, 3127019, 3127019, 3127019, 3127019, 5543524, 3436988, 3508514, 2564603, 2324552]⟩]
private theorem success : checkAll pk1_30_26_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_24_0 lg mn ≤ 112473900892639993 := by decide +kernel
theorem cert : Cert pk1_30_26_24_0 ![5000000000000,1490000000000,0,0] 112473900892639993 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_24_0 112473900892639993 ≤ 115015740985825505 := by decide +kernel
end pk1_30_26_24_0_v

namespace pk1_30_26_26_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54870994443,0,0,520726979],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,17114580],
![849537946291,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![22601330922,33211914557,0,137067151],
![0,18950512358,8940841353,407062001],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2532684236688,417775044805,59642290948,2138567308],
![3490506966796,0,0,0],
![41645122547958,0,0,0],
![0,907873212948,61407701393,0],
![16133335159506,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942322211839,116485132063,22087021752,462090828]
  | some i => match i.val with
    | 1 => ![440467445062,131011975903,16614438143,406520032]
    | 3 => ![415725217396,131011975903,16614438143,431777519]
    | 4 => ![415725217396,131011975903,16614438143,431777519]
    | 5 => ![757044017985,112299081374,16584431206,643530328]
    | 7 => ![980922018745,112299081374,16584431206,643530328]
    | 9 => ![777857429125,112299081374,16584431206,643530328]
    | 10 => ![828644019485,112343612676,16584431206,643530328]
    | 12 => ![699715682025,112293155902,16976091406,642664616]
    | 13 => ![1017902413925,112299084374,16584431206,643530328]
    | 15 => ![823028248705,112299081374,16584431206,643530328]
    | 16 => ![681940077445,112299084374,16584431206,649472691]
    | 17 => ![835221519565,112299081374,16584431206,643530328]
    | 18 => ![686719011839,112297834614,17070707506,644665635]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,131011195900,16613362431,135946600,2863339,100334165,3946792,[61152837, 61152837, 61152837, 61152837, 61152837, 90931436, 90931436, 100966662, 90931436, 90931436, 66712717, 80791520, 92459585, 92459585, 92459585, 92459585, 80791520, 80791520, 80791520, 80791520, 60738826, 103358206, 100432974, 148117535, 162860960],[6596718, 6596718, 6596718, 6596718, 6596718, 4375282, 4375282, 3920055, 4375282, 4375282, 6031984, 4942797, 4298100, 4298100, 4298100, 4298100, 4942797, 4942797, 4942797, 4942797, 6644448, 3818959, 3942615, 2602293, 2356776]⟩,
⟨66736,131011195900,16613362431,128310011,3036009,94698049,4185042,[58098201, 58098201, 58098201, 58098201, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 100432974, 148042798, 162860960],[6952583, 6952583, 6952583, 6952583, 6952583, 4459776, 4459776, 3998577, 4459776, 4459776, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,131011195900,16613362431,128310011,3036009,94698049,4185042,[58098201, 58098201, 58098201, 58098201, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 100432974, 148042798, 162860960],[6952583, 6952583, 6952583, 6952583, 6952583, 4459776, 4459776, 3998577, 4459776, 4459776, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨53888,112236057594,12472685597,0,61995776,0,61995776,[93462160, 93462160, 93462160, 93462160, 93462160, 108586317, 108586318, 120614223, 108586318, 108586318, 79480085, 91816082, 110154346, 110154346, 110154346, 110154346, 91816082, 91816082, 91816082, 91816082, 64814475, 103358206, 100432974, 148908043, 162860960],[4247463, 4247463, 4247463, 4247463, 4247463, 3632840, 3632840, 3251479, 3632840, 3632840, 5029754, 4330601, 3578321, 3578321, 3578321, 3578321, 4330601, 4330601, 4330601, 4330601, 6213150, 3818959, 3942615, 2589129, 2356776]⟩,
⟨49888,112189315334,10391858249,0,61995776,0,61995776,[121051310, 121051310, 121051310, 121051310, 121051310, 106714413, 106714413, 121051310, 106714413, 106714413, 90402036, 91816082, 125291476, 125291476, 125291476, 125291476, 91816083, 91816083, 91816083, 91816083, 68301022, 103358206, 100432974, 149584289, 162860960],[3239241, 3239241, 3239241, 3239241, 3239241, 3697925, 3697925, 3239241, 3697925, 3697925, 4402020, 4330601, 3120523, 3120523, 3120523, 3120523, 4330601, 4330601, 4330601, 4330601, 5887820, 3818959, 3942615, 2577867, 2356776]⟩,
⟨53272,112272193411,13503866697,0,61995776,0,61995776,[96031722, 96031722, 96031722, 96031722, 96031722, 110033461, 110033461, 121051310, 110033461, 110033461, 80495474, 91816082, 111561611, 111561611, 111561611, 111561611, 91816082, 91816082, 91816082, 91816082, 65138611, 103358206, 100432974, 148970912, 162860960],[4128665, 4128665, 4128665, 4128665, 4128665, 3582524, 3582524, 3239241, 3582524, 3582524, 4960404, 4330601, 3529392, 3529392, 3529392, 3529392, 4330601, 4330601, 4330601, 4330601, 6179874, 3818959, 3942615, 2588082, 2356776]⟩,
⟨58946,112322653468,16032254706,0,61995776,0,61995776,[102301664, 102301664, 102301664, 102301664, 102301664, 112054253, 112054253, 121051310, 112054253, 112054253, 82973108, 91816082, 114995454, 114995454, 114995454, 114995454, 91816082, 91816082, 91816082, 91816082, 65929531, 103358206, 100432974, 149124318, 162860960],[3863622, 3863622, 3863622, 3863622, 3863622, 3512263, 3512263, 3239241, 3512263, 3512263, 4813050, 4330601, 3410000, 3410000, 3410000, 3410000, 4330601, 4330601, 4330601, 4330601, 6103071, 3818959, 3942615, 2585527, 2356776]⟩,
⟨51784,112189315334,10853589547,0,61995776,0,61995776,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 76683307, 91816082, 106278189, 106278189, 106278189, 106278189, 91816083, 91816083, 91816083, 91816083, 63921676, 103833523, 100894839, 148734877, 163296138],[4610157, 4610157, 4610157, 4610157, 4610157, 3766225, 3766225, 3371982, 3766225, 3766225, 5223214, 4330601, 3713092, 3713092, 3713092, 3713092, 4330601, 4330601, 4330601, 4330601, 6304805, 3798867, 3923091, 2592012, 2349529]⟩,
⟨46746,112189315334,8344546188,0,61995776,0,61995776,[121051310, 121051310, 121051310, 121051310, 121051310, 106714413, 106714413, 121051310, 106714413, 106714413, 92206133, 91816083, 127791839, 127791839, 127791839, 127791839, 91816083, 91816083, 91816083, 91816083, 68876932, 103358207, 100432974, 149695992, 162860960],[3239241, 3239241, 3239241, 3239241, 3239241, 3697925, 3697925, 3239241, 3697925, 3697925, 4310901, 4330601, 3050517, 3050517, 3050517, 3050517, 4330601, 4330601, 4330601, 4330601, 5835547, 3818959, 3942615, 2576007, 2356776]⟩,
⟨49416,112189315334,10227779254,0,61995776,0,61995776,[101608375, 101608375, 101608375, 101608375, 101608375, 106714413, 106714413, 121051310, 106714413, 106714413, 82699147, 91816082, 114615762, 114615762, 114615762, 114615762, 91816082, 91816083, 91816083, 91816083, 65842076, 103358206, 100432974, 149107355, 162860960],[3892928, 3892928, 3892928, 3892928, 3892928, 3697925, 3697925, 3239241, 3697925, 3697925, 4829344, 4330601, 3423201, 3423201, 3423201, 3423201, 4330601, 4330601, 4330601, 4330601, 6111009, 3818959, 3942615, 2585810, 2356776]⟩,
⟨48940,112189315334,10866363364,0,61995776,0,61995776,[84190090, 84190090, 84190090, 84190090, 84190090, 103548187, 103548187, 114975802, 103548187, 103548187, 75816129, 91816082, 105076336, 105076336, 105076336, 105076336, 91816082, 91816082, 91816082, 91816082, 63644853, 103358207, 100432974, 148681184, 162860960],[4740672, 4740672, 4740672, 4740672, 4740672, 3810928, 3810928, 3410683, 3810928, 3810928, 5283199, 4330601, 3754880, 3754880, 3754880, 3754880, 4330601, 4330601, 4330601, 4330601, 6333224, 3818959, 3942615, 2592907, 2356776]⟩,
⟨54848,112248179242,13009602691,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 109071757, 109071757, 121051310, 109071757, 109071757, 83294000, 91816082, 115440190, 115440190, 115440190, 115440190, 91816082, 91816082, 91816082, 91816082, 66031967, 103358206, 100432974, 149144186, 162860960],[3829294, 3829294, 3829294, 3829294, 3829294, 3615962, 3615962, 3239241, 3615962, 3615962, 4793965, 4330601, 3396343, 3396343, 3396343, 3396343, 4330601, 4330601, 4330601, 4330601, 6093773, 3818959, 3942615, 2585196, 2356776]⟩,
⟨50132,112189315334,10369184558,0,61995776,0,61995776,[84780052, 84780052, 84780052, 84780052, 84780052, 103871289, 103871289, 115334562, 103871289, 103871289, 76049259, 91816082, 105399439, 105399439, 105399439, 105399439, 91816083, 91816083, 91816083, 91816083, 63719273, 103948348, 101006414, 148695619, 163401267],[4705584, 4705584, 4705584, 4705584, 4705584, 3797270, 3797270, 3399301, 3797270, 3797270, 5267073, 4330601, 3743646, 3743646, 3743646, 3743646, 4330601, 4330601, 4330601, 4330601, 6325584, 3794099, 3918374, 2592666, 2347778]⟩,
⟨63174,116459991940,22085913915,0,61995776,0,61995776,[116335981, 116335981, 116335981, 116335981, 116335981, 121153441, 121153441, 134523979, 121153441, 121153441, 88518916, 107199618, 122681591, 122681591, 122681591, 122681591, 107199618, 107199618, 107199618, 107199618, 67699885, 109977436, 106887692, 149467694, 164040275],[3371263, 3371263, 3371263, 3371263, 3371263, 3236382, 3236382, 2894579, 3236382, 3236382, 4497131, 3681055, 3193596, 3193596, 3193596, 3193596, 3681055, 3681055, 3681055, 3681055, 5942383, 3584472, 3691900, 2579809, 2337137]⟩]
private theorem success : checkAll pk1_30_26_26_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_26_0 lg mn ≤ 104441778783191294 := by decide +kernel
theorem cert : Cert pk1_30_26_26_0 ![5000000000000,1490000000000,0,0] 104441778783191294 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_26_0 104441778783191294 ≤ 106875779006314706 := by decide +kernel
end pk1_30_26_26_0_v

namespace pk1_30_26_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54870994443,0,0,520726979],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![849537946291,0,0,17114580],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![647073394663,15773725839,305856085,0],
![0,59790952924,10382705104,527320540],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2168755316700,259472377339,0,1673934383],
![4092688924308,141064216729,67869671208,0],
![42869872125291,0,0,176106842],
![0,901709411838,33434165610,0],
![16790647291951,0,24174206013,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942322200796,118502513795,21711274141,462084054]
  | some i => match i.val with
    | 1 => ![440467429084,131011975903,16614438143,406520032]
    | 3 => ![415725206353,131011975903,16614438143,431777519]
    | 4 => ![415725206353,131011975903,16614438143,431777519]
    | 5 => ![757044002007,112286919783,16584431180,581903058]
    | 7 => ![980922002767,112286919783,16584431180,579745039]
    | 9 => ![777857413147,112293565978,16584431180,579745039]
    | 10 => ![828644003507,112343612676,16584431180,579745039]
    | 12 => ![699715666047,112342599262,16976091380,631592136]
    | 13 => ![1030461159047,112286922783,16584431180,579745039]
    | 15 => ![832988834947,112286919783,16584431180,579745039]
    | 16 => ![699715666047,112342599262,16584431180,631592136]
    | 17 => ![835221503587,112286919783,16584431180,579745039]
    | 18 => ![699715800796,112342599262,19595494359,631592136]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,131011195900,16613362431,135946600,2863339,100334165,3946792,[61152837, 61152837, 61152837, 61152837, 61152837, 90931436, 90931436, 100966662, 90931436, 90931436, 97177741, 88973974, 134682172, 134682172, 134682172, 134682172, 88973974, 88973974, 88973974, 88973974, 64796372, 115463911, 112196064, 154422962, 169722927],[6596718, 6596718, 6596718, 6596718, 6596718, 4375282, 4375282, 3920055, 4375282, 4375282, 4080220, 4474147, 2891106, 2891106, 2891106, 2891106, 4474147, 4474147, 4474147, 4474147, 6215008, 3395679, 3507332, 2497291, 2242506]⟩,
⟨66736,131011195900,16613362431,128310011,3036009,94698049,4185042,[58098201, 58098201, 58098201, 58098201, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 95970669, 87868804, 133009248, 133009248, 133009248, 133009248, 87868804, 87868804, 87868804, 87868804, 64411046, 115463910, 112196064, 154348225, 169722927],[6952583, 6952583, 6952583, 6952583, 6952583, 4459776, 4459776, 3998577, 4459776, 4459776, 4131246, 4529966, 2927842, 2927842, 2927842, 2927842, 4529966, 4529966, 4529966, 4529966, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨66736,131011195900,16613362431,128310011,3036009,94698049,4185042,[58098201, 58098201, 58098201, 58098201, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 95970669, 87868804, 133009248, 133009248, 133009248, 133009248, 87868804, 87868804, 87868804, 87868804, 64411046, 115463910, 112196064, 154348225, 169722927],[6952583, 6952583, 6952583, 6952583, 6952583, 4459776, 4459776, 3998577, 4459776, 4459776, 4131246, 4529966, 2927842, 2927842, 2927842, 2927842, 4529966, 4529966, 4529966, 4529966, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨53888,112236057594,12472685597,0,61995776,0,61995776,[93462160, 93462160, 93462160, 93462160, 93462160, 108586317, 108586318, 120614223, 108586318, 108586318, 109945109, 98102844, 152376933, 152376933, 152376933, 152376933, 98102845, 98102845, 98102845, 98102845, 68872021, 115463910, 112196064, 155213470, 169722927],[4247463, 4247463, 4247463, 4247463, 4247463, 3632840, 3632840, 3251479, 3632840, 3632840, 3585596, 4041114, 2531363, 2531363, 2531363, 2531363, 4041114, 4041114, 4041114, 4041114, 5835993, 3395679, 3507332, 2484127, 2242506]⟩,
⟨49888,112189315334,10391858249,0,61995776,0,61995776,[121051310, 121051310, 121051310, 121051310, 121051310, 106714413, 106714413, 121051310, 106714413, 106714413, 120867060, 98102844, 167514063, 167514063, 167514063, 167514063, 98102844, 98102845, 98102845, 98102845, 72358568, 115463910, 112196064, 155889716, 169722927],[3239241, 3239241, 3239241, 3239241, 3239241, 3697925, 3697925, 3239241, 3697925, 3697925, 3244400, 4041114, 2279289, 2279289, 2279289, 2279289, 4041114, 4041114, 4041114, 4041114, 5547432, 3395679, 3507332, 2472865, 2242506]⟩,
⟨53272,112272193411,13503866697,0,61995776,0,61995776,[96031722, 96031722, 96031722, 96031722, 96031722, 110033461, 110033461, 121051310, 110033461, 110033461, 110960498, 98102844, 153784198, 153784198, 153784198, 153784198, 98102845, 98102845, 98102845, 98102845, 69196157, 115463910, 112196064, 155276339, 169722927],[4128665, 4128665, 4128665, 4128665, 4128665, 3582524, 3582524, 3239241, 3582524, 3582524, 3550292, 4041114, 2507928, 2507928, 2507928, 2507928, 4041114, 4041114, 4041114, 4041114, 5806572, 3395679, 3507332, 2483080, 2242506]⟩,
⟨58946,112322653468,16032254706,0,61995776,0,61995776,[102301664, 102301664, 102301664, 102301664, 102301664, 112054253, 112054253, 121051310, 112054253, 112054253, 113438132, 98102844, 157218041, 157218041, 157218041, 157218041, 98102844, 98102844, 98102844, 98102844, 69987077, 115463910, 112196064, 155429745, 169722927],[3863622, 3863622, 3863622, 3863622, 3863622, 3512263, 3512263, 3239241, 3512263, 3512263, 3464146, 4041114, 2450745, 2450745, 2450745, 2450745, 4041114, 4041114, 4041114, 4041114, 5736211, 3395679, 3507332, 2480525, 2242506]⟩,
⟨51784,112189315334,10853589547,0,61995776,0,61995776,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 107148331, 98102844, 148500776, 148500776, 148500776, 148500776, 98102844, 98102844, 98102844, 98102844, 67979222, 115463910, 112657928, 155040304, 170158105],[4610157, 4610157, 4610157, 4610157, 4610157, 3766225, 3766225, 3371982, 3766225, 3766225, 3682838, 4041114, 2595911, 2595911, 2595911, 2595911, 4041114, 4041114, 4041114, 4041114, 5917029, 3395679, 3491273, 2487010, 2235259]⟩,
⟨46746,112189315334,8344546188,0,61995776,0,61995776,[121051310, 121051310, 121051310, 121051310, 121051310, 106714413, 106714413, 121051310, 106714413, 106714413, 123283836, 98102845, 170863562, 170863562, 170863562, 170863562, 98102845, 98102845, 98102845, 98102845, 73130060, 115463911, 112196064, 156039354, 169722927],[3239241, 3239241, 3239241, 3239241, 3239241, 3697925, 3697925, 3239241, 3697925, 3697925, 3176734, 4041114, 2225374, 2225374, 2225374, 2225374, 4041114, 4041114, 4041114, 4041114, 5486019, 3395679, 3507332, 2470374, 2242506]⟩,
⟨49416,112189315334,10227779254,0,61995776,0,61995776,[102838049, 102838049, 102838049, 102838049, 102838049, 106714413, 106714413, 121051310, 106714413, 106714413, 113650090, 98102844, 157511801, 157511801, 157511801, 157511801, 98102845, 98102844, 98102844, 98102844, 70054739, 115463910, 112196064, 155442869, 169722927],[3840947, 3840947, 3840947, 3840947, 3840947, 3697925, 3697925, 3239241, 3697925, 3697925, 3456777, 4041114, 2445853, 2445853, 2445853, 2445853, 4041114, 4041114, 4041114, 4041114, 5730825, 3395679, 3507332, 2480307, 2242506]⟩,
⟨48940,112189315334,10866363364,0,61995776,0,61995776,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 107148331, 98102844, 148500776, 148500776, 148500776, 148500776, 98102845, 98102845, 98102845, 98102845, 67979222, 115463910, 112196064, 155040304, 169722927],[4610157, 4610157, 4610157, 4610157, 4610157, 3766225, 3766225, 3371982, 3766225, 3766225, 3682838, 4041114, 2595911, 2595911, 2595911, 2595911, 4041114, 4041114, 4041114, 4041114, 5917029, 3395679, 3507332, 2487010, 2242506]⟩,
⟨54848,112248179242,13009602691,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 109071757, 109071757, 121051310, 109071757, 109071757, 113759024, 98102844, 157662778, 157662778, 157662778, 157662778, 98102844, 98102844, 98102844, 98102844, 70089513, 115463910, 112196064, 155449613, 169722927],[3829294, 3829294, 3829294, 3829294, 3829294, 3615962, 3615962, 3239241, 3615962, 3615962, 3452989, 4041114, 2443339, 2443339, 2443339, 2443339, 4041114, 4041114, 4041114, 4041114, 5728057, 3395679, 3507332, 2480194, 2242506]⟩,
⟨50132,112189315334,10369184558,0,61995776,0,61995776,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 107148331, 98102844, 148500776, 148500776, 148500776, 148500776, 98102844, 98102844, 98102844, 98102844, 67979222, 115463910, 115747238, 155040304, 170295726],[4610157, 4610157, 4610157, 4610157, 4610157, 3766225, 3766225, 3371982, 3766225, 3766225, 3682838, 4041114, 2595911, 2595911, 2595911, 2595911, 4041114, 4041114, 4041114, 4041114, 5917029, 3395679, 3387747, 2487010, 2232967]⟩,
⟨63174,118409883770,21710166304,0,61995776,0,61995776,[116335981, 116335981, 116335981, 116335981, 116335981, 121153441, 121153441, 134523979, 121153441, 121153441, 118983940, 108939289, 164904178, 164904178, 164904178, 164904178, 108939289, 108939289, 108939289, 108939289, 71757431, 121650626, 118207684, 155773121, 170902242],[3371263, 3371263, 3371263, 3371263, 3371263, 3236382, 3236382, 2894579, 3236382, 3236382, 3297124, 3620568, 2322751, 2322751, 2322751, 2322751, 3620568, 3620568, 3620568, 3620568, 5595285, 3222461, 3318858, 2474807, 2224907]⟩]
private theorem success : checkAll pk1_30_26_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_2_0 lg mn ≤ 108891362836760977 := by decide +kernel
theorem cert : Cert pk1_30_26_2_0 ![5000000000000,1490000000000,0,0] 108891362836760977 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_2_0 108891362836760977 ≤ 111325363059884389 := by decide +kernel
end pk1_30_26_2_0_v

namespace pk1_30_26_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258630296743,0,0,418418387],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![543811349731,0,0,45524540],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![124568625182,29564197356,8345263601,95858713],
![0,22456264413,0,409910977],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2532684236688,417768479109,0,2013014408],
![3490506966796,0,62613604354,0],
![0,0,0,0],
![43732597226555,907879778645,40794223702,0],
![16790647291951,0,23817934611,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448377216268,124966457057,27159461922,382345906]
  | some i => match i.val with
    | 1 => ![440467429085,128372963888,17210015895,406520032]
    | 3 => ![415725206354,128436261796,17210015895,432399505]
    | 4 => ![415725206354,128436261796,17210015895,432399505]
    | 5 => ![1118581203348,112440402590,17180008932,653429514]
    | 7 => ![1263110743308,112440402590,17180008932,653429514]
    | 9 => ![1135073950428,112468170224,17180008932,653429514]
    | 10 => ![1172988927988,112622514808,17180008932,653429514]
    | 12 => ![1045070303097,112440402590,18014117232,652614118]
    | 13 => ![1377360211428,112440402590,17180008932,653429514]
    | 15 => ![1108680191928,112440402590,17180008932,653429514]
    | 16 => ![1163461352248,114021018228,17180008932,653429514]
    | 17 => ![1197915428568,112457709094,17180008932,653429514]
    | 18 => ![1063446703097,112835797544,18055464132,622990554]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128372183885,17208940183,135946600,2863339,100334165,3946792,[67220893, 67220893, 67220893, 67220893, 67220893, 84037095, 84037095, 93311459, 84037095, 84037095, 66712717, 80791520, 92459585, 92459585, 92459585, 92459585, 80791520, 80791520, 80791520, 80791520, 60738826, 103705392, 103936882, 154422962, 169722927],[5985859, 5985859, 5985859, 5985859, 5985859, 4749771, 4749771, 4255074, 4749771, 4749771, 6031984, 4942797, 4298100, 4298100, 4298100, 4298100, 4942797, 4942797, 4942797, 4942797, 6644448, 3804283, 3794498, 2497291, 2242506]⟩,
⟨66736,128372183885,17208940183,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 103936882, 154348225, 169722927],[6210345, 6210345, 6210345, 6210345, 6210345, 4849266, 4849266, 4348893, 4849266, 4849266, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨66736,128372183885,17208940183,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353501, 103358207, 103936882, 154348225, 169722927],[6210345, 6210345, 6210345, 6210345, 6210345, 4849266, 4849266, 4348893, 4849266, 4849266, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨53888,112331280479,12451561890,0,61995776,0,61995776,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 124804219, 112399742, 112399742, 87177326, 91816082, 120822232, 120822232, 120822232, 120822232, 91816082, 91816083, 91816083, 91816083, 67271617, 103936882, 103936882, 155690054, 169722927],[3668669, 3668669, 3668669, 3668669, 3668669, 3500250, 3500250, 3134166, 3500250, 3500250, 4564890, 4330601, 3245655, 3245655, 3245655, 3245655, 4330601, 4330601, 4330601, 4330601, 5981255, 3794498, 3794498, 2476190, 2242506]⟩,
⟨49888,112331280479,10361101764,0,61995776,0,61995776,[121452922, 121452922, 121452922, 121452922, 121452922, 112399742, 112399742, 125398593, 112399742, 112399742, 94228235, 91816083, 130594345, 130594345, 130594345, 130594345, 91816083, 91816083, 91816083, 91816083, 69522435, 103936882, 103936882, 156126620, 169722927],[3227997, 3227997, 3227997, 3227997, 3227997, 3500250, 3500250, 3117524, 3500250, 3500250, 4208771, 4330601, 2980872, 2980872, 2980872, 2980872, 4330601, 4330601, 4330601, 4330601, 5776957, 3794498, 3794498, 2468920, 2242506]⟩,
⟨53272,112359125512,13485540288,0,61995776,0,61995776,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 125398593, 113514862, 113514862, 87981922, 91816082, 121937352, 121937352, 121937352, 121937352, 91816082, 91816082, 91816082, 91816082, 67528464, 103990109, 103936882, 155739872, 169722927],[3613531, 3613531, 3613531, 3613531, 3613531, 3461479, 3461479, 3117524, 3461479, 3461479, 4524253, 4330601, 3214433, 3214433, 3214433, 3214433, 4330601, 4330601, 4330601, 4330601, 5957942, 3792647, 3794498, 2475361, 2242506]⟩,
⟨58946,112513742644,15989965019,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 125398593, 116078427, 116078427, 89831621, 91816082, 124500917, 124500917, 124500917, 124500917, 91816082, 91816082, 91816082, 91816082, 68118931, 104285667, 103936882, 155854398, 169722927],[3486773, 3486773, 3486773, 3486773, 3486773, 3378474, 3378474, 3117524, 3378474, 3378474, 4430830, 4330601, 3142658, 3142658, 3142658, 3142658, 4330601, 4330601, 4330601, 4330601, 5904348, 3782371, 3794498, 2473454, 2242506]⟩,
⟨51784,112331280479,10821914099,0,61995776,0,61995776,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 83591062, 91816082, 115851898, 115851898, 115851898, 115851898, 91816083, 91816083, 91816083, 91816083, 66126796, 103936882, 104920500, 155468006, 170649714],[3940312, 3940312, 3940312, 3940312, 3940312, 3673065, 3673065, 3288685, 3673065, 3673065, 4776298, 4330601, 3384816, 3384816, 3384816, 3384816, 4330601, 4330601, 4330601, 4330601, 6085166, 3794498, 3760298, 2479888, 2227957]⟩,
⟨46746,112331280479,8313939889,0,61995776,0,61995776,[125398593, 125398593, 125398593, 125398593, 125398593, 112399742, 112399742, 125398593, 112399742, 112399742, 99801924, 91816083, 138319123, 138319123, 138319123, 138319123, 91816083, 91816083, 91816083, 91816083, 71301690, 103936882, 103936882, 156471722, 169722927],[3117524, 3117524, 3117524, 3117524, 3117524, 3500250, 3500250, 3117524, 3500250, 3500250, 3969291, 4330601, 2811240, 2811240, 2811240, 2811240, 4330601, 4330601, 4330601, 4330601, 5631563, 3794498, 3794498, 2463174, 2242506]⟩,
⟨49416,112331280479,10197200090,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 124060902, 111730305, 111730305, 86694304, 91816082, 120152795, 120152795, 120152795, 120152795, 91816082, 91816083, 91816082, 91816082, 67117425, 103936882, 103936882, 155660147, 169722927],[3701770, 3701770, 3701770, 3701770, 3701770, 3523526, 3523526, 3154977, 3523526, 3523526, 4591737, 4330601, 3264398, 3264398, 3264398, 3264398, 4330601, 4330601, 4330601, 4330601, 5995250, 3794498, 3794498, 2476688, 2242506]⟩,
⟨48940,113914961183,10507410016,0,61995776,0,61995776,[111871235, 111871235, 111871235, 111871235, 111871235, 115434225, 115434225, 125398593, 115434225, 115434225, 89366808, 91816082, 123856715, 123856715, 123856715, 123856715, 91816082, 91816082, 91816082, 91816082, 67970552, 106964169, 103936882, 155825619, 169722927],[3518626, 3518626, 3518626, 3518626, 3518626, 3396510, 3396510, 3117524, 3396510, 3396510, 4454306, 4330601, 3160694, 3160694, 3160694, 3160694, 4330601, 4330601, 4330601, 4330601, 5917815, 3689241, 3794498, 2473933, 2242506]⟩,
⟨54848,112348664622,12987216736,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095932, 125398593, 113095932, 113095932, 91047655, 91816082, 126186263, 126186263, 126186263, 126186263, 91816082, 91816082, 91816082, 91816082, 68507118, 103970112, 103936882, 155929691, 169722927],[3403513, 3403513, 3403513, 3403513, 3403513, 3476044, 3476044, 3117524, 3476044, 3476044, 4369412, 4330601, 3095471, 3095471, 3095471, 3095471, 4330601, 4330601, 4330601, 4330601, 5869114, 3793342, 3794498, 2472200, 2242506]⟩,
⟨50132,112727450834,10251812680,0,61995776,0,61995776,[102254436, 102254436, 102254436, 102254436, 102254436, 108671906, 108671906, 120664976, 108671906, 108671906, 84487565, 94698049, 117094395, 117094395, 117094395, 117094395, 94698049, 94698049, 94698049, 94698049, 66412982, 104694182, 104969259, 155523514, 170695655],[3865618, 3865618, 3865618, 3865618, 3865618, 3629864, 3629864, 3250058, 3629864, 3629864, 4722980, 4185042, 3350028, 3350028, 3350028, 3350028, 4185042, 4185042, 4185042, 4185042, 6059190, 3768167, 3758603, 2478964, 2227402]⟩,
⟨72374,124945105985,27158303485,0,61995776,0,61995776,[139266981, 139266981, 139266981, 139266981, 139266981, 134698307, 134698307, 149563661, 134698307, 134698307, 103266494, 125059470, 143120797, 143120797, 143120797, 143120797, 125059470, 125059470, 125059470, 125059470, 72407663, 114219232, 115665971, 156686236, 171657981],[2790425, 2790425, 2790425, 2790425, 2790425, 2890751, 2890751, 2578211, 2890751, 2890751, 3822836, 3127019, 2705797, 2705797, 2705797, 2705797, 3127019, 3127019, 3127019, 3127019, 5543524, 3436988, 3390022, 2459601, 2215779]⟩]
private theorem success : checkAll pk1_30_26_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_8_0 lg mn ≤ 114555726208463250 := by decide +kernel
theorem cert : Cert pk1_30_26_8_0 ![5000000000000,1490000000000,0,0] 114555726208463250 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_8_0 114555726208463250 ≤ 117097566301648762 := by decide +kernel
end pk1_30_26_8_0_v

namespace pk1_30_2_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258630296743,0,0,418418387],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,45524540],
![543811349731,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1246573359150,93553662955,2951890005,0],
![0,0,8642430208,483780886],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1837642941657,426445983044,76038346880,1472048392],
![6100235842148,0,0,0],
![42432093660913,0,0,153708881],
![0,641566123191,53074464400,0],
![17337171977006,216102950334,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448377269395,122873407381,27573641552,382503040]
  | some i => match i.val with
    | 1 => ![440467563418,128372963888,17210015895,406520032]
    | 3 => ![415724972652,128372963888,17210015895,432399505]
    | 4 => ![415724972652,128372963888,17210015895,432399505]
    | 5 => ![1118581337681,112432505893,17180008407,531319501]
    | 7 => ![1263110877641,112432508893,17180008407,531319501]
    | 9 => ![1135074084761,112432508893,17180008407,531319501]
    | 10 => ![1172989062321,112533903152,17180008407,531319501]
    | 12 => ![1045070126801,112650840170,18014116707,539823371]
    | 13 => ![1304145764641,112432508893,17180008407,531319501]
    | 15 => ![1108680326261,112432508893,17180008407,531319501]
    | 16 => ![1163461486581,112453430714,17180008407,531319501]
    | 17 => ![1197915231841,112432508893,17180008407,531319501]
    | 18 => ![1072928869395,112457871893,18076799007,525121350]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128372183885,17208940183,135946600,2863339,100334165,3946792,[67220893, 67220893, 67220893, 67220893, 67220893, 84037095, 84037095, 93311459, 84037095, 84037095, 121449995, 91930650, 168321974, 168321974, 168321974, 168321974, 91930650, 91930650, 91930650, 91930650, 67388104, 127199363, 123599381, 159667295, 175429710],[5985859, 5985859, 5985859, 5985859, 5985859, 4749771, 4749771, 4255074, 4749771, 4749771, 3228079, 4324815, 2265836, 2265836, 2265836, 2265836, 4324815, 4324815, 4324815, 4324815, 5970682, 3067106, 3167899, 2409959, 2170225]⟩,
⟨66736,128372183885,17208940183,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 127199362, 123599381, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 4849266, 4849266, 4348893, 4849266, 4849266, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨66736,128372183885,17208940183,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 127199362, 123599381, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 4849266, 4849266, 4348893, 4849266, 4849266, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨53888,112331280479,12451561890,0,61995776,0,61995776,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 124804219, 112399742, 112399742, 141914604, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 73920895, 127199362, 123599381, 160934387, 175429710],[3668669, 3668669, 3668669, 3668669, 3668669, 3500250, 3500250, 3134166, 3500250, 3500250, 2732285, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5423066, 3067106, 3167899, 2388858, 2170225]⟩,
⟨49888,112331280479,10361101764,0,61995776,0,61995776,[121452922, 121452922, 121452922, 121452922, 121452922, 112399742, 112399742, 125398593, 112399742, 112399742, 146945236, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 76171713, 127199363, 123599381, 161370953, 175429710],[3227997, 3227997, 3227997, 3227997, 3227997, 3500250, 3500250, 3117524, 3500250, 3500250, 2621815, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5258602, 3067106, 3167899, 2381588, 2170225]⟩,
⟨53272,112359125512,13485540288,0,61995776,0,61995776,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 125398593, 113514862, 113514862, 142719201, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74177742, 127199363, 123599381, 160984205, 175429710],[3613531, 3613531, 3613531, 3613531, 3613531, 3461479, 3461479, 3117524, 3461479, 3461479, 2714616, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5402620, 3067106, 3167899, 2388029, 2170225]⟩,
⟨58946,112513742644,15989965019,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 125398593, 116078427, 116078427, 144568900, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74768209, 127199362, 123599381, 161098731, 175429710],[3486773, 3486773, 3486773, 3486773, 3486773, 3378474, 3378474, 3117524, 3378474, 3378474, 2673998, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5355686, 3067106, 3167899, 2386122, 2170225]⟩,
⟨51784,112331280479,10821914099,0,61995776,0,61995776,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 138328340, 104706585, 191714287, 191714287, 191714287, 191714287, 104706585, 104706585, 104706585, 104706585, 72776074, 127199363, 124582999, 160712339, 176356497],[3940312, 3940312, 3940312, 3940312, 3940312, 3673065, 3673065, 3288685, 3673065, 3673065, 2811038, 3767736, 1973544, 1973544, 1973544, 1973544, 3767736, 3767736, 3767736, 3767736, 5514198, 3067106, 3140360, 2392556, 2159032]⟩,
⟨46746,112331280479,8313939889,0,61995776,0,61995776,[125398593, 125398593, 125398593, 125398593, 125398593, 112399742, 112399742, 125398593, 112399742, 112399742, 146945236, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 76810768, 127199363, 123599381, 161494903, 175429710],[3117524, 3117524, 3117524, 3117524, 3117524, 3500250, 3500250, 3117524, 3500250, 3500250, 2621815, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5214397, 3067106, 3167899, 2379524, 2170225]⟩,
⟨49416,112331280479,10197200090,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 124060902, 111730305, 111730305, 141431582, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 73766703, 127199363, 123599381, 160904480, 175429710],[3701770, 3701770, 3701770, 3701770, 3701770, 3523526, 3523526, 3154977, 3523526, 3523526, 2742892, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5435340, 3067106, 3167899, 2389356, 2170225]⟩,
⟨48940,112433171694,10815638555,0,61995776,0,61995776,[111871235, 111871235, 111871235, 111871235, 111871235, 115434225, 115434225, 125398593, 115434225, 115434225, 144104086, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74619830, 127199363, 123599381, 161069952, 175429710],[3518626, 3518626, 3518626, 3518626, 3518626, 3396510, 3396510, 3117524, 3396510, 3396510, 2684205, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5367429, 3067106, 3167899, 2386601, 2170225]⟩,
⟨54848,112348664622,12987216736,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095932, 125398593, 113095932, 113095932, 145784934, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 75156396, 127199363, 123599381, 161174023, 175429710],[3403513, 3403513, 3403513, 3403513, 3403513, 3476044, 3476044, 3117524, 3476044, 3476044, 2647294, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5328834, 3067106, 3167899, 2384868, 2170225]⟩,
⟨50132,112356679996,10332680918,0,61995776,0,61995776,[103166181, 103166181, 103166181, 103166181, 103166181, 109313024, 109313024, 121376849, 109313024, 109313024, 139687432, 105735340, 193597903, 193597903, 193597903, 193597903, 105735340, 105735340, 105735340, 105735340, 73209929, 127235078, 124656916, 160796489, 176426144],[3827077, 3827077, 3827077, 3827077, 3827077, 3607573, 3607573, 3230127, 3607573, 3607573, 2781192, 3731967, 1950795, 1950795, 1950795, 1950795, 3731967, 3731967, 3731967, 3731967, 5479661, 3066106, 3138290, 2391155, 2158191]⟩,
⟨72374,122779421622,27572483115,0,61995776,0,61995776,[139266981, 139266981, 139266981, 139266981, 139266981, 134698307, 134698307, 149563661, 134698307, 134698307, 158003772, 119599754, 218983186, 202924354, 218983186, 218983186, 119599754, 119599754, 119599754, 119599754, 79056941, 136663815, 135816889, 161930568, 177364765],[2790425, 2790425, 2790425, 2790425, 2790425, 2890751, 2890751, 2578211, 2890751, 2890751, 2437661, 3279882, 1705910, 1838152, 1705910, 1705910, 3279882, 3279882, 3279882, 3279882, 5059024, 2847590, 2866188, 2372269, 2146854]⟩]
private theorem success : checkAll pk1_30_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_2_0_0 lg mn ≤ 120736085033691632 := by decide +kernel
theorem cert : Cert pk1_30_2_0_0 ![5000000000000,1490000000000,0,0] 120736085033691632 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_2_0_0 120736085033691632 ≤ 123277925126877144 := by decide +kernel
end pk1_30_2_0_0_v

namespace pk1_30_2_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54870994443,0,0,520726979],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![849537946291,0,0,17114580],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1253617262070,14416310142,12189897965,493282250],
![0,79279317958,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1728631744477,426445983044,76038346880,1466737868],
![6100235842148,0,0,0],
![42432093660913,0,0,159019405],
![0,857669073525,53074464400,0],
![17337171977006,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942321967095,118280601176,21754809033,462070124]
  | some i => match i.val with
    | 1 => ![440467563418,131011975903,16614438143,406520032]
    | 3 => ![415724972652,131011975903,16614438143,431777519]
    | 4 => ![415724972652,131011975903,16614438143,431777519]
    | 5 => ![757044136341,112290543748,16584430655,581903058]
    | 7 => ![980516257541,112290540748,16584430655,550228097]
    | 9 => ![777857547481,112293565978,16584430655,565627732]
    | 10 => ![828644137841,112343612676,16584430655,550228097]
    | 12 => ![699715469321,112290543748,16976091755,631592136]
    | 13 => ![1030461293381,112290540748,16584430655,550228097]
    | 15 => ![832988638221,112290543748,16584430655,550228097]
    | 16 => ![699715469321,112290540748,16584430655,631592136]
    | 17 => ![835221637921,112290540748,16584430655,550228097]
    | 18 => ![699715567095,112290543748,17099949755,631592136]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,131011195900,16613362431,135946600,2863339,100334165,3946792,[61152837, 61152837, 61152837, 61152837, 61152837, 90931436, 90931436, 100966662, 90931436, 90931436, 126768133, 95956174, 175692576, 175692576, 175692576, 175692576, 95956174, 95956174, 95956174, 95956174, 67388104, 127199363, 123599381, 159667295, 175429710],[6596718, 6596718, 6596718, 6596718, 6596718, 4375282, 4375282, 3920055, 4375282, 4375282, 3079179, 4131859, 2167050, 2167050, 2167050, 2167050, 4131859, 4131859, 4131859, 4131859, 5970682, 3067106, 3167899, 2409959, 2170225]⟩,
⟨66736,131011195900,16613362431,128310011,3036009,94698049,4185042,[58098202, 58098202, 58098202, 58098202, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 125561062, 95042491, 174019651, 174019651, 174019651, 174019651, 95042491, 95042491, 95042491, 95042491, 67002779, 127199362, 123599381, 159592557, 175429710],[6952583, 6952583, 6952583, 6952583, 6952583, 4459776, 4459776, 3998577, 4459776, 4459776, 3112975, 4170482, 2187255, 2187255, 2187255, 2187255, 4170482, 4170482, 4170482, 4170482, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨66736,131011195900,16613362431,128310011,3036009,94698049,4185042,[58098201, 58098201, 58098201, 58098201, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 125561062, 95042491, 174019651, 174019651, 174019651, 174019651, 95042491, 95042491, 95042491, 95042491, 67002779, 127199362, 123599381, 159592557, 175429710],[6952583, 6952583, 6952583, 6952583, 6952583, 4459776, 4459776, 3998577, 4459776, 4459776, 3112975, 4170482, 2187255, 2187255, 2187255, 2187255, 4170482, 4170482, 4170482, 4170482, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨53888,112236057594,12472685597,0,61995776,0,61995776,[93462160, 93462160, 93462160, 93462160, 93462160, 108586317, 108586318, 120614223, 108586318, 108586318, 139535502, 103503337, 193387337, 193387337, 193387337, 193387337, 103503337, 103503337, 103503337, 103503337, 71463753, 127199363, 123599381, 160457803, 175429710],[4247463, 4247463, 4247463, 4247463, 4247463, 3632840, 3632840, 3251479, 3632840, 3632840, 2784529, 3812824, 1953338, 1953338, 1953338, 1953338, 3812824, 3812824, 3812824, 3812824, 5618663, 3067106, 3167899, 2396795, 2170225]⟩,
⟨49888,112189315334,10391858249,0,61995776,0,61995776,[121051310, 121051310, 121051310, 121051310, 121051310, 106714413, 106714413, 121051310, 106714413, 106714413, 150437644, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74943976, 127199362, 123599381, 161132823, 175429710],[3239241, 3239241, 3239241, 3239241, 3239241, 3697925, 3697925, 3239241, 3697925, 3697925, 2563657, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5343528, 3067106, 3167899, 2385554, 2170225]⟩,
⟨53272,112272193411,13503866697,0,61995776,0,61995776,[96031722, 96031722, 96031722, 96031722, 96031722, 110033461, 110033461, 121051310, 110033461, 110033461, 140550891, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 71787889, 127199362, 123599381, 160520672, 175429710],[4128665, 4128665, 4128665, 4128665, 4128665, 3582524, 3582524, 3239241, 3582524, 3582524, 2762231, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5592860, 3067106, 3167899, 2395748, 2170225]⟩,
⟨58946,112322653468,16032254706,0,61995776,0,61995776,[102301664, 102301664, 102301664, 102301664, 102301664, 112054253, 112054253, 121051310, 112054253, 112054253, 143028525, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 72578809, 127199362, 123599381, 160674078, 175429710],[3863622, 3863622, 3863622, 3863622, 3863622, 3512263, 3512263, 3239241, 3512263, 3512263, 2707824, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5529901, 3067106, 3167899, 2393193, 2170225]⟩,
⟨51784,112189315334,10853589547,0,61995776,0,61995776,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 70570954, 127199363, 124061245, 160284636, 175864889],[4610157, 4610157, 4610157, 4610157, 4610157, 3766225, 3766225, 3371982, 3766225, 3766225, 2845945, 3812824, 2000153, 2000153, 2000153, 2000153, 3812824, 3812824, 3812824, 3812824, 5689732, 3067106, 3154968, 2399678, 2164969]⟩,
⟨46746,112189315334,8344546188,0,61995776,0,61995776,[121051310, 121051310, 121051310, 121051310, 121051310, 106714413, 106714413, 121051310, 106714413, 106714413, 152874229, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 75721792, 127199362, 123599381, 161283687, 175429710],[3239241, 3239241, 3239241, 3239241, 3239241, 3697925, 3697925, 3239241, 3697925, 3697925, 2523081, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5289724, 3067106, 3167899, 2383042, 2170225]⟩,
⟨49416,112189315334,10227779254,0,61995776,0,61995776,[102838049, 102838049, 102838049, 102838049, 102838049, 106714413, 106714413, 121051310, 106714413, 106714413, 143240483, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 72646471, 127199363, 123599381, 160687201, 175429710],[3840947, 3840947, 3840947, 3840947, 3840947, 3697925, 3697925, 3239241, 3697925, 3697925, 2703169, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5524514, 3067106, 3167899, 2392975, 2170225]⟩,
⟨48940,112189315334,10866363364,0,61995776,0,61995776,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 70570954, 127199362, 123599381, 160284636, 175429710],[4610157, 4610157, 4610157, 4610157, 4610157, 3766225, 3766225, 3371982, 3766225, 3766225, 2845945, 3812824, 2000153, 2000153, 2000153, 2000153, 3812824, 3812824, 3812824, 3812824, 5689732, 3067106, 3167899, 2399678, 2170225]⟩,
⟨54848,112248179242,13009602691,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 109071757, 109071757, 121051310, 109071757, 109071757, 143349417, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 72681245, 127199362, 123599381, 160693946, 175429710],[3829294, 3829294, 3829294, 3829294, 3829294, 3615962, 3615962, 3239241, 3615962, 3615962, 2700777, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5521746, 3067106, 3167899, 2392862, 2170225]⟩,
⟨50132,112189315334,10369184558,0,61995776,0,61995776,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 70570954, 127199363, 124207304, 160284636, 176002509],[4610157, 4610157, 4610157, 4610157, 4610157, 3766225, 3766225, 3371982, 3766225, 3766225, 2845945, 3812824, 2000153, 2000153, 2000153, 2000153, 3812824, 3812824, 3812824, 3812824, 5689732, 3067106, 3150878, 2399678, 2163307]⟩,
⟨63174,118183965286,21753701196,0,61995776,0,61995776,[116335981, 116335981, 116335981, 116335981, 116335981, 121153441, 121153441, 134523979, 121153441, 121153441, 148574332, 112462211, 205914582, 205914582, 205914582, 202924354, 112462211, 112462211, 112462211, 112462211, 74349163, 132967453, 129662338, 161017453, 176609025],[3371263, 3371263, 3371263, 3371263, 3371263, 3236382, 3236382, 2894579, 3236382, 3236382, 2594686, 3498078, 1813528, 1813528, 1813528, 1838152, 3498078, 3498078, 3498078, 3498078, 5388975, 2928760, 3001339, 2387475, 2155982]⟩]
private theorem success : checkAll pk1_30_2_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_2_2_0 lg mn ≤ 112770655941364302 := by decide +kernel
theorem cert : Cert pk1_30_2_2_0 ![5000000000000,1490000000000,0,0] 112770655941364302 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_2_2_0 112770655941364302 ≤ 115204656164487714 := by decide +kernel
end pk1_30_2_2_0_v

namespace pk1_30_30_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258630296743,0,0,418418387],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![228687835844,0,0,39953221],
![0,0,0,2896742],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![960615374436,84951714900,8163971378,0],
![0,0,0,500328512],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2272304145073,400634413147,68934372844,530347584],
![4092688924308,0,0,1273731951],
![0,0,0,0],
![42869872125291,901709411838,33787864868,0],
![16790647291951,0,23820506754,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448377216268,113713793361,29324408915,382722611]
  | some i => match i.val with
    | 1 => ![440467429085,124543194252,18074326317,406520032]
    | 3 => ![415725206354,124543194252,18074326317,432399505]
    | 4 => ![415725206354,124543194252,18074326317,432399505]
    | 5 => ![1071753428468,102802064567,18044319356,626963374]
    | 7 => ![1233910589188,102802067567,18044319356,626963374]
    | 9 => ![1068516323788,102847584750,18044319356,626963374]
    | 10 => ![1172988927988,103133545183,18070936825,626963374]
    | 12 => ![998335503097,102802067567,18773274356,605245243]
    | 13 => ![1376326973168,102802064567,18044319356,626963374]
    | 15 => ![1108680191928,102802064567,18044319356,626963374]
    | 16 => ![1122453281108,103336971829,18044319356,626963374]
    | 17 => ![1197915428568,102802064567,18044319356,626963374]
    | 18 => ![1137818703097,103555863237,22810165894,511614287]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124542414249,18073250605,135946600,2863339,100334165,3946792,[67220893, 67220893, 67220893, 67220893, 67220893, 75466498, 75466498, 69653538, 75466498, 75466498, 92126086, 84348781, 153603424, 153603424, 153603424, 153603424, 84348781, 84348781, 84348781, 84348781, 64796372, 115463910, 112196064, 154422962, 169722927],[5985859, 5985859, 5985859, 5985859, 5985859, 5307384, 5307384, 5765058, 5307384, 5307384, 4314944, 4731234, 2510938, 2510938, 2510938, 2510938, 4731234, 4731234, 4731234, 4731234, 6215008, 3395679, 3507332, 2497291, 2242506]⟩,
⟨66736,124542414249,18073250605,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463910, 112196064, 154348225, 169722927],[6210345, 6210345, 6210345, 6210345, 6210345, 5460238, 5460238, 5933660, 5460238, 5460238, 4375909, 4796962, 2544453, 2544453, 2544453, 2544453, 4796962, 4796962, 4796962, 4796962, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨66736,124542414249,18073250605,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463910, 112196064, 154348225, 169722927],[6210345, 6210345, 6210345, 6210345, 6210345, 5460238, 5460238, 5933660, 5460238, 5460238, 4375909, 4796962, 2544453, 2544453, 2544453, 2544453, 4796962, 4796962, 4796962, 4796962, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨53888,102704460117,14587121316,0,61995776,0,61995776,[103053160, 103053160, 103053160, 103053160, 103053160, 104400062, 104400062, 97630684, 104400062, 104400062, 110306180, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 70599892, 115463910, 112196064, 155548606, 169722927],[3831854, 3831854, 3831854, 3831854, 3831854, 3778393, 3778393, 4061074, 3778393, 3778393, 3573042, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5687429, 3395679, 3507332, 2478546, 2242506]⟩,
⟨49888,102704460117,12446734469,0,61995776,0,61995776,[118645210, 118645210, 118645210, 118645210, 118645210, 104400062, 104400062, 109804656, 104400062, 104400062, 118217065, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 73125235, 115463911, 112196064, 156038418, 169722927],[3306608, 3306608, 3306608, 3306608, 3306608, 3778393, 3778393, 3590480, 3778393, 3778393, 3318595, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5486403, 3395679, 3507332, 2470389, 2242506]⟩,
⟨53272,102829040700,15494605172,0,61995776,0,61995776,[102741905, 102741905, 102741905, 102741905, 102741905, 105515182, 105515183, 97387662, 105515183, 105515183, 110148260, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 70549480, 115463911, 112196064, 155538828, 169722927],[3845012, 3845012, 3845012, 3845012, 3845012, 3739621, 3739621, 4071347, 3739621, 3739621, 3578533, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5691442, 3395679, 3507332, 2478709, 2242506]⟩,
⟨58946,103115440751,18069890469,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 108078747, 108078748, 105230963, 108078748, 108078748, 115244990, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72176477, 115463911, 112196064, 155854398, 169722927],[3486773, 3486773, 3486773, 3486773, 3486773, 3650488, 3650488, 3749503, 3650488, 3650488, 3401809, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5561928, 3395679, 3507332, 2473454, 2242506]⟩,
⟨51784,102704460117,12969862798,0,61995776,0,61995776,[95993731, 95993731, 95993731, 95993731, 95993731, 99806624, 99806624, 92118817, 99806624, 99806624, 106724462, 95976096, 177943551, 177943551, 177943551, 177943551, 95976096, 95976096, 95976096, 95976096, 69456522, 115463911, 113055681, 155326839, 170532877],[4130271, 4130271, 4130271, 4130271, 4130271, 3969092, 3969092, 4315311, 3969092, 3969092, 3697576, 4131016, 2139864, 2139864, 2139864, 2139864, 4131016, 4131016, 4131016, 4131016, 5782940, 3395679, 3477444, 2482239, 2229368]⟩,
⟨46746,102704460117,10389388376,0,61995776,0,61995776,[131707428, 131707428, 131707428, 131707428, 131707428, 104400062, 104400062, 120496567, 104400062, 104400062, 125164877, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 75343142, 115463910, 112196064, 156468601, 169722927],[2956430, 2956430, 2956430, 2956430, 2956430, 3778393, 3778393, 3254773, 3778393, 3778393, 3124068, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5315916, 3395679, 3507332, 2463226, 2242506]⟩,
⟨49416,102704460117,12270808535,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 104400062, 104400062, 100402980, 104400062, 104400062, 112107673, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 71174971, 115463910, 112196064, 155660147, 169722927],[3701770, 3701770, 3701770, 3701770, 3701770, 3778393, 3778393, 3943883, 3778393, 3778393, 3510405, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5641651, 3395679, 3507332, 2476688, 2242506]⟩,
⟨48940,103319181525,12711448917,0,61995776,0,61995776,[107928138, 107928138, 107928138, 107928138, 107928138, 109902430, 109902430, 101436972, 109902430, 109902430, 112779581, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 71389460, 115463910, 112196064, 155701750, 169722927],[3655725, 3655725, 3655725, 3655725, 3655725, 3587080, 3587080, 3900174, 3587080, 3587080, 3487044, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5624577, 3395679, 3507332, 2475996, 2242506]⟩,
⟨54848,102782237963,15118408326,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 105096251, 105096252, 107102304, 105096252, 105096252, 116461024, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72564664, 115463910, 112196064, 155929691, 169722927],[3403513, 3403513, 3403513, 3403513, 3403513, 3754187, 3754187, 3684438, 3754187, 3754187, 3367762, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5531027, 3395679, 3507332, 2472200, 2242506]⟩,
⟨50132,103458811614,12273380846,0,61995776,0,61995776,[109405579, 109405579, 109405579, 109405579, 109405579, 111152258, 111152258, 102590530, 111152258, 111152258, 113529185, 103945026, 189289184, 189289184, 189289184, 189289184, 103945026, 103945026, 103945026, 103945026, 71628752, 116214157, 117816558, 155748162, 170881585],[3604355, 3604355, 3604355, 3604355, 3604355, 3543624, 3543624, 3851411, 3543624, 3543624, 3460981, 3794214, 2002834, 2002834, 2002834, 2002834, 3794214, 3794214, 3794214, 3794214, 5605528, 3374674, 3329809, 2475223, 2225156]⟩,
⟨72374,113624916614,29323250478,0,61995776,0,61995776,[139266981, 139266981, 139266981, 139266981, 139266981, 136413246, 136413246, 125905739, 136413246, 136413246, 128679863, 117816680, 202924354, 214550172, 202924354, 214550172, 117816680, 117816680, 117816680, 117816680, 76465209, 126324936, 125458923, 156686236, 171657981],[2790425, 2790425, 2790425, 2790425, 2790425, 2853092, 2853092, 3103325, 2853092, 2853092, 3025654, 3329806, 1838152, 1742416, 1838152, 1742416, 3329806, 3329806, 3329806, 3329806, 5238300, 3091588, 3115835, 2459601, 2215779]⟩]
private theorem success : checkAll pk1_30_30_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_0_0 lg mn ≤ 115483329755493351 := by decide +kernel
theorem cert : Cert pk1_30_30_0_0 ![5000000000000,1490000000000,0,0] 115483329755493351 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_0_0 115483329755493351 ≤ 118025169848678863 := by decide +kernel
end pk1_30_30_0_0_v

namespace pk1_30_30_10_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54870994443,0,0,520726979],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![479568619278,0,0,39880351],
![0,0,0,0],
![0,591369301,0,4692001],
![0,0,0,0],
![0,0,0,0],
![352407561870,60646572182,0,545918775],
![0,0,6316755940,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2572847332752,418294952161,63678305990,599148307],
![3490506966796,0,0,1360113028],
![43732597226555,0,0,0],
![0,705979250947,40514853694,0],
![16790647291951,201900527698,24097304619,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942322200798,106188208629,24071395918,462896042]
  | some i => match i.val with
    | 1 => ![440467429086,124102328070,18173821920,406520032]
    | 3 => ![415725206355,124102328070,18173821920,431777519]
    | 4 => ![415725206355,124102328070,18173821920,431777519]
    | 5 => ![757044002009,102696449824,18143814957,667985690]
    | 7 => ![1016034888489,102696449824,18143814957,667985690]
    | 9 => ![774835166409,102724579276,18143814957,667985690]
    | 10 => ![828644003509,102774807304,18170432427,667985690]
    | 12 => ![714514379109,102846095369,18143814957,667985690]
    | 13 => ![1061357995669,102696449824,18143814957,667985690]
    | 15 => ![858971747989,102696449824,18143814957,667985690]
    | 16 => ![672098640849,103870629550,18143814957,667985690]
    | 17 => ![835221503589,102705882244,18143814957,667985690]
    | 18 => ![704846600798,102919381529,18670878357,667192151]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124101548067,18172746208,135946600,2863339,100334165,3946792,[61152837, 61152837, 61152837, 61152837, 61152837, 79299382, 79299382, 73191187, 79299382, 79299382, 64753350, 78418656, 107964386, 107964386, 107964386, 107964386, 78418656, 78418656, 78418656, 78418656, 60738826, 103705392, 103936882, 154422962, 169722927],[6596718, 6596718, 6596718, 6596718, 6596718, 5042254, 5042254, 5481153, 5042254, 5042254, 6219425, 5103176, 3654464, 3654464, 3654464, 3654464, 5103176, 5103176, 5103176, 5103176, 6644448, 3804283, 3794498, 2497291, 2242506]⟩,
⟨66736,124101548067,18172746208,128310011,3036009,94698049,4185042,[58098201, 58098201, 58098201, 58098201, 58098201, 77286811, 77286811, 71333638, 77286811, 77286811, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956849, 76956849, 76956849, 76956849, 60353500, 103358206, 103936882, 154348225, 169722927],[6952583, 6952583, 6952583, 6952583, 6952583, 5181468, 5181468, 5629020, 5181468, 5181468, 6343344, 5204292, 3724440, 3724440, 3724440, 3724440, 5204292, 5204292, 5204292, 5204292, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨66736,124101548067,18172746208,128310011,3036009,94698049,4185042,[58098201, 58098201, 58098201, 58098201, 58098201, 77286811, 77286811, 71333638, 77286811, 77286811, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358207, 103936882, 154348225, 169722927],[6952583, 6952583, 6952583, 6952583, 6952583, 5181468, 5181468, 5629020, 5181468, 5181468, 6343344, 5204292, 3724440, 3724440, 3724440, 3724440, 5204292, 5204292, 5204292, 5204292, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨53888,102587327713,14613105306,0,61995776,0,61995776,[93462160, 93462160, 93462160, 93462160, 93462160, 100586637, 100586638, 92838748, 100586637, 100586637, 77520718, 87986220, 129251642, 129251642, 129251642, 129251642, 87986220, 87986220, 87986220, 87986220, 64814475, 103936882, 103936882, 155213470, 169722927],[4247463, 4247463, 4247463, 4247463, 4247463, 3936119, 3936119, 4278950, 3936119, 3936119, 5165288, 4524036, 3010357, 3010357, 3010357, 3010357, 4524036, 4524036, 4524036, 4524036, 6213150, 3794498, 3794498, 2484127, 2242506]⟩,
⟨49888,102587327713,12472110987,0,61995776,0,61995776,[125436334, 125436334, 125436334, 125436334, 125436334, 100586637, 100586637, 112282502, 108644954, 108644954, 90155649, 87986220, 150318081, 150318081, 150318081, 150318081, 87986220, 87986220, 87986220, 87986220, 68847845, 103936882, 103936882, 155995778, 169722927],[3116468, 3116468, 3116468, 3116468, 3116468, 3936119, 3936119, 3504327, 3630802, 3630802, 4414465, 4524036, 2565648, 2565648, 2565648, 2565648, 4524036, 4524036, 4524036, 4524036, 5838187, 3794498, 3794498, 2471099, 2242506]⟩,
⟨53272,102615571353,15539607266,0,61995776,0,61995776,[95658604, 95658604, 95658604, 95658604, 95658604, 102033781, 102033781, 94174423, 102033781, 102033781, 78388666, 87986221, 130698786, 130698786, 130698786, 130698786, 87986221, 87986221, 87986221, 87986221, 65091544, 103990871, 103936882, 155267210, 169722927],[4144437, 4144437, 4144437, 4144437, 4144437, 3874946, 3874946, 4211489, 3874946, 3874946, 5105250, 4524036, 2978579, 2978579, 2978579, 2978579, 4524036, 4524036, 4524036, 4524036, 6184706, 3792620, 3794498, 2483232, 2242506]⟩,
⟨58946,102665862278,18169386071,0,61995776,0,61995776,[102301664, 102301664, 102301664, 102301664, 102301664, 104054573, 104054574, 98214122, 106410615, 106410615, 81013741, 87986220, 135075619, 135075619, 135075619, 135075619, 87986220, 87986220, 87986220, 87986220, 65929531, 104087004, 103936882, 155429745, 169722927],[3863622, 3863622, 3863622, 3863622, 3863622, 3790406, 3790406, 4036410, 3708488, 3708488, 4929581, 4524036, 2882466, 2882466, 2882466, 2882466, 4524036, 4524036, 4524036, 4524036, 6103071, 3789278, 3794498, 2480525, 2242506]⟩,
⟨51784,102587327713,12995997532,0,61995776,0,61995776,[88211587, 88211587, 88211587, 88211587, 88211587, 97127255, 97127255, 89645832, 97127255, 97127255, 75445899, 87986220, 125792260, 125792260, 125792260, 125792260, 87986220, 87986220, 87986220, 87986220, 64152143, 103936882, 103936882, 155085005, 169722927],[4512653, 4512653, 4512653, 4512653, 4512653, 4082355, 4082355, 4440214, 4082355, 4082355, 5308809, 4524036, 3106502, 3106502, 3106502, 3106502, 4524036, 4524036, 4524036, 4524036, 6281145, 3794498, 3794498, 2486266, 2242506]⟩,
⟨46746,102587327713,10414640979,0,61995776,0,61995776,[131031796, 131031796, 131031796, 131031796, 131031796, 100586637, 100586637, 115685148, 108644954, 108644954, 92366755, 87986220, 154004696, 154004696, 154004696, 154004696, 87986220, 87986220, 87986220, 87986220, 69553683, 103936882, 103936882, 156132681, 169722927],[2971266, 2971266, 2971266, 2971266, 2971266, 3936119, 3936119, 3389485, 3630802, 3630802, 4302788, 4524036, 2504256, 2504256, 2504256, 2504256, 4524036, 4524036, 4524036, 4524036, 5774121, 3794498, 3794498, 2468819, 2242506]⟩,
⟨49416,102587327713,12296038749,0,61995776,0,61995776,[106045839, 106045839, 106045839, 106045839, 106045839, 100586638, 100586638, 100490985, 108644954, 108644954, 82493291, 87986220, 137542498, 137542498, 137542498, 137542498, 87986220, 87986220, 87986220, 87986220, 66401838, 103936882, 103936882, 155521353, 169722927],[3721171, 3721171, 3721171, 3721171, 3721171, 3936119, 3936119, 3940163, 3630802, 3630802, 4841587, 4524036, 2828294, 2828294, 2828294, 2828294, 4524036, 4524036, 4524036, 4524036, 6060201, 3794498, 3794498, 2479000, 2242506]⟩,
⟨48940,103763753595,12618973029,0,61995776,0,61995776,[82975087, 82975087, 82975087, 82975087, 82975087, 93677145, 93677145, 86461474, 93677145, 93677145, 73376641, 87986220, 122342150, 122342150, 122342150, 122342150, 87986220, 87986220, 87986220, 87986220, 63491586, 106185681, 103936882, 154956884, 169722927],[4812932, 4812932, 4812932, 4812932, 4812932, 4236605, 4236605, 4605584, 4236605, 4236605, 5466391, 4524036, 3203100, 3203100, 3203100, 3203100, 4524036, 4524036, 4524036, 4524036, 6348959, 3716309, 3794498, 2488400, 2242506]⟩,
⟨54848,102596801955,15159719431,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 101072077, 101072078, 98707940, 106945645, 106945645, 81334634, 87986220, 135610649, 135610649, 135610649, 135610649, 87986220, 87986220, 87986220, 87986220, 66031967, 103954992, 103936882, 155449613, 169722927],[3829294, 3829294, 3829294, 3829294, 3829294, 3915599, 3915599, 4015536, 3689885, 3689885, 4910496, 4524036, 2870717, 2870717, 2870717, 2870717, 4524036, 4524036, 4524036, 4524036, 6093773, 3793868, 3794498, 2480194, 2242506]⟩,
⟨50132,102587327713,12463458814,0,61995776,0,61995776,[87018010, 87018010, 87018010, 87018010, 87018010, 96340857, 96340857, 88920008, 96340857, 96340857, 74974245, 87986220, 125005862, 125005862, 125005862, 125005862, 87986220, 87986220, 87986220, 87986220, 64001579, 103936882, 104558419, 155055802, 170308553],[4572937, 4572937, 4572937, 4572937, 4572937, 4115597, 4115597, 4476873, 4115597, 4115597, 5341434, 4524036, 3128520, 3128520, 3128520, 3128520, 4524036, 4524036, 4524036, 4524036, 6296602, 3794498, 3772887, 2486752, 2232754]⟩,
⟨63174,106162348350,24070288081,0,61995776,0,61995776,[116335981, 116335981, 116335981, 116335981, 116335981, 115657237, 115657237, 106748504, 115657237, 115657237, 86559549, 104172548, 144322241, 144322241, 144322241, 144322241, 104172548, 104172548, 104172548, 104172548, 67699885, 109977436, 110892768, 155773121, 170902242],[3371263, 3371263, 3371263, 3371263, 3371263, 3390266, 3390266, 3696740, 3390266, 3390266, 4599751, 3786304, 2679414, 2679414, 2679414, 2679414, 3786304, 3786304, 3786304, 3786304, 5942383, 3584472, 3552647, 2474807, 2224907]⟩]
private theorem success : checkAll pk1_30_30_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_10_0 lg mn ≤ 105182218094764642 := by decide +kernel
theorem cert : Cert pk1_30_30_10_0 ![5000000000000,1490000000000,0,0] 105182218094764642 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_10_0 105182218094764642 ≤ 107616218317888054 := by decide +kernel
end pk1_30_30_10_0_v

namespace pk1_30_30_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258630296743,0,0,418418387],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,228069628],
![10538504121,16428580186,0,0],
![0,0,0,0],
![0,0,0,444571406],
![570362486472,57080618949,1119580817,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2620163221008,302178583878,65532630450,485703088],
![3490506966796,115713685630,0,1290457568],
![43732597226555,0,0,54335790],
![0,704999306020,41738004195,0],
![16790647291951,202880472625,23827912662,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448377216268,104620521987,31048332761,383302336]
  | some i => match i.val with
    | 1 => ![440467429085,113516232823,20562914039,406520032]
    | 3 => ![415725206354,113792990014,20562914039,433740624]
    | 4 => ![415725206354,113792990014,20562914039,433740624]
    | 5 => ![1071753428468,90827874825,20532907076,756301364]
    | 7 => ![1243326928768,90827874825,20532907076,756301364]
    | 9 => ![1001533947168,91325474017,20532907076,756301364]
    | 10 => ![1172988927988,91621179045,20638520079,751578560]
    | 12 => ![985286846608,91627223645,21890198689,700558640]
    | 13 => ![1373351405888,90827874825,20532907076,756301364]
    | 15 => ![1108680191928,90827874825,20532907076,756301364]
    | 16 => ![1004379076808,92250511193,20532907076,756301364]
    | 17 => ![1197915428568,91836754490,20532907076,756301364]
    | 18 => ![1232252703097,92585042899,23425811361,647166016]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,113515452820,20561838327,135946600,2863339,100334165,3946792,[67220893, 67220893, 67220893, 67220893, 67220893, 74737790, 74737790, 53275960, 75864421, 75864421, 62445033, 75623200, 136839670, 136839670, 136839670, 136839670, 75623200, 75623200, 75623200, 75623200, 60738826, 103705392, 102812166, 154422962, 169722927],[5985859, 5985859, 5985859, 5985859, 5985859, 5358039, 5358039, 7602072, 5279858, 5279858, 6456399, 5296544, 2843728, 2843728, 2843728, 2843728, 5296544, 5296544, 5296544, 5296544, 6644448, 3804283, 3842042, 2497291, 2242506]⟩,
⟨66736,113515452820,20561838327,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 72092659, 72092659, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 102812166, 154348225, 169722927],[6210345, 6210345, 6210345, 6210345, 6210345, 5568600, 5568600, 7884876, 5478916, 5478916, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3818959, 3842042, 2498535, 2242506]⟩,
⟨66736,113515452820,20561838327,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 72092659, 72092659, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 102812166, 154348225, 169722927],[6210345, 6210345, 6210345, 6210345, 6210345, 5568600, 5568600, 7884876, 5478916, 5478916, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3818959, 3842042, 2498535, 2242506]⟩,
⟨53888,90718752715,17245962911,0,61995776,0,61995776,[103053160, 103053160, 103053160, 103053160, 103053160, 98492310, 98492310, 81253106, 115703589, 115703589, 80625128, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66542346, 103936882, 102812166, 155548606, 169722927],[3831854, 3831854, 3831854, 3831854, 3831854, 4024651, 4024651, 4915345, 3388969, 3388969, 4952693, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6047448, 3794498, 3842042, 2478546, 2242506]⟩,
⟨49888,90718752715,15043415659,0,61995776,0,61995776,[106603833, 106603833, 106603833, 106603833, 106603833, 98492310, 98492310, 94134004, 134045855, 134045855, 88995386, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 69214332, 103936882, 102812166, 156066861, 169722927],[3701770, 3701770, 3701770, 3701770, 3701770, 4024651, 4024651, 4213530, 2905079, 2905079, 4473066, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5804923, 3794498, 3842042, 2469916, 2242506]⟩,
⟨53272,90993917661,17989601866,0,61995776,0,61995776,[96301306, 96301306, 96301306, 96301306, 96301306, 100406547, 100406547, 75981388, 108196717, 108196717, 77199463, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65448792, 104462874, 102812166, 155336501, 169722927],[4117269, 4117269, 4117269, 4117269, 4117269, 3943732, 3943732, 5271767, 3646386, 3646386, 5187510, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6148031, 3776209, 3842042, 2482078, 2242506]⟩,
⟨58946,91513619847,20637473723,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 103994052, 103994052, 88853386, 126526309, 126526309, 85563937, 78169359, 146831634, 146831634, 146831634, 146831634, 78169359, 78169359, 78169359, 78169359, 68118931, 105456311, 102905321, 155854398, 169810699],[3486773, 3486773, 3486773, 3486773, 3486773, 3792510, 3792510, 4480238, 3085950, 3085950, 4658964, 5120420, 2624309, 2624309, 2624309, 2624309, 5120420, 5120420, 5120420, 5120420, 5904348, 3741668, 3838104, 2473454, 2241044]⟩,
⟨51784,91519644574,15465433411,0,61995776,0,61995776,[94739065, 94739065, 94739065, 94739065, 94739065, 104022218, 104022218, 74761620, 106459780, 106459780, 76406834, 82768741, 155471013, 155471013, 155471013, 155471013, 82768741, 82768741, 82768741, 82768741, 65195766, 105467828, 104413138, 155287425, 170500255],[4183308, 4183308, 4183308, 4183308, 4183308, 3791530, 3791530, 5356142, 3706778, 3706778, 5242338, 4825205, 2479838, 2479838, 2479838, 2479838, 4825205, 4825205, 4825205, 4825205, 6174006, 3741268, 3777939, 2482895, 2229762]⟩,
⟨46746,90718752715,12973389881,0,61995776,0,61995776,[106603833, 106603833, 106603833, 106603833, 106603833, 98492310, 98492310, 103895605, 138733145, 138733145, 95338665, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 71239257, 103936882, 102812166, 156459613, 169722927],[3701770, 3701770, 3701770, 3701770, 3701770, 4024651, 4024651, 3796242, 2802148, 2802148, 4157962, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5636533, 3794498, 3842042, 2463375, 2242506]⟩,
⟨49416,90718752715,14852519126,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 98492310, 98492310, 84025403, 119651311, 119651311, 82426620, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67117425, 103936882, 102812166, 155660147, 169722927],[3701770, 3701770, 3701770, 3701770, 3701770, 4024651, 4024651, 4750466, 3278439, 3278439, 4845552, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5995250, 3794498, 3842042, 2476688, 2242506]⟩,
⟨48940,92236643094,15016739006,0,61995776,0,61995776,[96574877, 96574877, 96574877, 96574877, 96574877, 107374248, 107374248, 76194987, 108500879, 108500879, 77338263, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 65493100, 105806695, 102812166, 155345095, 169722927],[4105705, 4105705, 4105705, 4105705, 4105705, 3674983, 3674983, 5256992, 3635811, 3635811, 5177909, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6143482, 3729486, 3842042, 2481935, 2242506]⟩,
⟨54848,91822474499,17560005021,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 105437974, 105437974, 90724727, 129191079, 129191079, 86779971, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 68507118, 105806695, 102812166, 155929691, 169722927],[3403513, 3403513, 3403513, 3403513, 3403513, 3742306, 3742306, 4385722, 3011687, 3011687, 4586642, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5869114, 3729486, 3842042, 2472200, 2242506]⟩,
⟨50132,92479290094,14668106830,0,61995776,0,61995776,[118485792, 118485792, 118485792, 118485792, 118485792, 108508644, 108508644, 93302609, 132861957, 132861957, 88455129, 88292530, 165846779, 165846779, 165846779, 165846779, 88292530, 88292530, 88292530, 88292530, 69041869, 107302240, 106224002, 156033410, 171117670],[3311072, 3311072, 3311072, 3311072, 3311072, 3635541, 3635541, 4255521, 2931077, 2931077, 4500353, 4508565, 2307054, 2307054, 2307054, 2307054, 4508565, 4508565, 4508565, 4508565, 5820576, 3677487, 3714976, 2470473, 2222305]⟩,
⟨72374,104610772411,31047174324,0,61995776,0,61995776,[139266981, 139266981, 139266981, 139266981, 139266981, 149274338, 149274338, 109528162, 155966978, 155966978, 98998810, 115591104, 216942228, 216942228, 216942228, 216942228, 115591104, 115591104, 115591104, 115591104, 72407663, 114219232, 115173299, 156686236, 171657981],[2790425, 2790425, 2790425, 2790425, 2790425, 2583029, 2583029, 3600093, 2471579, 2471579, 4003240, 3392118, 1722717, 1722717, 1722717, 1722717, 3392118, 3392118, 3392118, 3392118, 5543524, 3436988, 3403816, 2459601, 2215779]⟩]
private theorem success : checkAll pk1_30_30_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_12_0 lg mn ≤ 111962456635588513 := by decide +kernel
theorem cert : Cert pk1_30_30_12_0 ![5000000000000,1490000000000,0,0] 111962456635588513 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_12_0 111962456635588513 ≤ 114504296728774025 := by decide +kernel
end pk1_30_30_12_0_v
end
end Band78A1.Early80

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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258692368015,0,0,418518808],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1104082055759,3899989485,0,22802862],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1669905700365,12375886660,13028992277,0],
![0,91215139823,0,446184553],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1069042239829,207156794653,0,1521310354],
![6702797411715,209133401149,81309911913,0],
![0,0,0,0],
![41627048231650,631604444623,20230135805,0],
![17341332898281,215215482810,24643170933,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448724879940,130518714575,26105930948,382227251]
  | some i => match i.val with
    | 1 => ![440573275634,121630128820,18742836577,406453582]
    | 3 => ![415824746646,121630128820,18742836577,432160014]
    | 4 => ![415824746646,121630128820,18742836577,432160014]
    | 5 => ![1106994342456,119757240996,18712821887,507953970]
    | 7 => ![1293861303666,119757240996,18712821887,487009148]
    | 9 => ![1127084573155,119796164122,18712821887,498756049]
    | 10 => ![1173270579696,119885645044,18712821887,487009148]
    | 12 => ![1010548542852,119757240996,20128460689,559090530]
    | 13 => ![1375863022456,119757240996,18712821887,487009148]
    | 15 => ![1108946409540,119757240996,18712821887,507060242]
    | 16 => ![1091210249223,119757240996,18712821887,515180536]
    | 17 => ![1198202731497,119781541387,18712821887,487009148]
    | 18 => ![1010548542852,119757240996,21749654130,559090530]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121600164590,18737263663,135946600,2862858,100334165,3946129,[67220893, 67220893, 67220893, 67220893, 67220893, 100095183, 100095183, 135353936, 100095183, 100095183, 169402842, 104761342, 192783669, 192783669, 192783669, 192783669, 104761342, 104761342, 104761342, 104761342, 70722064, 137165290, 133283254, 159667295, 175429710],[5984854, 5984854, 5984854, 5984854, 5984854, 3956230, 3956230, 2875871, 3956230, 3956230, 2247459, 3765199, 1960299, 1960299, 1960299, 1960299, 3765199, 3765199, 3765199, 3765199, 5676750, 2836101, 2921334, 2409554, 2169861]⟩,
⟨66736,121600164590,18737263663,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 133496387, 98721512, 98721512, 168195770, 104014871, 191409999, 191409999, 191409999, 191409999, 104014871, 104014871, 104014871, 104014871, 70336738, 137165290, 133283254, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 4014288, 4014288, 2916655, 4014288, 4014288, 2267556, 3791149, 1976887, 1976887, 1976887, 1976887, 3791149, 3791149, 3791149, 3791149, 5707418, 2836101, 2921334, 2410798, 2169861]⟩,
⟨66736,121600164590,18737263663,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 133496387, 98721512, 98721512, 168195770, 104014871, 191409999, 191409999, 191409999, 191409999, 104014871, 104014871, 104014871, 104014871, 70336739, 137165291, 133283254, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 4014288, 4014288, 2916655, 4014288, 4014288, 2267556, 3791149, 1976887, 1976887, 1976887, 1976887, 3791149, 3791149, 3791149, 3791149, 5707418, 2836101, 2921334, 2410798, 2169861]⟩,
⟨53888,119727726151,10810776181,0,0,0,0,[106416165, 106416165, 106416165, 106416165, 106416165, 122726252, 122726253, 136554239, 122726253, 122726252, 170456466, 114150348, 214417546, 170456466, 170456466, 214417546, 114150348, 114150348, 114150348, 114150348, 77070268, 137165290, 133283254, 160898585, 175429710],[3707672, 3707672, 3707672, 3707672, 3707672, 3191809, 3191809, 2849517, 3191809, 3191809, 2229916, 3438806, 1743215, 2229916, 2229916, 1743215, 3438806, 3438806, 3438806, 3438806, 5195574, 2836101, 2921334, 2389053, 2169861]⟩,
⟨49888,119727726151,8758675583,0,0,0,0,[124379841, 124379841, 124379841, 124379841, 124379841, 122726253, 122726253, 136554239, 122726253, 122726253, 198403381, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 79979728, 137165290, 133283254, 161462900, 175429710],[3145519, 3145519, 3145519, 3145519, 3145519, 3191809, 3191809, 2849517, 3191809, 3191809, 1892437, 3438806, 1743215, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 4994353, 2836101, 2921334, 2379658, 2169861]⟩,
⟨53272,119766639938,11923940638,0,0,0,0,[108347467, 108347467, 108347467, 108347467, 108347467, 123841372, 123841372, 136554239, 123841372, 123841372, 170456466, 114150348, 170456466, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 77383068, 137165290, 133283254, 160959255, 175429710],[3640533, 3640533, 3640533, 3640533, 3640533, 3160593, 3160593, 2849517, 3160593, 3160593, 2229916, 3438806, 2229916, 1743215, 1743215, 2229916, 3438806, 3438806, 3438806, 3438806, 5173941, 2836101, 2921334, 2388043, 2169861]⟩,
⟨58946,119856099389,14365038003,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 126404937, 126404937, 136554239, 126404937, 126404937, 192521746, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 78102169, 137165290, 133283254, 161098731, 175429710],[3486187, 3486187, 3486187, 3486187, 3486187, 3088829, 3088829, 2849517, 3088829, 3088829, 1963462, 3438806, 1743215, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 5124207, 2836101, 2921334, 2385721, 2169861]⟩,
⟨51784,119727726151,9171609506,0,0,0,0,[97144739, 97144739, 97144739, 97144739, 97144739, 117372997, 117372997, 146887212, 117372997, 117372997, 170456466, 114150348, 210061484, 210061484, 210061484, 210061484, 114150348, 114150348, 114150348, 114150348, 75568635, 137165290, 134952614, 160607330, 176269587],[4080930, 4080930, 4080930, 4080930, 4080930, 3341667, 3341667, 2622648, 3341667, 3341667, 2229916, 3438806, 1779080, 1779080, 1779080, 1779080, 3438806, 3438806, 3438806, 3438806, 5299428, 2836101, 2884682, 2393903, 2159719]⟩,
⟨46746,119727726151,6719338410,0,0,0,0,[132262741, 132262741, 132262741, 132262741, 132262741, 122726253, 122726253, 136554239, 122726253, 122726253, 170456466, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 81256470, 137165290, 133283254, 161710535, 175429710],[2943741, 2943741, 2943741, 2943741, 2943741, 3191809, 3191809, 2849517, 3191809, 3191809, 2229916, 3438806, 1743215, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 4914319, 2836101, 2921334, 2375534, 2169861]⟩,
⟨49416,119727726151,8604012346,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 122726253, 122726253, 136554239, 122726253, 122726253, 189384429, 114150348, 214417546, 214417546, 170456466, 214417546, 114150348, 114150348, 114150348, 114150348, 77100663, 137165290, 133283254, 160904480, 175429710],[3701148, 3701148, 3701148, 3701148, 3701148, 3191809, 3191809, 2849517, 3191809, 3191809, 2001348, 3438806, 1743215, 1743215, 2229916, 1743215, 3438806, 3438806, 3438806, 3438806, 5193472, 2836101, 2921334, 2388955, 2169861]⟩,
⟨48940,119727726151,9298290865,0,0,0,0,[104898824, 104898824, 104898824, 104898824, 104898824, 121850151, 121850151, 136554239, 121850151, 121850151, 188519365, 114150348, 214417546, 214417546, 170456466, 170456466, 114150348, 114150348, 114150348, 114150348, 76824514, 137165290, 133283254, 160850919, 175429710],[3760420, 3760420, 3760420, 3760420, 3760420, 3216335, 3216335, 2849517, 3216335, 3216335, 2011794, 3438806, 1743215, 1743215, 2229916, 2229916, 3438806, 3438806, 3438806, 3438806, 5212571, 2836101, 2921334, 2389847, 2169861]⟩,
⟨54848,119752020711,11337910177,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 136554239, 123422442, 123422442, 170456466, 114150349, 214417546, 170456466, 170456466, 170456466, 114150349, 114150349, 114150349, 114150349, 78490356, 137165290, 133283254, 161174023, 175429710],[3402941, 3402941, 3402941, 3402941, 3402941, 3172320, 3172320, 2849517, 3172320, 3172320, 2229916, 3438805, 1743215, 2229916, 2229916, 2229916, 3438805, 3438805, 3438805, 3438805, 5097360, 2836101, 2921334, 2384467, 2169861]⟩,
⟨50132,119727726151,8724993758,0,0,0,0,[97144739, 97144739, 97144739, 97144739, 97144739, 117372997, 117372997, 158717900, 117372997, 117372997, 184585201, 114150348, 210061484, 210061484, 170456466, 210061484, 114150348, 114150348, 114150348, 114150348, 75568635, 137165290, 136863940, 160607330, 176269587],[4080930, 4080930, 4080930, 4080930, 4080930, 3341667, 3341667, 2425361, 3341667, 3341667, 2059302, 3438806, 1779080, 1779080, 2229916, 1779080, 3438806, 3438806, 3438806, 3438806, 5299428, 2836101, 2842717, 2393903, 2159719]⟩,
⟨72374,130486617596,26098508590,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 141694079, 141694079, 190263359, 141694079, 141694079, 205956619, 127366765, 234382566, 234382566, 170456466, 234382566, 127366765, 127366765, 127366765, 127366765, 82390901, 146095083, 141960317, 161930568, 177364765],[2789957, 2789957, 2789957, 2789957, 2789957, 2736668, 2736668, 1990734, 2736668, 2736668, 1812877, 3061904, 1578834, 1578834, 2229916, 1578834, 3061904, 3061904, 3061904, 3061904, 4846862, 2640040, 2730822, 2371871, 2146493]⟩]
private theorem success : checkAll pk1_18_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_18_2_0_0 lg mn ≤ 125228266445878372 := by decide +kernel
theorem cert : Cert pk1_18_2_0_0 ![5000000000000,1490000000000,0,0] 125228266445878372 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_18_2_0_0 125228266445878372 ≤ 127770097776431371 := by decide +kernel
end pk1_18_2_0_0_v

namespace pk1_18_2_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54884163482,0,0,520851954],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1426237646216,3184919878,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1694685831206,103724133612,13624712968,0],
![0,0,0,426804553],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![925914723063,416290195801,0,1437949733],
![6702797411715,0,81309911913,0],
![41627048231650,0,0,83360623],
![0,846819927431,19937541661,0],
![17341332898281,0,24935765078,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942548124369,121033022740,21216627934,461792060]
  | some i => match i.val with
    | 1 => ![440573275635,124269774199,18147115886,406453582]
    | 3 => ![415824746647,124269774199,18147115886,431497043]
    | 4 => ![415824746647,124269774199,18147115886,431497043]
    | 5 => ![757225826935,120339203472,18117101195,581807978]
    | 7 => ![990923192065,120339203472,18117101195,529192008]
    | 9 => ![742206996981,120389715856,18117101195,594632611]
    | 10 => ![828843012436,120460251352,18117101195,529230380]
    | 12 => ![663612795953,120339203472,18594192625,667959727]
    | 13 => ![1054498987055,120339203472,18117101195,529192008]
    | 15 => ![853506278999,120339203472,18117101195,529192008]
    | 16 => ![663612372037,120339203472,18117101195,667959727]
    | 17 => ![835422091116,120356147696,18117101195,529192008]
    | 18 => ![663612795953,120339203472,18551134939,667959727]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124239176606,18141685911,135946600,2862858,100334165,3946129,[61152837, 61152837, 61152837, 61152837, 61152837, 106664081, 106664081, 132206956, 106664081, 106664081, 176383678, 109078400, 200727994, 200727994, 200727994, 200727994, 109078400, 109078400, 109078400, 109078400, 70722064, 137165290, 133283254, 159667295, 175429710],[6595610, 6595610, 6595610, 6595610, 6595610, 3699054, 3699054, 2944965, 3699054, 3699054, 2158341, 3615124, 1864366, 1864366, 1864366, 1864366, 3615124, 3615124, 3615124, 3615124, 5676750, 2836101, 2921334, 2409554, 2169861]⟩,
⟨66736,124239176606,18141685911,128310011,3035499,94698049,4184339,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 175176606, 108331928, 199354323, 170456466, 199354323, 199354323, 108331928, 108331928, 108331928, 108331928, 70336738, 137165290, 133283254, 159592557, 175429710],[6951416, 6951416, 6951416, 6951416, 6951416, 3746807, 3746807, 2944965, 3746807, 3746807, 2172917, 3641074, 1880954, 2229916, 1880954, 1880954, 3641074, 3641074, 3641074, 3641074, 5707418, 2836101, 2921334, 2410798, 2169861]⟩,
⟨66736,124239176606,18141685911,128310011,3035499,94698049,4184339,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 175176606, 108331928, 199354323, 199354323, 199354323, 199354323, 108331928, 108331928, 108331928, 108331928, 70336738, 137165291, 133283254, 159592557, 175429710],[6951416, 6951416, 6951416, 6951416, 6951416, 3746807, 3746807, 2944965, 3746807, 3746807, 2172917, 3641074, 1880954, 1880954, 1880954, 1880954, 3641074, 3641074, 3641074, 3641074, 5707418, 2836101, 2921334, 2410798, 2169861]⟩,
⟨53888,120309548990,10681707891,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 118912827, 118912828, 132206956, 118912828, 118912828, 170456466, 114150348, 214417546, 170456466, 170456466, 214417546, 114150348, 114150348, 114150348, 114150348, 74797713, 137165290, 133283254, 160457803, 175429710],[4246750, 4246750, 4246750, 4246750, 4246750, 3298561, 3298561, 2944965, 3298561, 3298561, 2229916, 3438806, 1743215, 2229916, 2229916, 1743215, 3438806, 3438806, 3438806, 3438806, 5352746, 2836101, 2921334, 2396392, 2169861]⟩,
⟨49888,120309548990,8632624748,0,0,0,0,[122306794, 122306794, 122306794, 122306794, 122306794, 118912827, 118912827, 132206956, 118912827, 118912827, 200549306, 114150348, 214417546, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 78436309, 137165290, 133283254, 161163540, 175429710],[3203551, 3203551, 3203551, 3203551, 3203551, 3298561, 3298561, 2944965, 3298561, 3298561, 1866524, 3438806, 1743215, 1743215, 1743215, 2229916, 3438806, 3438806, 3438806, 3438806, 5101098, 2836101, 2921334, 2384642, 2169861]⟩,
⟨53272,120360049253,11798842295,0,0,0,0,[91608441, 91608441, 91608441, 91608441, 91608441, 120359971, 120359971, 132206956, 120359971, 120359971, 188418529, 114150348, 214417546, 214417546, 170456466, 170456466, 114150348, 114150348, 114150348, 114150348, 74563876, 137165290, 133283254, 160412448, 175429710],[4340359, 4340359, 4340359, 4340359, 4340359, 3258050, 3258050, 2944965, 3258050, 3258050, 2013011, 3438806, 1743215, 1743215, 2229916, 2229916, 3438806, 3438806, 3438806, 3438806, 5370981, 2836101, 2921334, 2397147, 2169861]⟩,
⟨58946,120430567825,14237903172,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 122380763, 122380763, 132206956, 122380763, 122380763, 192644069, 114150348, 214417546, 170456466, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 75912769, 137165290, 133283254, 160674078, 175429710],[3862973, 3862973, 3862973, 3862973, 3862973, 3201481, 3201481, 2944965, 3201481, 3201481, 1961985, 3438806, 1743215, 2229916, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 5275628, 2836101, 2921334, 2392791, 2169861]⟩,
⟨51784,120309548990,9041792436,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 135690864, 115997570, 115997570, 184585201, 114150348, 210061484, 170456466, 210061484, 210061484, 114150348, 114150348, 114150348, 114150348, 73340186, 137165290, 133846102, 160175102, 175911854],[4875592, 4875592, 4875592, 4875592, 4875592, 3380170, 3380170, 2868473, 3380170, 3380170, 2059302, 3438806, 1779080, 2229916, 1779080, 1779080, 3438806, 3438806, 3438806, 3438806, 5468374, 2836101, 2908977, 2401099, 2164038]⟩,
⟨46746,120309548990,6593903086,0,0,0,0,[130153744, 130153744, 130153744, 130153744, 130153744, 118912827, 118912827, 132206956, 118912827, 118912827, 203650111, 114150348, 214417546, 170456466, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 79426159, 137165290, 133283254, 161355531, 175429710],[2990045, 2990045, 2990045, 2990045, 2990045, 3298561, 3298561, 2944965, 3298561, 3298561, 1831868, 3438806, 1743215, 2229916, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 5032639, 2836101, 2921334, 2381445, 2169861]⟩,
⟨49416,120309548990,8478688230,0,0,0,0,[105345816, 105345816, 105345816, 105345816, 105345816, 118912827, 118912827, 132206956, 118912827, 118912827, 193846997, 114150348, 214417546, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 76296772, 137165290, 133283254, 160748558, 175429710],[3744881, 3744881, 3744881, 3744881, 3744881, 3298561, 3298561, 2944965, 3298561, 3298561, 1947459, 3438806, 1743215, 1743215, 1743215, 2229916, 3438806, 3438806, 3438806, 3438806, 5249070, 2836101, 2921334, 2391551, 2169861]⟩,
⟨48940,120309548990,9177265304,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 132206956, 115997570, 115997570, 184585201, 114150348, 210061484, 210061484, 170456466, 210061484, 114150348, 114150348, 114150348, 114150348, 73340186, 137165290, 133283254, 160175102, 175429710],[4875592, 4875592, 4875592, 4875592, 4875592, 3380170, 3380170, 2944965, 3380170, 3380170, 2059302, 3438806, 1779080, 1779080, 2229916, 1779080, 3438806, 3438806, 3438806, 3438806, 5468374, 2836101, 2921334, 2401099, 2169861]⟩,
⟨54848,120326489148,11209931116,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 119398267, 119398268, 132206956, 119398268, 119398268, 192964961, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 76015205, 137165290, 133283254, 160693946, 175429710],[3828651, 3828651, 3828651, 3828651, 3828651, 3284972, 3284972, 2944965, 3284972, 3284972, 1958110, 3438806, 1743215, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 5268543, 2836101, 2921334, 2392460, 2169861]⟩,
⟨50132,120309548990,8598093304,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 135374322, 115997570, 115997570, 184585201, 114150348, 170456466, 170456466, 210061484, 210061484, 114150348, 114150348, 114150348, 114150348, 73340186, 137165290, 133794963, 160175102, 175911854],[4875592, 4875592, 4875592, 4875592, 4875592, 3380170, 3380170, 2875423, 3380170, 3380170, 2059302, 3438806, 2229916, 2229916, 1779080, 1779080, 3438806, 3438806, 3438806, 3438806, 5468374, 2836101, 2910099, 2401099, 2164038]⟩,
⟨63174,121003201781,21210429328,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 131479951, 131479951, 154614204, 131479951, 131479951, 170456466, 122563691, 225543865, 225543865, 225543865, 225543865, 122563691, 122563691, 122563691, 122563691, 77683123, 137741017, 136903293, 161017453, 176609025],[3370697, 3370697, 3370697, 3370697, 3370697, 2960927, 2960927, 2493687, 2960927, 2960927, 2229916, 3196360, 1651607, 1651607, 1651607, 1651607, 3196360, 3196360, 3196360, 3196360, 5153189, 2823461, 2841853, 2387074, 2155620]⟩]
private theorem success : checkAll pk1_18_2_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_18_2_2_0 lg mn ≤ 117288839495883844 := by decide +kernel
theorem cert : Cert pk1_18_2_2_0 ![5000000000000,1490000000000,0,0] 117288839495883844 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_18_2_2_0 117288839495883844 ≤ 119722830956374743 := by decide +kernel
end pk1_18_2_2_0_v

namespace pk1_22_18_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258692368015,0,0,418518808],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,45535466],
![543941864455,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2044447585478,115507044105,13538555235,467017724],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1254640546020,192367121935,79044146312,452654714],
![4975917666356,187788664258,0,964996308],
![41617322543063,0,0,140344923],
![0,679161280927,19197210853,0],
![16794677047302,203206521916,23823650916,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448724826799,127924274932,26602108541,382227301]
  | some i => match i.val with
    | 1 => ![440573141267,128403773400,17214146299,406453582]
    | 3 => ![415824980403,128403773400,17214146299,432160014]
    | 4 => ![415824980403,128403773400,17214146299,432160014]
    | 5 => ![1118849662836,112359020177,17184132136,502526098]
    | 7 => ![1263413889886,112327747055,17184132136,478863564]
    | 9 => ![1135346368176,112386871893,17184132136,494973531]
    | 10 => ![1173270445330,112541526133,17184132136,478863564]
    | 12 => ![1074635922885,112327747055,18177696592,523417583]
    | 13 => ![1377690777878,112327747055,17184132136,478863564]
    | 15 => ![1108946275174,112327747055,17184132136,507060242]
    | 16 => ![1163740582972,112460935846,17184132136,481973632]
    | 17 => ![1198202928270,112376408492,17184132136,478863564]
    | 18 => ![1074635922885,112327747055,18084398548,523417583]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128372183885,17208940183,135946600,2862858,100334165,3946129,[67220893, 67220893, 67220893, 67220893, 67220893, 84037095, 84037095, 93311459, 84037095, 84037095, 160350555, 99163268, 207533203, 207533203, 207533203, 207533203, 99163268, 99163268, 99163268, 99163268, 70722064, 133179727, 129410489, 154422962, 169722927],[5984854, 5984854, 5984854, 5984854, 5984854, 4748973, 4748973, 4254360, 4748973, 4748973, 2398178, 3995617, 1799897, 1799897, 1799897, 1799897, 3995617, 3995617, 3995617, 3995617, 5676750, 2923607, 3006364, 2496871, 2242129]⟩,
⟨66736,128372183885,17208940183,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 159143484, 98416796, 207533203, 207533203, 207533203, 207533203, 98416796, 98416796, 98416796, 98416796, 70336738, 133179726, 129410489, 154348225, 169722927],[6209301, 6209301, 6209301, 6209301, 6209301, 4848451, 4848451, 4348163, 4848451, 4848451, 2418275, 4027166, 1799897, 1799897, 1799897, 1799897, 4027166, 4027166, 4027166, 4027166, 5707418, 2923607, 3006364, 2498116, 2242129]⟩,
⟨66736,128372183885,17208940183,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 159143484, 98416796, 207533203, 207533203, 207533203, 207533203, 98416796, 98416796, 98416796, 98416796, 70336738, 133179726, 129410489, 154348225, 169722927],[6209301, 6209301, 6209301, 6209301, 6209301, 4848451, 4848451, 4348163, 4848451, 4848451, 2418275, 4027166, 1799897, 1799897, 1799897, 1799897, 4027166, 4027166, 4027166, 4027166, 5707418, 2923607, 3006364, 2498116, 2242129]⟩,
⟨53888,112331280479,12451561890,0,0,0,0,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 124804219, 112399742, 112399742, 180815164, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 77254855, 133179726, 129410489, 155690054, 169722927],[3668053, 3668053, 3668053, 3668053, 3668053, 3499663, 3499663, 3133639, 3499663, 3499663, 2104827, 3566215, 1799897, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 5182808, 2923607, 3006364, 2475774, 2242129]⟩,
⟨49888,112300014861,10367875402,0,0,0,0,[121452922, 121452922, 121452922, 121452922, 121452922, 111147637, 111147637, 125398593, 111147637, 111147637, 170456466, 110485302, 207533203, 207533203, 202924354, 207533203, 110485302, 110485302, 110485302, 110485302, 79505673, 133179726, 129410489, 156126620, 169722927],[3227455, 3227455, 3227455, 3227455, 3227455, 3543190, 3543190, 3117001, 3543190, 3543190, 2229916, 3566215, 1799897, 1799897, 1837843, 1799897, 3566215, 3566215, 3566215, 3566215, 5027139, 2923607, 3006364, 2468506, 2242129]⟩,
⟨53272,112359125512,13485540288,0,0,0,0,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 125398593, 113514862, 113514862, 181619761, 110485302, 202924354, 202924354, 202924354, 207533203, 110485302, 110485302, 110485302, 110485302, 77511702, 133179726, 129410489, 155739872, 169722927],[3612924, 3612924, 3612924, 3612924, 3612924, 3460897, 3460897, 3117001, 3460897, 3460897, 2095111, 3566215, 1837843, 1837843, 1837843, 1799897, 3566215, 3566215, 3566215, 3566215, 5165044, 2923607, 3006364, 2474945, 2242129]⟩,
⟨58946,112513742644,15989965019,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 125398593, 116078427, 116078427, 183469460, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 78102169, 133179726, 129410489, 155854398, 169722927],[3486187, 3486187, 3486187, 3486187, 3486187, 3377906, 3377906, 3117001, 3377906, 3377906, 2072775, 3566215, 1799897, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 5124207, 2923607, 3006364, 2473038, 2242129]⟩,
⟨51784,112300014861,10828890124,0,0,0,0,[103305523, 103305523, 103305523, 103305523, 103305523, 109411007, 109411007, 121485645, 109411007, 109411007, 178658690, 110485302, 214247110, 214247110, 214247110, 214247110, 110485302, 110485302, 110485302, 110485302, 76566457, 133179726, 130582256, 155556534, 170722983],[3820545, 3820545, 3820545, 3820545, 3820545, 3603561, 3603561, 3226538, 3603561, 3603561, 2130868, 3566215, 1744618, 1744618, 1744618, 1744618, 3566215, 3566215, 3566215, 3566215, 5230418, 2923607, 2980637, 2477998, 2226698]⟩,
⟨46746,112300014861,8320680451,0,0,0,0,[125398593, 125398593, 125398593, 125398593, 125398593, 111147637, 111147637, 125398593, 111147637, 111147637, 170456466, 110485302, 207533203, 207533203, 202924354, 207533203, 110485302, 110485302, 110485302, 110485302, 81284928, 133179726, 129410489, 156471722, 169722927],[3117001, 3117001, 3117001, 3117001, 3117001, 3543190, 3543190, 3117001, 3543190, 3543190, 2229916, 3566215, 1799897, 1799897, 1837843, 1799897, 3566215, 3566215, 3566215, 3566215, 4912627, 2923607, 3006364, 2462760, 2242129]⟩,
⟨49416,112300014861,10203934676,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 111147637, 111147637, 124060902, 111147637, 111147637, 180332142, 110485302, 202924354, 202924354, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 77100663, 133179726, 129410489, 155660147, 169722927],[3701148, 3701148, 3701148, 3701148, 3701148, 3543190, 3543190, 3154448, 3543190, 3543190, 2110660, 3566215, 1837843, 1837843, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 5193472, 2923607, 3006364, 2476272, 2242129]⟩,
⟨48940,112433171694,10815638555,0,0,0,0,[111871235, 111871235, 111871235, 111871235, 111871235, 115434225, 115434225, 125398593, 115434225, 115434225, 183004646, 110485302, 207533203, 202924354, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 77953790, 133179726, 129410489, 155825619, 169722927],[3518035, 3518035, 3518035, 3518035, 3518035, 3395940, 3395940, 3117001, 3395940, 3395940, 2078388, 3566215, 1799897, 1837843, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 5134469, 2923607, 3006364, 2473517, 2242129]⟩,
⟨54848,112348664622,12987216736,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095932, 125398593, 113095932, 113095932, 184685493, 110485303, 207533203, 207533203, 207533203, 202924354, 110485303, 110485303, 110485303, 110485303, 78490356, 133179726, 129410489, 155929691, 169722927],[3402941, 3402941, 3402941, 3402941, 3402941, 3475461, 3475461, 3117001, 3475461, 3475461, 2058091, 3566215, 1799897, 1799897, 1799897, 1837843, 3566215, 3566215, 3566215, 3566215, 5097360, 2923607, 3006364, 2471785, 2242129]⟩,
⟨50132,112300014861,10345040060,0,0,0,0,[103305523, 103305523, 103305523, 103305523, 103305523, 109411007, 109411007, 121485645, 109411007, 109411007, 178658690, 110485302, 202924354, 213614629, 213614629, 213614629, 110485302, 110485302, 110485302, 110485302, 76566457, 133179726, 130471870, 155556534, 170722983],[3820545, 3820545, 3820545, 3820545, 3820545, 3603561, 3603561, 3226538, 3603561, 3603561, 2130868, 3566215, 1837843, 1749826, 1749826, 1749826, 3566215, 3566215, 3566215, 3566215, 5230418, 2923607, 2983061, 2477998, 2226698]⟩,
⟨72374,127892800469,26594567129,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 134698307, 134698307, 149563661, 134698307, 134698307, 196904332, 121768690, 250671240, 250671240, 202924354, 250671240, 121768690, 121768690, 121768690, 121768690, 82390901, 144040752, 140474795, 156686236, 171657981],[2789957, 2789957, 2789957, 2789957, 2789957, 2890266, 2890266, 2577778, 2890266, 2890266, 1910539, 3218615, 1444722, 1444722, 1837843, 1444722, 3218615, 3218615, 3218615, 3218615, 4846862, 2685145, 2763438, 2459188, 2215407]⟩]
private theorem success : checkAll pk1_22_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_22_18_0_0 lg mn ≤ 121118221726853982 := by decide +kernel
theorem cert : Cert pk1_22_18_0_0 ![5000000000000,1490000000000,0,0] 121118221726853982 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_22_18_0_0 121118221726853982 ≤ 123660053057406981 := by decide +kernel
end pk1_22_18_0_0_v

namespace pk1_22_22_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258692368015,0,0,418518808],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![10541033362,16474731380,0,556026430],
![0,0,0,0],
![0,0,0,0],
![2392644327688,25141043955,4695946354,0],
![0,99309746335,1605666269,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1439844634903,184141888288,82917860420,1303173944],
![4975917666356,191948839340,0,0],
![41617322543063,0,0,104794525],
![0,679713869889,19187202059,0],
![16794677047302,202653932953,23833659709,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448724826799,106770589474,30647677587,382227290]
  | some i => match i.val with
    | 1 => ![440573141267,113501268385,20577374803,406453582]
    | 3 => ![415824980403,113735724232,20577374803,432160014]
    | 4 => ![415824980403,113735724722,20577374803,432160014]
    | 5 => ![1072010649290,90974328057,20547360640,585417799]
    | 7 => ![1243853813454,90974328057,20547360640,585417799]
    | 9 => ![1001774315315,90974328057,20547360640,585417799]
    | 10 => ![1173270445330,91536363306,20643473324,583891881]
    | 12 => ![985960476833,91524131681,21890164413,572776826]
    | 13 => ![1373669751483,90974328057,20547360640,585417799]
    | 15 => ![1108946275174,90974328057,20547360640,585417799]
    | 16 => ![1004168453570,92249225108,20547360640,585417799]
    | 17 => ![1198202928270,91845292084,20547360640,585417799]
    | 18 => ![1198090575841,93849649546,23816879066,513642429]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,113473254613,20571361706,135946600,2862858,100334165,3946129,[67220893, 67220893, 67220893, 67220893, 67220893, 74737790, 74737790, 53275960, 75864421, 75864421, 151317496, 93577084, 181365739, 181365739, 181365739, 181365739, 93577084, 93577084, 93577084, 93577084, 70722064, 133179726, 129410489, 154422962, 169722927],[5984854, 5984854, 5984854, 5984854, 5984854, 5357139, 5357139, 7600796, 5278972, 5278972, 2548577, 4240946, 2098179, 2098179, 2098179, 2098179, 4240946, 4240946, 4240946, 4240946, 5676750, 2923607, 3006364, 2496871, 2242129]⟩,
⟨66736,113473254613,20571361706,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 72092659, 72092659, 51418411, 73219290, 73219290, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 133179726, 129410489, 154348225, 169722927],[6209301, 6209301, 6209301, 6209301, 6209301, 5567664, 5567664, 7883552, 5477996, 5477996, 2568674, 4278642, 2098179, 2098179, 2098179, 2098179, 4278642, 4278642, 4278642, 4278642, 5707418, 2923607, 3006364, 2498116, 2242129]⟩,
⟨66736,113473254613,20571361706,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 72092659, 72092659, 51418412, 73219290, 73219290, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 133179726, 129410489, 154348225, 169722927],[6209301, 6209301, 6209301, 6209301, 6209301, 5567664, 5567664, 7883552, 5477996, 5477996, 2568674, 4278642, 2098179, 2098179, 2098179, 2098179, 4278642, 4278642, 4278642, 4278642, 5707418, 2923607, 3006364, 2498116, 2242129]⟩,
⟨53888,90951719454,17194282887,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 100112987, 100112987, 81253106, 115703589, 115703589, 169497590, 96554423, 181365739, 181365739, 181365739, 181365739, 96554423, 96554423, 96554423, 96554423, 76525584, 133179726, 129410489, 155548606, 169722927],[3831211, 3831211, 3831211, 3831211, 3831211, 3955477, 3955477, 4914519, 3388400, 3388400, 2245881, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 5233245, 2923607, 3006364, 2478130, 2242129]⟩,
⟨49888,90951719454,14992943849,0,0,0,0,[108416157, 108416157, 108416157, 108416157, 108416157, 100112987, 100112987, 94151142, 134070260, 134070260, 177878985, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 79201125, 133179726, 129410489, 156067551, 169722927],[3638145, 3638145, 3638145, 3638145, 3638145, 3955477, 3955477, 4211957, 2904055, 2904055, 2140284, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 5048202, 2923607, 3006364, 2469489, 2242129]⟩,
⟨53272,90951719454,17998497793,0,0,0,0,[96301306, 96301306, 96301306, 96301306, 96301306, 100112987, 100112987, 75981388, 108196717, 108196717, 166071925, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 75432030, 133179726, 129410489, 155336501, 169722927],[4116578, 4116578, 4116578, 4116578, 4116578, 3955477, 3955477, 5270882, 3645774, 3645774, 2302918, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 5308876, 2923607, 3006364, 2481661, 2242129]⟩,
⟨58946,91513619847,20637473723,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 103994052, 103994052, 88853386, 126526309, 126526309, 174436400, 96804322, 181835146, 181835146, 181835146, 181835146, 96804322, 96804322, 96804322, 96804322, 78102169, 133264037, 129492414, 155854398, 169800118],[3486187, 3486187, 3486187, 3486187, 3486187, 3791873, 3791873, 4479485, 3085432, 3085432, 2181856, 4095318, 2092510, 2092510, 2092510, 2092510, 4095318, 4095318, 4095318, 4095318, 5124207, 2921756, 3004565, 2473038, 2240844]⟩,
⟨51784,91501391156,15469506137,0,0,0,0,[94781093, 94781093, 94781093, 94781093, 94781093, 103936882, 103936882, 74794435, 106506508, 106506508, 165300620, 101384689, 190438808, 190438808, 190438808, 190438808, 101384689, 101384689, 101384689, 101384689, 75185811, 133562596, 130993996, 155288745, 170501348],[4180829, 4180829, 4180829, 4180829, 4180829, 3793860, 3793860, 5352973, 3704531, 3704531, 2315760, 3901729, 1988615, 1988615, 1988615, 1988615, 3901729, 3901729, 3901729, 3901729, 5325905, 2915201, 2971597, 2482456, 2229374]⟩,
⟨46746,90951719454,12923164526,0,0,0,0,[108416157, 108416157, 108416157, 108416157, 108416157, 100112987, 100112987, 103894750, 138797492, 138797492, 184210572, 96554423, 181365739, 181365739, 181365739, 181365739, 96554423, 96554423, 96554423, 96554423, 81222318, 133179726, 129410489, 156459579, 169722927],[3638145, 3638145, 3638145, 3638145, 3638145, 3955477, 3955477, 3795641, 2800265, 2800265, 2063826, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 4916350, 2923607, 3006364, 2462962, 2242129]⟩,
⟨49416,90951719454,14802338300,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 100112987, 100112987, 84025403, 119651311, 119651311, 171299083, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 77100663, 133179726, 129410489, 155660147, 169722927],[3701148, 3701148, 3701148, 3701148, 3701148, 3955477, 3955477, 4749668, 3277888, 3277888, 2219741, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 5193472, 2923607, 3006364, 2476272, 2242129]⟩,
⟨48940,92226310603,15018888278,0,0,0,0,[96531430, 96531430, 96531430, 96531430, 96531430, 107325943, 107325943, 76161064, 108452574, 108452574, 166188682, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 75469302, 133179726, 129410489, 155343731, 169722927],[4106851, 4106851, 4106851, 4106851, 4106851, 3676045, 3676045, 5258455, 3636879, 3636879, 2300974, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 5306298, 2923607, 3006364, 2481541, 2242129]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 105437974, 105437974, 90724727, 129191079, 129191079, 175652434, 96554423, 181365739, 181365739, 181365739, 181365739, 96554423, 96554423, 96554423, 96554423, 78490356, 133179726, 129410489, 155929691, 169722927],[3402941, 3402941, 3402941, 3402941, 3402941, 3741677, 3741677, 4384986, 3011181, 3011181, 2167171, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 5097360, 2923607, 3006364, 2471785, 2242129]⟩,
⟨50132,93826351031,14374301511,0,0,0,0,[115173299, 115173299, 115173299, 115173299, 115173299, 114806271, 114806271, 90716277, 129179048, 129179048, 175646944, 108313655, 203454027, 203454027, 203454027, 203454027, 108313655, 108313655, 108313655, 108313655, 78488604, 135182027, 133265520, 155929351, 171031546],[3403244, 3403244, 3403244, 3403244, 3403244, 3416003, 3416003, 4385412, 3011446, 3011446, 2167237, 3641709, 1833482, 1833482, 1833482, 1833482, 3641709, 3641709, 3641709, 3641709, 5097481, 2879645, 2921724, 2471790, 2222972]⟩,
⟨72374,106744190678,30639165472,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 154840347, 154840347, 109528162, 155966978, 155966978, 187871273, 116182506, 202924354, 249370525, 249370525, 249370525, 116182506, 116182506, 116182506, 116182506, 82390901, 144040752, 141279249, 156686236, 171657981],[2789957, 2789957, 2789957, 2789957, 2789957, 2489922, 2489922, 3599488, 2471164, 2471164, 2019620, 3374993, 1837843, 1455432, 1455432, 1455432, 3374993, 3374993, 3374993, 3374993, 4846862, 2685145, 2745776, 2459188, 2215407]⟩]
private theorem success : checkAll pk1_22_22_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_22_22_4_0 lg mn ≤ 117999879643347750 := by decide +kernel
theorem cert : Cert pk1_22_22_4_0 ![5000000000000,1490000000000,0,0] 117999879643347750 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_22_22_4_0 117999879643347750 ≤ 120541710973900749 := by decide +kernel
end pk1_22_22_4_0_v

namespace pk1_26_10_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258692368015,0,0,418518808],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,22802862],
![1104082055759,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![207262760740,5842355097,9965341474,478192543],
![0,58444562301,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2151093324621,439002287402,70652384638,1770510347],
![5634206682069,0,0,0],
![43076230816130,0,0,0],
![0,863387644523,34331941931,0],
![17341332898281,0,25142700672,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448724879940,130413883184,26125979588,382227243]
  | some i => match i.val with
    | 1 => ![440573275634,125530118305,17862678792,406453582]
    | 3 => ![415824746646,125530118305,17862678792,432160014]
    | 4 => ![415824746646,125530118305,17862678792,432160014]
    | 5 => ![1106994342456,123681530872,18333323731,579191381]
    | 7 => ![1284764571714,123681530872,18333323731,579191381]
    | 9 => ![1127084573155,123696153607,18333323731,579191381]
    | 10 => ![1173270579696,123785634528,18712822389,568571025]
    | 12 => ![1008681694916,123681530872,20151034019,579188852]
    | 13 => ![1376317014648,123681530872,18333323731,579191381]
    | 15 => ![1108946409540,123681530872,18333323731,579191381]
    | 16 => ![1109215957056,124113628637,18333323731,579191381]
    | 17 => ![1198202731497,123681530872,18333323731,579191381]
    | 18 => ![976057466980,123698942681,20136411839,579269444]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125499218302,17857317065,135946600,2862858,100334165,3946129,[67220893, 67220893, 67220893, 67220893, 67220893, 100095183, 100095183, 130131271, 100095183, 100095183, 98064565, 89785933, 111599348, 111599348, 111599348, 111599348, 89785933, 89785933, 89785933, 89785933, 64796372, 119449474, 116068829, 159667295, 175429710],[5984854, 5984854, 5984854, 5984854, 5984854, 3956230, 3956230, 2990539, 3956230, 3956230, 4042054, 4432393, 3527487, 3527487, 3527487, 3527487, 4432393, 4432393, 4432393, 4432393, 6213965, 3283538, 3378175, 2409554, 2169861]⟩,
⟨66736,125499218302,17857317065,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 130131271, 98721512, 98721512, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 119449474, 116068829, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 4014288, 4014288, 2990539, 4014288, 4014288, 4093070, 4488203, 3575240, 3575240, 3575240, 3575240, 4488203, 4488203, 4488203, 4488203, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨66736,125499218302,17857317065,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 130131271, 98721512, 98721512, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 119449475, 116068829, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 4014288, 4014288, 2990539, 4014288, 4014288, 4093070, 4488203, 3575240, 3575240, 3575240, 3575240, 4488203, 4488203, 4488203, 4488203, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨53888,123651074423,9940442772,0,0,0,0,[106416165, 106416165, 106416165, 106416165, 106416165, 122726252, 122726252, 133784840, 122726252, 122726252, 117950936, 101767890, 134230418, 134230418, 134230418, 134230418, 101767891, 101767890, 101767890, 101767890, 71144576, 119449474, 116659087, 160898585, 175985865],[3707672, 3707672, 3707672, 3707672, 3707672, 3191809, 3191809, 2910322, 3191809, 3191809, 3325488, 3885533, 2900539, 2900539, 2900539, 2900539, 3885533, 3885533, 3885533, 3885533, 5643122, 3283538, 3361652, 2389053, 2163145]⟩,
⟨49888,123651074423,7908689486,0,0,0,0,[123505358, 123505358, 123505358, 123505358, 123505358, 123422441, 123422441, 133784840, 123422441, 123422441, 126621422, 101767890, 144097596, 144097596, 144097596, 144097596, 101767890, 101767890, 101767890, 101767890, 73912401, 119449474, 116659087, 161435429, 175985865],[3169999, 3169999, 3169999, 3169999, 3169999, 3172320, 3172320, 2910322, 3172320, 3172320, 3082769, 3885533, 2683897, 2683897, 2683897, 2683897, 3885533, 3885533, 3885533, 3885533, 5422831, 3283538, 3361652, 2380115, 2163145]⟩,
⟨53272,123665693650,11101969790,0,0,0,0,[108347467, 108347467, 108347467, 108347467, 108347467, 123841372, 123841373, 133784840, 123841373, 123841373, 118930814, 101767890, 135345538, 135345538, 135345538, 135345538, 101767890, 101767890, 101767890, 101767890, 71457376, 119470031, 116659087, 160959255, 175985865],[3640533, 3640533, 3640533, 3640533, 3640533, 3160593, 3160593, 2910322, 3160593, 3160593, 3298058, 3885533, 2876055, 2876055, 2876055, 2876055, 3885533, 3885533, 3885533, 3885533, 5618226, 3282963, 3361652, 2388043, 2163145]⟩,
⟨58946,123755153101,13502143712,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 126404937, 126404937, 136554239, 126404937, 126404937, 121183470, 103132666, 137909103, 137909103, 137909103, 137909103, 103132666, 103132666, 103132666, 103132666, 72176477, 119595825, 117106502, 161098731, 176407429],[3486187, 3486187, 3486187, 3486187, 3486187, 3088829, 3088829, 2849517, 3088829, 3088829, 3234997, 3827850, 2819770, 2819770, 2819770, 2819770, 3827850, 3827850, 3827850, 3827850, 5560993, 3279441, 3349127, 2385721, 2158054]⟩,
⟨51784,123651074423,8296226929,0,0,0,0,[96965310, 96965310, 96965310, 96965310, 96965310, 117269396, 117269396, 147051938, 117269396, 117269396, 113155888, 101767890, 128773562, 128773562, 128773562, 128773562, 101767891, 101767891, 101767891, 101767891, 69613882, 119449474, 118802475, 160601693, 176264921],[4088513, 4088513, 4088513, 4088513, 4088513, 3344567, 3344567, 2619598, 3344567, 3344567, 3473376, 3885533, 3022523, 3022523, 3022523, 3022523, 3885533, 3885533, 3885533, 3885533, 5767688, 3283538, 3301650, 2393996, 2159775]⟩,
⟨46746,123651074423,5873502825,0,0,0,0,[132306361, 132306361, 132306361, 132306361, 132306361, 123422441, 123422441, 133784840, 123422441, 123422441, 131086756, 101767890, 149179232, 149179232, 149179232, 149179232, 101767890, 101767890, 101767890, 101767890, 75337842, 119449474, 116659087, 161711906, 175985865],[2942783, 2942783, 2942783, 2942783, 2942783, 3172320, 3172320, 2910322, 3172320, 3172320, 2969560, 3885533, 2584179, 2584179, 2584179, 2584179, 3885533, 3885533, 3885533, 3885533, 5315390, 3283538, 3361652, 2375512, 2163145]⟩,
⟨49416,123651074423,7758926658,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 122834610, 122834610, 133784840, 122834610, 122834610, 118046152, 101767890, 134338776, 134338776, 134338776, 134338776, 101767891, 101767890, 101767890, 101767890, 71174971, 119449474, 116659087, 160904480, 175985865],[3701148, 3701148, 3701148, 3701148, 3701148, 3188776, 3188776, 2910322, 3188776, 3188776, 3322823, 3885533, 2898160, 2898160, 2898160, 2898160, 3885533, 3885533, 3885533, 3885533, 5640703, 3283538, 3361652, 2388955, 2163145]⟩,
⟨48940,124083068510,8392331672,0,0,0,0,[106629731, 106629731, 106629731, 106629731, 106629731, 122849564, 122849564, 133784840, 122849564, 122849564, 118059292, 101767890, 134353729, 134353729, 134353729, 134353729, 101767890, 101767890, 101767890, 101767890, 71179166, 120056925, 116659087, 160905294, 175985865],[3700248, 3700248, 3700248, 3700248, 3700248, 3188357, 3188357, 2910322, 3188357, 3188357, 3322455, 3885533, 2897831, 2897831, 2897831, 2897831, 3885533, 3885533, 3885533, 3885533, 5640369, 3266534, 3361652, 2388942, 2163145]⟩,
⟨54848,123651074423,10469285896,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 133784840, 123422442, 123422442, 122399504, 101767890, 139292973, 139292973, 139292973, 139292973, 101767890, 101767890, 101767890, 101767890, 72564664, 119449474, 116659087, 161174023, 175985865],[3402941, 3402941, 3402941, 3402941, 3402941, 3172320, 3172320, 2910322, 3172320, 3172320, 3200956, 3885533, 2789386, 2789386, 2789386, 2789386, 3885533, 3885533, 3885533, 3885533, 5530098, 3283538, 3361652, 2384467, 2163145]⟩,
⟨50132,123668482055,7865481753,0,0,0,0,[93829092, 93829092, 93829092, 93829092, 93829092, 115458567, 115458567, 146945236, 115458567, 115458567, 111564676, 102146361, 126962732, 126962732, 126962732, 126962732, 102146361, 102146361, 102146361, 102146361, 69105929, 119473952, 118785236, 160503171, 176183380],[4228220, 4228220, 4228220, 4228220, 4228220, 3395259, 3395259, 2621374, 3395259, 3395259, 3528692, 3869537, 3073215, 3073215, 3073215, 3073215, 3869537, 3869537, 3869537, 3869537, 5813785, 3282853, 3302133, 2395637, 2160760]⟩,
⟨72374,130381811359,26118552420,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 141694079, 141694079, 190409664, 141694079, 141694079, 134618342, 123253832, 153198245, 153198245, 153198245, 153198245, 123253832, 123253832, 123253832, 123253832, 76465209, 128913927, 125807201, 161930568, 177364765],[2789957, 2789957, 2789957, 2789957, 2789957, 2736668, 2736668, 1988967, 2736668, 2736668, 2892021, 3177040, 2517263, 2517263, 2517263, 2517263, 3177040, 3177040, 3177040, 3177040, 5237421, 3018594, 3105562, 2371871, 2146493]⟩]
private theorem success : checkAll pk1_26_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_10_0_0 lg mn ≤ 120754705691132529 := by decide +kernel
theorem cert : Cert pk1_26_10_0_0 ![5000000000000,1490000000000,0,0] 120754705691132529 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_10_0_0 120754705691132529 ≤ 123296537021685528 := by decide +kernel
end pk1_26_10_0_0_v

namespace pk1_26_10_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54884163482,0,0,520851954],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1426237646216,12017260817,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![189076658218,3579883829,10181563485,493492375],
![0,60864441091,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2050932041217,439002287402,70151725531,599955123],
![5634206682068,0,0,1075804540],
![0,0,0,108762679],
![43076230816130,863387644523,34538877525,0],
![17341332898281,0,24935765078,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942548124370,113807606902,22608978369,461791681]
  | some i => match i.val with
    | 1 => ![440573275636,124269774199,18147115886,406453582]
    | 3 => ![415824746648,124269774199,18147115886,431497043]
    | 4 => ![415824746648,124269774199,18147115886,431497043]
    | 5 => ![757225826936,111506862533,18117101196,586694738]
    | 7 => ![990923192066,111506862533,18117101196,586694738]
    | 9 => ![742206996982,111557374916,18117101196,594632611]
    | 10 => ![828843012437,111627910413,18117101196,586694738]
    | 12 => ![663612795954,111506862533,18594192610,667959727]
    | 13 => ![1054498987056,111506862533,18117101196,586694738]
    | 15 => ![853506279000,111506862533,18117101196,586694738]
    | 16 => ![663612372038,111506862533,18117101196,667959727]
    | 17 => ![835422091117,111523806757,18117101196,586694738]
    | 18 => ![663612795954,111506862533,21015597794,667959727]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124239176606,18141685911,135946600,2862858,100334165,3946129,[61152837, 61152837, 61152837, 61152837, 61152837, 106664081, 106664081, 132206956, 106664081, 106664081, 102949786, 94258742, 117158822, 117158822, 117158822, 117158822, 94258742, 94258742, 94258742, 94258742, 64796372, 119449474, 116068829, 159667295, 175429710],[6595610, 6595610, 6595610, 6595610, 6595610, 3699054, 3699054, 2944965, 3699054, 3699054, 3835580, 4206523, 3347662, 3347662, 3347662, 3347662, 4206523, 4206523, 4206523, 4206523, 6213965, 3283538, 3378175, 2409554, 2169861]⟩,
⟨66736,124239176606,18141685911,128310011,3035499,94698049,4184339,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 101742714, 93153572, 115785152, 115785152, 115785152, 115785152, 93153572, 93153572, 93153572, 93153572, 64411046, 119449474, 116068829, 159592557, 175429710],[6951416, 6951416, 6951416, 6951416, 6951416, 3746807, 3746807, 2944965, 3746807, 3746807, 3886597, 4262333, 3386116, 3386116, 3386116, 3386116, 4262333, 4262333, 4262333, 4262333, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨66736,124239176606,18141685911,128310011,3035499,94698049,4184339,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 101742714, 93153572, 115785152, 115785152, 115785152, 115785152, 93153572, 93153572, 93153572, 93153572, 64411046, 119449474, 116068829, 159592557, 175429710],[6951416, 6951416, 6951416, 6951416, 6951416, 3746807, 3746807, 2944965, 3746807, 3746807, 3886597, 4262333, 3386116, 3386116, 3386116, 3386116, 4262333, 4262333, 4262333, 4262333, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨53888,111479327304,12640554368,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 118912827, 118912828, 132206956, 118912828, 118912828, 115717154, 101767890, 131688332, 131688332, 131688332, 131688332, 101767890, 101767890, 101767890, 101767890, 68872021, 119449475, 116068829, 160457803, 175429710],[4246750, 4246750, 4246750, 4246750, 4246750, 3298561, 3298561, 2944965, 3298561, 3298561, 3388020, 3885533, 2956352, 2956352, 2956352, 2956352, 3885533, 3885533, 3885533, 3885533, 5835013, 3283538, 3378175, 2396392, 2169861]⟩,
⟨49888,111479327304,10545675833,0,0,0,0,[122306794, 122306794, 122306794, 122306794, 122306794, 118912827, 118912827, 132206956, 118912827, 118912827, 127115414, 101767890, 144659769, 144659769, 144659769, 144659769, 101767890, 101767890, 101767890, 101767890, 72510617, 119449474, 116068829, 161163540, 175429710],[3203551, 3203551, 3203551, 3203551, 3203551, 3298561, 3298561, 2944965, 3298561, 3298561, 3068941, 3885533, 2671554, 2671554, 2671554, 2671554, 3885533, 3885533, 3885533, 3885533, 5534399, 3283538, 3378175, 2384642, 2169861]⟩,
⟨53272,111529827567,13660366999,0,0,0,0,[91608441, 91608441, 91608441, 91608441, 91608441, 120359971, 120359971, 132206956, 120359971, 120359971, 114984637, 101767890, 130854713, 130854713, 130854713, 130854713, 101767890, 101767890, 101767890, 101767890, 68638184, 119449475, 116068829, 160412448, 175429710],[4340359, 4340359, 4340359, 4340359, 4340359, 3258050, 3258050, 2944965, 3258050, 3258050, 3409803, 3885533, 2974655, 2974655, 2974655, 2974655, 3885533, 3885533, 3885533, 3885533, 5856233, 3283538, 3378175, 2397147, 2169861]⟩,
⟨58946,111600346139,16192107561,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 122380763, 122380764, 132206956, 122380764, 122380764, 119210177, 101767890, 135663458, 135663458, 135663458, 135663458, 101767890, 101767890, 101767890, 101767890, 69987077, 119449474, 116068829, 160674078, 175429710],[3862973, 3862973, 3862973, 3862973, 3862973, 3201481, 3201481, 2944965, 3201481, 3201481, 3290237, 3885533, 2869075, 2869075, 2869075, 2869075, 3885533, 3885533, 3885533, 3885533, 5735247, 3283538, 3378175, 2392791, 2169861]⟩,
⟨51784,111479327304,11012003001,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 135690864, 115997570, 115997570, 111151309, 101767890, 126492312, 126492312, 126492312, 126492312, 101767890, 101767890, 101767890, 101767890, 67414494, 119449474, 116631677, 160175102, 175911854],[4875592, 4875592, 4875592, 4875592, 4875592, 3380170, 3380170, 2868473, 3380170, 3380170, 3543062, 3885533, 3086383, 3086383, 3086383, 3086383, 3885533, 3885533, 3885533, 3885533, 5967284, 3283538, 3362419, 2401099, 2164038]⟩,
⟨46746,111479327304,8497612676,0,0,0,0,[130153744, 130153744, 130153744, 130153744, 130153744, 118912828, 118912828, 132206956, 118912828, 118912828, 130216219, 101767891, 148188544, 148188544, 148188544, 148188544, 101767891, 101767890, 101767890, 101767890, 73500467, 119449474, 116068829, 161355531, 175429710],[2990045, 2990045, 2990045, 2990045, 2990045, 3298561, 3298561, 2944965, 3298561, 3298561, 2988674, 3885533, 2600673, 2600673, 2600673, 2600673, 3885533, 3885533, 3885533, 3885533, 5455617, 3283538, 3378175, 2381445, 2169861]⟩,
⟨49416,111479327304,10380710037,0,0,0,0,[105345816, 105345816, 105345816, 105345816, 105345816, 118912828, 118912828, 132206956, 118912828, 118912828, 120413106, 101767890, 137032414, 137032414, 137032414, 137032414, 101767890, 101767890, 101767891, 101767891, 70371080, 119449474, 116068829, 160748558, 175429710],[3744881, 3744881, 3744881, 3744881, 3744881, 3298561, 3298561, 2944965, 3298561, 3298561, 3256563, 3885533, 2839018, 2839018, 2839018, 2839018, 3885533, 3885533, 3885533, 3885533, 5704685, 3283538, 3378175, 2391551, 2169861]⟩,
⟨48940,111479327304,11014048696,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 132206956, 115997570, 115997570, 111151309, 101767890, 126492312, 126492312, 126492312, 126492312, 101767890, 101767890, 101767890, 101767890, 67414494, 119449475, 116068829, 160175102, 175429710],[4875592, 4875592, 4875592, 4875592, 4875592, 3380170, 3380170, 2944965, 3380170, 3380170, 3543062, 3885533, 3086383, 3086383, 3086383, 3086383, 3885533, 3885533, 3885533, 3885533, 5967284, 3283538, 3378175, 2401099, 2169861]⟩,
⟨54848,111496267462,13177112266,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 119398267, 119398268, 132206956, 119398268, 119398268, 119531070, 101767890, 136028640, 136028640, 136028640, 136028640, 101767890, 101767890, 101767890, 101767890, 70089513, 119449475, 116068829, 160693946, 175429710],[3828651, 3828651, 3828651, 3828651, 3828651, 3284972, 3284972, 2944965, 3284972, 3284972, 3281254, 3885533, 2861057, 2861057, 2861057, 2861057, 3885533, 3885533, 3885533, 3885533, 5727095, 3283538, 3378175, 2392460, 2169861]⟩,
⟨50132,111479327304,10524038919,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 153361619, 115997570, 115997570, 111151309, 101767890, 126492312, 126492312, 126492312, 126492312, 101767890, 101767890, 101767890, 101767890, 67414494, 119449475, 119449475, 160175102, 175911854],[4875592, 4875592, 4875592, 4875592, 4875592, 3380170, 3380170, 2514543, 3380170, 3380170, 3543062, 3885533, 3086383, 3086383, 3086383, 3086383, 3885533, 3885533, 3885533, 3885533, 5967284, 3283538, 3283538, 2401099, 2164038]⟩,
⟨63174,113779519627,22602445679,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 131479951, 131479951, 164774907, 131479951, 131479951, 124755985, 114224057, 141974693, 141974693, 141974693, 141974693, 114224057, 114224057, 114224057, 114224057, 71757431, 122683899, 121330397, 161017453, 176609025],[3370697, 3370697, 3370697, 3370697, 3370697, 2960927, 2960927, 2324513, 2960927, 2960927, 3134990, 3436243, 2730507, 2730507, 2730507, 2730507, 3436243, 3436243, 3436243, 3436243, 5594345, 3192995, 3230884, 2387074, 2155620]⟩]
private theorem success : checkAll pk1_26_10_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_10_2_0 lg mn ≤ 112835940605624696 := by decide +kernel
theorem cert : Cert pk1_26_10_2_0 ![5000000000000,1490000000000,0,0] 112835940605624696 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_10_2_0 112835940605624696 ≤ 115269932066115595 := by decide +kernel
end pk1_26_10_2_0_v

namespace pk1_26_10_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258692368015,0,0,418518808],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1071404737274,3105782857,0,28696640],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41488397087,0,477995954],
![0,0,8107875449,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2130427729738,321899980988,0,651929533],
![4904546064762,136244369890,66249943863,1225725251],
![326728716413,0,1637155435,0],
![43739768391129,867208995244,63487408124,0],
![17341332898281,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448724879941,131099053049,25994943226,382230356]
  | some i => match i.val with
    | 1 => ![440573275635,122827263871,18472664634,406453582]
    | 3 => ![415824746647,122827263871,18472664634,432160014]
    | 4 => ![415824746647,122827263871,18472664634,432160014]
    | 5 => ![1139671514957,120551447625,18442649945,647359253]
    | 7 => ![1311893171517,120410854130,18442649945,647362324]
    | 9 => ![1159761745655,120590370751,18442649945,647359253]
    | 10 => ![1205948083337,120679851672,18712821871,635943224]
    | 12 => ![1041359191200,120410854130,19268044493,647362324]
    | 13 => ![1376186214565,120410854130,18442649945,647362324]
    | 15 => ![1108946409541,120410854130,18442649945,647362324]
    | 16 => ![1104028657504,120783775186,18442649945,647359253]
    | 17 => ![1198202731498,120575748016,18442649945,647359253]
    | 18 => ![1007337372357,120410854130,19191495525,647362324]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,122797012397,18467156546,135946600,2862858,100334165,3946129,[67220893, 67220893, 67220893, 67220893, 67220893, 98281421, 98281421, 132901272, 98281421, 98281421, 86361838, 95481128, 98281421, 98281421, 98281421, 98281421, 95481128, 95481128, 95481128, 95481128, 60738826, 107646313, 111337930, 159667295, 175429710],[5984854, 5984854, 5984854, 5984854, 5984854, 4032888, 4032888, 2929721, 4032888, 4032888, 4610735, 4151242, 4032888, 4032888, 4032888, 4032888, 4151242, 4151242, 4151242, 4151242, 6643332, 3664908, 3536575, 2409554, 2169861]⟩,
⟨66736,122797012397,18467156546,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 96907750, 96907750, 131043724, 96907750, 96907750, 85154766, 95481128, 96907750, 96907750, 96907750, 96907750, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 111337930, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 4090946, 4090946, 2970505, 4090946, 4090946, 4682512, 4151242, 4090946, 4090946, 4090946, 4090946, 4151242, 4151242, 4151242, 4151242, 6687748, 3675425, 3536575, 2410798, 2169861]⟩,
⟨66736,122797012397,18467156546,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 96907750, 96907750, 131043724, 96907750, 96907750, 85154766, 95481128, 96907750, 96907750, 96907750, 96907750, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 111337930, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 4090946, 4090946, 2970505, 4090946, 4090946, 4682512, 4151242, 4090946, 4090946, 4090946, 4090946, 4151242, 4151242, 4151242, 4151242, 6687748, 3675425, 3536575, 2410798, 2169861]⟩,
⟨53888,120521742216,10634636145,0,0,0,0,[109557461, 109557461, 109557461, 109557461, 109557461, 122726252, 122726253, 134582654, 122726253, 122726253, 107841997, 95481128, 122726252, 122726252, 122726252, 122726252, 95481128, 95481128, 95481128, 95481128, 67595805, 111121075, 111121075, 160997266, 175429710],[3598470, 3598470, 3598470, 3598470, 3598470, 3191809, 3191809, 2892805, 3191809, 3191809, 3658105, 4151242, 3191809, 3191809, 3191809, 3191809, 4151242, 4151242, 4151242, 4151242, 5950830, 3544113, 3544113, 2387410, 2169861]⟩,
⟨49888,120381182456,8617105491,0,0,0,0,[126113253, 126113253, 126113253, 126113253, 126113253, 118698348, 118698349, 134582654, 118698349, 118698349, 116241853, 95481128, 132285448, 132285448, 132285448, 132285448, 95481128, 95481128, 95481128, 95481128, 70277239, 110229478, 110229478, 161517354, 175429710],[3096995, 3096995, 3096995, 3096995, 3096995, 3304565, 3304565, 2892805, 3304565, 3304565, 3373332, 4151242, 2943242, 2943242, 2943242, 2943242, 4151242, 4151242, 4151242, 4151242, 5712153, 3575108, 3575108, 2378751, 2169861]⟩,
⟨53272,120560656003,11756551803,0,0,0,0,[111488763, 111488763, 111488763, 111488763, 111488763, 123841372, 123841372, 134582654, 123841373, 123841373, 108821875, 95481128, 123841372, 123841372, 123841372, 123841372, 95481128, 95481128, 95481128, 95481128, 67908605, 111367913, 111337930, 161057936, 175429710],[3531331, 3531331, 3531331, 3531331, 3531331, 3160593, 3160593, 2892805, 3160593, 3160593, 3624041, 4151242, 3160593, 3160593, 3160593, 3160593, 4151242, 4151242, 4151242, 4151242, 5922443, 3535532, 3536575, 2386400, 2169861]⟩,
⟨58946,120650115454,14189315384,0,0,0,0,[115928660, 115928660, 115928660, 115928660, 115928660, 126404937, 126404937, 136554239, 126404937, 126404937, 111074531, 96452737, 126404937, 126404937, 126404937, 126404937, 96452737, 96452737, 96452737, 96452737, 68627707, 111935371, 111656452, 161197413, 175729829],[3382099, 3382099, 3382099, 3382099, 3382099, 3088829, 3088829, 2849517, 3088829, 3088829, 3545731, 4110177, 3088829, 3088829, 3088829, 3088829, 4110177, 4110177, 4110177, 4110177, 5857184, 3515806, 3525502, 2384078, 2166237]⟩,
⟨51784,120381182456,9025809484,0,0,0,0,[100106606, 100106606, 100106606, 100106606, 100106606, 117269396, 117269396, 140605986, 117269396, 117269396, 103046950, 95481128, 117269396, 117269396, 117269396, 117269396, 95481128, 95481128, 95481128, 95481128, 66065112, 110229478, 110229478, 160700375, 176346595],[3955747, 3955747, 3955747, 3955747, 3955747, 3344567, 3344567, 2760558, 3344567, 3344567, 3831473, 4151242, 3344567, 3344567, 3344567, 3344567, 4151242, 4151242, 4151242, 4151242, 6089742, 3575108, 3575108, 2392353, 2158789]⟩,
⟨46746,120381182456,6578459610,0,0,0,0,[132293795, 132293795, 132293795, 132293795, 132293795, 118698348, 118698348, 134582654, 118698348, 118698348, 119377653, 95481128, 135854049, 135854049, 135854049, 135854049, 95481128, 95481128, 95481128, 95481128, 71278261, 110229478, 110229478, 161711511, 175429710],[2943059, 2943059, 2943059, 2943059, 2943059, 3304565, 3304565, 2892805, 3304565, 3304565, 3285549, 4151242, 2864890, 2864890, 2864890, 2864890, 4151242, 4151242, 4151242, 4151242, 5632482, 3575108, 3575108, 2375518, 2169861]⟩,
⟨49416,120381182456,8463258446,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 118698348, 118698348, 134582654, 118698348, 118698348, 106343425, 95481128, 121020849, 121020849, 121020849, 121020849, 95481128, 95481128, 95481128, 95481128, 67117425, 110229478, 110229478, 160904480, 175429710],[3701148, 3701148, 3701148, 3701148, 3701148, 3304565, 3304565, 2892805, 3304565, 3304565, 3710201, 4151242, 3239550, 3239550, 3239550, 3239550, 4151242, 4151242, 4151242, 4151242, 5994243, 3575108, 3575108, 2388955, 2169861]⟩,
⟨48940,120754014032,9084811679,0,0,0,0,[106131088, 106131088, 106131088, 106131088, 106131088, 120747889, 120747889, 134582654, 120747889, 120747889, 106103570, 95481128, 120747889, 120747889, 120747889, 120747889, 95481128, 95481128, 95481128, 95481128, 67040858, 112594420, 111337930, 160889629, 175429710],[3717582, 3717582, 3717582, 3717582, 3717582, 3247191, 3247191, 2892805, 3247191, 3247191, 3718539, 4151242, 3247191, 3247191, 3247191, 3247191, 4151242, 4151242, 4151242, 4151242, 6001192, 3492895, 3536575, 2389202, 2169861]⟩,
⟨54848,120546036776,11161020684,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 134582654, 123422442, 123422442, 110696776, 95481128, 125975045, 125975045, 125975045, 125975045, 95481128, 95481128, 95481128, 95481128, 68507118, 111275180, 111275180, 161174023, 175429710],[3402941, 3402941, 3402941, 3402941, 3402941, 3172320, 3172320, 2892805, 3172320, 3172320, 3558863, 4151242, 3100864, 3100864, 3100864, 3100864, 4151242, 4151242, 4151242, 4151242, 5868128, 3538756, 3538756, 2384467, 2169861]⟩,
⟨50132,120381182456,8582469443,0,0,0,0,[96836056, 96836056, 96836056, 96836056, 96836056, 115381004, 115381004, 140047366, 115381004, 115381004, 101387582, 95481128, 115381004, 115381004, 115381004, 115381004, 95481128, 95481128, 95481128, 95481128, 65535402, 110229478, 110229478, 160597633, 176261561],[4093976, 4093976, 4093976, 4093976, 4093976, 3397430, 3397430, 2772823, 3397430, 3397430, 3901606, 4151242, 3397430, 3397430, 3397430, 3397430, 4151242, 4151242, 4151242, 4151242, 6138108, 3575108, 3575108, 2394064, 2159815]⟩,
⟨72374,131066816822,25987547499,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 139880317, 139880317, 189153474, 139880317, 139880317, 122915615, 122521760, 139880317, 139880317, 139880317, 139880317, 122521760, 122521760, 122521760, 122521760, 72407663, 116808223, 120202665, 161930568, 177364765],[2789957, 2789957, 2789957, 2789957, 2789957, 2776490, 2776490, 2004136, 2776490, 2776490, 3186508, 3197534, 2776490, 2776490, 2776490, 2776490, 3197534, 3197534, 3197534, 3197534, 5542593, 3357477, 3262454, 2371871, 2146493]⟩]
private theorem success : checkAll pk1_26_10_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_10_8_0 lg mn ≤ 118531693326298845 := by decide +kernel
theorem cert : Cert pk1_26_10_8_0 ![5000000000000,1490000000000,0,0] 118531693326298845 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_10_8_0 118531693326298845 ≤ 121073524656851844 := by decide +kernel
end pk1_26_10_8_0_v

namespace pk1_26_18_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258692368015,0,0,418518808],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1104082055759,3899989485,0,22802862],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![788186488281,82376168621,2582326197,477480596],
![0,0,8505213696,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1736629833136,244149377874,0,1754406175],
![4479647004648,146043945990,71752575843,0],
![0,0,0,0],
![42327724823549,894131657231,27406557084,0],
![16794677047302,0,23828200219,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448724826799,130154542577,26175577581,382227061]
  | some i => match i.val with
    | 1 => ![440573141267,121630128820,18742836577,406453582]
    | 3 => ![415824980403,121630128820,18742836577,432160014]
    | 4 => ![415824980403,121630128820,18742836577,432160014]
    | 5 => ![1106994208090,119757240996,18712822412,523188380]
    | 7 => ![1293861169300,119757240996,18712822412,523188380]
    | 9 => ![1127084438788,119796164122,18712822412,523188380]
    | 10 => ![1173270445330,119885645044,18712822412,523188380]
    | 12 => ![1010548376513,119757240996,20128447372,559090530]
    | 13 => ![1375863219229,119757240996,18712822412,523188380]
    | 15 => ![1108946275174,119757240996,18712822412,523188380]
    | 16 => ![1091210114856,119757240996,18712822412,523188380]
    | 17 => ![1198202928270,119781541387,18712822412,523188380]
    | 18 => ![1010548376513,119757240996,24660479358,559090530]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121600164590,18737263663,135946600,2862858,100334165,3946129,[67220893, 67220893, 67220893, 67220893, 67220893, 100095183, 100095183, 135353936, 100095183, 100095183, 126398273, 95676211, 143843649, 143843649, 143843649, 143843649, 95676211, 95676211, 95676211, 95676211, 67388104, 123213798, 119726616, 154422962, 169722927],[5984854, 5984854, 5984854, 5984854, 5984854, 3956230, 3956230, 2875871, 3956230, 3956230, 3089016, 4142997, 2689472, 2689472, 2689472, 2689472, 4142997, 4142997, 4142997, 4142997, 5969679, 3178161, 3275780, 2496871, 2242129]⟩,
⟨66736,121600164590,18737263663,128310011,3035499,94698049,4184339,[64841801, 64841802, 64841801, 64841801, 64841801, 98721512, 98721512, 133496387, 98721512, 98721512, 125191202, 94762528, 142469978, 142469978, 142469978, 142469978, 94762528, 94762528, 94762528, 94762528, 67002779, 123213798, 119726616, 154348225, 169722927],[6209302, 6209301, 6209302, 6209302, 6209302, 4014288, 4014288, 2916655, 4014288, 4014288, 3122806, 4181614, 2719632, 2719632, 2719632, 2719632, 4181614, 4181614, 4181614, 4181614, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨66736,121600164590,18737263663,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 133496387, 98721512, 98721512, 125191202, 94762528, 142469978, 142469978, 142469978, 142469978, 94762528, 94762528, 94762528, 94762528, 67002779, 123213798, 119726616, 154348225, 169722927],[6209301, 6209301, 6209301, 6209301, 6209301, 4014288, 4014288, 2916655, 4014288, 4014288, 3122806, 4181614, 2719632, 2719632, 2719632, 2719632, 4181614, 4181614, 4181614, 4181614, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨53888,119727726151,10810776181,0,0,0,0,[106416165, 106416165, 106416165, 106416165, 106416165, 122726252, 122726253, 136554239, 122726253, 122726253, 146284644, 107168382, 166474718, 166474718, 166474718, 166474718, 107168383, 107168383, 107168383, 107168383, 73736308, 123213798, 119726616, 155654252, 169722927],[3707672, 3707672, 3707672, 3707672, 3707672, 3191809, 3191809, 2849517, 3191809, 3191809, 2635878, 3681522, 2296212, 2296212, 2296212, 2296212, 3681522, 3681522, 3681522, 3681522, 5436847, 3178161, 3275780, 2476371, 2242129]⟩,
⟨49888,119727726151,8758675583,0,0,0,0,[124379841, 124379841, 124379841, 124379841, 124379841, 122726253, 122726253, 136554239, 122726253, 122726253, 155398813, 107168383, 176846817, 176846817, 176846817, 176846817, 107168382, 107168383, 107168383, 107168383, 76645768, 123213798, 119726616, 156218567, 169722927],[3145519, 3145519, 3145519, 3145519, 3145519, 3191809, 3191809, 2849517, 3191809, 3191809, 2480624, 3681522, 2152748, 2152748, 2152748, 2152748, 3681522, 3681522, 3681522, 3681522, 5224933, 3178161, 3275780, 2466975, 2242129]⟩,
⟨53272,119766639938,11923940638,0,0,0,0,[108347467, 108347467, 108347467, 108347467, 108347467, 123841372, 123841373, 136554239, 123841373, 123841373, 147264522, 107168382, 167589838, 167589838, 167589838, 167589838, 107168383, 107168383, 107168383, 107168383, 74049108, 123213798, 119726616, 155714922, 169722927],[3640533, 3640533, 3640533, 3640533, 3640533, 3160593, 3160593, 2849517, 3160593, 3160593, 2616058, 3681522, 2277645, 2277645, 2277645, 2277645, 3681522, 3681522, 3681522, 3681522, 5411951, 3178161, 3275780, 2475360, 2242129]⟩,
⟨58946,119856099389,14365038003,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 126404937, 126404937, 136554239, 126404937, 126404937, 149517178, 107168382, 170153403, 170153403, 170153403, 170153403, 107168382, 107168382, 107168382, 107168382, 74768209, 123213798, 119726616, 155854398, 169722927],[3486187, 3486187, 3486187, 3486187, 3486187, 3088829, 3088829, 2849517, 3088829, 3088829, 2578552, 3681522, 2234962, 2234962, 2234962, 2234962, 3681522, 3681522, 3681522, 3681522, 5354786, 3178161, 3275780, 2473038, 2242129]⟩,
⟨51784,119727726151,9171609506,0,0,0,0,[97144739, 97144739, 97144739, 97144739, 97144739, 117372997, 117372997, 146887212, 117372997, 117372997, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168382, 107168382, 107168382, 72234675, 123213799, 121395976, 155362997, 170562803],[4080930, 4080930, 4080930, 4080930, 4080930, 3341667, 3341667, 2622648, 3341667, 3341667, 2739159, 3681522, 2385342, 2385342, 2385342, 2385342, 3681522, 3681522, 3681522, 3681522, 5556361, 3178161, 3229049, 2481220, 2228632]⟩,
⟨46746,119727726151,6719338410,0,0,0,0,[132262741, 132262741, 132262741, 132262741, 132262741, 122726253, 122726253, 136554239, 122726253, 122726253, 155398813, 107168383, 181398347, 181398347, 181398347, 181398347, 107168382, 107168383, 107168383, 107168383, 77922510, 123213798, 119726616, 156466203, 169722927],[2943741, 2943741, 2943741, 2943741, 2943741, 3191809, 3191809, 2849517, 3191809, 3191809, 2480624, 3681522, 2097785, 2097785, 2097785, 2097785, 3681522, 3681522, 3681522, 3681522, 5136632, 3178161, 3275780, 2462852, 2242129]⟩,
⟨49416,119727726151,8604012346,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 122726253, 122726253, 136554239, 122726253, 122726253, 146379860, 107168383, 166583076, 166583076, 166583076, 166583076, 107168382, 107168383, 107168383, 107168383, 73766703, 123213798, 119726616, 155660147, 169722927],[3701148, 3701148, 3701148, 3701148, 3701148, 3191809, 3191809, 2849517, 3191809, 3191809, 2633788, 3681522, 2294407, 2294407, 2294407, 2294407, 3681522, 3681522, 3681522, 3681522, 5434427, 3178161, 3275780, 2476272, 2242129]⟩,
⟨48940,119727726151,9298290865,0,0,0,0,[104898824, 104898824, 104898824, 104898824, 104898824, 121850151, 121850151, 136554239, 121850151, 121850151, 145514796, 107168382, 165598617, 165598617, 165598617, 165598617, 107168383, 107168383, 107168383, 107168383, 73490554, 123213798, 119726616, 155606586, 169722927],[3760420, 3760420, 3760420, 3760420, 3760420, 3216335, 3216335, 2849517, 3216335, 3216335, 2652781, 3681522, 2310798, 2310798, 2310798, 2310798, 3681522, 3681522, 3681522, 3681522, 5456406, 3178161, 3275780, 2477164, 2242129]⟩,
⟨54848,119752020711,11337910177,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 136554239, 123422442, 123422442, 150733211, 107168382, 171537273, 171537273, 171537273, 170456466, 107168383, 107168383, 107168383, 107168383, 75156396, 123213798, 119726616, 155929691, 169722927],[3402941, 3402941, 3402941, 3402941, 3402941, 3172320, 3172320, 2849517, 3172320, 3172320, 2558305, 3681522, 2216865, 2216865, 2216865, 2229916, 3681522, 3681522, 3681522, 3681522, 5327939, 3178161, 3275780, 2471785, 2242129]⟩,
⟨50132,119727726151,8724993758,0,0,0,0,[97144739, 97144739, 97144739, 97144739, 97144739, 117372997, 117372997, 158717900, 117372997, 117372997, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168383, 107168383, 107168383, 72234675, 123213798, 126739071, 155362997, 170562803],[4080930, 4080930, 4080930, 4080930, 4080930, 3341667, 3341667, 2425361, 3341667, 3341667, 2739159, 3681522, 2385342, 2385342, 2385342, 2385342, 3681522, 3681522, 3681522, 3681522, 5556361, 3178161, 3079476, 2481220, 2228632]⟩,
⟨72374,130122532978,26168138512,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 141694079, 141694079, 190771607, 141694079, 141694079, 162952050, 123345315, 170456466, 185442545, 185442545, 185442545, 123345315, 123345315, 123345315, 123345315, 79056941, 132228094, 128485789, 156686236, 171657981],[2789957, 2789957, 2789957, 2789957, 2789957, 2736668, 2736668, 1984596, 2736668, 2736668, 2354863, 3174479, 2229916, 2048949, 2048949, 2048949, 3174479, 3174479, 3174479, 3174479, 5058174, 2944501, 3030579, 2459188, 2215407]⟩]
private theorem success : checkAll pk1_26_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_18_0_0 lg mn ≤ 120667728018912894 := by decide +kernel
theorem cert : Cert pk1_26_18_0_0 ![5000000000000,1490000000000,0,0] 120667728018912894 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_18_0_0 120667728018912894 ≤ 123209559349465893 := by decide +kernel
end pk1_26_18_0_0_v

namespace pk1_26_18_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258692368015,0,0,418518808],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1104082055759,3899989485,0,22802862],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![788186488281,3950527569,11087539893,477480596],
![0,78425641053,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1736629833136,390193323862,71752575843,1754406175],
![4479647004648,0,0,0],
![40239749151029,0,0,0],
![0,894131657231,22209638235,0],
![16137207159945,0,22847866559,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448724842780,130154542577,26175577581,382227061]
  | some i => match i.val with
    | 1 => ![440573157248,121630128820,18742836577,406453582]
    | 3 => ![415824991448,121630128820,18742836577,432160014]
    | 4 => ![415824991448,121630128820,18742836577,432160014]
    | 5 => ![1106994224071,119757240996,18712822437,523188380]
    | 7 => ![1293861185280,119757240996,18712822437,523188380]
    | 9 => ![1127084454769,119796164122,18712822437,523188380]
    | 10 => ![1173270461311,119885645044,18712822437,523188380]
    | 12 => ![1010548387558,119757240996,20128431234,559090530]
    | 13 => ![1375863235210,119757240996,18712822437,523188380]
    | 15 => ![1108946291154,119757240996,18712822437,523188380]
    | 16 => ![1091210130837,119757240996,18712822437,523188380]
    | 17 => ![1198202944251,119781541387,18712822437,523188380]
    | 18 => ![1010548387558,119757240996,21749623827,559090530]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121600164590,18737263663,135946600,2862858,100334165,3946129,[67220893, 67220893, 67220893, 67220893, 67220893, 100095183, 100095183, 135353936, 100095183, 100095183, 126398273, 95676211, 143843649, 143843649, 143843649, 143843649, 95676211, 95676211, 95676211, 95676211, 67388104, 123213798, 119726616, 148117535, 162860960],[5984854, 5984854, 5984854, 5984854, 5984854, 3956230, 3956230, 2875871, 3956230, 3956230, 3089016, 4142997, 2689472, 2689472, 2689472, 2689472, 4142997, 4142997, 4142997, 4142997, 5969679, 3178161, 3275780, 2601856, 2356380]⟩,
⟨66736,121600164590,18737263663,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 133496387, 98721512, 98721512, 125191202, 94762528, 142469978, 142469978, 142469978, 142469978, 94762528, 94762528, 94762528, 94762528, 67002779, 123213798, 119726616, 148042798, 162860960],[6209301, 6209301, 6209301, 6209301, 6209301, 4014288, 4014288, 2916655, 4014288, 4014288, 3122806, 4181614, 2719632, 2719632, 2719632, 2719632, 4181614, 4181614, 4181614, 4181614, 6004648, 3178161, 3275780, 2603100, 2356380]⟩,
⟨66736,121600164590,18737263663,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 133496387, 98721512, 98721512, 125191202, 94762528, 142469978, 142469978, 142469978, 142469978, 94762528, 94762528, 94762528, 94762528, 67002779, 123213798, 119726616, 148042798, 162860960],[6209301, 6209301, 6209301, 6209301, 6209301, 4014288, 4014288, 2916655, 4014288, 4014288, 3122806, 4181614, 2719632, 2719632, 2719632, 2719632, 4181614, 4181614, 4181614, 4181614, 6004648, 3178161, 3275780, 2603100, 2356380]⟩,
⟨53888,119727726151,10810776181,0,0,0,0,[106416165, 106416165, 106416165, 106416165, 106416165, 122726252, 122726253, 136554239, 122726253, 122726253, 146284644, 107168382, 166474718, 166474718, 166474718, 166474718, 107168382, 107168383, 107168383, 107168383, 73736308, 123213798, 119726616, 149348825, 162860960],[3707672, 3707672, 3707672, 3707672, 3707672, 3191809, 3191809, 2849517, 3191809, 3191809, 2635878, 3681522, 2296212, 2296212, 2296212, 2296212, 3681522, 3681522, 3681522, 3681522, 5436847, 3178161, 3275780, 2581355, 2356380]⟩,
⟨49888,119727726151,8758675583,0,0,0,0,[124379841, 124379841, 124379841, 124379841, 124379841, 122726253, 122726253, 136554239, 122726253, 122726253, 155398813, 107168382, 176846817, 176846817, 176846817, 176846817, 107168382, 107168383, 107168383, 107168383, 76645768, 123213799, 119726616, 149913140, 162860960],[3145519, 3145519, 3145519, 3145519, 3145519, 3191809, 3191809, 2849517, 3191809, 3191809, 2480624, 3681522, 2152748, 2152748, 2152748, 2152748, 3681522, 3681522, 3681522, 3681522, 5224933, 3178161, 3275780, 2571959, 2356380]⟩,
⟨53272,119766639938,11923940638,0,0,0,0,[108347467, 108347467, 108347467, 108347467, 108347467, 123841372, 123841373, 136554239, 123841373, 123841373, 147264522, 107168382, 167589838, 167589838, 167589838, 167589838, 107168382, 107168382, 107168382, 107168382, 74049108, 123213798, 119726616, 149409495, 162860960],[3640533, 3640533, 3640533, 3640533, 3640533, 3160593, 3160593, 2849517, 3160593, 3160593, 2616058, 3681522, 2277645, 2277645, 2277645, 2277645, 3681522, 3681522, 3681522, 3681522, 5411951, 3178161, 3275780, 2580345, 2356380]⟩,
⟨58946,119856099389,14365038003,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 126404937, 126404937, 136554239, 126404937, 126404937, 149517178, 107168382, 170153403, 170153403, 170153403, 170153403, 107168382, 107168382, 107168382, 107168382, 74768209, 123213798, 119726616, 149548971, 162860960],[3486187, 3486187, 3486187, 3486187, 3486187, 3088829, 3088829, 2849517, 3088829, 3088829, 2578552, 3681522, 2234962, 2234962, 2234962, 2234962, 3681522, 3681522, 3681522, 3681522, 5354786, 3178161, 3275780, 2578023, 2356380]⟩,
⟨51784,119727726151,9171609506,0,0,0,0,[97144739, 97144739, 97144739, 97144739, 97144739, 117372997, 117372997, 146887212, 117372997, 117372997, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168383, 107168383, 107168383, 72234675, 123213799, 121395976, 149057570, 163700836],[4080930, 4080930, 4080930, 4080930, 4080930, 3341667, 3341667, 2622648, 3341667, 3341667, 2739159, 3681522, 2385342, 2385342, 2385342, 2385342, 3681522, 3681522, 3681522, 3681522, 5556361, 3178161, 3229049, 2586204, 2342396]⟩,
⟨46746,119727726151,6719338410,0,0,0,0,[132262741, 132262741, 132262741, 132262741, 132262741, 122726252, 122726252, 136554239, 122726252, 122726252, 159398333, 107168382, 181398347, 181398347, 170456466, 170456466, 107168382, 107168383, 107168382, 107168382, 77922510, 123213798, 119726616, 150160776, 162860960],[2943741, 2943741, 2943741, 2943741, 2943741, 3191809, 3191809, 2849517, 3191809, 3191809, 2414032, 3681522, 2097785, 2097785, 2229916, 2229916, 3681522, 3681522, 3681522, 3681522, 5136632, 3178161, 3275780, 2567836, 2356380]⟩,
⟨49416,119727726151,8604012346,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 122726253, 122726253, 136554239, 122726253, 122726253, 146379860, 107168382, 166583076, 166583076, 166583076, 166583076, 107168382, 107168383, 107168383, 107168383, 73766703, 123213798, 119726616, 149354720, 162860960],[3701148, 3701148, 3701148, 3701148, 3701148, 3191809, 3191809, 2849517, 3191809, 3191809, 2633788, 3681522, 2294407, 2294407, 2294407, 2294407, 3681522, 3681522, 3681522, 3681522, 5434427, 3178161, 3275780, 2581257, 2356380]⟩,
⟨48940,119727726151,9298290865,0,0,0,0,[104898824, 104898824, 104898824, 104898824, 104898824, 121850151, 121850151, 136554239, 121850151, 121850151, 145514796, 107168382, 165598617, 165598617, 165598617, 165598617, 107168382, 107168382, 107168382, 107168382, 73490554, 123213798, 119726616, 149301159, 162860960],[3760420, 3760420, 3760420, 3760420, 3760420, 3216335, 3216335, 2849517, 3216335, 3216335, 2652781, 3681522, 2310798, 2310798, 2310798, 2310798, 3681522, 3681522, 3681522, 3681522, 5456406, 3178161, 3275780, 2582149, 2356380]⟩,
⟨54848,119752020711,11337910177,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 136554239, 123422442, 123422442, 150733211, 107168382, 171537273, 171537273, 171537273, 171537273, 107168382, 107168382, 107168382, 107168382, 75156396, 123213798, 119726616, 149624264, 162860960],[3402941, 3402941, 3402941, 3402941, 3402941, 3172320, 3172320, 2849517, 3172320, 3172320, 2558305, 3681522, 2216865, 2216865, 2216865, 2216865, 3681522, 3681522, 3681522, 3681522, 5327939, 3178161, 3275780, 2576769, 2356380]⟩,
⟨50132,119727726151,8724993758,0,0,0,0,[97144739, 97144739, 97144739, 97144739, 97144739, 117372997, 117372997, 158717900, 117372997, 117372997, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168382, 107168382, 107168382, 72234675, 123213798, 123307301, 149057570, 163700836],[4080930, 4080930, 4080930, 4080930, 4080930, 3341667, 3341667, 2425361, 3341667, 3341667, 2739159, 3681522, 2385342, 2385342, 2385342, 2385342, 3681522, 3681522, 3681522, 3681522, 5556361, 3178161, 3175544, 2586204, 2342396]⟩,
⟨72374,130122532978,26168138512,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 141694079, 141694079, 190771607, 141694079, 141694079, 162952050, 123345315, 185442545, 170456466, 185442545, 185442545, 123345315, 123345315, 123345315, 123345315, 79056941, 132228094, 128485789, 150380809, 164796014],[2789957, 2789957, 2789957, 2789957, 2789957, 2736668, 2736668, 1984596, 2736668, 2736668, 2354863, 3174479, 2048949, 2229916, 2048949, 2048949, 3174479, 3174479, 3174479, 3174479, 5058174, 2944501, 3030579, 2564173, 2324162]⟩]
private theorem success : checkAll pk1_26_18_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_18_16_0 lg mn ≤ 118661017729306600 := by decide +kernel
theorem cert : Cert pk1_26_18_16_0 ![5000000000000,1490000000000,0,0] 118661017729306600 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_18_16_0 118661017729306600 ≤ 121202849059859599 := by decide +kernel
end pk1_26_18_16_0_v

namespace pk1_26_18_18_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54884163482,0,0,520851954],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1426237646216,5154157470,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![812966619121,4269253900,11683260583,466473570],
![0,78240021853,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1593502316370,390193323862,71752575843,569629050],
![4479647004648,0,0,1099276435],
![0,0,0,85500692],
![40239749151029,894131657231,21917044090,0],
![16137207159945,0,23140460702,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942548369170,119313895902,21547906722,461791663]
  | some i => match i.val with
    | 1 => ![440573157249,124269774199,18147115886,406453582]
    | 3 => ![415824991449,124269774199,18147115886,431497043]
    | 4 => ![415824991449,124269774199,18147115886,431497043]
    | 5 => ![757225708550,118369965881,18117101748,581807978]
    | 7 => ![990923404819,118369965881,18117101748,556998267]
    | 9 => ![742206878596,118420478264,18117101748,594632611]
    | 10 => ![828842894050,118491013760,18117101748,556998267]
    | 12 => ![663612640658,118369965881,18594163170,667959727]
    | 13 => ![1054498868669,118369965881,18117101748,556998267]
    | 15 => ![853506491753,118369965881,18117101748,556998267]
    | 16 => ![663612584791,118369965881,18117101748,667959727]
    | 17 => ![835421972730,118386910104,18117101748,556998267]
    | 18 => ![663612640658,118369965881,21015637480,667959727]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124239176606,18141685911,135946600,2862858,100334165,3946129,[61152837, 61152837, 61152837, 61152837, 61152837, 106664081, 106664081, 132206956, 106664081, 106664081, 133379109, 100960302, 151787973, 151787973, 151787973, 151787973, 100960302, 100960302, 100960302, 100960302, 67388104, 123213798, 119726616, 148117535, 162860960],[6595610, 6595610, 6595610, 6595610, 6595610, 3699054, 3699054, 2944965, 3699054, 3699054, 2919230, 3919665, 2540743, 2540743, 2540743, 2540743, 3919665, 3919665, 3919665, 3919665, 5969679, 3178161, 3275780, 2601856, 2356380]⟩,
⟨66736,124239176606,18141685911,128310011,3035499,94698049,4184339,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 132172037, 100046618, 150414303, 150414303, 150414303, 150414303, 100046618, 100046618, 100046618, 100046618, 67002779, 123213798, 119726616, 148042798, 162860960],[6951416, 6951416, 6951416, 6951416, 6951416, 3746807, 3746807, 2944965, 3746807, 3746807, 2945732, 3958282, 2563615, 2563615, 2563615, 2563615, 3958282, 3958282, 3958282, 3958282, 6004648, 3178161, 3275780, 2603100, 2356380]⟩,
⟨66736,124239176606,18141685911,128310011,3035499,94698049,4184339,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 132172037, 100046618, 150414303, 150414303, 150414303, 150414303, 100046618, 100046618, 100046618, 100046618, 67002779, 123213798, 119726616, 148042798, 162860960],[6951416, 6951416, 6951416, 6951416, 6951416, 3746807, 3746807, 2944965, 3746807, 3746807, 2945732, 3958282, 2563615, 2563615, 2563615, 2563615, 3958282, 3958282, 3958282, 3958282, 6004648, 3178161, 3275780, 2603100, 2356380]⟩,
⟨53888,118340783902,11118447612,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 118912827, 118912828, 132206956, 118912828, 118912828, 146146477, 107168382, 166317482, 166317482, 166317482, 166317482, 107168382, 107168382, 107168382, 107168382, 71463753, 123213799, 119726616, 148908043, 162860960],[4246750, 4246750, 4246750, 4246750, 4246750, 3298561, 3298561, 2944965, 3298561, 3298561, 2638912, 3681522, 2298830, 2298830, 2298830, 2298830, 3681522, 3681522, 3681522, 3681522, 5617719, 3178161, 3275780, 2588694, 2356380]⟩,
⟨49888,118340783902,9059154038,0,0,0,0,[122306794, 122306794, 122306794, 122306794, 122306794, 118912828, 118912828, 132206956, 118912828, 118912828, 157544737, 107168382, 170456466, 179288920, 179288920, 179288920, 107168382, 107168382, 107168382, 107168382, 75102349, 123213798, 119726616, 149613781, 162860960],[3203551, 3203551, 3203551, 3203551, 3203551, 3298561, 3298561, 2944965, 3298561, 3298561, 2444894, 3681522, 2229916, 2123258, 2123258, 2123258, 3681522, 3681522, 3681522, 3681522, 5331677, 3178161, 3275780, 2576943, 2356380]⟩,
⟨53272,118391284165,12213883387,0,0,0,0,[91608441, 91608441, 91608441, 91608441, 91608441, 120359971, 120359971, 132206956, 120359971, 120359971, 145413960, 107168382, 165483864, 165483864, 165483864, 165483864, 107168382, 107168382, 107168382, 107168382, 71229916, 123213799, 119726616, 148862688, 162860960],[4340359, 4340359, 4340359, 4340359, 4340359, 3258050, 3258050, 2944965, 3258050, 3258050, 2654995, 3681522, 2312709, 2312709, 2312709, 2312709, 3681522, 3681522, 3681522, 3681522, 5636330, 3178161, 3275780, 2589449, 2356380]⟩,
⟨58946,118461802737,14673607904,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 122380763, 122380764, 132206956, 122380764, 122380764, 149639500, 107168382, 170292609, 170292609, 170292609, 170292609, 107168382, 107168382, 107168382, 107168382, 72578809, 123213799, 119726616, 149124318, 162860960],[3862973, 3862973, 3862973, 3862973, 3862973, 3201481, 3201481, 2944965, 3201481, 3201481, 2576515, 3681522, 2232644, 2232644, 2232644, 2232644, 3681522, 3681522, 3681522, 3681522, 5528972, 3178161, 3275780, 2585093, 2356380]⟩,
⟨51784,118340783902,9481065867,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 135690864, 115997570, 115997570, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168383, 107168383, 107168383, 70006226, 123213798, 120289464, 148625343, 163343103],[4875592, 4875592, 4875592, 4875592, 4875592, 3380170, 3380170, 2868473, 3380170, 3380170, 2739159, 3681522, 2385342, 2385342, 2385342, 2385342, 3681522, 3681522, 3681522, 3681522, 5733723, 3178161, 3260024, 2593401, 2348352]⟩,
⟨46746,118340783902,7018349619,0,0,0,0,[130153744, 130153744, 130153744, 130153744, 130153744, 118912828, 118912828, 132206956, 118912828, 118912828, 160645542, 107168382, 182817695, 170456466, 182817695, 170456466, 107168382, 107168382, 107168382, 107168382, 76092199, 123213798, 119726616, 149805771, 162860960],[2990045, 2990045, 2990045, 2990045, 2990045, 3298561, 3298561, 2944965, 3298561, 3298561, 2393266, 3681522, 2080646, 2229916, 2080646, 2229916, 3681522, 3681522, 3681522, 3681522, 5263218, 3178161, 3275780, 2573747, 2356380]⟩,
⟨49416,118340783902,8902758459,0,0,0,0,[105345816, 105345816, 105345816, 105345816, 105345816, 118912828, 118912828, 132206956, 118912828, 118912828, 150842429, 107168382, 171661565, 171661565, 171661565, 170456466, 107168382, 107168382, 107168382, 107168382, 72962812, 123213798, 119726616, 149198799, 162860960],[3744881, 3744881, 3744881, 3744881, 3744881, 3298561, 3298561, 2944965, 3298561, 3298561, 2556487, 3681522, 2215364, 2215364, 2215364, 2229916, 3681522, 3681522, 3681522, 3681522, 5498409, 3178161, 3275780, 2583853, 2356380]⟩,
⟨48940,118340783902,9586790132,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 132206956, 115997570, 115997570, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168382, 107168382, 107168382, 70006226, 123213798, 119726616, 148625343, 162860960],[4875592, 4875592, 4875592, 4875592, 4875592, 3380170, 3380170, 2944965, 3380170, 3380170, 2739159, 3681522, 2385342, 2385342, 2385342, 2385342, 3681522, 3681522, 3681522, 3681522, 5733723, 3178161, 3275780, 2593401, 2356380]⟩,
⟨54848,118357724060,11648529116,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 119398267, 119398268, 132206956, 119398268, 119398268, 149960393, 107168382, 170657791, 170657791, 170657791, 170657791, 107168382, 107168382, 107168382, 107168382, 72681245, 123213798, 119726616, 149144186, 162860960],[3828651, 3828651, 3828651, 3828651, 3828651, 3284972, 3284972, 2944965, 3284972, 3284972, 2571172, 3681522, 2227485, 2227485, 2227485, 2227485, 3681522, 3681522, 3681522, 3681522, 5520819, 3178161, 3275780, 2584762, 2356380]⟩,
⟨50132,118340783902,9027497528,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 153361619, 115997570, 115997570, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168383, 107168383, 107168383, 70006226, 123213798, 123144291, 148625343, 163343103],[4875592, 4875592, 4875592, 4875592, 4875592, 3380170, 3380170, 2514543, 3380170, 3380170, 2739159, 3681522, 2385342, 2385342, 2385342, 2385342, 3681522, 3681522, 3681522, 3681522, 5733723, 3178161, 3180107, 2593401, 2348352]⟩,
⟨63174,119284487434,21541628628,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 131479951, 131479951, 157031717, 131479951, 131479951, 155185308, 117466338, 176603844, 176603844, 170456466, 176603844, 117466338, 117466338, 117466338, 117466338, 74349163, 124152366, 123737220, 149467694, 164040275],[3370697, 3370697, 3370697, 3370697, 3370697, 2960927, 2960927, 2453436, 2960927, 2960927, 2484178, 3339054, 2155682, 2155682, 2229916, 2155682, 3339054, 3339054, 3339054, 3339054, 5388070, 3151887, 3163509, 2579376, 2336745]⟩]
private theorem success : checkAll pk1_26_18_18_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_18_18_0 lg mn ≤ 110733289834644650 := by decide +kernel
theorem cert : Cert pk1_26_18_18_0 ![5000000000000,1490000000000,0,0] 110733289834644650 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_18_18_0 110733289834644650 ≤ 113167281295135549 := by decide +kernel
end pk1_26_18_18_0_v

namespace pk1_26_18_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54884163482,0,0,520851954],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5154157470,0,0],
![1426237646216,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![812966619121,4269253900,3897021302,466473570],
![0,78240021853,7786239282,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1593502316369,240122457380,71752575843,1668905484],
![4479647004648,150070866484,0,0],
![0,0,0,85500692],
![42327724823549,894131657231,51234757302,0],
![16794677047302,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942548358127,119313895902,21547906722,461791663]
  | some i => match i.val with
    | 1 => ![440573141269,124269774199,18147115886,406453582]
    | 3 => ![415824980405,124269774199,18147115886,431497043]
    | 4 => ![415824980405,124269774199,18147115886,431497043]
    | 5 => ![757225692570,118369965881,18117101723,581807978]
    | 7 => ![990923388839,118369965881,18117101723,556998267]
    | 9 => ![742206862616,118420478264,18117101723,594632611]
    | 10 => ![828842878070,118491013760,18117101723,556998267]
    | 12 => ![663612629615,118369965881,18594179308,667959727]
    | 13 => ![1054498852690,118369965881,18117101723,556998267]
    | 15 => ![853506475774,118369965881,18117101723,556998267]
    | 16 => ![663612568811,118369965881,18117101723,667959727]
    | 17 => ![835421956750,118386910104,18117101723,556998267]
    | 18 => ![663612629615,118369965881,21015653618,667959727]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124239176606,18141685911,135946600,2862858,100334165,3946129,[61152837, 61152837, 61152837, 61152837, 61152837, 106664081, 106664081, 132206956, 106664081, 106664081, 133379109, 100960302, 151787973, 151787973, 151787973, 151787973, 100960302, 100960302, 100960302, 100960302, 67388104, 123213798, 119726616, 154422962, 169722927],[6595610, 6595610, 6595610, 6595610, 6595610, 3699054, 3699054, 2944965, 3699054, 3699054, 2919230, 3919665, 2540743, 2540743, 2540743, 2540743, 3919665, 3919665, 3919665, 3919665, 5969679, 3178161, 3275780, 2496871, 2242129]⟩,
⟨66736,124239176606,18141685911,128310011,3035499,94698049,4184339,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 132172037, 100046618, 150414303, 150414303, 150414303, 150414303, 100046618, 100046618, 100046618, 100046618, 67002779, 123213798, 119726616, 154348225, 169722927],[6951416, 6951416, 6951416, 6951416, 6951416, 3746807, 3746807, 2944965, 3746807, 3746807, 2945732, 3958282, 2563615, 2563615, 2563615, 2563615, 3958282, 3958282, 3958282, 3958282, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨66736,124239176606,18141685911,128310011,3035499,94698049,4184339,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 132172037, 100046618, 150414303, 150414303, 150414303, 150414303, 100046618, 100046618, 100046618, 100046618, 67002778, 123213798, 119726616, 154348225, 169722927],[6951416, 6951416, 6951416, 6951416, 6951416, 3746807, 3746807, 2944965, 3746807, 3746807, 2945732, 3958282, 2563615, 2563615, 2563615, 2563615, 3958282, 3958282, 3958282, 3958282, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨53888,118340783902,11118447612,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 118912827, 118912828, 132206956, 118912828, 118912828, 146146477, 107168382, 166317482, 166317482, 166317482, 166317482, 107168382, 107168382, 107168382, 107168382, 71463753, 123213798, 119726616, 155213470, 169722927],[4246750, 4246750, 4246750, 4246750, 4246750, 3298561, 3298561, 2944965, 3298561, 3298561, 2638912, 3681522, 2298830, 2298830, 2298830, 2298830, 3681522, 3681522, 3681522, 3681522, 5617719, 3178161, 3275780, 2483710, 2242129]⟩,
⟨49888,118340783902,9059154038,0,0,0,0,[122306794, 122306794, 122306794, 122306794, 122306794, 118912828, 118912828, 132206956, 118912828, 118912828, 157544737, 107168382, 179288920, 179288920, 179288920, 179288920, 107168382, 107168382, 107168382, 107168382, 75102349, 123213798, 119726616, 155919208, 169722927],[3203551, 3203551, 3203551, 3203551, 3203551, 3298561, 3298561, 2944965, 3298561, 3298561, 2444894, 3681522, 2123258, 2123258, 2123258, 2123258, 3681522, 3681522, 3681522, 3681522, 5331677, 3178161, 3275780, 2471959, 2242129]⟩,
⟨53272,118391284165,12213883387,0,0,0,0,[91608441, 91608441, 91608441, 91608441, 91608441, 120359971, 120359971, 132206956, 120359971, 120359971, 145413960, 107168382, 165483864, 165483864, 165483864, 165483864, 107168382, 107168382, 107168382, 107168382, 71229916, 123213798, 119726616, 155168115, 169722927],[4340359, 4340359, 4340359, 4340359, 4340359, 3258050, 3258050, 2944965, 3258050, 3258050, 2654995, 3681522, 2312709, 2312709, 2312709, 2312709, 3681522, 3681522, 3681522, 3681522, 5636330, 3178161, 3275780, 2484465, 2242129]⟩,
⟨58946,118461802737,14673607904,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 122380763, 122380764, 132206956, 122380763, 122380763, 149639500, 107168382, 170292609, 170292609, 170292609, 170292609, 107168382, 107168382, 107168382, 107168382, 72578809, 123213798, 119726616, 155429745, 169722927],[3862973, 3862973, 3862973, 3862973, 3862973, 3201481, 3201481, 2944965, 3201481, 3201481, 2576515, 3681522, 2232644, 2232644, 2232644, 2232644, 3681522, 3681522, 3681522, 3681522, 5528972, 3178161, 3275780, 2480109, 2242129]⟩,
⟨51784,118340783902,9481065867,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 135690864, 115997570, 115997570, 141580632, 107168383, 161121463, 161121463, 161121463, 161121463, 107168382, 107168382, 107168382, 107168382, 70006226, 123213799, 120289464, 154930770, 170205070],[4875592, 4875592, 4875592, 4875592, 4875592, 3380170, 3380170, 2868473, 3380170, 3380170, 2739159, 3681522, 2385342, 2385342, 2385342, 2385342, 3681522, 3681522, 3681522, 3681522, 5733723, 3178161, 3260024, 2488416, 2234102]⟩,
⟨46746,118340783902,7018349619,0,0,0,0,[130153744, 130153744, 130153744, 130153744, 130153744, 118912828, 118912828, 132206956, 118912828, 118912828, 160645542, 107168382, 170456466, 170456466, 182817695, 182817695, 107168382, 107168382, 107168382, 107168382, 76092199, 123213798, 119726616, 156111198, 169722927],[2990045, 2990045, 2990045, 2990045, 2990045, 3298561, 3298561, 2944965, 3298561, 3298561, 2393266, 3681522, 2229916, 2229916, 2080646, 2080646, 3681522, 3681522, 3681522, 3681522, 5263218, 3178161, 3275780, 2468762, 2242129]⟩,
⟨49416,118340783902,8902758459,0,0,0,0,[105345816, 105345816, 105345816, 105345816, 105345816, 118912828, 118912828, 132206956, 118912828, 118912828, 150842429, 107168382, 171661565, 171661565, 171661565, 171661565, 107168382, 107168382, 107168382, 107168382, 72962812, 123213798, 119726616, 155504226, 169722927],[3744881, 3744881, 3744881, 3744881, 3744881, 3298561, 3298561, 2944965, 3298561, 3298561, 2556487, 3681522, 2215364, 2215364, 2215364, 2215364, 3681522, 3681522, 3681522, 3681522, 5498409, 3178161, 3275780, 2478868, 2242129]⟩,
⟨48940,118340783902,9586790132,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 132206956, 115997570, 115997570, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168382, 107168382, 107168382, 70006226, 123213798, 119726616, 154930770, 169722927],[4875592, 4875592, 4875592, 4875592, 4875592, 3380170, 3380170, 2944965, 3380170, 3380170, 2739159, 3681522, 2385342, 2385342, 2385342, 2385342, 3681522, 3681522, 3681522, 3681522, 5733723, 3178161, 3275780, 2488416, 2242129]⟩,
⟨54848,118357724060,11648529116,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 119398267, 119398268, 132206956, 119398268, 119398268, 149960393, 107168382, 170657791, 170657791, 170657791, 170657791, 107168382, 107168382, 107168382, 107168382, 72681245, 123213798, 119726616, 155449613, 169722927],[3828651, 3828651, 3828651, 3828651, 3828651, 3284972, 3284972, 2944965, 3284972, 3284972, 2571172, 3681522, 2227485, 2227485, 2227485, 2227485, 3681522, 3681522, 3681522, 3681522, 5520819, 3178161, 3275780, 2479778, 2242129]⟩,
⟨50132,118340783902,9027497528,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 153361619, 115997570, 115997570, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168383, 107168382, 107168382, 70006226, 123213799, 123144291, 154930770, 170205070],[4875592, 4875592, 4875592, 4875592, 4875592, 3380170, 3380170, 2514543, 3380170, 3380170, 2739159, 3681522, 2385342, 2385342, 2385342, 2385342, 3681522, 3681522, 3681522, 3681522, 5733723, 3178161, 3180107, 2488416, 2234102]⟩,
⟨63174,119284487434,21541628628,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 131479951, 131479951, 157031717, 131479951, 131479951, 155185308, 117466338, 176603844, 176603844, 176603844, 176603844, 117466338, 117466338, 117466338, 117466338, 74349163, 124152366, 123737220, 155773121, 170902242],[3370697, 3370697, 3370697, 3370697, 3370697, 2960927, 2960927, 2453436, 2960927, 2960927, 2484178, 3339054, 2155682, 2155682, 2155682, 2155682, 3339054, 3339054, 3339054, 3339054, 5388070, 3151887, 3163509, 2474391, 2224533]⟩]
private theorem success : checkAll pk1_26_18_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_18_2_0 lg mn ≤ 112740000148664848 := by decide +kernel
theorem cert : Cert pk1_26_18_2_0 ![5000000000000,1490000000000,0,0] 112740000148664848 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_18_2_0 112740000148664848 ≤ 115173991609155747 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54884163482,0,0,520851954],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1426237646216,20813506951,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6216007450,8433424198,489407163],
![0,35330241853,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1979403025328,307613035648,59258240778,2001927483],
![3491344688469,109642640682,0,0],
![43743093049890,0,0,160582523],
![0,706549702660,66978928753,0],
![16794677047302,201547967134,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942548358127,109311297017,23475425252,461792008]
  | some i => match i.val with
    | 1 => ![440573141269,124269774199,18147115886,406453582]
    | 3 => ![415824980405,124269774199,18147115886,431497043]
    | 4 => ![415824980405,124269774199,18147115886,431497043]
    | 5 => ![757225692570,102710616401,18117101722,664647266]
    | 7 => ![990923388839,102645277821,18117101722,664647266]
    | 9 => ![742206862616,102761128784,18117101722,664647266]
    | 10 => ![828842878070,102831664280,18143725580,664647266]
    | 12 => ![663612629615,102645277821,18594179384,667959727]
    | 13 => ![1034230468965,102645277821,18117101722,664647266]
    | 15 => ![837431310960,102645277821,18117101722,664647266]
    | 16 => ![634924964458,103893264150,18117101722,699511685]
    | 17 => ![835421956750,102727560624,18117101722,664647266]
    | 18 => ![652139876815,102645277821,21141879101,679495703]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124239176606,18141685911,135946600,2862858,100334165,3946129,[61152837, 61152837, 61152837, 61152837, 61152837, 106664081, 106664081, 132206956, 106664081, 106664081, 93727848, 95481128, 106664081, 106664081, 106664081, 106664081, 95481128, 95481128, 95481128, 95481128, 60738826, 103705392, 101164830, 154422962, 169722927],[6595610, 6595610, 6595610, 6595610, 6595610, 3699054, 3699054, 2944965, 3699054, 3699054, 4233333, 4151242, 3699054, 3699054, 3699054, 3699054, 4151242, 4151242, 4151242, 4151242, 6643332, 3803644, 3911021, 2496871, 2242129]⟩,
⟨66736,124239176606,18141685911,128310011,3035499,94698049,4184339,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 92520776, 95481128, 105290410, 105290410, 105290410, 105290410, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 101164830, 154348225, 169722927],[6951416, 6951416, 6951416, 6951416, 6951416, 3746807, 3746807, 2944965, 3746807, 3746807, 4294288, 4151242, 3746807, 3746807, 3746807, 3746807, 4151242, 4151242, 4151242, 4151242, 6687748, 3818318, 3911021, 2498116, 2242129]⟩,
⟨66736,124239176606,18141685911,128310011,3035499,94698049,4184339,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 92520776, 95481128, 105290410, 105290410, 105290410, 105290410, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 101164830, 154348225, 169722927],[6951416, 6951416, 6951416, 6951416, 6951416, 3746807, 3746807, 2944965, 3746807, 3746807, 4294288, 4151242, 3746807, 3746807, 3746807, 3746807, 4151242, 4151242, 4151242, 4151242, 6687748, 3818318, 3911021, 2498116, 2242129]⟩,
⟨53888,102685191764,14591395698,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 118912827, 118912828, 132206956, 118912828, 118912828, 106495216, 95481128, 121193590, 121193590, 121193590, 121193590, 95481128, 95481128, 95481128, 95481128, 64814475, 104061750, 101164830, 155213470, 169722927],[4246750, 4246750, 4246750, 4246750, 4246750, 3298561, 3298561, 2944965, 3298561, 3298561, 3704924, 4151242, 3234714, 3234714, 3234714, 3234714, 4151242, 4151242, 4151242, 4151242, 6212106, 3789519, 3911021, 2483710, 2242129]⟩,
⟨49888,102619868862,12465061007,0,0,0,0,[122306794, 122306794, 122306794, 122306794, 122306794, 117040923, 117040924, 132206956, 117040924, 117040924, 117893476, 95481128, 134165027, 134165027, 134165027, 134165027, 95481128, 95481128, 95481128, 95481128, 68453071, 103936882, 101164830, 155919208, 169722927],[3203551, 3203551, 3203551, 3203551, 3203551, 3350963, 3350963, 2944965, 3350963, 3350963, 3327097, 4151242, 2901974, 2901974, 2901974, 2901974, 4151242, 4151242, 4151242, 4151242, 5873033, 3793860, 3911021, 2471959, 2242129]⟩,
⟨53272,102735692027,15514284278,0,0,0,0,[91608441, 91608441, 91608441, 91608441, 91608441, 120359971, 120359971, 132206956, 120359971, 120359971, 105762699, 95481128, 120359971, 120359971, 120359971, 120359971, 95481128, 95481128, 95481128, 95481128, 64580638, 104111379, 101164830, 155168115, 169722927],[4340359, 4340359, 4340359, 4340359, 4340359, 3258050, 3258050, 2944965, 3258050, 3258050, 3730389, 4151242, 3258050, 3258050, 3258050, 3258050, 4151242, 4151242, 4151242, 4151242, 6236108, 3787794, 3911021, 2484465, 2242129]⟩,
⟨58946,102806210599,18138325774,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 122380763, 122380763, 132206956, 122380763, 122380763, 109988239, 95481128, 125168716, 125168716, 125168716, 125168716, 95481128, 95481128, 95481128, 95481128, 65929531, 104111379, 101164830, 155429745, 169722927],[3862973, 3862973, 3862973, 3862973, 3862973, 3201481, 3201481, 2944965, 3201481, 3201481, 3583495, 4151242, 3123436, 3123436, 3123436, 3123436, 4151242, 4151242, 4151242, 4151242, 6102046, 3787794, 3911021, 2480109, 2242129]⟩,
⟨51784,102619868862,12988736909,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 135690864, 115997570, 115997570, 101929371, 95481128, 115997570, 115997570, 115997570, 115997570, 95481128, 95481128, 95481128, 95481128, 63356948, 103936882, 101727679, 154930770, 170205070],[4875592, 4875592, 4875592, 4875592, 4875592, 3380170, 3380170, 2868473, 3380170, 3380170, 3878708, 4151242, 3380170, 3380170, 3380170, 3380170, 4151242, 4151242, 4151242, 4151242, 6361712, 3793860, 3887232, 2488416, 2234102]⟩,
⟨46746,102619868862,10407625425,0,0,0,0,[127652063, 127652063, 127652063, 127652063, 127652063, 117040923, 117040923, 132206956, 117040923, 117040923, 120005715, 95481128, 136568795, 136568795, 136568795, 136568795, 95481128, 95481128, 95481128, 95481128, 69127348, 103936882, 101164830, 156049990, 169722927],[3053918, 3053918, 3053918, 3053918, 3053918, 3350963, 3350963, 2944965, 3350963, 3350963, 3267967, 4151242, 2849198, 2849198, 2849198, 2849198, 4151242, 4151242, 4151242, 4151242, 5811841, 3793860, 3911021, 2469782, 2242129]⟩,
⟨49416,102619868862,12289029415,0,0,0,0,[103361724, 103361724, 103361724, 103361724, 103361724, 117040923, 117040923, 132206956, 117040923, 117040923, 110407133, 95481128, 125645425, 125645425, 125645425, 125645425, 95481128, 95481128, 95481128, 95481128, 66063252, 103936882, 101164830, 155455681, 169722927],[3818169, 3818169, 3818169, 3818169, 3818169, 3350963, 3350963, 2944965, 3350963, 3350963, 3568932, 4151242, 3110091, 3110091, 3110091, 3110091, 4151242, 4151242, 4151242, 4151242, 6089910, 3793860, 3911021, 2479677, 2242129]⟩,
⟨48940,102935689927,12791219395,0,0,0,0,[78366912, 78366912, 78366912, 78366912, 78366912, 114405254, 114405254, 132206956, 114405254, 114405254, 100530170, 95481128, 114405254, 114405254, 114405254, 114405254, 95481128, 95481128, 95481128, 95481128, 62910290, 104111379, 101164830, 154844137, 169722927],[5105897, 5105897, 5105897, 5105897, 5105897, 3429944, 3429944, 2944965, 3429944, 3429944, 3937845, 4151242, 3429944, 3429944, 3429944, 3429944, 4151242, 4151242, 4151242, 4151242, 6407559, 3787794, 3911021, 2489859, 2242129]⟩,
⟨54848,102702131922,15136254208,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 119398267, 119398268, 132206956, 119398268, 119398268, 110309131, 95481128, 125533898, 125533898, 125533898, 125533898, 95481128, 95481128, 95481128, 95481128, 66031967, 104094132, 101164830, 155449613, 169722927],[3828651, 3828651, 3828651, 3828651, 3828651, 3284972, 3284972, 2944965, 3284972, 3284972, 3572339, 4151242, 3113213, 3113213, 3113213, 3113213, 4151242, 4151242, 4151242, 4151242, 6092750, 3788394, 3911021, 2479778, 2242129]⟩,
⟨50132,102619868862,12456361315,0,0,0,0,[80491693, 80491693, 80491693, 80491693, 80491693, 115360768, 115360768, 154282749, 115360768, 115360768, 101369800, 95481128, 115360768, 115360768, 115360768, 115360768, 95481128, 95481128, 95481128, 95481128, 63178320, 103936882, 104731321, 154896123, 170176395],[4959796, 4959796, 4959796, 4959796, 4959796, 3397996, 3397996, 2499206, 3397996, 3397996, 3902358, 4151242, 3397996, 3397996, 3397996, 3397996, 4151242, 4151242, 4151242, 4151242, 6380047, 3793860, 3766243, 2488993, 2234579]⟩,
⟨63174,109284288597,23468684664,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 131479951, 131479951, 171097819, 131479951, 131479951, 115534047, 114646770, 131479951, 131479951, 131479951, 131479951, 114646770, 114646770, 114646770, 114646770, 67699885, 109977436, 107447906, 155773121, 170902242],[3370697, 3370697, 3370697, 3370697, 3370697, 2960927, 2960927, 2222171, 2960927, 2960927, 3393146, 3421548, 2960927, 2960927, 2960927, 2960927, 3421548, 3421548, 3421548, 3421548, 5941385, 3583870, 3671805, 2474391, 2224533]⟩]
private theorem success : checkAll pk1_26_26_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_26_10_0 lg mn ≤ 108693415914193484 := by decide +kernel
theorem cert : Cert pk1_26_26_10_0 ![5000000000000,1490000000000,0,0] 108693415914193484 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_26_10_0 108693415914193484 ≤ 111127407374684383 := by decide +kernel
end pk1_26_26_10_0_v

namespace pk1_26_26_18_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54884163482,0,0,520851954],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8848148218,0,0],
![1426237646216,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![189076658218,3579883829,0,0],
![0,60864441091,10181563486,493492375],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2050932041217,400464109828,66866832610,1789532853],
![4093671169650,0,0,0],
![0,0,0,104015625],
![40792185222082,716126297555,28304484420,0],
![16137207159945,185799524544,23140460702,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942548369171,116976719503,21998284756,461792035]
  | some i => match i.val with
    | 1 => ![440573157250,124269774199,18147115886,406453582]
    | 3 => ![415824991450,124269774199,18147115886,431497043]
    | 4 => ![415824991450,124269774199,18147115886,431497043]
    | 5 => ![757225708551,114675975134,18117101748,586694986]
    | 7 => ![990923404820,114675975134,18117101748,586694986]
    | 9 => ![742206878597,114726487517,18117101748,594632611]
    | 10 => ![828842894051,114797023013,18117101748,586694986]
    | 12 => ![663612640659,114675975134,18594162786,667959727]
    | 13 => ![1054498868670,114675975134,18117101748,586694986]
    | 15 => ![853506491754,114675975134,18117101748,586694986]
    | 16 => ![663612584792,114675975134,18117101748,667959727]
    | 17 => ![835421972731,114692919356,18117101748,586694986]
    | 18 => ![663612640659,114675975134,20642054338,667959727]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124239176606,18141685911,135946600,2862858,100334165,3946129,[61152837, 61152837, 61152837, 61152837, 61152837, 106664081, 106664081, 132206956, 106664081, 106664081, 102949786, 94258742, 117158822, 117158822, 117158822, 117158822, 94258742, 94258742, 94258742, 94258742, 64796372, 115463910, 112196064, 148117535, 162860960],[6595610, 6595610, 6595610, 6595610, 6595610, 3699054, 3699054, 2944965, 3699054, 3699054, 3835580, 4206523, 3347662, 3347662, 3347662, 3347662, 4206523, 4206523, 4206523, 4206523, 6213965, 3395109, 3506743, 2601856, 2356380]⟩,
⟨66736,124239176606,18141685911,128310011,3035499,94698049,4184339,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 101742714, 93153572, 115785152, 115785152, 115785152, 115785152, 93153572, 93153572, 93153572, 93153572, 64411046, 115463910, 112196064, 148042798, 162860960],[6951416, 6951416, 6951416, 6951416, 6951416, 3746807, 3746807, 2944965, 3746807, 3746807, 3886597, 4262333, 3386116, 3386116, 3386116, 3386116, 4262333, 4262333, 4262333, 4262333, 6253516, 3395109, 3506743, 2603100, 2356380]⟩,
⟨66736,124239176606,18141685911,128310011,3035499,94698049,4184339,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 101742714, 93153572, 115785152, 115785152, 115785152, 115785152, 93153572, 93153572, 93153572, 93153572, 64411046, 115463910, 112196064, 148042798, 162860960],[6951416, 6951416, 6951416, 6951416, 6951416, 3746807, 3746807, 2944965, 3746807, 3746807, 3886597, 4262333, 3386116, 3386116, 3386116, 3386116, 4262333, 4262333, 4262333, 4262333, 6253516, 3395109, 3506743, 2603100, 2356380]⟩,
⟨53888,114647679500,11937705022,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 118912827, 118912828, 132206956, 118912828, 118912828, 115717154, 101767890, 131688332, 131688332, 131688332, 131688332, 101767891, 101767890, 101767890, 101767890, 68872021, 115463910, 112196064, 148908043, 162860960],[4246750, 4246750, 4246750, 4246750, 4246750, 3298561, 3298561, 2944965, 3298561, 3298561, 3388020, 3885533, 2956352, 2956352, 2956352, 2956352, 3885533, 3885533, 3885533, 3885533, 5835013, 3395109, 3506743, 2588694, 2356380]⟩,
⟨49888,114647679500,9859258230,0,0,0,0,[122306794, 122306794, 122306794, 122306794, 122306794, 118912828, 118912828, 132206956, 118912828, 118912828, 127115414, 101767890, 144659769, 144659769, 144659769, 144659769, 101767890, 101767890, 101767890, 101767890, 72510617, 115463910, 112196064, 149613781, 162860960],[3203551, 3203551, 3203551, 3203551, 3203551, 3298561, 3298561, 2944965, 3298561, 3298561, 3068941, 3885533, 2671554, 2671554, 2671554, 2671554, 3885533, 3885533, 3885533, 3885533, 5534399, 3395109, 3506743, 2576943, 2356380]⟩,
⟨53272,114698179763,12992437462,0,0,0,0,[91608441, 91608441, 91608441, 91608441, 91608441, 120359971, 120359971, 132206956, 120359971, 120359971, 114984637, 101767890, 130854713, 130854713, 130854713, 130854713, 101767890, 101767890, 101767890, 101767890, 68638184, 115463910, 112196064, 148862688, 162860960],[4340359, 4340359, 4340359, 4340359, 4340359, 3258050, 3258050, 2944965, 3258050, 3258050, 3409803, 3885533, 2974655, 2974655, 2974655, 2974655, 3885533, 3885533, 3885533, 3885533, 5856233, 3395109, 3506743, 2589449, 2356380]⟩,
⟨58946,114768698335,15490923832,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 122380763, 122380763, 132206956, 122380763, 122380763, 119210177, 101767890, 135663458, 135663458, 135663458, 135663458, 101767890, 101767890, 101767890, 101767890, 69987077, 115463910, 112196064, 149124318, 162860960],[3862973, 3862973, 3862973, 3862973, 3862973, 3201481, 3201481, 2944965, 3201481, 3201481, 3290237, 3885533, 2869075, 2869075, 2869075, 2869075, 3885533, 3885533, 3885533, 3885533, 5735247, 3395109, 3506743, 2585093, 2356380]⟩,
⟨51784,114647679500,10305076132,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 135690864, 115997570, 115997570, 111151309, 101767890, 126492312, 126492312, 126492312, 126492312, 101767891, 101767891, 101767891, 101767891, 67414494, 115463910, 112758912, 148625343, 163343103],[4875592, 4875592, 4875592, 4875592, 4875592, 3380170, 3380170, 2868473, 3380170, 3380170, 3543062, 3885533, 3086383, 3086383, 3086383, 3086383, 3885533, 3885533, 3885533, 3885533, 5967284, 3395109, 3487177, 2593401, 2348352]⟩,
⟨46746,114647679500,7814546874,0,0,0,0,[130153744, 130153744, 130153744, 130153744, 130153744, 118912828, 118912828, 132206956, 118912828, 118912828, 130216219, 101767890, 148188544, 148188544, 148188544, 148188544, 101767890, 101767890, 101767890, 101767890, 73500467, 115463910, 112196064, 149805771, 162860960],[2990045, 2990045, 2990045, 2990045, 2990045, 3298561, 3298561, 2944965, 3298561, 3298561, 2988674, 3885533, 2600673, 2600673, 2600673, 2600673, 3885533, 3885533, 3885533, 3885533, 5455617, 3395109, 3506743, 2573747, 2356380]⟩,
⟨49416,114647679500,9698249825,0,0,0,0,[105345816, 105345816, 105345816, 105345816, 105345816, 118912827, 118912827, 132206956, 118912827, 118912827, 120413106, 101767890, 137032414, 137032414, 137032414, 137032414, 101767890, 101767890, 101767890, 101767890, 70371080, 115463910, 112196064, 149198799, 162860960],[3744881, 3744881, 3744881, 3744881, 3744881, 3298561, 3298561, 2944965, 3298561, 3298561, 3256563, 3885533, 2839018, 2839018, 2839018, 2839018, 3885533, 3885533, 3885533, 3885533, 5704685, 3395109, 3506743, 2583853, 2356380]⟩,
⟨48940,114647679500,10354996534,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 132206956, 115997570, 115997570, 111151309, 101767890, 126492312, 126492312, 126492312, 126492312, 101767890, 101767890, 101767890, 101767890, 67414494, 115463910, 112196064, 148625343, 162860960],[4875592, 4875592, 4875592, 4875592, 4875592, 3380170, 3380170, 2944965, 3380170, 3380170, 3543062, 3885533, 3086383, 3086383, 3086383, 3086383, 3885533, 3885533, 3885533, 3885533, 5967284, 3395109, 3506743, 2593401, 2356380]⟩,
⟨54848,114664619657,12471272375,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 119398267, 119398268, 132206956, 119398268, 119398268, 119531070, 101767890, 136028640, 136028640, 136028640, 136028640, 101767890, 101767890, 101767890, 101767890, 70089513, 115463910, 112196064, 149144186, 162860960],[3828651, 3828651, 3828651, 3828651, 3828651, 3284972, 3284972, 2944965, 3284972, 3284972, 3281254, 3885533, 2861057, 2861057, 2861057, 2861057, 3885533, 3885533, 3885533, 3885533, 5727095, 3395109, 3506743, 2584762, 2356380]⟩,
⟨50132,114647679500,9832994658,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 150635389, 115997570, 115997570, 111151309, 101767890, 126492312, 126492312, 126492312, 126492312, 101767891, 101767891, 101767891, 101767891, 67414494, 115463910, 115173299, 148625343, 163343103],[4875592, 4875592, 4875592, 4875592, 4875592, 3380170, 3380170, 2559934, 3380170, 3380170, 3543062, 3885533, 3086383, 3086383, 3086383, 3086383, 3885533, 3885533, 3885533, 3885533, 5967284, 3395109, 3403244, 2593401, 2348352]⟩,
⟨63174,116947871823,21991898597,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 131479951, 131479951, 160318359, 131479951, 131479951, 124755985, 114224057, 141974693, 141974693, 141974693, 141974693, 114224057, 114224057, 114224057, 114224057, 71757431, 117751585, 116737647, 149467694, 164040275],[3370697, 3370697, 3370697, 3370697, 3370697, 2960927, 2960927, 2398714, 2960927, 2960927, 3134990, 3436243, 2730507, 2730507, 2730507, 2730507, 3436243, 3436243, 3436243, 3436243, 5594345, 3331069, 3359452, 2579376, 2336745]⟩]
private theorem success : checkAll pk1_26_26_18_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_26_18_0 lg mn ≤ 108788863948080769 := by decide +kernel
theorem cert : Cert pk1_26_26_18_0 ![5000000000000,1490000000000,0,0] 108788863948080769 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_26_18_0 108788863948080769 ≤ 111222855408571668 := by decide +kernel
end pk1_26_26_18_0_v

namespace pk1_26_26_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258692368015,0,0,418518808],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1071404737274,3105782857,0,28696640],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41488397087,8107875449,477995954],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2130427729738,417262243601,0,2188740356],
![3491344688469,0,58637477778,0],
![0,0,0,0],
![41655117377370,721338172341,61422439242,0],
![16137207159945,186752930180,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448724842781,131099053049,25994943226,382227085]
  | some i => match i.val with
    | 1 => ![440573157249,122827263871,18472664634,406453582]
    | 3 => ![415824991449,122827263871,18472664634,432160014]
    | 4 => ![415824991449,122827263871,18472664634,432160014]
    | 5 => ![1139671396571,120551447625,18442650497,647362178]
    | 7 => ![1311893053131,120410854130,18442650497,647362178]
    | 9 => ![1159761958409,120590370751,18442650497,647362178]
    | 10 => ![1205947964951,120679851672,18712822422,635946207]
    | 12 => ![1041359072815,120410854130,20255976225,647359253]
    | 13 => ![1376186096179,120410854130,18442650497,647362178]
    | 15 => ![1108946291155,120410854130,18442650497,647362178]
    | 16 => ![1104028870258,120482393096,18442650497,647362178]
    | 17 => ![1198202944252,120575748016,18442650497,647362178]
    | 18 => ![1007337217063,120410854130,24516158984,647359253]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,122797012397,18467156546,135946600,2862858,100334165,3946129,[67220893, 67220893, 67220893, 67220893, 67220893, 98281421, 98281421, 132901272, 98281421, 98281421, 86361838, 95481128, 98281421, 98281421, 98281421, 98281421, 95481128, 95481128, 95481128, 95481128, 60738826, 103358207, 100432974, 148117535, 162860960],[5984854, 5984854, 5984854, 5984854, 5984854, 4032888, 4032888, 2929721, 4032888, 4032888, 4610735, 4151242, 4032888, 4032888, 4032888, 4032888, 4151242, 4151242, 4151242, 4151242, 6643332, 3818318, 3941953, 2601856, 2356380]⟩,
⟨66736,122797012397,18467156546,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 96907750, 96907750, 131043724, 96907750, 96907750, 85154766, 95481128, 96907750, 96907750, 96907750, 96907750, 95481128, 95481128, 95481128, 95481128, 60353500, 103358207, 100432974, 148042798, 162860960],[6209301, 6209301, 6209301, 6209301, 6209301, 4090946, 4090946, 2970505, 4090946, 4090946, 4682512, 4151242, 4090946, 4090946, 4090946, 4090946, 4151242, 4151242, 4151242, 4151242, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,122797012397,18467156546,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 96907750, 96907750, 131043724, 96907750, 96907750, 85154766, 95481128, 96907750, 96907750, 96907750, 96907750, 95481128, 95481128, 95481128, 95481128, 60353501, 103358206, 100432974, 148042798, 162860960],[6209301, 6209301, 6209301, 6209301, 6209301, 4090946, 4090946, 2970505, 4090946, 4090946, 4682512, 4151242, 4090946, 4090946, 4090946, 4090946, 4151242, 4151242, 4151242, 4151242, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨53888,120521742216,10634636145,0,0,0,0,[109557461, 109557461, 109557461, 109557461, 109557461, 122726252, 122726253, 134582654, 122726253, 122726253, 107841997, 95481128, 122726252, 122726252, 122726252, 122726252, 95481128, 95481128, 95481128, 95481128, 67595805, 103358207, 100432974, 149447506, 162860960],[3598470, 3598470, 3598470, 3598470, 3598470, 3191809, 3191809, 2892805, 3191809, 3191809, 3658105, 4151242, 3191809, 3191809, 3191809, 3191809, 4151242, 4151242, 4151242, 4151242, 5950830, 3818318, 3941953, 2579712, 2356380]⟩,
⟨49888,120381182456,8617105491,0,0,0,0,[126113253, 126113253, 126113253, 126113253, 126113253, 118698348, 118698349, 134582654, 118698349, 118698349, 116241853, 95481128, 132285448, 132285448, 132285448, 132285448, 95481128, 95481128, 95481128, 95481128, 70277239, 103358207, 100432974, 149967594, 162860960],[3096995, 3096995, 3096995, 3096995, 3096995, 3304565, 3304565, 2892805, 3304565, 3304565, 3373332, 4151242, 2943242, 2943242, 2943242, 2943242, 4151242, 4151242, 4151242, 4151242, 5712153, 3818318, 3941953, 2571053, 2356380]⟩,
⟨53272,120560656003,11756551803,0,0,0,0,[111488763, 111488763, 111488763, 111488763, 111488763, 123841372, 123841373, 134582654, 123841373, 123841373, 108821875, 95481128, 123841372, 123841372, 123841372, 123841372, 95481128, 95481128, 95481128, 95481128, 67908605, 103358207, 100432974, 149508177, 162860960],[3531331, 3531331, 3531331, 3531331, 3531331, 3160593, 3160593, 2892805, 3160593, 3160593, 3624041, 4151242, 3160593, 3160593, 3160593, 3160593, 4151242, 4151242, 4151242, 4151242, 5922443, 3818318, 3941953, 2578702, 2356380]⟩,
⟨58946,120650115454,14189315384,0,0,0,0,[115928660, 115928660, 115928660, 115928660, 115928660, 126404937, 126404937, 136554239, 126404937, 126404937, 111074531, 96452737, 126404937, 126404937, 126404937, 126404937, 96452737, 96452737, 96452737, 96452737, 68627707, 103686006, 100751497, 149647653, 163161079],[3382099, 3382099, 3382099, 3382099, 3382099, 3088829, 3088829, 2849517, 3088829, 3088829, 3545731, 4110177, 3088829, 3088829, 3088829, 3088829, 4110177, 4110177, 4110177, 4110177, 5857184, 3804463, 3928490, 2576379, 2351383]⟩,
⟨51784,120381182456,9025809484,0,0,0,0,[100106606, 100106606, 100106606, 100106606, 100106606, 117269396, 117269396, 147817977, 117269396, 117269396, 103046950, 95481128, 117269396, 117269396, 117269396, 117269396, 95481128, 95481128, 95481128, 95481128, 66065112, 103949432, 102571228, 149150615, 163777844],[3955747, 3955747, 3955747, 3955747, 3955747, 3344567, 3344567, 2606843, 3344567, 3344567, 3831473, 4151242, 3344567, 3344567, 3344567, 3344567, 4151242, 4151242, 4151242, 4151242, 6089742, 3793424, 3851580, 2584655, 2341114]⟩,
⟨46746,120381182456,6578459610,0,0,0,0,[132293795, 132293795, 132293795, 132293795, 132293795, 118698349, 118698349, 134582654, 118698349, 118698349, 119377653, 95481128, 135854049, 135854049, 135854049, 135854049, 95481128, 95481129, 95481129, 95481129, 71278261, 103358207, 100432974, 150161751, 162860960],[2943059, 2943059, 2943059, 2943059, 2943059, 3304565, 3304565, 2892805, 3304565, 3304565, 3285549, 4151242, 2864890, 2864890, 2864890, 2864890, 4151242, 4151242, 4151242, 4151242, 5632482, 3818318, 3941953, 2567820, 2356380]⟩,
⟨49416,120381182456,8463258446,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 118698349, 118698349, 134582654, 118698349, 118698349, 106343425, 95481128, 121020849, 121020849, 121020849, 121020849, 95481128, 95481129, 95481129, 95481129, 67117425, 103358207, 100432974, 149354720, 162860960],[3701148, 3701148, 3701148, 3701148, 3701148, 3304565, 3304565, 2892805, 3304565, 3304565, 3710201, 4151242, 3239550, 3239550, 3239550, 3239550, 4151242, 4151242, 4151242, 4151242, 5994243, 3818318, 3941953, 2581257, 2356380]⟩,
⟨48940,120452704256,9147487432,0,0,0,0,[106131088, 106131088, 106131088, 106131088, 106131088, 120747889, 120747889, 134582654, 120747889, 120747889, 106103570, 95481129, 120747889, 120747889, 120747889, 120747889, 95481129, 95481129, 95481129, 95481129, 67040858, 103358207, 100432974, 149339870, 162860960],[3717582, 3717582, 3717582, 3717582, 3717582, 3247191, 3247191, 2892805, 3247191, 3247191, 3718539, 4151242, 3247191, 3247191, 3247191, 3247191, 4151242, 4151242, 4151242, 4151242, 6001192, 3818318, 3941953, 2581504, 2356380]⟩,
⟨54848,120546036776,11161020684,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 134582654, 123422442, 123422442, 110696776, 95481128, 125975045, 125975045, 125975045, 125975045, 95481128, 95481128, 95481128, 95481128, 68507118, 103358207, 100432974, 149624264, 162860960],[3402941, 3402941, 3402941, 3402941, 3402941, 3172320, 3172320, 2892805, 3172320, 3172320, 3558863, 4151242, 3100864, 3100864, 3100864, 3100864, 4151242, 4151242, 4151242, 4151242, 5868128, 3818318, 3941953, 2576769, 2356380]⟩,
⟨50132,120381182456,8582469443,0,0,0,0,[96836056, 96836056, 96836056, 96836056, 96836056, 115381004, 115381004, 156024223, 115381004, 115381004, 101387582, 95481128, 115381004, 115381004, 115381004, 115381004, 95481128, 95481128, 95481128, 95481128, 65535402, 103949432, 107593823, 149047873, 163692810],[4093976, 4093976, 4093976, 4093976, 4093976, 3397430, 3397430, 2470211, 3397430, 3397430, 3901606, 4151242, 3397430, 3397430, 3397430, 3397430, 4151242, 4151242, 4151242, 4151242, 6138108, 3793424, 3666733, 2586366, 2342530]⟩,
⟨72374,131066816822,25987547499,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 139880317, 139880317, 189153474, 139880317, 139880317, 122915615, 122521760, 139880317, 139880317, 139880317, 139880317, 122521760, 122521760, 122521760, 122521760, 72407663, 112481138, 109297709, 150380809, 164796014],[2789957, 2789957, 2789957, 2789957, 2789957, 2776490, 2776490, 2004136, 2776490, 2776490, 3186508, 3197534, 2776490, 2776490, 2776490, 2776490, 3197534, 3197534, 3197534, 3197534, 5542593, 3496833, 3607500, 2564173, 2324162]⟩]
private theorem success : checkAll pk1_26_26_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_26_24_0 lg mn ≤ 114501256815975910 := by decide +kernel
theorem cert : Cert pk1_26_26_24_0 ![5000000000000,1490000000000,0,0] 114501256815975910 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_26_24_0 114501256815975910 ≤ 117043088146528909 := by decide +kernel
end pk1_26_26_24_0_v

namespace pk1_26_26_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54884163482,0,0,520851954],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8848148218,0,0],
![1426237646216,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![189076658218,64444324919,10181563486,493492375],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2050932041217,267024636041,0,1789532853],
![4093671169650,133439473787,66866832610,0],
![0,0,0,104015625],
![42880160894602,700290843601,33501403269,0],
![16794677047302,201634978498,24120794363,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942548358127,116976719503,21998284756,461792035]
  | some i => match i.val with
    | 1 => ![440573141269,124269774199,18147115886,406453582]
    | 3 => ![415824980405,125146583258,18147115886,431497043]
    | 4 => ![415824980405,125146583258,18147115886,431497043]
    | 5 => ![757225692570,114675975134,18117101723,586694986]
    | 7 => ![990923388839,114675975134,18117101723,586694986]
    | 9 => ![742206862616,114726487517,18117101723,594632611]
    | 10 => ![828842878070,114797023013,18117101723,586694986]
    | 12 => ![663612629615,114675975134,18594178924,667959727]
    | 13 => ![1054498852690,114675975134,18117101723,586694986]
    | 15 => ![853506475774,114675975134,18117101723,586694986]
    | 16 => ![663612568811,114675975134,18117101723,667959727]
    | 17 => ![835421956750,114692919356,18117101723,586694986]
    | 18 => ![663612629615,114675975134,21015653234,667959727]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124239176606,18141685911,135946600,2862858,100334165,3946129,[61152837, 61152837, 61152837, 61152837, 61152837, 106664081, 106664081, 132206956, 106664081, 106664081, 102949786, 94258742, 117158822, 117158822, 117158822, 117158822, 94258742, 94258742, 94258742, 94258742, 64796372, 115463911, 112196064, 154422962, 169722927],[6595610, 6595610, 6595610, 6595610, 6595610, 3699054, 3699054, 2944965, 3699054, 3699054, 3835580, 4206523, 3347662, 3347662, 3347662, 3347662, 4206523, 4206523, 4206523, 4206523, 6213965, 3395109, 3506743, 2496871, 2242129]⟩,
⟨66736,124239176606,18141685911,128310011,3035499,94698049,4184339,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 101742714, 93153572, 115785152, 115785152, 115785152, 115785152, 93153572, 93153572, 93153572, 93153572, 64411046, 115463911, 112196064, 154348225, 169722927],[6951416, 6951416, 6951416, 6951416, 6951416, 3746807, 3746807, 2944965, 3746807, 3746807, 3886597, 4262333, 3386116, 3386116, 3386116, 3386116, 4262333, 4262333, 4262333, 4262333, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨66736,124239176606,18141685911,128310011,3035499,94698049,4184339,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 101742714, 93153572, 115785152, 115785152, 115785152, 115785152, 93153572, 93153572, 93153572, 93153572, 64411046, 115463910, 112196064, 154348225, 169722927],[6951416, 6951416, 6951416, 6951416, 6951416, 3746807, 3746807, 2944965, 3746807, 3746807, 3886597, 4262333, 3386116, 3386116, 3386116, 3386116, 4262333, 4262333, 4262333, 4262333, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨53888,114647679500,11937705022,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 118912827, 118912828, 132206956, 118912828, 118912828, 115717154, 101767891, 131688332, 131688332, 131688332, 131688332, 101767891, 101767891, 101767891, 101767891, 68872021, 115463911, 112196064, 155213470, 169722927],[4246750, 4246750, 4246750, 4246750, 4246750, 3298561, 3298561, 2944965, 3298561, 3298561, 3388020, 3885533, 2956352, 2956352, 2956352, 2956352, 3885533, 3885533, 3885533, 3885533, 5835013, 3395109, 3506743, 2483710, 2242129]⟩,
⟨49888,114647679500,9859258230,0,0,0,0,[122306794, 122306794, 122306794, 122306794, 122306794, 118912827, 118912827, 132206956, 118912827, 118912827, 127115414, 101767891, 144659769, 144659769, 144659769, 144659769, 101767891, 101767891, 101767891, 101767891, 72510617, 115463911, 112196064, 155919208, 169722927],[3203551, 3203551, 3203551, 3203551, 3203551, 3298561, 3298561, 2944965, 3298561, 3298561, 3068941, 3885533, 2671554, 2671554, 2671554, 2671554, 3885533, 3885533, 3885533, 3885533, 5534399, 3395109, 3506743, 2471959, 2242129]⟩,
⟨53272,114698179763,12992437462,0,0,0,0,[91608441, 91608441, 91608441, 91608441, 91608441, 120359971, 120359971, 132206956, 120359971, 120359971, 114984637, 101767890, 130854713, 130854713, 130854713, 130854713, 101767890, 101767890, 101767890, 101767890, 68638184, 115463910, 112196064, 155168115, 169722927],[4340359, 4340359, 4340359, 4340359, 4340359, 3258050, 3258050, 2944965, 3258050, 3258050, 3409803, 3885533, 2974655, 2974655, 2974655, 2974655, 3885533, 3885533, 3885533, 3885533, 5856233, 3395109, 3506743, 2484465, 2242129]⟩,
⟨58946,114768698335,15490923832,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 122380763, 122380763, 132206956, 122380763, 122380763, 119210177, 101767890, 135663458, 135663458, 135663458, 135663458, 101767890, 101767890, 101767890, 101767890, 69987077, 115463910, 112196064, 155429745, 169722927],[3862973, 3862973, 3862973, 3862973, 3862973, 3201481, 3201481, 2944965, 3201481, 3201481, 3290237, 3885533, 2869075, 2869075, 2869075, 2869075, 3885533, 3885533, 3885533, 3885533, 5735247, 3395109, 3506743, 2480109, 2242129]⟩,
⟨51784,114647679500,10305076132,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 135690864, 115997570, 115997570, 111151309, 101767890, 126492312, 126492312, 126492312, 126492312, 101767890, 101767890, 101767890, 101767890, 67414494, 115463910, 112758912, 154930770, 170205070],[4875592, 4875592, 4875592, 4875592, 4875592, 3380170, 3380170, 2868473, 3380170, 3380170, 3543062, 3885533, 3086383, 3086383, 3086383, 3086383, 3885533, 3885533, 3885533, 3885533, 5967284, 3395109, 3487177, 2488416, 2234102]⟩,
⟨46746,114647679500,7814546874,0,0,0,0,[130153744, 130153744, 130153744, 130153744, 130153744, 118912827, 118912827, 132206956, 118912827, 118912827, 130216219, 101767891, 148188544, 148188544, 148188544, 148188544, 101767891, 101767891, 101767891, 101767891, 73500467, 115463911, 112196064, 156111198, 169722927],[2990045, 2990045, 2990045, 2990045, 2990045, 3298561, 3298561, 2944965, 3298561, 3298561, 2988674, 3885533, 2600673, 2600673, 2600673, 2600673, 3885533, 3885533, 3885533, 3885533, 5455617, 3395109, 3506743, 2468762, 2242129]⟩,
⟨49416,114647679500,9698249825,0,0,0,0,[105345816, 105345816, 105345816, 105345816, 105345816, 118912827, 118912827, 132206956, 118912827, 118912827, 120413106, 101767890, 137032414, 137032414, 137032414, 137032414, 101767890, 101767890, 101767890, 101767890, 70371080, 115463910, 112196064, 155504226, 169722927],[3744881, 3744881, 3744881, 3744881, 3744881, 3298561, 3298561, 2944965, 3298561, 3298561, 3256563, 3885533, 2839018, 2839018, 2839018, 2839018, 3885533, 3885533, 3885533, 3885533, 5704685, 3395109, 3506743, 2478868, 2242129]⟩,
⟨48940,114647679500,10354996534,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 132206956, 115997570, 115997570, 111151309, 101767890, 126492312, 126492312, 126492312, 126492312, 101767890, 101767890, 101767890, 101767890, 67414494, 115463910, 112196064, 154930770, 169722927],[4875592, 4875592, 4875592, 4875592, 4875592, 3380170, 3380170, 2944965, 3380170, 3380170, 3543062, 3885533, 3086383, 3086383, 3086383, 3086383, 3885533, 3885533, 3885533, 3885533, 5967284, 3395109, 3506743, 2488416, 2242129]⟩,
⟨54848,114664619657,12471272375,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 119398267, 119398268, 132206956, 119398268, 119398268, 119531070, 101767890, 136028640, 136028640, 136028640, 136028640, 101767890, 101767890, 101767890, 101767890, 70089513, 115463910, 112196064, 155449613, 169722927],[3828651, 3828651, 3828651, 3828651, 3828651, 3284972, 3284972, 2944965, 3284972, 3284972, 3281254, 3885533, 2861057, 2861057, 2861057, 2861057, 3885533, 3885533, 3885533, 3885533, 5727095, 3395109, 3506743, 2479778, 2242129]⟩,
⟨50132,114647679500,9832994658,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 153361619, 115997570, 115997570, 111151309, 101767890, 126492312, 126492312, 126492312, 126492312, 101767890, 101767890, 101767891, 101767890, 67414494, 115463910, 115613739, 154930770, 170205070],[4875592, 4875592, 4875592, 4875592, 4875592, 3380170, 3380170, 2514543, 3380170, 3380170, 3543062, 3885533, 3086383, 3086383, 3086383, 3086383, 3885533, 3885533, 3885533, 3885533, 5967284, 3395109, 3390915, 2488416, 2234102]⟩,
⟨63174,116947871823,21991898597,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 131479951, 131479951, 160318359, 131479951, 131479951, 124755985, 114224057, 141974693, 141974693, 141974693, 141974693, 114224057, 114224057, 114224057, 114224057, 71757431, 117751585, 116737647, 155773121, 170902242],[3370697, 3370697, 3370697, 3370697, 3370697, 2960927, 2960927, 2398714, 2960927, 2960927, 3134990, 3436243, 2730507, 2730507, 2730507, 2730507, 3436243, 3436243, 3436243, 3436243, 5594345, 3331069, 3359452, 2474391, 2224533]⟩]
private theorem success : checkAll pk1_26_26_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_26_2_0 lg mn ≤ 110885937708542315 := by decide +kernel
theorem cert : Cert pk1_26_26_2_0 ![5000000000000,1490000000000,0,0] 110885937708542315 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_26_2_0 110885937708542315 ≤ 113319929169033214 := by decide +kernel
end pk1_26_26_2_0_v

namespace pk1_26_26_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258692368015,0,0,418518808],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,28662926],
![1071591657126,3044278905,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41501699195,0,25629937],
![0,0,8121235632,452314282],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2130240809886,321888983698,61105006019,2084474906],
![3491344688469,95366692632,0,0],
![43743093049890,0,0,0],
![0,705498288370,41304807070,0],
![16794677047302,202599381424,23827356442,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448724826800,131152947036,25984636188,382229687]
  | some i => match i.val with
    | 1 => ![440573141268,122886463003,18459304451,406453582]
    | 3 => ![415824980404,122886463003,18459304451,432160014]
    | 4 => ![415824980404,122886463003,18459304451,432160014]
    | 5 => ![1139484617938,120612951576,18429290288,647447660]
    | 7 => ![1311432753309,120472358082,18429290288,647447660]
    | 9 => ![1159574848637,120651874703,18429290288,647447660]
    | 10 => ![1205760855179,120741355624,18712822319,635466785]
    | 12 => ![1041172294182,120459055973,20255391833,647444703]
    | 13 => ![1376201974892,120459055973,18429290288,647447660]
    | 15 => ![1108946275175,120459055973,18429290288,647447660]
    | 16 => ![1104662655192,121722824538,18429290288,647447660]
    | 17 => ![1198202928271,120637251968,18429290288,647447660]
    | 18 => ![1007150364358,120459055973,21380517687,647444703]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,122856197325,18453799568,135946600,2862858,100334165,3946129,[67220893, 67220893, 67220893, 67220893, 67220893, 98291796, 98291796, 132915302, 98291796, 98291796, 86370955, 95481129, 98291796, 98291796, 98291796, 98291796, 95481129, 95481129, 95481129, 95481129, 60738826, 103705392, 103342097, 154422962, 169722927],[5984854, 5984854, 5984854, 5984854, 5984854, 4032450, 4032450, 2929413, 4032450, 4032450, 4610193, 4151242, 4032450, 4032450, 4032450, 4032450, 4151242, 4151242, 4151242, 4151242, 6643332, 3803644, 3818999, 2496871, 2242129]⟩,
⟨66736,122856197325,18453799568,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 96918125, 96918125, 131057753, 96918125, 96918125, 85163883, 95481129, 96918125, 96918125, 96918125, 96918125, 95481129, 95481129, 95481129, 95481129, 60353501, 103358206, 103342097, 154348225, 169722927],[6209301, 6209301, 6209301, 6209301, 6209301, 4090508, 4090508, 2970197, 4090508, 4090508, 4681970, 4151242, 4090508, 4090508, 4090508, 4090508, 4151242, 4151242, 4151242, 4151242, 6687748, 3818318, 3818999, 2498116, 2242129]⟩,
⟨66736,122856197325,18453799568,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 96918125, 96918125, 131057753, 96918125, 96918125, 85163883, 95481128, 96918125, 96918125, 96918125, 96918125, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 103342097, 154348225, 169722927],[6209301, 6209301, 6209301, 6209301, 6209301, 4090508, 4090508, 2970197, 4090508, 4090508, 4681970, 4151242, 4090508, 4090508, 4090508, 4090508, 4151242, 4151242, 4151242, 4151242, 6687748, 3818318, 3818999, 2498116, 2242129]⟩,
⟨53888,120583231410,10620995729,0,0,0,0,[109539492, 109539492, 109539492, 109539492, 109539492, 122726252, 122726252, 134485158, 122726252, 122726252, 107841997, 95481128, 122726252, 122726252, 122726252, 122726252, 95481128, 95481128, 95481128, 95481128, 67592895, 104230990, 103342097, 155752369, 169722927],[3599095, 3599095, 3599095, 3599095, 3599095, 3191809, 3191809, 2894946, 3191809, 3191809, 3658105, 4151242, 3191809, 3191809, 3191809, 3191809, 4151242, 4151242, 4151242, 4151242, 5951094, 3783636, 3818999, 2474737, 2242129]⟩,
⟨49888,120442671650,8603783972,0,0,0,0,[126068990, 126068990, 126068990, 126068990, 126068990, 118698348, 118698349, 134485158, 118698349, 118698349, 116228512, 95481128, 132270266, 132270266, 132270266, 132270266, 95481128, 95481128, 95481128, 95481128, 70270070, 103962303, 103342097, 156271631, 169722927],[3098234, 3098234, 3098234, 3098234, 3098234, 3304565, 3304565, 2894946, 3304565, 3304565, 3373705, 4151242, 2943575, 2943575, 2943575, 2943575, 4151242, 4151242, 4151242, 4151242, 5712724, 3792977, 3818999, 2466091, 2242129]⟩,
⟨53272,120622145197,11743589087,0,0,0,0,[111470794, 111470794, 111470794, 111470794, 111470794, 123841372, 123841372, 134485158, 123841372, 123841372, 108821875, 95481128, 123841372, 123841372, 123841372, 123841372, 95481128, 95481128, 95481128, 95481128, 67905695, 104305376, 103342097, 155813039, 169722927],[3531956, 3531956, 3531956, 3531956, 3531956, 3160593, 3160593, 2894946, 3160593, 3160593, 3624041, 4151242, 3160593, 3160593, 3160593, 3160593, 4151242, 4151242, 4151242, 4151242, 5922707, 3781050, 3818999, 2473727, 2242129]⟩,
⟨58946,120711604648,14175707294,0,0,0,0,[115910692, 115910692, 115910692, 115910692, 115910692, 126404937, 126404937, 136554239, 126404937, 126404937, 111074531, 96500784, 126404937, 126404937, 126404937, 126404937, 96500784, 96500784, 96500784, 96500784, 68624796, 104476383, 103676371, 155952515, 170037887],[3382602, 3382602, 3382602, 3382602, 3382602, 3088829, 3088829, 2849517, 3088829, 3088829, 3545731, 4108147, 3088829, 3088829, 3088829, 3088829, 4108147, 4108147, 4108147, 4108147, 5857448, 3775105, 3804871, 2471405, 2236885]⟩,
⟨51784,120429372733,9015057206,0,0,0,0,[100088637, 100088637, 100088637, 100088637, 100088637, 117269396, 117269396, 147813595, 117269396, 117269396, 103046950, 95481128, 117269396, 117269396, 117269396, 117269396, 95481129, 95481129, 95481129, 95481129, 66062201, 103936882, 105495394, 155455478, 170639344],[3956506, 3956506, 3956506, 3956506, 3956506, 3344567, 3344567, 2606916, 3344567, 3344567, 3831473, 4151242, 3344567, 3344567, 3344567, 3344567, 4151242, 4151242, 4151242, 4151242, 6090006, 3793860, 3739681, 2479680, 2227708]⟩,
⟨46746,120429372733,6568070257,0,0,0,0,[132295330, 132295330, 132295330, 132295330, 132295330, 118317253, 118317253, 134485158, 118317253, 118317253, 119387549, 95481128, 135865311, 135865311, 135865311, 135865311, 95481128, 95481128, 95481128, 95481128, 71278510, 103936882, 103342097, 156467226, 169722927],[2943025, 2943025, 2943025, 2943025, 2943025, 3315233, 3315233, 2894946, 3315233, 3315233, 3285272, 4151242, 2864643, 2864643, 2864643, 2864643, 4151242, 4151242, 4151242, 4151242, 5632462, 3793860, 3818999, 2462835, 2242129]⟩,
⟨49416,120429372733,8452878304,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 118317252, 118317253, 134485158, 118317253, 118317253, 106352542, 95481128, 121031224, 121031224, 121031224, 121031224, 95481128, 95481128, 95481128, 95481128, 67117425, 103936882, 103342097, 155660147, 169722927],[3701148, 3701148, 3701148, 3701148, 3701148, 3315233, 3315233, 2894946, 3315233, 3315233, 3709884, 4151242, 3239259, 3239259, 3239259, 3239259, 4151242, 4151242, 4151242, 4151242, 5994243, 3793860, 3818999, 2476272, 2242129]⟩,
⟨48940,121692838066,8889525937,0,0,0,0,[106192024, 106192024, 106192024, 106192024, 106192024, 120793448, 120793448, 134485158, 120793448, 120793448, 106143604, 95481128, 120793448, 120793448, 120793448, 120793448, 95481128, 95481128, 95481128, 95481128, 67050727, 106352061, 103342097, 155647211, 169722927],[3715464, 3715464, 3715464, 3715464, 3715464, 3245916, 3245916, 2894946, 3245916, 3245916, 3717147, 4151242, 3245916, 3245916, 3245916, 3245916, 4151242, 4151242, 4151242, 4151242, 6000296, 3709900, 3818999, 2476488, 2242129]⟩,
⟨54848,120607525971,11147322230,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 134485158, 123422442, 123422442, 110705893, 95481128, 125985420, 125985420, 125985420, 125985420, 95481128, 95481128, 95481128, 95481128, 68507118, 104277431, 103342097, 155929691, 169722927],[3402941, 3402941, 3402941, 3402941, 3402941, 3172320, 3172320, 2894946, 3172320, 3172320, 3558546, 4151242, 3100573, 3100573, 3100573, 3100573, 4151242, 4151242, 4151242, 4151242, 5868128, 3782022, 3818999, 2471785, 2242129]⟩,
⟨50132,120429372733,8571958738,0,0,0,0,[96818088, 96818088, 96818088, 96818088, 96818088, 115381004, 115381004, 156024223, 115381004, 115381004, 101387582, 95481128, 115381004, 115381004, 115381004, 115381004, 95481128, 95481128, 95481128, 95481128, 65532492, 103936882, 106821875, 155352736, 170554310],[4094736, 4094736, 4094736, 4094736, 4094736, 3397430, 3397430, 2470211, 3397430, 3397430, 3901606, 4151242, 3397430, 3397430, 3397430, 3397430, 4151242, 4151242, 4151242, 4151242, 6138407, 3793860, 3693568, 2481391, 2228735]⟩,
⟨72374,131120697878,25977242934,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 139890692, 139890692, 189167503, 139890692, 139890692, 122924732, 122532740, 139890692, 139890692, 139890692, 139890692, 122532740, 122532740, 122532740, 122532740, 72407663, 114219232, 112210432, 156686236, 171657981],[2789957, 2789957, 2789957, 2789957, 2789957, 2776263, 2776263, 2003967, 2776263, 2776263, 3186253, 3197226, 2776263, 2776263, 2776263, 2776263, 3197226, 3197226, 3197226, 3197226, 5542593, 3436411, 3506244, 2459188, 2215407]⟩]
private theorem success : checkAll pk1_26_26_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_26_8_0 lg mn ≤ 116590669386321482 := by decide +kernel
theorem cert : Cert pk1_26_26_8_0 ![5000000000000,1490000000000,0,0] 116590669386321482 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_26_8_0 116590669386321482 ≤ 119132500716874481 := by decide +kernel
end pk1_26_26_8_0_v

namespace pk1_26_2_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258692368015,0,0,418518808],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1104082055759,3899989485,0,22802862],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![788186488281,3950527569,11087539893,0],
![0,78425641053,0,477480596],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1736629833136,244149377874,75037468764,1503414005],
![6101699898751,182300689118,0,0],
![0,0,0,159057570],
![42442277363392,857874914103,53087202272,0],
![17341332898281,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448724879940,129772287961,26248682452,382227061]
  | some i => match i.val with
    | 1 => ![440573275634,121630128820,18742836577,406453582]
    | 3 => ![415824746646,121630128820,18742836577,432160014]
    | 4 => ![415824746646,121630128820,18742836577,432160014]
    | 5 => ![1106994342456,119757240996,18712821887,523188745]
    | 7 => ![1293861303666,119757240996,18712821887,523188745]
    | 9 => ![1127084573155,119796164122,18712821887,523188745]
    | 10 => ![1173270579696,119885645044,18712821887,523188745]
    | 12 => ![1010548542852,119757240996,20128461057,559090530]
    | 13 => ![1375863022456,119757240996,18712821887,523188745]
    | 15 => ![1108946409540,119757240996,18712821887,523188745]
    | 16 => ![1091210249223,119757240996,18712821887,523188745]
    | 17 => ![1198202731497,119781541387,18712821887,523188745]
    | 18 => ![1010548542852,119757240996,21749653650,559090530]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121600164590,18737263663,135946600,2862858,100334165,3946129,[67220893, 67220893, 67220893, 67220893, 67220893, 100095183, 100095183, 135353936, 100095183, 100095183, 126398273, 95676211, 143843649, 143843649, 143843649, 143843649, 95676211, 95676211, 95676211, 95676211, 67388104, 127199362, 123599381, 159667295, 175429710],[5984854, 5984854, 5984854, 5984854, 5984854, 3956230, 3956230, 2875871, 3956230, 3956230, 3089016, 4142997, 2689472, 2689472, 2689472, 2689472, 4142997, 4142997, 4142997, 4142997, 5969679, 3066591, 3167367, 2409554, 2169861]⟩,
⟨66736,121600164590,18737263663,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 133496387, 98721512, 98721512, 125191202, 94762528, 142469978, 142469978, 142469978, 142469978, 94762528, 94762528, 94762528, 94762528, 67002779, 127199362, 123599381, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 4014288, 4014288, 2916655, 4014288, 4014288, 3122806, 4181614, 2719632, 2719632, 2719632, 2719632, 4181614, 4181614, 4181614, 4181614, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨66736,121600164590,18737263663,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 133496387, 98721512, 98721512, 125191202, 94762528, 142469978, 142469978, 142469978, 142469978, 94762528, 94762528, 94762528, 94762528, 67002779, 127199362, 123599381, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 4014288, 4014288, 2916655, 4014288, 4014288, 3122806, 4181614, 2719632, 2719632, 2719632, 2719632, 4181614, 4181614, 4181614, 4181614, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨53888,119727726151,10810776181,0,0,0,0,[106416165, 106416165, 106416165, 106416165, 106416165, 122726252, 122726252, 136554239, 122726252, 122726252, 146284644, 107168382, 166474718, 166474718, 166474718, 166474718, 107168382, 107168382, 107168382, 107168382, 73736308, 127199362, 123599381, 160898585, 175429710],[3707672, 3707672, 3707672, 3707672, 3707672, 3191809, 3191809, 2849517, 3191809, 3191809, 2635878, 3681522, 2296212, 2296212, 2296212, 2296212, 3681522, 3681522, 3681522, 3681522, 5436847, 3066591, 3167367, 2389053, 2169861]⟩,
⟨49888,119727726151,8758675583,0,0,0,0,[124379841, 124379841, 124379841, 124379841, 124379841, 122726253, 122726253, 136554239, 122726253, 122726253, 155398813, 107168382, 176846817, 170456466, 170456466, 176846817, 107168382, 107168382, 107168382, 107168382, 76645768, 127199362, 123599381, 161462900, 175429710],[3145519, 3145519, 3145519, 3145519, 3145519, 3191809, 3191809, 2849517, 3191809, 3191809, 2480624, 3681522, 2152748, 2229916, 2229916, 2152748, 3681522, 3681522, 3681522, 3681522, 5224933, 3066591, 3167367, 2379658, 2169861]⟩,
⟨53272,119766639938,11923940638,0,0,0,0,[108347467, 108347467, 108347467, 108347467, 108347467, 123841372, 123841372, 136554239, 123841373, 123841373, 147264522, 107168382, 167589838, 167589838, 167589838, 167589838, 107168382, 107168382, 107168382, 107168382, 74049108, 127199362, 123599381, 160959255, 175429710],[3640533, 3640533, 3640533, 3640533, 3640533, 3160593, 3160593, 2849517, 3160593, 3160593, 2616058, 3681522, 2277645, 2277645, 2277645, 2277645, 3681522, 3681522, 3681522, 3681522, 5411951, 3066591, 3167367, 2388043, 2169861]⟩,
⟨58946,119856099389,14365038003,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 126404937, 126404937, 136554239, 126404937, 126404937, 149517178, 107168382, 170153403, 170153403, 170153403, 170153403, 107168382, 107168382, 107168382, 107168382, 74768209, 127199362, 123599381, 161098731, 175429710],[3486187, 3486187, 3486187, 3486187, 3486187, 3088829, 3088829, 2849517, 3088829, 3088829, 2578552, 3681522, 2234962, 2234962, 2234962, 2234962, 3681522, 3681522, 3681522, 3681522, 5354786, 3066591, 3167367, 2385721, 2169861]⟩,
⟨51784,119727726151,9171609506,0,0,0,0,[97144739, 97144739, 97144739, 97144739, 97144739, 117372997, 117372997, 146887212, 117372997, 117372997, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168382, 107168382, 107168382, 72234675, 127199363, 125268741, 160607330, 176269587],[4080930, 4080930, 4080930, 4080930, 4080930, 3341667, 3341667, 2622648, 3341667, 3341667, 2739159, 3681522, 2385342, 2385342, 2385342, 2385342, 3681522, 3681522, 3681522, 3681522, 5556361, 3066590, 3120636, 2393903, 2159719]⟩,
⟨46746,119727726151,6719338410,0,0,0,0,[132262741, 132262741, 132262741, 132262741, 132262741, 122726252, 122726252, 136554239, 122726252, 122726252, 159398333, 107168382, 170456466, 170456466, 181398347, 181398347, 107168382, 107168382, 107168382, 107168382, 77922510, 127199362, 123599381, 161710535, 175429710],[2943741, 2943741, 2943741, 2943741, 2943741, 3191809, 3191809, 2849517, 3191809, 3191809, 2414032, 3681522, 2229916, 2229916, 2097785, 2097785, 3681522, 3681522, 3681522, 3681522, 5136632, 3066591, 3167367, 2375534, 2169861]⟩,
⟨49416,119727726151,8604012346,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 122726252, 122726252, 136554239, 122726252, 122726252, 146379860, 107168382, 166583076, 166583076, 166583076, 166583076, 107168382, 107168382, 107168382, 107168382, 73766703, 127199362, 123599381, 160904480, 175429710],[3701148, 3701148, 3701148, 3701148, 3701148, 3191809, 3191809, 2849517, 3191809, 3191809, 2633788, 3681522, 2294407, 2294407, 2294407, 2294407, 3681522, 3681522, 3681522, 3681522, 5434427, 3066591, 3167367, 2388955, 2169861]⟩,
⟨48940,119727726151,9298290865,0,0,0,0,[104898824, 104898824, 104898824, 104898824, 104898824, 121850151, 121850151, 136554239, 121850151, 121850151, 145514796, 107168382, 165598617, 165598617, 165598617, 165598617, 107168382, 107168382, 107168382, 107168382, 73490554, 127199362, 123599381, 160850919, 175429710],[3760420, 3760420, 3760420, 3760420, 3760420, 3216335, 3216335, 2849517, 3216335, 3216335, 2652781, 3681522, 2310798, 2310798, 2310798, 2310798, 3681522, 3681522, 3681522, 3681522, 5456406, 3066591, 3167367, 2389847, 2169861]⟩,
⟨54848,119752020711,11337910177,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 136554239, 123422442, 123422442, 150733211, 107168382, 170456466, 171537273, 171537273, 171537273, 107168382, 107168382, 107168382, 107168382, 75156396, 127199362, 123599381, 161174023, 175429710],[3402941, 3402941, 3402941, 3402941, 3402941, 3172320, 3172320, 2849517, 3172320, 3172320, 2558305, 3681522, 2229916, 2216865, 2216865, 2216865, 3681522, 3681522, 3681522, 3681522, 5327939, 3066591, 3167367, 2384467, 2169861]⟩,
⟨50132,119727726151,8724993758,0,0,0,0,[97144739, 97144739, 97144739, 97144739, 97144739, 117372997, 117372997, 158717900, 117372997, 117372997, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168382, 107168382, 107168382, 72234675, 127199362, 127180066, 160607330, 176269587],[4080930, 4080930, 4080930, 4080930, 4080930, 3341667, 3341667, 2425361, 3341667, 3341667, 2739159, 3681522, 2385342, 2385342, 2385342, 2385342, 3681522, 3681522, 3681522, 3681522, 5556361, 3066591, 3067131, 2393903, 2159719]⟩,
⟨72374,129740370081,26241225842,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 141694079, 141694079, 191305091, 141694079, 141694079, 162952050, 123345315, 185442545, 185442545, 185442545, 185442545, 123345315, 123345315, 123345315, 123345315, 79056941, 136302356, 132444742, 161930568, 177364765],[2789957, 2789957, 2789957, 2789957, 2789957, 2736668, 2736668, 1978154, 2736668, 2736668, 2354863, 3174479, 2048949, 2048949, 2048949, 2048949, 3174479, 3174479, 3174479, 3174479, 5058174, 2855048, 2939745, 2371871, 2146493]⟩]
private theorem success : checkAll pk1_26_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_2_0_0 lg mn ≤ 122698014759096220 := by decide +kernel
theorem cert : Cert pk1_26_2_0_0 ![5000000000000,1490000000000,0,0] 122698014759096220 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_2_0_0 122698014759096220 ≤ 125239846089649219 := by decide +kernel
end pk1_26_2_0_0_v

namespace pk1_2_2_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258692368015,0,0,418518808],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1104082055759,3899989485,0,22802862],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1669905700365,103591026481,13028992277,446184553],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1069042239829,471510804249,86791397362,496220489],
![9771123378534,0,0,764422713],
![0,0,0,140344923],
![40830829859250,559151903990,20403868921,0],
![18056788425802,232447414993,25709969394,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448725001136,128603475683,26472213750,382227251]
  | some i => match i.val with
    | 1 => ![440573087070,121630128820,18742836577,406453582]
    | 3 => ![415824867842,121630128820,18742836577,432160014]
    | 4 => ![415824867842,121630128820,18742836577,432160014]
    | 5 => ![1106994153893,119757240996,18712822159,507953970]
    | 7 => ![1293861446242,119757240996,18712822159,487009404]
    | 9 => ![1127084715731,119796164122,18712822159,498756049]
    | 10 => ![1173270722273,119885645044,18712822159,487009404]
    | 12 => ![1010548263952,119757240996,20128478353,559090530]
    | 13 => ![1375863165032,119757240996,18712822159,487009404]
    | 15 => ![1108946552116,119757240996,18712822159,507060242]
    | 16 => ![1091210060659,119757240996,18712822159,515180536]
    | 17 => ![1198202874073,119781541387,18712822159,487009404]
    | 18 => ![1010548263952,119757240996,20136429413,559090530]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121600164590,18737263663,135946600,2862858,100334165,3946129,[67220893, 67220893, 67220893, 67220893, 67220893, 100095183, 100095183, 135353936, 100095183, 100095183, 169402842, 104761342, 192783669, 192783669, 192783669, 192783669, 104761342, 104761342, 104761342, 104761342, 70722064, 143815982, 139745719, 166528777, 182896826],[5984854, 5984854, 5984854, 5984854, 5984854, 3956230, 3956230, 2875871, 3956230, 3956230, 2247459, 3765199, 1960299, 1960299, 1960299, 1960299, 3765199, 3765199, 3765199, 3765199, 5676750, 2690080, 2779446, 2295311, 2079690]⟩,
⟨66736,121600164590,18737263663,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 133496387, 98721512, 98721512, 168195770, 104014871, 191409999, 191409999, 191409999, 191409999, 104014871, 104014871, 104014871, 104014871, 70336738, 143815982, 139745719, 166454040, 182896826],[6209301, 6209301, 6209301, 6209301, 6209301, 4014288, 4014288, 2916655, 4014288, 4014288, 2267556, 3791149, 1976887, 1976887, 1976887, 1976887, 3791149, 3791149, 3791149, 3791149, 5707418, 2690080, 2779446, 2296556, 2079690]⟩,
⟨66736,121600164590,18737263663,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 133496387, 98721512, 98721512, 168195770, 104014871, 191409999, 191409999, 191409999, 191409999, 104014871, 104014871, 104014871, 104014871, 70336738, 143815982, 139745719, 166454040, 182896826],[6209301, 6209301, 6209301, 6209301, 6209301, 4014288, 4014288, 2916655, 4014288, 4014288, 2267556, 3791149, 1976887, 1976887, 1976887, 1976887, 3791149, 3791149, 3791149, 3791149, 5707418, 2690080, 2779446, 2296556, 2079690]⟩,
⟨53888,119727726151,10810776181,0,0,0,0,[106416165, 106416165, 106416165, 106416165, 106416165, 122726252, 122726252, 136554239, 122726253, 122726252, 189289213, 114150348, 170456466, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 77070268, 143815982, 139745719, 167760067, 182896826],[3707672, 3707672, 3707672, 3707672, 3707672, 3191809, 3191809, 2849517, 3191809, 3191809, 2002497, 3438806, 2229916, 1743215, 1743215, 2229916, 3438806, 3438806, 3438806, 3438806, 5195574, 2690080, 2779446, 2274811, 2079690]⟩,
⟨49888,119727726151,8758675583,0,0,0,0,[124379841, 124379841, 124379841, 124379841, 124379841, 122726253, 122726253, 136554239, 122726253, 122726253, 198403381, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 79979728, 143815982, 139745719, 168324383, 182896826],[3145519, 3145519, 3145519, 3145519, 3145519, 3191809, 3191809, 2849517, 3191809, 3191809, 1892437, 3438806, 1743215, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 4994353, 2690080, 2779446, 2265415, 2079690]⟩,
⟨53272,119766639938,11923940638,0,0,0,0,[108347467, 108347467, 108347467, 108347467, 108347467, 123841372, 123841372, 136554239, 123841373, 123841372, 190269091, 114150348, 170456466, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 77383068, 143815982, 139745719, 167820738, 182896826],[3640533, 3640533, 3640533, 3640533, 3640533, 3160593, 3160593, 2849517, 3160593, 3160593, 1990665, 3438806, 2229916, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 5173941, 2690080, 2779446, 2273801, 2079690]⟩,
⟨58946,119856099389,14365038003,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 126404937, 126404937, 136554239, 126404937, 126404937, 170456466, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 78102169, 143815982, 139745719, 167960214, 182896826],[3486187, 3486187, 3486187, 3486187, 3486187, 3088829, 3088829, 2849517, 3088829, 3088829, 2229916, 3438806, 1743215, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 5124207, 2690080, 2779446, 2271478, 2079690]⟩,
⟨51784,119727726151,9171609506,0,0,0,0,[97144739, 97144739, 97144739, 97144739, 97144739, 117372997, 117372997, 146887212, 117372997, 117372997, 184585201, 114150348, 210061484, 210061484, 170456466, 210061484, 114150348, 114150348, 114150348, 114150348, 75568635, 143815983, 141415079, 167468812, 183736702],[4080930, 4080930, 4080930, 4080930, 4080930, 3341667, 3341667, 2622648, 3341667, 3341667, 2059302, 3438806, 1779080, 1779080, 2229916, 1779080, 3438806, 3438806, 3438806, 3438806, 5299428, 2690080, 2742793, 2279660, 2069548]⟩,
⟨46746,119727726151,6719338410,0,0,0,0,[132262741, 132262741, 132262741, 132262741, 132262741, 122726253, 122726253, 136554239, 122726253, 122726253, 202402902, 114150348, 214417546, 170456466, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 81256470, 143815982, 139745719, 168572018, 182896826],[2943741, 2943741, 2943741, 2943741, 2943741, 3191809, 3191809, 2849517, 3191809, 3191809, 1844140, 3438806, 1743215, 2229916, 1743215, 2229916, 3438806, 3438806, 3438806, 3438806, 4914319, 2690080, 2779446, 2261292, 2079690]⟩,
⟨49416,119727726151,8604012346,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 122726253, 122726253, 136554239, 122726253, 122726253, 189384429, 114150348, 170456466, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 77100663, 143815982, 139745719, 167765963, 182896826],[3701148, 3701148, 3701148, 3701148, 3701148, 3191809, 3191809, 2849517, 3191809, 3191809, 2001348, 3438806, 2229916, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 5193472, 2690080, 2779446, 2274713, 2079690]⟩,
⟨48940,119727726151,9298290865,0,0,0,0,[104898824, 104898824, 104898824, 104898824, 104898824, 121850151, 121850151, 136554239, 121850151, 121850151, 188519365, 114150348, 170456466, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 76824514, 143815982, 139745719, 167712401, 182896826],[3760420, 3760420, 3760420, 3760420, 3760420, 3216335, 3216335, 2849517, 3216335, 3216335, 2011794, 3438806, 2229916, 1743215, 1743215, 2229916, 3438806, 3438806, 3438806, 3438806, 5212571, 2690080, 2779446, 2275604, 2079690]⟩,
⟨54848,119752020711,11337910177,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 136554239, 123422442, 123422442, 170456466, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 78490356, 143815982, 139745719, 168035506, 182896826],[3402941, 3402941, 3402941, 3402941, 3402941, 3172320, 3172320, 2849517, 3172320, 3172320, 2229916, 3438806, 1743215, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 5097360, 2690080, 2779446, 2270225, 2079690]⟩,
⟨50132,119727726151,8724993758,0,0,0,0,[97144739, 97144739, 97144739, 97144739, 97144739, 117372997, 117372997, 146945236, 117372997, 117372997, 170456466, 114150348, 210061484, 210061484, 210061484, 210061484, 114150348, 114150348, 114150348, 114150348, 75568635, 143815983, 141424453, 167468812, 183736702],[4080930, 4080930, 4080930, 4080930, 4080930, 3341667, 3341667, 2621374, 3341667, 3341667, 2229916, 3438806, 1779080, 1779080, 1779080, 1779080, 3438806, 3438806, 3438806, 3438806, 5299428, 2690080, 2742588, 2279660, 2069548]⟩,
⟨72374,128571838251,26464703506,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 141694079, 141694079, 191606137, 141694079, 141694079, 170456466, 127366765, 234382566, 234382566, 234382566, 170456466, 127366765, 127366765, 127366765, 127366765, 82390901, 151608410, 148854615, 168792051, 184831881],[2789957, 2789957, 2789957, 2789957, 2789957, 2736668, 2736668, 1974519, 2736668, 2736668, 2229916, 3061904, 1578834, 1578834, 1578834, 2229916, 3061904, 3061904, 3061904, 3061904, 4846862, 2543733, 2589583, 2257628, 2056323]⟩]
private theorem success : checkAll pk1_2_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_2_2_0_0 lg mn ≤ 128009493528168332 := by decide +kernel
theorem cert : Cert pk1_2_2_0_0 ![5000000000000,1490000000000,0,0] 128009493528168332 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_2_2_0_0 128009493528168332 ≤ 130551324858721331 := by decide +kernel
end pk1_2_2_0_0_v

namespace pk1_2_2_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54884163482,0,0,520851954],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1426237646216,3184919878,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1694685831206,103724133612,8325844437,0],
![0,0,5298868532,426804553],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![925914723063,205099111751,86791397362,1400988123],
![9771123378534,266411692499,0,0],
![0,0,0,0],
![40830829859250,791599318983,20111274776,0],
![18056788425802,0,26002563538,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942548245565,121033022740,21216627934,461791534]
  | some i => match i.val with
    | 1 => ![440573087071,124269774199,18147115886,406453582]
    | 3 => ![415824867843,124269774199,18147115886,431497043]
    | 4 => ![415824867843,124269774199,18147115886,431497043]
    | 5 => ![757225638372,120339203472,18117101469,581807978]
    | 7 => ![990923334641,120339203472,18117101469,529191482]
    | 9 => ![742206808418,120389715856,18117101469,594632611]
    | 10 => ![828842823872,120460251352,18117101469,529230380]
    | 12 => ![663612517053,120339203472,18594210289,667959727]
    | 13 => ![1054498798492,120339203472,18117101469,529191482]
    | 15 => ![853506421576,120339203472,18117101469,529191482]
    | 16 => ![663612514613,120339203472,18117101469,667959727]
    | 17 => ![835422233692,120356147696,18117101469,529191482]
    | 18 => ![663612517053,120339203472,20136429197,667959727]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124239176606,18141685911,135946600,2862858,100334165,3946129,[61152837, 61152837, 61152837, 61152837, 61152837, 106664081, 106664081, 132206956, 106664081, 106664081, 176383678, 109078400, 200727994, 200727994, 200727994, 200727994, 109078400, 109078400, 109078400, 109078400, 70722064, 143815982, 139745719, 166528777, 182896826],[6595610, 6595610, 6595610, 6595610, 6595610, 3699054, 3699054, 2944965, 3699054, 3699054, 2158341, 3615124, 1864366, 1864366, 1864366, 1864366, 3615124, 3615124, 3615124, 3615124, 5676750, 2690080, 2779446, 2295311, 2079690]⟩,
⟨66736,124239176606,18141685911,128310011,3035499,94698049,4184339,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 175176606, 108331928, 199354323, 199354323, 199354323, 199354323, 108331928, 108331928, 108331928, 108331928, 70336738, 143815982, 139745719, 166454040, 182896826],[6951416, 6951416, 6951416, 6951416, 6951416, 3746807, 3746807, 2944965, 3746807, 3746807, 2172917, 3641074, 1880954, 1880954, 1880954, 1880954, 3641074, 3641074, 3641074, 3641074, 5707418, 2690080, 2779446, 2296556, 2079690]⟩,
⟨66736,124239176606,18141685911,128310011,3035499,94698049,4184339,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 175176606, 108331928, 199354323, 199354323, 199354323, 199354323, 108331928, 108331928, 108331928, 108331928, 70336738, 143815982, 139745719, 166454040, 182896826],[6951416, 6951416, 6951416, 6951416, 6951416, 3746807, 3746807, 2944965, 3746807, 3746807, 2172917, 3641074, 1880954, 1880954, 1880954, 1880954, 3641074, 3641074, 3641074, 3641074, 5707418, 2690080, 2779446, 2296556, 2079690]⟩,
⟨53888,120309548990,10681707891,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 118912827, 118912828, 132206956, 118912828, 118912828, 189151046, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 74797713, 143815982, 139745719, 167319285, 182896826],[4246750, 4246750, 4246750, 4246750, 4246750, 3298561, 3298561, 2944965, 3298561, 3298561, 2004166, 3438806, 1743215, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 5352746, 2690080, 2779446, 2282150, 2079690]⟩,
⟨49888,120309548990,8632624748,0,0,0,0,[122306794, 122306794, 122306794, 122306794, 122306794, 118912828, 118912828, 132206956, 118912828, 118912828, 170456466, 114150348, 214417546, 170456466, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 78436309, 143815982, 139745719, 168025023, 182896826],[3203551, 3203551, 3203551, 3203551, 3203551, 3298561, 3298561, 2944965, 3298561, 3298561, 2229916, 3438806, 1743215, 2229916, 1743215, 2229916, 3438806, 3438806, 3438806, 3438806, 5101098, 2690080, 2779446, 2270399, 2079690]⟩,
⟨53272,120360049253,11798842295,0,0,0,0,[91608441, 91608441, 91608441, 91608441, 91608441, 120359971, 120359971, 132206956, 120359971, 120359971, 188418529, 114150348, 214417546, 170456466, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 74563876, 143815982, 139745719, 167273930, 182896826],[4340359, 4340359, 4340359, 4340359, 4340359, 3258050, 3258050, 2944965, 3258050, 3258050, 2013011, 3438806, 1743215, 2229916, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 5370981, 2690080, 2779446, 2282905, 2079690]⟩,
⟨58946,120430567825,14237903172,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 122380763, 122380764, 132206956, 122380764, 122380764, 192644069, 114150348, 214417546, 214417546, 170456466, 214417546, 114150348, 114150348, 114150348, 114150348, 75912769, 143815982, 139745719, 167535560, 182896826],[3862973, 3862973, 3862973, 3862973, 3862973, 3201481, 3201481, 2944965, 3201481, 3201481, 1961985, 3438806, 1743215, 1743215, 2229916, 1743215, 3438806, 3438806, 3438806, 3438806, 5275628, 2690080, 2779446, 2278549, 2079690]⟩,
⟨51784,120309548990,9041792436,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 135690864, 115997570, 115997570, 170456466, 114150348, 210061484, 170456466, 170456466, 210061484, 114150348, 114150348, 114150348, 114150348, 73340186, 143815982, 140308567, 167036585, 183378969],[4875592, 4875592, 4875592, 4875592, 4875592, 3380170, 3380170, 2868473, 3380170, 3380170, 2229916, 3438806, 1779080, 2229916, 2229916, 1779080, 3438806, 3438806, 3438806, 3438806, 5468374, 2690080, 2767088, 2286857, 2073868]⟩,
⟨46746,120309548990,6593903086,0,0,0,0,[130153744, 130153744, 130153744, 130153744, 130153744, 118912828, 118912828, 132206956, 118912828, 118912828, 192964961, 114150348, 214417546, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 79426159, 143815982, 139745719, 168217013, 182896826],[2990045, 2990045, 2990045, 2990045, 2990045, 3298561, 3298561, 2944965, 3298561, 3298561, 1958110, 3438806, 1743215, 1743215, 1743215, 2229916, 3438806, 3438806, 3438806, 3438806, 5032639, 2690080, 2779446, 2267203, 2079690]⟩,
⟨49416,120309548990,8478688230,0,0,0,0,[105345816, 105345816, 105345816, 105345816, 105345816, 118912828, 118912828, 132206956, 118912828, 118912828, 170456466, 114150348, 214417546, 214417546, 170456466, 214417546, 114150348, 114150348, 114150348, 114150348, 76296772, 143815982, 139745719, 167610041, 182896826],[3744881, 3744881, 3744881, 3744881, 3744881, 3298561, 3298561, 2944965, 3298561, 3298561, 2229916, 3438806, 1743215, 1743215, 2229916, 1743215, 3438806, 3438806, 3438806, 3438806, 5249070, 2690080, 2779446, 2277309, 2079690]⟩,
⟨48940,120309548990,9177265304,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 132206956, 115997570, 115997570, 184585201, 114150348, 210061484, 210061484, 210061484, 210061484, 114150348, 114150348, 114150348, 114150348, 73340186, 143815982, 139745719, 167036585, 182896826],[4875592, 4875592, 4875592, 4875592, 4875592, 3380170, 3380170, 2944965, 3380170, 3380170, 2059302, 3438806, 1779080, 1779080, 1779080, 1779080, 3438806, 3438806, 3438806, 3438806, 5468374, 2690080, 2779446, 2286857, 2079690]⟩,
⟨54848,120326489148,11209931116,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 119398267, 119398268, 132206956, 119398268, 119398268, 192964961, 114150348, 170456466, 170456466, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 76015205, 143815982, 139745719, 167555429, 182896826],[3828651, 3828651, 3828651, 3828651, 3828651, 3284972, 3284972, 2944965, 3284972, 3284972, 1958110, 3438806, 2229916, 2229916, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 5268543, 2690080, 2779446, 2278218, 2079690]⟩,
⟨50132,120309548990,8598093304,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 146945236, 115997570, 115997570, 184585201, 114150348, 210061484, 210061484, 210061484, 170456466, 114150348, 114150348, 114150348, 114150348, 73340186, 143815982, 142126785, 167036585, 183378969],[4875592, 4875592, 4875592, 4875592, 4875592, 3380170, 3380170, 2621374, 3380170, 3380170, 2059302, 3438806, 1779080, 1779080, 1779080, 2229916, 3438806, 3438806, 3438806, 3438806, 5468374, 2690080, 2727167, 2286857, 2073868]⟩,
⟨63174,121003201781,21210429328,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 131479951, 131479951, 154614204, 131479951, 131479951, 170456466, 122563691, 225543865, 225543865, 170456466, 225543865, 122563691, 122563691, 122563691, 122563691, 77683123, 144662271, 143365758, 167878936, 184076141],[3370697, 3370697, 3370697, 3370697, 3370697, 2960927, 2960927, 2493687, 2960927, 2960927, 2229916, 3196360, 1651607, 1651607, 2229916, 1651607, 3196360, 3196360, 3196360, 3196360, 5153189, 2671499, 2699965, 2272832, 2065449]⟩]
private theorem success : checkAll pk1_2_2_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_2_2_2_0 lg mn ≤ 120070064777726092 := by decide +kernel
theorem cert : Cert pk1_2_2_2_0 ![5000000000000,1490000000000,0,0] 120070064777726092 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_2_2_2_0 120070064777726092 ≤ 122504056238216991 := by decide +kernel
end pk1_2_2_2_0_v

namespace pk1_30_10_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258692368015,0,0,418518808],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,45535466],
![543941864455,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![698783207512,14646040209,330023324,479307083],
![0,60794774862,9765382430,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2219713069152,439170900424,0,1634499102],
![5634206682068,0,71170852851,0],
![14859265064,0,0,106959996],
![43061371551066,863387644523,59474642602,0],
![17341332898281,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448724879941,119220585640,28266658960,382227101]
  | some i => match i.val with
    | 1 => ![440573275635,128403773400,17214146299,406453582]
    | 3 => ![415824746647,128403773400,17214146299,432160014]
    | 4 => ![415824746647,128403773400,17214146299,432160014]
    | 5 => ![1118849797204,112359020177,17184131610,598407809]
    | 7 => ![1263414024253,112359020177,17184131610,598407809]
    | 9 => ![1135346502543,112386871893,17184131610,598407809]
    | 10 => ![1173270579697,112541526133,17184131610,598407809]
    | 12 => ![1045320943633,112359020177,18532236431,598405067]
    | 13 => ![1377690912245,112359020177,17184131610,598407809]
    | 15 => ![1108946409541,112359020177,17184131610,598407809]
    | 16 => ![1163740717339,112460935846,17184131610,598407809]
    | 17 => ![1198202731498,112376408492,17184131610,598407809]
    | 18 => ![1067860694469,112592673998,20329902007,538733710]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128372183885,17208940183,135946600,2862858,100334165,3946129,[67220893, 67220893, 67220893, 67220893, 67220893, 84037095, 84037095, 93311459, 84037095, 84037095, 94717737, 86721645, 131272764, 131272764, 131272764, 131272764, 86721645, 86721645, 86721645, 86721645, 64796372, 119449475, 116068829, 159667295, 175429710],[5984854, 5984854, 5984854, 5984854, 5984854, 4748973, 4748973, 4254360, 4748973, 4748973, 4183507, 4589340, 2965476, 2965476, 2965476, 2965476, 4589340, 4589340, 4589340, 4589340, 6213965, 3283538, 3378175, 2409554, 2169861]⟩,
⟨66736,128372183885,17208940183,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449474, 116068829, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 4848451, 4848451, 4348163, 4848451, 4848451, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨66736,128372183885,17208940183,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449474, 116068829, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 4848451, 4848451, 4348163, 4848451, 4848451, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨53888,112331280479,12451561890,0,0,0,0,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 124804219, 112399742, 112399742, 115182346, 98102844, 159635411, 159635411, 159635411, 159635411, 98102844, 98102844, 98102844, 98102844, 71329163, 119449475, 116068829, 160934387, 175429710],[3668053, 3668053, 3668053, 3668053, 3668053, 3499663, 3499663, 3133639, 3499663, 3499663, 3402991, 4040436, 2410085, 2410085, 2410085, 2410085, 4040436, 4040436, 4040436, 4040436, 5628431, 3283538, 3378175, 2388457, 2169861]⟩,
⟨49888,112331280479,10361101764,0,0,0,0,[121452922, 121452922, 121452922, 121452922, 121452922, 112399742, 112399742, 125398593, 112399742, 112399742, 122233256, 98102844, 169407524, 169407524, 169407524, 169407524, 98102844, 98102844, 98102844, 98102844, 73579981, 119449475, 116068829, 161370953, 175429710],[3227455, 3227455, 3227455, 3227455, 3227455, 3499663, 3499663, 3117001, 3499663, 3499663, 3205610, 4040436, 2247381, 2247381, 2247381, 2247381, 4040436, 4040436, 4040436, 4040436, 5449289, 3283538, 3378175, 2381188, 2169861]⟩,
⟨53272,112359125512,13485540288,0,0,0,0,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 125398593, 113514862, 113514862, 115986943, 98102844, 160750531, 160750531, 160750531, 160750531, 98102844, 98102844, 98102844, 98102844, 71586010, 119449475, 116068829, 160984205, 175429710],[3612924, 3612924, 3612924, 3612924, 3612924, 3460897, 3460897, 3117001, 3460897, 3460897, 3380467, 4040436, 2391518, 2391518, 2391518, 2391518, 4040436, 4040436, 4040436, 4040436, 5607989, 3283538, 3378175, 2387628, 2169861]⟩,
⟨58946,112513742644,15989965019,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 125398593, 116078427, 116078427, 117836642, 98102844, 163314096, 163314096, 163314096, 163314096, 98102844, 98102844, 98102844, 98102844, 72176477, 119449475, 116068829, 161098731, 175429710],[3486187, 3486187, 3486187, 3486187, 3486187, 3377906, 3377906, 3117001, 3377906, 3377906, 3328688, 4040436, 2348835, 2348835, 2348835, 2348835, 4040436, 4040436, 4040436, 4040436, 5560993, 3283538, 3378175, 2385721, 2169861]⟩,
⟨51784,112331280479,10821914099,0,0,0,0,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 111596082, 98102844, 154665077, 154665077, 154665077, 154665077, 98102844, 98102844, 98102844, 98102844, 70184342, 119449474, 117658569, 160712339, 176356497],[3939650, 3939650, 3939650, 3939650, 3939650, 3672448, 3672448, 3288133, 3672448, 3672448, 3527600, 4040436, 2492840, 2492840, 2492840, 2492840, 4040436, 4040436, 4040436, 4040436, 5719547, 3283538, 3333672, 2392154, 2158669]⟩,
⟨46746,112331280479,8313939889,0,0,0,0,[125398593, 125398593, 125398593, 125398593, 125398593, 112399742, 112399742, 125398593, 112399742, 112399742, 127806945, 98102844, 177132302, 177132302, 177132302, 177132302, 98102844, 98102844, 98102844, 98102844, 75359236, 119449474, 116068829, 161716055, 175429710],[3117001, 3117001, 3117001, 3117001, 3117001, 3499663, 3499663, 3117001, 3499663, 3499663, 3049582, 4040436, 2149301, 2149301, 2149301, 2149301, 4040436, 4040436, 4040436, 4040436, 5313911, 3283538, 3378175, 2375443, 2169861]⟩,
⟨49416,112331280479,10197200090,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 124060902, 111730305, 111730305, 114699324, 98102844, 158965974, 158965974, 158965974, 158965974, 98102844, 98102844, 98102844, 98102844, 71174971, 119449475, 116068829, 160904480, 175429710],[3701148, 3701148, 3701148, 3701148, 3701148, 3522934, 3522934, 3154448, 3522934, 3522934, 3419721, 4040436, 2421231, 2421231, 2421231, 2421231, 4040436, 4040436, 4040436, 4040436, 5640703, 3283538, 3378175, 2388955, 2169861]⟩,
⟨48940,112433171694,10815638555,0,0,0,0,[111871235, 111871235, 111871235, 111871235, 111871235, 115434225, 115434225, 125398593, 115434225, 115434225, 117371828, 98102844, 162669894, 162669894, 162669894, 162669894, 98102844, 98102844, 98102844, 98102844, 72028098, 119449475, 116068829, 161069952, 175429710],[3518035, 3518035, 3518035, 3518035, 3518035, 3395940, 3395940, 3117001, 3395940, 3395940, 3341699, 4040436, 2359561, 2359561, 2359561, 2359561, 4040436, 4040436, 4040436, 4040436, 5572803, 3283538, 3378175, 2386200, 2169861]⟩,
⟨54848,112348664622,12987216736,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095932, 125398593, 113095932, 113095932, 119052676, 98102844, 164999442, 164999442, 164999442, 164999442, 98102844, 98102844, 98102844, 98102844, 72564664, 119449474, 116068829, 161174023, 175429710],[3402941, 3402941, 3402941, 3402941, 3402941, 3475461, 3475461, 3117001, 3475461, 3475461, 3294646, 4040436, 2320775, 2320775, 2320775, 2320775, 4040436, 4040436, 4040436, 4040436, 5530098, 3283538, 3378175, 2384467, 2169861]⟩,
⟨50132,112564878237,10287271130,0,0,0,0,[102654210, 102654210, 102654210, 102654210, 102654210, 108953018, 108953018, 120977112, 108953018, 108953018, 112695418, 103181646, 156188687, 156188687, 156188687, 156188687, 103181646, 103181646, 103181646, 103181646, 70535276, 119777949, 119777949, 160780406, 176412833],[3848072, 3848072, 3848072, 3848072, 3848072, 3619482, 3619482, 3240774, 3619482, 3619482, 3489384, 3825780, 2467472, 2467472, 2467472, 2467472, 3825780, 3825780, 3825780, 3825780, 5691616, 3274343, 3274343, 2391021, 2157989]⟩,
⟨72374,119191199561,28258718152,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 134698307, 134698307, 149563661, 134698307, 134698307, 131271514, 120189544, 181933976, 181933976, 181933976, 181933976, 120189544, 120189544, 120189544, 120189544, 76465209, 128913927, 129095577, 161930568, 177364765],[2789957, 2789957, 2789957, 2789957, 2789957, 2890266, 2890266, 2577778, 2890266, 2890266, 2965504, 3262821, 2091317, 2091317, 2091317, 2091317, 3262821, 3262821, 3262821, 3262821, 5237421, 3018594, 3013508, 2371871, 2146493]⟩]
private theorem success : checkAll pk1_30_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_10_0_0 lg mn ≤ 118885599131569960 := by decide +kernel
theorem cert : Cert pk1_30_10_0_0 ![5000000000000,1490000000000,0,0] 118885599131569960 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_10_0_0 118885599131569960 ≤ 121427430462122959 := by decide +kernel
end pk1_30_10_0_0_v

namespace pk1_30_10_10_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54884163482,0,0,520851954],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,17118688],
![849741835399,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![22606755242,33202297873,0,544259743],
![0,18972648025,8942987155,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533292080905,458692292978,0,628546518],
![4904546064762,0,65676593839,1211623561],
![44066497107542,0,1939130402,0],
![0,867274120357,39751666153,0],
![17341332898281,0,25026244350,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942548124369,116488722529,22092322638,461791688]
  | some i => match i.val with
    | 1 => ![440573275635,131043418778,16618425609,406453582]
    | 3 => ![415824746647,131043418778,16618425609,431497043]
    | 4 => ![415824746647,131043418778,16618425609,431497043]
    | 5 => ![757225826935,112263774439,16588410917,642336304]
    | 7 => ![981157558415,112217020960,16588410917,642336304]
    | 9 => ![778044233294,112299918928,16588410917,642336304]
    | 10 => ![828843012436,112350391096,16588410917,642336304]
    | 12 => ![699883401035,112217020960,16588410917,642336304]
    | 13 => ![1018146828890,112217020960,16588410917,642336304]
    | 15 => ![823225893871,112217020960,16588410917,642336304]
    | 16 => ![682103861449,112234608504,16588410917,649366558]
    | 17 => ![835422091116,112275898996,16588410917,642336304]
    | 18 => ![686883979697,112217020960,17074804823,644560404]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,131011195900,16613362431,135946600,2862858,100334165,3946129,[61152837, 61152837, 61152837, 61152837, 61152837, 90931436, 90931436, 100966662, 90931436, 90931436, 66712717, 80791520, 92459585, 92459585, 92459585, 92459585, 80791520, 80791520, 80791520, 80791520, 60738826, 107646313, 109816476, 159667295, 175429710],[6595610, 6595610, 6595610, 6595610, 6595610, 4374547, 4374547, 3919396, 4374547, 4374547, 6030971, 4941967, 4297378, 4297378, 4297378, 4297378, 4941967, 4941967, 4941967, 4941967, 6643332, 3664908, 3589466, 2409554, 2169861]⟩,
⟨66736,131011195900,16613362431,128310011,3035499,94698049,4184339,[58098201, 58098201, 58098201, 58098201, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353501, 107343770, 109816476, 159592557, 175429710],[6951416, 6951416, 6951416, 6951416, 6951416, 4459027, 4459027, 3997906, 4459027, 4459027, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3675425, 3589466, 2410798, 2169861]⟩,
⟨66736,131011195900,16613362431,128310011,3035499,94698049,4184339,[58098201, 58098201, 58098201, 58098201, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 107343770, 109816476, 159592557, 175429710],[6951416, 6951416, 6951416, 6951416, 6951416, 4459027, 4459027, 3997906, 4459027, 4459027, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3675425, 3589466, 2410798, 2169861]⟩,
⟨53888,112236057594,12472685597,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 108586317, 108586318, 120614223, 108586318, 108586318, 79480085, 91816082, 110154346, 110154346, 110154346, 110154346, 91816082, 91816082, 91816082, 91816082, 64814475, 110112971, 109816476, 160457803, 175429710],[4246750, 4246750, 4246750, 4246750, 4246750, 3632230, 3632230, 3250933, 3632230, 3632230, 5028909, 4329874, 3577720, 3577720, 3577720, 3577720, 4329874, 4329874, 4329874, 4329874, 6212106, 3579158, 3589466, 2396392, 2169861]⟩,
⟨49888,112189315334,10391858249,0,0,0,0,[121051310, 121051310, 121051310, 121051310, 121051310, 106714413, 106714413, 121051310, 106714413, 106714413, 90402036, 91816082, 125291476, 125291476, 125291476, 125291476, 91816082, 91816082, 91816082, 91816082, 68301022, 109816476, 109816476, 161134049, 175429710],[3238697, 3238697, 3238697, 3238697, 3238697, 3697304, 3697304, 3238697, 3697304, 3697304, 4401281, 4329874, 3119999, 3119999, 3119999, 3119999, 4329874, 4329874, 4329874, 4329874, 5886831, 3589466, 3589466, 2385133, 2169861]⟩,
⟨53272,112272193411,13503866697,0,0,0,0,[96031722, 96031722, 96031722, 96031722, 96031722, 110033461, 110033461, 121051310, 110033461, 110033461, 80495474, 91816083, 111561611, 111561611, 111561611, 111561611, 91816083, 91816083, 91816083, 91816083, 65138611, 110342187, 109816476, 160520672, 175429710],[4127972, 4127972, 4127972, 4127972, 4127972, 3581922, 3581922, 3238697, 3581922, 3581922, 4959571, 4329874, 3528799, 3528799, 3528799, 3528799, 4329874, 4329874, 4329874, 4329874, 6178836, 3571190, 3589466, 2395345, 2169861]⟩,
⟨58946,112322653468,16032254706,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 112054253, 112054253, 121051310, 112054253, 112054253, 82973108, 91816082, 114995454, 114995454, 114995454, 114995454, 91816082, 91816082, 91816082, 91816082, 65929531, 110662265, 109816476, 160674078, 175429710],[3862973, 3862973, 3862973, 3862973, 3862973, 3511673, 3511673, 3238697, 3511673, 3511673, 4812242, 4329874, 3409427, 3409427, 3409427, 3409427, 4329874, 4329874, 4329874, 4329874, 6102046, 3560063, 3589466, 2392791, 2169861]⟩,
⟨51784,112189315334,10853589547,0,0,0,0,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 76683307, 91816082, 106278189, 106278189, 106278189, 106278189, 91816083, 91816082, 91816083, 91816083, 63921676, 109816476, 109816476, 160284636, 175429710],[4609383, 4609383, 4609383, 4609383, 4609383, 3765592, 3765592, 3371416, 3765592, 3765592, 5222337, 4329874, 3712468, 3712468, 3712468, 3712468, 4329874, 4329874, 4329874, 4329874, 6303746, 3589466, 3589466, 2399275, 2169861]⟩,
⟨46746,112189315334,8344546188,0,0,0,0,[121051310, 121051310, 121051310, 121051310, 121051310, 106714414, 106714413, 121051310, 106714413, 106714413, 92206133, 91816083, 127791839, 127791839, 127791839, 127791839, 91816083, 91816083, 91816083, 91816083, 68876932, 109816476, 109816476, 161245752, 175429710],[3238697, 3238697, 3238697, 3238697, 3238697, 3697304, 3697304, 3238697, 3697304, 3697304, 4310177, 4329874, 3050005, 3050005, 3050005, 3050005, 4329874, 4329874, 4329874, 4329874, 5834567, 3589466, 3589466, 2383273, 2169861]⟩,
⟨49416,112189315334,10227779254,0,0,0,0,[101608375, 101608375, 101608375, 101608375, 101608375, 106714413, 106714413, 121051310, 106714413, 106714413, 82699147, 91816082, 114615762, 114615762, 114615762, 114615762, 91816082, 91816083, 91816083, 91816083, 65842076, 109816476, 109816476, 160657115, 175429710],[3892274, 3892274, 3892274, 3892274, 3892274, 3697304, 3697304, 3238697, 3697304, 3697304, 4828532, 4329874, 3422626, 3422626, 3422626, 3422626, 4329874, 4329874, 4329874, 4329874, 6109982, 3589466, 3589466, 2393074, 2169861]⟩,
⟨48940,112206898658,10862705839,0,0,0,0,[84190090, 84190090, 84190090, 84190090, 84190090, 103548187, 103548187, 114975802, 103548187, 103548187, 75816129, 91816082, 105076336, 105076336, 105076336, 105076336, 91816082, 91816082, 91816082, 91816082, 63644853, 109928010, 109816476, 160230944, 175429710],[4739875, 4739875, 4739875, 4739875, 4739875, 3810288, 3810288, 3410110, 3810288, 3810288, 5282311, 4329874, 3754249, 3754249, 3754249, 3754249, 4329874, 4329874, 4329874, 4329874, 6332160, 3585588, 3589466, 2400169, 2169861]⟩,
⟨54848,112248179242,13009602691,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 109071757, 109071757, 121051310, 109071757, 109071757, 83294000, 91816082, 115440190, 115440190, 115440190, 115440190, 91816082, 91816082, 91816082, 91816082, 66031967, 110189861, 109816476, 160693946, 175429710],[3828651, 3828651, 3828651, 3828651, 3828651, 3615355, 3615355, 3238697, 3615355, 3615355, 4793160, 4329874, 3395773, 3395773, 3395773, 3395773, 4329874, 4329874, 4329874, 4329874, 6092750, 3576485, 3589466, 2392460, 2169861]⟩,
⟨50132,112189315334,10369184558,0,0,0,0,[84780052, 84780052, 84780052, 84780052, 84780052, 103871289, 103871289, 115334562, 103871289, 103871289, 76049259, 91816082, 105399439, 105399439, 105399439, 105399439, 91816083, 91816083, 91816083, 91816083, 63719273, 109816476, 109816476, 160245379, 175970018],[4704794, 4704794, 4704794, 4704794, 4704794, 3796633, 3796633, 3398730, 3796633, 3796633, 5266188, 4329874, 3743017, 3743017, 3743017, 3743017, 4329874, 4329874, 4329874, 4329874, 6324522, 3589466, 3589466, 2399929, 2163336]⟩,
⟨63174,116459991940,22085913915,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 121153441, 121153441, 134523979, 121153441, 121153441, 88518916, 107199618, 122681591, 122681591, 122681591, 122681591, 107199618, 107199618, 107199618, 107199618, 67699885, 113111861, 116271194, 161017453, 176609025],[3370697, 3370697, 3370697, 3370697, 3370697, 3235838, 3235838, 2894093, 3235838, 3235838, 4496375, 3680436, 3193060, 3193060, 3193060, 3193060, 3680436, 3680436, 3680436, 3680436, 5941385, 3474907, 3372510, 2387074, 2155620]⟩]
private theorem success : checkAll pk1_30_10_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_10_10_0 lg mn ≤ 108482328166934217 := by decide +kernel
theorem cert : Cert pk1_30_10_10_0 ![5000000000000,1490000000000,0,0] 108482328166934217 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_10_10_0 108482328166934217 ≤ 110916319627425116 := by decide +kernel
end pk1_30_10_10_0_v

namespace pk1_30_10_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54884163482,0,0,520851954],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,17118688],
![849741835399,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![647228692278,15777511534,305929491,0],
![0,59805302753,10385196954,527447097],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2169275817977,439170900424,71170852851,548881714],
![5634206682068,0,0,1033519815],
![0,0,0,159057570],
![43076230816130,648306961631,34479664065,0],
![17341332898281,215080682893,24994978537,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942548124368,116320039057,22124828241,461789002]
  | some i => match i.val with
    | 1 => ![440573275634,131043418778,16618425609,406453582]
    | 3 => ![415824746646,131043418778,16618425609,431497043]
    | 4 => ![415824746646,131043418778,16618425609,431497043]
    | 5 => ![757225826934,112263774439,16588410919,581807978]
    | 7 => ![981157558414,112217020960,16588410919,578684898]
    | 9 => ![778044233293,112299918928,16588410919,578684898]
    | 10 => ![828843012435,112350391096,16588410919,578684898]
    | 12 => ![699883401034,112217020960,16980166018,631488974]
    | 13 => ![1030708604092,112217020960,16588410919,578684898]
    | 15 => ![833188555495,112217020960,16588410919,578684898]
    | 16 => ![699883401034,112217020960,16588410919,631488974]
    | 17 => ![835422091115,112275898996,16588410919,578684898]
    | 18 => ![699883498832,112217020960,19455568514,631488974]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,131011195900,16613362431,135946600,2862858,100334165,3946129,[61152837, 61152837, 61152837, 61152837, 61152837, 90931436, 90931436, 100966662, 90931436, 90931436, 97177741, 88973974, 134682172, 134682172, 134682172, 134682172, 88973974, 88973974, 88973974, 88973974, 64796372, 119449475, 116068829, 159667295, 175429710],[6595610, 6595610, 6595610, 6595610, 6595610, 4374547, 4374547, 3919396, 4374547, 4374547, 4079535, 4473396, 2890620, 2890620, 2890620, 2890620, 4473396, 4473396, 4473396, 4473396, 6213965, 3283538, 3378175, 2409554, 2169861]⟩,
⟨66736,131011195900,16613362431,128310011,3035499,94698049,4184339,[58098201, 58098201, 58098201, 58098201, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 95970669, 87868804, 133009248, 133009248, 133009248, 133009248, 87868804, 87868804, 87868804, 87868804, 64411046, 119449475, 116068829, 159592557, 175429710],[6951416, 6951416, 6951416, 6951416, 6951416, 4459027, 4459027, 3997906, 4459027, 4459027, 4130552, 4529205, 2927350, 2927350, 2927350, 2927350, 4529205, 4529205, 4529205, 4529205, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨66736,131011195900,16613362431,128310011,3035499,94698049,4184339,[58098201, 58098201, 58098201, 58098201, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 95970669, 87868804, 133009248, 133009248, 133009248, 133009248, 87868804, 87868804, 87868804, 87868804, 64411046, 119449474, 116068829, 159592557, 175429710],[6951416, 6951416, 6951416, 6951416, 6951416, 4459027, 4459027, 3997906, 4459027, 4459027, 4130552, 4529205, 2927350, 2927350, 2927350, 2927350, 4529205, 4529205, 4529205, 4529205, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨53888,112236057594,12472685597,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 108586317, 108586318, 120614223, 108586318, 108586318, 109945109, 98102844, 152376933, 152376933, 152376933, 152376933, 98102845, 98102845, 98102845, 98102845, 68872021, 119449474, 116068829, 160457803, 175429710],[4246750, 4246750, 4246750, 4246750, 4246750, 3632230, 3632230, 3250933, 3632230, 3632230, 3584994, 4040436, 2530937, 2530937, 2530937, 2530937, 4040436, 4040436, 4040436, 4040436, 5835013, 3283538, 3378175, 2396392, 2169861]⟩,
⟨49888,112189315334,10391858249,0,0,0,0,[121051310, 121051310, 121051310, 121051310, 121051310, 106714413, 106714413, 121051310, 106714413, 106714413, 120867060, 98102844, 167514063, 167514063, 167514063, 167514063, 98102845, 98102844, 98102845, 98102845, 72358568, 119449474, 116068829, 161134049, 175429710],[3238697, 3238697, 3238697, 3238697, 3238697, 3697304, 3697304, 3238697, 3697304, 3697304, 3243855, 4040436, 2278907, 2278907, 2278907, 2278907, 4040436, 4040436, 4040436, 4040436, 5546501, 3283538, 3378175, 2385133, 2169861]⟩,
⟨53272,112272193411,13503866697,0,0,0,0,[96031722, 96031722, 96031722, 96031722, 96031722, 110033461, 110033461, 121051310, 110033461, 110033461, 110960498, 98102844, 153784198, 153784198, 153784198, 153784198, 98102845, 98102845, 98102845, 98102845, 69196157, 119449474, 116068829, 160520672, 175429710],[4127972, 4127972, 4127972, 4127972, 4127972, 3581922, 3581922, 3238697, 3581922, 3581922, 3549696, 4040436, 2507507, 2507507, 2507507, 2507507, 4040436, 4040436, 4040436, 4040436, 5805597, 3283538, 3378175, 2395345, 2169861]⟩,
⟨58946,112322653468,16032254706,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 112054253, 112054253, 121051310, 112054253, 112054253, 113438132, 98102844, 157218041, 157218041, 157218041, 157218041, 98102844, 98102844, 98102844, 98102844, 69987077, 119449474, 116068829, 160674078, 175429710],[3862973, 3862973, 3862973, 3862973, 3862973, 3511673, 3511673, 3238697, 3511673, 3511673, 3463565, 4040436, 2450334, 2450334, 2450334, 2450334, 4040436, 4040436, 4040436, 4040436, 5735247, 3283538, 3378175, 2392791, 2169861]⟩,
⟨51784,112189315334,10853589547,0,0,0,0,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 107148331, 98102844, 148500776, 148500776, 148500776, 148500776, 98102844, 98102845, 98102845, 98102845, 67979222, 119449475, 116530693, 160284636, 175864889],[4609383, 4609383, 4609383, 4609383, 4609383, 3765592, 3765592, 3371416, 3765592, 3765592, 3682219, 4040436, 2595475, 2595475, 2595475, 2595475, 4040436, 4040436, 4040436, 4040436, 5916035, 3283538, 3365246, 2399275, 2164606]⟩,
⟨46746,112189315334,8344546188,0,0,0,0,[121051310, 121051310, 121051310, 121051310, 121051310, 106714413, 106714413, 121051310, 106714413, 106714413, 123283836, 98102845, 170863562, 170863562, 170863562, 170863562, 98102844, 98102844, 98102845, 98102845, 73130060, 119449474, 116068829, 161283687, 175429710],[3238697, 3238697, 3238697, 3238697, 3238697, 3697304, 3697304, 3238697, 3697304, 3697304, 3176200, 4040436, 2225000, 2225000, 2225000, 2225000, 4040436, 4040436, 4040436, 4040436, 5485098, 3283538, 3378175, 2382641, 2169861]⟩,
⟨49416,112189315334,10227779254,0,0,0,0,[102838049, 102838049, 102838049, 102838049, 102838049, 106714413, 106714413, 121051310, 106714413, 106714413, 113650090, 98102845, 157511801, 157511801, 157511801, 157511801, 98102845, 98102845, 98102845, 98102845, 70054739, 119449475, 116068829, 160687201, 175429710],[3840302, 3840302, 3840302, 3840302, 3840302, 3697304, 3697304, 3238697, 3697304, 3697304, 3456196, 4040436, 2445443, 2445443, 2445443, 2445443, 4040436, 4040436, 4040436, 4040436, 5729862, 3283538, 3378175, 2392573, 2169861]⟩,
⟨48940,112189315334,10866363364,0,0,0,0,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 107148331, 98102844, 148500776, 148500776, 148500776, 148500776, 98102844, 98102844, 98102844, 98102844, 67979222, 119449474, 116068829, 160284636, 175429710],[4609383, 4609383, 4609383, 4609383, 4609383, 3765592, 3765592, 3371416, 3765592, 3765592, 3682219, 4040436, 2595475, 2595475, 2595475, 2595475, 4040436, 4040436, 4040436, 4040436, 5916035, 3283538, 3378175, 2399275, 2169861]⟩,
⟨54848,112248179242,13009602691,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 109071757, 109071757, 121051310, 109071757, 109071757, 113759024, 98102845, 157662778, 157662778, 157662778, 157662778, 98102844, 98102845, 98102845, 98102845, 70089513, 119449474, 116068829, 160693946, 175429710],[3828651, 3828651, 3828651, 3828651, 3828651, 3615355, 3615355, 3238697, 3615355, 3615355, 3452409, 4040436, 2442929, 2442929, 2442929, 2442929, 4040436, 4040436, 4040436, 4040436, 5727095, 3283538, 3378175, 2392460, 2169861]⟩,
⟨50132,112189315334,10369184558,0,0,0,0,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 107148331, 98102844, 148500776, 148500776, 148500776, 148500776, 98102844, 98102844, 98102844, 98102844, 67979222, 119449475, 119449475, 160284636, 176002509],[4609383, 4609383, 4609383, 4609383, 4609383, 3765592, 3765592, 3371416, 3765592, 3765592, 3682219, 4040436, 2595475, 2595475, 2595475, 2595475, 4040436, 4040436, 4040436, 4040436, 5916035, 3283538, 3283538, 2399275, 2162944]⟩,
⟨63174,116291348943,22118411719,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 121153441, 121153441, 134523979, 121153441, 121153441, 118983940, 108939289, 164904178, 164904178, 164904178, 164904178, 108939289, 108939289, 108939289, 108939289, 71757431, 125217565, 122561870, 161017453, 176609025],[3370697, 3370697, 3370697, 3370697, 3370697, 3235838, 3235838, 2894093, 3235838, 3235838, 3296570, 3619960, 2322361, 2322361, 2322361, 2322361, 3619960, 3619960, 3619960, 3619960, 5594345, 3122068, 3196411, 2387074, 2155620]⟩]
private theorem success : checkAll pk1_30_10_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_10_2_0 lg mn ≤ 110903590632103385 := by decide +kernel
theorem cert : Cert pk1_30_10_2_0 ![5000000000000,1490000000000,0,0] 110903590632103385 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_10_2_0 110903590632103385 ≤ 113337582092594284 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258692368015,0,0,418518808],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,45535466],
![543941864455,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![124598521653,52032946680,0,95881720],
![0,0,8347266465,410009356],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533292080905,308884704721,67824304257,607195585],
![4904546064762,149846364802,0,1225725251],
![407637967620,0,0,0],
![43658859139923,867235343814,64569330486,0],
![17341332898281,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448724879940,124975873001,27165980193,382230356]
  | some i => match i.val with
    | 1 => ![440573275634,128403773400,17214146299,406453582]
    | 3 => ![415824746646,128403773400,17214146299,432160014]
    | 4 => ![415824746646,128403773400,17214146299,432160014]
    | 5 => ![1118849797203,112359020177,17184131609,652287842]
    | 7 => ![1263414024252,112359020177,17184131609,652287842]
    | 9 => ![1135346502542,112386871893,17184131609,652287842]
    | 10 => ![1173270579696,112541526133,17184131609,652287842]
    | 12 => ![1045320943632,112359020177,18018440095,652287842]
    | 13 => ![1377690912244,112359020177,17184131609,652287842]
    | 15 => ![1108946409540,112359020177,17184131609,652287842]
    | 16 => ![1163740717338,112864518135,17184131609,652287842]
    | 17 => ![1198202731497,112376408492,17184131609,652287842]
    | 18 => ![1063702096644,112755285613,19315335333,611826256]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128372183885,17208940183,135946600,2862858,100334165,3946129,[67220893, 67220893, 67220893, 67220893, 67220893, 84037095, 84037095, 93311459, 84037095, 84037095, 66712717, 80791520, 92459585, 92459585, 92459585, 92459585, 80791520, 80791520, 80791520, 80791520, 60738826, 107646313, 110062384, 159667295, 175429710],[5984854, 5984854, 5984854, 5984854, 5984854, 4748973, 4748973, 4254360, 4748973, 4748973, 6030971, 4941967, 4297378, 4297378, 4297378, 4297378, 4941967, 4941967, 4941967, 4941967, 6643332, 3664908, 3580917, 2409554, 2169861]⟩,
⟨66736,128372183885,17208940183,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329713, 79329712, 79329713, 79329713, 60353500, 107343770, 110062384, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 4848451, 4848451, 4348163, 4848451, 4848451, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3675425, 3580917, 2410798, 2169861]⟩,
⟨66736,128372183885,17208940183,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 107343770, 110062384, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 4848451, 4848451, 4348163, 4848451, 4848451, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3675425, 3580917, 2410798, 2169861]⟩,
⟨53888,112331280479,12451561890,0,0,0,0,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 124804219, 112399742, 112399742, 87177326, 91816082, 120822232, 120822232, 120822232, 120822232, 91816082, 91816082, 91816082, 91816082, 67271617, 110062384, 110062384, 160934387, 175429710],[3668053, 3668053, 3668053, 3668053, 3668053, 3499663, 3499663, 3133639, 3499663, 3499663, 4564124, 4329874, 3245110, 3245110, 3245110, 3245110, 4329874, 4329874, 4329874, 4329874, 5980250, 3580917, 3580917, 2388457, 2169861]⟩,
⟨49888,112331280479,10361101764,0,0,0,0,[121452922, 121452922, 121452922, 121452922, 121452922, 112399743, 112399743, 125398593, 112399743, 112399743, 94228235, 91816082, 130594345, 130594345, 130594345, 130594345, 91816082, 91816082, 91816082, 91816082, 69522435, 110062384, 110062384, 161370953, 175429710],[3227455, 3227455, 3227455, 3227455, 3227455, 3499662, 3499662, 3117001, 3499662, 3499662, 4208064, 4329874, 2980372, 2980372, 2980372, 2980372, 4329874, 4329874, 4329874, 4329874, 5775987, 3580917, 3580917, 2381188, 2169861]⟩,
⟨53272,112359125512,13485540288,0,0,0,0,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 125398593, 113514862, 113514862, 87981922, 91816082, 121937352, 121937352, 121937352, 121937352, 91816082, 91816082, 91816082, 91816082, 67528464, 110239010, 110062384, 160984205, 175429710],[3612924, 3612924, 3612924, 3612924, 3612924, 3460897, 3460897, 3117001, 3460897, 3460897, 4523493, 4329874, 3213894, 3213894, 3213894, 3213894, 4329874, 4329874, 4329874, 4329874, 5956941, 3574777, 3580917, 2387628, 2169861]⟩,
⟨58946,112513742644,15989965019,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 125398593, 116078427, 116078427, 89831621, 91816082, 124500917, 124500917, 124500917, 124500917, 91816082, 91816082, 91816082, 91816082, 68118931, 111219776, 110062384, 161098731, 175429710],[3486187, 3486187, 3486187, 3486187, 3486187, 3377906, 3377906, 3117001, 3377906, 3377906, 4430086, 4329874, 3142130, 3142130, 3142130, 3142130, 4329874, 4329874, 4329874, 4329874, 5903356, 3540682, 3580917, 2385721, 2169861]⟩,
⟨51784,112331280479,10821914099,0,0,0,0,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 83591062, 91816082, 115851898, 115851898, 115851898, 115851898, 91816083, 91816083, 91816083, 91816083, 66126796, 110062384, 110062384, 160712339, 176356497],[3939650, 3939650, 3939650, 3939650, 3939650, 3672448, 3672448, 3288133, 3672448, 3672448, 4775496, 4329874, 3384248, 3384248, 3384248, 3384248, 4329874, 4329874, 4329874, 4329874, 6084144, 3580917, 3580917, 2392154, 2158669]⟩,
⟨46746,112331280479,8313939889,0,0,0,0,[125398593, 125398593, 125398593, 125398593, 125398593, 112399743, 112399743, 125398593, 112399743, 112399743, 99801924, 91816083, 138319123, 138319123, 138319123, 138319123, 91816083, 91816083, 91816083, 91816083, 71301690, 110062384, 110062384, 161716055, 175429710],[3117001, 3117001, 3117001, 3117001, 3117001, 3499662, 3499662, 3117001, 3499662, 3499662, 3968624, 4329874, 2810768, 2810768, 2810768, 2810768, 4329874, 4329874, 4329874, 4329874, 5630618, 3580917, 3580917, 2375443, 2169861]⟩,
⟨49416,112331280479,10197200090,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 124060902, 111730305, 111730305, 86694304, 91816083, 120152795, 120152795, 120152795, 120152795, 91816083, 91816083, 91816083, 91816083, 67117425, 110062384, 110062384, 160904480, 175429710],[3701148, 3701148, 3701148, 3701148, 3701148, 3522934, 3522934, 3154448, 3522934, 3522934, 4590966, 4329874, 3263850, 3263850, 3263850, 3263850, 4329874, 4329874, 4329874, 4329874, 5994243, 3580917, 3580917, 2388955, 2169861]⟩,
⟨48940,112836657147,10731709135,0,0,0,0,[111871235, 111871235, 111871235, 111871235, 111871235, 115434225, 115434225, 125398593, 115434225, 115434225, 89366808, 91816082, 123856715, 123856715, 123856715, 123856715, 91816082, 91816082, 91816082, 91816082, 67970552, 113268084, 110062384, 161069952, 175429710],[3518035, 3518035, 3518035, 3518035, 3518035, 3395940, 3395940, 3117001, 3395940, 3395940, 4453558, 4329874, 3160164, 3160164, 3160164, 3160164, 4329874, 4329874, 4329874, 4329874, 5916821, 3469476, 3580917, 2386200, 2169861]⟩,
⟨54848,112348664622,12987216736,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095932, 125398593, 113095932, 113095932, 91047655, 91816083, 126186263, 126186263, 126186263, 126186263, 91816083, 91816083, 91816083, 91816083, 68507118, 110172655, 110062384, 161174023, 175429710],[3402941, 3402941, 3402941, 3402941, 3402941, 3475461, 3475461, 3117001, 3475461, 3475461, 4368678, 4329874, 3094951, 3094951, 3094951, 3094951, 4329874, 4329874, 4329874, 4329874, 5868128, 3577084, 3580917, 2384467, 2169861]⟩,
⟨50132,112727450834,10251812680,0,0,0,0,[102254436, 102254436, 102254436, 102254436, 102254436, 108671906, 108671906, 120664976, 108671906, 108671906, 84487565, 94698049, 117094395, 117094395, 117094395, 117094395, 94698049, 94698049, 94698049, 94698049, 66412982, 112101436, 112575368, 160767847, 176402439],[3864969, 3864969, 3864969, 3864969, 3864969, 3629255, 3629255, 3249512, 3629255, 3629255, 4722186, 4184339, 3349466, 3349466, 3349466, 3349466, 4184339, 4184339, 4184339, 4184339, 6058172, 3510033, 3493557, 2391230, 2158114]⟩,
⟨72374,124945105985,27158303485,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 134698307, 134698307, 149563661, 134698307, 134698307, 103266494, 125059470, 143120797, 143120797, 143120797, 143120797, 125059470, 125059470, 125059470, 125059470, 72407663, 116808223, 121791473, 161930568, 177364765],[2789957, 2789957, 2789957, 2789957, 2789957, 2890266, 2890266, 2577778, 2890266, 2890266, 3822194, 3126494, 2705343, 2705343, 2705343, 2705343, 3126494, 3126494, 3126494, 3126494, 5542593, 3357477, 3217977, 2371871, 2146493]⟩]
private theorem success : checkAll pk1_30_10_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_10_8_0 lg mn ≤ 116504766241523807 := by decide +kernel
theorem cert : Cert pk1_30_10_8_0 ![5000000000000,1490000000000,0,0] 116504766241523807 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_10_8_0 116504766241523807 ≤ 119046597572076806 := by decide +kernel
end pk1_30_10_8_0_v

namespace pk1_30_12_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![471876301982,0,0,346662309],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,1478818842,0,51087505],
![0,0,0,0],
![0,0,0,0],
![367856472863,62791627569,2913402051,84496253],
![0,0,0,588809785],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2620792060182,303560249319,0,378626729],
![4904546064763,155245545867,71433938086,1238475085],
![44066497107542,0,0,0],
![0,867284438260,64833410764,0],
![17341332898281,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2003031063605,118215362274,34539436493,328890257]
  | some i => match i.val with
    | 1 => ![440573275635,121490729071,18774296604,406453761]
    | 3 => ![415824746647,121490729071,18774296604,430990379]
    | 4 => ![415824746647,121490729071,18774296604,430990379]
    | 5 => ![1397962934263,99997700339,18744281915,704318274]
    | 7 => ![1419710849071,99997700339,18744281915,704318274]
    | 9 => ![1293878518677,100494726923,18744281915,704318274]
    | 10 => ![1529883263526,99997700339,18770906298,704318274]
    | 12 => ![1354991171349,101556271096,21445418776,610428930]
    | 13 => ![1820379985850,99997700339,18744281915,704318274]
    | 15 => ![1461524159117,99997700339,18744281915,704318274]
    | 16 => ![1530906580917,101157065320,20605896619,639606283]
    | 17 => ![1577940539124,100536561657,18744281915,704318274]
    | 18 => ![1750016754741,103283713734,23941741958,527719757]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121460798289,18768716141,135946600,2862858,100334165,3946129,[72978406, 72978406, 72978406, 72978406, 72978406, 97522992, 97522992, 68485741, 97522992, 97522992, 62445033, 75623200, 136839670, 136839670, 136839670, 136839670, 75623200, 75623200, 75623200, 75623200, 60738826, 107646313, 109751043, 159667295, 175429710],[5497168, 5497168, 5497168, 5497168, 5497168, 4064943, 4064943, 5870068, 4064943, 4064943, 6455314, 5295655, 2843250, 2843250, 2843250, 2843250, 5295655, 5295655, 5295655, 5295655, 6643332, 3664908, 3591740, 2409554, 2169861]⟩,
⟨66736,121460798289,18768716141,128310011,3035499,94698049,4184339,[70999001, 70999001, 70999001, 70999001, 70999001, 94877862, 94877862, 66628192, 94877862, 94877862, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 107343770, 109751043, 159592557, 175429710],[5654708, 5654708, 5654708, 5654708, 5654708, 4176739, 4176739, 6038642, 4176739, 4176739, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3675425, 3591740, 2410798, 2169861]⟩,
⟨66736,121460798289,18768716141,128310011,3035499,94698049,4184339,[70999001, 70999001, 70999001, 70999001, 70999001, 94877862, 94877862, 66628192, 94877862, 94877862, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 107343770, 109751043, 159592557, 175429710],[5654708, 5654708, 5654708, 5654708, 5654708, 4176739, 4176739, 6038642, 4176739, 4176739, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3675425, 3591740, 2410798, 2169861]⟩,
⟨53888,99972926646,15193069264,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 126617454, 126617454, 103936882, 126617454, 126617454, 86125242, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 68298113, 109751043, 109751043, 161133485, 175429710],[3520158, 3520158, 3520158, 3520158, 3520158, 3082880, 3082880, 3793860, 3082880, 3082880, 4624804, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5887095, 3591740, 3591740, 2385142, 2169861]⟩,
⟨49888,99972926646,13038516109,0,0,0,0,[113549578, 113549578, 113549578, 113549578, 113549578, 126617454, 126617454, 103936882, 126617454, 126617454, 87185966, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 68636722, 109751043, 109751043, 161199161, 175429710],[3459690, 3459690, 3459690, 3459690, 3459690, 3082880, 3082880, 3793860, 3082880, 3082880, 4563687, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5856366, 3591740, 3591740, 2384049, 2169861]⟩,
⟨53272,100469833972,15991956401,0,0,0,0,[103485406, 103485406, 103485406, 103485406, 103485406, 126617454, 126617454, 97114683, 126617454, 126617454, 81048678, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66677553, 112309167, 109751043, 160819163, 175429710],[3812942, 3812942, 3812942, 3812942, 3812942, 3082880, 3082880, 4082200, 3082880, 3082880, 4926675, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6034162, 3502811, 3591740, 2390376, 2169861]⟩,
⟨58946,99972926646,18765356005,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 126617454, 126617454, 103936882, 126617454, 126617454, 92559470, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 70352072, 109751043, 109751043, 161531868, 175429710],[3202027, 3202027, 3202027, 3202027, 3202027, 3082880, 3082880, 3793860, 3082880, 3082880, 4292334, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5706197, 3591740, 3591740, 2378509, 2169861]⟩,
⟨51784,101531123436,13231659206,0,0,0,0,[108373230, 108373230, 108373230, 108373230, 108373230, 140391171, 140391171, 101701605, 144822041, 144822041, 84029348, 87600335, 164546575, 164546575, 164546575, 164546575, 87600335, 87600335, 87600335, 87600335, 67629054, 113056248, 112935957, 161003715, 176597655],[3639638, 3639638, 3639638, 3639638, 3639638, 2765274, 2765274, 3888334, 2667991, 2667991, 4749434, 4542762, 2328315, 2328315, 2328315, 2328315, 4542762, 4542762, 4542762, 4542762, 5947813, 3476840, 3481022, 2387303, 2155757]⟩,
⟨46746,99972926646,10978280326,0,0,0,0,[122361265, 122361265, 122361265, 122361265, 122361265, 126617454, 126617454, 103936882, 126617454, 126617454, 106728016, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 74875010, 109751043, 109751043, 162409132, 175429710],[3202027, 3202027, 3202027, 3202027, 3202027, 3082880, 3082880, 3793860, 3082880, 3082880, 3696831, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5347400, 3591740, 3591740, 2363903, 2169861]⟩,
⟨49416,99972926646,12859178387,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 126617454, 126617454, 103936882, 126617454, 126617454, 89225345, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 69287740, 109751043, 109751043, 161325432, 175429710],[3355080, 3355080, 3355080, 3355080, 3355080, 3082880, 3082880, 3793860, 3082880, 3082880, 4460702, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5797286, 3591740, 3591740, 2381946, 2169861]⟩,
⟨48940,101132013446,13166403974,0,0,0,0,[122443084, 122443084, 122443084, 122443084, 122443084, 139195062, 139195062, 114905297, 139195062, 139195062, 92609365, 84581195, 158875487, 158875487, 158875487, 158875487, 84581195, 84581195, 84581195, 84581195, 70368000, 115206760, 111946192, 161534958, 177037338],[3199736, 3199736, 3199736, 3199736, 3199736, 2791536, 2791536, 3412561, 2791536, 2791536, 4289814, 4716619, 2422738, 2422738, 2422738, 2422738, 4716619, 4716619, 4716619, 4716619, 5704930, 3402308, 3515429, 2378458, 2150447]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 126617454, 126617454, 117175381, 126617454, 126617454, 94903391, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 71100308, 112947676, 109751043, 161676995, 175429710],[3094429, 3094429, 3094429, 3094429, 3094429, 3082880, 3082880, 3347199, 3082880, 3082880, 4175660, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5646645, 3480614, 3591740, 2376093, 2169861]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696, 139967696, 139967696, 139967696, 139967696, 145566973, 145566973, 131351067, 149602658, 149602658, 103296147, 96577760, 181409576, 181409576, 181409576, 181409576, 96577760, 96577760, 96577760, 96577760, 73779475, 117885316, 115879028, 162196643, 177584982],[2774572, 2774572, 2774572, 2774572, 2774572, 2651635, 2651635, 2963757, 2577129, 2577129, 3820941, 4104893, 2097650, 2097650, 2097650, 2097650, 4104893, 4104893, 4104893, 4104893, 5433411, 3327325, 3383488, 2367441, 2143834]⟩,
⟨80774,118186217391,34529944380,0,0,0,0,[160203981, 160203981, 160203981, 160203981, 160203981, 183262943, 183262943, 150341574, 186732942, 186732942, 115636549, 134555521, 250671240, 252746180, 250671240, 250671240, 134555521, 134555521, 134555521, 134555521, 77718826, 120978339, 128329284, 162960715, 178217366],[2400618, 2400618, 2400618, 2400618, 2400618, 2075269, 2075269, 2564826, 2033366, 2033366, 3390276, 2893401, 1444722, 1434092, 1444722, 1444722, 2893401, 2893401, 2893401, 2893401, 5150719, 3240740, 3034960, 2354719, 2136198]⟩]
private theorem success : checkAll pk1_30_12_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_12_12_0 lg mn ≤ 123083863695583083 := by decide +kernel
theorem cert : Cert pk1_30_12_12_0 ![5000000000000,1490000000000,0,0] 123083863695583083 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_12_12_0 123083863695583083 ≤ 125724157516192782 := by decide +kernel
end pk1_30_12_12_0_v

namespace pk1_30_14_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258692368015,0,0,418518808],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,228124365],
![10541033362,16707754031,0,0],
![0,0,0,0],
![0,0,0,0],
![570499373469,36704738857,1057734812,484407418],
![0,20114348456,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2620792060183,458513128574,0,1671815592],
![4904546064763,0,69876398798,0],
![277670848141,0,0,0],
![43788826259402,867577104871,41742163126,0],
![17341332898281,0,24648786926,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448724879939,104636659187,31055784361,382230358]
  | some i => match i.val with
    | 1 => ![440573275633,113268245733,20629963844,406453582]
    | 3 => ![415824746645,113502702071,20629963844,433408958]
    | 4 => ![415824746645,113502701581,20629963844,433408958]
    | 5 => ![1072010452516,90741305406,20599949154,716179622]
    | 7 => ![1245114264583,90741305406,20599949154,716179622]
    | 9 => ![1001774449680,90741305406,20599949154,716179622]
    | 10 => ![1173270579695,91536363306,20643473324,715011646]
    | 12 => ![992126701676,91266624872,21815606114,673337711]
    | 13 => ![1373606638213,90741305406,20599949154,716179622]
    | 15 => ![1108946409539,90741305406,20599949154,716179622]
    | 16 => ![1001673121007,92192168075,20599949154,716177130]
    | 17 => ![1198202731496,91845292084,20599949154,716177130]
    | 18 => ![1232548610083,92502265314,23472746420,615742995]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,113240287873,20623938128,135946600,2862858,100334165,3946129,[67220893, 67220893, 67220893, 67220893, 67220893, 74737790, 74737790, 53275960, 75864421, 75864421, 62445033, 75623200, 136839670, 136839670, 136839670, 136839670, 75623200, 75623200, 75623200, 75623200, 60738826, 107646313, 107914763, 159667295, 175429710],[5984854, 5984854, 5984854, 5984854, 5984854, 5357139, 5357139, 7600796, 5278972, 5278972, 6455314, 5295655, 2843250, 2843250, 2843250, 2843250, 5295655, 5295655, 5295655, 5295655, 6643332, 3664908, 3655576, 2409554, 2169861]⟩,
⟨66736,113240287873,20623938128,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 72092659, 72092659, 51418412, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353501, 107343771, 107914763, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 5567664, 5567664, 7883552, 5477996, 5477996, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3675425, 3655576, 2410798, 2169861]⟩,
⟨66736,113240287873,20623938128,128310011,3035499,94698049,4184339,[64841801, 64841801, 64841801, 64841801, 64841801, 72092659, 72092659, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 107343770, 107914763, 159592557, 175429710],[6209302, 6209302, 6209302, 6209302, 6209302, 5567664, 5567664, 7883552, 5477996, 5477996, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3675425, 3655576, 2410798, 2169861]⟩,
⟨53888,90718752715,17245962911,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 98492310, 98492310, 81253106, 115703589, 115703589, 80625128, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66542346, 107895049, 107895049, 160792938, 175429710],[3831211, 3831211, 3831211, 3831211, 3831211, 4023975, 4023975, 4914519, 3388400, 3388400, 4951861, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6046432, 3656261, 3656261, 2390812, 2169861]⟩,
⟨49888,90718752715,15043415659,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 98492310, 98492310, 94245758, 134204992, 134204992, 89068006, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 69237514, 107895049, 107895049, 161315690, 175429710],[3701148, 3701148, 3701148, 3701148, 3701148, 4023975, 4023975, 4207179, 2901097, 2901097, 4468647, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5801844, 3656261, 3656261, 2382109, 2169861]⟩,
⟨53272,90718752715,18047610188,0,0,0,0,[96301306, 96301306, 96301306, 96301306, 96301306, 98492310, 98492310, 75981388, 108196717, 108196717, 77199463, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65448792, 107895049, 107895049, 160580834, 175429710],[4116578, 4116578, 4116578, 4116578, 4116578, 4023975, 4023975, 5270882, 3645774, 3645774, 5186639, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6146998, 3656261, 3656261, 2394344, 2169861]⟩,
⟨58946,91513619847,20637473723,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 103994052, 103994052, 88853386, 126526309, 126526309, 85563937, 77945979, 146412040, 146412040, 146412040, 146412040, 77945979, 77945979, 77945979, 77945979, 68118931, 111078416, 107934687, 161098731, 175448483],[3486187, 3486187, 3486187, 3486187, 3486187, 3791873, 3791873, 4479485, 3085432, 3085432, 4658181, 5135009, 2633081, 2633081, 2633081, 2633081, 5135009, 5135009, 5135009, 5135009, 5903356, 3545596, 3654883, 2385721, 2169634]⟩,
⟨51784,91243946134,15526947606,0,0,0,0,[95373853, 95373853, 95373853, 95373853, 95373853, 102145917, 102145917, 75257250, 107165552, 107165552, 76728904, 82258165, 154511958, 154511958, 154511958, 154511958, 82258165, 82258165, 82258165, 82258165, 65298578, 111226450, 109348352, 160551699, 176223543],[4155776, 4155776, 4155776, 4155776, 4155776, 3869555, 3869555, 5320964, 3681621, 3681621, 5219183, 4854755, 2495390, 2495390, 2495390, 2495390, 4854755, 4854755, 4854755, 4854755, 6162416, 3540450, 3605739, 2394829, 2160275]⟩,
⟨46746,90718752715,12973389881,0,0,0,0,[106603833, 106603833, 106603833, 106603833, 106603833, 98492310, 98492310, 103890031, 139152738, 139152738, 95335042, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 71238101, 107895049, 107895049, 161703721, 175429710],[3701148, 3701148, 3701148, 3701148, 3701148, 4023975, 4023975, 3795840, 2792465, 2792465, 4157417, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5635679, 3656261, 3656261, 2375648, 2169861]⟩,
⟨49416,90718752715,14852519126,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 98492310, 98492310, 84025403, 119651311, 119651311, 82426620, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67117425, 107895049, 107895049, 160904480, 175429710],[3701148, 3701148, 3701148, 3701148, 3701148, 4023975, 4023975, 4749668, 3277888, 3277888, 4844738, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5994243, 3656261, 3656261, 2388955, 2169861]⟩,
⟨48940,92169267260,15030753921,0,0,0,0,[96291570, 96291570, 96291570, 96291570, 96291570, 107059260, 107059260, 75973786, 108185891, 108185891, 77194522, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 65447215, 111057911, 107914763, 160580528, 175429710],[4116989, 4116989, 4116989, 4116989, 4116989, 3685316, 3685316, 5271408, 3646150, 3646150, 5186981, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6147160, 3546309, 3655576, 2394349, 2169861]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 105437974, 105437974, 90724727, 129191079, 129191079, 86779971, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 68507118, 111057911, 107914763, 161174023, 175429710],[3402941, 3402941, 3402941, 3402941, 3402941, 3741677, 3741677, 4384986, 3011181, 3011181, 4585872, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5868128, 3546309, 3655576, 2384467, 2169861]⟩,
⟨50132,92479290094,14668106830,0,0,0,0,[118485792, 118485792, 118485792, 118485792, 118485792, 108508644, 108508644, 93302609, 132861957, 132861957, 88455129, 88217671, 165706166, 165706166, 165706166, 165706166, 88217671, 88217671, 88217671, 88217671, 69041869, 114165535, 111302058, 161277743, 176824454],[3310515, 3310515, 3310515, 3310515, 3310515, 3634930, 3634930, 4254807, 2930584, 2930584, 4499597, 4511588, 2309008, 2309008, 2309008, 2309008, 4511588, 4511588, 4511588, 4511588, 5819599, 3438278, 3537822, 2382740, 2153018]⟩,
⟨72374,104610772411,31047174324,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 149274338, 149274338, 109528162, 155966978, 155966978, 98998810, 115367723, 216704236, 216704236, 216704236, 216704236, 115367723, 115367723, 115367723, 115367723, 72407663, 116808223, 120202665, 161930568, 177364765],[2789957, 2789957, 2789957, 2789957, 2789957, 2582595, 2582595, 3599488, 2471164, 2471164, 4002568, 3397802, 1724388, 1724388, 1724388, 1724388, 3397802, 3397802, 3397802, 3397802, 5542593, 3357477, 3262454, 2371871, 2146493]⟩]
private theorem success : checkAll pk1_30_14_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_14_12_0 lg mn ≤ 113921473178748147 := by decide +kernel
theorem cert : Cert pk1_30_14_12_0 ![5000000000000,1490000000000,0,0] 113921473178748147 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_14_12_0 113921473178748147 ≤ 116463304509301146 := by decide +kernel
end pk1_30_14_12_0_v

namespace pk1_30_14_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258692368015,0,0,418518808],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![10541033362,16707754031,0,228124365],
![0,0,0,0],
![0,0,0,0],
![1116447920441,21301136003,2805874101,415409668],
![0,60910151050,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2335449187316,437310389182,0,1461572299],
![5634206682069,0,75044566959,0],
![43076230816130,0,0,85673713],
![0,647563090981,34825855676,0],
![17341332898281,215824553544,24648786926,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448724879940,104636659187,31055784361,382229904]
  | some i => match i.val with
    | 1 => ![440573275634,113268245733,20629963844,406453582]
    | 3 => ![415824746646,113502701581,20629963844,433408958]
    | 4 => ![415824746646,113502701581,20629963844,433408958]
    | 5 => ![1072010452517,90741305406,20599949154,674458167]
    | 7 => ![1245114264584,90741305406,20599949154,674458167]
    | 9 => ![1001774449681,90741305406,20599949154,674458167]
    | 10 => ![1173270579696,91536363306,20643473324,673456113]
    | 12 => ![985960643172,91524131681,21890178505,637810360]
    | 13 => ![1373606638214,90741305406,20599949154,674458167]
    | 15 => ![1108946409540,90741305406,20599949154,674458167]
    | 16 => ![1001673121008,92192168075,20599949154,674458167]
    | 17 => ![1198202731497,91845292084,20599949154,674458167]
    | 18 => ![1198090342084,93849649546,23851858787,582908691]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,113240287873,20623938128,135946600,2862858,100334165,3946129,[67220893, 67220893, 67220893, 67220893, 67220893, 74737790, 74737790, 53275960, 75864421, 75864421, 89072877, 81553325, 158106798, 158106798, 158106798, 158106798, 81553325, 81553325, 81553325, 81553325, 64796372, 119449474, 116068829, 159667295, 175429710],[5984854, 5984854, 5984854, 5984854, 5984854, 5357139, 5357139, 7600796, 5278972, 5278972, 4468401, 4896667, 2435536, 2435536, 2435536, 2435536, 4896667, 4896667, 4896667, 4896667, 6213965, 3283538, 3378175, 2409554, 2169861]⟩,
⟨66736,113240287873,20623938128,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 72092659, 72092659, 51418411, 73219290, 73219290, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 119449474, 116068829, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 5567664, 5567664, 7883552, 5477996, 5477996, 4529357, 4962385, 2435536, 2435536, 2435536, 2435536, 4962385, 4962385, 4962385, 4962385, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨66736,113240287873,20623938128,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 72092659, 72092659, 51418411, 73219290, 73219290, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 119449474, 116068829, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 5567664, 5567664, 7883552, 5477996, 5477996, 4529357, 4962385, 2435536, 2435536, 2435536, 2435536, 4962385, 4962385, 4962385, 4962385, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨53888,90718752715,17245962911,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 98492310, 98492310, 81253106, 115703589, 115703589, 107252972, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70599892, 119449474, 116068829, 160792938, 175429710],[3831211, 3831211, 3831211, 3831211, 3831211, 4023975, 4023975, 4914519, 3388400, 3388400, 3678582, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5686474, 3283538, 3378175, 2390812, 2169861]⟩,
⟨49888,90718752715,15043415659,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 98492310, 98492310, 94245758, 134204992, 134204992, 115695850, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 73295060, 119449474, 116068829, 161315690, 175429710],[3701148, 3701148, 3701148, 3701148, 3701148, 4023975, 4023975, 4207179, 2901097, 2901097, 3388616, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5471965, 3283538, 3378175, 2382109, 2169861]⟩,
⟨53272,90718752715,18047610188,0,0,0,0,[96301306, 96301306, 96301306, 96301306, 96301306, 98492310, 98492310, 75981388, 108196717, 108196717, 103827307, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 69506338, 119449474, 116068829, 160580834, 175429710],[4116578, 4116578, 4116578, 4116578, 4116578, 4023975, 4023975, 5270882, 3645774, 3645774, 3798491, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5777448, 3283538, 3378175, 2394344, 2169861]⟩,
⟨58946,91513619847,20637473723,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 103994052, 103994052, 88853386, 126526309, 126526309, 112191782, 84232741, 158220958, 158220958, 158220958, 158220958, 84232741, 84232741, 84232741, 84232741, 72176477, 119469979, 116088753, 161098731, 175448483],[3486187, 3486187, 3486187, 3486187, 3486187, 3791873, 3791873, 4479485, 3085432, 3085432, 3506892, 4737339, 2433635, 2433635, 2433635, 2433635, 4737339, 4737339, 4737339, 4737339, 5560993, 3282964, 3377617, 2385721, 2169634]⟩,
⟨51784,91501391156,15469506137,0,0,0,0,[94781093, 94781093, 94781093, 94781093, 94781093, 103936882, 103936882, 74794435, 106506508, 106506508, 103056001, 88813108, 166824621, 166824621, 166824621, 166824621, 88813108, 88813108, 88813108, 88813108, 69260119, 120549985, 117590336, 160533078, 176208132],[4180829, 4180829, 4180829, 4180829, 4180829, 3793860, 3793860, 5352973, 3704531, 3704531, 3831091, 4481519, 2290386, 2290386, 2290386, 2290386, 4481519, 4481519, 4481519, 4481519, 5799792, 3252731, 3335583, 2395139, 2160461]⟩,
⟨46746,90718752715,12973389881,0,0,0,0,[106603833, 106603833, 106603833, 106603833, 106603833, 98492310, 98492310, 103890031, 139152738, 139152738, 121962887, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 75295647, 119449474, 116068829, 161703721, 175429710],[3701148, 3701148, 3701148, 3701148, 3701148, 4023975, 4023975, 3795840, 2792465, 2792465, 3213179, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5318308, 3283538, 3378175, 2375648, 2169861]⟩,
⟨49416,90718752715,14852519126,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 98492310, 98492310, 84025403, 119651311, 119651311, 109054464, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 71174971, 119449474, 116068829, 160904480, 175429710],[3701148, 3701148, 3701148, 3701148, 3701148, 4023975, 4023975, 4749668, 3277888, 3277888, 3615956, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5640703, 3283538, 3378175, 2388955, 2169861]⟩,
⟨48940,92169267260,15030753921,0,0,0,0,[96291570, 96291570, 96291570, 96291570, 96291570, 107059260, 107059260, 75973786, 108185891, 108185891, 103822367, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 69504761, 119449474, 116068829, 160580528, 175429710],[4116989, 4116989, 4116989, 4116989, 4116989, 3685316, 3685316, 5271408, 3646150, 3646150, 3798700, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5777591, 3283538, 3378175, 2394349, 2169861]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 105437974, 105437974, 90724727, 129191079, 129191079, 113407815, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 72564664, 119449474, 116068829, 161174023, 175429710],[3402941, 3402941, 3402941, 3402941, 3402941, 3741677, 3741677, 4384986, 3011181, 3011181, 3464618, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5530098, 3283538, 3378175, 2384467, 2169861]⟩,
⟨50132,93826351031,14374301511,0,0,0,0,[115173299, 115173299, 115173299, 115173299, 115173299, 114806271, 114806271, 90716277, 129179048, 129179048, 113402325, 95867818, 180076036, 180076036, 180076036, 180076036, 95867818, 95867818, 95867818, 95867818, 72562912, 123395406, 119903083, 161173683, 176738329],[3403244, 3403244, 3403244, 3403244, 3403244, 3416003, 3416003, 4385412, 3011446, 3011446, 3464809, 4134899, 2113753, 2113753, 2113753, 2113753, 4134899, 4134899, 4134899, 4134899, 5530237, 3173077, 3270840, 2384473, 2154058]⟩,
⟨72374,104610772411,31047174324,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 149274338, 149274338, 109528162, 155966978, 155966978, 125626654, 115021224, 228513154, 228513154, 228513154, 228513154, 115021224, 115021224, 115021224, 115021224, 76465209, 128913927, 128356731, 161930568, 177364765],[2789957, 2789957, 2789957, 2789957, 2789957, 2582595, 2582595, 3599488, 2471164, 2471164, 3110616, 3408531, 1627160, 1627160, 1627160, 1627160, 3408531, 3408531, 3408531, 3408531, 5237421, 3018594, 3034191, 2371871, 2146493]⟩]
private theorem success : checkAll pk1_30_14_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_14_4_0 lg mn ≤ 116130007491398576 := by decide +kernel
theorem cert : Cert pk1_30_14_4_0 ![5000000000000,1490000000000,0,0] 116130007491398576 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_14_4_0 116130007491398576 ≤ 118671838821951575 := by decide +kernel
end pk1_30_14_4_0_v

namespace pk1_30_14_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258692368015,0,0,418518808],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![228742720925,0,0,39962810],
![0,0,0,0],
![0,0,0,2897438],
![0,0,0,0],
![0,0,0,0],
![399624929975,61135478074,0,109902312],
![0,0,6417791443,444286574],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2573464816112,303612862108,0,561572996],
![4904546064763,155601247472,68654954571,1225725251],
![44066497107542,0,0,0],
![0,867278903163,40162442945,0],
![17341332898281,0,24641194390,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448724879941,122022171025,27730865462,382230355]
  | some i => match i.val with
    | 1 => ![440573275635,124573084619,18078664156,406453582]
    | 3 => ![415824746647,124573084619,18078664156,432160014]
    | 4 => ![415824746647,124573084619,18078664156,432160014]
    | 5 => ![1072010452518,102729889378,18048649467,660431443]
    | 7 => ![1234206862096,102729889378,18048649467,660431443]
    | 9 => ![1068772902072,102854499860,18048649467,660431443]
    | 10 => ![1173270579697,103140968647,18075273850,660431443]
    | 12 => ![998574980274,102729889378,18048649467,660431443]
    | 13 => ![1376657094869,102729889378,18048649467,660431443]
    | 15 => ![1108946409541,102729889378,18048649467,660431443]
    | 16 => ![1122722473123,103344758319,18048649467,660431443]
    | 17 => ![1198202731498,102807685891,18048649467,660431443]
    | 18 => ![1133786912965,103652754220,20759429765,566206210]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124542414249,18073250605,135946600,2862858,100334165,3946129,[67220893, 67220893, 67220893, 67220893, 67220893, 75466498, 75466498, 69653538, 75466498, 75466498, 64753350, 78418656, 107964386, 107964386, 107964386, 107964386, 78418656, 78418656, 78418656, 78418656, 60738826, 107646313, 109786145, 159667295, 175429710],[5984854, 5984854, 5984854, 5984854, 5984854, 5306492, 5306492, 5764089, 5306492, 5306492, 6218380, 5102318, 3653851, 3653851, 3653851, 3653851, 5102318, 5102318, 5102318, 5102318, 6643332, 3664908, 3590520, 2409554, 2169861]⟩,
⟨66736,124542414249,18073250605,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 107343770, 109786145, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 5459321, 5459321, 5932663, 5459321, 5459321, 6342278, 5203418, 3723814, 3723814, 3723814, 3723814, 5203418, 5203418, 5203418, 5203418, 6687748, 3675425, 3590520, 2410798, 2169861]⟩,
⟨66736,124542414249,18073250605,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 107343770, 109786145, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 5459321, 5459321, 5932663, 5459321, 5459321, 6342278, 5203418, 3723814, 3723814, 3723814, 3723814, 5203418, 5203418, 5203418, 5203418, 6687748, 3675425, 3590520, 2410798, 2169861]⟩,
⟨53888,102704460117,14587121316,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 104400062, 104400062, 97630684, 104400062, 104400062, 82933445, 87986220, 138276375, 138276375, 138276375, 138276375, 87986220, 87986220, 87986220, 87986220, 66542346, 109786145, 109786145, 160792938, 175429710],[3831211, 3831211, 3831211, 3831211, 3831211, 3777759, 3777759, 4060391, 3777759, 3777759, 4814600, 4523276, 2811706, 2811706, 2811706, 2811706, 4523276, 4523276, 4523276, 4523276, 6046432, 3590520, 3590520, 2390812, 2169861]⟩,
⟨49888,102704460117,12446734469,0,0,0,0,[118645210, 118645210, 118645210, 118645210, 118645210, 104400063, 104400063, 109804656, 104400063, 104400063, 90844330, 87986221, 151466330, 151466330, 151466330, 151466330, 87986221, 87986221, 87986221, 87986221, 69067689, 109786145, 109786145, 161282751, 175429710],[3306053, 3306053, 3306053, 3306053, 3306053, 3777758, 3777758, 3589877, 3777758, 3777758, 4378946, 4523276, 2546099, 2546099, 2546099, 2546099, 4523276, 4523276, 4523276, 4523276, 5817256, 3590520, 3590520, 2382657, 2169861]⟩,
⟨53272,102829040700,15494605172,0,0,0,0,[102741905, 102741905, 102741905, 102741905, 102741905, 105515182, 105515183, 97387662, 105515183, 105515183, 82775524, 87986220, 138013071, 138013071, 138013071, 138013071, 87986220, 87986220, 87986220, 87986220, 66491934, 110576383, 109786145, 160783161, 175429710],[3844366, 3844366, 3844366, 3844366, 3844366, 3738993, 3738993, 4070663, 3738993, 3738993, 4823991, 4523276, 2817487, 2817487, 2817487, 2817487, 4523276, 4523276, 4523276, 4523276, 6051007, 3563049, 3590520, 2390975, 2169861]⟩,
⟨58946,103115440751,18069890469,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 108078747, 108078748, 105230963, 108078748, 108078748, 87872255, 87986220, 146510938, 146510938, 146510938, 146510938, 87986220, 87986220, 87986220, 87986220, 68118931, 112393073, 109786145, 161098731, 175429710],[3486187, 3486187, 3486187, 3486187, 3486187, 3649875, 3649875, 3748874, 3649875, 3649875, 4529031, 4523276, 2630910, 2630910, 2630910, 2630910, 4523276, 4523276, 4523276, 4523276, 5903356, 3499894, 3590520, 2385721, 2169861]⟩,
⟨51784,102704460117,12969862798,0,0,0,0,[95993731, 95993731, 95993731, 95993731, 95993731, 99806624, 99806624, 92118817, 99806624, 99806624, 79351726, 87986220, 132304513, 132304513, 132304513, 132304513, 87986220, 87986220, 87986220, 87986220, 65398976, 109786145, 109786145, 160571172, 175429710],[4129577, 4129577, 4129577, 4129577, 4129577, 3968425, 3968425, 4314586, 3968425, 3968425, 5037787, 4523276, 2942823, 2942823, 2942823, 2942823, 4523276, 4523276, 4523276, 4523276, 6152111, 3590520, 3590520, 2394505, 2169861]⟩,
⟨46746,102704460117,10389388376,0,0,0,0,[131707428, 131707428, 131707428, 131707428, 131707428, 104400062, 104400062, 120496567, 104400062, 104400062, 97792142, 87986220, 163050538, 163050538, 163050538, 163050538, 87986220, 87986220, 87986220, 87986220, 71285596, 109786145, 109786145, 161712933, 175429710],[2955933, 2955933, 2955933, 2955933, 2955933, 3777759, 3777759, 3254226, 3777759, 3777759, 4053567, 4523276, 2353224, 2353224, 2353224, 2353224, 4523276, 4523276, 4523276, 4523276, 5631898, 3590520, 3590520, 2375495, 2169861]⟩,
⟨49416,102704460117,12270808535,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 104400063, 104400063, 100402980, 104400063, 104400063, 84734937, 87986220, 141280034, 141280034, 141280034, 141280034, 87986220, 87986220, 87986220, 87986220, 67117425, 109786145, 109786145, 160904480, 175429710],[3701148, 3701148, 3701148, 3701148, 3701148, 3777758, 3777758, 3943220, 3777758, 3777758, 4707477, 4523276, 2745758, 2745758, 2745758, 2745758, 4523276, 4523276, 4523276, 4523276, 5994243, 3590520, 3590520, 2388955, 2169861]⟩,
⟨48940,103319181525,12711448917,0,0,0,0,[107928138, 107928138, 107928138, 107928138, 107928138, 109902430, 109902430, 101436972, 109902430, 109902430, 85406846, 87986220, 142400318, 142400318, 142400318, 142400318, 87986220, 87986220, 87986220, 87986220, 67331914, 112822946, 109786145, 160946082, 175429710],[3655111, 3655111, 3655111, 3655111, 3655111, 3586478, 3586478, 3899519, 3586478, 3586478, 4667523, 4523276, 2721162, 2721162, 2721162, 2721162, 4523276, 4523276, 4523276, 4523276, 5974778, 3484951, 3590520, 2388262, 2169861]⟩,
⟨54848,102782237963,15118408326,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 105096251, 105096252, 107102304, 105096252, 105096252, 89088288, 87986221, 148538452, 148538452, 148538452, 148538452, 87986221, 87986221, 87986221, 87986221, 68507118, 110279505, 109786145, 161174023, 175429710],[3402941, 3402941, 3402941, 3402941, 3402941, 3753557, 3753557, 3683819, 3753557, 3753557, 4467623, 4523276, 2594847, 2594847, 2594847, 2594847, 4523276, 4523276, 4523276, 4523276, 5868128, 3573369, 3590520, 2384467, 2169861]⟩,
⟨50132,103627103524,12236674965,0,0,0,0,[108991740, 108991740, 108991740, 108991740, 108991740, 110802175, 110802175, 102267413, 110802175, 110802175, 85946482, 94698049, 143300063, 143300063, 143300063, 143300063, 94698049, 94698049, 94698049, 94698049, 67504179, 112958201, 112982428, 160979494, 176577609],[3618136, 3618136, 3618136, 3618136, 3618136, 3555199, 3555199, 3864420, 3555199, 3555199, 4635434, 4184339, 2701407, 2701407, 2701407, 2701407, 4184339, 4184339, 4184339, 4184339, 5959145, 3480249, 3479406, 2387706, 2155999]⟩,
⟨72374,121992112727,27723053214,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 136413246, 136413246, 125905739, 136413246, 136413246, 101307127, 122686606, 168911134, 168911134, 168911134, 168911134, 122686606, 122686606, 122686606, 122686606, 72407663, 116808223, 121161979, 161930568, 177364765],[2789957, 2789957, 2789957, 2789957, 2789957, 2852613, 2852613, 3102804, 2852613, 2852613, 3905007, 3192919, 2255646, 2255646, 2255646, 2255646, 3192919, 3192919, 3192919, 3192919, 5542593, 3357477, 3235599, 2371871, 2146493]⟩]
private theorem success : checkAll pk1_30_14_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_14_8_0 lg mn ≤ 115183833751517159 := by decide +kernel
theorem cert : Cert pk1_30_14_8_0 ![5000000000000,1490000000000,0,0] 115183833751517159 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_14_8_0 115183833751517159 ≤ 117725665082070158 := by decide +kernel
end pk1_30_14_8_0_v

namespace pk1_30_18_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258692368015,0,0,418518808],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![543941864455,0,0,45535466],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1246872536757,14525564895,3993221593,0],
![0,79050550941,7603881258,483896994],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838083975963,390291586953,0,494520524],
![4479647004648,0,72771703163,1070056911],
![0,0,0,153504623],
![42327724823549,691147462779,51234757302,0],
![16794677047302,202984194452,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448724826799,125408242957,27083290938,382227242]
  | some i => match i.val with
    | 1 => ![440573141267,128403773400,17214146299,406453582]
    | 3 => ![415824980403,128403773400,17214146299,432160014]
    | 4 => ![415824980403,128403773400,17214146299,432160014]
    | 5 => ![1118849662836,112359020177,17184132136,530363496]
    | 7 => ![1263413889886,112359020177,17184132136,530363496]
    | 9 => ![1135346368176,112386871893,17184132136,530363496]
    | 10 => ![1173270445330,112541526133,17184132136,530363496]
    | 12 => ![1045321119969,112359020177,18532222282,539735184]
    | 13 => ![1377690777878,112359020177,17184132136,530363496]
    | 15 => ![1108946275174,112359020177,17184132136,530363496]
    | 16 => ![1163740582972,112460935846,17184132136,530363496]
    | 17 => ![1198202928270,112376408492,17184132136,530363496]
    | 18 => ![1073186205985,112384425790,22954931013,524227902]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128372183885,17208940183,135946600,2862858,100334165,3946129,[67220893, 67220893, 67220893, 67220893, 67220893, 84037095, 84037095, 93311459, 84037095, 84037095, 121449995, 91930650, 168321974, 168321974, 168321974, 168321974, 91930650, 91930650, 91930650, 91930650, 67388104, 123213799, 119726616, 154422962, 169722927],[5984854, 5984854, 5984854, 5984854, 5984854, 4748973, 4748973, 4254360, 4748973, 4748973, 3227536, 4324088, 2265455, 2265455, 2265455, 2265455, 4324088, 4324088, 4324088, 4324088, 5969679, 3178161, 3275780, 2496871, 2242129]⟩,
⟨66736,128372183885,17208940183,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 154348225, 169722927],[6209301, 6209301, 6209301, 6209301, 6209301, 4848451, 4848451, 4348163, 4848451, 4848451, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨66736,128372183885,17208940183,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 154348225, 169722927],[6209301, 6209301, 6209301, 6209301, 6209301, 4848451, 4848451, 4348163, 4848451, 4848451, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨53888,112331280479,12451561890,0,0,0,0,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 124804219, 112399742, 112399742, 141914604, 103503336, 194418429, 194418429, 170456466, 194418429, 103503336, 103503336, 103503336, 103503336, 73920895, 123213798, 119726616, 155690054, 169722927],[3668053, 3668053, 3668053, 3668053, 3668053, 3499663, 3499663, 3133639, 3499663, 3499663, 2731826, 3812184, 1940558, 1940558, 2229916, 1940558, 3812184, 3812184, 3812184, 3812184, 5422155, 3178161, 3275780, 2475774, 2242129]⟩,
⟨49888,112331280479,10361101764,0,0,0,0,[121452922, 121452922, 121452922, 121452922, 121452922, 112399743, 112399743, 125398593, 112399743, 112399743, 148965514, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 76171713, 123213798, 119726616, 156126620, 169722927],[3227455, 3227455, 3227455, 3227455, 3227455, 3499662, 3499662, 3117001, 3499662, 3499662, 2587737, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5257719, 3178161, 3275780, 2468506, 2242129]⟩,
⟨53272,112359125512,13485540288,0,0,0,0,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 125398593, 113514862, 113514862, 142719201, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74177742, 123213798, 119726616, 155739872, 169722927],[3612924, 3612924, 3612924, 3612924, 3612924, 3460897, 3460897, 3117001, 3460897, 3460897, 2714160, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5401713, 3178161, 3275780, 2474945, 2242129]⟩,
⟨58946,112513742644,15989965019,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 125398593, 116078427, 116078427, 144568900, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74768209, 123213798, 119726616, 155854398, 169722927],[3486187, 3486187, 3486187, 3486187, 3486187, 3377906, 3377906, 3117001, 3377906, 3377906, 2673549, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5354786, 3178161, 3275780, 2473038, 2242129]⟩,
⟨51784,112331280479,10821914099,0,0,0,0,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 138328340, 104706585, 191714287, 191714287, 191714287, 191714287, 104706585, 104706585, 104706585, 104706585, 72776074, 123213798, 121316355, 155468006, 170649714],[3939650, 3939650, 3939650, 3939650, 3939650, 3672448, 3672448, 3288133, 3672448, 3672448, 2810565, 3767103, 1973213, 1973213, 1973213, 1973213, 3767103, 3767103, 3767103, 3767103, 5513271, 3178161, 3231278, 2479472, 2227582]⟩,
⟨46746,112331280479,8313939889,0,0,0,0,[125398593, 125398593, 125398593, 125398593, 125398593, 112399743, 112399743, 125398593, 112399743, 112399743, 154539202, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 77950968, 123213798, 119726616, 156471722, 169722927],[3117001, 3117001, 3117001, 3117001, 3117001, 3499662, 3499662, 3117001, 3499662, 3499662, 2494936, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5134664, 3178161, 3275780, 2462760, 2242129]⟩,
⟨49416,112331280479,10197200090,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 124060902, 111730305, 111730305, 141431582, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 73766703, 123213798, 119726616, 155660147, 169722927],[3701148, 3701148, 3701148, 3701148, 3701148, 3522934, 3522934, 3154448, 3522934, 3522934, 2742431, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5434427, 3178161, 3275780, 2476272, 2242129]⟩,
⟨48940,112433171694,10815638555,0,0,0,0,[111871235, 111871235, 111871235, 111871235, 111871235, 115434225, 115434225, 125398593, 115434225, 115434225, 144104086, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 74619830, 123213798, 119726616, 155825619, 169722927],[3518035, 3518035, 3518035, 3518035, 3518035, 3395940, 3395940, 3117001, 3395940, 3395940, 2683754, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5366527, 3178161, 3275780, 2473517, 2242129]⟩,
⟨54848,112348664622,12987216736,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095932, 125398593, 113095932, 113095932, 145784934, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 75156396, 123213798, 119726616, 155929691, 169722927],[3402941, 3402941, 3402941, 3402941, 3402941, 3475461, 3475461, 3117001, 3475461, 3475461, 2646850, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5327939, 3178161, 3275780, 2471785, 2242129]⟩,
⟨50132,112356679996,10332680918,0,0,0,0,[103166181, 103166181, 103166181, 103166181, 103166181, 109313024, 109313024, 121376849, 109313024, 109313024, 139687432, 105735340, 193597903, 193597903, 193597903, 193597903, 105735340, 105735340, 105735340, 105735340, 73209929, 123239060, 126530562, 155552156, 170719360],[3826434, 3826434, 3826434, 3826434, 3826434, 3606967, 3606967, 3229584, 3606967, 3606967, 2780725, 3731340, 1950467, 1950467, 1950467, 1950467, 3731340, 3731340, 3731340, 3731340, 5478741, 3177454, 3085313, 2478070, 2226741]⟩,
⟨72374,125377372197,27075634070,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 134698307, 134698307, 149563661, 134698307, 134698307, 158003772, 119599754, 218983186, 218983186, 202924354, 202924354, 119599754, 119599754, 119599754, 119599754, 79056941, 134074824, 131358217, 156686236, 171657981],[2789957, 2789957, 2789957, 2789957, 2789957, 2890266, 2890266, 2577778, 2890266, 2890266, 2437251, 3279332, 1705624, 1705624, 1837843, 1837843, 3279332, 3279332, 3279332, 3279332, 5058174, 2903955, 2963600, 2459188, 2215407]⟩]
private theorem success : checkAll pk1_30_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_18_0_0 lg mn ≤ 118720716192596305 := by decide +kernel
theorem cert : Cert pk1_30_18_0_0 ![5000000000000,1490000000000,0,0] 118720716192596305 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_18_0_0 118720716192596305 ≤ 121262547523149304 := by decide +kernel
end pk1_30_18_0_0_v

namespace pk1_30_18_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258692368015,0,0,418518808],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![543941864455,0,0,45535466],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1246872536757,13993984255,11597102850,0],
![0,79582131580,0,483896994],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838083975963,230075775565,0,1564577433],
![4479647004648,160215811388,72771703163,0],
![0,0,0,153504623],
![40239749151029,706982916733,22031914792,0],
![16137207159945,187148740498,23025590000,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448724842780,149319981484,22510253797,382229842]
  | some i => match i.val with
    | 1 => ![440573157248,128403773400,17214146299,406453582]
    | 3 => ![415824991448,128403773400,17214146299,432160014]
    | 4 => ![415824991448,128403773400,17214146299,432160014]
    | 5 => ![1118849678817,112359020177,17184132161,530363497]
    | 7 => ![1263413905867,112359020177,17184132161,530363497]
    | 9 => ![1135346384156,112386871893,17184132161,530363497]
    | 10 => ![1173270461311,112541526133,17184132161,530363497]
    | 12 => ![1045321131014,112359020177,18532206144,539735184]
    | 13 => ![1304458972379,112359020177,17184132161,530363497]
    | 15 => ![1108946291154,112359020177,17184132161,530363497]
    | 16 => ![1163740598953,112460935846,17184132161,530363497]
    | 17 => ![1198202944251,112376408492,17184132161,530363497]
    | 18 => ![1073186217030,112384425790,18081137090,524227903]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128372183885,17208940183,135946600,2862858,100334165,3946129,[67220893, 67220893, 67220893, 67220893, 67220893, 84037095, 84037095, 93311459, 84037095, 84037095, 121449995, 91930650, 168321974, 168321974, 168321974, 168321974, 91930650, 91930650, 91930650, 91930650, 67388104, 123213799, 119726616, 148117535, 162860960],[5984854, 5984854, 5984854, 5984854, 5984854, 4748973, 4748973, 4254360, 4748973, 4748973, 3227536, 4324088, 2265455, 2265455, 2265455, 2265455, 4324088, 4324088, 4324088, 4324088, 5969679, 3178161, 3275780, 2601856, 2356380]⟩,
⟨66736,128372183885,17208940183,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 148042798, 162860960],[6209301, 6209301, 6209301, 6209301, 6209301, 4848451, 4848451, 4348163, 4848451, 4848451, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3178161, 3275780, 2603100, 2356380]⟩,
⟨66736,128372183885,17208940183,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213799, 119726616, 148042798, 162860960],[6209301, 6209301, 6209301, 6209301, 6209301, 4848451, 4848451, 4348163, 4848451, 4848451, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3178161, 3275780, 2603100, 2356380]⟩,
⟨53888,112331280479,12451561890,0,0,0,0,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 124804219, 112399742, 112399742, 141914604, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 73920895, 123213799, 119726616, 149384627, 162860960],[3668053, 3668053, 3668053, 3668053, 3668053, 3499663, 3499663, 3133639, 3499663, 3499663, 2731826, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5422155, 3178161, 3275780, 2580759, 2356380]⟩,
⟨49888,112331280479,10361101764,0,0,0,0,[121452922, 121452922, 121452922, 121452922, 121452922, 112399742, 112399742, 125398593, 112399742, 112399742, 148965514, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 76171713, 123213799, 119726616, 149821193, 162860960],[3227455, 3227455, 3227455, 3227455, 3227455, 3499663, 3499663, 3117001, 3499663, 3499663, 2587737, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5257719, 3178161, 3275780, 2573490, 2356380]⟩,
⟨53272,112359125512,13485540288,0,0,0,0,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 125398593, 113514862, 113514862, 142719201, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74177742, 123213799, 119726616, 149434445, 162860960],[3612924, 3612924, 3612924, 3612924, 3612924, 3460897, 3460897, 3117001, 3460897, 3460897, 2714160, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5401713, 3178161, 3275780, 2579929, 2356380]⟩,
⟨58946,112513742644,15989965019,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 125398593, 116078427, 116078427, 144568900, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74768209, 123213798, 119726616, 149548971, 162860960],[3486187, 3486187, 3486187, 3486187, 3486187, 3377906, 3377906, 3117001, 3377906, 3377906, 2673549, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5354786, 3178161, 3275780, 2578023, 2356380]⟩,
⟨51784,112331280479,10821914099,0,0,0,0,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 138328340, 104706585, 191714287, 191714287, 191714287, 191714287, 104706585, 104706585, 104706585, 104706585, 72776074, 123213798, 121316355, 149162579, 163787747],[3939650, 3939650, 3939650, 3939650, 3939650, 3672448, 3672448, 3288133, 3672448, 3672448, 2810565, 3767103, 1973213, 1973213, 1973213, 1973213, 3767103, 3767103, 3767103, 3767103, 5513271, 3178161, 3231278, 2584456, 2340949]⟩,
⟨46746,112331280479,8313939889,0,0,0,0,[125398593, 125398593, 125398593, 125398593, 125398593, 112399743, 112399743, 125398593, 112399743, 112399743, 150967415, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 76810768, 123213798, 119726616, 149945144, 162860960],[3117001, 3117001, 3117001, 3117001, 3117001, 3499662, 3499662, 3117001, 3499662, 3499662, 2554406, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5213521, 3178161, 3275780, 2571426, 2356380]⟩,
⟨49416,112331280479,10197200090,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 124060902, 111730305, 111730305, 141431582, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 73766703, 123213798, 119726616, 149354720, 162860960],[3701148, 3701148, 3701148, 3701148, 3701148, 3522934, 3522934, 3154448, 3522934, 3522934, 2742431, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5434427, 3178161, 3275780, 2581257, 2356380]⟩,
⟨48940,112433171694,10815638555,0,0,0,0,[111871235, 111871235, 111871235, 111871235, 111871235, 115434225, 115434225, 125398593, 115434225, 115434225, 144104086, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74619830, 123213799, 119726616, 149520192, 162860960],[3518035, 3518035, 3518035, 3518035, 3518035, 3395940, 3395940, 3117001, 3395940, 3395940, 2683754, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5366527, 3178161, 3275780, 2578502, 2356380]⟩,
⟨54848,112348664622,12987216736,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095932, 125398593, 113095932, 113095932, 145784934, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 75156396, 123213799, 119726616, 149624264, 162860960],[3402941, 3402941, 3402941, 3402941, 3402941, 3475461, 3475461, 3117001, 3475461, 3475461, 2646850, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5327939, 3178161, 3275780, 2576769, 2356380]⟩,
⟨50132,112356679996,10332680918,0,0,0,0,[103166181, 103166181, 103166181, 103166181, 103166181, 109313024, 109313024, 121376849, 109313024, 109313024, 139687432, 105735340, 193597903, 193597903, 193597903, 193597903, 105735340, 105735340, 105735340, 105735340, 73209929, 123239060, 120784151, 149246729, 163857393],[3826434, 3826434, 3826434, 3826434, 3826434, 3606967, 3606967, 3229584, 3606967, 3606967, 2780725, 3731340, 1950467, 1950467, 1950467, 1950467, 3731340, 3731340, 3731340, 3731340, 5478741, 3177454, 3246176, 2583055, 2339790]⟩,
⟨72374,149283373284,22503694195,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 134698307, 134698307, 149563661, 134698307, 134698307, 158003772, 119599754, 218983186, 218983186, 218983186, 202924354, 119599754, 119599754, 119599754, 119599754, 79056941, 129635714, 125966779, 150380809, 164796014],[2789957, 2789957, 2789957, 2789957, 2789957, 2890266, 2890266, 2577778, 2890266, 2890266, 2437251, 3279332, 1705624, 1705624, 1705624, 1837843, 3279332, 3279332, 3279332, 3279332, 5058174, 3001419, 3101095, 2564173, 2324162]⟩]
private theorem success : checkAll pk1_30_18_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_18_16_0 lg mn ≤ 116714012061401515 := by decide +kernel
theorem cert : Cert pk1_30_18_16_0 ![5000000000000,1490000000000,0,0] 116714012061401515 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_18_16_0 116714012061401515 ≤ 119255843391954514 := by decide +kernel
end pk1_30_18_16_0_v

namespace pk1_30_18_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54884163482,0,0,520851954],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,17118688],
![849741835399,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1253918130213,13393305570,3055573785,0],
![0,80324809481,9137249756,493400638],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1729046616096,390291586953,0,1559024486],
![4479647004648,0,72771703163,0],
![42327724823549,0,0,159057570],
![0,692221594929,27054749480,0],
![16794677047302,201910062302,24180007823,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942548358125,128678574245,19743316613,461792072]
  | some i => match i.val with
    | 1 => ![440573141267,131043418778,16618425609,406453582]
    | 3 => ![415824980403,131043418778,16618425609,431497043]
    | 4 => ![415824980403,131043418778,16618425609,431497043]
    | 5 => ![757225692568,112263774439,16588411444,581807978]
    | 7 => ![981157424048,112217020960,16588411444,549276692]
    | 9 => ![778044098927,112299918928,16588411444,565535323]
    | 10 => ![828842878068,112350391096,16588411444,549276692]
    | 12 => ![699883597807,112217020960,16980165642,631488974]
    | 13 => ![1030708469726,112217020960,16588411444,549276692]
    | 15 => ![833188752268,112217020960,16588411444,549276692]
    | 16 => ![699883597807,112217020960,16588411444,631488974]
    | 17 => ![835421956748,112275898996,16588411444,549276692]
    | 18 => ![699883732589,112217020960,17104054269,631488974]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,131011195900,16613362431,135946600,2862858,100334165,3946129,[61152837, 61152837, 61152837, 61152837, 61152837, 90931436, 90931436, 100966662, 90931436, 90931436, 126768133, 95956174, 175692576, 175692576, 175692576, 175692576, 95956174, 95956174, 95956174, 95956174, 67388104, 123213798, 119726616, 154422962, 169722927],[6595610, 6595610, 6595610, 6595610, 6595610, 4374547, 4374547, 3919396, 4374547, 4374547, 3078662, 4131165, 2166686, 2166686, 2166686, 2166686, 4131165, 4131165, 4131165, 4131165, 5969679, 3178161, 3275780, 2496871, 2242129]⟩,
⟨66736,131011195900,16613362431,128310011,3035499,94698049,4184339,[58098201, 58098201, 58098201, 58098201, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 125561062, 95042491, 174019651, 174019651, 174019651, 174019651, 95042491, 95042491, 95042491, 95042491, 67002779, 123213798, 119726616, 154348225, 169722927],[6951416, 6951416, 6951416, 6951416, 6951416, 4459027, 4459027, 3997906, 4459027, 4459027, 3112453, 4169781, 2186888, 2186888, 2186888, 2186888, 4169781, 4169781, 4169781, 4169781, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨66736,131011195900,16613362431,128310011,3035499,94698049,4184339,[58098201, 58098201, 58098201, 58098201, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 125561062, 95042491, 174019651, 174019651, 174019651, 174019651, 95042491, 95042491, 95042491, 95042491, 67002779, 123213799, 119726616, 154348225, 169722927],[6951416, 6951416, 6951416, 6951416, 6951416, 4459027, 4459027, 3997906, 4459027, 4459027, 3112453, 4169781, 2186888, 2186888, 2186888, 2186888, 4169781, 4169781, 4169781, 4169781, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨53888,112236057594,12472685597,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 108586317, 108586318, 120614223, 108586318, 108586318, 139535502, 103503336, 193387337, 193387337, 193387337, 193387337, 103503336, 103503336, 103503336, 103503336, 71463753, 123213798, 119726616, 155213470, 169722927],[4246750, 4246750, 4246750, 4246750, 4246750, 3632230, 3632230, 3250933, 3632230, 3632230, 2784061, 3812184, 1953010, 1953010, 1953010, 1953010, 3812184, 3812184, 3812184, 3812184, 5617719, 3178161, 3275780, 2483710, 2242129]⟩,
⟨49888,112189315334,10391858249,0,0,0,0,[121051310, 121051310, 121051310, 121051310, 121051310, 106714413, 106714413, 121051310, 106714413, 106714413, 143349417, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74950300, 123213798, 119726616, 155889716, 169722927],[3238697, 3238697, 3238697, 3238697, 3238697, 3697304, 3697304, 3238697, 3697304, 3697304, 2700323, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5342193, 3178161, 3275780, 2472450, 2242129]⟩,
⟨53272,112272193411,13503866697,0,0,0,0,[96031722, 96031722, 96031722, 96031722, 96031722, 110033461, 110033461, 121051310, 110033461, 110033461, 140550891, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 71787889, 123213798, 119726616, 155276339, 169722927],[4127972, 4127972, 4127972, 4127972, 4127972, 3581922, 3581922, 3238697, 3581922, 3581922, 2761767, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5591921, 3178161, 3275780, 2482663, 2242129]⟩,
⟨58946,112322653468,16032254706,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 112054253, 112054253, 121051310, 112054253, 112054253, 143028525, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 72578809, 123213798, 119726616, 155429745, 169722927],[3862973, 3862973, 3862973, 3862973, 3862973, 3511673, 3511673, 3238697, 3511673, 3511673, 2707369, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5528972, 3178161, 3275780, 2480109, 2242129]⟩,
⟨51784,112189315334,10853589547,0,0,0,0,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 70570954, 123213798, 120188480, 155040304, 170158105],[4609383, 4609383, 4609383, 4609383, 4609383, 3765592, 3765592, 3371416, 3765592, 3765592, 2845467, 3812184, 1999817, 1999817, 1999817, 1999817, 3812184, 3812184, 3812184, 3812184, 5688777, 3178161, 3262851, 2486593, 2234884]⟩,
⟨46746,112189315334,8344546188,0,0,0,0,[121051310, 121051310, 121051310, 121051310, 121051310, 106714414, 106714414, 121051310, 106714414, 106714414, 143349417, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503336, 103503336, 103503336, 75721792, 123213798, 119726616, 156039354, 169722927],[3238697, 3238697, 3238697, 3238697, 3238697, 3697304, 3697304, 3238697, 3697304, 3697304, 2700323, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5288836, 3178161, 3275780, 2469959, 2242129]⟩,
⟨49416,112189315334,10227779254,0,0,0,0,[102838049, 102838049, 102838049, 102838049, 102838049, 106714413, 106714413, 121051310, 106714413, 106714413, 143240483, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 72646471, 123213798, 119726616, 155442869, 169722927],[3840302, 3840302, 3840302, 3840302, 3840302, 3697304, 3697304, 3238697, 3697304, 3697304, 2702715, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5523587, 3178161, 3275780, 2479890, 2242129]⟩,
⟨48940,112189315334,10866363364,0,0,0,0,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 70570954, 123213798, 119726616, 155040304, 169722927],[4609383, 4609383, 4609383, 4609383, 4609383, 3765592, 3765592, 3371416, 3765592, 3765592, 2845467, 3812184, 1999817, 1999817, 1999817, 1999817, 3812184, 3812184, 3812184, 3812184, 5688777, 3178161, 3275780, 2486593, 2242129]⟩,
⟨54848,112248179242,13009602691,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 109071757, 109071757, 121051310, 109071757, 109071757, 143349417, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 72681245, 123213798, 119726616, 155449613, 169722927],[3828651, 3828651, 3828651, 3828651, 3828651, 3615355, 3615355, 3238697, 3615355, 3615355, 2700323, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5520819, 3178161, 3275780, 2479778, 2242129]⟩,
⟨50132,112189315334,10369184558,0,0,0,0,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 70570954, 123213798, 120334539, 155040304, 170295726],[4609383, 4609383, 4609383, 4609383, 4609383, 3765592, 3765592, 3371416, 3765592, 3765592, 2845467, 3812184, 1999817, 1999817, 1999817, 1999817, 3812184, 3812184, 3812184, 3812184, 5688777, 3178161, 3258762, 2486593, 2232592]⟩,
⟨63174,128646918794,19737471516,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 121153441, 121153441, 134523979, 121153441, 121153441, 148574332, 112462211, 205914582, 205914582, 205914582, 205914582, 112462211, 112462211, 112462211, 112462211, 74349163, 127006467, 123411944, 155773121, 170902242],[3370697, 3370697, 3370697, 3370697, 3370697, 3235838, 3235838, 2894093, 3235838, 3235838, 2594250, 3497491, 1813224, 1813224, 1813224, 1813224, 3497491, 3497491, 3497491, 3497491, 5388070, 3071990, 3172614, 2474391, 2224533]⟩]
private theorem success : checkAll pk1_30_18_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_18_2_0 lg mn ≤ 110755950238536678 := by decide +kernel
theorem cert : Cert pk1_30_18_2_0 ![5000000000000,1490000000000,0,0] 110755950238536678 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_18_2_0 110755950238536678 ≤ 113189941699027577 := by decide +kernel
end pk1_30_18_2_0_v

namespace pk1_30_22_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258692368015,0,0,418518808],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![228742720925,0,0,39962810],
![0,0,0,0],
![0,0,0,2897438],
![0,0,0,0],
![0,0,0,0],
![1497799101449,23680647373,9667627828,505038503],
![0,80107896516,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1902356554800,389708289699,0,1673082271],
![4479647004648,0,73836660327,0],
![0,0,0,0],
![40239749151029,707337444001,22211614777,0],
![16137207159945,186794213230,22845890015,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448724842781,115779112158,28924828839,382227080]
  | some i => match i.val with
    | 1 => ![440573157249,124573084619,18078664156,406453582]
    | 3 => ![415824991449,124573084619,18078664156,432160014]
    | 4 => ![415824991449,124573084619,18078664156,432160014]
    | 5 => ![1072010665272,102729889378,18048650018,556896992]
    | 7 => ![1234206743711,102729889378,18048650018,556896992]
    | 9 => ![1068772783687,102854499860,18048650018,556896992]
    | 10 => ![1173270461312,103140968647,18075273850,556896992]
    | 12 => ![998575114663,102729889378,19762427797,565755261]
    | 13 => ![1376657307623,102729889378,18048650018,556896992]
    | 15 => ![1108946291155,102729889378,18048650018,556896992]
    | 16 => ![1122722354737,103344758319,18048650018,556896992]
    | 17 => ![1198202944252,102807685891,18048650018,556896992]
    | 18 => ![1138091790631,103484421919,22815624581,493716665]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124542414249,18073250605,135946600,2862858,100334165,3946129,[67220893, 67220893, 67220893, 67220893, 67220893, 75466498, 75466498, 69653538, 75466498, 75466498, 118315194, 89557786, 187224499, 187224499, 187224499, 187224499, 89557786, 89557786, 89557786, 89557786, 67388104, 123213798, 119726616, 148117535, 162860960],[5984854, 5984854, 5984854, 5984854, 5984854, 5306492, 5306492, 5764089, 5306492, 5306492, 3315291, 4443914, 2027430, 2027430, 2027430, 2027430, 4443914, 4443914, 4443914, 4443914, 5969679, 3178161, 3275780, 2601856, 2356380]⟩,
⟨66736,124542414249,18073250605,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 73453926, 73453926, 67795989, 73453926, 73453926, 117108122, 88644102, 187224499, 187224499, 187224499, 187224499, 88644102, 88644102, 88644102, 88644102, 67002779, 123213798, 119726616, 148042798, 162860960],[6209301, 6209301, 6209301, 6209301, 6209301, 5459321, 5459321, 5932663, 5459321, 5459321, 3349081, 4490054, 2027430, 2027430, 2027430, 2027430, 4490054, 4490054, 4490054, 4490054, 6004648, 3178161, 3275780, 2603100, 2356380]⟩,
⟨66736,124542414249,18073250605,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 73453926, 73453926, 67795989, 73453926, 73453926, 117108122, 88644102, 187224499, 187224499, 187224499, 187224499, 88644102, 88644102, 88644102, 88644102, 67002779, 123213798, 119726616, 148042798, 162860960],[6209301, 6209301, 6209301, 6209301, 6209301, 5459321, 5459321, 5932663, 5459321, 5459321, 3349081, 4490054, 2027430, 2027430, 2027430, 2027430, 4490054, 4490054, 4490054, 4490054, 6004648, 3178161, 3275780, 2603100, 2356380]⟩,
⟨53888,102704460117,14587121316,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 104400062, 104400062, 97630684, 104400062, 104400062, 136495289, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 73191624, 123213799, 119726616, 149243179, 162860960],[3831211, 3831211, 3831211, 3831211, 3831211, 3777759, 3777759, 4060391, 3777759, 3777759, 2850812, 3974053, 2027430, 2027430, 2027430, 2027430, 3974053, 3974053, 3974053, 3974053, 5480198, 3178161, 3275780, 2583114, 2356380]⟩,
⟨49888,102704460117,12446734469,0,0,0,0,[118645210, 118645210, 118645210, 118645210, 118645210, 104400062, 104400062, 109804656, 104400062, 104400062, 144406173, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 75716967, 123213798, 119726616, 149732991, 162860960],[3306053, 3306053, 3306053, 3306053, 3306053, 3777759, 3777759, 3589877, 3777759, 3777759, 2677121, 3974053, 2027430, 2027430, 2027430, 2027430, 3974053, 3974053, 3974053, 3974053, 5289170, 3178161, 3275780, 2574959, 2356380]⟩,
⟨53272,102829040700,15494605172,0,0,0,0,[102741905, 102741905, 102741905, 102741905, 102741905, 105515182, 105515182, 97387662, 105515182, 105515182, 136337368, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 73141212, 123213798, 119726616, 149233401, 162860960],[3844366, 3844366, 3844366, 3844366, 3844366, 3738993, 3738993, 4070663, 3738993, 3738993, 2854279, 3974053, 2027430, 2027430, 2027430, 2027430, 3974053, 3974053, 3974053, 3974053, 5484210, 3178161, 3275780, 2583277, 2356380]⟩,
⟨58946,103115440751,18069890469,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 108078747, 108078748, 105230963, 108078748, 108078748, 141434098, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 74768209, 123213799, 119726616, 149548971, 162860960],[3486187, 3486187, 3486187, 3486187, 3486187, 3649875, 3649875, 3748874, 3649875, 3649875, 2742376, 3974053, 2027430, 2027430, 2027430, 2027430, 3974053, 3974053, 3974053, 3974053, 5354786, 3178161, 3275780, 2578023, 2356380]⟩,
⟨51784,102704460117,12969862798,0,0,0,0,[95993731, 95993731, 95993731, 95993731, 95993731, 99806624, 99806624, 92118817, 99806624, 99806624, 132913570, 100607916, 198803656, 198803656, 198803656, 198803656, 100607916, 100607916, 100607916, 100607916, 72048254, 123213798, 121747506, 149021412, 163670910],[4129577, 4129577, 4129577, 4129577, 4129577, 3968425, 3968425, 4314586, 3968425, 3968425, 2929451, 3934559, 1887604, 1887604, 1887604, 1887604, 3934559, 3934559, 3934559, 3934559, 5571199, 3178161, 3219208, 2586806, 2342895]⟩,
⟨46746,102704460117,10389388376,0,0,0,0,[131707428, 131707428, 131707428, 131707428, 131707428, 104400062, 104400062, 120496567, 104400062, 104400062, 151353986, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 77934874, 123213798, 119726616, 150163174, 162860960],[2955933, 2955933, 2955933, 2955933, 2955933, 3777759, 3777759, 3254226, 3777759, 3777759, 2547969, 3974053, 2027430, 2027430, 2027430, 2027430, 3974053, 3974053, 3974053, 3974053, 5135777, 3178161, 3275780, 2567796, 2356380]⟩,
⟨49416,102704460117,12270808535,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 104400063, 104400063, 100402980, 104400063, 104400063, 138296781, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 73766703, 123213799, 119726616, 149354720, 162860960],[3701148, 3701148, 3701148, 3701148, 3701148, 3777758, 3777758, 3943220, 3777758, 3777758, 2811258, 3974053, 2027430, 2027430, 2027430, 2027430, 3974053, 3974053, 3974053, 3974053, 5434427, 3178161, 3275780, 2581257, 2356380]⟩,
⟨48940,103319181525,12711448917,0,0,0,0,[107928138, 107928138, 107928138, 107928138, 107928138, 109902430, 109902430, 101436972, 109902430, 109902430, 138968689, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 73981192, 123213799, 119726616, 149396322, 162860960],[3655111, 3655111, 3655111, 3655111, 3655111, 3586478, 3586478, 3899519, 3586478, 3586478, 2796506, 3974053, 2027430, 2027430, 2027430, 2027430, 3974053, 3974053, 3974053, 3974053, 5417356, 3178161, 3275780, 2580564, 2356380]⟩,
⟨54848,102782237963,15118408326,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 105096251, 105096252, 107102304, 105096252, 105096252, 142650132, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 75156396, 123213799, 119726616, 149624264, 162860960],[3402941, 3402941, 3402941, 3402941, 3402941, 3753557, 3753557, 3683819, 3753557, 3753557, 2715677, 3974053, 2027430, 2027430, 2027430, 2027430, 3974053, 3974053, 3974053, 3974053, 5327939, 3178161, 3275780, 2576769, 2356380]⟩,
⟨50132,103458811614,12273380846,0,0,0,0,[109405579, 109405579, 109405579, 109405579, 109405579, 111152258, 111152258, 102590530, 111152258, 111152258, 139718293, 105758699, 219428413, 219428413, 219428413, 219428413, 105758699, 105758699, 105758699, 105758699, 74220484, 123964045, 125347110, 149442735, 164019618],[3603750, 3603750, 3603750, 3603750, 3603750, 3543029, 3543029, 3850764, 3543029, 3543029, 2780048, 3730528, 1701958, 1701958, 1701958, 1701958, 3730528, 3730528, 3730528, 3730528, 5398311, 3157159, 3118442, 2579791, 2337089]⟩,
⟨72374,115750551835,28916730108,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 136413246, 136413246, 125905739, 136413246, 136413246, 154868971, 117226890, 250671240, 250671240, 202924354, 258215728, 117226890, 117226890, 117226890, 117226890, 79056941, 134074824, 132510087, 150380809, 164796014],[2789957, 2789957, 2789957, 2789957, 2789957, 2852613, 2852613, 3102804, 2852613, 2852613, 2489445, 3345757, 1444722, 1444722, 1837843, 1406072, 3345757, 3345757, 3345757, 3345757, 5058174, 2903955, 2938310, 2564173, 2324162]⟩]
private theorem success : checkAll pk1_30_22_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_22_16_0 lg mn ≤ 115274447637824441 := by decide +kernel
theorem cert : Cert pk1_30_22_16_0 ![5000000000000,1490000000000,0,0] 115274447637824441 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_22_16_0 115274447637824441 ≤ 117816278968377440 := by decide +kernel
end pk1_30_22_16_0_v

namespace pk1_30_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447127813427,0,0,368245456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,36359273],
![307207007912,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![722334130087,75415766708,9723020479,483053935],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2219713069153,262417386797,0,1788826606],
![4093671169650,138215336054,67885959930,0],
![0,0,0,61658630],
![42880160894602,698077447558,34373313834,0],
![16794677047302,203848374541,23248883798,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2003030897266,139506934047,30489338130,328886937]
  | some i => match i.val with
    | 1 => ![440573468959,127630538931,17586531574,406454557]
    | 3 => ![440573468959,127630538931,17586531574,406454557]
    | 4 => ![440573468959,127630538931,17586531574,406454557]
    | 5 => ![1397962799897,112384068538,17556517411,603837397]
    | 7 => ![1449891426857,112384068538,17556517411,603837397]
    | 9 => ![1372081271281,112386871893,17556517411,603837397]
    | 10 => ![1529883460299,112856219146,17556517411,603837397]
    | 12 => ![1320852813810,112871221815,20944770742,525404856]
    | 13 => ![1821800108604,112384068538,17556517411,603837397]
    | 15 => ![1461524024751,112384068538,17556517411,603837397]
    | 16 => ![1614559130183,114326210589,19148132607,548520108]
    | 17 => ![1577940735898,112384068538,17556517411,603837397]
    | 18 => ![1629323629042,115880258787,23901505580,409158864]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126722536272,17581236107,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 80772198, 80772198, 89686247, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 4943116, 4943116, 4437427, 4943116, 4943116, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨66736,126722536272,17581236107,135946601,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 80772198, 80772198, 89686247, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 4943116, 4943116, 4437427, 4943116, 4943116, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨66736,126722536272,17581236107,135946601,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 80772198, 80772198, 89686247, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 4943116, 4943116, 4437427, 4943116, 4943116, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨53888,112356322830,12446006636,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 113402623, 113402623, 127985008, 113402623, 113402623, 118397947, 98102844, 164092029, 164092029, 164092029, 164092029, 98102844, 98102845, 98102845, 98102845, 72355659, 115463910, 112196064, 155889152, 169722927],[3520158, 3520158, 3520158, 3520158, 3520158, 3464799, 3464799, 3044597, 3464799, 3464799, 3312975, 4040436, 2335883, 2335883, 2335883, 2335883, 4040436, 4040436, 4040436, 4040436, 5546732, 3395109, 3506743, 2472460, 2242129]⟩,
⟨49888,112356322830,10355676386,0,0,0,0,[115963447, 115963447, 115963447, 115963447, 115963447, 113402623, 113402623, 128116082, 113402623, 113402623, 120930686, 98102844, 167602244, 167602244, 167602244, 167602244, 98102844, 98102844, 98102844, 98102844, 73164170, 115463911, 112196064, 156045970, 169722927],[3381125, 3381125, 3381125, 3381125, 3381125, 3464799, 3464799, 3040928, 3464799, 3464799, 3242074, 4040436, 2277438, 2277438, 2277438, 2277438, 4040436, 4040436, 4040436, 4040436, 5482383, 3395109, 3506743, 2469849, 2242129]⟩,
⟨53272,112359125512,13485540288,0,0,0,0,[109740122, 109740122, 109740122, 109740122, 109740122, 113514862, 113514862, 126042404, 113514862, 113514862, 117135605, 98102844, 162342504, 162342504, 162342504, 162342504, 98102844, 98102844, 98102844, 98102844, 71952690, 115463910, 112196064, 155810993, 169722927],[3592120, 3592120, 3592120, 3592120, 3592120, 3460897, 3460897, 3098978, 3460897, 3460897, 3348312, 4040436, 2365012, 2365012, 2365012, 2365012, 4040436, 4040436, 4040436, 4040436, 5578805, 3395109, 3506743, 2473761, 2242129]⟩,
⟨58946,112828360149,15920337446,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 118593940, 118593940, 128116082, 118593941, 118593941, 124832175, 98102844, 173009460, 173009460, 173009460, 173009460, 98102844, 98102844, 98102844, 98102844, 74409618, 115463910, 112196064, 156287536, 169722927],[3202027, 3202027, 3202027, 3202027, 3202027, 3307488, 3307488, 3040928, 3307488, 3307488, 3132857, 4040436, 2199087, 2199087, 2199087, 2199087, 4040436, 4040436, 4040436, 4040436, 5383258, 3395109, 3506743, 2465826, 2242129]⟩,
⟨51784,112843359218,10707658423,0,0,0,0,[105642827, 105642827, 105642827, 105642827, 105642827, 110051970, 110051970, 122197345, 110051970, 110051970, 114637011, 104959329, 158879611, 158879611, 158879611, 158879611, 104959329, 104959329, 104959329, 104959329, 71155079, 115948296, 116191079, 155656289, 170805546],[3734556, 3734556, 3734556, 3734556, 3734556, 3581279, 3581279, 3206615, 3581279, 3581279, 3421887, 3758317, 2422669, 2422669, 2422669, 2422669, 3758317, 3758317, 3758317, 3758317, 5642286, 3381549, 3374753, 2476337, 2225701]⟩,
⟨46746,112356322830,8308541003,0,0,0,0,[128116082, 128116082, 128116082, 128116082, 128116082, 113402623, 113402623, 128116082, 113402623, 113402623, 139069987, 98102844, 184274262, 184274262, 184274262, 184274262, 98102844, 98102844, 98102844, 98102844, 78954667, 115463910, 112196064, 157169088, 169722927],[3040928, 3040928, 3040928, 3040928, 3040928, 3464799, 3464799, 3040928, 3464799, 3464799, 2794282, 4040436, 2063056, 2063056, 2063056, 2063056, 4040436, 4040436, 4040436, 4040436, 5065247, 3395109, 3506743, 2451149, 2242129]⟩,
⟨49416,112356322830,10191805990,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 113402623, 113402623, 128116082, 113402623, 113402623, 121498049, 98102845, 168388574, 168388574, 168388574, 168388574, 98102845, 98102845, 98102845, 98102845, 73345286, 115463910, 112196064, 156081099, 169722927],[3355080, 3355080, 3355080, 3355080, 3355080, 3464799, 3464799, 3040928, 3464799, 3464799, 3226191, 4040436, 2264346, 2264346, 2264346, 2264346, 4040436, 4040436, 4040436, 4040436, 5467968, 3395109, 3506743, 2469264, 2242129]⟩,
⟨48940,114297998879,10427733956,0,0,0,0,[129133696, 129133696, 129133696, 129133696, 129133696, 129345521, 129345521, 139730928, 129345521, 129345521, 128962109, 103826708, 178733286, 178733286, 178733286, 178733286, 103826708, 103826708, 103826708, 103826708, 75727992, 117395020, 114072519, 156543246, 171490964],[3012441, 3012441, 3012441, 3012441, 3012441, 3007791, 3007791, 2779770, 3007791, 3007791, 3017245, 3798517, 2129968, 2129968, 2129968, 2129968, 3798517, 3798517, 3798517, 3798517, 5288407, 3341050, 3441511, 2461569, 2217424]⟩,
⟨54848,112356322830,12985510654,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 113402622, 113402622, 128116082, 113402622, 113402622, 127176096, 98102844, 176257986, 176257986, 176257986, 176257986, 98102844, 98102844, 98102844, 98102844, 75157854, 115463910, 112196064, 156432663, 169722927],[3094429, 3094429, 3094429, 3094429, 3094429, 3464799, 3464799, 3040928, 3464799, 3464799, 3067242, 4040436, 2159859, 2159859, 2159859, 2159859, 4040436, 4040436, 4040436, 4040436, 5327838, 3395109, 3506743, 2463410, 2242129]⟩,
⟨50132,115851674194,9570393289,0,0,0,0,[130314557, 130314557, 130314557, 130314557, 130314557, 130903669, 130903669, 145350245, 130903669, 130903669, 129682217, 117426958, 179731310, 179731310, 179731310, 179731310, 117426958, 117426958, 117426958, 117426958, 75957867, 118940240, 119676958, 156587832, 171576538],[2986515, 2986515, 2986515, 2986515, 2986515, 2973580, 2973580, 2656394, 2973580, 2973580, 3000398, 3340156, 2117916, 2117916, 2117916, 2117916, 3340156, 3340156, 3340156, 3340156, 5272509, 3297794, 3277170, 2460827, 2216390]⟩,
⟨80774,139472680413,30480817807,0,0,0,0,[160203981, 160203981, 160203981, 160203981, 160203981, 156165184, 156165184, 170456466, 156165184, 156165184, 147909254, 135422721, 204992825, 204992825, 202924354, 204992825, 135422721, 135422721, 135422721, 135422721, 81776372, 131110393, 127399722, 157716382, 172510582],[2400618, 2400618, 2400618, 2400618, 2400618, 2467864, 2467864, 2229916, 2467864, 2467864, 2605324, 2874361, 1820813, 1820813, 1837843, 1820813, 2874361, 2874361, 2874361, 2874361, 4883404, 2969041, 3060982, 2442036, 2205111]⟩]
private theorem success : checkAll pk1_30_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_24_0_0 lg mn ≤ 125527422614357428 := by decide +kernel
theorem cert : Cert pk1_30_24_0_0 ![5000000000000,1490000000000,0,0] 125527422614357428 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_24_0_0 125527422614357428 ≤ 128167716434967127 := by decide +kernel
end pk1_30_24_0_0_v

namespace pk1_30_26_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258692368015,0,0,418518808],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![543941864455,0,0,45535466],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![698783207512,75440815069,330023324,0],
![0,0,9765382430,479307083],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2219713069152,260742294908,67885959930,548941158],
![4093671169650,139890427943,0,1179710381],
![42880160894602,0,0,121833699],
![0,698941627647,33798546716,0],
![16794677047302,202984194452,23823650916,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448724826800,130189152758,26168958504,382227188]
  | some i => match i.val with
    | 1 => ![440573141268,128403773400,17214146299,406453582]
    | 3 => ![415824980404,129280582459,17214146299,432160014]
    | 4 => ![415824980404,129280582459,17214146299,432160014]
    | 5 => ![1118849662837,112359020177,17184132136,598408054]
    | 7 => ![1263413889887,112359020177,17184132136,598408054]
    | 9 => ![1135346368177,112386871893,17184132136,598408054]
    | 10 => ![1173270445331,112541526133,17184132136,598408054]
    | 12 => ![1045321119970,112359020177,18532222746,598405067]
    | 13 => ![1377690777879,112359020177,17184132136,598408054]
    | 15 => ![1108946275175,112359020177,17184132136,598408054]
    | 16 => ![1163740582973,112460935846,17184132136,598408054]
    | 17 => ![1198202928271,112376408492,17184132136,598408054]
    | 18 => ![1067860528130,112592673998,18900792621,538733544]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128372183885,17208940183,135946600,2862858,100334165,3946129,[67220893, 67220893, 67220893, 67220893, 67220893, 84037095, 84037095, 93311459, 84037095, 84037095, 94717737, 86721645, 131272764, 131272764, 131272764, 131272764, 86721645, 86721645, 86721645, 86721645, 64796372, 115463910, 112196064, 154422962, 169722927],[5984854, 5984854, 5984854, 5984854, 5984854, 4748973, 4748973, 4254360, 4748973, 4748973, 4183507, 4589340, 2965476, 2965476, 2965476, 2965476, 4589340, 4589340, 4589340, 4589340, 6213965, 3395109, 3506743, 2496871, 2242129]⟩,
⟨66736,128372183885,17208940183,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[6209301, 6209301, 6209301, 6209301, 6209301, 4848451, 4848451, 4348163, 4848451, 4848451, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨66736,128372183885,17208940183,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[6209301, 6209301, 6209301, 6209301, 6209301, 4848451, 4848451, 4348163, 4848451, 4848451, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨53888,112331280479,12451561890,0,0,0,0,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 124804219, 112399742, 112399742, 115182346, 98102844, 159635411, 159635411, 159635411, 159635411, 98102845, 98102845, 98102845, 98102845, 71329163, 115463910, 112196064, 155690054, 169722927],[3668053, 3668053, 3668053, 3668053, 3668053, 3499663, 3499663, 3133639, 3499663, 3499663, 3402991, 4040436, 2410085, 2410085, 2410085, 2410085, 4040436, 4040436, 4040436, 4040436, 5628431, 3395109, 3506743, 2475774, 2242129]⟩,
⟨49888,112331280479,10361101764,0,0,0,0,[121452922, 121452922, 121452922, 121452922, 121452922, 112399742, 112399742, 125398593, 112399742, 112399742, 122233256, 98102844, 169407524, 169407524, 169407524, 169407524, 98102845, 98102845, 98102845, 98102845, 73579981, 115463911, 112196064, 156126620, 169722927],[3227455, 3227455, 3227455, 3227455, 3227455, 3499663, 3499663, 3117001, 3499663, 3499663, 3205610, 4040436, 2247381, 2247381, 2247381, 2247381, 4040436, 4040436, 4040436, 4040436, 5449289, 3395109, 3506743, 2468506, 2242129]⟩,
⟨53272,112359125512,13485540288,0,0,0,0,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 125398593, 113514862, 113514862, 115986943, 98102844, 160750531, 160750531, 160750531, 160750531, 98102844, 98102844, 98102844, 98102844, 71586010, 115463910, 112196064, 155739872, 169722927],[3612924, 3612924, 3612924, 3612924, 3612924, 3460897, 3460897, 3117001, 3460897, 3460897, 3380467, 4040436, 2391518, 2391518, 2391518, 2391518, 4040436, 4040436, 4040436, 4040436, 5607989, 3395109, 3506743, 2474945, 2242129]⟩,
⟨58946,112513742644,15989965019,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 125398593, 116078427, 116078427, 117836642, 98102844, 163314096, 163314096, 163314096, 163314096, 98102844, 98102844, 98102844, 98102844, 72176477, 115463910, 112196064, 155854398, 169722927],[3486187, 3486187, 3486187, 3486187, 3486187, 3377906, 3377906, 3117001, 3377906, 3377906, 3328688, 4040436, 2348835, 2348835, 2348835, 2348835, 4040436, 4040436, 4040436, 4040436, 5560993, 3395109, 3506743, 2473038, 2242129]⟩,
⟨51784,112331280479,10821914099,0,0,0,0,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 111596082, 98102844, 154665077, 154665077, 154665077, 154665077, 98102845, 98102845, 98102845, 98102845, 70184342, 115463910, 113785804, 155468006, 170649714],[3939650, 3939650, 3939650, 3939650, 3939650, 3672448, 3672448, 3288133, 3672448, 3672448, 3527600, 4040436, 2492840, 2492840, 2492840, 2492840, 4040436, 4040436, 4040436, 4040436, 5719547, 3395109, 3451478, 2479472, 2227582]⟩,
⟨46746,112331280479,8313939889,0,0,0,0,[125398593, 125398593, 125398593, 125398593, 125398593, 112399742, 112399742, 125398593, 112399742, 112399742, 127806945, 98102844, 177132302, 177132302, 177132302, 177132302, 98102844, 98102844, 98102844, 98102844, 75359236, 115463910, 112196064, 156471722, 169722927],[3117001, 3117001, 3117001, 3117001, 3117001, 3499663, 3499663, 3117001, 3499663, 3499663, 3049582, 4040436, 2149301, 2149301, 2149301, 2149301, 4040436, 4040436, 4040436, 4040436, 5313911, 3395109, 3506743, 2462760, 2242129]⟩,
⟨49416,112331280479,10197200090,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 124060902, 111730305, 111730305, 114699324, 98102844, 158965974, 158965974, 158965974, 158965974, 98102845, 98102845, 98102845, 98102845, 71174971, 115463910, 112196064, 155660147, 169722927],[3701148, 3701148, 3701148, 3701148, 3701148, 3522934, 3522934, 3154448, 3522934, 3522934, 3419721, 4040436, 2421231, 2421231, 2421231, 2421231, 4040436, 4040436, 4040436, 4040436, 5640703, 3395109, 3506743, 2476272, 2242129]⟩,
⟨48940,112433171694,10815638555,0,0,0,0,[111871235, 111871235, 111871235, 111871235, 111871235, 115434225, 115434225, 125398593, 115434225, 115434225, 117371828, 98102845, 162669894, 162669894, 162669894, 162669894, 98102845, 98102845, 98102845, 98102845, 72028098, 115463911, 112196064, 155825619, 169722927],[3518035, 3518035, 3518035, 3518035, 3518035, 3395940, 3395940, 3117001, 3395940, 3395940, 3341699, 4040436, 2359561, 2359561, 2359561, 2359561, 4040436, 4040436, 4040436, 4040436, 5572803, 3395109, 3506743, 2473517, 2242129]⟩,
⟨54848,112348664622,12987216736,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095932, 125398593, 113095932, 113095932, 119052676, 98102845, 164999442, 164999442, 164999442, 164999442, 98102845, 98102845, 98102845, 98102845, 72564664, 115463911, 112196064, 155929691, 169722927],[3402941, 3402941, 3402941, 3402941, 3402941, 3475461, 3475461, 3117001, 3475461, 3475461, 3294646, 4040436, 2320775, 2320775, 2320775, 2320775, 4040436, 4040436, 4040436, 4040436, 5530098, 3395109, 3506743, 2471785, 2242129]⟩,
⟨50132,112564878237,10287271130,0,0,0,0,[102654210, 102654210, 102654210, 102654210, 102654210, 108953018, 108953018, 120977112, 108953018, 108953018, 112695418, 103181646, 156188687, 156188687, 156188687, 156188687, 103181646, 103181646, 103181646, 103181646, 70535276, 115696237, 114220334, 155536073, 170706049],[3848072, 3848072, 3848072, 3848072, 3848072, 3619482, 3619482, 3240774, 3619482, 3619482, 3489384, 3825780, 2467472, 2467472, 2467472, 2467472, 3825780, 3825780, 3825780, 3825780, 5691616, 3388605, 3436373, 2478338, 2226902]⟩,
⟨72374,130157134855,26161521023,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 134698307, 134698307, 149563661, 134698307, 134698307, 131271514, 120189544, 181933976, 181933976, 181933976, 181933976, 120189544, 120189544, 120189544, 120189544, 76465209, 126324936, 122749702, 156686236, 171657981],[2789957, 2789957, 2789957, 2789957, 2789957, 2890266, 2890266, 2577778, 2890266, 2890266, 2965504, 3262821, 2091317, 2091317, 2091317, 2091317, 3262821, 3262821, 3262821, 3262821, 5237421, 3091069, 3191153, 2459188, 2215407]⟩]
private theorem success : checkAll pk1_30_26_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_0_0 lg mn ≤ 116941301996995288 := by decide +kernel
theorem cert : Cert pk1_30_26_0_0 ![5000000000000,1490000000000,0,0] 116941301996995288 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_0_0 116941301996995288 ≤ 119483133327548287 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54884163482,0,0,520851954],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![849741835399,0,0,17118688],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![22606755242,33003646503,0,544259743],
![0,19171299394,8942987155,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533292080905,306103060127,62628631620,2013497532],
![3491344688469,111765683419,0,0],
![43743093049890,0,0,0],
![0,706286199749,40416391596,0],
![16794677047302,201811470044,24211273636,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942548358126,116488722529,22092322638,461788801]
  | some i => match i.val with
    | 1 => ![440573141268,131043418778,16618425609,406453582]
    | 3 => ![415824980404,131043418778,16618425609,431497043]
    | 4 => ![415824980404,131043418778,16618425609,431497043]
    | 5 => ![757225692569,112263774439,16588411444,642335848]
    | 7 => ![981157424049,112217020960,16588411444,642335848]
    | 9 => ![778044098928,112299918928,16588411444,642335848]
    | 10 => ![828842878069,112350391096,16588411444,642335848]
    | 12 => ![699883597808,112217020960,16980165642,642333352]
    | 13 => ![1018146694524,112217020960,16588411444,642335848]
    | 15 => ![823225759504,112217020960,16588411444,642335848]
    | 16 => ![682103727083,113465989220,16588411444,649366558]
    | 17 => ![835421956749,112275898996,16588411444,642335848]
    | 18 => ![686883813358,112217020960,17074804450,644560404]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,131011195900,16613362431,135946600,2862858,100334165,3946129,[61152837, 61152837, 61152837, 61152837, 61152837, 90931436, 90931436, 100966662, 90931436, 90931436, 66712717, 80791520, 92459585, 92459585, 92459585, 92459585, 80791520, 80791520, 80791520, 80791520, 60738826, 103705392, 103936882, 154422962, 169722927],[6595610, 6595610, 6595610, 6595610, 6595610, 4374547, 4374547, 3919396, 4374547, 4374547, 6030971, 4941967, 4297378, 4297378, 4297378, 4297378, 4941967, 4941967, 4941967, 4941967, 6643332, 3803644, 3793860, 2496871, 2242129]⟩,
⟨66736,131011195900,16613362431,128310011,3035499,94698049,4184339,[58098201, 58098201, 58098201, 58098201, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358206, 103936882, 154348225, 169722927],[6951416, 6951416, 6951416, 6951416, 6951416, 4459027, 4459027, 3997906, 4459027, 4459027, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨66736,131011195900,16613362431,128310011,3035499,94698049,4184339,[58098201, 58098201, 58098201, 58098201, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358206, 103936882, 154348225, 169722927],[6951416, 6951416, 6951416, 6951416, 6951416, 4459027, 4459027, 3997906, 4459027, 4459027, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨53888,112236057594,12472685597,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 108586317, 108586318, 120614223, 108586318, 108586318, 79480085, 91816082, 110154346, 110154346, 110154346, 110154346, 91816082, 91816082, 91816082, 91816082, 64814475, 104026232, 103936882, 155213470, 169722927],[4246750, 4246750, 4246750, 4246750, 4246750, 3632230, 3632230, 3250933, 3632230, 3632230, 5028909, 4329874, 3577720, 3577720, 3577720, 3577720, 4329874, 4329874, 4329874, 4329874, 6212106, 3790754, 3793860, 2483710, 2242129]⟩,
⟨49888,112189315334,10391858249,0,0,0,0,[121051310, 121051310, 121051310, 121051310, 121051310, 106714413, 106714413, 121051310, 106714413, 106714413, 90402036, 91816082, 125291476, 125291476, 125291476, 125291476, 91816082, 91816082, 91816082, 91816082, 68301022, 103936882, 103936882, 155889716, 169722927],[3238697, 3238697, 3238697, 3238697, 3238697, 3697304, 3697304, 3238697, 3697304, 3697304, 4401281, 4329874, 3119999, 3119999, 3119999, 3119999, 4329874, 4329874, 4329874, 4329874, 5886831, 3793860, 3793860, 2472450, 2242129]⟩,
⟨53272,112272193411,13503866697,0,0,0,0,[96031722, 96031722, 96031722, 96031722, 96031722, 110033461, 110033461, 121051310, 110033461, 110033461, 80495474, 91816082, 111561611, 111561611, 111561611, 111561611, 91816082, 91816082, 91816082, 91816082, 65138611, 104095307, 103936882, 155276339, 169722927],[4127972, 4127972, 4127972, 4127972, 4127972, 3581922, 3581922, 3238697, 3581922, 3581922, 4959571, 4329874, 3528799, 3528799, 3528799, 3528799, 4329874, 4329874, 4329874, 4329874, 6178836, 3788353, 3793860, 2482663, 2242129]⟩,
⟨58946,112322653468,16032254706,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 112054253, 112054253, 121051310, 112054253, 112054253, 82973108, 91816082, 114995454, 114995454, 114995454, 114995454, 91816082, 91816082, 91816082, 91816082, 65929531, 104191764, 103936882, 155429745, 169722927],[3862973, 3862973, 3862973, 3862973, 3862973, 3511673, 3511673, 3238697, 3511673, 3511673, 4812242, 4329874, 3409427, 3409427, 3409427, 3409427, 4329874, 4329874, 4329874, 4329874, 6102046, 3785000, 3793860, 2480109, 2242129]⟩,
⟨51784,112189315334,10853589547,0,0,0,0,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 76683307, 91816082, 106278189, 106278189, 106278189, 106278189, 91816082, 91816082, 91816082, 91816082, 63921676, 103936882, 104398746, 155040304, 170158105],[4609383, 4609383, 4609383, 4609383, 4609383, 3765592, 3765592, 3371416, 3765592, 3765592, 5222337, 4329874, 3712468, 3712468, 3712468, 3712468, 4329874, 4329874, 4329874, 4329874, 6303746, 3793860, 3777804, 2486593, 2234884]⟩,
⟨46746,112189315334,8344546188,0,0,0,0,[121051310, 121051310, 121051310, 121051310, 121051310, 106714413, 106714413, 121051310, 106714413, 106714413, 92206133, 91816082, 127791839, 127791839, 127791839, 127791839, 91816083, 91816082, 91816082, 91816082, 68876932, 103936882, 103936882, 156001419, 169722927],[3238697, 3238697, 3238697, 3238697, 3238697, 3697304, 3697304, 3238697, 3697304, 3697304, 4310177, 4329874, 3050005, 3050005, 3050005, 3050005, 4329874, 4329874, 4329874, 4329874, 5834567, 3793860, 3793860, 2470590, 2242129]⟩,
⟨49416,112189315334,10227779254,0,0,0,0,[101608375, 101608375, 101608375, 101608375, 101608375, 106714413, 106714413, 121051310, 106714413, 106714413, 82699147, 91816082, 114615762, 114615762, 114615762, 114615762, 91816082, 91816082, 91816083, 91816083, 65842076, 103936882, 103936882, 155412782, 169722927],[3892274, 3892274, 3892274, 3892274, 3892274, 3697304, 3697304, 3238697, 3697304, 3697304, 4828532, 4329874, 3422626, 3422626, 3422626, 3422626, 4329874, 4329874, 4329874, 4329874, 6109982, 3793860, 3793860, 2480391, 2242129]⟩,
⟨48940,113437983913,10606626543,0,0,0,0,[84190090, 84190090, 84190090, 84190090, 84190090, 103548187, 103548187, 114975802, 103548187, 103548187, 75816129, 91816082, 105076336, 105076336, 105076336, 105076336, 91816083, 91816083, 91816083, 91816083, 63644853, 106323776, 103936882, 154986611, 169722927],[4739875, 4739875, 4739875, 4739875, 4739875, 3810288, 3810288, 3410110, 3810288, 3810288, 5282311, 4329874, 3754249, 3754249, 3754249, 3754249, 4329874, 4329874, 4329874, 4329874, 6332160, 3710884, 3793860, 2487487, 2242129]⟩,
⟨54848,112248179242,13009602691,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 109071757, 109071757, 121051310, 109071757, 109071757, 83294000, 91816082, 115440190, 115440190, 115440190, 115440190, 91816082, 91816082, 91816082, 91816082, 66031967, 104049403, 103936882, 155449613, 169722927],[3828651, 3828651, 3828651, 3828651, 3828651, 3615355, 3615355, 3238697, 3615355, 3615355, 4793160, 4329874, 3395773, 3395773, 3395773, 3395773, 4329874, 4329874, 4329874, 4329874, 6092750, 3789949, 3793860, 2479778, 2242129]⟩,
⟨50132,112189315334,10369184558,0,0,0,0,[84780052, 84780052, 84780052, 84780052, 84780052, 103871289, 103871289, 115334562, 103871289, 103871289, 76049259, 91816082, 105399439, 105399439, 105399439, 105399439, 91816083, 91816083, 91816083, 91816083, 63719273, 103936882, 104510321, 155001046, 170263234],[4704794, 4704794, 4704794, 4704794, 4704794, 3796633, 3796633, 3398730, 3796633, 3796633, 5266188, 4329874, 3743017, 3743017, 3743017, 3743017, 4329874, 4329874, 4329874, 4329874, 6324522, 3793860, 3773926, 2487246, 2233133]⟩,
⟨63174,116459991940,22085913915,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 121153441, 121153441, 134523979, 121153441, 121153441, 88518916, 107199618, 122681591, 122681591, 122681591, 122681591, 107199618, 107199618, 107199618, 107199618, 67699885, 109977436, 110391600, 155773121, 170902242],[3370697, 3370697, 3370697, 3370697, 3370697, 3235838, 3235838, 2894093, 3235838, 3235838, 4496375, 3680436, 3193060, 3193060, 3193060, 3193060, 3680436, 3680436, 3680436, 3680436, 5941385, 3583870, 3569472, 2474391, 2224533]⟩]
private theorem success : checkAll pk1_30_26_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_10_0 lg mn ≤ 106547460623361385 := by decide +kernel
theorem cert : Cert pk1_30_26_10_0 ![5000000000000,1490000000000,0,0] 106547460623361385 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_10_0 106547460623361385 ≤ 108981452083852284 := by decide +kernel
end pk1_30_26_10_0_v

namespace pk1_30_26_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258692368015,0,0,418518808],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![543941864455,0,0,45535466],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![698783207512,14646040209,10095405754,479307083],
![0,60794774862,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2219713069152,400632722850,0,1850485235],
![4093671169651,0,67885959930,0],
![0,0,0,0],
![40792185222082,714777081601,28601627867,0],
![16137207159945,187148740498,22843317255,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448724842780,123282097584,27489908874,382227101]
  | some i => match i.val with
    | 1 => ![440573157248,128403773400,17214146299,406453582]
    | 3 => ![415824991448,128403773400,17214146299,432160014]
    | 4 => ![415824991448,128403773400,17214146299,432160014]
    | 5 => ![1118849678817,112359020177,17184132161,598408055]
    | 7 => ![1263413905867,112359020177,17184132161,598408055]
    | 9 => ![1135346384156,112386871893,17184132161,598408055]
    | 10 => ![1173270461311,112541526133,17184132161,598408055]
    | 12 => ![1045321131014,112359020177,18532206608,598405067]
    | 13 => ![1377690793859,112359020177,17184132161,598408055]
    | 15 => ![1108946291154,112359020177,17184132161,598408055]
    | 16 => ![1163740598953,112460935846,17184132161,598408055]
    | 17 => ![1198202944251,112376408492,17184132161,598408055]
    | 18 => ![1067860539174,112592673998,23013510087,538730559]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128372183885,17208940183,135946600,2862858,100334165,3946129,[67220893, 67220893, 67220893, 67220893, 67220893, 84037095, 84037095, 93311459, 84037095, 84037095, 94717737, 86721645, 131272764, 131272764, 131272764, 131272764, 86721645, 86721645, 86721645, 86721645, 64796372, 115463910, 112196064, 148117535, 162860960],[5984854, 5984854, 5984854, 5984854, 5984854, 4748973, 4748973, 4254360, 4748973, 4748973, 4183507, 4589340, 2965476, 2965476, 2965476, 2965476, 4589340, 4589340, 4589340, 4589340, 6213965, 3395109, 3506743, 2601856, 2356380]⟩,
⟨66736,128372183885,17208940183,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 148042798, 162860960],[6209301, 6209301, 6209301, 6209301, 6209301, 4848451, 4848451, 4348163, 4848451, 4848451, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3395109, 3506743, 2603100, 2356380]⟩,
⟨66736,128372183885,17208940183,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463911, 112196064, 148042798, 162860960],[6209301, 6209301, 6209301, 6209301, 6209301, 4848451, 4848451, 4348163, 4848451, 4848451, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3395109, 3506743, 2603100, 2356380]⟩,
⟨53888,112331280479,12451561890,0,0,0,0,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 124804219, 112399742, 112399742, 115182346, 98102844, 159635411, 159635411, 159635411, 159635411, 98102845, 98102845, 98102845, 98102845, 71329163, 115463910, 112196064, 149384627, 162860960],[3668053, 3668053, 3668053, 3668053, 3668053, 3499663, 3499663, 3133639, 3499663, 3499663, 3402991, 4040436, 2410085, 2410085, 2410085, 2410085, 4040436, 4040436, 4040436, 4040436, 5628431, 3395109, 3506743, 2580759, 2356380]⟩,
⟨49888,112331280479,10361101764,0,0,0,0,[121452922, 121452922, 121452922, 121452922, 121452922, 112399742, 112399742, 125398593, 112399742, 112399742, 122233256, 98102844, 169407524, 169407524, 169407524, 169407524, 98102844, 98102844, 98102844, 98102844, 73579981, 115463910, 112196064, 149821193, 162860960],[3227455, 3227455, 3227455, 3227455, 3227455, 3499663, 3499663, 3117001, 3499663, 3499663, 3205610, 4040436, 2247381, 2247381, 2247381, 2247381, 4040436, 4040436, 4040436, 4040436, 5449289, 3395109, 3506743, 2573490, 2356380]⟩,
⟨53272,112359125512,13485540288,0,0,0,0,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 125398593, 113514862, 113514862, 115986943, 98102844, 160750531, 160750531, 160750531, 160750531, 98102844, 98102844, 98102844, 98102844, 71586010, 115463910, 112196064, 149434445, 162860960],[3612924, 3612924, 3612924, 3612924, 3612924, 3460897, 3460897, 3117001, 3460897, 3460897, 3380467, 4040436, 2391518, 2391518, 2391518, 2391518, 4040436, 4040436, 4040436, 4040436, 5607989, 3395109, 3506743, 2579929, 2356380]⟩,
⟨58946,112513742644,15989965019,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 125398593, 116078427, 116078427, 117836642, 98102844, 163314096, 163314096, 163314096, 163314096, 98102844, 98102844, 98102844, 98102844, 72176477, 115463910, 112196064, 149548971, 162860960],[3486187, 3486187, 3486187, 3486187, 3486187, 3377906, 3377906, 3117001, 3377906, 3377906, 3328688, 4040436, 2348835, 2348835, 2348835, 2348835, 4040436, 4040436, 4040436, 4040436, 5560993, 3395109, 3506743, 2578023, 2356380]⟩,
⟨51784,112331280479,10821914099,0,0,0,0,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 111596082, 98102844, 154665077, 154665077, 154665077, 154665077, 98102845, 98102845, 98102845, 98102845, 70184342, 115463910, 113785804, 149162579, 163787747],[3939650, 3939650, 3939650, 3939650, 3939650, 3672448, 3672448, 3288133, 3672448, 3672448, 3527600, 4040436, 2492840, 2492840, 2492840, 2492840, 4040436, 4040436, 4040436, 4040436, 5719547, 3395109, 3451478, 2584456, 2340949]⟩,
⟨46746,112331280479,8313939889,0,0,0,0,[125398593, 125398593, 125398593, 125398593, 125398593, 112399742, 112399742, 125398593, 112399742, 112399742, 127806945, 98102845, 177132302, 177132302, 177132302, 177132302, 98102845, 98102845, 98102844, 98102844, 75359236, 115463910, 112196064, 150166295, 162860960],[3117001, 3117001, 3117001, 3117001, 3117001, 3499663, 3499663, 3117001, 3499663, 3499663, 3049582, 4040436, 2149301, 2149301, 2149301, 2149301, 4040436, 4040436, 4040436, 4040436, 5313911, 3395109, 3506743, 2567744, 2356380]⟩,
⟨49416,112331280479,10197200090,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 124060902, 111730305, 111730305, 114699324, 98102844, 158965974, 158965974, 158965974, 158965974, 98102844, 98102844, 98102844, 98102844, 71174971, 115463910, 112196064, 149354720, 162860960],[3701148, 3701148, 3701148, 3701148, 3701148, 3522934, 3522934, 3154448, 3522934, 3522934, 3419721, 4040436, 2421231, 2421231, 2421231, 2421231, 4040436, 4040436, 4040436, 4040436, 5640703, 3395109, 3506743, 2581257, 2356380]⟩,
⟨48940,112433171694,10815638555,0,0,0,0,[111871235, 111871235, 111871235, 111871235, 111871235, 115434225, 115434225, 125398593, 115434225, 115434225, 117371828, 98102845, 162669894, 162669894, 162669894, 162669894, 98102845, 98102845, 98102845, 98102845, 72028098, 115463910, 112196064, 149520192, 162860960],[3518035, 3518035, 3518035, 3518035, 3518035, 3395940, 3395940, 3117001, 3395940, 3395940, 3341699, 4040436, 2359561, 2359561, 2359561, 2359561, 4040436, 4040436, 4040436, 4040436, 5572803, 3395109, 3506743, 2578502, 2356380]⟩,
⟨54848,112348664622,12987216736,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095932, 125398593, 113095932, 113095932, 119052676, 98102844, 164999442, 164999442, 164999442, 164999442, 98102844, 98102844, 98102844, 98102844, 72564664, 115463910, 112196064, 149624264, 162860960],[3402941, 3402941, 3402941, 3402941, 3402941, 3475461, 3475461, 3117001, 3475461, 3475461, 3294646, 4040436, 2320775, 2320775, 2320775, 2320775, 4040436, 4040436, 4040436, 4040436, 5530098, 3395109, 3506743, 2576769, 2356380]⟩,
⟨50132,112564878237,10287271130,0,0,0,0,[102654210, 102654210, 102654210, 102654210, 102654210, 108953018, 108953018, 120977112, 108953018, 108953018, 112695418, 103181646, 156188687, 156188687, 156188687, 156188687, 103181646, 103181646, 103181646, 103181646, 70535276, 115696237, 119069092, 149230646, 163844082],[3848072, 3848072, 3848072, 3848072, 3848072, 3619482, 3619482, 3240774, 3619482, 3619482, 3489384, 3825780, 2467472, 2467472, 2467472, 2467472, 3825780, 3825780, 3825780, 3825780, 5691616, 3388605, 3294187, 2583323, 2340011]⟩,
⟨72374,123251736976,27482154441,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 134698307, 134698307, 149563661, 134698307, 134698307, 131271514, 120189544, 181933976, 181933976, 181933976, 181933976, 120189544, 120189544, 120189544, 120189544, 76465209, 126324936, 124307053, 150380809, 164796014],[2789957, 2789957, 2789957, 2789957, 2789957, 2890266, 2890266, 2577778, 2890266, 2890266, 2965504, 3262821, 2091317, 2091317, 2091317, 2091317, 3262821, 3262821, 3262821, 3262821, 5237421, 3091069, 3147557, 2564173, 2324162]⟩]
private theorem success : checkAll pk1_30_26_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_16_0 lg mn ≤ 114844228054684464 := by decide +kernel
theorem cert : Cert pk1_30_26_16_0 ![5000000000000,1490000000000,0,0] 114844228054684464 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_16_0 114844228054684464 ≤ 117386059385237463 := by decide +kernel
end pk1_30_26_16_0_v

namespace pk1_30_26_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258692368015,0,0,418518808],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![543941864455,0,0,45535466],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![124598521653,52032946680,0,95881720],
![0,0,8347266465,410009356],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533292080905,308884704721,59656605098,1942597701],
![3491344688470,108990606097,0,0],
![41655117377370,0,0,196482865],
![0,908091102520,61422439242,0],
![16137207159945,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448724842780,124975873001,27165980193,382226588]
  | some i => match i.val with
    | 1 => ![440573157248,128403773400,17214146299,406453582]
    | 3 => ![415824991448,128403773400,17214146299,432160014]
    | 4 => ![415824991448,128403773400,17214146299,432160014]
    | 5 => ![1118849678817,112359020177,17184132161,652288021]
    | 7 => ![1263413905867,112359020177,17184132161,652288021]
    | 9 => ![1135346384156,112386871893,17184132161,652288021]
    | 10 => ![1173270461311,112541526133,17184132161,652288021]
    | 12 => ![1045321131014,112359020177,18532206384,652285241]
    | 13 => ![1377690793859,112359020177,17184132161,652288021]
    | 15 => ![1108946291154,112359020177,17184132161,652288021]
    | 16 => ![1163740598953,112460935846,17184132161,652288021]
    | 17 => ![1198202944251,112376408492,17184132161,652288021]
    | 18 => ![1063701941350,112755285613,23059263657,611826256]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128372183885,17208940183,135946600,2862858,100334165,3946129,[67220893, 67220893, 67220893, 67220893, 67220893, 84037095, 84037095, 93311459, 84037095, 84037095, 66712717, 80791520, 92459585, 92459585, 92459585, 92459585, 80791520, 80791520, 80791520, 80791520, 60738826, 103358207, 100432974, 148117535, 162860960],[5984854, 5984854, 5984854, 5984854, 5984854, 4748973, 4748973, 4254360, 4748973, 4748973, 6030971, 4941967, 4297378, 4297378, 4297378, 4297378, 4941967, 4941967, 4941967, 4941967, 6643332, 3818318, 3941953, 2601856, 2356380]⟩,
⟨66736,128372183885,17208940183,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358207, 100432974, 148042798, 162860960],[6209301, 6209301, 6209301, 6209301, 6209301, 4848451, 4848451, 4348163, 4848451, 4848451, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,128372183885,17208940183,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 100432974, 148042798, 162860960],[6209301, 6209301, 6209301, 6209301, 6209301, 4848451, 4848451, 4348163, 4848451, 4848451, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨53888,112331280479,12451561890,0,0,0,0,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 124804219, 112399742, 112399742, 87177326, 91816082, 120822232, 120822232, 120822232, 120822232, 91816082, 91816082, 91816082, 91816082, 67271617, 103358206, 100432974, 149384627, 162860960],[3668053, 3668053, 3668053, 3668053, 3668053, 3499663, 3499663, 3133639, 3499663, 3499663, 4564124, 4329874, 3245110, 3245110, 3245110, 3245110, 4329874, 4329874, 4329874, 4329874, 5980250, 3818318, 3941953, 2580759, 2356380]⟩,
⟨49888,112331280479,10361101764,0,0,0,0,[121452922, 121452922, 121452922, 121452922, 121452922, 112399742, 112399742, 125398593, 112399742, 112399742, 94228235, 91816082, 130594345, 130594345, 130594345, 130594345, 91816083, 91816083, 91816083, 91816083, 69522435, 103358207, 100432974, 149821193, 162860960],[3227455, 3227455, 3227455, 3227455, 3227455, 3499663, 3499663, 3117001, 3499663, 3499663, 4208064, 4329874, 2980372, 2980372, 2980372, 2980372, 4329874, 4329874, 4329874, 4329874, 5775987, 3818318, 3941953, 2573490, 2356380]⟩,
⟨53272,112359125512,13485540288,0,0,0,0,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 125398593, 113514862, 113514862, 87981922, 91816082, 121937352, 121937352, 121937352, 121937352, 91816082, 91816082, 91816082, 91816082, 67528464, 103358207, 100432974, 149434445, 162860960],[3612924, 3612924, 3612924, 3612924, 3612924, 3460897, 3460897, 3117001, 3460897, 3460897, 4523493, 4329874, 3213894, 3213894, 3213894, 3213894, 4329874, 4329874, 4329874, 4329874, 5956941, 3818318, 3941953, 2579929, 2356380]⟩,
⟨58946,112513742644,15989965019,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 125398593, 116078427, 116078427, 89831621, 91816082, 124500917, 124500917, 124500917, 124500917, 91816082, 91816082, 91816082, 91816082, 68118931, 103358207, 100432974, 149548971, 162860960],[3486187, 3486187, 3486187, 3486187, 3486187, 3377906, 3377906, 3117001, 3377906, 3377906, 4430086, 4329874, 3142130, 3142130, 3142130, 3142130, 4329874, 4329874, 4329874, 4329874, 5903356, 3818318, 3941953, 2578023, 2356380]⟩,
⟨51784,112331280479,10821914099,0,0,0,0,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 83591062, 91816082, 115851898, 115851898, 115851898, 115851898, 91816083, 91816083, 91816083, 91816083, 66126796, 103949432, 102022714, 149162579, 163787747],[3939650, 3939650, 3939650, 3939650, 3939650, 3672448, 3672448, 3288133, 3672448, 3672448, 4775496, 4329874, 3384248, 3384248, 3384248, 3384248, 4329874, 4329874, 4329874, 4329874, 6084144, 3793424, 3874762, 2584456, 2340949]⟩,
⟨46746,112331280479,8313939889,0,0,0,0,[125398593, 125398593, 125398593, 125398593, 125398593, 112399743, 112399743, 125398593, 112399743, 112399743, 99801924, 91816083, 138319123, 138319123, 138319123, 138319123, 91816083, 91816083, 91816083, 91816083, 71301690, 103358207, 100432974, 150166295, 162860960],[3117001, 3117001, 3117001, 3117001, 3117001, 3499662, 3499662, 3117001, 3499662, 3499662, 3968624, 4329874, 2810768, 2810768, 2810768, 2810768, 4329874, 4329874, 4329874, 4329874, 5630618, 3818318, 3941953, 2567744, 2356380]⟩,
⟨49416,112331280479,10197200090,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 124060902, 111730305, 111730305, 86694304, 91816083, 120152795, 120152795, 120152795, 120152795, 91816083, 91816083, 91816083, 91816083, 67117425, 103358207, 100432974, 149354720, 162860960],[3701148, 3701148, 3701148, 3701148, 3701148, 3522934, 3522934, 3154448, 3522934, 3522934, 4590966, 4329874, 3263850, 3263850, 3263850, 3263850, 4329874, 4329874, 4329874, 4329874, 5994243, 3818318, 3941953, 2581257, 2356380]⟩,
⟨48940,112433171694,10815638555,0,0,0,0,[111871235, 111871235, 111871235, 111871235, 111871235, 115434225, 115434225, 125398593, 115434225, 115434225, 89366808, 91816083, 123856715, 123856715, 123856715, 123856715, 91816083, 91816083, 91816083, 91816083, 67970552, 103358207, 100432974, 149520192, 162860960],[3518035, 3518035, 3518035, 3518035, 3518035, 3395940, 3395940, 3117001, 3395940, 3395940, 4453558, 4329874, 3160164, 3160164, 3160164, 3160164, 4329874, 4329874, 4329874, 4329874, 5916821, 3818318, 3941953, 2578502, 2356380]⟩,
⟨54848,112348664622,12987216736,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095932, 125398593, 113095932, 113095932, 91047655, 91816082, 126186263, 126186263, 126186263, 126186263, 91816082, 91816082, 91816082, 91816082, 68507118, 103358207, 100432974, 149624264, 162860960],[3402941, 3402941, 3402941, 3402941, 3402941, 3475461, 3475461, 3117001, 3475461, 3475461, 4368678, 4329874, 3094951, 3094951, 3094951, 3094951, 4329874, 4329874, 4329874, 4329874, 5868128, 3818318, 3941953, 2576769, 2356380]⟩,
⟨50132,112727450834,10251812680,0,0,0,0,[102254436, 102254436, 102254436, 102254436, 102254436, 108671906, 108671906, 120664976, 108671906, 108671906, 84487565, 94698049, 117094395, 117094395, 117094395, 117094395, 94698049, 94698049, 94698049, 94698049, 66412982, 104706732, 107359944, 149218087, 163833688],[3864969, 3864969, 3864969, 3864969, 3864969, 3629255, 3629255, 3249512, 3629255, 3629255, 4722186, 4184339, 3349466, 3349466, 3349466, 3349466, 4184339, 4184339, 4184339, 4184339, 6058172, 3767098, 3674863, 2583532, 2340184]⟩,
⟨72374,124945105985,27158303485,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 134698307, 134698307, 149563661, 134698307, 134698307, 103266494, 125059470, 143120797, 143120797, 143120797, 143120797, 125059470, 125059470, 125059470, 125059470, 72407663, 114219232, 112162064, 150380809, 164796014],[2789957, 2789957, 2789957, 2789957, 2789957, 2890266, 2890266, 2577778, 2890266, 2890266, 3822194, 3126494, 2705343, 2705343, 2705343, 2705343, 3126494, 3126494, 3126494, 3126494, 5542593, 3436411, 3507925, 2564173, 2324162]⟩]
private theorem success : checkAll pk1_30_26_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_24_0 lg mn ≤ 112482571341142113 := by decide +kernel
theorem cert : Cert pk1_30_26_24_0 ![5000000000000,1490000000000,0,0] 112482571341142113 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_24_0 112482571341142113 ≤ 115024402671695112 := by decide +kernel
end pk1_30_26_24_0_v

namespace pk1_30_26_26_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54884163482,0,0,520851954],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,17118688],
![849741835399,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![22606755242,33219885417,0,137100048],
![0,18955060481,8942987155,407159696],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533292080905,417875310816,59656605098,2139080565],
![3491344688469,0,0,0],
![41655117377370,0,0,0],
![0,908091102520,61422439242,0],
![16137207159945,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942548369170,116488722529,22092322638,461788801]
  | some i => match i.val with
    | 1 => ![440573157249,131043418778,16618425609,406453582]
    | 3 => ![415824991449,131043418778,16618425609,431497043]
    | 4 => ![415824991449,131043418778,16618425609,431497043]
    | 5 => ![757225708550,112263774439,16588411470,642336132]
    | 7 => ![981157440030,112217020960,16588411470,642336132]
    | 9 => ![778044114908,112299918928,16588411470,642336132]
    | 10 => ![828842894050,112350391096,16588411470,642336132]
    | 12 => ![699883613789,112217020960,16980165668,642333352]
    | 13 => ![1018146710505,112217020960,16588411470,642336132]
    | 15 => ![823225775485,112217020960,16588411470,642336132]
    | 16 => ![682103743064,112217020960,16588411470,649366558]
    | 17 => ![835421972730,112275898996,16588411470,642336132]
    | 18 => ![686883824402,112217020960,17074804476,644560404]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,131011195900,16613362431,135946600,2862858,100334165,3946129,[61152837, 61152837, 61152837, 61152837, 61152837, 90931436, 90931436, 100966662, 90931436, 90931436, 66712717, 80791520, 92459585, 92459585, 92459585, 92459585, 80791520, 80791520, 80791520, 80791520, 60738826, 103358206, 100432974, 148117535, 162860960],[6595610, 6595610, 6595610, 6595610, 6595610, 4374547, 4374547, 3919396, 4374547, 4374547, 6030971, 4941967, 4297378, 4297378, 4297378, 4297378, 4941967, 4941967, 4941967, 4941967, 6643332, 3818318, 3941953, 2601856, 2356380]⟩,
⟨66736,131011195900,16613362431,128310011,3035499,94698049,4184339,[58098201, 58098201, 58098201, 58098201, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 100432974, 148042798, 162860960],[6951416, 6951416, 6951416, 6951416, 6951416, 4459027, 4459027, 3997906, 4459027, 4459027, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,131011195900,16613362431,128310011,3035499,94698049,4184339,[58098201, 58098201, 58098201, 58098201, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 100432974, 148042798, 162860960],[6951416, 6951416, 6951416, 6951416, 6951416, 4459027, 4459027, 3997906, 4459027, 4459027, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨53888,112236057594,12472685597,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 108586317, 108586318, 120614223, 108586318, 108586318, 79480085, 91816082, 110154346, 110154346, 110154346, 110154346, 91816082, 91816082, 91816082, 91816082, 64814475, 103358206, 100432974, 148908043, 162860960],[4246750, 4246750, 4246750, 4246750, 4246750, 3632230, 3632230, 3250933, 3632230, 3632230, 5028909, 4329874, 3577720, 3577720, 3577720, 3577720, 4329874, 4329874, 4329874, 4329874, 6212106, 3818318, 3941953, 2588694, 2356380]⟩,
⟨49888,112189315334,10391858249,0,0,0,0,[121051310, 121051310, 121051310, 121051310, 121051310, 106714413, 106714413, 121051310, 106714413, 106714413, 90402036, 91816082, 125291476, 125291476, 125291476, 125291476, 91816083, 91816083, 91816083, 91816083, 68301022, 103358206, 100432974, 149584289, 162860960],[3238697, 3238697, 3238697, 3238697, 3238697, 3697304, 3697304, 3238697, 3697304, 3697304, 4401281, 4329874, 3119999, 3119999, 3119999, 3119999, 4329874, 4329874, 4329874, 4329874, 5886831, 3818318, 3941953, 2577434, 2356380]⟩,
⟨53272,112272193411,13503866697,0,0,0,0,[96031722, 96031722, 96031722, 96031722, 96031722, 110033461, 110033461, 121051310, 110033461, 110033461, 80495474, 91816082, 111561611, 111561611, 111561611, 111561611, 91816082, 91816082, 91816082, 91816082, 65138611, 103358206, 100432974, 148970912, 162860960],[4127972, 4127972, 4127972, 4127972, 4127972, 3581922, 3581922, 3238697, 3581922, 3581922, 4959571, 4329874, 3528799, 3528799, 3528799, 3528799, 4329874, 4329874, 4329874, 4329874, 6178836, 3818318, 3941953, 2587647, 2356380]⟩,
⟨58946,112322653468,16032254706,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 112054253, 112054253, 121051310, 112054253, 112054253, 82973108, 91816082, 114995454, 114995454, 114995454, 114995454, 91816082, 91816082, 91816082, 91816082, 65929531, 103358206, 100432974, 149124318, 162860960],[3862973, 3862973, 3862973, 3862973, 3862973, 3511673, 3511673, 3238697, 3511673, 3511673, 4812242, 4329874, 3409427, 3409427, 3409427, 3409427, 4329874, 4329874, 4329874, 4329874, 6102046, 3818318, 3941953, 2585093, 2356380]⟩,
⟨51784,112189315334,10853589547,0,0,0,0,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 76683307, 91816082, 106278189, 106278189, 106278189, 106278189, 91816083, 91816083, 91816083, 91816083, 63921676, 103833523, 100894839, 148734877, 163296138],[4609383, 4609383, 4609383, 4609383, 4609383, 3765592, 3765592, 3371416, 3765592, 3765592, 5222337, 4329874, 3712468, 3712468, 3712468, 3712468, 4329874, 4329874, 4329874, 4329874, 6303746, 3798229, 3922432, 2591577, 2349134]⟩,
⟨46746,112189315334,8344546188,0,0,0,0,[121051310, 121051310, 121051310, 121051310, 121051310, 106714413, 106714413, 121051310, 106714413, 106714413, 92206133, 91816083, 127791839, 127791839, 127791839, 127791839, 91816083, 91816083, 91816083, 91816083, 68876932, 103358207, 100432974, 149695992, 162860960],[3238697, 3238697, 3238697, 3238697, 3238697, 3697304, 3697304, 3238697, 3697304, 3697304, 4310177, 4329874, 3050005, 3050005, 3050005, 3050005, 4329874, 4329874, 4329874, 4329874, 5834567, 3818318, 3941953, 2575575, 2356380]⟩,
⟨49416,112189315334,10227779254,0,0,0,0,[101608375, 101608375, 101608375, 101608375, 101608375, 106714413, 106714413, 121051310, 106714413, 106714413, 82699147, 91816082, 114615762, 114615762, 114615762, 114615762, 91816082, 91816083, 91816083, 91816083, 65842076, 103358206, 100432974, 149107355, 162860960],[3892274, 3892274, 3892274, 3892274, 3892274, 3697304, 3697304, 3238697, 3697304, 3697304, 4828532, 4329874, 3422626, 3422626, 3422626, 3422626, 4329874, 4329874, 4329874, 4329874, 6109982, 3818318, 3941953, 2585375, 2356380]⟩,
⟨48940,112189315334,10866363364,0,0,0,0,[84190090, 84190090, 84190090, 84190090, 84190090, 103548187, 103548187, 114975802, 103548187, 103548187, 75816129, 91816082, 105076336, 105076336, 105076336, 105076336, 91816082, 91816082, 91816082, 91816082, 63644853, 103358207, 100432974, 148681184, 162860960],[4739875, 4739875, 4739875, 4739875, 4739875, 3810288, 3810288, 3410110, 3810288, 3810288, 5282311, 4329874, 3754249, 3754249, 3754249, 3754249, 4329874, 4329874, 4329874, 4329874, 6332160, 3818318, 3941953, 2592471, 2356380]⟩,
⟨54848,112248179242,13009602691,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 109071757, 109071757, 121051310, 109071757, 109071757, 83294000, 91816082, 115440190, 115440190, 115440190, 115440190, 91816082, 91816082, 91816082, 91816082, 66031967, 103358206, 100432974, 149144186, 162860960],[3828651, 3828651, 3828651, 3828651, 3828651, 3615355, 3615355, 3238697, 3615355, 3615355, 4793160, 4329874, 3395773, 3395773, 3395773, 3395773, 4329874, 4329874, 4329874, 4329874, 6092750, 3818318, 3941953, 2584762, 2356380]⟩,
⟨50132,112189315334,10369184558,0,0,0,0,[84780052, 84780052, 84780052, 84780052, 84780052, 103871289, 103871289, 115334562, 103871289, 103871289, 76049259, 91816082, 105399439, 105399439, 105399439, 105399439, 91816083, 91816083, 91816083, 91816083, 63719273, 103948348, 101006414, 148695619, 163401267],[4704794, 4704794, 4704794, 4704794, 4704794, 3796633, 3796633, 3398730, 3796633, 3796633, 5266188, 4329874, 3743017, 3743017, 3743017, 3743017, 4329874, 4329874, 4329874, 4329874, 6324522, 3793462, 3917716, 2592231, 2347384]⟩,
⟨63174,116459991940,22085913915,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 121153441, 121153441, 134523979, 121153441, 121153441, 88518916, 107199618, 122681591, 122681591, 122681591, 122681591, 107199618, 107199618, 107199618, 107199618, 67699885, 109977436, 106887692, 149467694, 164040275],[3370697, 3370697, 3370697, 3370697, 3370697, 3235838, 3235838, 2894093, 3235838, 3235838, 4496375, 3680436, 3193060, 3193060, 3193060, 3193060, 3680436, 3680436, 3680436, 3680436, 5941385, 3583870, 3691280, 2579376, 2336745]⟩]
private theorem success : checkAll pk1_30_26_26_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_26_0 lg mn ≤ 104459386552340169 := by decide +kernel
theorem cert : Cert pk1_30_26_26_0 ![5000000000000,1490000000000,0,0] 104459386552340169 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_26_0 104459386552340169 ≤ 106893378012831068 := by decide +kernel
end pk1_30_26_26_0_v

namespace pk1_30_26_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54884163482,0,0,520851954],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![849741835399,0,0,17118688],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![647228692278,15777511534,305929491,0],
![0,59805302753,10385196954,527447097],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2169275817977,259534650710,0,1674336128],
![4093671169650,141098072142,67885959930,0],
![42880160894602,0,0,176149108],
![0,901925822097,33442189810,0],
![16794677047302,0,24180007823,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942548358125,118439082333,21716484847,461788977]
  | some i => match i.val with
    | 1 => ![440573141267,131043418778,16618425609,406453582]
    | 3 => ![415824980403,131043418778,16618425609,431497043]
    | 4 => ![415824980403,131043418778,16618425609,431497043]
    | 5 => ![757225692568,112263774439,16588411444,581807978]
    | 7 => ![981157424048,112217020960,16588411444,578684819]
    | 9 => ![778044098927,112299918928,16588411444,578684819]
    | 10 => ![828842878068,112350391096,16588411444,578684819]
    | 12 => ![699883597807,112217020960,16980165642,631488974]
    | 13 => ![1030708469726,112217020960,16588411444,578684819]
    | 15 => ![833188752268,112217020960,16588411444,578684819]
    | 16 => ![699883597807,112217020960,16588411444,631488974]
    | 17 => ![835421956748,112275898996,16588411444,578684819]
    | 18 => ![699883732589,112217020960,19600197278,631488974]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,131011195900,16613362431,135946600,2862858,100334165,3946129,[61152837, 61152837, 61152837, 61152837, 61152837, 90931436, 90931436, 100966662, 90931436, 90931436, 97177741, 88973974, 134682172, 134682172, 134682172, 134682172, 88973974, 88973974, 88973974, 88973974, 64796372, 115463911, 112196064, 154422962, 169722927],[6595610, 6595610, 6595610, 6595610, 6595610, 4374547, 4374547, 3919396, 4374547, 4374547, 4079535, 4473396, 2890620, 2890620, 2890620, 2890620, 4473396, 4473396, 4473396, 4473396, 6213965, 3395109, 3506743, 2496871, 2242129]⟩,
⟨66736,131011195900,16613362431,128310011,3035499,94698049,4184339,[58098201, 58098201, 58098201, 58098201, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 95970669, 87868804, 133009248, 133009248, 133009248, 133009248, 87868804, 87868804, 87868804, 87868804, 64411046, 115463910, 112196064, 154348225, 169722927],[6951416, 6951416, 6951416, 6951416, 6951416, 4459027, 4459027, 3997906, 4459027, 4459027, 4130552, 4529205, 2927350, 2927350, 2927350, 2927350, 4529205, 4529205, 4529205, 4529205, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨66736,131011195900,16613362431,128310011,3035499,94698049,4184339,[58098201, 58098201, 58098201, 58098201, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 95970669, 87868804, 133009248, 133009248, 133009248, 133009248, 87868804, 87868804, 87868804, 87868804, 64411046, 115463910, 112196064, 154348225, 169722927],[6951416, 6951416, 6951416, 6951416, 6951416, 4459027, 4459027, 3997906, 4459027, 4459027, 4130552, 4529205, 2927350, 2927350, 2927350, 2927350, 4529205, 4529205, 4529205, 4529205, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨53888,112236057594,12472685597,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 108586317, 108586318, 120614223, 108586318, 108586318, 109945109, 98102844, 152376933, 152376933, 152376933, 152376933, 98102845, 98102845, 98102845, 98102845, 68872021, 115463910, 112196064, 155213470, 169722927],[4246750, 4246750, 4246750, 4246750, 4246750, 3632230, 3632230, 3250933, 3632230, 3632230, 3584994, 4040436, 2530937, 2530937, 2530937, 2530937, 4040436, 4040436, 4040436, 4040436, 5835013, 3395109, 3506743, 2483710, 2242129]⟩,
⟨49888,112189315334,10391858249,0,0,0,0,[121051310, 121051310, 121051310, 121051310, 121051310, 106714413, 106714413, 121051310, 106714413, 106714413, 120867060, 98102844, 167514063, 167514063, 167514063, 167514063, 98102844, 98102845, 98102845, 98102845, 72358568, 115463910, 112196064, 155889716, 169722927],[3238697, 3238697, 3238697, 3238697, 3238697, 3697304, 3697304, 3238697, 3697304, 3697304, 3243855, 4040436, 2278907, 2278907, 2278907, 2278907, 4040436, 4040436, 4040436, 4040436, 5546501, 3395109, 3506743, 2472450, 2242129]⟩,
⟨53272,112272193411,13503866697,0,0,0,0,[96031722, 96031722, 96031722, 96031722, 96031722, 110033461, 110033461, 121051310, 110033461, 110033461, 110960498, 98102844, 153784198, 153784198, 153784198, 153784198, 98102845, 98102845, 98102845, 98102845, 69196157, 115463910, 112196064, 155276339, 169722927],[4127972, 4127972, 4127972, 4127972, 4127972, 3581922, 3581922, 3238697, 3581922, 3581922, 3549696, 4040436, 2507507, 2507507, 2507507, 2507507, 4040436, 4040436, 4040436, 4040436, 5805597, 3395109, 3506743, 2482663, 2242129]⟩,
⟨58946,112322653468,16032254706,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 112054253, 112054253, 121051310, 112054253, 112054253, 113438132, 98102844, 157218041, 157218041, 157218041, 157218041, 98102844, 98102844, 98102844, 98102844, 69987077, 115463910, 112196064, 155429745, 169722927],[3862973, 3862973, 3862973, 3862973, 3862973, 3511673, 3511673, 3238697, 3511673, 3511673, 3463565, 4040436, 2450334, 2450334, 2450334, 2450334, 4040436, 4040436, 4040436, 4040436, 5735247, 3395109, 3506743, 2480109, 2242129]⟩,
⟨51784,112189315334,10853589547,0,0,0,0,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 107148331, 98102844, 148500776, 148500776, 148500776, 148500776, 98102844, 98102844, 98102844, 98102844, 67979222, 115463910, 112657928, 155040304, 170158105],[4609383, 4609383, 4609383, 4609383, 4609383, 3765592, 3765592, 3371416, 3765592, 3765592, 3682219, 4040436, 2595475, 2595475, 2595475, 2595475, 4040436, 4040436, 4040436, 4040436, 5916035, 3395109, 3490687, 2486593, 2234884]⟩,
⟨46746,112189315334,8344546188,0,0,0,0,[121051310, 121051310, 121051310, 121051310, 121051310, 106714413, 106714413, 121051310, 106714413, 106714413, 123283836, 98102845, 170863562, 170863562, 170863562, 170863562, 98102845, 98102845, 98102845, 98102845, 73130060, 115463911, 112196064, 156039354, 169722927],[3238697, 3238697, 3238697, 3238697, 3238697, 3697304, 3697304, 3238697, 3697304, 3697304, 3176200, 4040436, 2225000, 2225000, 2225000, 2225000, 4040436, 4040436, 4040436, 4040436, 5485098, 3395109, 3506743, 2469959, 2242129]⟩,
⟨49416,112189315334,10227779254,0,0,0,0,[102838049, 102838049, 102838049, 102838049, 102838049, 106714413, 106714413, 121051310, 106714413, 106714413, 113650090, 98102844, 157511801, 157511801, 157511801, 157511801, 98102845, 98102844, 98102844, 98102844, 70054739, 115463910, 112196064, 155442869, 169722927],[3840302, 3840302, 3840302, 3840302, 3840302, 3697304, 3697304, 3238697, 3697304, 3697304, 3456196, 4040436, 2445443, 2445443, 2445443, 2445443, 4040436, 4040436, 4040436, 4040436, 5729862, 3395109, 3506743, 2479890, 2242129]⟩,
⟨48940,112189315334,10866363364,0,0,0,0,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 107148331, 98102844, 148500776, 148500776, 148500776, 148500776, 98102845, 98102845, 98102845, 98102845, 67979222, 115463910, 112196064, 155040304, 169722927],[4609383, 4609383, 4609383, 4609383, 4609383, 3765592, 3765592, 3371416, 3765592, 3765592, 3682219, 4040436, 2595475, 2595475, 2595475, 2595475, 4040436, 4040436, 4040436, 4040436, 5916035, 3395109, 3506743, 2486593, 2242129]⟩,
⟨54848,112248179242,13009602691,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 109071757, 109071757, 121051310, 109071757, 109071757, 113759024, 98102844, 157662778, 157662778, 157662778, 157662778, 98102844, 98102844, 98102844, 98102844, 70089513, 115463910, 112196064, 155449613, 169722927],[3828651, 3828651, 3828651, 3828651, 3828651, 3615355, 3615355, 3238697, 3615355, 3615355, 3452409, 4040436, 2442929, 2442929, 2442929, 2442929, 4040436, 4040436, 4040436, 4040436, 5727095, 3395109, 3506743, 2479778, 2242129]⟩,
⟨50132,112189315334,10369184558,0,0,0,0,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 107148331, 98102844, 148500776, 148500776, 148500776, 148500776, 98102844, 98102844, 98102844, 98102844, 67979222, 115463910, 115747238, 155040304, 170295726],[4609383, 4609383, 4609383, 4609383, 4609383, 3765592, 3765592, 3371416, 3765592, 3765592, 3682219, 4040436, 2595475, 2595475, 2595475, 2595475, 4040436, 4040436, 4040436, 4040436, 5916035, 3395109, 3387178, 2486593, 2232592]⟩,
⟨63174,118409883770,21710166304,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 121153441, 121153441, 134523979, 121153441, 121153441, 118983940, 108939289, 164904178, 164904178, 164904178, 164904178, 108939289, 108939289, 108939289, 108939289, 71757431, 121650626, 118207684, 155773121, 170902242],[3370697, 3370697, 3370697, 3370697, 3370697, 3235838, 3235838, 2894093, 3235838, 3235838, 3296570, 3619960, 2322361, 2322361, 2322361, 2322361, 3619960, 3619960, 3619960, 3619960, 5594345, 3221920, 3318301, 2474391, 2224533]⟩]
private theorem success : checkAll pk1_30_26_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_2_0 lg mn ≤ 108905593542685320 := by decide +kernel
theorem cert : Cert pk1_30_26_2_0 ![5000000000000,1490000000000,0,0] 108905593542685320 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_2_0 108905593542685320 ≤ 111339585003176219 := by decide +kernel
end pk1_30_26_2_0_v

namespace pk1_30_26_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258692368015,0,0,418518808],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![543941864455,0,0,45535466],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![124598521653,29571292764,8347266465,95881720],
![0,22461653917,0,410009356],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533292080905,417868743544,0,2013497532],
![3491344688469,0,62628631620,0],
![0,0,0,0],
![43743093049890,908097669792,40804014316,0],
![16794677047302,0,23823650916,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448724826800,124975873001,27165980193,382226588]
  | some i => match i.val with
    | 1 => ![440573141268,128403773400,17214146299,406453582]
    | 3 => ![415824980404,128416300768,17214146299,432160014]
    | 4 => ![415824980404,128416300768,17214146299,432160014]
    | 5 => ![1118849662837,112359020177,17184132135,652287738]
    | 7 => ![1263413889887,112359020177,17184132135,652287738]
    | 9 => ![1135346368177,112386871893,17184132135,652287738]
    | 10 => ![1173270445331,112541526133,17184132135,652287738]
    | 12 => ![1045321119970,112359020177,18018440621,652285241]
    | 13 => ![1377690777879,112359020177,17184132135,652287738]
    | 15 => ![1108946275175,112359020177,17184132135,652287738]
    | 16 => ![1163740582973,113943080964,17184132135,652287738]
    | 17 => ![1198202928271,112376408492,17184132135,652287738]
    | 18 => ![1063701930306,112755285613,18059797444,621854196]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128372183885,17208940183,135946600,2862858,100334165,3946129,[67220893, 67220893, 67220893, 67220893, 67220893, 84037095, 84037095, 93311459, 84037095, 84037095, 66712717, 80791520, 92459585, 92459585, 92459585, 92459585, 80791520, 80791520, 80791520, 80791520, 60738826, 103705392, 103936882, 154422962, 169722927],[5984854, 5984854, 5984854, 5984854, 5984854, 4748973, 4748973, 4254360, 4748973, 4748973, 6030971, 4941967, 4297378, 4297378, 4297378, 4297378, 4941967, 4941967, 4941967, 4941967, 6643332, 3803644, 3793860, 2496871, 2242129]⟩,
⟨66736,128372183885,17208940183,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 103936882, 154348225, 169722927],[6209301, 6209301, 6209301, 6209301, 6209301, 4848451, 4848451, 4348163, 4848451, 4848451, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨66736,128372183885,17208940183,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353501, 103358207, 103936882, 154348225, 169722927],[6209301, 6209301, 6209301, 6209301, 6209301, 4848451, 4848451, 4348163, 4848451, 4848451, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨53888,112331280479,12451561890,0,0,0,0,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 124804219, 112399742, 112399742, 87177326, 91816082, 120822232, 120822232, 120822232, 120822232, 91816082, 91816083, 91816083, 91816083, 67271617, 103936882, 103936882, 155690054, 169722927],[3668053, 3668053, 3668053, 3668053, 3668053, 3499663, 3499663, 3133639, 3499663, 3499663, 4564124, 4329874, 3245110, 3245110, 3245110, 3245110, 4329874, 4329874, 4329874, 4329874, 5980250, 3793860, 3793860, 2475774, 2242129]⟩,
⟨49888,112331280479,10361101764,0,0,0,0,[121452922, 121452922, 121452922, 121452922, 121452922, 112399742, 112399742, 125398593, 112399742, 112399742, 94228235, 91816083, 130594345, 130594345, 130594345, 130594345, 91816083, 91816083, 91816083, 91816083, 69522435, 103936882, 103936882, 156126620, 169722927],[3227455, 3227455, 3227455, 3227455, 3227455, 3499663, 3499663, 3117001, 3499663, 3499663, 4208064, 4329874, 2980372, 2980372, 2980372, 2980372, 4329874, 4329874, 4329874, 4329874, 5775987, 3793860, 3793860, 2468506, 2242129]⟩,
⟨53272,112359125512,13485540288,0,0,0,0,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 125398593, 113514862, 113514862, 87981922, 91816082, 121937352, 121937352, 121937352, 121937352, 91816082, 91816082, 91816082, 91816082, 67528464, 103990109, 103936882, 155739872, 169722927],[3612924, 3612924, 3612924, 3612924, 3612924, 3460897, 3460897, 3117001, 3460897, 3460897, 4523493, 4329874, 3213894, 3213894, 3213894, 3213894, 4329874, 4329874, 4329874, 4329874, 5956941, 3792010, 3793860, 2474945, 2242129]⟩,
⟨58946,112513742644,15989965019,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 125398593, 116078427, 116078427, 89831621, 91816082, 124500917, 124500917, 124500917, 124500917, 91816082, 91816082, 91816082, 91816082, 68118931, 104285667, 103936882, 155854398, 169722927],[3486187, 3486187, 3486187, 3486187, 3486187, 3377906, 3377906, 3117001, 3377906, 3377906, 4430086, 4329874, 3142130, 3142130, 3142130, 3142130, 4329874, 4329874, 4329874, 4329874, 5903356, 3781735, 3793860, 2473038, 2242129]⟩,
⟨51784,112331280479,10821914099,0,0,0,0,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 83591062, 91816082, 115851898, 115851898, 115851898, 115851898, 91816083, 91816083, 91816083, 91816083, 66126796, 103936882, 104920500, 155468006, 170649714],[3939650, 3939650, 3939650, 3939650, 3939650, 3672448, 3672448, 3288133, 3672448, 3672448, 4775496, 4329874, 3384248, 3384248, 3384248, 3384248, 4329874, 4329874, 4329874, 4329874, 6084144, 3793860, 3759666, 2479472, 2227582]⟩,
⟨46746,112331280479,8313939889,0,0,0,0,[125398593, 125398593, 125398593, 125398593, 125398593, 112399742, 112399742, 125398593, 112399742, 112399742, 99801924, 91816083, 138319123, 138319123, 138319123, 138319123, 91816083, 91816083, 91816083, 91816083, 71301690, 103936882, 103936882, 156471722, 169722927],[3117001, 3117001, 3117001, 3117001, 3117001, 3499663, 3499663, 3117001, 3499663, 3499663, 3968624, 4329874, 2810768, 2810768, 2810768, 2810768, 4329874, 4329874, 4329874, 4329874, 5630618, 3793860, 3793860, 2462760, 2242129]⟩,
⟨49416,112331280479,10197200090,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 124060902, 111730305, 111730305, 86694304, 91816082, 120152795, 120152795, 120152795, 120152795, 91816082, 91816083, 91816082, 91816082, 67117425, 103936882, 103936882, 155660147, 169722927],[3701148, 3701148, 3701148, 3701148, 3701148, 3522934, 3522934, 3154448, 3522934, 3522934, 4590966, 4329874, 3263850, 3263850, 3263850, 3263850, 4329874, 4329874, 4329874, 4329874, 5994243, 3793860, 3793860, 2476272, 2242129]⟩,
⟨48940,113914961183,10507410016,0,0,0,0,[111871235, 111871235, 111871235, 111871235, 111871235, 115434225, 115434225, 125398593, 115434225, 115434225, 89366808, 91816082, 123856715, 123856715, 123856715, 123856715, 91816082, 91816082, 91816082, 91816082, 67970552, 106964169, 103936882, 155825619, 169722927],[3518035, 3518035, 3518035, 3518035, 3518035, 3395940, 3395940, 3117001, 3395940, 3395940, 4453558, 4329874, 3160164, 3160164, 3160164, 3160164, 4329874, 4329874, 4329874, 4329874, 5916821, 3688621, 3793860, 2473517, 2242129]⟩,
⟨54848,112348664622,12987216736,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095932, 125398593, 113095932, 113095932, 91047655, 91816082, 126186263, 126186263, 126186263, 126186263, 91816082, 91816082, 91816082, 91816082, 68507118, 103970112, 103936882, 155929691, 169722927],[3402941, 3402941, 3402941, 3402941, 3402941, 3475461, 3475461, 3117001, 3475461, 3475461, 4368678, 4329874, 3094951, 3094951, 3094951, 3094951, 4329874, 4329874, 4329874, 4329874, 5868128, 3792705, 3793860, 2471785, 2242129]⟩,
⟨50132,112727450834,10251812680,0,0,0,0,[102254436, 102254436, 102254436, 102254436, 102254436, 108671906, 108671906, 120664976, 108671906, 108671906, 84487565, 94698049, 117094395, 117094395, 117094395, 117094395, 94698049, 94698049, 94698049, 94698049, 66412982, 104694182, 104969259, 155523514, 170695655],[3864969, 3864969, 3864969, 3864969, 3864969, 3629255, 3629255, 3249512, 3629255, 3629255, 4722186, 4184339, 3349466, 3349466, 3349466, 3349466, 4184339, 4184339, 4184339, 4184339, 6058172, 3767534, 3757971, 2478547, 2227028]⟩,
⟨72374,124945105985,27158303485,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 134698307, 134698307, 149563661, 134698307, 134698307, 103266494, 125059470, 143120797, 143120797, 143120797, 143120797, 125059470, 125059470, 125059470, 125059470, 72407663, 114219232, 115665971, 156686236, 171657981],[2789957, 2789957, 2789957, 2789957, 2789957, 2890266, 2890266, 2577778, 2890266, 2890266, 3822194, 3126494, 2705343, 2705343, 2705343, 2705343, 3126494, 3126494, 3126494, 3126494, 5542593, 3436411, 3389453, 2459188, 2215407]⟩]
private theorem success : checkAll pk1_30_26_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_8_0 lg mn ≤ 114571412640867975 := by decide +kernel
theorem cert : Cert pk1_30_26_8_0 ![5000000000000,1490000000000,0,0] 114571412640867975 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_8_0 114571412640867975 ≤ 117113243971420974 := by decide +kernel
end pk1_30_26_8_0_v

namespace pk1_30_2_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258692368015,0,0,418518808],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,45535466],
![543941864455,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1246872536757,93576115835,2952598459,0],
![0,0,8644504392,483896994],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838083975963,426548330080,76056596084,1472401684],
![6101699898751,0,0,0],
![42442277363392,0,0,153745772],
![0,641720099061,53087202272,0],
![17341332898281,216154815043,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448724879940,122809668874,27580259226,382227237]
  | some i => match i.val with
    | 1 => ![440573275634,128403773400,17214146299,406453582]
    | 3 => ![415824746646,128403773400,17214146299,432160014]
    | 4 => ![415824746646,128403773400,17214146299,432160014]
    | 5 => ![1118849797203,112359020177,17184131610,530363862]
    | 7 => ![1263414024252,112359020177,17184131610,530363862]
    | 9 => ![1135346502542,112386871893,17184131610,530363862]
    | 10 => ![1173270579696,112541526133,17184131610,530363862]
    | 12 => ![1045320943632,112359020177,18018440096,539735184]
    | 13 => ![1304458759625,112359020177,17184131610,530363862]
    | 15 => ![1108946409540,112359020177,17184131610,530363862]
    | 16 => ![1163740717338,112460935846,17184131610,530363862]
    | 17 => ![1198202731497,112376408492,17184131610,530363862]
    | 18 => ![1073186372324,112384425790,18081137439,524227847]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128372183885,17208940183,135946600,2862858,100334165,3946129,[67220893, 67220893, 67220893, 67220893, 67220893, 84037095, 84037095, 93311459, 84037095, 84037095, 121449995, 91930650, 168321974, 168321974, 168321974, 168321974, 91930650, 91930650, 91930650, 91930650, 67388104, 127199363, 123599381, 159667295, 175429710],[5984854, 5984854, 5984854, 5984854, 5984854, 4748973, 4748973, 4254360, 4748973, 4748973, 3227536, 4324088, 2265455, 2265455, 2265455, 2265455, 4324088, 4324088, 4324088, 4324088, 5969679, 3066590, 3167367, 2409554, 2169861]⟩,
⟨66736,128372183885,17208940183,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 127199362, 123599381, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 4848451, 4848451, 4348163, 4848451, 4848451, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨66736,128372183885,17208940183,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 127199362, 123599381, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 4848451, 4848451, 4348163, 4848451, 4848451, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨53888,112331280479,12451561890,0,0,0,0,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 124804219, 112399742, 112399742, 141914604, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 73920895, 127199362, 123599381, 160934387, 175429710],[3668053, 3668053, 3668053, 3668053, 3668053, 3499663, 3499663, 3133639, 3499663, 3499663, 2731826, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5422155, 3066591, 3167367, 2388457, 2169861]⟩,
⟨49888,112331280479,10361101764,0,0,0,0,[121452922, 121452922, 121452922, 121452922, 121452922, 112399742, 112399742, 125398593, 112399742, 112399742, 146945236, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 76171713, 127199363, 123599381, 161370953, 175429710],[3227455, 3227455, 3227455, 3227455, 3227455, 3499663, 3499663, 3117001, 3499663, 3499663, 2621374, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5257719, 3066590, 3167367, 2381188, 2169861]⟩,
⟨53272,112359125512,13485540288,0,0,0,0,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 125398593, 113514862, 113514862, 142719201, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74177742, 127199363, 123599381, 160984205, 175429710],[3612924, 3612924, 3612924, 3612924, 3612924, 3460897, 3460897, 3117001, 3460897, 3460897, 2714160, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5401713, 3066590, 3167367, 2387628, 2169861]⟩,
⟨58946,112513742644,15989965019,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 125398593, 116078427, 116078427, 144568900, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74768209, 127199362, 123599381, 161098731, 175429710],[3486187, 3486187, 3486187, 3486187, 3486187, 3377906, 3377906, 3117001, 3377906, 3377906, 2673549, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5354786, 3066591, 3167367, 2385721, 2169861]⟩,
⟨51784,112331280479,10821914099,0,0,0,0,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 138328340, 104706585, 191714287, 191714287, 191714287, 191714287, 104706585, 104706585, 104706585, 104706585, 72776074, 127199363, 124582999, 160712339, 176356497],[3939650, 3939650, 3939650, 3939650, 3939650, 3672448, 3672448, 3288133, 3672448, 3672448, 2810565, 3767103, 1973213, 1973213, 1973213, 1973213, 3767103, 3767103, 3767103, 3767103, 5513271, 3066590, 3139832, 2392154, 2158669]⟩,
⟨46746,112331280479,8313939889,0,0,0,0,[125398593, 125398593, 125398593, 125398593, 125398593, 112399742, 112399742, 125398593, 112399742, 112399742, 146945236, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 76810768, 127199363, 123599381, 161494903, 175429710],[3117001, 3117001, 3117001, 3117001, 3117001, 3499663, 3499663, 3117001, 3499663, 3499663, 2621374, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5213521, 3066590, 3167367, 2379125, 2169861]⟩,
⟨49416,112331280479,10197200090,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 124060902, 111730305, 111730305, 141431582, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 73766703, 127199363, 123599381, 160904480, 175429710],[3701148, 3701148, 3701148, 3701148, 3701148, 3522934, 3522934, 3154448, 3522934, 3522934, 2742431, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5434427, 3066590, 3167367, 2388955, 2169861]⟩,
⟨48940,112433171694,10815638555,0,0,0,0,[111871235, 111871235, 111871235, 111871235, 111871235, 115434225, 115434225, 125398593, 115434225, 115434225, 144104086, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74619830, 127199363, 123599381, 161069952, 175429710],[3518035, 3518035, 3518035, 3518035, 3518035, 3395940, 3395940, 3117001, 3395940, 3395940, 2683754, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5366527, 3066590, 3167367, 2386200, 2169861]⟩,
⟨54848,112348664622,12987216736,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095932, 125398593, 113095932, 113095932, 145784934, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 75156396, 127199363, 123599381, 161174023, 175429710],[3402941, 3402941, 3402941, 3402941, 3402941, 3475461, 3475461, 3117001, 3475461, 3475461, 2646850, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5327939, 3066590, 3167367, 2384467, 2169861]⟩,
⟨50132,112356679996,10332680918,0,0,0,0,[103166181, 103166181, 103166181, 103166181, 103166181, 109313024, 109313024, 121376849, 109313024, 109313024, 139687432, 105735340, 193597903, 193597903, 193597903, 193597903, 105735340, 105735340, 105735340, 105735340, 73209929, 127235078, 124656916, 160796489, 176426144],[3826434, 3826434, 3826434, 3826434, 3826434, 3606967, 3606967, 3229584, 3606967, 3606967, 2780725, 3731340, 1950467, 1950467, 1950467, 1950467, 3731340, 3731340, 3731340, 3731340, 5478741, 3065591, 3137763, 2390753, 2157828]⟩,
⟨72374,122779421622,27572483115,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 134698307, 134698307, 149563661, 134698307, 134698307, 158003772, 119599754, 218983186, 202924354, 218983186, 218983186, 119599754, 119599754, 119599754, 119599754, 79056941, 136663815, 135816889, 161930568, 177364765],[2789957, 2789957, 2789957, 2789957, 2789957, 2890266, 2890266, 2577778, 2890266, 2890266, 2437251, 3279332, 1705624, 1837843, 1705624, 1705624, 3279332, 3279332, 3279332, 3279332, 5058174, 2847111, 2865706, 2371871, 2146493]⟩]
private theorem success : checkAll pk1_30_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_2_0_0 lg mn ≤ 120751002844091112 := by decide +kernel
theorem cert : Cert pk1_30_2_0_0 ![5000000000000,1490000000000,0,0] 120751002844091112 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_2_0_0 120751002844091112 ≤ 123292834174644111 := by decide +kernel
end pk1_30_2_0_0_v

namespace pk1_30_2_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54884163482,0,0,520851954],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![849741835399,0,0,17118688],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1253918130213,14419770057,12192823541,493400638],
![0,79298344995,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1729046616096,426548330080,76056596084,1467089886],
![6101699898751,0,0,0],
![42442277363392,0,0,159057570],
![0,857874914103,53087202272,0],
![17341332898281,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942548124368,118213109628,21760030188,461788947]
  | some i => match i.val with
    | 1 => ![440573275634,131043418778,16618425609,406453582]
    | 3 => ![415824746646,131043418778,16618425609,431497043]
    | 4 => ![415824746646,131043418778,16618425609,431497043]
    | 5 => ![757225826934,112263774439,16588410919,581807978]
    | 7 => ![980751581443,112217020960,16588410919,549276996]
    | 9 => ![778044233293,112299918928,16588410919,565535323]
    | 10 => ![828843012435,112350391096,16588410919,549276996]
    | 12 => ![699883401034,112217020960,16980166018,631488974]
    | 13 => ![1030708604092,112217020960,16588410919,549276996]
    | 15 => ![833188555495,112217020960,16588410919,549276996]
    | 16 => ![699883401034,112217020960,16588410919,631488974]
    | 17 => ![835422091115,112275898996,16588410919,549276996]
    | 18 => ![699883498832,112217020960,17104053743,631488974]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,131011195900,16613362431,135946600,2862858,100334165,3946129,[61152837, 61152837, 61152837, 61152837, 61152837, 90931436, 90931436, 100966662, 90931436, 90931436, 126768133, 95956174, 175692576, 175692576, 175692576, 175692576, 95956174, 95956174, 95956174, 95956174, 67388104, 127199363, 123599381, 159667295, 175429710],[6595610, 6595610, 6595610, 6595610, 6595610, 4374547, 4374547, 3919396, 4374547, 4374547, 3078662, 4131165, 2166686, 2166686, 2166686, 2166686, 4131165, 4131165, 4131165, 4131165, 5969679, 3066590, 3167367, 2409554, 2169861]⟩,
⟨66736,131011195900,16613362431,128310011,3035499,94698049,4184339,[58098202, 58098202, 58098202, 58098202, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 125561062, 95042491, 174019651, 174019651, 174019651, 174019651, 95042491, 95042491, 95042491, 95042491, 67002779, 127199362, 123599381, 159592557, 175429710],[6951416, 6951416, 6951416, 6951416, 6951416, 4459027, 4459027, 3997906, 4459027, 4459027, 3112453, 4169781, 2186888, 2186888, 2186888, 2186888, 4169781, 4169781, 4169781, 4169781, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨66736,131011195900,16613362431,128310011,3035499,94698049,4184339,[58098201, 58098201, 58098201, 58098201, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 125561062, 95042491, 174019651, 174019651, 174019651, 174019651, 95042491, 95042491, 95042491, 95042491, 67002779, 127199362, 123599381, 159592557, 175429710],[6951416, 6951416, 6951416, 6951416, 6951416, 4459027, 4459027, 3997906, 4459027, 4459027, 3112453, 4169781, 2186888, 2186888, 2186888, 2186888, 4169781, 4169781, 4169781, 4169781, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨53888,112236057594,12472685597,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 108586317, 108586318, 120614223, 108586318, 108586318, 139535502, 103503337, 193387337, 193387337, 193387337, 193387337, 103503337, 103503337, 103503337, 103503337, 71463753, 127199363, 123599381, 160457803, 175429710],[4246750, 4246750, 4246750, 4246750, 4246750, 3632230, 3632230, 3250933, 3632230, 3632230, 2784061, 3812184, 1953010, 1953010, 1953010, 1953010, 3812184, 3812184, 3812184, 3812184, 5617719, 3066590, 3167367, 2396392, 2169861]⟩,
⟨49888,112189315334,10391858249,0,0,0,0,[121051310, 121051310, 121051310, 121051310, 121051310, 106714413, 106714413, 121051310, 106714413, 106714413, 150437644, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74943976, 127199362, 123599381, 161132823, 175429710],[3238697, 3238697, 3238697, 3238697, 3238697, 3697304, 3697304, 3238697, 3697304, 3697304, 2563226, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5342630, 3066591, 3167367, 2385153, 2169861]⟩,
⟨53272,112272193411,13503866697,0,0,0,0,[96031722, 96031722, 96031722, 96031722, 96031722, 110033461, 110033461, 121051310, 110033461, 110033461, 140550891, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 71787889, 127199362, 123599381, 160520672, 175429710],[4127972, 4127972, 4127972, 4127972, 4127972, 3581922, 3581922, 3238697, 3581922, 3581922, 2761767, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5591921, 3066591, 3167367, 2395345, 2169861]⟩,
⟨58946,112322653468,16032254706,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 112054253, 112054253, 121051310, 112054253, 112054253, 143028525, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 72578809, 127199362, 123599381, 160674078, 175429710],[3862973, 3862973, 3862973, 3862973, 3862973, 3511673, 3511673, 3238697, 3511673, 3511673, 2707369, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5528972, 3066591, 3167367, 2392791, 2169861]⟩,
⟨51784,112189315334,10853589547,0,0,0,0,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 70570954, 127199363, 124061245, 160284636, 175864889],[4609383, 4609383, 4609383, 4609383, 4609383, 3765592, 3765592, 3371416, 3765592, 3765592, 2845467, 3812184, 1999817, 1999817, 1999817, 1999817, 3812184, 3812184, 3812184, 3812184, 5688777, 3066590, 3154438, 2399275, 2164606]⟩,
⟨46746,112189315334,8344546188,0,0,0,0,[121051310, 121051310, 121051310, 121051310, 121051310, 106714413, 106714413, 121051310, 106714413, 106714413, 152874229, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 75721792, 127199362, 123599381, 161283687, 175429710],[3238697, 3238697, 3238697, 3238697, 3238697, 3697304, 3697304, 3238697, 3697304, 3697304, 2522657, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5288836, 3066591, 3167367, 2382641, 2169861]⟩,
⟨49416,112189315334,10227779254,0,0,0,0,[102838049, 102838049, 102838049, 102838049, 102838049, 106714413, 106714413, 121051310, 106714413, 106714413, 143240483, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 72646471, 127199363, 123599381, 160687201, 175429710],[3840302, 3840302, 3840302, 3840302, 3840302, 3697304, 3697304, 3238697, 3697304, 3697304, 2702715, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5523587, 3066590, 3167367, 2392573, 2169861]⟩,
⟨48940,112189315334,10866363364,0,0,0,0,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 70570954, 127199362, 123599381, 160284636, 175429710],[4609383, 4609383, 4609383, 4609383, 4609383, 3765592, 3765592, 3371416, 3765592, 3765592, 2845467, 3812184, 1999817, 1999817, 1999817, 1999817, 3812184, 3812184, 3812184, 3812184, 5688777, 3066591, 3167367, 2399275, 2169861]⟩,
⟨54848,112248179242,13009602691,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 109071757, 109071757, 121051310, 109071757, 109071757, 143349417, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 72681245, 127199362, 123599381, 160693946, 175429710],[3828651, 3828651, 3828651, 3828651, 3828651, 3615355, 3615355, 3238697, 3615355, 3615355, 2700323, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5520819, 3066591, 3167367, 2392460, 2169861]⟩,
⟨50132,112189315334,10369184558,0,0,0,0,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 70570954, 127199363, 124207304, 160284636, 176002509],[4609383, 4609383, 4609383, 4609383, 4609383, 3765592, 3765592, 3371416, 3765592, 3765592, 2845467, 3812184, 1999817, 1999817, 1999817, 1999817, 3812184, 3812184, 3812184, 3812184, 5688777, 3066590, 3150349, 2399275, 2162944]⟩,
⟨63174,118183965286,21753701196,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 121153441, 121153441, 134523979, 121153441, 121153441, 148574332, 112462211, 205914582, 205914582, 205914582, 202924354, 112462211, 112462211, 112462211, 112462211, 74349163, 132967453, 129662338, 161017453, 176609025],[3370697, 3370697, 3370697, 3370697, 3370697, 3235838, 3235838, 2894093, 3235838, 3235838, 2594250, 3497491, 1813224, 1813224, 1813224, 1837843, 3497491, 3497491, 3497491, 3497491, 5388070, 2928268, 3000835, 2387074, 2155620]⟩]
private theorem success : checkAll pk1_30_2_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_2_2_0 lg mn ≤ 112786229476867513 := by decide +kernel
theorem cert : Cert pk1_30_2_2_0 ![5000000000000,1490000000000,0,0] 112786229476867513 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_2_2_0 112786229476867513 ≤ 115220220937358412 := by decide +kernel
end pk1_30_2_2_0_v

namespace pk1_30_30_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258692368015,0,0,418518808],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![228742720925,0,0,39962810],
![0,0,0,2897438],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![960845922126,84972103312,8165930732,0],
![0,0,0,500448591],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2272849498068,400730565407,68950917094,530474868],
![4093671169650,0,0,1274037647],
![0,0,0,0],
![42880160894602,901925822097,33795973956,0],
![16794677047302,0,23826223676,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448724826800,113652966785,29331446774,382227222]
  | some i => match i.val with
    | 1 => ![440573141268,124573084619,18078664156,406453582]
    | 3 => ![415824980404,124573084619,18078664156,432160014]
    | 4 => ![415824980404,124573084619,18078664156,432160014]
    | 5 => ![1072010649291,102729889378,18048649993,625914486]
    | 7 => ![1234206727730,102729889378,18048649993,625914486]
    | 9 => ![1068772767706,102854499860,18048649993,625914486]
    | 10 => ![1173270445331,103140968647,18075273850,625914486]
    | 12 => ![998575103618,102729889378,18777779942,604927521]
    | 13 => ![1376657291642,102729889378,18048649993,625914486]
    | 15 => ![1108946275175,102729889378,18048649993,625914486]
    | 16 => ![1122722669896,103344758319,18048649993,625914486]
    | 17 => ![1198202928271,102807685891,18048649993,625914486]
    | 18 => ![1138091779586,103484421919,22815640334,511311633]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124542414249,18073250605,135946600,2862858,100334165,3946129,[67220893, 67220893, 67220893, 67220893, 67220893, 75466498, 75466498, 69653538, 75466498, 75466498, 92126086, 84348781, 153603424, 153603424, 153603424, 153603424, 84348781, 84348781, 84348781, 84348781, 64796372, 115463910, 112196064, 154422962, 169722927],[5984854, 5984854, 5984854, 5984854, 5984854, 5306492, 5306492, 5764089, 5306492, 5306492, 4314219, 4730439, 2510517, 2510517, 2510517, 2510517, 4730439, 4730439, 4730439, 4730439, 6213965, 3395109, 3506743, 2496871, 2242129]⟩,
⟨66736,124542414249,18073250605,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463910, 112196064, 154348225, 169722927],[6209301, 6209301, 6209301, 6209301, 6209301, 5459321, 5459321, 5932663, 5459321, 5459321, 4375174, 4796157, 2544026, 2544026, 2544026, 2544026, 4796157, 4796157, 4796157, 4796157, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨66736,124542414249,18073250605,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463910, 112196064, 154348225, 169722927],[6209301, 6209301, 6209301, 6209301, 6209301, 5459321, 5459321, 5932663, 5459321, 5459321, 4375174, 4796157, 2544026, 2544026, 2544026, 2544026, 4796157, 4796157, 4796157, 4796157, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨53888,102704460117,14587121316,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 104400062, 104400062, 97630684, 104400062, 104400062, 110306180, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 70599892, 115463910, 112196064, 155548606, 169722927],[3831211, 3831211, 3831211, 3831211, 3831211, 3777759, 3777759, 4060391, 3777759, 3777759, 3572442, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5686474, 3395109, 3506743, 2478130, 2242129]⟩,
⟨49888,102704460117,12446734469,0,0,0,0,[118645210, 118645210, 118645210, 118645210, 118645210, 104400062, 104400062, 109804656, 104400062, 104400062, 118217065, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 73125235, 115463911, 112196064, 156038418, 169722927],[3306053, 3306053, 3306053, 3306053, 3306053, 3777759, 3777759, 3589877, 3777759, 3777759, 3318038, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5485482, 3395109, 3506743, 2469974, 2242129]⟩,
⟨53272,102829040700,15494605172,0,0,0,0,[102741905, 102741905, 102741905, 102741905, 102741905, 105515182, 105515183, 97387662, 105515183, 105515183, 110148260, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 70549480, 115463911, 112196064, 155538828, 169722927],[3844366, 3844366, 3844366, 3844366, 3844366, 3738993, 3738993, 4070663, 3738993, 3738993, 3577932, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5690486, 3395109, 3506743, 2478292, 2242129]⟩,
⟨58946,103115440751,18069890469,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 108078747, 108078748, 105230963, 108078748, 108078748, 115244990, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72176477, 115463911, 112196064, 155854398, 169722927],[3486187, 3486187, 3486187, 3486187, 3486187, 3649875, 3649875, 3748874, 3649875, 3649875, 3401237, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5560993, 3395109, 3506743, 2473038, 2242129]⟩,
⟨51784,102704460117,12969862798,0,0,0,0,[95993731, 95993731, 95993731, 95993731, 95993731, 99806624, 99806624, 92118817, 99806624, 99806624, 106724462, 95976096, 177943551, 177943551, 177943551, 177943551, 95976096, 95976096, 95976096, 95976096, 69456522, 115463911, 113055681, 155326839, 170532877],[4129577, 4129577, 4129577, 4129577, 4129577, 3968425, 3968425, 4314586, 3968425, 3968425, 3696955, 4130323, 2139504, 2139504, 2139504, 2139504, 4130323, 4130323, 4130323, 4130323, 5781969, 3395109, 3476860, 2481822, 2228993]⟩,
⟨46746,102704460117,10389388376,0,0,0,0,[131707428, 131707428, 131707428, 131707428, 131707428, 104400062, 104400062, 120496567, 104400062, 104400062, 125164877, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 75343142, 115463910, 112196064, 156468601, 169722927],[2955933, 2955933, 2955933, 2955933, 2955933, 3777759, 3777759, 3254226, 3777759, 3777759, 3123543, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5315024, 3395109, 3506743, 2462812, 2242129]⟩,
⟨49416,102704460117,12270808535,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 104400062, 104400062, 100402980, 104400062, 104400062, 112107673, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 71174971, 115463910, 112196064, 155660147, 169722927],[3701148, 3701148, 3701148, 3701148, 3701148, 3777759, 3777759, 3943220, 3777759, 3777759, 3509816, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5640703, 3395109, 3506743, 2476272, 2242129]⟩,
⟨48940,103319181525,12711448917,0,0,0,0,[107928138, 107928138, 107928138, 107928138, 107928138, 109902430, 109902430, 101436972, 109902430, 109902430, 112779581, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 71389460, 115463910, 112196064, 155701750, 169722927],[3655111, 3655111, 3655111, 3655111, 3655111, 3586478, 3586478, 3899519, 3586478, 3586478, 3486458, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5623632, 3395109, 3506743, 2475580, 2242129]⟩,
⟨54848,102782237963,15118408326,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 105096251, 105096252, 107102304, 105096252, 105096252, 116461024, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72564664, 115463910, 112196064, 155929691, 169722927],[3402941, 3402941, 3402941, 3402941, 3402941, 3753557, 3753557, 3683819, 3753557, 3753557, 3367196, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5530098, 3395109, 3506743, 2471785, 2242129]⟩,
⟨50132,103458811614,12273380846,0,0,0,0,[109405579, 109405579, 109405579, 109405579, 109405579, 111152258, 111152258, 102590530, 111152258, 111152258, 113529185, 103945026, 189289184, 189289184, 189289184, 189289184, 103945026, 103945026, 103945026, 103945026, 71628752, 116214157, 117816558, 155748162, 170881585],[3603750, 3603750, 3603750, 3603750, 3603750, 3543029, 3543029, 3850764, 3543029, 3543029, 3460399, 3793577, 2002498, 2002498, 2002498, 2002498, 3793577, 3793577, 3793577, 3793577, 5604587, 3374107, 3329250, 2474807, 2224782]⟩,
⟨72374,113624916614,29323250478,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 136413246, 136413246, 125905739, 136413246, 136413246, 128679863, 117816680, 202924354, 214550172, 202924354, 214550172, 117816680, 117816680, 117816680, 117816680, 76465209, 126324936, 125458923, 156686236, 171657981],[2789957, 2789957, 2789957, 2789957, 2789957, 2852613, 2852613, 3102804, 2852613, 2852613, 3025146, 3329246, 1837843, 1742123, 1837843, 1742123, 3329246, 3329246, 3329246, 3329246, 5237421, 3091069, 3115312, 2459188, 2215407]⟩]
private theorem success : checkAll pk1_30_30_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_0_0 lg mn ≤ 115498476278743073 := by decide +kernel
theorem cert : Cert pk1_30_30_0_0 ![5000000000000,1490000000000,0,0] 115498476278743073 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_0_0 115498476278743073 ≤ 118040307609296072 := by decide +kernel
end pk1_30_30_0_0_v

namespace pk1_30_30_10_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54884163482,0,0,520851954],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![479683715747,0,0,39889923],
![0,0,0,0],
![0,591511230,0,4693128],
![0,0,0,0],
![0,0,0,0],
![352492139685,60661127360,0,546049796],
![0,0,6318271962,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2573464816112,418395342950,63693588784,599292103],
![3491344688469,0,0,1360439456],
![43743093049890,0,0,0],
![0,706148685968,40524577259,0],
![16794677047302,201948983825,24103087973,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942548358127,106188607504,24077173054,461791662]
  | some i => match i.val with
    | 1 => ![440573141269,124132112629,18178183638,406453582]
    | 3 => ![415824980405,124132112629,18178183638,431497043]
    | 4 => ![415824980405,124132112629,18178183638,431497043]
    | 5 => ![757225692570,102612728862,18148169473,666847407]
    | 7 => ![1016278736863,102612728862,18148169473,666847407]
    | 9 => ![775021126849,102640979281,18148169473,666847407]
    | 10 => ![828842878070,102691282276,18174793331,666847407]
    | 12 => ![714685862560,102612728862,18148169473,666847407]
    | 13 => ![1061612721588,102612728862,18148169473,666847407]
    | 15 => ![859177901209,102612728862,18148169473,666847407]
    | 16 => ![672259944523,103789437087,18148169473,666847407]
    | 17 => ![835421956750,102622205378,18148169473,666847407]
    | 18 => ![705015763983,102612728862,18675359368,666844806]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124101548067,18172746208,135946600,2862858,100334165,3946129,[61152837, 61152837, 61152837, 61152837, 61152837, 79299382, 79299382, 73191187, 79299382, 79299382, 64753350, 78418656, 107964386, 107964386, 107964386, 107964386, 78418656, 78418656, 78418656, 78418656, 60738826, 103705392, 103936882, 154422962, 169722927],[6595610, 6595610, 6595610, 6595610, 6595610, 5041407, 5041407, 5480233, 5041407, 5041407, 6218380, 5102318, 3653851, 3653851, 3653851, 3653851, 5102318, 5102318, 5102318, 5102318, 6643332, 3803644, 3793860, 2496871, 2242129]⟩,
⟨66736,124101548067,18172746208,128310011,3035499,94698049,4184339,[58098201, 58098201, 58098201, 58098201, 58098201, 77286811, 77286811, 71333638, 77286811, 77286811, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956849, 76956849, 76956849, 76956849, 60353500, 103358206, 103936882, 154348225, 169722927],[6951416, 6951416, 6951416, 6951416, 6951416, 5180598, 5180598, 5628075, 5180598, 5180598, 6342278, 5203418, 3723814, 3723814, 3723814, 3723814, 5203418, 5203418, 5203418, 5203418, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨66736,124101548067,18172746208,128310011,3035499,94698049,4184339,[58098201, 58098201, 58098201, 58098201, 58098201, 77286811, 77286811, 71333638, 77286811, 77286811, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358207, 103936882, 154348225, 169722927],[6951416, 6951416, 6951416, 6951416, 6951416, 5180598, 5180598, 5628075, 5180598, 5180598, 6342278, 5203418, 3723814, 3723814, 3723814, 3723814, 5203418, 5203418, 5203418, 5203418, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨53888,102587327713,14613105306,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 100586637, 100586638, 92838748, 100586637, 100586637, 77520718, 87986220, 129251642, 129251642, 129251642, 129251642, 87986220, 87986220, 87986220, 87986220, 64814475, 103936882, 103936882, 155213470, 169722927],[4246750, 4246750, 4246750, 4246750, 4246750, 3935458, 3935458, 4278231, 3935458, 3935458, 5164421, 4523276, 3009852, 3009852, 3009852, 3009852, 4523276, 4523276, 4523276, 4523276, 6212106, 3793860, 3793860, 2483710, 2242129]⟩,
⟨49888,102587327713,12472110987,0,0,0,0,[125436334, 125436334, 125436334, 125436334, 125436334, 100586637, 100586637, 112282502, 108644954, 108644954, 90155649, 87986220, 150318081, 150318081, 150318081, 150318081, 87986220, 87986220, 87986220, 87986220, 68847845, 103936882, 103936882, 155995778, 169722927],[3115944, 3115944, 3115944, 3115944, 3115944, 3935458, 3935458, 3503738, 3630192, 3630192, 4413723, 4523276, 2565217, 2565217, 2565217, 2565217, 4523276, 4523276, 4523276, 4523276, 5837207, 3793860, 3793860, 2470684, 2242129]⟩,
⟨53272,102615571353,15539607266,0,0,0,0,[95658604, 95658604, 95658604, 95658604, 95658604, 102033781, 102033781, 94174423, 102033781, 102033781, 78388666, 87986221, 130698786, 130698786, 130698786, 130698786, 87986221, 87986221, 87986221, 87986221, 65091544, 103990871, 103936882, 155267210, 169722927],[4143741, 4143741, 4143741, 4143741, 4143741, 3874295, 3874295, 4210781, 3874295, 3874295, 5104393, 4523276, 2978079, 2978079, 2978079, 2978079, 4523276, 4523276, 4523276, 4523276, 6183667, 3791983, 3793860, 2482815, 2242129]⟩,
⟨58946,102665862278,18169386071,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 104054573, 104054574, 98214122, 106410615, 106410615, 81013741, 87986220, 135075619, 135075619, 135075619, 135075619, 87986220, 87986220, 87986220, 87986220, 65929531, 104087004, 103936882, 155429745, 169722927],[3862973, 3862973, 3862973, 3862973, 3862973, 3789769, 3789769, 4035732, 3707865, 3707865, 4928753, 4523276, 2881982, 2881982, 2881982, 2881982, 4523276, 4523276, 4523276, 4523276, 6102046, 3788641, 3793860, 2480109, 2242129]⟩,
⟨51784,102587327713,12995997532,0,0,0,0,[88211587, 88211587, 88211587, 88211587, 88211587, 97127255, 97127255, 89645832, 97127255, 97127255, 75445899, 87986220, 125792260, 125792260, 125792260, 125792260, 87986220, 87986220, 87986220, 87986220, 64152143, 103936882, 103936882, 155085005, 169722927],[4511895, 4511895, 4511895, 4511895, 4511895, 4081669, 4081669, 4439468, 4081669, 4081669, 5307917, 4523276, 3105980, 3105980, 3105980, 3105980, 4523276, 4523276, 4523276, 4523276, 6280090, 3793860, 3793860, 2485848, 2242129]⟩,
⟨46746,102587327713,10414640979,0,0,0,0,[131031796, 131031796, 131031796, 131031796, 131031796, 100586637, 100586637, 115685148, 108644954, 108644954, 92366755, 87986220, 154004696, 154004696, 154004696, 154004696, 87986220, 87986220, 87986220, 87986220, 69553683, 103936882, 103936882, 156132681, 169722927],[2970767, 2970767, 2970767, 2970767, 2970767, 3935458, 3935458, 3388916, 3630192, 3630192, 4302066, 4523276, 2503835, 2503835, 2503835, 2503835, 4523276, 4523276, 4523276, 4523276, 5773151, 3793860, 3793860, 2468405, 2242129]⟩,
⟨49416,102587327713,12296038749,0,0,0,0,[106045839, 106045839, 106045839, 106045839, 106045839, 100586638, 100586638, 100490985, 108644954, 108644954, 82493291, 87986220, 137542498, 137542498, 137542498, 137542498, 87986220, 87986220, 87986220, 87986220, 66401838, 103936882, 103936882, 155521353, 169722927],[3720546, 3720546, 3720546, 3720546, 3720546, 3935458, 3935458, 3939501, 3630192, 3630192, 4840773, 4523276, 2827819, 2827819, 2827819, 2827819, 4523276, 4523276, 4523276, 4523276, 6059183, 3793860, 3793860, 2478583, 2242129]⟩,
⟨48940,103763753595,12618973029,0,0,0,0,[82975087, 82975087, 82975087, 82975087, 82975087, 93677145, 93677145, 86461474, 93677145, 93677145, 73376641, 87986220, 122342150, 122342150, 122342150, 122342150, 87986220, 87986220, 87986220, 87986220, 63491586, 106185681, 103936882, 154956884, 169722927],[4812124, 4812124, 4812124, 4812124, 4812124, 4235893, 4235893, 4604811, 4235893, 4235893, 5465472, 4523276, 3202562, 3202562, 3202562, 3202562, 4523276, 4523276, 4523276, 4523276, 6347892, 3715684, 3793860, 2487982, 2242129]⟩,
⟨54848,102596801955,15159719431,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 101072077, 101072078, 98707940, 106945645, 106945645, 81334634, 87986220, 135610649, 135610649, 135610649, 135610649, 87986220, 87986220, 87986220, 87986220, 66031967, 103954992, 103936882, 155449613, 169722927],[3828651, 3828651, 3828651, 3828651, 3828651, 3914941, 3914941, 4014861, 3689265, 3689265, 4909671, 4523276, 2870235, 2870235, 2870235, 2870235, 4523276, 4523276, 4523276, 4523276, 6092750, 3793231, 3793860, 2479778, 2242129]⟩,
⟨50132,102587327713,12463458814,0,0,0,0,[87018010, 87018010, 87018010, 87018010, 87018010, 96340857, 96340857, 88920008, 96340857, 96340857, 74974245, 87986220, 125005862, 125005862, 125005862, 125005862, 87986220, 87986220, 87986220, 87986220, 64001579, 103936882, 104558419, 155055802, 170308553],[4572169, 4572169, 4572169, 4572169, 4572169, 4114906, 4114906, 4476121, 4114906, 4114906, 5340537, 4523276, 3127995, 3127995, 3127995, 3127995, 4523276, 4523276, 4523276, 4523276, 6295545, 3793860, 3772254, 2486335, 2232379]⟩,
⟨63174,106162348350,24070288081,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 115657237, 115657237, 106748504, 115657237, 115657237, 86559549, 104172548, 144322241, 144322241, 144322241, 144322241, 104172548, 104172548, 104172548, 104172548, 67699885, 109977436, 110892768, 155773121, 170902242],[3370697, 3370697, 3370697, 3370697, 3370697, 3389697, 3389697, 3696119, 3389697, 3389697, 4598979, 3785668, 2678964, 2678964, 2678964, 2678964, 3785668, 3785668, 3785668, 3785668, 5941385, 3583870, 3552050, 2474391, 2224533]⟩]
private theorem success : checkAll pk1_30_30_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_10_0 lg mn ≤ 105194545688813247 := by decide +kernel
theorem cert : Cert pk1_30_30_10_0 ![5000000000000,1490000000000,0,0] 105194545688813247 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_10_0 105194545688813247 ≤ 107628537149304146 := by decide +kernel
end pk1_30_30_10_0_v

namespace pk1_30_30_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258692368015,0,0,418518808],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,228124365],
![10541033362,16432523046,0,0],
![0,0,0,0],
![0,0,0,444678104],
![570499373469,57094318298,1119849517,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2620792060182,302251106739,65548358282,485819657],
![3491344688469,115741456915,0,1290767278],
![43743093049890,0,0,54348831],
![0,705168505854,41748021317,0],
![16794677047302,202929163939,23833631362,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448724826800,104636659187,31055784361,382229896]
  | some i => match i.val with
    | 1 => ![440573141268,113543476719,20567849139,406453582]
    | 3 => ![415824980404,113777932566,20567849139,433408958]
    | 4 => ![415824980404,113777932566,20567849139,433408958]
    | 5 => ![1072010649291,90741305406,20537834974,755906445]
    | 7 => ![1243625327231,90741305406,20537834974,755906445]
    | 9 => ![1001774315316,91016536392,20537834974,755906445]
    | 10 => ![1173270445331,91536363306,20643473324,750445920]
    | 12 => ![985523315452,91542389479,21895452337,699434112]
    | 13 => ![1373681010226,90741305406,20537834974,755906445]
    | 15 => ![1108946275175,90741305406,20537834974,755906445]
    | 16 => ![1004620127787,92259560079,20537834974,755906445]
    | 17 => ![1198202928271,91845292084,20537834974,755906445]
    | 18 => ![1232548443746,92502265314,23431433556,646050727]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,113515452820,20561838327,135946600,2862858,100334165,3946129,[67220893, 67220893, 67220893, 67220893, 67220893, 74737790, 74737790, 53275960, 75864421, 75864421, 62445033, 75623200, 136839670, 136839670, 136839670, 136839670, 75623200, 75623200, 75623200, 75623200, 60738826, 103705392, 102812166, 154422962, 169722927],[5984854, 5984854, 5984854, 5984854, 5984854, 5357139, 5357139, 7600796, 5278972, 5278972, 6455314, 5295655, 2843250, 2843250, 2843250, 2843250, 5295655, 5295655, 5295655, 5295655, 6643332, 3803644, 3841396, 2496871, 2242129]⟩,
⟨66736,113515452820,20561838327,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 72092659, 72092659, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 102812166, 154348225, 169722927],[6209301, 6209301, 6209301, 6209301, 6209301, 5567664, 5567664, 7883552, 5477996, 5477996, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3818318, 3841396, 2498116, 2242129]⟩,
⟨66736,113515452820,20561838327,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 72092659, 72092659, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 102812166, 154348225, 169722927],[6209301, 6209301, 6209301, 6209301, 6209301, 5567664, 5567664, 7883552, 5477996, 5477996, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3818318, 3841396, 2498116, 2242129]⟩,
⟨53888,90718752715,17245962911,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 98492310, 98492310, 81253106, 115703589, 115703589, 80625128, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66542346, 103936882, 102812166, 155548606, 169722927],[3831211, 3831211, 3831211, 3831211, 3831211, 4023975, 4023975, 4914519, 3388400, 3388400, 4951861, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6046432, 3793860, 3841396, 2478130, 2242129]⟩,
⟨49888,90718752715,15043415659,0,0,0,0,[106603833, 106603833, 106603833, 106603833, 106603833, 98492310, 98492310, 94134004, 134045855, 134045855, 88995386, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 69214332, 103936882, 102812166, 156066861, 169722927],[3701148, 3701148, 3701148, 3701148, 3701148, 4023975, 4023975, 4212823, 2904591, 2904591, 4472315, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5803948, 3793860, 3841396, 2469501, 2242129]⟩,
⟨53272,90993917661,17989601866,0,0,0,0,[96301306, 96301306, 96301306, 96301306, 96301306, 100406547, 100406547, 75981388, 108196717, 108196717, 77199463, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65448792, 104462874, 102812166, 155336501, 169722927],[4116578, 4116578, 4116578, 4116578, 4116578, 3943070, 3943070, 5270882, 3645774, 3645774, 5186639, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6146998, 3775575, 3841396, 2481661, 2242129]⟩,
⟨58946,91513619847,20637473723,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 103994052, 103994052, 88853386, 126526309, 126526309, 85563937, 78169359, 146831634, 146831634, 146831634, 146831634, 78169359, 78169359, 78169359, 78169359, 68118931, 105456311, 102905321, 155854398, 169810699],[3486187, 3486187, 3486187, 3486187, 3486187, 3791873, 3791873, 4479485, 3085432, 3085432, 4658181, 5119560, 2623868, 2623868, 2623868, 2623868, 5119560, 5119560, 5119560, 5119560, 5903356, 3741040, 3837459, 2473038, 2240668]⟩,
⟨51784,91519644574,15465433411,0,0,0,0,[94739065, 94739065, 94739065, 94739065, 94739065, 104022218, 104022218, 74761620, 106459780, 106459780, 76406834, 82768741, 155471013, 155471013, 155471013, 155471013, 82768741, 82768741, 82768741, 82768741, 65195766, 105467828, 104413138, 155287425, 170500255],[4182606, 4182606, 4182606, 4182606, 4182606, 3790894, 3790894, 5355242, 3706156, 3706156, 5241458, 4824394, 2479421, 2479421, 2479421, 2479421, 4824394, 4824394, 4824394, 4824394, 6172969, 3740639, 3777304, 2482478, 2229387]⟩,
⟨46746,90718752715,12973389881,0,0,0,0,[106603833, 106603833, 106603833, 106603833, 106603833, 98492310, 98492310, 103895605, 138733145, 138733145, 95338665, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 71239257, 103936882, 102812166, 156459613, 169722927],[3701148, 3701148, 3701148, 3701148, 3701148, 4023975, 4023975, 3795605, 2801678, 2801678, 4157264, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5635587, 3793860, 3841396, 2462961, 2242129]⟩,
⟨49416,90718752715,14852519126,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 98492310, 98492310, 84025403, 119651311, 119651311, 82426620, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67117425, 103936882, 102812166, 155660147, 169722927],[3701148, 3701148, 3701148, 3701148, 3701148, 4023975, 4023975, 4749668, 3277888, 3277888, 4844738, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5994243, 3793860, 3841396, 2476272, 2242129]⟩,
⟨48940,92236643094,15016739006,0,0,0,0,[96574877, 96574877, 96574877, 96574877, 96574877, 107374248, 107374248, 76194987, 108500879, 108500879, 77338263, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 65493100, 105806695, 102812166, 155345095, 169722927],[4105015, 4105015, 4105015, 4105015, 4105015, 3674366, 3674366, 5256109, 3635200, 3635200, 5177039, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6142450, 3728859, 3841396, 2481518, 2242129]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 105437974, 105437974, 90724727, 129191079, 129191079, 86779971, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 68507118, 105806695, 102812166, 155929691, 169722927],[3402941, 3402941, 3402941, 3402941, 3402941, 3741677, 3741677, 4384986, 3011181, 3011181, 4585872, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5868128, 3728859, 3841396, 2471785, 2242129]⟩,
⟨50132,92479290094,14668106830,0,0,0,0,[118485792, 118485792, 118485792, 118485792, 118485792, 108508644, 108508644, 93302609, 132861957, 132861957, 88455129, 88292530, 165846779, 165846779, 165846779, 165846779, 88292530, 88292530, 88292530, 88292530, 69041869, 107302240, 106224002, 156033410, 171117670],[3310515, 3310515, 3310515, 3310515, 3310515, 3634930, 3634930, 4254807, 2930584, 2930584, 4499597, 4507808, 2306667, 2306667, 2306667, 2306667, 4507808, 4507808, 4507808, 4507808, 5819599, 3676869, 3714352, 2470058, 2221932]⟩,
⟨72374,104610772411,31047174324,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 149274338, 149274338, 109528162, 155966978, 155966978, 98998810, 115591104, 216942228, 216942228, 216942228, 216942228, 115591104, 115591104, 115591104, 115591104, 72407663, 114219232, 115173299, 156686236, 171657981],[2789957, 2789957, 2789957, 2789957, 2789957, 2582595, 2582595, 3599488, 2471164, 2471164, 4002568, 3391548, 1722428, 1722428, 1722428, 1722428, 3391548, 3391548, 3391548, 3391548, 5542593, 3436411, 3403244, 2459188, 2215407]⟩]
private theorem success : checkAll pk1_30_30_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_12_0 lg mn ≤ 111976193674663416 := by decide +kernel
theorem cert : Cert pk1_30_30_12_0 ![5000000000000,1490000000000,0,0] 111976193674663416 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_12_0 111976193674663416 ≤ 114518025005216415 := by decide +kernel
end pk1_30_30_12_0_v
end
end Band78A1.Early80

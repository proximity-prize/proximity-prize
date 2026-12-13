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
  | none => ![1448377269395,130487397599,26099667027,382135538]
  | some i => match i.val with
    | 1 => ![440467563418,121600944593,18738339375,406356056]
    | 3 => ![415724972652,121600944593,18738339375,432056320]
    | 4 => ![415724972652,121600944593,18738339375,432056320]
    | 5 => ![1106728727561,119728506154,18708331887,507832090]
    | 7 => ![1293550851461,119728506154,18708331887,486892293]
    | 9 => ![1126814137761,119767419941,18708331887,498636376]
    | 10 => ![1172989062321,119856879392,18708331887,486892293]
    | 12 => ![1010306069395,119728506154,20123631017,558956380]
    | 13 => ![1375532894561,119728506154,18708331887,486892293]
    | 15 => ![1108680326261,119728506154,18708331887,506938576]
    | 16 => ![1090948421601,119728506154,18708331887,515056922]
    | 17 => ![1197915231841,119752800714,18708331887,486892293]
    | 18 => ![1010306069395,119728506154,21744435465,558956380]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121600164590,18737263663,135946600,2862185,100334165,3945200,[67220893, 67220893, 67220893, 67220893, 67220893, 100095183, 100095183, 135353936, 100095183, 100095183, 169402842, 104761342, 192783669, 192783669, 192783669, 192783669, 104761342, 104761342, 104761342, 104761342, 70722064, 137165290, 133283254, 159667295, 175429710],[5983445, 5983445, 5983445, 5983445, 5983445, 3955298, 3955298, 2875194, 3955298, 3955298, 2246930, 3764313, 1959838, 1959838, 1959838, 1959838, 3764313, 3764313, 3764313, 3764313, 5675414, 2835434, 2920647, 2408987, 2169350]⟩,
⟨66736,121600164590,18737263663,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 133496387, 98721512, 98721512, 168195770, 104014871, 191409999, 191409999, 191409999, 191409999, 104014871, 104014871, 104014871, 104014871, 70336738, 137165290, 133283254, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 4013343, 4013343, 2915968, 4013343, 4013343, 2267023, 3790257, 1976422, 1976422, 1976422, 1976422, 3790257, 3790257, 3790257, 3790257, 5706075, 2835434, 2920647, 2410231, 2169350]⟩,
⟨66736,121600164590,18737263663,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 133496387, 98721512, 98721512, 168195770, 104014871, 191409999, 191409999, 191409999, 191409999, 104014871, 104014871, 104014871, 104014871, 70336739, 137165291, 133283254, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 4013343, 4013343, 2915968, 4013343, 4013343, 2267023, 3790257, 1976422, 1976422, 1976422, 1976422, 3790257, 3790257, 3790257, 3790257, 5706075, 2835434, 2920647, 2410231, 2169350]⟩,
⟨53888,119727726151,10810776181,0,0,0,0,[106416165, 106416165, 106416165, 106416165, 106416165, 122726252, 122726253, 136554239, 122726253, 122726252, 170456466, 114150348, 214417546, 170456466, 170456466, 214417546, 114150348, 114150348, 114150348, 114150348, 77070268, 137165290, 133283254, 160898585, 175429710],[3706799, 3706799, 3706799, 3706799, 3706799, 3191058, 3191058, 2848847, 3191058, 3191058, 2229391, 3437996, 1742805, 2229391, 2229391, 1742805, 3437996, 3437996, 3437996, 3437996, 5194351, 2835434, 2920647, 2388491, 2169350]⟩,
⟨49888,119727726151,8758675583,0,0,0,0,[124379841, 124379841, 124379841, 124379841, 124379841, 122726253, 122726253, 136554239, 122726253, 122726253, 198403381, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 79979728, 137165290, 133283254, 161462900, 175429710],[3144779, 3144779, 3144779, 3144779, 3144779, 3191058, 3191058, 2848847, 3191058, 3191058, 1891992, 3437996, 1742805, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 4993178, 2835434, 2920647, 2379097, 2169350]⟩,
⟨53272,119766639938,11923940638,0,0,0,0,[108347467, 108347467, 108347467, 108347467, 108347467, 123841372, 123841372, 136554239, 123841372, 123841372, 170456466, 114150348, 170456466, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 77383068, 137165290, 133283254, 160959255, 175429710],[3639677, 3639677, 3639677, 3639677, 3639677, 3159849, 3159849, 2848847, 3159849, 3159849, 2229391, 3437996, 2229391, 1742805, 1742805, 2229391, 3437996, 3437996, 3437996, 3437996, 5172723, 2835434, 2920647, 2387481, 2169350]⟩,
⟨58946,119856099389,14365038003,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 126404937, 126404937, 136554239, 126404937, 126404937, 192521746, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 78102169, 137165290, 133283254, 161098731, 175429710],[3485367, 3485367, 3485367, 3485367, 3485367, 3088102, 3088102, 2848847, 3088102, 3088102, 1963000, 3437996, 1742805, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 5123001, 2835434, 2920647, 2385159, 2169350]⟩,
⟨51784,119727726151,9171609506,0,0,0,0,[97144739, 97144739, 97144739, 97144739, 97144739, 117372997, 117372997, 146887212, 117372997, 117372997, 170456466, 114150348, 210061484, 210061484, 210061484, 210061484, 114150348, 114150348, 114150348, 114150348, 75568635, 137165290, 134952614, 160607330, 176269587],[4079969, 4079969, 4079969, 4079969, 4079969, 3340880, 3340880, 2622031, 3340880, 3340880, 2229391, 3437996, 1778662, 1778662, 1778662, 1778662, 3437996, 3437996, 3437996, 3437996, 5298181, 2835434, 2884003, 2393339, 2159210]⟩,
⟨46746,119727726151,6719338410,0,0,0,0,[132262741, 132262741, 132262741, 132262741, 132262741, 122726253, 122726253, 136554239, 122726253, 122726253, 170456466, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 81256470, 137165290, 133283254, 161710535, 175429710],[2943048, 2943048, 2943048, 2943048, 2943048, 3191058, 3191058, 2848847, 3191058, 3191058, 2229391, 3437996, 1742805, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 4913163, 2835434, 2920647, 2374975, 2169350]⟩,
⟨49416,119727726151,8604012346,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 122726253, 122726253, 136554239, 122726253, 122726253, 189384429, 114150348, 214417546, 214417546, 170456466, 214417546, 114150348, 114150348, 114150348, 114150348, 77100663, 137165290, 133283254, 160904480, 175429710],[3700277, 3700277, 3700277, 3700277, 3700277, 3191058, 3191058, 2848847, 3191058, 3191058, 2000877, 3437996, 1742805, 1742805, 2229391, 1742805, 3437996, 3437996, 3437996, 3437996, 5192250, 2835434, 2920647, 2388393, 2169350]⟩,
⟨48940,119727726151,9298290865,0,0,0,0,[104898824, 104898824, 104898824, 104898824, 104898824, 121850151, 121850151, 136554239, 121850151, 121850151, 188519365, 114150348, 214417546, 214417546, 170456466, 170456466, 114150348, 114150348, 114150348, 114150348, 76824514, 137165290, 133283254, 160850919, 175429710],[3759535, 3759535, 3759535, 3759535, 3759535, 3215578, 3215578, 2848847, 3215578, 3215578, 2011320, 3437996, 1742805, 1742805, 2229391, 2229391, 3437996, 3437996, 3437996, 3437996, 5211344, 2835434, 2920647, 2389284, 2169350]⟩,
⟨54848,119752020711,11337910177,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 136554239, 123422442, 123422442, 170456466, 114150349, 214417546, 170456466, 170456466, 170456466, 114150349, 114150349, 114150349, 114150349, 78490356, 137165290, 133283254, 161174023, 175429710],[3402140, 3402140, 3402140, 3402140, 3402140, 3171574, 3171574, 2848847, 3171574, 3171574, 2229391, 3437996, 1742805, 2229391, 2229391, 2229391, 3437996, 3437996, 3437996, 3437996, 5096160, 2835434, 2920647, 2383906, 2169350]⟩,
⟨50132,119727726151,8724993758,0,0,0,0,[97144739, 97144739, 97144739, 97144739, 97144739, 117372997, 117372997, 158717900, 117372997, 117372997, 184585201, 114150348, 210061484, 210061484, 170456466, 210061484, 114150348, 114150348, 114150348, 114150348, 75568635, 137165290, 136863940, 160607330, 176269587],[4079969, 4079969, 4079969, 4079969, 4079969, 3340880, 3340880, 2424791, 3340880, 3340880, 2058817, 3437996, 1778662, 1778662, 2229391, 1778662, 3437996, 3437996, 3437996, 3437996, 5298181, 2835434, 2842048, 2393339, 2159210]⟩,
⟨72374,130486617596,26098508590,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 141694079, 141694079, 190263359, 141694079, 141694079, 205956619, 127366765, 234382566, 234382566, 170456466, 234382566, 127366765, 127366765, 127366765, 127366765, 82390901, 146095083, 141960317, 161930568, 177364765],[2789300, 2789300, 2789300, 2789300, 2789300, 2736024, 2736024, 1990265, 2736024, 2736024, 1812451, 3061184, 1578463, 1578463, 2229391, 1578463, 3061184, 3061184, 3061184, 3061184, 4845721, 2639419, 2730180, 2371313, 2145988]⟩]
private theorem success : checkAll pk1_18_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_18_2_0_0 lg mn ≤ 125198218866372454 := by decide +kernel
theorem cert : Cert pk1_18_2_0_0 ![5000000000000,1490000000000,0,0] 125198218866372454 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_18_2_0_0 125198218866372454 ≤ 127740037920569164 := by decide +kernel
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
  | none => ![942321967096,121003981784,21211537165,461681256]
  | some i => match i.val with
    | 1 => ![440467563419,124239956609,18142761623,406356056]
    | 3 => ![415724972653,124239956609,18142761623,431393508]
    | 4 => ![415724972653,124239956609,18142761623,431393508]
    | 5 => ![757044136342,120310328993,18112754134,581668377]
    | 7 => ![990685427562,120310328993,18112754134,529065032]
    | 9 => ![742028910042,120360829256,18112754134,594489933]
    | 10 => ![828644137842,120431347828,18112754134,529103395]
    | 12 => ![663453567096,120310328993,18589731089,667799455]
    | 13 => ![1054245968022,120310328993,18112754134,529065032]
    | 15 => ![853301486642,120310328993,18112754134,529065032]
    | 16 => ![663453143282,120310328993,18112754134,667799455]
    | 17 => ![835221637922,120327269151,18112754134,529065032]
    | 18 => ![663453567096,120310328993,18546683734,667799455]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124239176606,18141685911,135946600,2862185,100334165,3945200,[61152837, 61152837, 61152837, 61152837, 61152837, 106664081, 106664081, 132206956, 106664081, 106664081, 176383678, 109078400, 200727994, 200727994, 200727994, 200727994, 109078400, 109078400, 109078400, 109078400, 70722064, 137165290, 133283254, 159667295, 175429710],[6594058, 6594058, 6594058, 6594058, 6594058, 3698183, 3698183, 2944272, 3698183, 3698183, 2157833, 3614273, 1863927, 1863927, 1863927, 1863927, 3614273, 3614273, 3614273, 3614273, 5675414, 2835434, 2920647, 2408987, 2169350]⟩,
⟨66736,124239176606,18141685911,128310011,3034785,94698049,4183354,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 175176606, 108331928, 199354323, 170456466, 199354323, 199354323, 108331928, 108331928, 108331928, 108331928, 70336738, 137165290, 133283254, 159592557, 175429710],[6949780, 6949780, 6949780, 6949780, 6949780, 3745925, 3745925, 2944272, 3745925, 3745925, 2172406, 3640217, 1880511, 2229391, 1880511, 1880511, 3640217, 3640217, 3640217, 3640217, 5706075, 2835434, 2920647, 2410231, 2169350]⟩,
⟨66736,124239176606,18141685911,128310011,3034785,94698049,4183354,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 175176606, 108331928, 199354323, 199354323, 199354323, 199354323, 108331928, 108331928, 108331928, 108331928, 70336738, 137165291, 133283254, 159592557, 175429710],[6949780, 6949780, 6949780, 6949780, 6949780, 3745925, 3745925, 2944272, 3745925, 3745925, 2172406, 3640217, 1880511, 1880511, 1880511, 1880511, 3640217, 3640217, 3640217, 3640217, 5706075, 2835434, 2920647, 2410231, 2169350]⟩,
⟨53888,120309548990,10681707891,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 118912827, 118912828, 132206956, 118912828, 118912828, 170456466, 114150348, 214417546, 170456466, 170456466, 214417546, 114150348, 114150348, 114150348, 114150348, 74797713, 137165290, 133283254, 160457803, 175429710],[4245750, 4245750, 4245750, 4245750, 4245750, 3297785, 3297785, 2944272, 3297785, 3297785, 2229391, 3437996, 1742805, 2229391, 2229391, 1742805, 3437996, 3437996, 3437996, 3437996, 5351486, 2835434, 2920647, 2395828, 2169350]⟩,
⟨49888,120309548990,8632624748,0,0,0,0,[122306794, 122306794, 122306794, 122306794, 122306794, 118912827, 118912827, 132206956, 118912827, 118912827, 200549306, 114150348, 214417546, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 78436309, 137165290, 133283254, 161163540, 175429710],[3202798, 3202798, 3202798, 3202798, 3202798, 3297785, 3297785, 2944272, 3297785, 3297785, 1866084, 3437996, 1742805, 1742805, 1742805, 2229391, 3437996, 3437996, 3437996, 3437996, 5099897, 2835434, 2920647, 2384081, 2169350]⟩,
⟨53272,120360049253,11798842295,0,0,0,0,[91608441, 91608441, 91608441, 91608441, 91608441, 120359971, 120359971, 132206956, 120359971, 120359971, 188418529, 114150348, 214417546, 214417546, 170456466, 170456466, 114150348, 114150348, 114150348, 114150348, 74563876, 137165290, 133283254, 160412448, 175429710],[4339338, 4339338, 4339338, 4339338, 4339338, 3257283, 3257283, 2944272, 3257283, 3257283, 2012538, 3437996, 1742805, 1742805, 2229391, 2229391, 3437996, 3437996, 3437996, 3437996, 5369717, 2835434, 2920647, 2396583, 2169350]⟩,
⟨58946,120430567825,14237903172,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 122380763, 122380763, 132206956, 122380763, 122380763, 192644069, 114150348, 214417546, 170456466, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 75912769, 137165290, 133283254, 160674078, 175429710],[3862064, 3862064, 3862064, 3862064, 3862064, 3200727, 3200727, 2944272, 3200727, 3200727, 1961523, 3437996, 1742805, 2229391, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 5274386, 2835434, 2920647, 2392228, 2169350]⟩,
⟨51784,120309548990,9041792436,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 135690864, 115997570, 115997570, 184585201, 114150348, 210061484, 170456466, 210061484, 210061484, 114150348, 114150348, 114150348, 114150348, 73340186, 137165290, 133846102, 160175102, 175911854],[4874444, 4874444, 4874444, 4874444, 4874444, 3379374, 3379374, 2867798, 3379374, 3379374, 2058817, 3437996, 1778662, 2229391, 1778662, 1778662, 3437996, 3437996, 3437996, 3437996, 5467087, 2835434, 2908292, 2400534, 2163529]⟩,
⟨46746,120309548990,6593903086,0,0,0,0,[130153744, 130153744, 130153744, 130153744, 130153744, 118912827, 118912827, 132206956, 118912827, 118912827, 203650111, 114150348, 214417546, 170456466, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 79426159, 137165290, 133283254, 161355531, 175429710],[2989342, 2989342, 2989342, 2989342, 2989342, 3297785, 3297785, 2944272, 3297785, 3297785, 1831437, 3437996, 1742805, 2229391, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 5031454, 2835434, 2920647, 2380885, 2169350]⟩,
⟨49416,120309548990,8478688230,0,0,0,0,[105345816, 105345816, 105345816, 105345816, 105345816, 118912827, 118912827, 132206956, 118912827, 118912827, 193846997, 114150348, 214417546, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 76296772, 137165290, 133283254, 160748558, 175429710],[3744000, 3744000, 3744000, 3744000, 3744000, 3297785, 3297785, 2944272, 3297785, 3297785, 1947001, 3437996, 1742805, 1742805, 1742805, 2229391, 3437996, 3437996, 3437996, 3437996, 5247834, 2835434, 2920647, 2390988, 2169350]⟩,
⟨48940,120309548990,9177265304,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 132206956, 115997570, 115997570, 184585201, 114150348, 210061484, 210061484, 170456466, 210061484, 114150348, 114150348, 114150348, 114150348, 73340186, 137165290, 133283254, 160175102, 175429710],[4874444, 4874444, 4874444, 4874444, 4874444, 3379374, 3379374, 2944272, 3379374, 3379374, 2058817, 3437996, 1778662, 1778662, 2229391, 1778662, 3437996, 3437996, 3437996, 3437996, 5467087, 2835434, 2920647, 2400534, 2169350]⟩,
⟨54848,120326489148,11209931116,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 119398267, 119398268, 132206956, 119398268, 119398268, 192964961, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 76015205, 137165290, 133283254, 160693946, 175429710],[3827750, 3827750, 3827750, 3827750, 3827750, 3284199, 3284199, 2944272, 3284199, 3284199, 1957649, 3437996, 1742805, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 5267303, 2835434, 2920647, 2391897, 2169350]⟩,
⟨50132,120309548990,8598093304,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 135374322, 115997570, 115997570, 184585201, 114150348, 170456466, 170456466, 210061484, 210061484, 114150348, 114150348, 114150348, 114150348, 73340186, 137165290, 133794963, 160175102, 175911854],[4874444, 4874444, 4874444, 4874444, 4874444, 3379374, 3379374, 2874747, 3379374, 3379374, 2058817, 3437996, 2229391, 2229391, 1778662, 1778662, 3437996, 3437996, 3437996, 3437996, 5467087, 2835434, 2909415, 2400534, 2163529]⟩,
⟨63174,121003201781,21210429328,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 131479951, 131479951, 154614204, 131479951, 131479951, 170456466, 122563691, 225543865, 225543865, 225543865, 225543865, 122563691, 122563691, 122563691, 122563691, 77683123, 137741017, 136903293, 161017453, 176609025],[3369903, 3369903, 3369903, 3369903, 3369903, 2960231, 2960231, 2493100, 2960231, 2960231, 2229391, 3195608, 1651218, 1651218, 1651218, 1651218, 3195608, 3195608, 3195608, 3195608, 5151976, 2822796, 2841185, 2386512, 2155112]⟩]
private theorem success : checkAll pk1_18_2_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_18_2_2_0 lg mn ≤ 117260696923281193 := by decide +kernel
theorem cert : Cert pk1_18_2_2_0 ![5000000000000,1490000000000,0,0] 117260696923281193 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_18_2_2_0 117260696923281193 ≤ 119694676107415803 := by decide +kernel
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
  | none => ![1448377216267,127893580472,26595725566,382135588]
  | some i => match i.val with
    | 1 => ![440467429084,128372963888,17210015895,406356056]
    | 3 => ![415725206353,128372963888,17210015895,432056320]
    | 4 => ![415725206353,128372963888,17210015895,432056320]
    | 5 => ![1118581203347,112332060482,17180008933,502405520]
    | 7 => ![1263110743307,112300794864,17180008933,478748664]
    | 9 => ![1135073950427,112359905515,17180008933,494854765]
    | 10 => ![1172988927987,112514522647,17180008933,478748664]
    | 12 => ![1074378072147,112300794864,18173334991,523291992]
    | 13 => ![1377360211427,112300794864,17180008933,478748664]
    | 15 => ![1108680191927,112300794864,17180008933,506938576]
    | 16 => ![1163461352247,112433951697,17180008933,481857986]
    | 17 => ![1197915428567,112349444625,17180008933,478748664]
    | 18 => ![1074378072147,112300794864,18080059333,523291992]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128372183885,17208940183,135946600,2862185,100334165,3945200,[67220893, 67220893, 67220893, 67220893, 67220893, 84037095, 84037095, 93311459, 84037095, 84037095, 160350555, 99163268, 207533203, 207533203, 207533203, 207533203, 99163268, 99163268, 99163268, 99163268, 70722064, 133179727, 129410489, 154422962, 169722927],[5983445, 5983445, 5983445, 5983445, 5983445, 4747855, 4747855, 4253358, 4747855, 4747855, 2397613, 3994676, 1799473, 1799473, 1799473, 1799473, 3994676, 3994676, 3994676, 3994676, 5675414, 2922919, 3005657, 2496284, 2241602]⟩,
⟨66736,128372183885,17208940183,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 159143484, 98416796, 207533203, 207533203, 207533203, 207533203, 98416796, 98416796, 98416796, 98416796, 70336738, 133179726, 129410489, 154348225, 169722927],[6207840, 6207840, 6207840, 6207840, 6207840, 4847310, 4847310, 4347140, 4847310, 4847310, 2417706, 4026219, 1799473, 1799473, 1799473, 1799473, 4026219, 4026219, 4026219, 4026219, 5706075, 2922919, 3005657, 2497528, 2241602]⟩,
⟨66736,128372183885,17208940183,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 159143484, 98416796, 207533203, 207533203, 207533203, 207533203, 98416796, 98416796, 98416796, 98416796, 70336738, 133179726, 129410489, 154348225, 169722927],[6207840, 6207840, 6207840, 6207840, 6207840, 4847310, 4847310, 4347140, 4847310, 4847310, 2417706, 4026219, 1799473, 1799473, 1799473, 1799473, 4026219, 4026219, 4026219, 4026219, 5706075, 2922919, 3005657, 2497528, 2241602]⟩,
⟨53888,112331280479,12451561890,0,0,0,0,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 124804219, 112399742, 112399742, 180815164, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 77254855, 133179726, 129410489, 155690054, 169722927],[3667189, 3667189, 3667189, 3667189, 3667189, 3498839, 3498839, 3132902, 3498839, 3498839, 2104332, 3565376, 1799473, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 5181588, 2922919, 3005657, 2475192, 2241602]⟩,
⟨49888,112300014861,10367875402,0,0,0,0,[121452922, 121452922, 121452922, 121452922, 121452922, 111147637, 111147637, 125398593, 111147637, 111147637, 170456466, 110485302, 207533203, 207533203, 202924354, 207533203, 110485302, 110485302, 110485302, 110485302, 79505673, 133179726, 129410489, 156126620, 169722927],[3226695, 3226695, 3226695, 3226695, 3226695, 3542356, 3542356, 3116267, 3542356, 3542356, 2229391, 3565376, 1799473, 1799473, 1837411, 1799473, 3565376, 3565376, 3565376, 3565376, 5025956, 2922919, 3005657, 2467925, 2241602]⟩,
⟨53272,112359125512,13485540288,0,0,0,0,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 125398593, 113514862, 113514862, 181619761, 110485302, 202924354, 202924354, 202924354, 207533203, 110485302, 110485302, 110485302, 110485302, 77511702, 133179726, 129410489, 155739872, 169722927],[3612074, 3612074, 3612074, 3612074, 3612074, 3460083, 3460083, 3116267, 3460083, 3460083, 2094618, 3565376, 1837411, 1837411, 1837411, 1799473, 3565376, 3565376, 3565376, 3565376, 5163829, 2922919, 3005657, 2474363, 2241602]⟩,
⟨58946,112513742644,15989965019,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 125398593, 116078427, 116078427, 183469460, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 78102169, 133179726, 129410489, 155854398, 169722927],[3485367, 3485367, 3485367, 3485367, 3485367, 3377111, 3377111, 3116267, 3377111, 3377111, 2072287, 3565376, 1799473, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 5123001, 2922919, 3005657, 2472456, 2241602]⟩,
⟨51784,112300014861,10828890124,0,0,0,0,[103305523, 103305523, 103305523, 103305523, 103305523, 109411007, 109411007, 121485645, 109411007, 109411007, 178658690, 110485302, 214247110, 214247110, 214247110, 214247110, 110485302, 110485302, 110485302, 110485302, 76566457, 133179726, 130582256, 155556534, 170722983],[3819645, 3819645, 3819645, 3819645, 3819645, 3602713, 3602713, 3225779, 3602713, 3602713, 2130367, 3565376, 1744208, 1744208, 1744208, 1744208, 3565376, 3565376, 3565376, 3565376, 5229187, 2922919, 2979936, 2477414, 2226174]⟩,
⟨46746,112300014861,8320680451,0,0,0,0,[125398593, 125398593, 125398593, 125398593, 125398593, 111147637, 111147637, 125398593, 111147637, 111147637, 170456466, 110485302, 207533203, 207533203, 202924354, 207533203, 110485302, 110485302, 110485302, 110485302, 81284928, 133179726, 129410489, 156471722, 169722927],[3116267, 3116267, 3116267, 3116267, 3116267, 3542356, 3542356, 3116267, 3542356, 3542356, 2229391, 3565376, 1799473, 1799473, 1837411, 1799473, 3565376, 3565376, 3565376, 3565376, 4911471, 2922919, 3005657, 2462180, 2241602]⟩,
⟨49416,112300014861,10203934676,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 111147637, 111147637, 124060902, 111147637, 111147637, 180332142, 110485302, 202924354, 202924354, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 77100663, 133179726, 129410489, 155660147, 169722927],[3700277, 3700277, 3700277, 3700277, 3700277, 3542356, 3542356, 3153705, 3542356, 3542356, 2110164, 3565376, 1837411, 1837411, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 5192250, 2922919, 3005657, 2475690, 2241602]⟩,
⟨48940,112433171694,10815638555,0,0,0,0,[111871235, 111871235, 111871235, 111871235, 111871235, 115434225, 115434225, 125398593, 115434225, 115434225, 183004646, 110485302, 207533203, 202924354, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 77953790, 133179726, 129410489, 155825619, 169722927],[3517207, 3517207, 3517207, 3517207, 3517207, 3395141, 3395141, 3116267, 3395141, 3395141, 2077899, 3565376, 1799473, 1837411, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 5133261, 2922919, 3005657, 2472935, 2241602]⟩,
⟨54848,112348664622,12987216736,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095932, 125398593, 113095932, 113095932, 184685493, 110485303, 207533203, 207533203, 207533203, 202924354, 110485303, 110485303, 110485303, 110485303, 78490356, 133179726, 129410489, 155929691, 169722927],[3402140, 3402140, 3402140, 3402140, 3402140, 3474643, 3474643, 3116267, 3474643, 3474643, 2057606, 3565376, 1799473, 1799473, 1799473, 1837411, 3565376, 3565376, 3565376, 3565376, 5096160, 2922919, 3005657, 2471203, 2241602]⟩,
⟨50132,112300014861,10345040060,0,0,0,0,[103305523, 103305523, 103305523, 103305523, 103305523, 109411007, 109411007, 121485645, 109411007, 109411007, 178658690, 110485302, 202924354, 213614629, 213614629, 213614629, 110485302, 110485302, 110485302, 110485302, 76566457, 133179726, 130471870, 155556534, 170722983],[3819645, 3819645, 3819645, 3819645, 3819645, 3602713, 3602713, 3225779, 3602713, 3602713, 2130367, 3565376, 1837411, 1749414, 1749414, 1749414, 3565376, 3565376, 3565376, 3565376, 5229187, 2922919, 2982359, 2477414, 2226174]⟩,
⟨72374,127892800469,26594567129,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 134698307, 134698307, 149563661, 134698307, 134698307, 196904332, 121768690, 250671240, 250671240, 202924354, 250671240, 121768690, 121768690, 121768690, 121768690, 82390901, 144040752, 140474795, 156686236, 171657981],[2789300, 2789300, 2789300, 2789300, 2789300, 2889586, 2889586, 2577171, 2889586, 2889586, 1910090, 3217858, 1444382, 1444382, 1837411, 1444382, 3217858, 3217858, 3217858, 3217858, 4845721, 2684513, 2762788, 2458609, 2214886]⟩]
private theorem success : checkAll pk1_22_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_22_18_0_0 lg mn ≤ 121089160321749995 := by decide +kernel
theorem cert : Cert pk1_22_18_0_0 ![5000000000000,1490000000000,0,0] 121089160321749995 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_22_18_0_0 121089160321749995 ≤ 123630979375946705 := by decide +kernel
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
  | none => ![1448377216267,106744970681,30640323909,382135577]
  | some i => match i.val with
    | 1 => ![440467429084,113474034616,20572437418,406356056]
    | 3 => ![415725206353,113708434207,20572437418,432056320]
    | 4 => ![415725206353,113708434697,20572437418,432056320]
    | 5 => ![1071753428467,90952499457,20542430456,585277332]
    | 7 => ![1243555360167,90952499457,20542430456,585277332]
    | 9 => ![1001533947167,90952499457,20542430456,585277332]
    | 10 => ![1172988927987,91514399850,20638520079,583751780]
    | 12 => ![985723903096,91502171159,21884912034,572639392]
    | 13 => ![1373340149847,90952499457,20542430456,585277332]
    | 15 => ![1108680191927,90952499457,20542430456,585277332]
    | 16 => ![1003927510967,92227090606,20542430456,585277332]
    | 17 => ![1197915428567,91823254502,20542430456,585277332]
    | 18 => ![1197803103096,93827131034,23811164386,513519184]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,113473254613,20571361706,135946600,2862185,100334165,3945200,[67220893, 67220893, 67220893, 67220893, 67220893, 74737790, 74737790, 53275960, 75864421, 75864421, 151317496, 93577084, 181365739, 181365739, 181365739, 181365739, 93577084, 93577084, 93577084, 93577084, 70722064, 133179726, 129410489, 154422962, 169722927],[5983445, 5983445, 5983445, 5983445, 5983445, 5355878, 5355878, 7599007, 5277729, 5277729, 2547977, 4239948, 2097685, 2097685, 2097685, 2097685, 4239948, 4239948, 4239948, 4239948, 5675414, 2922919, 3005657, 2496284, 2241602]⟩,
⟨66736,113473254613,20571361706,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 72092659, 72092659, 51418411, 73219290, 73219290, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 133179726, 129410489, 154348225, 169722927],[6207840, 6207840, 6207840, 6207840, 6207840, 5566354, 5566354, 7881696, 5476707, 5476707, 2568070, 4277635, 2097685, 2097685, 2097685, 2097685, 4277635, 4277635, 4277635, 4277635, 5706075, 2922919, 3005657, 2497528, 2241602]⟩,
⟨66736,113473254613,20571361706,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 72092659, 72092659, 51418412, 73219290, 73219290, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 133179726, 129410489, 154348225, 169722927],[6207840, 6207840, 6207840, 6207840, 6207840, 5566354, 5566354, 7881696, 5476707, 5476707, 2568070, 4277635, 2097685, 2097685, 2097685, 2097685, 4277635, 4277635, 4277635, 4277635, 5706075, 2922919, 3005657, 2497528, 2241602]⟩,
⟨53888,90951719454,17194282887,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 100112987, 100112987, 81253106, 115703589, 115703589, 169497590, 96554423, 181365739, 181365739, 181365739, 181365739, 96554423, 96554423, 96554423, 96554423, 76525584, 133179726, 129410489, 155548606, 169722927],[3830309, 3830309, 3830309, 3830309, 3830309, 3954546, 3954546, 4913363, 3387602, 3387602, 2245353, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 5232013, 2922919, 3005657, 2477546, 2241602]⟩,
⟨49888,90951719454,14992943849,0,0,0,0,[108416157, 108416157, 108416157, 108416157, 108416157, 100112987, 100112987, 94151142, 134070260, 134070260, 177878985, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 79201125, 133179726, 129410489, 156067551, 169722927],[3637289, 3637289, 3637289, 3637289, 3637289, 3954546, 3954546, 4210966, 2903372, 2903372, 2139780, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 5047014, 2922919, 3005657, 2468908, 2241602]⟩,
⟨53272,90951719454,17998497793,0,0,0,0,[96301306, 96301306, 96301306, 96301306, 96301306, 100112987, 100112987, 75981388, 108196717, 108196717, 166071925, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 75432030, 133179726, 129410489, 155336501, 169722927],[4115609, 4115609, 4115609, 4115609, 4115609, 3954546, 3954546, 5269641, 3644916, 3644916, 2302376, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 5307627, 2922919, 3005657, 2481077, 2241602]⟩,
⟨58946,91513619847,20637473723,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 103994052, 103994052, 88853386, 126526309, 126526309, 174436400, 96804322, 181835146, 181835146, 181835146, 181835146, 96804322, 96804322, 96804322, 96804322, 78102169, 133264037, 129492414, 155854398, 169800118],[3485367, 3485367, 3485367, 3485367, 3485367, 3790980, 3790980, 4478431, 3084706, 3084706, 2181342, 4094354, 2092018, 2092018, 2092018, 2092018, 4094354, 4094354, 4094354, 4094354, 5123001, 2921069, 3003858, 2472456, 2240317]⟩,
⟨51784,91501391156,15469506137,0,0,0,0,[94781093, 94781093, 94781093, 94781093, 94781093, 103936882, 103936882, 74794435, 106506508, 106506508, 165300620, 101384689, 190438808, 190438808, 190438808, 190438808, 101384689, 101384689, 101384689, 101384689, 75185811, 133562596, 130993996, 155288745, 170501348],[4179845, 4179845, 4179845, 4179845, 4179845, 3792967, 3792967, 5351713, 3703659, 3703659, 2315215, 3900810, 1988147, 1988147, 1988147, 1988147, 3900810, 3900810, 3900810, 3900810, 5324651, 2914515, 2970898, 2481872, 2228849]⟩,
⟨46746,90951719454,12923164526,0,0,0,0,[108416157, 108416157, 108416157, 108416157, 108416157, 100112987, 100112987, 103894750, 138797492, 138797492, 184210572, 96554423, 181365739, 181365739, 181365739, 181365739, 96554423, 96554423, 96554423, 96554423, 81222318, 133179726, 129410489, 156459579, 169722927],[3637289, 3637289, 3637289, 3637289, 3637289, 3954546, 3954546, 3794748, 2799606, 2799606, 2063340, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 4915193, 2922919, 3005657, 2462382, 2241602]⟩,
⟨49416,90951719454,14802338300,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 100112987, 100112987, 84025403, 119651311, 119651311, 171299083, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 77100663, 133179726, 129410489, 155660147, 169722927],[3700277, 3700277, 3700277, 3700277, 3700277, 3954546, 3954546, 4748551, 3277117, 3277117, 2219218, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 5192250, 2922919, 3005657, 2475690, 2241602]⟩,
⟨48940,92226310603,15018888278,0,0,0,0,[96531430, 96531430, 96531430, 96531430, 96531430, 107325943, 107325943, 76161064, 108452574, 108452574, 166188682, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 75469302, 133179726, 129410489, 155343731, 169722927],[4105885, 4105885, 4105885, 4105885, 4105885, 3675180, 3675180, 5257218, 3636024, 3636024, 2300432, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 5305049, 2922919, 3005657, 2480957, 2241602]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 105437974, 105437974, 90724727, 129191079, 129191079, 175652434, 96554423, 181365739, 181365739, 181365739, 181365739, 96554423, 96554423, 96554423, 96554423, 78490356, 133179726, 129410489, 155929691, 169722927],[3402140, 3402140, 3402140, 3402140, 3402140, 3740797, 3740797, 4383954, 3010473, 3010473, 2166661, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 5096160, 2922919, 3005657, 2471203, 2241602]⟩,
⟨50132,93826351031,14374301511,0,0,0,0,[115173299, 115173299, 115173299, 115173299, 115173299, 114806271, 114806271, 90716277, 129179048, 129179048, 175646944, 108313655, 203454027, 203454027, 203454027, 203454027, 108313655, 108313655, 108313655, 108313655, 78488604, 135182027, 133265520, 155929351, 171031546],[3402443, 3402443, 3402443, 3402443, 3402443, 3415199, 3415199, 4384380, 3010737, 3010737, 2166727, 3640852, 1833051, 1833051, 1833051, 1833051, 3640852, 3640852, 3640852, 3640852, 5096281, 2878968, 2921036, 2471208, 2222448]⟩,
⟨72374,106744190678,30639165472,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 154840347, 154840347, 109528162, 155966978, 155966978, 187871273, 116182506, 202924354, 249370525, 249370525, 249370525, 116182506, 116182506, 116182506, 116182506, 82390901, 144040752, 141279249, 156686236, 171657981],[2789300, 2789300, 2789300, 2789300, 2789300, 2489336, 2489336, 3598641, 2470582, 2470582, 2019145, 3374199, 1837411, 1455089, 1455089, 1455089, 3374199, 3374199, 3374199, 3374199, 4845721, 2684513, 2745129, 2458609, 2214886]⟩]
private theorem success : checkAll pk1_22_22_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_22_22_4_0 lg mn ≤ 117971566462131024 := by decide +kernel
theorem cert : Cert pk1_22_22_4_0 ![5000000000000,1490000000000,0,0] 117971566462131024 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_22_22_4_0 117971566462131024 ≤ 120513385516327734 := by decide +kernel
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
  | none => ![1448377269395,130382591362,26119710857,382135530]
  | some i => match i.val with
    | 1 => ![440467563418,125499998305,17858392777,406356056]
    | 3 => ![415724972652,125499998305,17858392777,432056320]
    | 4 => ![415724972652,125499998305,17858392777,432056320]
    | 5 => ![1106728727561,123651854426,18328924789,579052408]
    | 7 => ![1284456302201,123651854426,18328924789,579052408]
    | 9 => ![1126814137761,123666473653,18328924789,579052408]
    | 10 => ![1172989062321,123755933104,18708332389,568434600]
    | 12 => ![1008439669395,123651854426,20146198931,579049880]
    | 13 => ![1375986777821,123651854426,18328924789,579052408]
    | 15 => ![1108680326261,123651854426,18328924789,579052408]
    | 16 => ![1108949809101,124083848513,18328924789,579052408]
    | 17 => ![1197915231841,123651854426,18328924789,579052408]
    | 18 => ![975823269395,123669262058,20131580259,579130452]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125499218302,17857317065,135946600,2862185,100334165,3945200,[67220893, 67220893, 67220893, 67220893, 67220893, 100095183, 100095183, 130131271, 100095183, 100095183, 98064565, 89785933, 111599348, 111599348, 111599348, 111599348, 89785933, 89785933, 89785933, 89785933, 64796372, 119449474, 116068829, 159667295, 175429710],[5983445, 5983445, 5983445, 5983445, 5983445, 3955298, 3955298, 2989835, 3955298, 3955298, 4041102, 4431350, 3526657, 3526657, 3526657, 3526657, 4431350, 4431350, 4431350, 4431350, 6212502, 3282766, 3377380, 2408987, 2169350]⟩,
⟨66736,125499218302,17857317065,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 130131271, 98721512, 98721512, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 119449474, 116068829, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 4013343, 4013343, 2989835, 4013343, 4013343, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨66736,125499218302,17857317065,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 130131271, 98721512, 98721512, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 119449475, 116068829, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 4013343, 4013343, 2989835, 4013343, 4013343, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨53888,123651074423,9940442772,0,0,0,0,[106416165, 106416165, 106416165, 106416165, 106416165, 122726252, 122726252, 133784840, 122726252, 122726252, 117950936, 101767890, 134230418, 134230418, 134230418, 134230418, 101767891, 101767890, 101767890, 101767890, 71144576, 119449474, 116659087, 160898585, 175985865],[3706799, 3706799, 3706799, 3706799, 3706799, 3191058, 3191058, 2909637, 3191058, 3191058, 3324705, 3884618, 2899856, 2899856, 2899856, 2899856, 3884618, 3884618, 3884618, 3884618, 5641794, 3282766, 3360860, 2388491, 2162636]⟩,
⟨49888,123651074423,7908689486,0,0,0,0,[123505358, 123505358, 123505358, 123505358, 123505358, 123422441, 123422441, 133784840, 123422441, 123422441, 126621422, 101767890, 144097596, 144097596, 144097596, 144097596, 101767890, 101767890, 101767890, 101767890, 73912401, 119449474, 116659087, 161435429, 175985865],[3169253, 3169253, 3169253, 3169253, 3169253, 3171574, 3171574, 2909637, 3171574, 3171574, 3082044, 3884618, 2683265, 2683265, 2683265, 2683265, 3884618, 3884618, 3884618, 3884618, 5421555, 3282766, 3360860, 2379555, 2162636]⟩,
⟨53272,123665693650,11101969790,0,0,0,0,[108347467, 108347467, 108347467, 108347467, 108347467, 123841372, 123841373, 133784840, 123841373, 123841373, 118930814, 101767890, 135345538, 135345538, 135345538, 135345538, 101767890, 101767890, 101767890, 101767890, 71457376, 119470031, 116659087, 160959255, 175985865],[3639677, 3639677, 3639677, 3639677, 3639677, 3159849, 3159849, 2909637, 3159849, 3159849, 3297281, 3884618, 2875378, 2875378, 2875378, 2875378, 3884618, 3884618, 3884618, 3884618, 5616904, 3282190, 3360860, 2387481, 2162636]⟩,
⟨58946,123755153101,13502143712,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 126404937, 126404937, 136554239, 126404937, 126404937, 121183470, 103132666, 137909103, 137909103, 137909103, 137909103, 103132666, 103132666, 103132666, 103132666, 72176477, 119595825, 117106502, 161098731, 176407429],[3485367, 3485367, 3485367, 3485367, 3485367, 3088102, 3088102, 2848847, 3088102, 3088102, 3234236, 3826950, 2819106, 2819106, 2819106, 2819106, 3826950, 3826950, 3826950, 3826950, 5559685, 3278670, 3348339, 2385159, 2157546]⟩,
⟨51784,123651074423,8296226929,0,0,0,0,[96965310, 96965310, 96965310, 96965310, 96965310, 117269396, 117269396, 147051938, 117269396, 117269396, 113155888, 101767890, 128773562, 128773562, 128773562, 128773562, 101767891, 101767891, 101767891, 101767891, 69613882, 119449474, 118802475, 160601693, 176264921],[4087551, 4087551, 4087551, 4087551, 4087551, 3343780, 3343780, 2618981, 3343780, 3343780, 3472559, 3884618, 3021812, 3021812, 3021812, 3021812, 3884618, 3884618, 3884618, 3884618, 5766331, 3282766, 3300873, 2393433, 2159267]⟩,
⟨46746,123651074423,5873502825,0,0,0,0,[132306361, 132306361, 132306361, 132306361, 132306361, 123422441, 123422441, 133784840, 123422441, 123422441, 131086756, 101767890, 149179232, 149179232, 149179232, 149179232, 101767890, 101767890, 101767890, 101767890, 75337842, 119449474, 116659087, 161711906, 175985865],[2942090, 2942090, 2942090, 2942090, 2942090, 3171574, 3171574, 2909637, 3171574, 3171574, 2968861, 3884618, 2583570, 2583570, 2583570, 2583570, 3884618, 3884618, 3884618, 3884618, 5314139, 3282766, 3360860, 2374953, 2162636]⟩,
⟨49416,123651074423,7758926658,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 122834610, 122834610, 133784840, 122834610, 122834610, 118046152, 101767890, 134338776, 134338776, 134338776, 134338776, 101767891, 101767890, 101767890, 101767890, 71174971, 119449474, 116659087, 160904480, 175985865],[3700277, 3700277, 3700277, 3700277, 3700277, 3188026, 3188026, 2909637, 3188026, 3188026, 3322041, 3884618, 2897477, 2897477, 2897477, 2897477, 3884618, 3884618, 3884618, 3884618, 5639376, 3282766, 3360860, 2388393, 2162636]⟩,
⟨48940,124083068510,8392331672,0,0,0,0,[106629731, 106629731, 106629731, 106629731, 106629731, 122849564, 122849564, 133784840, 122849564, 122849564, 118059292, 101767890, 134353729, 134353729, 134353729, 134353729, 101767890, 101767890, 101767890, 101767890, 71179166, 120056925, 116659087, 160905294, 175985865],[3699377, 3699377, 3699377, 3699377, 3699377, 3187607, 3187607, 2909637, 3187607, 3187607, 3321673, 3884618, 2897149, 2897149, 2897149, 2897149, 3884618, 3884618, 3884618, 3884618, 5639042, 3265765, 3360860, 2388379, 2162636]⟩,
⟨54848,123651074423,10469285896,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 133784840, 123422442, 123422442, 122399504, 101767890, 139292973, 139292973, 139292973, 139292973, 101767890, 101767890, 101767890, 101767890, 72564664, 119449474, 116659087, 161174023, 175985865],[3402140, 3402140, 3402140, 3402140, 3402140, 3171574, 3171574, 2909637, 3171574, 3171574, 3200203, 3884618, 2788730, 2788730, 2788730, 2788730, 3884618, 3884618, 3884618, 3884618, 5528796, 3282766, 3360860, 2383906, 2162636]⟩,
⟨50132,123668482055,7865481753,0,0,0,0,[93829092, 93829092, 93829092, 93829092, 93829092, 115458567, 115458567, 146945236, 115458567, 115458567, 111564676, 102146361, 126962732, 126962732, 126962732, 126962732, 102146361, 102146361, 102146361, 102146361, 69105929, 119473952, 118785236, 160503171, 176183380],[4227225, 4227225, 4227225, 4227225, 4227225, 3394459, 3394459, 2620757, 3394459, 3394459, 3527862, 3868626, 3072491, 3072491, 3072491, 3072491, 3868626, 3868626, 3868626, 3868626, 5812417, 3282081, 3301356, 2395073, 2160251]⟩,
⟨72374,130381811359,26118552420,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 141694079, 141694079, 190409664, 141694079, 141694079, 134618342, 123253832, 153198245, 153198245, 153198245, 153198245, 123253832, 123253832, 123253832, 123253832, 76465209, 128913927, 125807201, 161930568, 177364765],[2789300, 2789300, 2789300, 2789300, 2789300, 2736024, 2736024, 1988499, 2736024, 2736024, 2891341, 3176293, 2516670, 2516670, 2516670, 2516670, 3176293, 3176293, 3176293, 3176293, 5236188, 3017883, 3104831, 2371313, 2145988]⟩]
private theorem success : checkAll pk1_26_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_10_0_0 lg mn ≤ 120725731508774105 := by decide +kernel
theorem cert : Cert pk1_26_10_0_0 ![5000000000000,1490000000000,0,0] 120725731508774105 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_10_0_0 120725731508774105 ≤ 123267550562970815 := by decide +kernel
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
  | none => ![942321967097,113780299630,22603553516,461680877]
  | some i => match i.val with
    | 1 => ![440467563420,124239956609,18142761623,406356056]
    | 3 => ![415724972654,124239956609,18142761623,431393508]
    | 4 => ![415724972654,124239956609,18142761623,431393508]
    | 5 => ![757044136343,111480107307,18112754135,586553965]
    | 7 => ![990685427563,111480107307,18112754135,586553965]
    | 9 => ![742028910043,111530607570,18112754135,594489933]
    | 10 => ![828644137843,111601126142,18112754135,586553965]
    | 12 => ![663453567097,111480107307,18589731074,667799455]
    | 13 => ![1054245968023,111480107307,18112754135,586553965]
    | 15 => ![853301486643,111480107307,18112754135,586553965]
    | 16 => ![663453143283,111480107307,18112754135,667799455]
    | 17 => ![835221637923,111497047465,18112754135,586553965]
    | 18 => ![663453567097,111480107307,21010555260,667799455]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124239176606,18141685911,135946600,2862185,100334165,3945200,[61152837, 61152837, 61152837, 61152837, 61152837, 106664081, 106664081, 132206956, 106664081, 106664081, 102949786, 94258742, 117158822, 117158822, 117158822, 117158822, 94258742, 94258742, 94258742, 94258742, 64796372, 119449474, 116068829, 159667295, 175429710],[6594058, 6594058, 6594058, 6594058, 6594058, 3698183, 3698183, 2944272, 3698183, 3698183, 3834677, 4205533, 3346874, 3346874, 3346874, 3346874, 4205533, 4205533, 4205533, 4205533, 6212502, 3282766, 3377380, 2408987, 2169350]⟩,
⟨66736,124239176606,18141685911,128310011,3034785,94698049,4183354,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 101742714, 93153572, 115785152, 115785152, 115785152, 115785152, 93153572, 93153572, 93153572, 93153572, 64411046, 119449474, 116068829, 159592557, 175429710],[6949780, 6949780, 6949780, 6949780, 6949780, 3745925, 3745925, 2944272, 3745925, 3745925, 3885682, 4261330, 3385319, 3385319, 3385319, 3385319, 4261330, 4261330, 4261330, 4261330, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨66736,124239176606,18141685911,128310011,3034785,94698049,4183354,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 101742714, 93153572, 115785152, 115785152, 115785152, 115785152, 93153572, 93153572, 93153572, 93153572, 64411046, 119449474, 116068829, 159592557, 175429710],[6949780, 6949780, 6949780, 6949780, 6949780, 3745925, 3745925, 2944272, 3745925, 3745925, 3885682, 4261330, 3385319, 3385319, 3385319, 3385319, 4261330, 4261330, 4261330, 4261330, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨53888,111479327304,12640554368,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 118912827, 118912828, 132206956, 118912828, 118912828, 115717154, 101767890, 131688332, 131688332, 131688332, 131688332, 101767890, 101767890, 101767890, 101767890, 68872021, 119449475, 116068829, 160457803, 175429710],[4245750, 4245750, 4245750, 4245750, 4245750, 3297785, 3297785, 2944272, 3297785, 3297785, 3387222, 3884618, 2955656, 2955656, 2955656, 2955656, 3884618, 3884618, 3884618, 3884618, 5833639, 3282766, 3377380, 2395828, 2169350]⟩,
⟨49888,111479327304,10545675833,0,0,0,0,[122306794, 122306794, 122306794, 122306794, 122306794, 118912827, 118912827, 132206956, 118912827, 118912827, 127115414, 101767890, 144659769, 144659769, 144659769, 144659769, 101767890, 101767890, 101767890, 101767890, 72510617, 119449474, 116068829, 161163540, 175429710],[3202798, 3202798, 3202798, 3202798, 3202798, 3297785, 3297785, 2944272, 3297785, 3297785, 3068218, 3884618, 2670925, 2670925, 2670925, 2670925, 3884618, 3884618, 3884618, 3884618, 5533097, 3282766, 3377380, 2384081, 2169350]⟩,
⟨53272,111529827567,13660366999,0,0,0,0,[91608441, 91608441, 91608441, 91608441, 91608441, 120359971, 120359971, 132206956, 120359971, 120359971, 114984637, 101767890, 130854713, 130854713, 130854713, 130854713, 101767890, 101767890, 101767890, 101767890, 68638184, 119449475, 116068829, 160412448, 175429710],[4339338, 4339338, 4339338, 4339338, 4339338, 3257283, 3257283, 2944272, 3257283, 3257283, 3409000, 3884618, 2973955, 2973955, 2973955, 2973955, 3884618, 3884618, 3884618, 3884618, 5854855, 3282766, 3377380, 2396583, 2169350]⟩,
⟨58946,111600346139,16192107561,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 122380763, 122380764, 132206956, 122380764, 122380764, 119210177, 101767890, 135663458, 135663458, 135663458, 135663458, 101767890, 101767890, 101767890, 101767890, 69987077, 119449474, 116068829, 160674078, 175429710],[3862064, 3862064, 3862064, 3862064, 3862064, 3200727, 3200727, 2944272, 3200727, 3200727, 3289463, 3884618, 2868400, 2868400, 2868400, 2868400, 3884618, 3884618, 3884618, 3884618, 5733898, 3282766, 3377380, 2392228, 2169350]⟩,
⟨51784,111479327304,11012003001,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 135690864, 115997570, 115997570, 111151309, 101767890, 126492312, 126492312, 126492312, 126492312, 101767890, 101767890, 101767890, 101767890, 67414494, 119449474, 116631677, 160175102, 175911854],[4874444, 4874444, 4874444, 4874444, 4874444, 3379374, 3379374, 2867798, 3379374, 3379374, 3542228, 3884618, 3085657, 3085657, 3085657, 3085657, 3884618, 3884618, 3884618, 3884618, 5965880, 3282766, 3361628, 2400534, 2163529]⟩,
⟨46746,111479327304,8497612676,0,0,0,0,[130153744, 130153744, 130153744, 130153744, 130153744, 118912828, 118912828, 132206956, 118912828, 118912828, 130216219, 101767891, 148188544, 148188544, 148188544, 148188544, 101767891, 101767890, 101767890, 101767890, 73500467, 119449474, 116068829, 161355531, 175429710],[2989342, 2989342, 2989342, 2989342, 2989342, 3297785, 3297785, 2944272, 3297785, 3297785, 2987970, 3884618, 2600061, 2600061, 2600061, 2600061, 3884618, 3884618, 3884618, 3884618, 5454333, 3282766, 3377380, 2380885, 2169350]⟩,
⟨49416,111479327304,10380710037,0,0,0,0,[105345816, 105345816, 105345816, 105345816, 105345816, 118912828, 118912828, 132206956, 118912828, 118912828, 120413106, 101767890, 137032414, 137032414, 137032414, 137032414, 101767890, 101767890, 101767891, 101767891, 70371080, 119449474, 116068829, 160748558, 175429710],[3744000, 3744000, 3744000, 3744000, 3744000, 3297785, 3297785, 2944272, 3297785, 3297785, 3255796, 3884618, 2838350, 2838350, 2838350, 2838350, 3884618, 3884618, 3884618, 3884618, 5703342, 3282766, 3377380, 2390988, 2169350]⟩,
⟨48940,111479327304,11014048696,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 132206956, 115997570, 115997570, 111151309, 101767890, 126492312, 126492312, 126492312, 126492312, 101767890, 101767890, 101767890, 101767890, 67414494, 119449475, 116068829, 160175102, 175429710],[4874444, 4874444, 4874444, 4874444, 4874444, 3379374, 3379374, 2944272, 3379374, 3379374, 3542228, 3884618, 3085657, 3085657, 3085657, 3085657, 3884618, 3884618, 3884618, 3884618, 5965880, 3282766, 3377380, 2400534, 2169350]⟩,
⟨54848,111496267462,13177112266,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 119398267, 119398268, 132206956, 119398268, 119398268, 119531070, 101767890, 136028640, 136028640, 136028640, 136028640, 101767890, 101767890, 101767890, 101767890, 70089513, 119449475, 116068829, 160693946, 175429710],[3827750, 3827750, 3827750, 3827750, 3827750, 3284199, 3284199, 2944272, 3284199, 3284199, 3280482, 3884618, 2860384, 2860384, 2860384, 2860384, 3884618, 3884618, 3884618, 3884618, 5725747, 3282766, 3377380, 2391897, 2169350]⟩,
⟨50132,111479327304,10524038919,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 153361619, 115997570, 115997570, 111151309, 101767890, 126492312, 126492312, 126492312, 126492312, 101767890, 101767890, 101767890, 101767890, 67414494, 119449475, 119449475, 160175102, 175911854],[4874444, 4874444, 4874444, 4874444, 4874444, 3379374, 3379374, 2513951, 3379374, 3379374, 3542228, 3884618, 3085657, 3085657, 3085657, 3085657, 3884618, 3884618, 3884618, 3884618, 5965880, 3282766, 3282766, 2400534, 2163529]⟩,
⟨63174,113779519627,22602445679,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 131479951, 131479951, 164774907, 131479951, 131479951, 124755985, 114224057, 141974693, 141974693, 141974693, 141974693, 114224057, 114224057, 114224057, 114224057, 71757431, 122683899, 121330397, 161017453, 176609025],[3369903, 3369903, 3369903, 3369903, 3369903, 2960231, 2960231, 2323966, 2960231, 2960231, 3134252, 3435434, 2729864, 2729864, 2729864, 2729864, 3435434, 3435434, 3435434, 3435434, 5593029, 3192243, 3230124, 2386512, 2155112]⟩]
private theorem success : checkAll pk1_26_10_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_10_2_0 lg mn ≤ 112808866472802458 := by decide +kernel
theorem cert : Cert pk1_26_10_2_0 ![5000000000000,1490000000000,0,0] 112808866472802458 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_10_2_0 112808866472802458 ≤ 115242845656937068 := by decide +kernel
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
  | none => ![1448377269396,131067596825,25988705936,382138642]
  | some i => match i.val with
    | 1 => ![440467563419,122797792400,18468232258,406356056]
    | 3 => ![415724972653,122797792400,18468232258,432056320]
    | 4 => ![415724972653,122797792400,18468232258,432056320]
    | 5 => ![1139398059422,120522522219,18438224771,647203924]
    | 7 => ![1311578392702,120381962459,18438224771,647206994]
    | 9 => ![1159483469622,120561436006,18438224771,647203924]
    | 10 => ![1205658725242,120650895457,18708331871,635790634]
    | 12 => ![1041109324962,120381962459,19263421271,647206994]
    | 13 => ![1375856009122,120381962459,18438224771,647206994]
    | 15 => ![1108680326262,120381962459,18438224771,647206994]
    | 16 => ![1103763754202,120754794035,18438224771,647203924]
    | 17 => ![1197915231842,120546816779,18438224771,647203924]
    | 18 => ![1007095669396,120381962459,19186890671,647206994]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,122797012397,18467156546,135946600,2862185,100334165,3945200,[67220893, 67220893, 67220893, 67220893, 67220893, 98281421, 98281421, 132901272, 98281421, 98281421, 86361838, 95481128, 98281421, 98281421, 98281421, 98281421, 95481128, 95481128, 95481128, 95481128, 60738826, 107646313, 111337930, 159667295, 175429710],[5983445, 5983445, 5983445, 5983445, 5983445, 4031939, 4031939, 2929032, 4031939, 4031939, 4609650, 4150265, 4031939, 4031939, 4031939, 4031939, 4150265, 4150265, 4150265, 4150265, 6641769, 3664045, 3535742, 2408987, 2169350]⟩,
⟨66736,122797012397,18467156546,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 96907750, 96907750, 131043724, 96907750, 96907750, 85154766, 95481128, 96907750, 96907750, 96907750, 96907750, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 111337930, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 4089983, 4089983, 2969806, 4089983, 4089983, 4681410, 4150265, 4089983, 4089983, 4089983, 4089983, 4150265, 4150265, 4150265, 4150265, 6686174, 3674560, 3535742, 2410231, 2169350]⟩,
⟨66736,122797012397,18467156546,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 96907750, 96907750, 131043724, 96907750, 96907750, 85154766, 95481128, 96907750, 96907750, 96907750, 96907750, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 111337930, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 4089983, 4089983, 2969806, 4089983, 4089983, 4681410, 4150265, 4089983, 4089983, 4089983, 4089983, 4150265, 4150265, 4150265, 4150265, 6686174, 3674560, 3535742, 2410231, 2169350]⟩,
⟨53888,120521742216,10634636145,0,0,0,0,[109557461, 109557461, 109557461, 109557461, 109557461, 122726252, 122726253, 134582654, 122726253, 122726253, 107841997, 95481128, 122726252, 122726252, 122726252, 122726252, 95481128, 95481128, 95481128, 95481128, 67595805, 111121075, 111121075, 160997266, 175429710],[3597623, 3597623, 3597623, 3597623, 3597623, 3191058, 3191058, 2892124, 3191058, 3191058, 3657244, 4150265, 3191058, 3191058, 3191058, 3191058, 4150265, 4150265, 4150265, 4150265, 5949430, 3543279, 3543279, 2386848, 2169350]⟩,
⟨49888,120381182456,8617105491,0,0,0,0,[126113253, 126113253, 126113253, 126113253, 126113253, 118698348, 118698349, 134582654, 118698349, 118698349, 116241853, 95481128, 132285448, 132285448, 132285448, 132285448, 95481128, 95481128, 95481128, 95481128, 70277239, 110229478, 110229478, 161517354, 175429710],[3096266, 3096266, 3096266, 3096266, 3096266, 3303787, 3303787, 2892124, 3303787, 3303787, 3372538, 4150265, 2942549, 2942549, 2942549, 2942549, 4150265, 4150265, 4150265, 4150265, 5710809, 3574267, 3574267, 2378191, 2169350]⟩,
⟨53272,120560656003,11756551803,0,0,0,0,[111488763, 111488763, 111488763, 111488763, 111488763, 123841372, 123841372, 134582654, 123841373, 123841373, 108821875, 95481128, 123841372, 123841372, 123841372, 123841372, 95481128, 95481128, 95481128, 95481128, 67908605, 111367913, 111337930, 161057936, 175429710],[3530500, 3530500, 3530500, 3530500, 3530500, 3159849, 3159849, 2892124, 3159849, 3159849, 3623188, 4150265, 3159849, 3159849, 3159849, 3159849, 4150265, 4150265, 4150265, 4150265, 5921049, 3534700, 3535742, 2385838, 2169350]⟩,
⟨58946,120650115454,14189315384,0,0,0,0,[115928660, 115928660, 115928660, 115928660, 115928660, 126404937, 126404937, 136554239, 126404937, 126404937, 111074531, 96452737, 126404937, 126404937, 126404937, 126404937, 96452737, 96452737, 96452737, 96452737, 68627707, 111935371, 111656452, 161197413, 175729829],[3381303, 3381303, 3381303, 3381303, 3381303, 3088102, 3088102, 2848847, 3088102, 3088102, 3544897, 4109210, 3088102, 3088102, 3088102, 3088102, 4109210, 4109210, 4109210, 4109210, 5855806, 3514978, 3524672, 2383517, 2165727]⟩,
⟨51784,120381182456,9025809484,0,0,0,0,[100106606, 100106606, 100106606, 100106606, 100106606, 117269396, 117269396, 140605986, 117269396, 117269396, 103046950, 95481128, 117269396, 117269396, 117269396, 117269396, 95481128, 95481128, 95481128, 95481128, 66065112, 110229478, 110229478, 160700375, 176346595],[3954816, 3954816, 3954816, 3954816, 3954816, 3343780, 3343780, 2759908, 3343780, 3343780, 3830571, 4150265, 3343780, 3343780, 3343780, 3343780, 4150265, 4150265, 4150265, 4150265, 6088308, 3574267, 3574267, 2391790, 2158281]⟩,
⟨46746,120381182456,6578459610,0,0,0,0,[132293795, 132293795, 132293795, 132293795, 132293795, 118698348, 118698348, 134582654, 118698348, 118698348, 119377653, 95481128, 135854049, 135854049, 135854049, 135854049, 95481128, 95481128, 95481128, 95481128, 71278261, 110229478, 110229478, 161711511, 175429710],[2942366, 2942366, 2942366, 2942366, 2942366, 3303787, 3303787, 2892124, 3303787, 3303787, 3284776, 4150265, 2864216, 2864216, 2864216, 2864216, 4150265, 4150265, 4150265, 4150265, 5631157, 3574267, 3574267, 2374959, 2169350]⟩,
⟨49416,120381182456,8463258446,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 118698348, 118698348, 134582654, 118698348, 118698348, 106343425, 95481128, 121020849, 121020849, 121020849, 121020849, 95481128, 95481128, 95481128, 95481128, 67117425, 110229478, 110229478, 160904480, 175429710],[3700277, 3700277, 3700277, 3700277, 3700277, 3303787, 3303787, 2892124, 3303787, 3303787, 3709327, 4150265, 3238787, 3238787, 3238787, 3238787, 4150265, 4150265, 4150265, 4150265, 5992833, 3574267, 3574267, 2388393, 2169350]⟩,
⟨48940,120754014032,9084811679,0,0,0,0,[106131088, 106131088, 106131088, 106131088, 106131088, 120747889, 120747889, 134582654, 120747889, 120747889, 106103570, 95481128, 120747889, 120747889, 120747889, 120747889, 95481128, 95481128, 95481128, 95481128, 67040858, 112594420, 111337930, 160889629, 175429710],[3716707, 3716707, 3716707, 3716707, 3716707, 3246427, 3246427, 2892124, 3246427, 3246427, 3717664, 4150265, 3246427, 3246427, 3246427, 3246427, 4150265, 4150265, 4150265, 4150265, 5999780, 3492073, 3535742, 2388640, 2169350]⟩,
⟨54848,120546036776,11161020684,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 134582654, 123422442, 123422442, 110696776, 95481128, 125975045, 125975045, 125975045, 125975045, 95481128, 95481128, 95481128, 95481128, 68507118, 111275180, 111275180, 161174023, 175429710],[3402140, 3402140, 3402140, 3402140, 3402140, 3171574, 3171574, 2892124, 3171574, 3171574, 3558026, 4150265, 3100134, 3100134, 3100134, 3100134, 4150265, 4150265, 4150265, 4150265, 5866747, 3537923, 3537923, 2383906, 2169350]⟩,
⟨50132,120381182456,8582469443,0,0,0,0,[96836056, 96836056, 96836056, 96836056, 96836056, 115381004, 115381004, 140047366, 115381004, 115381004, 101387582, 95481128, 115381004, 115381004, 115381004, 115381004, 95481128, 95481128, 95481128, 95481128, 65535402, 110229478, 110229478, 160597633, 176261561],[4093013, 4093013, 4093013, 4093013, 4093013, 3396630, 3396630, 2772170, 3396630, 3396630, 3900688, 4150265, 3396630, 3396630, 3396630, 3396630, 4150265, 4150265, 4150265, 4150265, 6136663, 3574267, 3574267, 2393501, 2159307]⟩,
⟨72374,131066816822,25987547499,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 139880317, 139880317, 189153474, 139880317, 139880317, 122915615, 122521760, 139880317, 139880317, 139880317, 139880317, 122521760, 122521760, 122521760, 122521760, 72407663, 116808223, 120202665, 161930568, 177364765],[2789300, 2789300, 2789300, 2789300, 2789300, 2775837, 2775837, 2003665, 2775837, 2775837, 3185758, 3196781, 2775837, 2775837, 2775837, 2775837, 3196781, 3196781, 3196781, 3196781, 5541289, 3356687, 3261686, 2371313, 2145988]⟩]
private theorem success : checkAll pk1_26_10_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_10_8_0 lg mn ≤ 118503252538544396 := by decide +kernel
theorem cert : Cert pk1_26_10_8_0 ![5000000000000,1490000000000,0,0] 118503252538544396 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_10_8_0 118503252538544396 ≤ 121045071592741106 := by decide +kernel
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
  | none => ![1448377216267,130123312981,26169296949,382135348]
  | some i => match i.val with
    | 1 => ![440467429084,121600944593,18738339375,406356056]
    | 3 => ![415725206353,121600944593,18738339375,432056320]
    | 4 => ![415725206353,121600944593,18738339375,432056320]
    | 5 => ![1106728593227,119728506154,18708332412,523062844]
    | 7 => ![1293550717127,119728506154,18708332412,523062844]
    | 9 => ![1126814003427,119767419941,18708332412,523062844]
    | 10 => ![1172988927987,119856879392,18708332412,523062844]
    | 12 => ![1010305903096,119728506154,20123617703,558956380]
    | 13 => ![1375533091287,119728506154,18708332412,523062844]
    | 15 => ![1108680191927,119728506154,18708332412,523062844]
    | 16 => ![1090948287267,119728506154,18708332412,523062844]
    | 17 => ![1197915428567,119752800714,18708332412,523062844]
    | 18 => ![1010305903096,119728506154,24654562263,558956380]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121600164590,18737263663,135946600,2862185,100334165,3945200,[67220893, 67220893, 67220893, 67220893, 67220893, 100095183, 100095183, 135353936, 100095183, 100095183, 126398273, 95676211, 143843649, 143843649, 143843649, 143843649, 95676211, 95676211, 95676211, 95676211, 67388104, 123213798, 119726616, 154422962, 169722927],[5983445, 5983445, 5983445, 5983445, 5983445, 3955298, 3955298, 2875194, 3955298, 3955298, 3088289, 4142022, 2688839, 2688839, 2688839, 2688839, 4142022, 4142022, 4142022, 4142022, 5968274, 3177413, 3275009, 2496284, 2241602]⟩,
⟨66736,121600164590,18737263663,128310011,3034785,94698049,4183354,[64841801, 64841802, 64841801, 64841801, 64841801, 98721512, 98721512, 133496387, 98721512, 98721512, 125191202, 94762528, 142469978, 142469978, 142469978, 142469978, 94762528, 94762528, 94762528, 94762528, 67002779, 123213798, 119726616, 154348225, 169722927],[6207840, 6207840, 6207840, 6207840, 6207840, 4013343, 4013343, 2915968, 4013343, 4013343, 3122071, 4180630, 2718992, 2718992, 2718992, 2718992, 4180630, 4180630, 4180630, 4180630, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨66736,121600164590,18737263663,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 133496387, 98721512, 98721512, 125191202, 94762528, 142469978, 142469978, 142469978, 142469978, 94762528, 94762528, 94762528, 94762528, 67002779, 123213798, 119726616, 154348225, 169722927],[6207840, 6207840, 6207840, 6207840, 6207840, 4013343, 4013343, 2915968, 4013343, 4013343, 3122071, 4180630, 2718992, 2718992, 2718992, 2718992, 4180630, 4180630, 4180630, 4180630, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨53888,119727726151,10810776181,0,0,0,0,[106416165, 106416165, 106416165, 106416165, 106416165, 122726252, 122726253, 136554239, 122726253, 122726253, 146284644, 107168382, 166474718, 166474718, 166474718, 166474718, 107168383, 107168383, 107168383, 107168383, 73736308, 123213798, 119726616, 155654252, 169722927],[3706799, 3706799, 3706799, 3706799, 3706799, 3191058, 3191058, 2848847, 3191058, 3191058, 2635258, 3680656, 2295671, 2295671, 2295671, 2295671, 3680656, 3680656, 3680656, 3680656, 5435567, 3177413, 3275009, 2475788, 2241602]⟩,
⟨49888,119727726151,8758675583,0,0,0,0,[124379841, 124379841, 124379841, 124379841, 124379841, 122726253, 122726253, 136554239, 122726253, 122726253, 155398813, 107168383, 176846817, 176846817, 176846817, 176846817, 107168382, 107168383, 107168383, 107168383, 76645768, 123213798, 119726616, 156218567, 169722927],[3144779, 3144779, 3144779, 3144779, 3144779, 3191058, 3191058, 2848847, 3191058, 3191058, 2480040, 3680656, 2152241, 2152241, 2152241, 2152241, 3680656, 3680656, 3680656, 3680656, 5223703, 3177413, 3275009, 2466394, 2241602]⟩,
⟨53272,119766639938,11923940638,0,0,0,0,[108347467, 108347467, 108347467, 108347467, 108347467, 123841372, 123841373, 136554239, 123841373, 123841373, 147264522, 107168382, 167589838, 167589838, 167589838, 167589838, 107168383, 107168383, 107168383, 107168383, 74049108, 123213798, 119726616, 155714922, 169722927],[3639677, 3639677, 3639677, 3639677, 3639677, 3159849, 3159849, 2848847, 3159849, 3159849, 2615443, 3680656, 2277109, 2277109, 2277109, 2277109, 3680656, 3680656, 3680656, 3680656, 5410677, 3177413, 3275009, 2474778, 2241602]⟩,
⟨58946,119856099389,14365038003,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 126404937, 126404937, 136554239, 126404937, 126404937, 149517178, 107168382, 170153403, 170153403, 170153403, 170153403, 107168382, 107168382, 107168382, 107168382, 74768209, 123213798, 119726616, 155854398, 169722927],[3485367, 3485367, 3485367, 3485367, 3485367, 3088102, 3088102, 2848847, 3088102, 3088102, 2577945, 3680656, 2234436, 2234436, 2234436, 2234436, 3680656, 3680656, 3680656, 3680656, 5353526, 3177413, 3275009, 2472456, 2241602]⟩,
⟨51784,119727726151,9171609506,0,0,0,0,[97144739, 97144739, 97144739, 97144739, 97144739, 117372997, 117372997, 146887212, 117372997, 117372997, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168382, 107168382, 107168382, 72234675, 123213799, 121395976, 155362997, 170562803],[4079969, 4079969, 4079969, 4079969, 4079969, 3340880, 3340880, 2622031, 3340880, 3340880, 2738514, 3680656, 2384781, 2384781, 2384781, 2384781, 3680656, 3680656, 3680656, 3680656, 5555054, 3177413, 3228289, 2480636, 2228107]⟩,
⟨46746,119727726151,6719338410,0,0,0,0,[132262741, 132262741, 132262741, 132262741, 132262741, 122726253, 122726253, 136554239, 122726253, 122726253, 155398813, 107168383, 181398347, 181398347, 181398347, 181398347, 107168382, 107168383, 107168383, 107168383, 77922510, 123213798, 119726616, 156466203, 169722927],[2943048, 2943048, 2943048, 2943048, 2943048, 3191058, 3191058, 2848847, 3191058, 3191058, 2480040, 3680656, 2097291, 2097291, 2097291, 2097291, 3680656, 3680656, 3680656, 3680656, 5135423, 3177413, 3275009, 2462272, 2241602]⟩,
⟨49416,119727726151,8604012346,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 122726253, 122726253, 136554239, 122726253, 122726253, 146379860, 107168383, 166583076, 166583076, 166583076, 166583076, 107168382, 107168383, 107168383, 107168383, 73766703, 123213798, 119726616, 155660147, 169722927],[3700277, 3700277, 3700277, 3700277, 3700277, 3191058, 3191058, 2848847, 3191058, 3191058, 2633168, 3680656, 2293867, 2293867, 2293867, 2293867, 3680656, 3680656, 3680656, 3680656, 5433148, 3177413, 3275009, 2475690, 2241602]⟩,
⟨48940,119727726151,9298290865,0,0,0,0,[104898824, 104898824, 104898824, 104898824, 104898824, 121850151, 121850151, 136554239, 121850151, 121850151, 145514796, 107168382, 165598617, 165598617, 165598617, 165598617, 107168383, 107168383, 107168383, 107168383, 73490554, 123213798, 119726616, 155606586, 169722927],[3759535, 3759535, 3759535, 3759535, 3759535, 3215578, 3215578, 2848847, 3215578, 3215578, 2652156, 3680656, 2310255, 2310255, 2310255, 2310255, 3680656, 3680656, 3680656, 3680656, 5455122, 3177413, 3275009, 2476581, 2241602]⟩,
⟨54848,119752020711,11337910177,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 136554239, 123422442, 123422442, 150733211, 107168382, 171537273, 171537273, 171537273, 170456466, 107168383, 107168383, 107168383, 107168383, 75156396, 123213798, 119726616, 155929691, 169722927],[3402140, 3402140, 3402140, 3402140, 3402140, 3171574, 3171574, 2848847, 3171574, 3171574, 2557703, 3680656, 2216343, 2216343, 2216343, 2229391, 3680656, 3680656, 3680656, 3680656, 5326685, 3177413, 3275009, 2471203, 2241602]⟩,
⟨50132,119727726151,8724993758,0,0,0,0,[97144739, 97144739, 97144739, 97144739, 97144739, 117372997, 117372997, 158717900, 117372997, 117372997, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168383, 107168383, 107168383, 72234675, 123213798, 126739071, 155362997, 170562803],[4079969, 4079969, 4079969, 4079969, 4079969, 3340880, 3340880, 2424791, 3340880, 3340880, 2738514, 3680656, 2384781, 2384781, 2384781, 2384781, 3680656, 3680656, 3680656, 3680656, 5555054, 3177413, 3078751, 2480636, 2228107]⟩,
⟨72374,130122532978,26168138512,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 141694079, 141694079, 190771607, 141694079, 141694079, 162952050, 123345315, 170456466, 185442545, 185442545, 185442545, 123345315, 123345315, 123345315, 123345315, 79056941, 132228094, 128485789, 156686236, 171657981],[2789300, 2789300, 2789300, 2789300, 2789300, 2736024, 2736024, 1984129, 2736024, 2736024, 2354309, 3173732, 2229391, 2048466, 2048466, 2048466, 3173732, 3173732, 3173732, 3173732, 5056984, 2943808, 3029865, 2458609, 2214886]⟩]
private theorem success : checkAll pk1_26_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_18_0_0 lg mn ≤ 120638774705921116 := by decide +kernel
theorem cert : Cert pk1_26_18_0_0 ![5000000000000,1490000000000,0,0] 120638774705921116 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_18_0_0 120638774705921116 ≤ 123180593760117826 := by decide +kernel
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
  | none => ![1448377232244,130123312981,26169296949,382135348]
  | some i => match i.val with
    | 1 => ![440467445061,121600944593,18738339375,406356056]
    | 3 => ![415725217395,121600944593,18738339375,432056320]
    | 4 => ![415725217395,121600944593,18738339375,432056320]
    | 5 => ![1106728609204,119728506154,18708332437,523062844]
    | 7 => ![1293550733104,119728506154,18708332437,523062844]
    | 9 => ![1126814019404,119767419941,18708332437,523062844]
    | 10 => ![1172988943964,119856879392,18708332437,523062844]
    | 12 => ![1010305914138,119728506154,20123601569,558956380]
    | 13 => ![1375533107264,119728506154,18708332437,523062844]
    | 15 => ![1108680207904,119728506154,18708332437,523062844]
    | 16 => ![1090948303244,119728506154,18708332437,523062844]
    | 17 => ![1197915444544,119752800714,18708332437,523062844]
    | 18 => ![1010305914138,119728506154,21744405169,558956380]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121600164590,18737263663,135946600,2862185,100334165,3945200,[67220893, 67220893, 67220893, 67220893, 67220893, 100095183, 100095183, 135353936, 100095183, 100095183, 126398273, 95676211, 143843649, 143843649, 143843649, 143843649, 95676211, 95676211, 95676211, 95676211, 67388104, 123213798, 119726616, 148117535, 162860960],[5983445, 5983445, 5983445, 5983445, 5983445, 3955298, 3955298, 2875194, 3955298, 3955298, 3088289, 4142022, 2688839, 2688839, 2688839, 2688839, 4142022, 4142022, 4142022, 4142022, 5968274, 3177413, 3275009, 2601243, 2355825]⟩,
⟨66736,121600164590,18737263663,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 133496387, 98721512, 98721512, 125191202, 94762528, 142469978, 142469978, 142469978, 142469978, 94762528, 94762528, 94762528, 94762528, 67002779, 123213798, 119726616, 148042798, 162860960],[6207840, 6207840, 6207840, 6207840, 6207840, 4013343, 4013343, 2915968, 4013343, 4013343, 3122071, 4180630, 2718992, 2718992, 2718992, 2718992, 4180630, 4180630, 4180630, 4180630, 6003234, 3177413, 3275009, 2602487, 2355825]⟩,
⟨66736,121600164590,18737263663,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 133496387, 98721512, 98721512, 125191202, 94762528, 142469978, 142469978, 142469978, 142469978, 94762528, 94762528, 94762528, 94762528, 67002779, 123213798, 119726616, 148042798, 162860960],[6207840, 6207840, 6207840, 6207840, 6207840, 4013343, 4013343, 2915968, 4013343, 4013343, 3122071, 4180630, 2718992, 2718992, 2718992, 2718992, 4180630, 4180630, 4180630, 4180630, 6003234, 3177413, 3275009, 2602487, 2355825]⟩,
⟨53888,119727726151,10810776181,0,0,0,0,[106416165, 106416165, 106416165, 106416165, 106416165, 122726252, 122726253, 136554239, 122726253, 122726253, 146284644, 107168382, 166474718, 166474718, 166474718, 166474718, 107168382, 107168383, 107168383, 107168383, 73736308, 123213798, 119726616, 149348825, 162860960],[3706799, 3706799, 3706799, 3706799, 3706799, 3191058, 3191058, 2848847, 3191058, 3191058, 2635258, 3680656, 2295671, 2295671, 2295671, 2295671, 3680656, 3680656, 3680656, 3680656, 5435567, 3177413, 3275009, 2580747, 2355825]⟩,
⟨49888,119727726151,8758675583,0,0,0,0,[124379841, 124379841, 124379841, 124379841, 124379841, 122726253, 122726253, 136554239, 122726253, 122726253, 155398813, 107168382, 176846817, 176846817, 176846817, 176846817, 107168382, 107168383, 107168383, 107168383, 76645768, 123213799, 119726616, 149913140, 162860960],[3144779, 3144779, 3144779, 3144779, 3144779, 3191058, 3191058, 2848847, 3191058, 3191058, 2480040, 3680656, 2152241, 2152241, 2152241, 2152241, 3680656, 3680656, 3680656, 3680656, 5223703, 3177413, 3275009, 2571354, 2355825]⟩,
⟨53272,119766639938,11923940638,0,0,0,0,[108347467, 108347467, 108347467, 108347467, 108347467, 123841372, 123841373, 136554239, 123841373, 123841373, 147264522, 107168382, 167589838, 167589838, 167589838, 167589838, 107168382, 107168382, 107168382, 107168382, 74049108, 123213798, 119726616, 149409495, 162860960],[3639677, 3639677, 3639677, 3639677, 3639677, 3159849, 3159849, 2848847, 3159849, 3159849, 2615443, 3680656, 2277109, 2277109, 2277109, 2277109, 3680656, 3680656, 3680656, 3680656, 5410677, 3177413, 3275009, 2579737, 2355825]⟩,
⟨58946,119856099389,14365038003,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 126404937, 126404937, 136554239, 126404937, 126404937, 149517178, 107168382, 170153403, 170153403, 170153403, 170153403, 107168382, 107168382, 107168382, 107168382, 74768209, 123213798, 119726616, 149548971, 162860960],[3485367, 3485367, 3485367, 3485367, 3485367, 3088102, 3088102, 2848847, 3088102, 3088102, 2577945, 3680656, 2234436, 2234436, 2234436, 2234436, 3680656, 3680656, 3680656, 3680656, 5353526, 3177413, 3275009, 2577416, 2355825]⟩,
⟨51784,119727726151,9171609506,0,0,0,0,[97144739, 97144739, 97144739, 97144739, 97144739, 117372997, 117372997, 146887212, 117372997, 117372997, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168383, 107168383, 107168383, 72234675, 123213799, 121395976, 149057570, 163700836],[4079969, 4079969, 4079969, 4079969, 4079969, 3340880, 3340880, 2622031, 3340880, 3340880, 2738514, 3680656, 2384781, 2384781, 2384781, 2384781, 3680656, 3680656, 3680656, 3680656, 5555054, 3177413, 3228289, 2585596, 2341845]⟩,
⟨46746,119727726151,6719338410,0,0,0,0,[132262741, 132262741, 132262741, 132262741, 132262741, 122726252, 122726252, 136554239, 122726252, 122726252, 159398333, 107168382, 181398347, 181398347, 170456466, 170456466, 107168382, 107168383, 107168382, 107168382, 77922510, 123213798, 119726616, 150160776, 162860960],[2943048, 2943048, 2943048, 2943048, 2943048, 3191058, 3191058, 2848847, 3191058, 3191058, 2413464, 3680656, 2097291, 2097291, 2229391, 2229391, 3680656, 3680656, 3680656, 3680656, 5135423, 3177413, 3275009, 2567232, 2355825]⟩,
⟨49416,119727726151,8604012346,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 122726253, 122726253, 136554239, 122726253, 122726253, 146379860, 107168382, 166583076, 166583076, 166583076, 166583076, 107168382, 107168383, 107168383, 107168383, 73766703, 123213798, 119726616, 149354720, 162860960],[3700277, 3700277, 3700277, 3700277, 3700277, 3191058, 3191058, 2848847, 3191058, 3191058, 2633168, 3680656, 2293867, 2293867, 2293867, 2293867, 3680656, 3680656, 3680656, 3680656, 5433148, 3177413, 3275009, 2580649, 2355825]⟩,
⟨48940,119727726151,9298290865,0,0,0,0,[104898824, 104898824, 104898824, 104898824, 104898824, 121850151, 121850151, 136554239, 121850151, 121850151, 145514796, 107168382, 165598617, 165598617, 165598617, 165598617, 107168382, 107168382, 107168382, 107168382, 73490554, 123213798, 119726616, 149301159, 162860960],[3759535, 3759535, 3759535, 3759535, 3759535, 3215578, 3215578, 2848847, 3215578, 3215578, 2652156, 3680656, 2310255, 2310255, 2310255, 2310255, 3680656, 3680656, 3680656, 3680656, 5455122, 3177413, 3275009, 2581541, 2355825]⟩,
⟨54848,119752020711,11337910177,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 136554239, 123422442, 123422442, 150733211, 107168382, 171537273, 171537273, 171537273, 171537273, 107168382, 107168382, 107168382, 107168382, 75156396, 123213798, 119726616, 149624264, 162860960],[3402140, 3402140, 3402140, 3402140, 3402140, 3171574, 3171574, 2848847, 3171574, 3171574, 2557703, 3680656, 2216343, 2216343, 2216343, 2216343, 3680656, 3680656, 3680656, 3680656, 5326685, 3177413, 3275009, 2576162, 2355825]⟩,
⟨50132,119727726151,8724993758,0,0,0,0,[97144739, 97144739, 97144739, 97144739, 97144739, 117372997, 117372997, 158717900, 117372997, 117372997, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168382, 107168382, 107168382, 72234675, 123213798, 123307301, 149057570, 163700836],[4079969, 4079969, 4079969, 4079969, 4079969, 3340880, 3340880, 2424791, 3340880, 3340880, 2738514, 3680656, 2384781, 2384781, 2384781, 2384781, 3680656, 3680656, 3680656, 3680656, 5555054, 3177413, 3174796, 2585596, 2341845]⟩,
⟨72374,130122532978,26168138512,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 141694079, 141694079, 190771607, 141694079, 141694079, 162952050, 123345315, 185442545, 170456466, 185442545, 185442545, 123345315, 123345315, 123345315, 123345315, 79056941, 132228094, 128485789, 150380809, 164796014],[2789300, 2789300, 2789300, 2789300, 2789300, 2736024, 2736024, 1984129, 2736024, 2736024, 2354309, 3173732, 2048466, 2229391, 2048466, 2048466, 3173732, 3173732, 3173732, 3173732, 5056984, 2943808, 3029865, 2563569, 2323615]⟩]
private theorem success : checkAll pk1_26_18_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_18_16_0 lg mn ≤ 118632545911169296 := by decide +kernel
theorem cert : Cert pk1_26_18_16_0 ![5000000000000,1490000000000,0,0] 118632545911169296 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_18_16_0 118632545911169296 ≤ 121174364965366006 := by decide +kernel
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
  | none => ![942322211839,119285267437,21542736465,461680859]
  | some i => match i.val with
    | 1 => ![440467445062,124239956609,18142761623,406356056]
    | 3 => ![415725217396,124239956609,18142761623,431393508]
    | 4 => ![415725217396,124239956609,18142761623,431393508]
    | 5 => ![757044017985,118341563905,18112754686,581668377]
    | 7 => ![990685640265,118341563905,18112754686,556864619]
    | 9 => ![742028791685,118392064168,18112754686,594489933]
    | 10 => ![828644019485,118462582740,18112754686,556864619]
    | 12 => ![663453411839,118341563905,18589701641,667799455]
    | 13 => ![1054245849665,118341563905,18112754686,556864619]
    | 15 => ![853301699345,118341563905,18112754686,556864619]
    | 16 => ![663453355985,118341563905,18112754686,667799455]
    | 17 => ![835221519565,118358504063,18112754686,556864619]
    | 18 => ![663453411839,118341563905,21010594937,667799455]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124239176606,18141685911,135946600,2862185,100334165,3945200,[61152837, 61152837, 61152837, 61152837, 61152837, 106664081, 106664081, 132206956, 106664081, 106664081, 133379109, 100960302, 151787973, 151787973, 151787973, 151787973, 100960302, 100960302, 100960302, 100960302, 67388104, 123213798, 119726616, 148117535, 162860960],[6594058, 6594058, 6594058, 6594058, 6594058, 3698183, 3698183, 2944272, 3698183, 3698183, 2918543, 3918743, 2540146, 2540146, 2540146, 2540146, 3918743, 3918743, 3918743, 3918743, 5968274, 3177413, 3275009, 2601243, 2355825]⟩,
⟨66736,124239176606,18141685911,128310011,3034785,94698049,4183354,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 132172037, 100046618, 150414303, 150414303, 150414303, 150414303, 100046618, 100046618, 100046618, 100046618, 67002779, 123213798, 119726616, 148042798, 162860960],[6949780, 6949780, 6949780, 6949780, 6949780, 3745925, 3745925, 2944272, 3745925, 3745925, 2945039, 3957351, 2563012, 2563012, 2563012, 2563012, 3957351, 3957351, 3957351, 3957351, 6003234, 3177413, 3275009, 2602487, 2355825]⟩,
⟨66736,124239176606,18141685911,128310011,3034785,94698049,4183354,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 132172037, 100046618, 150414303, 150414303, 150414303, 150414303, 100046618, 100046618, 100046618, 100046618, 67002779, 123213798, 119726616, 148042798, 162860960],[6949780, 6949780, 6949780, 6949780, 6949780, 3745925, 3745925, 2944272, 3745925, 3745925, 2945039, 3957351, 2563012, 2563012, 2563012, 2563012, 3957351, 3957351, 3957351, 3957351, 6003234, 3177413, 3275009, 2602487, 2355825]⟩,
⟨53888,118340783902,11118447612,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 118912827, 118912828, 132206956, 118912828, 118912828, 146146477, 107168382, 166317482, 166317482, 166317482, 166317482, 107168382, 107168382, 107168382, 107168382, 71463753, 123213799, 119726616, 148908043, 162860960],[4245750, 4245750, 4245750, 4245750, 4245750, 3297785, 3297785, 2944272, 3297785, 3297785, 2638291, 3680656, 2298288, 2298288, 2298288, 2298288, 3680656, 3680656, 3680656, 3680656, 5616397, 3177413, 3275009, 2588085, 2355825]⟩,
⟨49888,118340783902,9059154038,0,0,0,0,[122306794, 122306794, 122306794, 122306794, 122306794, 118912828, 118912828, 132206956, 118912828, 118912828, 157544737, 107168382, 170456466, 179288920, 179288920, 179288920, 107168382, 107168382, 107168382, 107168382, 75102349, 123213798, 119726616, 149613781, 162860960],[3202798, 3202798, 3202798, 3202798, 3202798, 3297785, 3297785, 2944272, 3297785, 3297785, 2444319, 3680656, 2229391, 2122758, 2122758, 2122758, 3680656, 3680656, 3680656, 3680656, 5330422, 3177413, 3275009, 2576337, 2355825]⟩,
⟨53272,118391284165,12213883387,0,0,0,0,[91608441, 91608441, 91608441, 91608441, 91608441, 120359971, 120359971, 132206956, 120359971, 120359971, 145413960, 107168382, 165483864, 165483864, 165483864, 165483864, 107168382, 107168382, 107168382, 107168382, 71229916, 123213799, 119726616, 148862688, 162860960],[4339338, 4339338, 4339338, 4339338, 4339338, 3257283, 3257283, 2944272, 3257283, 3257283, 2654370, 3680656, 2312165, 2312165, 2312165, 2312165, 3680656, 3680656, 3680656, 3680656, 5635003, 3177413, 3275009, 2588840, 2355825]⟩,
⟨58946,118461802737,14673607904,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 122380763, 122380764, 132206956, 122380764, 122380764, 149639500, 107168382, 170292609, 170292609, 170292609, 170292609, 107168382, 107168382, 107168382, 107168382, 72578809, 123213799, 119726616, 149124318, 162860960],[3862064, 3862064, 3862064, 3862064, 3862064, 3200727, 3200727, 2944272, 3200727, 3200727, 2575909, 3680656, 2232119, 2232119, 2232119, 2232119, 3680656, 3680656, 3680656, 3680656, 5527671, 3177413, 3275009, 2584485, 2355825]⟩,
⟨51784,118340783902,9481065867,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 135690864, 115997570, 115997570, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168383, 107168383, 107168383, 70006226, 123213798, 120289464, 148625343, 163343103],[4874444, 4874444, 4874444, 4874444, 4874444, 3379374, 3379374, 2867798, 3379374, 3379374, 2738514, 3680656, 2384781, 2384781, 2384781, 2384781, 3680656, 3680656, 3680656, 3680656, 5732374, 3177413, 3259257, 2592790, 2347800]⟩,
⟨46746,118340783902,7018349619,0,0,0,0,[130153744, 130153744, 130153744, 130153744, 130153744, 118912828, 118912828, 132206956, 118912828, 118912828, 160645542, 107168382, 182817695, 170456466, 182817695, 170456466, 107168382, 107168382, 107168382, 107168382, 76092199, 123213798, 119726616, 149805771, 162860960],[2989342, 2989342, 2989342, 2989342, 2989342, 3297785, 3297785, 2944272, 3297785, 3297785, 2392703, 3680656, 2080156, 2229391, 2080156, 2229391, 3680656, 3680656, 3680656, 3680656, 5261979, 3177413, 3275009, 2573141, 2355825]⟩,
⟨49416,118340783902,8902758459,0,0,0,0,[105345816, 105345816, 105345816, 105345816, 105345816, 118912828, 118912828, 132206956, 118912828, 118912828, 150842429, 107168382, 171661565, 171661565, 171661565, 170456466, 107168382, 107168382, 107168382, 107168382, 72962812, 123213798, 119726616, 149198799, 162860960],[3744000, 3744000, 3744000, 3744000, 3744000, 3297785, 3297785, 2944272, 3297785, 3297785, 2555885, 3680656, 2214842, 2214842, 2214842, 2229391, 3680656, 3680656, 3680656, 3680656, 5497115, 3177413, 3275009, 2583245, 2355825]⟩,
⟨48940,118340783902,9586790132,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 132206956, 115997570, 115997570, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168382, 107168382, 107168382, 70006226, 123213798, 119726616, 148625343, 162860960],[4874444, 4874444, 4874444, 4874444, 4874444, 3379374, 3379374, 2944272, 3379374, 3379374, 2738514, 3680656, 2384781, 2384781, 2384781, 2384781, 3680656, 3680656, 3680656, 3680656, 5732374, 3177413, 3275009, 2592790, 2355825]⟩,
⟨54848,118357724060,11648529116,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 119398267, 119398268, 132206956, 119398268, 119398268, 149960393, 107168382, 170657791, 170657791, 170657791, 170657791, 107168382, 107168382, 107168382, 107168382, 72681245, 123213798, 119726616, 149144186, 162860960],[3827750, 3827750, 3827750, 3827750, 3827750, 3284199, 3284199, 2944272, 3284199, 3284199, 2570567, 3680656, 2226961, 2226961, 2226961, 2226961, 3680656, 3680656, 3680656, 3680656, 5519520, 3177413, 3275009, 2584154, 2355825]⟩,
⟨50132,118340783902,9027497528,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 153361619, 115997570, 115997570, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168383, 107168383, 107168383, 70006226, 123213798, 123144291, 148625343, 163343103],[4874444, 4874444, 4874444, 4874444, 4874444, 3379374, 3379374, 2513951, 3379374, 3379374, 2738514, 3680656, 2384781, 2384781, 2384781, 2384781, 3680656, 3680656, 3680656, 3680656, 5732374, 3177413, 3179358, 2592790, 2347800]⟩,
⟨63174,119284487434,21541628628,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 131479951, 131479951, 157031717, 131479951, 131479951, 155185308, 117466338, 176603844, 176603844, 170456466, 176603844, 117466338, 117466338, 117466338, 117466338, 74349163, 124152366, 123737220, 149467694, 164040275],[3369903, 3369903, 3369903, 3369903, 3369903, 2960231, 2960231, 2452859, 2960231, 2960231, 2483594, 3338268, 2155175, 2155175, 2229391, 2155175, 3338268, 3338268, 3338268, 3338268, 5386801, 3151145, 3162764, 2578769, 2336195]⟩]
private theorem success : checkAll pk1_26_18_18_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_18_18_0 lg mn ≤ 110706720215687256 := by decide +kernel
theorem cert : Cert pk1_26_18_18_0 ![5000000000000,1490000000000,0,0] 110706720215687256 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_18_18_0 110706720215687256 ≤ 113140699399821866 := by decide +kernel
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
  | none => ![942322200798,119285267437,21542736465,461680859]
  | some i => match i.val with
    | 1 => ![440467429086,124239956609,18142761623,406356056]
    | 3 => ![415725206355,124239956609,18142761623,431393508]
    | 4 => ![415725206355,124239956609,18142761623,431393508]
    | 5 => ![757044002009,118341563905,18112754661,581668377]
    | 7 => ![990685624289,118341563905,18112754661,556864619]
    | 9 => ![742028775709,118392064168,18112754661,594489933]
    | 10 => ![828644003509,118462582740,18112754661,556864619]
    | 12 => ![663453400798,118341563905,18589717775,667799455]
    | 13 => ![1054245833689,118341563905,18112754661,556864619]
    | 15 => ![853301683369,118341563905,18112754661,556864619]
    | 16 => ![663453340009,118341563905,18112754661,667799455]
    | 17 => ![835221503589,118358504063,18112754661,556864619]
    | 18 => ![663453400798,118341563905,21010611071,667799455]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124239176606,18141685911,135946600,2862185,100334165,3945200,[61152837, 61152837, 61152837, 61152837, 61152837, 106664081, 106664081, 132206956, 106664081, 106664081, 133379109, 100960302, 151787973, 151787973, 151787973, 151787973, 100960302, 100960302, 100960302, 100960302, 67388104, 123213798, 119726616, 154422962, 169722927],[6594058, 6594058, 6594058, 6594058, 6594058, 3698183, 3698183, 2944272, 3698183, 3698183, 2918543, 3918743, 2540146, 2540146, 2540146, 2540146, 3918743, 3918743, 3918743, 3918743, 5968274, 3177413, 3275009, 2496284, 2241602]⟩,
⟨66736,124239176606,18141685911,128310011,3034785,94698049,4183354,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 132172037, 100046618, 150414303, 150414303, 150414303, 150414303, 100046618, 100046618, 100046618, 100046618, 67002779, 123213798, 119726616, 154348225, 169722927],[6949780, 6949780, 6949780, 6949780, 6949780, 3745925, 3745925, 2944272, 3745925, 3745925, 2945039, 3957351, 2563012, 2563012, 2563012, 2563012, 3957351, 3957351, 3957351, 3957351, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨66736,124239176606,18141685911,128310011,3034785,94698049,4183354,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 132172037, 100046618, 150414303, 150414303, 150414303, 150414303, 100046618, 100046618, 100046618, 100046618, 67002778, 123213798, 119726616, 154348225, 169722927],[6949780, 6949780, 6949780, 6949780, 6949780, 3745925, 3745925, 2944272, 3745925, 3745925, 2945039, 3957351, 2563012, 2563012, 2563012, 2563012, 3957351, 3957351, 3957351, 3957351, 6003235, 3177413, 3275009, 2497528, 2241602]⟩,
⟨53888,118340783902,11118447612,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 118912827, 118912828, 132206956, 118912828, 118912828, 146146477, 107168382, 166317482, 166317482, 166317482, 166317482, 107168382, 107168382, 107168382, 107168382, 71463753, 123213798, 119726616, 155213470, 169722927],[4245750, 4245750, 4245750, 4245750, 4245750, 3297785, 3297785, 2944272, 3297785, 3297785, 2638291, 3680656, 2298288, 2298288, 2298288, 2298288, 3680656, 3680656, 3680656, 3680656, 5616397, 3177413, 3275009, 2483125, 2241602]⟩,
⟨49888,118340783902,9059154038,0,0,0,0,[122306794, 122306794, 122306794, 122306794, 122306794, 118912828, 118912828, 132206956, 118912828, 118912828, 157544737, 107168382, 179288920, 179288920, 179288920, 179288920, 107168382, 107168382, 107168382, 107168382, 75102349, 123213798, 119726616, 155919208, 169722927],[3202798, 3202798, 3202798, 3202798, 3202798, 3297785, 3297785, 2944272, 3297785, 3297785, 2444319, 3680656, 2122758, 2122758, 2122758, 2122758, 3680656, 3680656, 3680656, 3680656, 5330422, 3177413, 3275009, 2471377, 2241602]⟩,
⟨53272,118391284165,12213883387,0,0,0,0,[91608441, 91608441, 91608441, 91608441, 91608441, 120359971, 120359971, 132206956, 120359971, 120359971, 145413960, 107168382, 165483864, 165483864, 165483864, 165483864, 107168382, 107168382, 107168382, 107168382, 71229916, 123213798, 119726616, 155168115, 169722927],[4339338, 4339338, 4339338, 4339338, 4339338, 3257283, 3257283, 2944272, 3257283, 3257283, 2654370, 3680656, 2312165, 2312165, 2312165, 2312165, 3680656, 3680656, 3680656, 3680656, 5635003, 3177413, 3275009, 2483880, 2241602]⟩,
⟨58946,118461802737,14673607904,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 122380763, 122380764, 132206956, 122380763, 122380763, 149639500, 107168382, 170292609, 170292609, 170292609, 170292609, 107168382, 107168382, 107168382, 107168382, 72578809, 123213798, 119726616, 155429745, 169722927],[3862064, 3862064, 3862064, 3862064, 3862064, 3200727, 3200727, 2944272, 3200727, 3200727, 2575909, 3680656, 2232119, 2232119, 2232119, 2232119, 3680656, 3680656, 3680656, 3680656, 5527671, 3177413, 3275009, 2479525, 2241602]⟩,
⟨51784,118340783902,9481065867,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 135690864, 115997570, 115997570, 141580632, 107168383, 161121463, 161121463, 161121463, 161121463, 107168382, 107168382, 107168382, 107168382, 70006226, 123213799, 120289464, 154930770, 170205070],[4874444, 4874444, 4874444, 4874444, 4874444, 3379374, 3379374, 2867798, 3379374, 3379374, 2738514, 3680656, 2384781, 2384781, 2384781, 2384781, 3680656, 3680656, 3680656, 3680656, 5732374, 3177413, 3259257, 2487831, 2233576]⟩,
⟨46746,118340783902,7018349619,0,0,0,0,[130153744, 130153744, 130153744, 130153744, 130153744, 118912828, 118912828, 132206956, 118912828, 118912828, 160645542, 107168382, 170456466, 170456466, 182817695, 182817695, 107168382, 107168382, 107168382, 107168382, 76092199, 123213798, 119726616, 156111198, 169722927],[2989342, 2989342, 2989342, 2989342, 2989342, 3297785, 3297785, 2944272, 3297785, 3297785, 2392703, 3680656, 2229391, 2229391, 2080156, 2080156, 3680656, 3680656, 3680656, 3680656, 5261979, 3177413, 3275009, 2468181, 2241602]⟩,
⟨49416,118340783902,8902758459,0,0,0,0,[105345816, 105345816, 105345816, 105345816, 105345816, 118912828, 118912828, 132206956, 118912828, 118912828, 150842429, 107168382, 171661565, 171661565, 171661565, 171661565, 107168382, 107168382, 107168382, 107168382, 72962812, 123213798, 119726616, 155504226, 169722927],[3744000, 3744000, 3744000, 3744000, 3744000, 3297785, 3297785, 2944272, 3297785, 3297785, 2555885, 3680656, 2214842, 2214842, 2214842, 2214842, 3680656, 3680656, 3680656, 3680656, 5497115, 3177413, 3275009, 2478285, 2241602]⟩,
⟨48940,118340783902,9586790132,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 132206956, 115997570, 115997570, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168382, 107168382, 107168382, 70006226, 123213798, 119726616, 154930770, 169722927],[4874444, 4874444, 4874444, 4874444, 4874444, 3379374, 3379374, 2944272, 3379374, 3379374, 2738514, 3680656, 2384781, 2384781, 2384781, 2384781, 3680656, 3680656, 3680656, 3680656, 5732374, 3177413, 3275009, 2487831, 2241602]⟩,
⟨54848,118357724060,11648529116,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 119398267, 119398268, 132206956, 119398268, 119398268, 149960393, 107168382, 170657791, 170657791, 170657791, 170657791, 107168382, 107168382, 107168382, 107168382, 72681245, 123213798, 119726616, 155449613, 169722927],[3827750, 3827750, 3827750, 3827750, 3827750, 3284199, 3284199, 2944272, 3284199, 3284199, 2570567, 3680656, 2226961, 2226961, 2226961, 2226961, 3680656, 3680656, 3680656, 3680656, 5519520, 3177413, 3275009, 2479194, 2241602]⟩,
⟨50132,118340783902,9027497528,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 153361619, 115997570, 115997570, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168383, 107168382, 107168382, 70006226, 123213799, 123144291, 154930770, 170205070],[4874444, 4874444, 4874444, 4874444, 4874444, 3379374, 3379374, 2513951, 3379374, 3379374, 2738514, 3680656, 2384781, 2384781, 2384781, 2384781, 3680656, 3680656, 3680656, 3680656, 5732374, 3177413, 3179358, 2487831, 2233576]⟩,
⟨63174,119284487434,21541628628,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 131479951, 131479951, 157031717, 131479951, 131479951, 155185308, 117466338, 176603844, 176603844, 176603844, 176603844, 117466338, 117466338, 117466338, 117466338, 74349163, 124152366, 123737220, 155773121, 170902242],[3369903, 3369903, 3369903, 3369903, 3369903, 2960231, 2960231, 2452859, 2960231, 2960231, 2483594, 3338268, 2155175, 2155175, 2155175, 2155175, 3338268, 3338268, 3338268, 3338268, 5386801, 3151145, 3162764, 2473809, 2224009]⟩]
private theorem success : checkAll pk1_26_18_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_18_2_0 lg mn ≤ 112712949035106391 := by decide +kernel
theorem cert : Cert pk1_26_18_2_0 ![5000000000000,1490000000000,0,0] 112712949035106391 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_18_2_0 112712949035106391 ≤ 115146928219241001 := by decide +kernel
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
  | none => ![942322200798,109285068600,23469792501,461681204]
  | some i => match i.val with
    | 1 => ![440467429086,124239956609,18142761623,406356056]
    | 3 => ![415725206355,124239956609,18142761623,431393508]
    | 4 => ![415725206355,124239956609,18142761623,431393508]
    | 5 => ![757044002009,102685971767,18112754660,664487788]
    | 7 => ![990685624289,102620648865,18112754660,664487788]
    | 9 => ![742028775709,102736472030,18112754660,664487788]
    | 10 => ![828644003509,102806990602,18139372130,664487788]
    | 12 => ![663453400798,102620648865,18589717851,667799455]
    | 13 => ![1033982313209,102620648865,18112754660,664487788]
    | 15 => ![837230375669,102620648865,18112754660,664487788]
    | 16 => ![634772619029,103868335749,18112754660,699343842]
    | 17 => ![835221503589,102702911925,18112754660,664487788]
    | 18 => ![651983400798,102620648865,21136806267,679332663]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124239176606,18141685911,135946600,2862185,100334165,3945200,[61152837, 61152837, 61152837, 61152837, 61152837, 106664081, 106664081, 132206956, 106664081, 106664081, 93727848, 95481128, 106664081, 106664081, 106664081, 106664081, 95481128, 95481128, 95481128, 95481128, 60738826, 103705392, 101164830, 154422962, 169722927],[6594058, 6594058, 6594058, 6594058, 6594058, 3698183, 3698183, 2944272, 3698183, 3698183, 4232336, 4150265, 3698183, 3698183, 3698183, 3698183, 4150265, 4150265, 4150265, 4150265, 6641769, 3802749, 3910100, 2496284, 2241602]⟩,
⟨66736,124239176606,18141685911,128310011,3034785,94698049,4183354,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 92520776, 95481128, 105290410, 105290410, 105290410, 105290410, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 101164830, 154348225, 169722927],[6949780, 6949780, 6949780, 6949780, 6949780, 3745925, 3745925, 2944272, 3745925, 3745925, 4293277, 4150265, 3745925, 3745925, 3745925, 3745925, 4150265, 4150265, 4150265, 4150265, 6686174, 3817419, 3910100, 2497528, 2241602]⟩,
⟨66736,124239176606,18141685911,128310011,3034785,94698049,4183354,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 92520776, 95481128, 105290410, 105290410, 105290410, 105290410, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 101164830, 154348225, 169722927],[6949780, 6949780, 6949780, 6949780, 6949780, 3745925, 3745925, 2944272, 3745925, 3745925, 4293277, 4150265, 3745925, 3745925, 3745925, 3745925, 4150265, 4150265, 4150265, 4150265, 6686174, 3817419, 3910100, 2497528, 2241602]⟩,
⟨53888,102685191764,14591395698,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 118912827, 118912828, 132206956, 118912828, 118912828, 106495216, 95481128, 121193590, 121193590, 121193590, 121193590, 95481128, 95481128, 95481128, 95481128, 64814475, 104061750, 101164830, 155213470, 169722927],[4245750, 4245750, 4245750, 4245750, 4245750, 3297785, 3297785, 2944272, 3297785, 3297785, 3704052, 4150265, 3233953, 3233953, 3233953, 3233953, 4150265, 4150265, 4150265, 4150265, 6210644, 3788628, 3910100, 2483125, 2241602]⟩,
⟨49888,102619868862,12465061007,0,0,0,0,[122306794, 122306794, 122306794, 122306794, 122306794, 117040923, 117040924, 132206956, 117040924, 117040924, 117893476, 95481128, 134165027, 134165027, 134165027, 134165027, 95481128, 95481128, 95481128, 95481128, 68453071, 103936882, 101164830, 155919208, 169722927],[3202798, 3202798, 3202798, 3202798, 3202798, 3350174, 3350174, 2944272, 3350174, 3350174, 3326313, 4150265, 2901291, 2901291, 2901291, 2901291, 4150265, 4150265, 4150265, 4150265, 5871650, 3792967, 3910100, 2471377, 2241602]⟩,
⟨53272,102735692027,15514284278,0,0,0,0,[91608441, 91608441, 91608441, 91608441, 91608441, 120359971, 120359971, 132206956, 120359971, 120359971, 105762699, 95481128, 120359971, 120359971, 120359971, 120359971, 95481128, 95481128, 95481128, 95481128, 64580638, 104111379, 101164830, 155168115, 169722927],[4339338, 4339338, 4339338, 4339338, 4339338, 3257283, 3257283, 2944272, 3257283, 3257283, 3729511, 4150265, 3257283, 3257283, 3257283, 3257283, 4150265, 4150265, 4150265, 4150265, 6234641, 3786903, 3910100, 2483880, 2241602]⟩,
⟨58946,102806210599,18138325774,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 122380763, 122380763, 132206956, 122380763, 122380763, 109988239, 95481128, 125168716, 125168716, 125168716, 125168716, 95481128, 95481128, 95481128, 95481128, 65929531, 104111379, 101164830, 155429745, 169722927],[3862064, 3862064, 3862064, 3862064, 3862064, 3200727, 3200727, 2944272, 3200727, 3200727, 3582651, 4150265, 3122701, 3122701, 3122701, 3122701, 4150265, 4150265, 4150265, 4150265, 6100610, 3786903, 3910100, 2479525, 2241602]⟩,
⟨51784,102619868862,12988736909,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 135690864, 115997570, 115997570, 101929371, 95481128, 115997570, 115997570, 115997570, 115997570, 95481128, 95481128, 95481128, 95481128, 63356948, 103936882, 101727679, 154930770, 170205070],[4874444, 4874444, 4874444, 4874444, 4874444, 3379374, 3379374, 2867798, 3379374, 3379374, 3877795, 4150265, 3379374, 3379374, 3379374, 3379374, 4150265, 4150265, 4150265, 4150265, 6360215, 3792967, 3886317, 2487831, 2233576]⟩,
⟨46746,102619868862,10407625425,0,0,0,0,[127652063, 127652063, 127652063, 127652063, 127652063, 117040923, 117040923, 132206956, 117040923, 117040923, 120005715, 95481128, 136568795, 136568795, 136568795, 136568795, 95481128, 95481128, 95481128, 95481128, 69127348, 103936882, 101164830, 156049990, 169722927],[3053199, 3053199, 3053199, 3053199, 3053199, 3350174, 3350174, 2944272, 3350174, 3350174, 3267198, 4150265, 2848527, 2848527, 2848527, 2848527, 4150265, 4150265, 4150265, 4150265, 5810474, 3792967, 3910100, 2469200, 2241602]⟩,
⟨49416,102619868862,12289029415,0,0,0,0,[103361724, 103361724, 103361724, 103361724, 103361724, 117040923, 117040923, 132206956, 117040923, 117040923, 110407133, 95481128, 125645425, 125645425, 125645425, 125645425, 95481128, 95481128, 95481128, 95481128, 66063252, 103936882, 101164830, 155455681, 169722927],[3817271, 3817271, 3817271, 3817271, 3817271, 3350174, 3350174, 2944272, 3350174, 3350174, 3568092, 4150265, 3109359, 3109359, 3109359, 3109359, 4150265, 4150265, 4150265, 4150265, 6088477, 3792967, 3910100, 2479093, 2241602]⟩,
⟨48940,102935689927,12791219395,0,0,0,0,[78366912, 78366912, 78366912, 78366912, 78366912, 114405254, 114405254, 132206956, 114405254, 114405254, 100530170, 95481128, 114405254, 114405254, 114405254, 114405254, 95481128, 95481128, 95481128, 95481128, 62910290, 104111379, 101164830, 154844137, 169722927],[5104695, 5104695, 5104695, 5104695, 5104695, 3429137, 3429137, 2944272, 3429137, 3429137, 3936918, 4150265, 3429137, 3429137, 3429137, 3429137, 4150265, 4150265, 4150265, 4150265, 6406051, 3786903, 3910100, 2489273, 2241602]⟩,
⟨54848,102702131922,15136254208,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 119398267, 119398268, 132206956, 119398268, 119398268, 110309131, 95481128, 125533898, 125533898, 125533898, 125533898, 95481128, 95481128, 95481128, 95481128, 66031967, 104094132, 101164830, 155449613, 169722927],[3827750, 3827750, 3827750, 3827750, 3827750, 3284199, 3284199, 2944272, 3284199, 3284199, 3571498, 4150265, 3112480, 3112480, 3112480, 3112480, 4150265, 4150265, 4150265, 4150265, 6091316, 3787502, 3910100, 2479194, 2241602]⟩,
⟨50132,102619868862,12456361315,0,0,0,0,[80491693, 80491693, 80491693, 80491693, 80491693, 115360768, 115360768, 154282749, 115360768, 115360768, 101369800, 95481128, 115360768, 115360768, 115360768, 115360768, 95481128, 95481128, 95481128, 95481128, 63178320, 103936882, 104731321, 154896123, 170176395],[4958628, 4958628, 4958628, 4958628, 4958628, 3397197, 3397197, 2498618, 3397197, 3397197, 3901439, 4150265, 3397197, 3397197, 3397197, 3397197, 4150265, 4150265, 4150265, 4150265, 6378545, 3792967, 3765356, 2488408, 2234053]⟩,
⟨63174,109284288597,23468684664,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 131479951, 131479951, 171097819, 131479951, 131479951, 115534047, 114646770, 131479951, 131479951, 131479951, 131479951, 114646770, 114646770, 114646770, 114646770, 67699885, 109977436, 107447906, 155773121, 170902242],[3369903, 3369903, 3369903, 3369903, 3369903, 2960231, 2960231, 2221648, 2960231, 2960231, 3392347, 3420743, 2960231, 2960231, 2960231, 2960231, 3420743, 3420743, 3420743, 3420743, 5939986, 3583027, 3670941, 2473809, 2224009]⟩]
private theorem success : checkAll pk1_26_26_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_26_10_0 lg mn ≤ 108667335747614343 := by decide +kernel
theorem cert : Cert pk1_26_26_10_0 ![5000000000000,1490000000000,0,0] 108667335747614343 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_26_10_0 108667335747614343 ≤ 111101314931748953 := by decide +kernel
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
  | none => ![942322211840,116948651826,21993006434,461681231]
  | some i => match i.val with
    | 1 => ![440467445063,124239956609,18142761623,406356056]
    | 3 => ![415725217397,124239956609,18142761623,431393508]
    | 4 => ![415725217397,124239956609,18142761623,431393508]
    | 5 => ![757044017986,114648459503,18112754686,586554212]
    | 7 => ![990685640266,114648459503,18112754686,586554212]
    | 9 => ![742028791686,114698959766,18112754686,594489933]
    | 10 => ![828644019486,114769478338,18112754686,586554212]
    | 12 => ![663453411840,114648459503,18589701257,667799455]
    | 13 => ![1054245849666,114648459503,18112754686,586554212]
    | 15 => ![853301699346,114648459503,18112754686,586554212]
    | 16 => ![663453355986,114648459503,18112754686,667799455]
    | 17 => ![835221519566,114665399660,18112754686,586554212]
    | 18 => ![663453411840,114648459503,20637101433,667799455]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124239176606,18141685911,135946600,2862185,100334165,3945200,[61152837, 61152837, 61152837, 61152837, 61152837, 106664081, 106664081, 132206956, 106664081, 106664081, 102949786, 94258742, 117158822, 117158822, 117158822, 117158822, 94258742, 94258742, 94258742, 94258742, 64796372, 115463910, 112196064, 148117535, 162860960],[6594058, 6594058, 6594058, 6594058, 6594058, 3698183, 3698183, 2944272, 3698183, 3698183, 3834677, 4205533, 3346874, 3346874, 3346874, 3346874, 4205533, 4205533, 4205533, 4205533, 6212502, 3394310, 3505918, 2601243, 2355825]⟩,
⟨66736,124239176606,18141685911,128310011,3034785,94698049,4183354,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 101742714, 93153572, 115785152, 115785152, 115785152, 115785152, 93153572, 93153572, 93153572, 93153572, 64411046, 115463910, 112196064, 148042798, 162860960],[6949780, 6949780, 6949780, 6949780, 6949780, 3745925, 3745925, 2944272, 3745925, 3745925, 3885682, 4261330, 3385319, 3385319, 3385319, 3385319, 4261330, 4261330, 4261330, 4261330, 6252044, 3394310, 3505918, 2602487, 2355825]⟩,
⟨66736,124239176606,18141685911,128310011,3034785,94698049,4183354,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 101742714, 93153572, 115785152, 115785152, 115785152, 115785152, 93153572, 93153572, 93153572, 93153572, 64411046, 115463910, 112196064, 148042798, 162860960],[6949780, 6949780, 6949780, 6949780, 6949780, 3745925, 3745925, 2944272, 3745925, 3745925, 3885682, 4261330, 3385319, 3385319, 3385319, 3385319, 4261330, 4261330, 4261330, 4261330, 6252044, 3394310, 3505918, 2602487, 2355825]⟩,
⟨53888,114647679500,11937705022,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 118912827, 118912828, 132206956, 118912828, 118912828, 115717154, 101767890, 131688332, 131688332, 131688332, 131688332, 101767891, 101767890, 101767890, 101767890, 68872021, 115463910, 112196064, 148908043, 162860960],[4245750, 4245750, 4245750, 4245750, 4245750, 3297785, 3297785, 2944272, 3297785, 3297785, 3387222, 3884618, 2955656, 2955656, 2955656, 2955656, 3884618, 3884618, 3884618, 3884618, 5833639, 3394310, 3505918, 2588085, 2355825]⟩,
⟨49888,114647679500,9859258230,0,0,0,0,[122306794, 122306794, 122306794, 122306794, 122306794, 118912828, 118912828, 132206956, 118912828, 118912828, 127115414, 101767890, 144659769, 144659769, 144659769, 144659769, 101767890, 101767890, 101767890, 101767890, 72510617, 115463910, 112196064, 149613781, 162860960],[3202798, 3202798, 3202798, 3202798, 3202798, 3297785, 3297785, 2944272, 3297785, 3297785, 3068218, 3884618, 2670925, 2670925, 2670925, 2670925, 3884618, 3884618, 3884618, 3884618, 5533097, 3394310, 3505918, 2576337, 2355825]⟩,
⟨53272,114698179763,12992437462,0,0,0,0,[91608441, 91608441, 91608441, 91608441, 91608441, 120359971, 120359971, 132206956, 120359971, 120359971, 114984637, 101767890, 130854713, 130854713, 130854713, 130854713, 101767890, 101767890, 101767890, 101767890, 68638184, 115463910, 112196064, 148862688, 162860960],[4339338, 4339338, 4339338, 4339338, 4339338, 3257283, 3257283, 2944272, 3257283, 3257283, 3409000, 3884618, 2973955, 2973955, 2973955, 2973955, 3884618, 3884618, 3884618, 3884618, 5854855, 3394310, 3505918, 2588840, 2355825]⟩,
⟨58946,114768698335,15490923832,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 122380763, 122380763, 132206956, 122380763, 122380763, 119210177, 101767890, 135663458, 135663458, 135663458, 135663458, 101767890, 101767890, 101767890, 101767890, 69987077, 115463910, 112196064, 149124318, 162860960],[3862064, 3862064, 3862064, 3862064, 3862064, 3200727, 3200727, 2944272, 3200727, 3200727, 3289463, 3884618, 2868400, 2868400, 2868400, 2868400, 3884618, 3884618, 3884618, 3884618, 5733898, 3394310, 3505918, 2584485, 2355825]⟩,
⟨51784,114647679500,10305076132,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 135690864, 115997570, 115997570, 111151309, 101767890, 126492312, 126492312, 126492312, 126492312, 101767891, 101767891, 101767891, 101767891, 67414494, 115463910, 112758912, 148625343, 163343103],[4874444, 4874444, 4874444, 4874444, 4874444, 3379374, 3379374, 2867798, 3379374, 3379374, 3542228, 3884618, 3085657, 3085657, 3085657, 3085657, 3884618, 3884618, 3884618, 3884618, 5965880, 3394310, 3486356, 2592790, 2347800]⟩,
⟨46746,114647679500,7814546874,0,0,0,0,[130153744, 130153744, 130153744, 130153744, 130153744, 118912828, 118912828, 132206956, 118912828, 118912828, 130216219, 101767890, 148188544, 148188544, 148188544, 148188544, 101767890, 101767890, 101767890, 101767890, 73500467, 115463910, 112196064, 149805771, 162860960],[2989342, 2989342, 2989342, 2989342, 2989342, 3297785, 3297785, 2944272, 3297785, 3297785, 2987970, 3884618, 2600061, 2600061, 2600061, 2600061, 3884618, 3884618, 3884618, 3884618, 5454333, 3394310, 3505918, 2573141, 2355825]⟩,
⟨49416,114647679500,9698249825,0,0,0,0,[105345816, 105345816, 105345816, 105345816, 105345816, 118912827, 118912827, 132206956, 118912827, 118912827, 120413106, 101767890, 137032414, 137032414, 137032414, 137032414, 101767890, 101767890, 101767890, 101767890, 70371080, 115463910, 112196064, 149198799, 162860960],[3744000, 3744000, 3744000, 3744000, 3744000, 3297785, 3297785, 2944272, 3297785, 3297785, 3255796, 3884618, 2838350, 2838350, 2838350, 2838350, 3884618, 3884618, 3884618, 3884618, 5703342, 3394310, 3505918, 2583245, 2355825]⟩,
⟨48940,114647679500,10354996534,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 132206956, 115997570, 115997570, 111151309, 101767890, 126492312, 126492312, 126492312, 126492312, 101767890, 101767890, 101767890, 101767890, 67414494, 115463910, 112196064, 148625343, 162860960],[4874444, 4874444, 4874444, 4874444, 4874444, 3379374, 3379374, 2944272, 3379374, 3379374, 3542228, 3884618, 3085657, 3085657, 3085657, 3085657, 3884618, 3884618, 3884618, 3884618, 5965880, 3394310, 3505918, 2592790, 2355825]⟩,
⟨54848,114664619657,12471272375,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 119398267, 119398268, 132206956, 119398268, 119398268, 119531070, 101767890, 136028640, 136028640, 136028640, 136028640, 101767890, 101767890, 101767890, 101767890, 70089513, 115463910, 112196064, 149144186, 162860960],[3827750, 3827750, 3827750, 3827750, 3827750, 3284199, 3284199, 2944272, 3284199, 3284199, 3280482, 3884618, 2860384, 2860384, 2860384, 2860384, 3884618, 3884618, 3884618, 3884618, 5725747, 3394310, 3505918, 2584154, 2355825]⟩,
⟨50132,114647679500,9832994658,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 150635389, 115997570, 115997570, 111151309, 101767890, 126492312, 126492312, 126492312, 126492312, 101767891, 101767891, 101767891, 101767891, 67414494, 115463910, 115173299, 148625343, 163343103],[4874444, 4874444, 4874444, 4874444, 4874444, 3379374, 3379374, 2559331, 3379374, 3379374, 3542228, 3884618, 3085657, 3085657, 3085657, 3085657, 3884618, 3884618, 3884618, 3884618, 5965880, 3394310, 3402443, 2592790, 2347800]⟩,
⟨63174,116947871823,21991898597,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 131479951, 131479951, 160318359, 131479951, 131479951, 124755985, 114224057, 141974693, 141974693, 141974693, 141974693, 114224057, 114224057, 114224057, 114224057, 71757431, 117751585, 116737647, 149467694, 164040275],[3369903, 3369903, 3369903, 3369903, 3369903, 2960231, 2960231, 2398149, 2960231, 2960231, 3134252, 3435434, 2729864, 2729864, 2729864, 2729864, 3435434, 3435434, 3435434, 3435434, 5593029, 3330285, 3358662, 2578769, 2336195]⟩]
private theorem success : checkAll pk1_26_26_18_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_26_18_0 lg mn ≤ 108762760880203900 := by decide +kernel
theorem cert : Cert pk1_26_26_18_0 ![5000000000000,1490000000000,0,0] 108762760880203900 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_26_18_0 108762760880203900 ≤ 111196740064338510 := by decide +kernel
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
  | none => ![1448377232245,131067596825,25988705936,382135372]
  | some i => match i.val with
    | 1 => ![440467445062,122797792400,18468232258,406356056]
    | 3 => ![415725217396,122797792400,18468232258,432056320]
    | 4 => ![415725217396,122797792400,18468232258,432056320]
    | 5 => ![1139397941065,120522522219,18438225322,647206848]
    | 7 => ![1311578274345,120381962459,18438225322,647206848]
    | 9 => ![1159483682325,120561436006,18438225322,647206848]
    | 10 => ![1205658606885,120650895457,18708332422,635793616]
    | 12 => ![1041109206605,120381962459,20251115957,647203924]
    | 13 => ![1375855890765,120381962459,18438225322,647206848]
    | 15 => ![1108680207905,120381962459,18438225322,647206848]
    | 16 => ![1103763966905,120453484259,18438225322,647206848]
    | 17 => ![1197915444545,120546816779,18438225322,647206848]
    | 18 => ![1007095514139,120381962459,24510276517,647203924]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,122797012397,18467156546,135946600,2862185,100334165,3945200,[67220893, 67220893, 67220893, 67220893, 67220893, 98281421, 98281421, 132901272, 98281421, 98281421, 86361838, 95481128, 98281421, 98281421, 98281421, 98281421, 95481128, 95481128, 95481128, 95481128, 60738826, 103358207, 100432974, 148117535, 162860960],[5983445, 5983445, 5983445, 5983445, 5983445, 4031939, 4031939, 2929032, 4031939, 4031939, 4609650, 4150265, 4031939, 4031939, 4031939, 4031939, 4150265, 4150265, 4150265, 4150265, 6641769, 3817419, 3941025, 2601243, 2355825]⟩,
⟨66736,122797012397,18467156546,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 96907750, 96907750, 131043724, 96907750, 96907750, 85154766, 95481128, 96907750, 96907750, 96907750, 96907750, 95481128, 95481128, 95481128, 95481128, 60353500, 103358207, 100432974, 148042798, 162860960],[6207840, 6207840, 6207840, 6207840, 6207840, 4089983, 4089983, 2969806, 4089983, 4089983, 4681410, 4150265, 4089983, 4089983, 4089983, 4089983, 4150265, 4150265, 4150265, 4150265, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,122797012397,18467156546,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 96907750, 96907750, 131043724, 96907750, 96907750, 85154766, 95481128, 96907750, 96907750, 96907750, 96907750, 95481128, 95481128, 95481128, 95481128, 60353501, 103358206, 100432974, 148042798, 162860960],[6207840, 6207840, 6207840, 6207840, 6207840, 4089983, 4089983, 2969806, 4089983, 4089983, 4681410, 4150265, 4089983, 4089983, 4089983, 4089983, 4150265, 4150265, 4150265, 4150265, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨53888,120521742216,10634636145,0,0,0,0,[109557461, 109557461, 109557461, 109557461, 109557461, 122726252, 122726253, 134582654, 122726253, 122726253, 107841997, 95481128, 122726252, 122726252, 122726252, 122726252, 95481128, 95481128, 95481128, 95481128, 67595805, 103358207, 100432974, 149447506, 162860960],[3597623, 3597623, 3597623, 3597623, 3597623, 3191058, 3191058, 2892124, 3191058, 3191058, 3657244, 4150265, 3191058, 3191058, 3191058, 3191058, 4150265, 4150265, 4150265, 4150265, 5949430, 3817419, 3941025, 2579105, 2355825]⟩,
⟨49888,120381182456,8617105491,0,0,0,0,[126113253, 126113253, 126113253, 126113253, 126113253, 118698348, 118698349, 134582654, 118698349, 118698349, 116241853, 95481128, 132285448, 132285448, 132285448, 132285448, 95481128, 95481128, 95481128, 95481128, 70277239, 103358207, 100432974, 149967594, 162860960],[3096266, 3096266, 3096266, 3096266, 3096266, 3303787, 3303787, 2892124, 3303787, 3303787, 3372538, 4150265, 2942549, 2942549, 2942549, 2942549, 4150265, 4150265, 4150265, 4150265, 5710809, 3817419, 3941025, 2570447, 2355825]⟩,
⟨53272,120560656003,11756551803,0,0,0,0,[111488763, 111488763, 111488763, 111488763, 111488763, 123841372, 123841373, 134582654, 123841373, 123841373, 108821875, 95481128, 123841372, 123841372, 123841372, 123841372, 95481128, 95481128, 95481128, 95481128, 67908605, 103358207, 100432974, 149508177, 162860960],[3530500, 3530500, 3530500, 3530500, 3530500, 3159849, 3159849, 2892124, 3159849, 3159849, 3623188, 4150265, 3159849, 3159849, 3159849, 3159849, 4150265, 4150265, 4150265, 4150265, 5921049, 3817419, 3941025, 2578095, 2355825]⟩,
⟨58946,120650115454,14189315384,0,0,0,0,[115928660, 115928660, 115928660, 115928660, 115928660, 126404937, 126404937, 136554239, 126404937, 126404937, 111074531, 96452737, 126404937, 126404937, 126404937, 126404937, 96452737, 96452737, 96452737, 96452737, 68627707, 103686006, 100751497, 149647653, 163161079],[3381303, 3381303, 3381303, 3381303, 3381303, 3088102, 3088102, 2848847, 3088102, 3088102, 3544897, 4109210, 3088102, 3088102, 3088102, 3088102, 4109210, 4109210, 4109210, 4109210, 5855806, 3803568, 3927566, 2575773, 2350830]⟩,
⟨51784,120381182456,9025809484,0,0,0,0,[100106606, 100106606, 100106606, 100106606, 100106606, 117269396, 117269396, 147817977, 117269396, 117269396, 103046950, 95481128, 117269396, 117269396, 117269396, 117269396, 95481128, 95481128, 95481128, 95481128, 66065112, 103949432, 102571228, 149150615, 163777844],[3954816, 3954816, 3954816, 3954816, 3954816, 3343780, 3343780, 2606230, 3343780, 3343780, 3830571, 4150265, 3343780, 3343780, 3343780, 3343780, 4150265, 4150265, 4150265, 4150265, 6088308, 3792531, 3850673, 2584047, 2340563]⟩,
⟨46746,120381182456,6578459610,0,0,0,0,[132293795, 132293795, 132293795, 132293795, 132293795, 118698349, 118698349, 134582654, 118698349, 118698349, 119377653, 95481128, 135854049, 135854049, 135854049, 135854049, 95481128, 95481129, 95481129, 95481129, 71278261, 103358207, 100432974, 150161751, 162860960],[2942366, 2942366, 2942366, 2942366, 2942366, 3303787, 3303787, 2892124, 3303787, 3303787, 3284776, 4150265, 2864216, 2864216, 2864216, 2864216, 4150265, 4150265, 4150265, 4150265, 5631157, 3817419, 3941025, 2567215, 2355825]⟩,
⟨49416,120381182456,8463258446,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 118698349, 118698349, 134582654, 118698349, 118698349, 106343425, 95481128, 121020849, 121020849, 121020849, 121020849, 95481128, 95481129, 95481129, 95481129, 67117425, 103358207, 100432974, 149354720, 162860960],[3700277, 3700277, 3700277, 3700277, 3700277, 3303787, 3303787, 2892124, 3303787, 3303787, 3709327, 4150265, 3238787, 3238787, 3238787, 3238787, 4150265, 4150265, 4150265, 4150265, 5992833, 3817419, 3941025, 2580649, 2355825]⟩,
⟨48940,120452704256,9147487432,0,0,0,0,[106131088, 106131088, 106131088, 106131088, 106131088, 120747889, 120747889, 134582654, 120747889, 120747889, 106103570, 95481129, 120747889, 120747889, 120747889, 120747889, 95481129, 95481129, 95481129, 95481129, 67040858, 103358207, 100432974, 149339870, 162860960],[3716707, 3716707, 3716707, 3716707, 3716707, 3246427, 3246427, 2892124, 3246427, 3246427, 3717664, 4150265, 3246427, 3246427, 3246427, 3246427, 4150265, 4150265, 4150265, 4150265, 5999780, 3817419, 3941025, 2580896, 2355825]⟩,
⟨54848,120546036776,11161020684,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 134582654, 123422442, 123422442, 110696776, 95481128, 125975045, 125975045, 125975045, 125975045, 95481128, 95481128, 95481128, 95481128, 68507118, 103358207, 100432974, 149624264, 162860960],[3402140, 3402140, 3402140, 3402140, 3402140, 3171574, 3171574, 2892124, 3171574, 3171574, 3558026, 4150265, 3100134, 3100134, 3100134, 3100134, 4150265, 4150265, 4150265, 4150265, 5866747, 3817419, 3941025, 2576162, 2355825]⟩,
⟨50132,120381182456,8582469443,0,0,0,0,[96836056, 96836056, 96836056, 96836056, 96836056, 115381004, 115381004, 156024223, 115381004, 115381004, 101387582, 95481128, 115381004, 115381004, 115381004, 115381004, 95481128, 95481128, 95481128, 95481128, 65535402, 103949432, 107593823, 149047873, 163692810],[4093013, 4093013, 4093013, 4093013, 4093013, 3396630, 3396630, 2469629, 3396630, 3396630, 3900688, 4150265, 3396630, 3396630, 3396630, 3396630, 4150265, 4150265, 4150265, 4150265, 6136663, 3792531, 3665870, 2585757, 2341979]⟩,
⟨72374,131066816822,25987547499,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 139880317, 139880317, 189153474, 139880317, 139880317, 122915615, 122521760, 139880317, 139880317, 139880317, 139880317, 122521760, 122521760, 122521760, 122521760, 72407663, 112481138, 109297709, 150380809, 164796014],[2789300, 2789300, 2789300, 2789300, 2789300, 2775837, 2775837, 2003665, 2775837, 2775837, 3185758, 3196781, 2775837, 2775837, 2775837, 2775837, 3196781, 3196781, 3196781, 3196781, 5541289, 3496010, 3606651, 2563569, 2323615]⟩]
private theorem success : checkAll pk1_26_26_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_26_24_0 lg mn ≤ 114473783101484049 := by decide +kernel
theorem cert : Cert pk1_26_26_24_0 ![5000000000000,1490000000000,0,0] 114473783101484049 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_26_24_0 114473783101484049 ≤ 117015602155680759 := by decide +kernel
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
  | none => ![942322200798,116948651826,21993006434,461681231]
  | some i => match i.val with
    | 1 => ![440467429086,124239956609,18142761623,406356056]
    | 3 => ![415725206355,125116555284,18142761623,431393508]
    | 4 => ![415725206355,125116555284,18142761623,431393508]
    | 5 => ![757044002009,114648459503,18112754661,586554212]
    | 7 => ![990685624289,114648459503,18112754661,586554212]
    | 9 => ![742028775709,114698959766,18112754661,594489933]
    | 10 => ![828644003509,114769478338,18112754661,586554212]
    | 12 => ![663453400798,114648459503,18589717391,667799455]
    | 13 => ![1054245833689,114648459503,18112754661,586554212]
    | 15 => ![853301683369,114648459503,18112754661,586554212]
    | 16 => ![663453340009,114648459503,18112754661,667799455]
    | 17 => ![835221503589,114665399660,18112754661,586554212]
    | 18 => ![663453400798,114648459503,21010610687,667799455]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124239176606,18141685911,135946600,2862185,100334165,3945200,[61152837, 61152837, 61152837, 61152837, 61152837, 106664081, 106664081, 132206956, 106664081, 106664081, 102949786, 94258742, 117158822, 117158822, 117158822, 117158822, 94258742, 94258742, 94258742, 94258742, 64796372, 115463911, 112196064, 154422962, 169722927],[6594058, 6594058, 6594058, 6594058, 6594058, 3698183, 3698183, 2944272, 3698183, 3698183, 3834677, 4205533, 3346874, 3346874, 3346874, 3346874, 4205533, 4205533, 4205533, 4205533, 6212502, 3394310, 3505918, 2496284, 2241602]⟩,
⟨66736,124239176606,18141685911,128310011,3034785,94698049,4183354,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 101742714, 93153572, 115785152, 115785152, 115785152, 115785152, 93153572, 93153572, 93153572, 93153572, 64411046, 115463911, 112196064, 154348225, 169722927],[6949780, 6949780, 6949780, 6949780, 6949780, 3745925, 3745925, 2944272, 3745925, 3745925, 3885682, 4261330, 3385319, 3385319, 3385319, 3385319, 4261330, 4261330, 4261330, 4261330, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨66736,124239176606,18141685911,128310011,3034785,94698049,4183354,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 101742714, 93153572, 115785152, 115785152, 115785152, 115785152, 93153572, 93153572, 93153572, 93153572, 64411046, 115463910, 112196064, 154348225, 169722927],[6949780, 6949780, 6949780, 6949780, 6949780, 3745925, 3745925, 2944272, 3745925, 3745925, 3885682, 4261330, 3385319, 3385319, 3385319, 3385319, 4261330, 4261330, 4261330, 4261330, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨53888,114647679500,11937705022,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 118912827, 118912828, 132206956, 118912828, 118912828, 115717154, 101767891, 131688332, 131688332, 131688332, 131688332, 101767891, 101767891, 101767891, 101767891, 68872021, 115463911, 112196064, 155213470, 169722927],[4245750, 4245750, 4245750, 4245750, 4245750, 3297785, 3297785, 2944272, 3297785, 3297785, 3387222, 3884618, 2955656, 2955656, 2955656, 2955656, 3884618, 3884618, 3884618, 3884618, 5833639, 3394310, 3505918, 2483125, 2241602]⟩,
⟨49888,114647679500,9859258230,0,0,0,0,[122306794, 122306794, 122306794, 122306794, 122306794, 118912827, 118912827, 132206956, 118912827, 118912827, 127115414, 101767891, 144659769, 144659769, 144659769, 144659769, 101767891, 101767891, 101767891, 101767891, 72510617, 115463911, 112196064, 155919208, 169722927],[3202798, 3202798, 3202798, 3202798, 3202798, 3297785, 3297785, 2944272, 3297785, 3297785, 3068218, 3884618, 2670925, 2670925, 2670925, 2670925, 3884618, 3884618, 3884618, 3884618, 5533097, 3394310, 3505918, 2471377, 2241602]⟩,
⟨53272,114698179763,12992437462,0,0,0,0,[91608441, 91608441, 91608441, 91608441, 91608441, 120359971, 120359971, 132206956, 120359971, 120359971, 114984637, 101767890, 130854713, 130854713, 130854713, 130854713, 101767890, 101767890, 101767890, 101767890, 68638184, 115463910, 112196064, 155168115, 169722927],[4339338, 4339338, 4339338, 4339338, 4339338, 3257283, 3257283, 2944272, 3257283, 3257283, 3409000, 3884618, 2973955, 2973955, 2973955, 2973955, 3884618, 3884618, 3884618, 3884618, 5854855, 3394310, 3505918, 2483880, 2241602]⟩,
⟨58946,114768698335,15490923832,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 122380763, 122380763, 132206956, 122380763, 122380763, 119210177, 101767890, 135663458, 135663458, 135663458, 135663458, 101767890, 101767890, 101767890, 101767890, 69987077, 115463910, 112196064, 155429745, 169722927],[3862064, 3862064, 3862064, 3862064, 3862064, 3200727, 3200727, 2944272, 3200727, 3200727, 3289463, 3884618, 2868400, 2868400, 2868400, 2868400, 3884618, 3884618, 3884618, 3884618, 5733898, 3394310, 3505918, 2479525, 2241602]⟩,
⟨51784,114647679500,10305076132,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 135690864, 115997570, 115997570, 111151309, 101767890, 126492312, 126492312, 126492312, 126492312, 101767890, 101767890, 101767890, 101767890, 67414494, 115463910, 112758912, 154930770, 170205070],[4874444, 4874444, 4874444, 4874444, 4874444, 3379374, 3379374, 2867798, 3379374, 3379374, 3542228, 3884618, 3085657, 3085657, 3085657, 3085657, 3884618, 3884618, 3884618, 3884618, 5965880, 3394310, 3486356, 2487831, 2233576]⟩,
⟨46746,114647679500,7814546874,0,0,0,0,[130153744, 130153744, 130153744, 130153744, 130153744, 118912827, 118912827, 132206956, 118912827, 118912827, 130216219, 101767891, 148188544, 148188544, 148188544, 148188544, 101767891, 101767891, 101767891, 101767891, 73500467, 115463911, 112196064, 156111198, 169722927],[2989342, 2989342, 2989342, 2989342, 2989342, 3297785, 3297785, 2944272, 3297785, 3297785, 2987970, 3884618, 2600061, 2600061, 2600061, 2600061, 3884618, 3884618, 3884618, 3884618, 5454333, 3394310, 3505918, 2468181, 2241602]⟩,
⟨49416,114647679500,9698249825,0,0,0,0,[105345816, 105345816, 105345816, 105345816, 105345816, 118912827, 118912827, 132206956, 118912827, 118912827, 120413106, 101767890, 137032414, 137032414, 137032414, 137032414, 101767890, 101767890, 101767890, 101767890, 70371080, 115463910, 112196064, 155504226, 169722927],[3744000, 3744000, 3744000, 3744000, 3744000, 3297785, 3297785, 2944272, 3297785, 3297785, 3255796, 3884618, 2838350, 2838350, 2838350, 2838350, 3884618, 3884618, 3884618, 3884618, 5703342, 3394310, 3505918, 2478285, 2241602]⟩,
⟨48940,114647679500,10354996534,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 132206956, 115997570, 115997570, 111151309, 101767890, 126492312, 126492312, 126492312, 126492312, 101767890, 101767890, 101767890, 101767890, 67414494, 115463910, 112196064, 154930770, 169722927],[4874444, 4874444, 4874444, 4874444, 4874444, 3379374, 3379374, 2944272, 3379374, 3379374, 3542228, 3884618, 3085657, 3085657, 3085657, 3085657, 3884618, 3884618, 3884618, 3884618, 5965880, 3394310, 3505918, 2487831, 2241602]⟩,
⟨54848,114664619657,12471272375,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 119398267, 119398268, 132206956, 119398268, 119398268, 119531070, 101767890, 136028640, 136028640, 136028640, 136028640, 101767890, 101767890, 101767890, 101767890, 70089513, 115463910, 112196064, 155449613, 169722927],[3827750, 3827750, 3827750, 3827750, 3827750, 3284199, 3284199, 2944272, 3284199, 3284199, 3280482, 3884618, 2860384, 2860384, 2860384, 2860384, 3884618, 3884618, 3884618, 3884618, 5725747, 3394310, 3505918, 2479194, 2241602]⟩,
⟨50132,114647679500,9832994658,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 153361619, 115997570, 115997570, 111151309, 101767890, 126492312, 126492312, 126492312, 126492312, 101767890, 101767890, 101767891, 101767890, 67414494, 115463910, 115613739, 154930770, 170205070],[4874444, 4874444, 4874444, 4874444, 4874444, 3379374, 3379374, 2513951, 3379374, 3379374, 3542228, 3884618, 3085657, 3085657, 3085657, 3085657, 3884618, 3884618, 3884618, 3884618, 5965880, 3394310, 3390117, 2487831, 2233576]⟩,
⟨63174,116947871823,21991898597,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 131479951, 131479951, 160318359, 131479951, 131479951, 124755985, 114224057, 141974693, 141974693, 141974693, 141974693, 114224057, 114224057, 114224057, 114224057, 71757431, 117751585, 116737647, 155773121, 170902242],[3369903, 3369903, 3369903, 3369903, 3369903, 2960231, 2960231, 2398149, 2960231, 2960231, 3134252, 3435434, 2729864, 2729864, 2729864, 2729864, 3435434, 3435434, 3435434, 3435434, 5593029, 3330285, 3358662, 2473809, 2224009]⟩]
private theorem success : checkAll pk1_26_26_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_26_2_0 lg mn ≤ 110859331463693206 := by decide +kernel
theorem cert : Cert pk1_26_26_2_0 ![5000000000000,1490000000000,0,0] 110859331463693206 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_26_2_0 110859331463693206 ≤ 113293310647827816 := by decide +kernel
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
  | none => ![1448377216268,131121477881,25978401371,382137973]
  | some i => match i.val with
    | 1 => ![440467429085,122856977328,18454875280,406356056]
    | 3 => ![415725206354,122856977328,18454875280,432056320]
    | 4 => ![415725206354,122856977328,18454875280,432056320]
    | 5 => ![1139211207248,120584011413,18424868319,647292309]
    | 7 => ![1311118084968,120443451653,18424868319,647292309]
    | 9 => ![1159296617448,120622925200,18424868319,647292309]
    | 10 => ![1205471542008,120712384651,18708332319,635314309]
    | 12 => ![1040922472788,120430152736,20250531705,647289353]
    | 13 => ![1375871765668,120430152736,18424868319,647292309]
    | 15 => ![1108680191928,120430152736,18424868319,647292309]
    | 16 => ![1104397599768,121693618069,18424868319,647292309]
    | 17 => ![1197915428568,120608305974,18424868319,647292309]
    | 18 => ![1006908706268,120430152736,21375387593,647289353]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,122856197325,18453799568,135946600,2862185,100334165,3945200,[67220893, 67220893, 67220893, 67220893, 67220893, 98291796, 98291796, 132915302, 98291796, 98291796, 86370955, 95481129, 98291796, 98291796, 98291796, 98291796, 95481129, 95481129, 95481129, 95481129, 60738826, 103705392, 103342097, 154422962, 169722927],[5983445, 5983445, 5983445, 5983445, 5983445, 4031501, 4031501, 2928724, 4031501, 4031501, 4609108, 4150265, 4031501, 4031501, 4031501, 4031501, 4150265, 4150265, 4150265, 4150265, 6641769, 3802749, 3818100, 2496284, 2241602]⟩,
⟨66736,122856197325,18453799568,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 96918125, 96918125, 131057753, 96918125, 96918125, 85163883, 95481129, 96918125, 96918125, 96918125, 96918125, 95481129, 95481129, 95481129, 95481129, 60353501, 103358206, 103342097, 154348225, 169722927],[6207840, 6207840, 6207840, 6207840, 6207840, 4089545, 4089545, 2969498, 4089545, 4089545, 4680868, 4150265, 4089545, 4089545, 4089545, 4089545, 4150265, 4150265, 4150265, 4150265, 6686174, 3817419, 3818100, 2497528, 2241602]⟩,
⟨66736,122856197325,18453799568,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 96918125, 96918125, 131057753, 96918125, 96918125, 85163883, 95481128, 96918125, 96918125, 96918125, 96918125, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 103342097, 154348225, 169722927],[6207840, 6207840, 6207840, 6207840, 6207840, 4089545, 4089545, 2969498, 4089545, 4089545, 4680868, 4150265, 4089545, 4089545, 4089545, 4089545, 4150265, 4150265, 4150265, 4150265, 6686174, 3817419, 3818100, 2497528, 2241602]⟩,
⟨53888,120583231410,10620995729,0,0,0,0,[109539492, 109539492, 109539492, 109539492, 109539492, 122726252, 122726252, 134485158, 122726252, 122726252, 107841997, 95481128, 122726252, 122726252, 122726252, 122726252, 95481128, 95481128, 95481128, 95481128, 67592895, 104230990, 103342097, 155752369, 169722927],[3598247, 3598247, 3598247, 3598247, 3598247, 3191058, 3191058, 2894264, 3191058, 3191058, 3657244, 4150265, 3191058, 3191058, 3191058, 3191058, 4150265, 4150265, 4150265, 4150265, 5949694, 3782746, 3818100, 2474155, 2241602]⟩,
⟨49888,120442671650,8603783972,0,0,0,0,[126068990, 126068990, 126068990, 126068990, 126068990, 118698348, 118698349, 134485158, 118698349, 118698349, 116228512, 95481128, 132270266, 132270266, 132270266, 132270266, 95481128, 95481128, 95481128, 95481128, 70270070, 103962303, 103342097, 156271631, 169722927],[3097505, 3097505, 3097505, 3097505, 3097505, 3303787, 3303787, 2894264, 3303787, 3303787, 3372911, 4150265, 2942883, 2942883, 2942883, 2942883, 4150265, 4150265, 4150265, 4150265, 5711380, 3792084, 3818100, 2465511, 2241602]⟩,
⟨53272,120622145197,11743589087,0,0,0,0,[111470794, 111470794, 111470794, 111470794, 111470794, 123841372, 123841372, 134485158, 123841372, 123841372, 108821875, 95481128, 123841372, 123841372, 123841372, 123841372, 95481128, 95481128, 95481128, 95481128, 67905695, 104305376, 103342097, 155813039, 169722927],[3531125, 3531125, 3531125, 3531125, 3531125, 3159849, 3159849, 2894264, 3159849, 3159849, 3623188, 4150265, 3159849, 3159849, 3159849, 3159849, 4150265, 4150265, 4150265, 4150265, 5921313, 3780160, 3818100, 2473145, 2241602]⟩,
⟨58946,120711604648,14175707294,0,0,0,0,[115910692, 115910692, 115910692, 115910692, 115910692, 126404937, 126404937, 136554239, 126404937, 126404937, 111074531, 96500784, 126404937, 126404937, 126404937, 126404937, 96500784, 96500784, 96500784, 96500784, 68624796, 104476383, 103676371, 155952515, 170037887],[3381806, 3381806, 3381806, 3381806, 3381806, 3088102, 3088102, 2848847, 3088102, 3088102, 3544897, 4107180, 3088102, 3088102, 3088102, 3088102, 4107180, 4107180, 4107180, 4107180, 5856070, 3774217, 3803975, 2470823, 2236359]⟩,
⟨51784,120429372733,9015057206,0,0,0,0,[100088637, 100088637, 100088637, 100088637, 100088637, 117269396, 117269396, 147813595, 117269396, 117269396, 103046950, 95481128, 117269396, 117269396, 117269396, 117269396, 95481129, 95481129, 95481129, 95481129, 66062201, 103936882, 105495394, 155455478, 170639344],[3955575, 3955575, 3955575, 3955575, 3955575, 3343780, 3343780, 2606303, 3343780, 3343780, 3830571, 4150265, 3343780, 3343780, 3343780, 3343780, 4150265, 4150265, 4150265, 4150265, 6088572, 3792967, 3738801, 2479097, 2227183]⟩,
⟨46746,120429372733,6568070257,0,0,0,0,[132295330, 132295330, 132295330, 132295330, 132295330, 118317253, 118317253, 134485158, 118317253, 118317253, 119387549, 95481128, 135865311, 135865311, 135865311, 135865311, 95481128, 95481128, 95481128, 95481128, 71278510, 103936882, 103342097, 156467226, 169722927],[2942332, 2942332, 2942332, 2942332, 2942332, 3314453, 3314453, 2894264, 3314453, 3314453, 3284499, 4150265, 2863969, 2863969, 2863969, 2863969, 4150265, 4150265, 4150265, 4150265, 5631137, 3792967, 3818100, 2462255, 2241602]⟩,
⟨49416,120429372733,8452878304,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 118317252, 118317253, 134485158, 118317253, 118317253, 106352542, 95481128, 121031224, 121031224, 121031224, 121031224, 95481128, 95481128, 95481128, 95481128, 67117425, 103936882, 103342097, 155660147, 169722927],[3700277, 3700277, 3700277, 3700277, 3700277, 3314453, 3314453, 2894264, 3314453, 3314453, 3709011, 4150265, 3238497, 3238497, 3238497, 3238497, 4150265, 4150265, 4150265, 4150265, 5992833, 3792967, 3818100, 2475690, 2241602]⟩,
⟨48940,121692838066,8889525937,0,0,0,0,[106192024, 106192024, 106192024, 106192024, 106192024, 120793448, 120793448, 134485158, 120793448, 120793448, 106143604, 95481128, 120793448, 120793448, 120793448, 120793448, 95481128, 95481128, 95481128, 95481128, 67050727, 106352061, 103342097, 155647211, 169722927],[3714589, 3714589, 3714589, 3714589, 3714589, 3245152, 3245152, 2894264, 3245152, 3245152, 3716272, 4150265, 3245152, 3245152, 3245152, 3245152, 4150265, 4150265, 4150265, 4150265, 5998884, 3709027, 3818100, 2475905, 2241602]⟩,
⟨54848,120607525971,11147322230,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 134485158, 123422442, 123422442, 110705893, 95481128, 125985420, 125985420, 125985420, 125985420, 95481128, 95481128, 95481128, 95481128, 68507118, 104277431, 103342097, 155929691, 169722927],[3402140, 3402140, 3402140, 3402140, 3402140, 3171574, 3171574, 2894264, 3171574, 3171574, 3557709, 4150265, 3099843, 3099843, 3099843, 3099843, 4150265, 4150265, 4150265, 4150265, 5866747, 3781132, 3818100, 2471203, 2241602]⟩,
⟨50132,120429372733,8571958738,0,0,0,0,[96818088, 96818088, 96818088, 96818088, 96818088, 115381004, 115381004, 156024223, 115381004, 115381004, 101387582, 95481128, 115381004, 115381004, 115381004, 115381004, 95481128, 95481128, 95481128, 95481128, 65532492, 103936882, 106821875, 155352736, 170554310],[4093772, 4093772, 4093772, 4093772, 4093772, 3396630, 3396630, 2469629, 3396630, 3396630, 3900688, 4150265, 3396630, 3396630, 3396630, 3396630, 4150265, 4150265, 4150265, 4150265, 6136962, 3792967, 3692699, 2480807, 2228210]⟩,
⟨72374,131120697878,25977242934,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 139890692, 139890692, 189167503, 139890692, 139890692, 122924732, 122532740, 139890692, 139890692, 139890692, 139890692, 122532740, 122532740, 122532740, 122532740, 72407663, 114219232, 112210432, 156686236, 171657981],[2789300, 2789300, 2789300, 2789300, 2789300, 2775609, 2775609, 2003495, 2775609, 2775609, 3185503, 3196474, 2775609, 2775609, 2775609, 2775609, 3196474, 3196474, 3196474, 3196474, 5541289, 3435602, 3505418, 2458609, 2214886]⟩]
private theorem success : checkAll pk1_26_26_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_26_8_0 lg mn ≤ 116562694331090869 := by decide +kernel
theorem cert : Cert pk1_26_26_8_0 ![5000000000000,1490000000000,0,0] 116562694331090869 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_26_8_0 116562694331090869 ≤ 119104513385287579 := by decide +kernel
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
  | none => ![1448377269395,129741150084,26242384279,382135348]
  | some i => match i.val with
    | 1 => ![440467563418,121600944593,18738339375,406356056]
    | 3 => ![415724972652,121600944593,18738339375,432056320]
    | 4 => ![415724972652,121600944593,18738339375,432056320]
    | 5 => ![1106728727561,119728506154,18708331887,523063209]
    | 7 => ![1293550851461,119728506154,18708331887,523063209]
    | 9 => ![1126814137761,119767419941,18708331887,523063209]
    | 10 => ![1172989062321,119856879392,18708331887,523063209]
    | 12 => ![1010306069395,119728506154,20123631385,558956380]
    | 13 => ![1375532894561,119728506154,18708331887,523063209]
    | 15 => ![1108680326261,119728506154,18708331887,523063209]
    | 16 => ![1090948421601,119728506154,18708331887,523063209]
    | 17 => ![1197915231841,119752800714,18708331887,523063209]
    | 18 => ![1010306069395,119728506154,21744434985,558956380]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121600164590,18737263663,135946600,2862185,100334165,3945200,[67220893, 67220893, 67220893, 67220893, 67220893, 100095183, 100095183, 135353936, 100095183, 100095183, 126398273, 95676211, 143843649, 143843649, 143843649, 143843649, 95676211, 95676211, 95676211, 95676211, 67388104, 127199362, 123599381, 159667295, 175429710],[5983445, 5983445, 5983445, 5983445, 5983445, 3955298, 3955298, 2875194, 3955298, 3955298, 3088289, 4142022, 2688839, 2688839, 2688839, 2688839, 4142022, 4142022, 4142022, 4142022, 5968274, 3065869, 3166622, 2408987, 2169350]⟩,
⟨66736,121600164590,18737263663,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 133496387, 98721512, 98721512, 125191202, 94762528, 142469978, 142469978, 142469978, 142469978, 94762528, 94762528, 94762528, 94762528, 67002779, 127199362, 123599381, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 4013343, 4013343, 2915968, 4013343, 4013343, 3122071, 4180630, 2718992, 2718992, 2718992, 2718992, 4180630, 4180630, 4180630, 4180630, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨66736,121600164590,18737263663,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 133496387, 98721512, 98721512, 125191202, 94762528, 142469978, 142469978, 142469978, 142469978, 94762528, 94762528, 94762528, 94762528, 67002779, 127199362, 123599381, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 4013343, 4013343, 2915968, 4013343, 4013343, 3122071, 4180630, 2718992, 2718992, 2718992, 2718992, 4180630, 4180630, 4180630, 4180630, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨53888,119727726151,10810776181,0,0,0,0,[106416165, 106416165, 106416165, 106416165, 106416165, 122726252, 122726252, 136554239, 122726252, 122726252, 146284644, 107168382, 166474718, 166474718, 166474718, 166474718, 107168382, 107168382, 107168382, 107168382, 73736308, 127199362, 123599381, 160898585, 175429710],[3706799, 3706799, 3706799, 3706799, 3706799, 3191058, 3191058, 2848847, 3191058, 3191058, 2635258, 3680656, 2295671, 2295671, 2295671, 2295671, 3680656, 3680656, 3680656, 3680656, 5435567, 3065869, 3166622, 2388491, 2169350]⟩,
⟨49888,119727726151,8758675583,0,0,0,0,[124379841, 124379841, 124379841, 124379841, 124379841, 122726253, 122726253, 136554239, 122726253, 122726253, 155398813, 107168382, 176846817, 170456466, 170456466, 176846817, 107168382, 107168382, 107168382, 107168382, 76645768, 127199362, 123599381, 161462900, 175429710],[3144779, 3144779, 3144779, 3144779, 3144779, 3191058, 3191058, 2848847, 3191058, 3191058, 2480040, 3680656, 2152241, 2229391, 2229391, 2152241, 3680656, 3680656, 3680656, 3680656, 5223703, 3065869, 3166622, 2379097, 2169350]⟩,
⟨53272,119766639938,11923940638,0,0,0,0,[108347467, 108347467, 108347467, 108347467, 108347467, 123841372, 123841372, 136554239, 123841373, 123841373, 147264522, 107168382, 167589838, 167589838, 167589838, 167589838, 107168382, 107168382, 107168382, 107168382, 74049108, 127199362, 123599381, 160959255, 175429710],[3639677, 3639677, 3639677, 3639677, 3639677, 3159849, 3159849, 2848847, 3159849, 3159849, 2615443, 3680656, 2277109, 2277109, 2277109, 2277109, 3680656, 3680656, 3680656, 3680656, 5410677, 3065869, 3166622, 2387481, 2169350]⟩,
⟨58946,119856099389,14365038003,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 126404937, 126404937, 136554239, 126404937, 126404937, 149517178, 107168382, 170153403, 170153403, 170153403, 170153403, 107168382, 107168382, 107168382, 107168382, 74768209, 127199362, 123599381, 161098731, 175429710],[3485367, 3485367, 3485367, 3485367, 3485367, 3088102, 3088102, 2848847, 3088102, 3088102, 2577945, 3680656, 2234436, 2234436, 2234436, 2234436, 3680656, 3680656, 3680656, 3680656, 5353526, 3065869, 3166622, 2385159, 2169350]⟩,
⟨51784,119727726151,9171609506,0,0,0,0,[97144739, 97144739, 97144739, 97144739, 97144739, 117372997, 117372997, 146887212, 117372997, 117372997, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168382, 107168382, 107168382, 72234675, 127199363, 125268741, 160607330, 176269587],[4079969, 4079969, 4079969, 4079969, 4079969, 3340880, 3340880, 2622031, 3340880, 3340880, 2738514, 3680656, 2384781, 2384781, 2384781, 2384781, 3680656, 3680656, 3680656, 3680656, 5555054, 3065869, 3119901, 2393339, 2159210]⟩,
⟨46746,119727726151,6719338410,0,0,0,0,[132262741, 132262741, 132262741, 132262741, 132262741, 122726252, 122726252, 136554239, 122726252, 122726252, 159398333, 107168382, 170456466, 170456466, 181398347, 181398347, 107168382, 107168382, 107168382, 107168382, 77922510, 127199362, 123599381, 161710535, 175429710],[2943048, 2943048, 2943048, 2943048, 2943048, 3191058, 3191058, 2848847, 3191058, 3191058, 2413464, 3680656, 2229391, 2229391, 2097291, 2097291, 3680656, 3680656, 3680656, 3680656, 5135423, 3065869, 3166622, 2374975, 2169350]⟩,
⟨49416,119727726151,8604012346,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 122726252, 122726252, 136554239, 122726252, 122726252, 146379860, 107168382, 166583076, 166583076, 166583076, 166583076, 107168382, 107168382, 107168382, 107168382, 73766703, 127199362, 123599381, 160904480, 175429710],[3700277, 3700277, 3700277, 3700277, 3700277, 3191058, 3191058, 2848847, 3191058, 3191058, 2633168, 3680656, 2293867, 2293867, 2293867, 2293867, 3680656, 3680656, 3680656, 3680656, 5433148, 3065869, 3166622, 2388393, 2169350]⟩,
⟨48940,119727726151,9298290865,0,0,0,0,[104898824, 104898824, 104898824, 104898824, 104898824, 121850151, 121850151, 136554239, 121850151, 121850151, 145514796, 107168382, 165598617, 165598617, 165598617, 165598617, 107168382, 107168382, 107168382, 107168382, 73490554, 127199362, 123599381, 160850919, 175429710],[3759535, 3759535, 3759535, 3759535, 3759535, 3215578, 3215578, 2848847, 3215578, 3215578, 2652156, 3680656, 2310255, 2310255, 2310255, 2310255, 3680656, 3680656, 3680656, 3680656, 5455122, 3065869, 3166622, 2389284, 2169350]⟩,
⟨54848,119752020711,11337910177,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 136554239, 123422442, 123422442, 150733211, 107168382, 170456466, 171537273, 171537273, 171537273, 107168382, 107168382, 107168382, 107168382, 75156396, 127199362, 123599381, 161174023, 175429710],[3402140, 3402140, 3402140, 3402140, 3402140, 3171574, 3171574, 2848847, 3171574, 3171574, 2557703, 3680656, 2229391, 2216343, 2216343, 2216343, 3680656, 3680656, 3680656, 3680656, 5326685, 3065869, 3166622, 2383906, 2169350]⟩,
⟨50132,119727726151,8724993758,0,0,0,0,[97144739, 97144739, 97144739, 97144739, 97144739, 117372997, 117372997, 158717900, 117372997, 117372997, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168382, 107168382, 107168382, 72234675, 127199362, 127180066, 160607330, 176269587],[4079969, 4079969, 4079969, 4079969, 4079969, 3340880, 3340880, 2424791, 3340880, 3340880, 2738514, 3680656, 2384781, 2384781, 2384781, 2384781, 3680656, 3680656, 3680656, 3680656, 5555054, 3065869, 3066409, 2393339, 2159210]⟩,
⟨72374,129740370081,26241225842,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 141694079, 141694079, 191305091, 141694079, 141694079, 162952050, 123345315, 185442545, 185442545, 185442545, 185442545, 123345315, 123345315, 123345315, 123345315, 79056941, 136302356, 132444742, 161930568, 177364765],[2789300, 2789300, 2789300, 2789300, 2789300, 2736024, 2736024, 1977689, 2736024, 2736024, 2354309, 3173732, 2048466, 2048466, 2048466, 2048466, 3173732, 3173732, 3173732, 3173732, 5056984, 2854376, 2939053, 2371313, 2145988]⟩]
private theorem success : checkAll pk1_26_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_26_2_0_0 lg mn ≤ 122668574294199695 := by decide +kernel
theorem cert : Cert pk1_26_2_0_0 ![5000000000000,1490000000000,0,0] 122668574294199695 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_26_2_0_0 122668574294199695 ≤ 125210393348396405 := by decide +kernel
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
  | none => ![1448377390562,128572618254,26465861943,382135538]
  | some i => match i.val with
    | 1 => ![440467374900,121600944593,18738339375,406356056]
    | 3 => ![415725093819,121600944593,18738339375,432056320]
    | 4 => ![415725093819,121600944593,18738339375,432056320]
    | 5 => ![1106728539043,119728506154,18708332159,507832090]
    | 7 => ![1293550994003,119728506154,18708332159,486892549]
    | 9 => ![1126814280303,119767419941,18708332159,498636376]
    | 10 => ![1172989204863,119856879392,18708332159,486892549]
    | 12 => ![1010305790562,119728506154,20123648677,558956380]
    | 13 => ![1375533037103,119728506154,18708332159,486892549]
    | 15 => ![1108680468803,119728506154,18708332159,506938576]
    | 16 => ![1090948233083,119728506154,18708332159,515056922]
    | 17 => ![1197915374383,119752800714,18708332159,486892549]
    | 18 => ![1010305790562,119728506154,20131597829,558956380]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121600164590,18737263663,135946600,2862185,100334165,3945200,[67220893, 67220893, 67220893, 67220893, 67220893, 100095183, 100095183, 135353936, 100095183, 100095183, 169402842, 104761342, 192783669, 192783669, 192783669, 192783669, 104761342, 104761342, 104761342, 104761342, 70722064, 143815982, 139745719, 166528777, 182896826],[5983445, 5983445, 5983445, 5983445, 5983445, 3955298, 3955298, 2875194, 3955298, 3955298, 2246930, 3764313, 1959838, 1959838, 1959838, 1959838, 3764313, 3764313, 3764313, 3764313, 5675414, 2689447, 2778791, 2294771, 2079200]⟩,
⟨66736,121600164590,18737263663,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 133496387, 98721512, 98721512, 168195770, 104014871, 191409999, 191409999, 191409999, 191409999, 104014871, 104014871, 104014871, 104014871, 70336738, 143815982, 139745719, 166454040, 182896826],[6207840, 6207840, 6207840, 6207840, 6207840, 4013343, 4013343, 2915968, 4013343, 4013343, 2267023, 3790257, 1976422, 1976422, 1976422, 1976422, 3790257, 3790257, 3790257, 3790257, 5706075, 2689447, 2778791, 2296015, 2079200]⟩,
⟨66736,121600164590,18737263663,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 133496387, 98721512, 98721512, 168195770, 104014871, 191409999, 191409999, 191409999, 191409999, 104014871, 104014871, 104014871, 104014871, 70336738, 143815982, 139745719, 166454040, 182896826],[6207840, 6207840, 6207840, 6207840, 6207840, 4013343, 4013343, 2915968, 4013343, 4013343, 2267023, 3790257, 1976422, 1976422, 1976422, 1976422, 3790257, 3790257, 3790257, 3790257, 5706075, 2689447, 2778791, 2296015, 2079200]⟩,
⟨53888,119727726151,10810776181,0,0,0,0,[106416165, 106416165, 106416165, 106416165, 106416165, 122726252, 122726252, 136554239, 122726253, 122726252, 189289213, 114150348, 170456466, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 77070268, 143815982, 139745719, 167760067, 182896826],[3706799, 3706799, 3706799, 3706799, 3706799, 3191058, 3191058, 2848847, 3191058, 3191058, 2002026, 3437996, 2229391, 1742805, 1742805, 2229391, 3437996, 3437996, 3437996, 3437996, 5194351, 2689447, 2778791, 2274275, 2079200]⟩,
⟨49888,119727726151,8758675583,0,0,0,0,[124379841, 124379841, 124379841, 124379841, 124379841, 122726253, 122726253, 136554239, 122726253, 122726253, 198403381, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 79979728, 143815982, 139745719, 168324383, 182896826],[3144779, 3144779, 3144779, 3144779, 3144779, 3191058, 3191058, 2848847, 3191058, 3191058, 1891992, 3437996, 1742805, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 4993178, 2689447, 2778791, 2264882, 2079200]⟩,
⟨53272,119766639938,11923940638,0,0,0,0,[108347467, 108347467, 108347467, 108347467, 108347467, 123841372, 123841372, 136554239, 123841373, 123841372, 190269091, 114150348, 170456466, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 77383068, 143815982, 139745719, 167820738, 182896826],[3639677, 3639677, 3639677, 3639677, 3639677, 3159849, 3159849, 2848847, 3159849, 3159849, 1990196, 3437996, 2229391, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 5172723, 2689447, 2778791, 2273265, 2079200]⟩,
⟨58946,119856099389,14365038003,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 126404937, 126404937, 136554239, 126404937, 126404937, 170456466, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 78102169, 143815982, 139745719, 167960214, 182896826],[3485367, 3485367, 3485367, 3485367, 3485367, 3088102, 3088102, 2848847, 3088102, 3088102, 2229391, 3437996, 1742805, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 5123001, 2689447, 2778791, 2270944, 2079200]⟩,
⟨51784,119727726151,9171609506,0,0,0,0,[97144739, 97144739, 97144739, 97144739, 97144739, 117372997, 117372997, 146887212, 117372997, 117372997, 184585201, 114150348, 210061484, 210061484, 170456466, 210061484, 114150348, 114150348, 114150348, 114150348, 75568635, 143815983, 141415079, 167468812, 183736702],[4079969, 4079969, 4079969, 4079969, 4079969, 3340880, 3340880, 2622031, 3340880, 3340880, 2058817, 3437996, 1778662, 1778662, 2229391, 1778662, 3437996, 3437996, 3437996, 3437996, 5298181, 2689446, 2742148, 2279124, 2069061]⟩,
⟨46746,119727726151,6719338410,0,0,0,0,[132262741, 132262741, 132262741, 132262741, 132262741, 122726253, 122726253, 136554239, 122726253, 122726253, 202402902, 114150348, 214417546, 170456466, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 81256470, 143815982, 139745719, 168572018, 182896826],[2943048, 2943048, 2943048, 2943048, 2943048, 3191058, 3191058, 2848847, 3191058, 3191058, 1843706, 3437996, 1742805, 2229391, 1742805, 2229391, 3437996, 3437996, 3437996, 3437996, 4913163, 2689447, 2778791, 2260760, 2079200]⟩,
⟨49416,119727726151,8604012346,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 122726253, 122726253, 136554239, 122726253, 122726253, 189384429, 114150348, 170456466, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 77100663, 143815982, 139745719, 167765963, 182896826],[3700277, 3700277, 3700277, 3700277, 3700277, 3191058, 3191058, 2848847, 3191058, 3191058, 2000877, 3437996, 2229391, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 5192250, 2689447, 2778791, 2274177, 2079200]⟩,
⟨48940,119727726151,9298290865,0,0,0,0,[104898824, 104898824, 104898824, 104898824, 104898824, 121850151, 121850151, 136554239, 121850151, 121850151, 188519365, 114150348, 170456466, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 76824514, 143815982, 139745719, 167712401, 182896826],[3759535, 3759535, 3759535, 3759535, 3759535, 3215578, 3215578, 2848847, 3215578, 3215578, 2011320, 3437996, 2229391, 1742805, 1742805, 2229391, 3437996, 3437996, 3437996, 3437996, 5211344, 2689447, 2778791, 2275069, 2079200]⟩,
⟨54848,119752020711,11337910177,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 136554239, 123422442, 123422442, 170456466, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 78490356, 143815982, 139745719, 168035506, 182896826],[3402140, 3402140, 3402140, 3402140, 3402140, 3171574, 3171574, 2848847, 3171574, 3171574, 2229391, 3437996, 1742805, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 5096160, 2689447, 2778791, 2269690, 2079200]⟩,
⟨50132,119727726151,8724993758,0,0,0,0,[97144739, 97144739, 97144739, 97144739, 97144739, 117372997, 117372997, 146945236, 117372997, 117372997, 170456466, 114150348, 210061484, 210061484, 210061484, 210061484, 114150348, 114150348, 114150348, 114150348, 75568635, 143815983, 141424453, 167468812, 183736702],[4079969, 4079969, 4079969, 4079969, 4079969, 3340880, 3340880, 2620757, 3340880, 3340880, 2229391, 3437996, 1778662, 1778662, 1778662, 1778662, 3437996, 3437996, 3437996, 3437996, 5298181, 2689446, 2741942, 2279124, 2069061]⟩,
⟨72374,128571838251,26464703506,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 141694079, 141694079, 191606137, 141694079, 141694079, 170456466, 127366765, 234382566, 234382566, 234382566, 170456466, 127366765, 127366765, 127366765, 127366765, 82390901, 151608410, 148854615, 168792051, 184831881],[2789300, 2789300, 2789300, 2789300, 2789300, 2736024, 2736024, 1974054, 2736024, 2736024, 2229391, 3061184, 1578463, 1578463, 1578463, 2229391, 3061184, 3061184, 3061184, 3061184, 4845721, 2543135, 2588974, 2257097, 2055839]⟩]
private theorem success : checkAll pk1_2_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_2_2_0_0 lg mn ≤ 127978778613797840 := by decide +kernel
theorem cert : Cert pk1_2_2_0_0 ![5000000000000,1490000000000,0,0] 127978778613797840 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_2_2_0_0 127978778613797840 ≤ 130520597667994550 := by decide +kernel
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
  | none => ![942322088263,121003981784,21211537165,461680730]
  | some i => match i.val with
    | 1 => ![440467374901,124239956609,18142761623,406356056]
    | 3 => ![415725093820,124239956609,18142761623,431393508]
    | 4 => ![415725093820,124239956609,18142761623,431393508]
    | 5 => ![757043947824,120310328993,18112754407,581668377]
    | 7 => ![990685570104,120310328993,18112754407,529064506]
    | 9 => ![742028721524,120360829256,18112754407,594489933]
    | 10 => ![828643949324,120431347828,18112754407,529103395]
    | 12 => ![663453288263,120310328993,18589748749,667799455]
    | 13 => ![1054245779504,120310328993,18112754407,529064506]
    | 15 => ![853301629184,120310328993,18112754407,529064506]
    | 16 => ![663453285824,120310328993,18112754407,667799455]
    | 17 => ![835221780464,120327269151,18112754407,529064506]
    | 18 => ![663453288263,120310328993,20131597613,667799455]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124239176606,18141685911,135946600,2862185,100334165,3945200,[61152837, 61152837, 61152837, 61152837, 61152837, 106664081, 106664081, 132206956, 106664081, 106664081, 176383678, 109078400, 200727994, 200727994, 200727994, 200727994, 109078400, 109078400, 109078400, 109078400, 70722064, 143815982, 139745719, 166528777, 182896826],[6594058, 6594058, 6594058, 6594058, 6594058, 3698183, 3698183, 2944272, 3698183, 3698183, 2157833, 3614273, 1863927, 1863927, 1863927, 1863927, 3614273, 3614273, 3614273, 3614273, 5675414, 2689447, 2778791, 2294771, 2079200]⟩,
⟨66736,124239176606,18141685911,128310011,3034785,94698049,4183354,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 175176606, 108331928, 199354323, 199354323, 199354323, 199354323, 108331928, 108331928, 108331928, 108331928, 70336738, 143815982, 139745719, 166454040, 182896826],[6949780, 6949780, 6949780, 6949780, 6949780, 3745925, 3745925, 2944272, 3745925, 3745925, 2172406, 3640217, 1880511, 1880511, 1880511, 1880511, 3640217, 3640217, 3640217, 3640217, 5706075, 2689447, 2778791, 2296015, 2079200]⟩,
⟨66736,124239176606,18141685911,128310011,3034785,94698049,4183354,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 175176606, 108331928, 199354323, 199354323, 199354323, 199354323, 108331928, 108331928, 108331928, 108331928, 70336738, 143815982, 139745719, 166454040, 182896826],[6949780, 6949780, 6949780, 6949780, 6949780, 3745925, 3745925, 2944272, 3745925, 3745925, 2172406, 3640217, 1880511, 1880511, 1880511, 1880511, 3640217, 3640217, 3640217, 3640217, 5706075, 2689447, 2778791, 2296015, 2079200]⟩,
⟨53888,120309548990,10681707891,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 118912827, 118912828, 132206956, 118912828, 118912828, 189151046, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 74797713, 143815982, 139745719, 167319285, 182896826],[4245750, 4245750, 4245750, 4245750, 4245750, 3297785, 3297785, 2944272, 3297785, 3297785, 2003694, 3437996, 1742805, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 5351486, 2689447, 2778791, 2281613, 2079200]⟩,
⟨49888,120309548990,8632624748,0,0,0,0,[122306794, 122306794, 122306794, 122306794, 122306794, 118912828, 118912828, 132206956, 118912828, 118912828, 170456466, 114150348, 214417546, 170456466, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 78436309, 143815982, 139745719, 168025023, 182896826],[3202798, 3202798, 3202798, 3202798, 3202798, 3297785, 3297785, 2944272, 3297785, 3297785, 2229391, 3437996, 1742805, 2229391, 1742805, 2229391, 3437996, 3437996, 3437996, 3437996, 5099897, 2689447, 2778791, 2269865, 2079200]⟩,
⟨53272,120360049253,11798842295,0,0,0,0,[91608441, 91608441, 91608441, 91608441, 91608441, 120359971, 120359971, 132206956, 120359971, 120359971, 188418529, 114150348, 214417546, 170456466, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 74563876, 143815982, 139745719, 167273930, 182896826],[4339338, 4339338, 4339338, 4339338, 4339338, 3257283, 3257283, 2944272, 3257283, 3257283, 2012538, 3437996, 1742805, 2229391, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 5369717, 2689447, 2778791, 2282368, 2079200]⟩,
⟨58946,120430567825,14237903172,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 122380763, 122380764, 132206956, 122380764, 122380764, 192644069, 114150348, 214417546, 214417546, 170456466, 214417546, 114150348, 114150348, 114150348, 114150348, 75912769, 143815982, 139745719, 167535560, 182896826],[3862064, 3862064, 3862064, 3862064, 3862064, 3200727, 3200727, 2944272, 3200727, 3200727, 1961523, 3437996, 1742805, 1742805, 2229391, 1742805, 3437996, 3437996, 3437996, 3437996, 5274386, 2689447, 2778791, 2278012, 2079200]⟩,
⟨51784,120309548990,9041792436,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 135690864, 115997570, 115997570, 170456466, 114150348, 210061484, 170456466, 170456466, 210061484, 114150348, 114150348, 114150348, 114150348, 73340186, 143815982, 140308567, 167036585, 183378969],[4874444, 4874444, 4874444, 4874444, 4874444, 3379374, 3379374, 2867798, 3379374, 3379374, 2229391, 3437996, 1778662, 2229391, 2229391, 1778662, 3437996, 3437996, 3437996, 3437996, 5467087, 2689447, 2766437, 2286318, 2073380]⟩,
⟨46746,120309548990,6593903086,0,0,0,0,[130153744, 130153744, 130153744, 130153744, 130153744, 118912828, 118912828, 132206956, 118912828, 118912828, 192964961, 114150348, 214417546, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 79426159, 143815982, 139745719, 168217013, 182896826],[2989342, 2989342, 2989342, 2989342, 2989342, 3297785, 3297785, 2944272, 3297785, 3297785, 1957649, 3437996, 1742805, 1742805, 1742805, 2229391, 3437996, 3437996, 3437996, 3437996, 5031454, 2689447, 2778791, 2266669, 2079200]⟩,
⟨49416,120309548990,8478688230,0,0,0,0,[105345816, 105345816, 105345816, 105345816, 105345816, 118912828, 118912828, 132206956, 118912828, 118912828, 170456466, 114150348, 214417546, 214417546, 170456466, 214417546, 114150348, 114150348, 114150348, 114150348, 76296772, 143815982, 139745719, 167610041, 182896826],[3744000, 3744000, 3744000, 3744000, 3744000, 3297785, 3297785, 2944272, 3297785, 3297785, 2229391, 3437996, 1742805, 1742805, 2229391, 1742805, 3437996, 3437996, 3437996, 3437996, 5247834, 2689447, 2778791, 2276773, 2079200]⟩,
⟨48940,120309548990,9177265304,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 132206956, 115997570, 115997570, 184585201, 114150348, 210061484, 210061484, 210061484, 210061484, 114150348, 114150348, 114150348, 114150348, 73340186, 143815982, 139745719, 167036585, 182896826],[4874444, 4874444, 4874444, 4874444, 4874444, 3379374, 3379374, 2944272, 3379374, 3379374, 2058817, 3437996, 1778662, 1778662, 1778662, 1778662, 3437996, 3437996, 3437996, 3437996, 5467087, 2689447, 2778791, 2286318, 2079200]⟩,
⟨54848,120326489148,11209931116,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 119398267, 119398268, 132206956, 119398268, 119398268, 192964961, 114150348, 170456466, 170456466, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 76015205, 143815982, 139745719, 167555429, 182896826],[3827750, 3827750, 3827750, 3827750, 3827750, 3284199, 3284199, 2944272, 3284199, 3284199, 1957649, 3437996, 2229391, 2229391, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 5267303, 2689447, 2778791, 2277682, 2079200]⟩,
⟨50132,120309548990,8598093304,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 146945236, 115997570, 115997570, 184585201, 114150348, 210061484, 210061484, 210061484, 170456466, 114150348, 114150348, 114150348, 114150348, 73340186, 143815982, 142126785, 167036585, 183378969],[4874444, 4874444, 4874444, 4874444, 4874444, 3379374, 3379374, 2620757, 3379374, 3379374, 2058817, 3437996, 1778662, 1778662, 1778662, 2229391, 3437996, 3437996, 3437996, 3437996, 5467087, 2689447, 2726526, 2286318, 2073380]⟩,
⟨63174,121003201781,21210429328,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 131479951, 131479951, 154614204, 131479951, 131479951, 170456466, 122563691, 225543865, 225543865, 170456466, 225543865, 122563691, 122563691, 122563691, 122563691, 77683123, 144662271, 143365758, 167878936, 184076141],[3369903, 3369903, 3369903, 3369903, 3369903, 2960231, 2960231, 2493100, 2960231, 2960231, 2229391, 3195608, 1651218, 1651218, 2229391, 1651218, 3195608, 3195608, 3195608, 3195608, 5151976, 2670870, 2699329, 2272297, 2064963]⟩]
private theorem success : checkAll pk1_2_2_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_2_2_2_0 lg mn ≤ 120041254870925553 := by decide +kernel
theorem cert : Cert pk1_2_2_2_0 ![5000000000000,1490000000000,0,0] 120041254870925553 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_2_2_2_0 120041254870925553 ≤ 122475234055060163 := by decide +kernel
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
  | none => ![1448377269396,119191979564,28259876589,382135388]
  | some i => match i.val with
    | 1 => ![440467563419,128372963888,17210015895,406356056]
    | 3 => ![415724972653,128372963888,17210015895,432056320]
    | 4 => ![415724972653,128372963888,17210015895,432056320]
    | 5 => ![1118581337682,112332060482,17180008407,598264225]
    | 7 => ![1263110877642,112332060482,17180008407,598264225]
    | 9 => ![1135074084762,112359905515,17180008407,598264225]
    | 10 => ![1172989062322,112514522647,17180008407,598264225]
    | 12 => ![1045070126802,112332060482,18527789761,598261484]
    | 13 => ![1377360345762,112332060482,17180008407,598264225]
    | 15 => ![1108680326262,112332060482,17180008407,598264225]
    | 16 => ![1163461486582,112433951697,17180008407,598264225]
    | 17 => ![1197915231842,112349444625,17180008407,598264225]
    | 18 => ![1067604469396,112565658240,20325024001,538604444]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128372183885,17208940183,135946600,2862185,100334165,3945200,[67220893, 67220893, 67220893, 67220893, 67220893, 84037095, 84037095, 93311459, 84037095, 84037095, 94717737, 86721645, 131272764, 131272764, 131272764, 131272764, 86721645, 86721645, 86721645, 86721645, 64796372, 119449475, 116068829, 159667295, 175429710],[5983445, 5983445, 5983445, 5983445, 5983445, 4747855, 4747855, 4253358, 4747855, 4747855, 4182522, 4588260, 2964778, 2964778, 2964778, 2964778, 4588260, 4588260, 4588260, 4588260, 6212502, 3282766, 3377380, 2408987, 2169350]⟩,
⟨66736,128372183885,17208940183,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449474, 116068829, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 4847310, 4847310, 4347140, 4847310, 4847310, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨66736,128372183885,17208940183,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449474, 116068829, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 4847310, 4847310, 4347140, 4847310, 4847310, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨53888,112331280479,12451561890,0,0,0,0,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 124804219, 112399742, 112399742, 115182346, 98102844, 159635411, 159635411, 159635411, 159635411, 98102844, 98102844, 98102844, 98102844, 71329163, 119449475, 116068829, 160934387, 175429710],[3667189, 3667189, 3667189, 3667189, 3667189, 3498839, 3498839, 3132902, 3498839, 3498839, 3402190, 4039485, 2409518, 2409518, 2409518, 2409518, 4039485, 4039485, 4039485, 4039485, 5627106, 3282766, 3377380, 2387895, 2169350]⟩,
⟨49888,112331280479,10361101764,0,0,0,0,[121452922, 121452922, 121452922, 121452922, 121452922, 112399742, 112399742, 125398593, 112399742, 112399742, 122233256, 98102844, 169407524, 169407524, 169407524, 169407524, 98102844, 98102844, 98102844, 98102844, 73579981, 119449475, 116068829, 161370953, 175429710],[3226695, 3226695, 3226695, 3226695, 3226695, 3498839, 3498839, 3116267, 3498839, 3498839, 3204856, 4039485, 2246852, 2246852, 2246852, 2246852, 4039485, 4039485, 4039485, 4039485, 5448006, 3282766, 3377380, 2380628, 2169350]⟩,
⟨53272,112359125512,13485540288,0,0,0,0,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 125398593, 113514862, 113514862, 115986943, 98102844, 160750531, 160750531, 160750531, 160750531, 98102844, 98102844, 98102844, 98102844, 71586010, 119449475, 116068829, 160984205, 175429710],[3612074, 3612074, 3612074, 3612074, 3612074, 3460083, 3460083, 3116267, 3460083, 3460083, 3379672, 4039485, 2390956, 2390956, 2390956, 2390956, 4039485, 4039485, 4039485, 4039485, 5606669, 3282766, 3377380, 2387066, 2169350]⟩,
⟨58946,112513742644,15989965019,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 125398593, 116078427, 116078427, 117836642, 98102844, 163314096, 163314096, 163314096, 163314096, 98102844, 98102844, 98102844, 98102844, 72176477, 119449475, 116068829, 161098731, 175429710],[3485367, 3485367, 3485367, 3485367, 3485367, 3377111, 3377111, 3116267, 3377111, 3377111, 3327904, 4039485, 2348283, 2348283, 2348283, 2348283, 4039485, 4039485, 4039485, 4039485, 5559685, 3282766, 3377380, 2385159, 2169350]⟩,
⟨51784,112331280479,10821914099,0,0,0,0,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 111596082, 98102844, 154665077, 154665077, 154665077, 154665077, 98102844, 98102844, 98102844, 98102844, 70184342, 119449474, 117658569, 160712339, 176356497],[3938723, 3938723, 3938723, 3938723, 3938723, 3671584, 3671584, 3287359, 3671584, 3671584, 3526770, 4039485, 2492253, 2492253, 2492253, 2492253, 4039485, 4039485, 4039485, 4039485, 5718201, 3282766, 3332888, 2391591, 2158161]⟩,
⟨46746,112331280479,8313939889,0,0,0,0,[125398593, 125398593, 125398593, 125398593, 125398593, 112399742, 112399742, 125398593, 112399742, 112399742, 127806945, 98102844, 177132302, 177132302, 177132302, 177132302, 98102844, 98102844, 98102844, 98102844, 75359236, 119449474, 116068829, 161716055, 175429710],[3116267, 3116267, 3116267, 3116267, 3116267, 3498839, 3498839, 3116267, 3498839, 3498839, 3048864, 4039485, 2148795, 2148795, 2148795, 2148795, 4039485, 4039485, 4039485, 4039485, 5312660, 3282766, 3377380, 2374883, 2169350]⟩,
⟨49416,112331280479,10197200090,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 124060902, 111730305, 111730305, 114699324, 98102844, 158965974, 158965974, 158965974, 158965974, 98102844, 98102844, 98102844, 98102844, 71174971, 119449475, 116068829, 160904480, 175429710],[3700277, 3700277, 3700277, 3700277, 3700277, 3522105, 3522105, 3153705, 3522105, 3522105, 3418916, 4039485, 2420661, 2420661, 2420661, 2420661, 4039485, 4039485, 4039485, 4039485, 5639376, 3282766, 3377380, 2388393, 2169350]⟩,
⟨48940,112433171694,10815638555,0,0,0,0,[111871235, 111871235, 111871235, 111871235, 111871235, 115434225, 115434225, 125398593, 115434225, 115434225, 117371828, 98102844, 162669894, 162669894, 162669894, 162669894, 98102844, 98102844, 98102844, 98102844, 72028098, 119449475, 116068829, 161069952, 175429710],[3517207, 3517207, 3517207, 3517207, 3517207, 3395141, 3395141, 3116267, 3395141, 3395141, 3340913, 4039485, 2359006, 2359006, 2359006, 2359006, 4039485, 4039485, 4039485, 4039485, 5571491, 3282766, 3377380, 2385638, 2169350]⟩,
⟨54848,112348664622,12987216736,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095932, 125398593, 113095932, 113095932, 119052676, 98102844, 164999442, 164999442, 164999442, 164999442, 98102844, 98102844, 98102844, 98102844, 72564664, 119449474, 116068829, 161174023, 175429710],[3402140, 3402140, 3402140, 3402140, 3402140, 3474643, 3474643, 3116267, 3474643, 3474643, 3293871, 4039485, 2320228, 2320228, 2320228, 2320228, 4039485, 4039485, 4039485, 4039485, 5528796, 3282766, 3377380, 2383906, 2169350]⟩,
⟨50132,112564878237,10287271130,0,0,0,0,[102654210, 102654210, 102654210, 102654210, 102654210, 108953018, 108953018, 120977112, 108953018, 108953018, 112695418, 103181646, 156188687, 156188687, 156188687, 156188687, 103181646, 103181646, 103181646, 103181646, 70535276, 119777949, 119777949, 160780406, 176412833],[3847167, 3847167, 3847167, 3847167, 3847167, 3618630, 3618630, 3240011, 3618630, 3618630, 3488563, 3824880, 2466892, 2466892, 2466892, 2466892, 3824880, 3824880, 3824880, 3824880, 5690277, 3273573, 3273573, 2390458, 2157481]⟩,
⟨72374,119191199561,28258718152,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 134698307, 134698307, 149563661, 134698307, 134698307, 131271514, 120189544, 181933976, 181933976, 181933976, 181933976, 120189544, 120189544, 120189544, 120189544, 76465209, 128913927, 129095577, 161930568, 177364765],[2789300, 2789300, 2789300, 2789300, 2789300, 2889586, 2889586, 2577171, 2889586, 2889586, 2964806, 3262053, 2090825, 2090825, 2090825, 2090825, 3262053, 3262053, 3262053, 3262053, 5236188, 3017883, 3012799, 2371313, 2145988]⟩]
private theorem success : checkAll pk1_30_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_10_0_0 lg mn ≤ 118857073427230939 := by decide +kernel
theorem cert : Cert pk1_30_10_0_0 ![5000000000000,1490000000000,0,0] 118857073427230939 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_10_0_0 118857073427230939 ≤ 121398892481427649 := by decide +kernel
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
  | none => ![942321967096,116460771943,22087021752,461680884]
  | some i => match i.val with
    | 1 => ![440467563419,131011975903,16614438143,406356056]
    | 3 => ![415724972653,131011975903,16614438143,431393508]
    | 4 => ![415724972653,131011975903,16614438143,431393508]
    | 5 => ![757044136342,112236837597,16584430653,642182180]
    | 7 => ![980922137102,112190095337,16584430653,642182180]
    | 9 => ![777857547482,112272973414,16584430653,642182180]
    | 10 => ![828644137842,112323433471,16584430653,642182180]
    | 12 => ![699715469322,112190095337,16584430653,642182180]
    | 13 => ![1017902532282,112190095337,16584430653,642182180]
    | 15 => ![823028367062,112190095337,16584430653,642182180]
    | 16 => ![681940195802,112207678661,16584430653,649210747]
    | 17 => ![835221637922,112248959245,16584430653,642182180]
    | 18 => ![686719167096,112190095337,17070707853,644405746]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,131011195900,16613362431,135946600,2862185,100334165,3945200,[61152837, 61152837, 61152837, 61152837, 61152837, 90931436, 90931436, 100966662, 90931436, 90931436, 66712717, 80791520, 92459585, 92459585, 92459585, 92459585, 80791520, 80791520, 80791520, 80791520, 60738826, 107646313, 109816476, 159667295, 175429710],[6594058, 6594058, 6594058, 6594058, 6594058, 4373518, 4373518, 3918474, 4373518, 4373518, 6029552, 4940804, 4296367, 4296367, 4296367, 4296367, 4940804, 4940804, 4940804, 4940804, 6641769, 3664045, 3588621, 2408987, 2169350]⟩,
⟨66736,131011195900,16613362431,128310011,3034785,94698049,4183354,[58098201, 58098201, 58098201, 58098201, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353501, 107343770, 109816476, 159592557, 175429710],[6949780, 6949780, 6949780, 6949780, 6949780, 4457978, 4457978, 3996965, 4457978, 4457978, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3674560, 3588621, 2410231, 2169350]⟩,
⟨66736,131011195900,16613362431,128310011,3034785,94698049,4183354,[58098201, 58098201, 58098201, 58098201, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 107343770, 109816476, 159592557, 175429710],[6949780, 6949780, 6949780, 6949780, 6949780, 4457978, 4457978, 3996965, 4457978, 4457978, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3674560, 3588621, 2410231, 2169350]⟩,
⟨53888,112236057594,12472685597,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 108586317, 108586318, 120614223, 108586318, 108586318, 79480085, 91816082, 110154346, 110154346, 110154346, 110154346, 91816082, 91816082, 91816082, 91816082, 64814475, 110112971, 109816476, 160457803, 175429710],[4245750, 4245750, 4245750, 4245750, 4245750, 3631375, 3631375, 3250168, 3631375, 3631375, 5027726, 4328855, 3576878, 3576878, 3576878, 3576878, 4328855, 4328855, 4328855, 4328855, 6210644, 3578316, 3588621, 2395828, 2169350]⟩,
⟨49888,112189315334,10391858249,0,0,0,0,[121051310, 121051310, 121051310, 121051310, 121051310, 106714413, 106714413, 121051310, 106714413, 106714413, 90402036, 91816082, 125291476, 125291476, 125291476, 125291476, 91816082, 91816082, 91816082, 91816082, 68301022, 109816476, 109816476, 161134049, 175429710],[3237935, 3237935, 3237935, 3237935, 3237935, 3696434, 3696434, 3237935, 3696434, 3696434, 4400245, 4328855, 3119265, 3119265, 3119265, 3119265, 4328855, 4328855, 4328855, 4328855, 5885446, 3588621, 3588621, 2384571, 2169350]⟩,
⟨53272,112272193411,13503866697,0,0,0,0,[96031722, 96031722, 96031722, 96031722, 96031722, 110033461, 110033461, 121051310, 110033461, 110033461, 80495474, 91816083, 111561611, 111561611, 111561611, 111561611, 91816083, 91816083, 91816083, 91816083, 65138611, 110342187, 109816476, 160520672, 175429710],[4127000, 4127000, 4127000, 4127000, 4127000, 3581079, 3581079, 3237935, 3581079, 3581079, 4958404, 4328855, 3527968, 3527968, 3527968, 3527968, 4328855, 4328855, 4328855, 4328855, 6177382, 3570350, 3588621, 2394782, 2169350]⟩,
⟨58946,112322653468,16032254706,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 112054253, 112054253, 121051310, 112054253, 112054253, 82973108, 91816082, 114995454, 114995454, 114995454, 114995454, 91816082, 91816082, 91816082, 91816082, 65929531, 110662265, 109816476, 160674078, 175429710],[3862064, 3862064, 3862064, 3862064, 3862064, 3510846, 3510846, 3237935, 3510846, 3510846, 4811109, 4328855, 3408624, 3408624, 3408624, 3408624, 4328855, 4328855, 4328855, 4328855, 6100610, 3559225, 3588621, 2392228, 2169350]⟩,
⟨51784,112189315334,10853589547,0,0,0,0,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 76683307, 91816082, 106278189, 106278189, 106278189, 106278189, 91816083, 91816082, 91816083, 91816083, 63921676, 109816476, 109816476, 160284636, 175429710],[4608298, 4608298, 4608298, 4608298, 4608298, 3764706, 3764706, 3370622, 3764706, 3764706, 5221108, 4328855, 3711595, 3711595, 3711595, 3711595, 4328855, 4328855, 4328855, 4328855, 6302263, 3588621, 3588621, 2398711, 2169350]⟩,
⟨46746,112189315334,8344546188,0,0,0,0,[121051310, 121051310, 121051310, 121051310, 121051310, 106714414, 106714413, 121051310, 106714413, 106714413, 92206133, 91816083, 127791839, 127791839, 127791839, 127791839, 91816083, 91816083, 91816083, 91816083, 68876932, 109816476, 109816476, 161245752, 175429710],[3237935, 3237935, 3237935, 3237935, 3237935, 3696434, 3696434, 3237935, 3696434, 3696434, 4309163, 4328855, 3049287, 3049287, 3049287, 3049287, 4328855, 4328855, 4328855, 4328855, 5833194, 3588621, 3588621, 2382712, 2169350]⟩,
⟨49416,112189315334,10227779254,0,0,0,0,[101608375, 101608375, 101608375, 101608375, 101608375, 106714413, 106714413, 121051310, 106714413, 106714413, 82699147, 91816082, 114615762, 114615762, 114615762, 114615762, 91816082, 91816083, 91816083, 91816083, 65842076, 109816476, 109816476, 160657115, 175429710],[3891358, 3891358, 3891358, 3891358, 3891358, 3696434, 3696434, 3237935, 3696434, 3696434, 4827396, 4328855, 3421821, 3421821, 3421821, 3421821, 4328855, 4328855, 4328855, 4328855, 6108544, 3588621, 3588621, 2392510, 2169350]⟩,
⟨48940,112206898658,10862705839,0,0,0,0,[84190090, 84190090, 84190090, 84190090, 84190090, 103548187, 103548187, 114975802, 103548187, 103548187, 75816129, 91816082, 105076336, 105076336, 105076336, 105076336, 91816082, 91816082, 91816082, 91816082, 63644853, 109928010, 109816476, 160230944, 175429710],[4738760, 4738760, 4738760, 4738760, 4738760, 3809392, 3809392, 3409307, 3809392, 3809392, 5281068, 4328855, 3753365, 3753365, 3753365, 3753365, 4328855, 4328855, 4328855, 4328855, 6330670, 3584744, 3588621, 2399605, 2169350]⟩,
⟨54848,112248179242,13009602691,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 109071757, 109071757, 121051310, 109071757, 109071757, 83294000, 91816082, 115440190, 115440190, 115440190, 115440190, 91816082, 91816082, 91816082, 91816082, 66031967, 110189861, 109816476, 160693946, 175429710],[3827750, 3827750, 3827750, 3827750, 3827750, 3614504, 3614504, 3237935, 3614504, 3614504, 4792032, 4328855, 3394974, 3394974, 3394974, 3394974, 4328855, 4328855, 4328855, 4328855, 6091316, 3575644, 3588621, 2391897, 2169350]⟩,
⟨50132,112189315334,10369184558,0,0,0,0,[84780052, 84780052, 84780052, 84780052, 84780052, 103871289, 103871289, 115334562, 103871289, 103871289, 76049259, 91816082, 105399439, 105399439, 105399439, 105399439, 91816083, 91816083, 91816083, 91816083, 63719273, 109816476, 109816476, 160245379, 175970018],[4703687, 4703687, 4703687, 4703687, 4703687, 3795739, 3795739, 3397930, 3795739, 3795739, 5264949, 4328855, 3742136, 3742136, 3742136, 3742136, 4328855, 4328855, 4328855, 4328855, 6323033, 3588621, 3588621, 2399364, 2162827]⟩,
⟨63174,116459991940,22085913915,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 121153441, 121153441, 134523979, 121153441, 121153441, 88518916, 107199618, 122681591, 122681591, 122681591, 122681591, 107199618, 107199618, 107199618, 107199618, 67699885, 113111861, 116271194, 161017453, 176609025],[3369903, 3369903, 3369903, 3369903, 3369903, 3235077, 3235077, 2893412, 3235077, 3235077, 4495317, 3679570, 3192308, 3192308, 3192308, 3192308, 3679570, 3679570, 3679570, 3679570, 5939986, 3474089, 3371716, 2386512, 2155112]⟩]
private theorem success : checkAll pk1_30_10_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_10_10_0 lg mn ≤ 108456298649536759 := by decide +kernel
theorem cert : Cert pk1_30_10_10_0 ![5000000000000,1490000000000,0,0] 108456298649536759 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_10_10_0 108456298649536759 ≤ 110890277833671369 := by decide +kernel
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
  | none => ![942321967095,116292128946,22119519556,461678199]
  | some i => match i.val with
    | 1 => ![440467563418,131011975903,16614438143,406356056]
    | 3 => ![415724972652,131011975903,16614438143,431393508]
    | 4 => ![415724972652,131011975903,16614438143,431393508]
    | 5 => ![757044136341,112236837597,16584430655,581668377]
    | 7 => ![980922137101,112190095337,16584430655,578546046]
    | 9 => ![777857547481,112272973414,16584430655,578546046]
    | 10 => ![828644137841,112323433471,16584430655,578546046]
    | 12 => ![699715469321,112190095337,16976091755,631337453]
    | 13 => ![1030461293381,112190095337,16584430655,578546046]
    | 15 => ![832988638221,112190095337,16584430655,578546046]
    | 16 => ![699715469321,112190095337,16584430655,631337453]
    | 17 => ![835221637921,112248959245,16584430655,578546046]
    | 18 => ![699715567095,112190095337,19450900297,631337453]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,131011195900,16613362431,135946600,2862185,100334165,3945200,[61152837, 61152837, 61152837, 61152837, 61152837, 90931436, 90931436, 100966662, 90931436, 90931436, 97177741, 88973974, 134682172, 134682172, 134682172, 134682172, 88973974, 88973974, 88973974, 88973974, 64796372, 119449475, 116068829, 159667295, 175429710],[6594058, 6594058, 6594058, 6594058, 6594058, 4373518, 4373518, 3918474, 4373518, 4373518, 4078575, 4472343, 2889940, 2889940, 2889940, 2889940, 4472343, 4472343, 4472343, 4472343, 6212502, 3282766, 3377380, 2408987, 2169350]⟩,
⟨66736,131011195900,16613362431,128310011,3034785,94698049,4183354,[58098201, 58098201, 58098201, 58098201, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 95970669, 87868804, 133009248, 133009248, 133009248, 133009248, 87868804, 87868804, 87868804, 87868804, 64411046, 119449475, 116068829, 159592557, 175429710],[6949780, 6949780, 6949780, 6949780, 6949780, 4457978, 4457978, 3996965, 4457978, 4457978, 4129580, 4528139, 2926661, 2926661, 2926661, 2926661, 4528139, 4528139, 4528139, 4528139, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨66736,131011195900,16613362431,128310011,3034785,94698049,4183354,[58098201, 58098201, 58098201, 58098201, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 95970669, 87868804, 133009248, 133009248, 133009248, 133009248, 87868804, 87868804, 87868804, 87868804, 64411046, 119449474, 116068829, 159592557, 175429710],[6949780, 6949780, 6949780, 6949780, 6949780, 4457978, 4457978, 3996965, 4457978, 4457978, 4129580, 4528139, 2926661, 2926661, 2926661, 2926661, 4528139, 4528139, 4528139, 4528139, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨53888,112236057594,12472685597,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 108586317, 108586318, 120614223, 108586318, 108586318, 109945109, 98102844, 152376933, 152376933, 152376933, 152376933, 98102845, 98102845, 98102845, 98102845, 68872021, 119449474, 116068829, 160457803, 175429710],[4245750, 4245750, 4245750, 4245750, 4245750, 3631375, 3631375, 3250168, 3631375, 3631375, 3584150, 4039485, 2530342, 2530342, 2530342, 2530342, 4039485, 4039485, 4039485, 4039485, 5833639, 3282766, 3377380, 2395828, 2169350]⟩,
⟨49888,112189315334,10391858249,0,0,0,0,[121051310, 121051310, 121051310, 121051310, 121051310, 106714413, 106714413, 121051310, 106714413, 106714413, 120867060, 98102844, 167514063, 167514063, 167514063, 167514063, 98102845, 98102844, 98102845, 98102845, 72358568, 119449474, 116068829, 161134049, 175429710],[3237935, 3237935, 3237935, 3237935, 3237935, 3696434, 3696434, 3237935, 3696434, 3696434, 3243092, 4039485, 2278370, 2278370, 2278370, 2278370, 4039485, 4039485, 4039485, 4039485, 5545195, 3282766, 3377380, 2384571, 2169350]⟩,
⟨53272,112272193411,13503866697,0,0,0,0,[96031722, 96031722, 96031722, 96031722, 96031722, 110033461, 110033461, 121051310, 110033461, 110033461, 110960498, 98102844, 153784198, 153784198, 153784198, 153784198, 98102845, 98102845, 98102845, 98102845, 69196157, 119449474, 116068829, 160520672, 175429710],[4127000, 4127000, 4127000, 4127000, 4127000, 3581079, 3581079, 3237935, 3581079, 3581079, 3548860, 4039485, 2506917, 2506917, 2506917, 2506917, 4039485, 4039485, 4039485, 4039485, 5804231, 3282766, 3377380, 2394782, 2169350]⟩,
⟨58946,112322653468,16032254706,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 112054253, 112054253, 121051310, 112054253, 112054253, 113438132, 98102844, 157218041, 157218041, 157218041, 157218041, 98102844, 98102844, 98102844, 98102844, 69987077, 119449474, 116068829, 160674078, 175429710],[3862064, 3862064, 3862064, 3862064, 3862064, 3510846, 3510846, 3237935, 3510846, 3510846, 3462749, 4039485, 2449757, 2449757, 2449757, 2449757, 4039485, 4039485, 4039485, 4039485, 5733898, 3282766, 3377380, 2392228, 2169350]⟩,
⟨51784,112189315334,10853589547,0,0,0,0,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 107148331, 98102844, 148500776, 148500776, 148500776, 148500776, 98102844, 98102845, 98102845, 98102845, 67979222, 119449475, 116530693, 160284636, 175864889],[4608298, 4608298, 4608298, 4608298, 4608298, 3764706, 3764706, 3370622, 3764706, 3764706, 3681353, 4039485, 2594864, 2594864, 2594864, 2594864, 4039485, 4039485, 4039485, 4039485, 5914642, 3282766, 3364454, 2398711, 2164096]⟩,
⟨46746,112189315334,8344546188,0,0,0,0,[121051310, 121051310, 121051310, 121051310, 121051310, 106714413, 106714413, 121051310, 106714413, 106714413, 123283836, 98102845, 170863562, 170863562, 170863562, 170863562, 98102844, 98102844, 98102845, 98102845, 73130060, 119449474, 116068829, 161283687, 175429710],[3237935, 3237935, 3237935, 3237935, 3237935, 3696434, 3696434, 3237935, 3696434, 3696434, 3175453, 4039485, 2224476, 2224476, 2224476, 2224476, 4039485, 4039485, 4039485, 4039485, 5483807, 3282766, 3377380, 2382081, 2169350]⟩,
⟨49416,112189315334,10227779254,0,0,0,0,[102838049, 102838049, 102838049, 102838049, 102838049, 106714413, 106714413, 121051310, 106714413, 106714413, 113650090, 98102845, 157511801, 157511801, 157511801, 157511801, 98102845, 98102845, 98102845, 98102845, 70054739, 119449475, 116068829, 160687201, 175429710],[3839399, 3839399, 3839399, 3839399, 3839399, 3696434, 3696434, 3237935, 3696434, 3696434, 3455383, 4039485, 2444867, 2444867, 2444867, 2444867, 4039485, 4039485, 4039485, 4039485, 5728514, 3282766, 3377380, 2392010, 2169350]⟩,
⟨48940,112189315334,10866363364,0,0,0,0,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 107148331, 98102844, 148500776, 148500776, 148500776, 148500776, 98102844, 98102844, 98102844, 98102844, 67979222, 119449474, 116068829, 160284636, 175429710],[4608298, 4608298, 4608298, 4608298, 4608298, 3764706, 3764706, 3370622, 3764706, 3764706, 3681353, 4039485, 2594864, 2594864, 2594864, 2594864, 4039485, 4039485, 4039485, 4039485, 5914642, 3282766, 3377380, 2398711, 2169350]⟩,
⟨54848,112248179242,13009602691,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 109071757, 109071757, 121051310, 109071757, 109071757, 113759024, 98102845, 157662778, 157662778, 157662778, 157662778, 98102844, 98102845, 98102845, 98102845, 70089513, 119449474, 116068829, 160693946, 175429710],[3827750, 3827750, 3827750, 3827750, 3827750, 3614504, 3614504, 3237935, 3614504, 3614504, 3451597, 4039485, 2442354, 2442354, 2442354, 2442354, 4039485, 4039485, 4039485, 4039485, 5725747, 3282766, 3377380, 2391897, 2169350]⟩,
⟨50132,112189315334,10369184558,0,0,0,0,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 107148331, 98102844, 148500776, 148500776, 148500776, 148500776, 98102844, 98102844, 98102844, 98102844, 67979222, 119449475, 119449475, 160284636, 176002509],[4608298, 4608298, 4608298, 4608298, 4608298, 3764706, 3764706, 3370622, 3764706, 3764706, 3681353, 4039485, 2594864, 2594864, 2594864, 2594864, 4039485, 4039485, 4039485, 4039485, 5914642, 3282766, 3282766, 2398711, 2162435]⟩,
⟨63174,116291348943,22118411719,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 121153441, 121153441, 134523979, 121153441, 121153441, 118983940, 108939289, 164904178, 164904178, 164904178, 164904178, 108939289, 108939289, 108939289, 108939289, 71757431, 125217565, 122561870, 161017453, 176609025],[3369903, 3369903, 3369903, 3369903, 3369903, 3235077, 3235077, 2893412, 3235077, 3235077, 3295795, 3619108, 2321814, 2321814, 2321814, 2321814, 3619108, 3619108, 3619108, 3619108, 5593029, 3121334, 3195659, 2386512, 2155112]⟩]
private theorem success : checkAll pk1_30_10_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_10_2_0 lg mn ≤ 110876980150304849 := by decide +kernel
theorem cert : Cert pk1_30_10_2_0 ![5000000000000,1490000000000,0,0] 110876980150304849 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_10_2_0 110876980150304849 ≤ 113310959334439459 := by decide +kernel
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
  | none => ![1448377269395,124945885988,27159461922,382138642]
  | some i => match i.val with
    | 1 => ![440467563418,128372963888,17210015895,406356056]
    | 3 => ![415724972652,128372963888,17210015895,432056320]
    | 4 => ![415724972652,128372963888,17210015895,432056320]
    | 5 => ![1118581337681,112332060482,17180008406,652131330]
    | 7 => ![1263110877641,112332060482,17180008406,652131330]
    | 9 => ![1135074084761,112359905515,17180008406,652131330]
    | 10 => ![1172989062321,112514522647,17180008406,652131330]
    | 12 => ![1045070126801,112332060482,18014116706,652131330]
    | 13 => ![1377360345761,112332060482,17180008406,652131330]
    | 15 => ![1108680326261,112332060482,17180008406,652131330]
    | 16 => ![1163461486581,112837437150,17180008406,652131330]
    | 17 => ![1197915231841,112349444625,17180008406,652131330]
    | 18 => ![1063446869395,112728230837,19310700764,611679452]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128372183885,17208940183,135946600,2862185,100334165,3945200,[67220893, 67220893, 67220893, 67220893, 67220893, 84037095, 84037095, 93311459, 84037095, 84037095, 66712717, 80791520, 92459585, 92459585, 92459585, 92459585, 80791520, 80791520, 80791520, 80791520, 60738826, 107646313, 110062384, 159667295, 175429710],[5983445, 5983445, 5983445, 5983445, 5983445, 4747855, 4747855, 4253358, 4747855, 4747855, 6029552, 4940804, 4296367, 4296367, 4296367, 4296367, 4940804, 4940804, 4940804, 4940804, 6641769, 3664045, 3580074, 2408987, 2169350]⟩,
⟨66736,128372183885,17208940183,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329713, 79329712, 79329713, 79329713, 60353500, 107343770, 110062384, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 4847310, 4847310, 4347140, 4847310, 4847310, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3674560, 3580074, 2410231, 2169350]⟩,
⟨66736,128372183885,17208940183,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 107343770, 110062384, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 4847310, 4847310, 4347140, 4847310, 4847310, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3674560, 3580074, 2410231, 2169350]⟩,
⟨53888,112331280479,12451561890,0,0,0,0,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 124804219, 112399742, 112399742, 87177326, 91816082, 120822232, 120822232, 120822232, 120822232, 91816082, 91816082, 91816082, 91816082, 67271617, 110062384, 110062384, 160934387, 175429710],[3667189, 3667189, 3667189, 3667189, 3667189, 3498839, 3498839, 3132902, 3498839, 3498839, 4563049, 4328855, 3244346, 3244346, 3244346, 3244346, 4328855, 4328855, 4328855, 4328855, 5978843, 3580074, 3580074, 2387895, 2169350]⟩,
⟨49888,112331280479,10361101764,0,0,0,0,[121452922, 121452922, 121452922, 121452922, 121452922, 112399743, 112399743, 125398593, 112399743, 112399743, 94228235, 91816082, 130594345, 130594345, 130594345, 130594345, 91816082, 91816082, 91816082, 91816082, 69522435, 110062384, 110062384, 161370953, 175429710],[3226695, 3226695, 3226695, 3226695, 3226695, 3498839, 3498839, 3116267, 3498839, 3498839, 4207074, 4328855, 2979670, 2979670, 2979670, 2979670, 4328855, 4328855, 4328855, 4328855, 5774628, 3580074, 3580074, 2380628, 2169350]⟩,
⟨53272,112359125512,13485540288,0,0,0,0,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 125398593, 113514862, 113514862, 87981922, 91816082, 121937352, 121937352, 121937352, 121937352, 91816082, 91816082, 91816082, 91816082, 67528464, 110239010, 110062384, 160984205, 175429710],[3612074, 3612074, 3612074, 3612074, 3612074, 3460083, 3460083, 3116267, 3460083, 3460083, 4522428, 4328855, 3213137, 3213137, 3213137, 3213137, 4328855, 4328855, 4328855, 4328855, 5955539, 3573936, 3580074, 2387066, 2169350]⟩,
⟨58946,112513742644,15989965019,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 125398593, 116078427, 116078427, 89831621, 91816082, 124500917, 124500917, 124500917, 124500917, 91816082, 91816082, 91816082, 91816082, 68118931, 111219776, 110062384, 161098731, 175429710],[3485367, 3485367, 3485367, 3485367, 3485367, 3377111, 3377111, 3116267, 3377111, 3377111, 4429043, 4328855, 3141390, 3141390, 3141390, 3141390, 4328855, 4328855, 4328855, 4328855, 5901967, 3539849, 3580074, 2385159, 2169350]⟩,
⟨51784,112331280479,10821914099,0,0,0,0,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 83591062, 91816082, 115851898, 115851898, 115851898, 115851898, 91816083, 91816083, 91816083, 91816083, 66126796, 110062384, 110062384, 160712339, 176356497],[3938723, 3938723, 3938723, 3938723, 3938723, 3671584, 3671584, 3287359, 3671584, 3671584, 4774372, 4328855, 3383451, 3383451, 3383451, 3383451, 4328855, 4328855, 4328855, 4328855, 6082712, 3580074, 3580074, 2391591, 2158161]⟩,
⟨46746,112331280479,8313939889,0,0,0,0,[125398593, 125398593, 125398593, 125398593, 125398593, 112399743, 112399743, 125398593, 112399743, 112399743, 99801924, 91816083, 138319123, 138319123, 138319123, 138319123, 91816083, 91816083, 91816083, 91816083, 71301690, 110062384, 110062384, 161716055, 175429710],[3116267, 3116267, 3116267, 3116267, 3116267, 3498839, 3498839, 3116267, 3498839, 3498839, 3967690, 4328855, 2810106, 2810106, 2810106, 2810106, 4328855, 4328855, 4328855, 4328855, 5629292, 3580074, 3580074, 2374883, 2169350]⟩,
⟨49416,112331280479,10197200090,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 124060902, 111730305, 111730305, 86694304, 91816083, 120152795, 120152795, 120152795, 120152795, 91816083, 91816083, 91816083, 91816083, 67117425, 110062384, 110062384, 160904480, 175429710],[3700277, 3700277, 3700277, 3700277, 3700277, 3522105, 3522105, 3153705, 3522105, 3522105, 4589885, 4328855, 3263082, 3263082, 3263082, 3263082, 4328855, 4328855, 4328855, 4328855, 5992833, 3580074, 3580074, 2388393, 2169350]⟩,
⟨48940,112836657147,10731709135,0,0,0,0,[111871235, 111871235, 111871235, 111871235, 111871235, 115434225, 115434225, 125398593, 115434225, 115434225, 89366808, 91816082, 123856715, 123856715, 123856715, 123856715, 91816082, 91816082, 91816082, 91816082, 67970552, 113268084, 110062384, 161069952, 175429710],[3517207, 3517207, 3517207, 3517207, 3517207, 3395141, 3395141, 3116267, 3395141, 3395141, 4452510, 4328855, 3159420, 3159420, 3159420, 3159420, 4328855, 4328855, 4328855, 4328855, 5915429, 3468659, 3580074, 2385638, 2169350]⟩,
⟨54848,112348664622,12987216736,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095932, 125398593, 113095932, 113095932, 91047655, 91816083, 126186263, 126186263, 126186263, 126186263, 91816083, 91816083, 91816083, 91816083, 68507118, 110172655, 110062384, 161174023, 175429710],[3402140, 3402140, 3402140, 3402140, 3402140, 3474643, 3474643, 3116267, 3474643, 3474643, 4367650, 4328855, 3094222, 3094222, 3094222, 3094222, 4328855, 4328855, 4328855, 4328855, 5866747, 3576242, 3580074, 2383906, 2169350]⟩,
⟨50132,112727450834,10251812680,0,0,0,0,[102254436, 102254436, 102254436, 102254436, 102254436, 108671906, 108671906, 120664976, 108671906, 108671906, 84487565, 94698049, 117094395, 117094395, 117094395, 117094395, 94698049, 94698049, 94698049, 94698049, 66412982, 112101436, 112575368, 160767847, 176402439],[3864059, 3864059, 3864059, 3864059, 3864059, 3628401, 3628401, 3248747, 3628401, 3628401, 4721075, 4183354, 3348677, 3348677, 3348677, 3348677, 4183354, 4183354, 4183354, 4183354, 6056746, 3509207, 3492735, 2390667, 2157606]⟩,
⟨72374,124945105985,27158303485,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 134698307, 134698307, 149563661, 134698307, 134698307, 103266494, 125059470, 143120797, 143120797, 143120797, 143120797, 125059470, 125059470, 125059470, 125059470, 72407663, 116808223, 121791473, 161930568, 177364765],[2789300, 2789300, 2789300, 2789300, 2789300, 2889586, 2889586, 2577171, 2889586, 2889586, 3821295, 3125758, 2704706, 2704706, 2704706, 2704706, 3125758, 3125758, 3125758, 3125758, 5541289, 3356687, 3217220, 2371313, 2145988]⟩]
private theorem success : checkAll pk1_30_10_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_10_8_0 lg mn ≤ 116476811799654078 := by decide +kernel
theorem cert : Cert pk1_30_10_8_0 ![5000000000000,1490000000000,0,0] 116476811799654078 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_10_8_0 116476811799654078 ≤ 119018630853850788 := by decide +kernel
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
  | none => ![2002550451496,118186997394,34531149017,328811342]
  | some i => match i.val with
    | 1 => ![440467563419,121461578292,18769791853,406356235]
    | 3 => ![415724972653,121461578292,18769791853,430886966]
    | 4 => ![415724972653,121461578292,18769791853,430886966]
    | 5 => ![1397627503662,99973706649,18739784366,704149278]
    | 7 => ![1419370200222,99973706649,18739784366,704149278]
    | 9 => ![1293568062342,100470613975,18739784366,704149278]
    | 10 => ![1529516179642,99973706649,18766402361,704149278]
    | 12 => ![1354666051496,101531903439,21440273110,610282462]
    | 13 => ![1819943199482,99973706649,18739784366,704149278]
    | 15 => ![1461173477482,99973706649,18739784366,704149278]
    | 16 => ![1530539251496,101132793449,20600952390,639452814]
    | 17 => ![1577561924262,100512438671,18739784366,704149278]
    | 18 => ![1749596851496,103258931590,23935997318,527593134]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121460798289,18768716141,135946600,2862185,100334165,3945200,[72978406, 72978406, 72978406, 72978406, 72978406, 97522992, 97522992, 68485741, 97522992, 97522992, 62445033, 75623200, 136839670, 136839670, 136839670, 136839670, 75623200, 75623200, 75623200, 75623200, 60738826, 107646313, 109751043, 159667295, 175429710],[5495874, 5495874, 5495874, 5495874, 5495874, 4063986, 4063986, 5868686, 4063986, 4063986, 6453795, 5294408, 2842581, 2842581, 2842581, 2842581, 5294408, 5294408, 5294408, 5294408, 6641769, 3664045, 3590895, 2408987, 2169350]⟩,
⟨66736,121460798289,18768716141,128310011,3034785,94698049,4183354,[70999001, 70999001, 70999001, 70999001, 70999001, 94877862, 94877862, 66628192, 94877862, 94877862, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 107343770, 109751043, 159592557, 175429710],[5653378, 5653378, 5653378, 5653378, 5653378, 4175756, 4175756, 6037220, 4175756, 4175756, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3674560, 3590895, 2410231, 2169350]⟩,
⟨66736,121460798289,18768716141,128310011,3034785,94698049,4183354,[70999001, 70999001, 70999001, 70999001, 70999001, 94877862, 94877862, 66628192, 94877862, 94877862, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 107343770, 109751043, 159592557, 175429710],[5653378, 5653378, 5653378, 5653378, 5653378, 4175756, 4175756, 6037220, 4175756, 4175756, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3674560, 3590895, 2410231, 2169350]⟩,
⟨53888,99972926646,15193069264,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 126617454, 126617454, 103936882, 126617454, 126617454, 86125242, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 68298113, 109751043, 109751043, 161133485, 175429710],[3519330, 3519330, 3519330, 3519330, 3519330, 3082155, 3082155, 3792967, 3082155, 3082155, 4623716, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5885710, 3590895, 3590895, 2384581, 2169350]⟩,
⟨49888,99972926646,13038516109,0,0,0,0,[113549578, 113549578, 113549578, 113549578, 113549578, 126617454, 126617454, 103936882, 126617454, 126617454, 87185966, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 68636722, 109751043, 109751043, 161199161, 175429710],[3458876, 3458876, 3458876, 3458876, 3458876, 3082155, 3082155, 3792967, 3082155, 3082155, 4562613, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5854988, 3590895, 3590895, 2383488, 2169350]⟩,
⟨53272,100469833972,15991956401,0,0,0,0,[103485406, 103485406, 103485406, 103485406, 103485406, 126617454, 126617454, 97114683, 126617454, 126617454, 81048678, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66677553, 112309167, 109751043, 160819163, 175429710],[3812044, 3812044, 3812044, 3812044, 3812044, 3082155, 3082155, 4081239, 3082155, 3082155, 4925516, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6032742, 3501987, 3590895, 2389813, 2169350]⟩,
⟨58946,99972926646,18765356005,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 126617454, 126617454, 103936882, 126617454, 126617454, 92559470, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 70352072, 109751043, 109751043, 161531868, 175429710],[3201273, 3201273, 3201273, 3201273, 3201273, 3082155, 3082155, 3792967, 3082155, 3082155, 4291324, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5704855, 3590895, 3590895, 2377949, 2169350]⟩,
⟨51784,101531123436,13231659206,0,0,0,0,[108373230, 108373230, 108373230, 108373230, 108373230, 140391171, 140391171, 101701605, 144822041, 144822041, 84029348, 87600335, 164546575, 164546575, 164546575, 164546575, 87600335, 87600335, 87600335, 87600335, 67629054, 113056248, 112935957, 161003715, 176597655],[3638781, 3638781, 3638781, 3638781, 3638781, 2764623, 2764623, 3887419, 2667363, 2667363, 4748316, 4541693, 2327767, 2327767, 2327767, 2327767, 4541693, 4541693, 4541693, 4541693, 5946413, 3476022, 3480203, 2386741, 2155250]⟩,
⟨46746,99972926646,10978280326,0,0,0,0,[122361265, 122361265, 122361265, 122361265, 122361265, 126617454, 126617454, 103936882, 126617454, 126617454, 106728016, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 74875010, 109751043, 109751043, 162409132, 175429710],[3201273, 3201273, 3201273, 3201273, 3201273, 3082155, 3082155, 3792967, 3082155, 3082155, 3695961, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5346141, 3590895, 3590895, 2363347, 2169350]⟩,
⟨49416,99972926646,12859178387,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 126617454, 126617454, 103936882, 126617454, 126617454, 89225345, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 69287740, 109751043, 109751043, 161325432, 175429710],[3354291, 3354291, 3354291, 3354291, 3354291, 3082155, 3082155, 3792967, 3082155, 3082155, 4459652, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5795921, 3590895, 3590895, 2381386, 2169350]⟩,
⟨48940,101132013446,13166403974,0,0,0,0,[122443084, 122443084, 122443084, 122443084, 122443084, 139195062, 139195062, 114905297, 139195062, 139195062, 92609365, 84581195, 158875487, 158875487, 158875487, 158875487, 84581195, 84581195, 84581195, 84581195, 70368000, 115206760, 111946192, 161534958, 177037338],[3198983, 3198983, 3198983, 3198983, 3198983, 2790879, 2790879, 3411758, 2790879, 2790879, 4288805, 4715509, 2422167, 2422167, 2422167, 2422167, 4715509, 4715509, 4715509, 4715509, 5703587, 3401507, 3514602, 2377898, 2149941]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 126617454, 126617454, 117175381, 126617454, 126617454, 94903391, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 71100308, 112947676, 109751043, 161676995, 175429710],[3093700, 3093700, 3093700, 3093700, 3093700, 3082155, 3082155, 3346411, 3082155, 3082155, 4174678, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5645317, 3479795, 3590895, 2375534, 2169350]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696, 139967696, 139967696, 139967696, 139967696, 145566973, 145566973, 131351067, 149602658, 149602658, 103296147, 96577760, 181409576, 181409576, 181409576, 181409576, 96577760, 96577760, 96577760, 96577760, 73779475, 117885316, 115879028, 162196643, 177584982],[2773919, 2773919, 2773919, 2773919, 2773919, 2651011, 2651011, 2963060, 2576522, 2576522, 3820042, 4103927, 2097156, 2097156, 2097156, 2097156, 4103927, 4103927, 4103927, 4103927, 5432132, 3326542, 3382692, 2366884, 2143330]⟩,
⟨80774,118186217391,34529944380,0,0,0,0,[160203981, 160203981, 160203981, 160203981, 160203981, 183262943, 183262943, 150341574, 186732942, 186732942, 115636549, 134555521, 250671240, 252746180, 250671240, 250671240, 134555521, 134555521, 134555521, 134555521, 77718826, 120978339, 128329284, 162960715, 178217366],[2400053, 2400053, 2400053, 2400053, 2400053, 2074780, 2074780, 2564222, 2032888, 2032888, 3389478, 2892720, 1444382, 1433755, 1444382, 1444382, 2892720, 2892720, 2892720, 2892720, 5149507, 3239977, 3034246, 2354165, 2135695]⟩]
private theorem success : checkAll pk1_30_12_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_12_12_0 lg mn ≤ 123054330650733616 := by decide +kernel
theorem cert : Cert pk1_30_12_12_0 ![5000000000000,1490000000000,0,0] 123054330650733616 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_12_12_0 123054330650733616 ≤ 125694612194987026 := by decide +kernel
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
  | none => ![1448377269394,104611552414,31048332761,382138644]
  | some i => match i.val with
    | 1 => ![440467563417,113241067876,20625013840,406356056]
    | 3 => ![415724972651,113475467958,20625013840,433304964]
    | 4 => ![415724972651,113475467468,20625013840,433304964]
    | 5 => ![1071753231740,90719532718,20595006352,716007780]
    | 7 => ![1244815508860,90719532718,20595006352,716007780]
    | 9 => ![1001534081500,90719532718,20595006352,716007780]
    | 10 => ![1172989062320,91514399850,20638520079,714840084]
    | 12 => ![991888648400,91244726137,21810371624,673176148]
    | 13 => ![1373277051720,90719532718,20595006352,716007780]
    | 15 => ![1108680326260,90719532718,20595006352,716007780]
    | 16 => ![1001432777140,92170047263,20595006352,716005288]
    | 17 => ![1197915231840,91823254502,20595006352,716005288]
    | 18 => ![1232252869394,92480070097,23467114312,615595252]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,113240287873,20623938128,135946600,2862185,100334165,3945200,[67220893, 67220893, 67220893, 67220893, 67220893, 74737790, 74737790, 53275960, 75864421, 75864421, 62445033, 75623200, 136839670, 136839670, 136839670, 136839670, 75623200, 75623200, 75623200, 75623200, 60738826, 107646313, 107914763, 159667295, 175429710],[5983445, 5983445, 5983445, 5983445, 5983445, 5355878, 5355878, 7599007, 5277729, 5277729, 6453795, 5294408, 2842581, 2842581, 2842581, 2842581, 5294408, 5294408, 5294408, 5294408, 6641769, 3664045, 3654715, 2408987, 2169350]⟩,
⟨66736,113240287873,20623938128,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 72092659, 72092659, 51418412, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353501, 107343771, 107914763, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 5566354, 5566354, 7881696, 5476707, 5476707, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3674560, 3654715, 2410231, 2169350]⟩,
⟨66736,113240287873,20623938128,128310011,3034785,94698049,4183354,[64841801, 64841801, 64841801, 64841801, 64841801, 72092659, 72092659, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 107343770, 107914763, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 5566354, 5566354, 7881696, 5476707, 5476707, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3674560, 3654715, 2410231, 2169350]⟩,
⟨53888,90718752715,17245962911,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 98492310, 98492310, 81253106, 115703589, 115703589, 80625128, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66542346, 107895049, 107895049, 160792938, 175429710],[3830309, 3830309, 3830309, 3830309, 3830309, 4023028, 4023028, 4913363, 3387602, 3387602, 4950696, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6045009, 3655400, 3655400, 2390250, 2169350]⟩,
⟨49888,90718752715,15043415659,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 98492310, 98492310, 94245758, 134204992, 134204992, 89068006, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 69237514, 107895049, 107895049, 161315690, 175429710],[3700277, 3700277, 3700277, 3700277, 3700277, 4023028, 4023028, 4206189, 2900414, 2900414, 4467596, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5800478, 3655400, 3655400, 2381548, 2169350]⟩,
⟨53272,90718752715,18047610188,0,0,0,0,[96301306, 96301306, 96301306, 96301306, 96301306, 98492310, 98492310, 75981388, 108196717, 108196717, 77199463, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65448792, 107895049, 107895049, 160580834, 175429710],[4115609, 4115609, 4115609, 4115609, 4115609, 4023028, 4023028, 5269641, 3644916, 3644916, 5185418, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6145551, 3655400, 3655400, 2393780, 2169350]⟩,
⟨58946,91513619847,20637473723,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 103994052, 103994052, 88853386, 126526309, 126526309, 85563937, 77945979, 146412040, 146412040, 146412040, 146412040, 77945979, 77945979, 77945979, 77945979, 68118931, 111078416, 107934687, 161098731, 175448483],[3485367, 3485367, 3485367, 3485367, 3485367, 3790980, 3790980, 4478431, 3084706, 3084706, 4657085, 5133801, 2632461, 2632461, 2632461, 2632461, 5133801, 5133801, 5133801, 5133801, 5901967, 3544762, 3654023, 2385159, 2169123]⟩,
⟨51784,91243946134,15526947606,0,0,0,0,[95373853, 95373853, 95373853, 95373853, 95373853, 102145917, 102145917, 75257250, 107165552, 107165552, 76728904, 82258165, 154511958, 154511958, 154511958, 154511958, 82258165, 82258165, 82258165, 82258165, 65298578, 111226450, 109348352, 160551699, 176223543],[4154798, 4154798, 4154798, 4154798, 4154798, 3868645, 3868645, 5319712, 3680754, 3680754, 5217955, 4853612, 2494802, 2494802, 2494802, 2494802, 4853612, 4853612, 4853612, 4853612, 6160966, 3539617, 3604891, 2394265, 2159766]⟩,
⟨46746,90718752715,12973389881,0,0,0,0,[106603833, 106603833, 106603833, 106603833, 106603833, 98492310, 98492310, 103890031, 139152738, 139152738, 95335042, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 71238101, 107895049, 107895049, 161703721, 175429710],[3700277, 3700277, 3700277, 3700277, 3700277, 4023028, 4023028, 3794947, 2791808, 2791808, 4156438, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5634352, 3655400, 3655400, 2375089, 2169350]⟩,
⟨49416,90718752715,14852519126,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 98492310, 98492310, 84025403, 119651311, 119651311, 82426620, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67117425, 107895049, 107895049, 160904480, 175429710],[3700277, 3700277, 3700277, 3700277, 3700277, 4023028, 4023028, 4748551, 3277117, 3277117, 4843598, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5992833, 3655400, 3655400, 2388393, 2169350]⟩,
⟨48940,92169267260,15030753921,0,0,0,0,[96291570, 96291570, 96291570, 96291570, 96291570, 107059260, 107059260, 75973786, 108185891, 108185891, 77194522, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 65447215, 111057911, 107914763, 160580528, 175429710],[4116020, 4116020, 4116020, 4116020, 4116020, 3684448, 3684448, 5270167, 3645292, 3645292, 5185760, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6145713, 3545474, 3654715, 2393785, 2169350]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 105437974, 105437974, 90724727, 129191079, 129191079, 86779971, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 68507118, 111057911, 107914763, 161174023, 175429710],[3402140, 3402140, 3402140, 3402140, 3402140, 3740797, 3740797, 4383954, 3010473, 3010473, 4584792, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5866747, 3545474, 3654715, 2383906, 2169350]⟩,
⟨50132,92479290094,14668106830,0,0,0,0,[118485792, 118485792, 118485792, 118485792, 118485792, 108508644, 108508644, 93302609, 132861957, 132861957, 88455129, 88217671, 165706166, 165706166, 165706166, 165706166, 88217671, 88217671, 88217671, 88217671, 69041869, 114165535, 111302058, 161277743, 176824454],[3309736, 3309736, 3309736, 3309736, 3309736, 3634075, 3634075, 4253805, 2929895, 2929895, 4498538, 4510526, 2308464, 2308464, 2308464, 2308464, 4510526, 4510526, 4510526, 4510526, 5818229, 3437468, 3536989, 2382180, 2152511]⟩,
⟨72374,104610772411,31047174324,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 149274338, 149274338, 109528162, 155966978, 155966978, 98998810, 115367723, 216704236, 216704236, 216704236, 216704236, 115367723, 115367723, 115367723, 115367723, 72407663, 116808223, 120202665, 161930568, 177364765],[2789300, 2789300, 2789300, 2789300, 2789300, 2581987, 2581987, 3598641, 2470582, 2470582, 4001626, 3397002, 1723982, 1723982, 1723982, 1723982, 3397002, 3397002, 3397002, 3397002, 5541289, 3356687, 3261686, 2371313, 2145988]⟩]
private theorem success : checkAll pk1_30_14_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_14_12_0 lg mn ≤ 113894138579294123 := by decide +kernel
theorem cert : Cert pk1_30_14_12_0 ![5000000000000,1490000000000,0,0] 113894138579294123 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_14_12_0 113894138579294123 ≤ 116435957633490833 := by decide +kernel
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
  | none => ![1448377269395,104611552414,31048332761,382138190]
  | some i => match i.val with
    | 1 => ![440467563418,113241067876,20625013840,406356056]
    | 3 => ![415724972652,113475467468,20625013840,433304964]
    | 4 => ![415724972652,113475467468,20625013840,433304964]
    | 5 => ![1071753231741,90719532718,20595006352,674296335]
    | 7 => ![1244815508861,90719532718,20595006352,674296335]
    | 9 => ![1001534081501,90719532718,20595006352,674296335]
    | 10 => ![1172989062321,91514399850,20638520079,673294522]
    | 12 => ![985724069395,91502171159,21884926122,637657322]
    | 13 => ![1373277051721,90719532718,20595006352,674296335]
    | 15 => ![1108680326261,90719532718,20595006352,674296335]
    | 16 => ![1001432777141,92170047263,20595006352,674296335]
    | 17 => ![1197915231841,91823254502,20595006352,674296335]
    | 18 => ![1197802869395,93827131034,23846135714,582768826]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,113240287873,20623938128,135946600,2862185,100334165,3945200,[67220893, 67220893, 67220893, 67220893, 67220893, 74737790, 74737790, 53275960, 75864421, 75864421, 89072877, 81553325, 158106798, 158106798, 158106798, 158106798, 81553325, 81553325, 81553325, 81553325, 64796372, 119449474, 116068829, 159667295, 175429710],[5983445, 5983445, 5983445, 5983445, 5983445, 5355878, 5355878, 7599007, 5277729, 5277729, 4467350, 4895515, 2434963, 2434963, 2434963, 2434963, 4895515, 4895515, 4895515, 4895515, 6212502, 3282766, 3377380, 2408987, 2169350]⟩,
⟨66736,113240287873,20623938128,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 72092659, 72092659, 51418411, 73219290, 73219290, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 119449474, 116068829, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 5566354, 5566354, 7881696, 5476707, 5476707, 4528291, 4961217, 2434963, 2434963, 2434963, 2434963, 4961217, 4961217, 4961217, 4961217, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨66736,113240287873,20623938128,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 72092659, 72092659, 51418411, 73219290, 73219290, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 119449474, 116068829, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 5566354, 5566354, 7881696, 5476707, 5476707, 4528291, 4961217, 2434963, 2434963, 2434963, 2434963, 4961217, 4961217, 4961217, 4961217, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨53888,90718752715,17245962911,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 98492310, 98492310, 81253106, 115703589, 115703589, 107252972, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70599892, 119449474, 116068829, 160792938, 175429710],[3830309, 3830309, 3830309, 3830309, 3830309, 4023028, 4023028, 4913363, 3387602, 3387602, 3677716, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5685135, 3282766, 3377380, 2390250, 2169350]⟩,
⟨49888,90718752715,15043415659,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 98492310, 98492310, 94245758, 134204992, 134204992, 115695850, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 73295060, 119449474, 116068829, 161315690, 175429710],[3700277, 3700277, 3700277, 3700277, 3700277, 4023028, 4023028, 4206189, 2900414, 2900414, 3387819, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5470678, 3282766, 3377380, 2381548, 2169350]⟩,
⟨53272,90718752715,18047610188,0,0,0,0,[96301306, 96301306, 96301306, 96301306, 96301306, 98492310, 98492310, 75981388, 108196717, 108196717, 103827307, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 69506338, 119449474, 116068829, 160580834, 175429710],[4115609, 4115609, 4115609, 4115609, 4115609, 4023028, 4023028, 5269641, 3644916, 3644916, 3797597, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5776088, 3282766, 3377380, 2393780, 2169350]⟩,
⟨58946,91513619847,20637473723,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 103994052, 103994052, 88853386, 126526309, 126526309, 112191782, 84232741, 158220958, 158220958, 158220958, 158220958, 84232741, 84232741, 84232741, 84232741, 72176477, 119469979, 116088753, 161098731, 175448483],[3485367, 3485367, 3485367, 3485367, 3485367, 3790980, 3790980, 4478431, 3084706, 3084706, 3506067, 4736224, 2433063, 2433063, 2433063, 2433063, 4736224, 4736224, 4736224, 4736224, 5559685, 3282192, 3376822, 2385159, 2169123]⟩,
⟨51784,91501391156,15469506137,0,0,0,0,[94781093, 94781093, 94781093, 94781093, 94781093, 103936882, 103936882, 74794435, 106506508, 106506508, 103056001, 88813108, 166824621, 166824621, 166824621, 166824621, 88813108, 88813108, 88813108, 88813108, 69260119, 120549985, 117590336, 160533078, 176208132],[4179845, 4179845, 4179845, 4179845, 4179845, 3792967, 3792967, 5351713, 3703659, 3703659, 3830189, 4480465, 2289847, 2289847, 2289847, 2289847, 4480465, 4480465, 4480465, 4480465, 5798427, 3251966, 3334797, 2394575, 2159952]⟩,
⟨46746,90718752715,12973389881,0,0,0,0,[106603833, 106603833, 106603833, 106603833, 106603833, 98492310, 98492310, 103890031, 139152738, 139152738, 121962887, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 75295647, 119449474, 116068829, 161703721, 175429710],[3700277, 3700277, 3700277, 3700277, 3700277, 4023028, 4023028, 3794947, 2791808, 2791808, 3212422, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5317057, 3282766, 3377380, 2375089, 2169350]⟩,
⟨49416,90718752715,14852519126,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 98492310, 98492310, 84025403, 119651311, 119651311, 109054464, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 71174971, 119449474, 116068829, 160904480, 175429710],[3700277, 3700277, 3700277, 3700277, 3700277, 4023028, 4023028, 4748551, 3277117, 3277117, 3615105, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5639376, 3282766, 3377380, 2388393, 2169350]⟩,
⟨48940,92169267260,15030753921,0,0,0,0,[96291570, 96291570, 96291570, 96291570, 96291570, 107059260, 107059260, 75973786, 108185891, 108185891, 103822367, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 69504761, 119449474, 116068829, 160580528, 175429710],[4116020, 4116020, 4116020, 4116020, 4116020, 3684448, 3684448, 5270167, 3645292, 3645292, 3797806, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5776231, 3282766, 3377380, 2393785, 2169350]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 105437974, 105437974, 90724727, 129191079, 129191079, 113407815, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 72564664, 119449474, 116068829, 161174023, 175429710],[3402140, 3402140, 3402140, 3402140, 3402140, 3740797, 3740797, 4383954, 3010473, 3010473, 3463803, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5528796, 3282766, 3377380, 2383906, 2169350]⟩,
⟨50132,93826351031,14374301511,0,0,0,0,[115173299, 115173299, 115173299, 115173299, 115173299, 114806271, 114806271, 90716277, 129179048, 129179048, 113402325, 95867818, 180076036, 180076036, 180076036, 180076036, 95867818, 95867818, 95867818, 95867818, 72562912, 123395406, 119903083, 161173683, 176738329],[3402443, 3402443, 3402443, 3402443, 3402443, 3415199, 3415199, 4384380, 3010737, 3010737, 3463994, 4133926, 2113256, 2113256, 2113256, 2113256, 4133926, 4133926, 4133926, 4133926, 5528935, 3172330, 3270070, 2383912, 2153551]⟩,
⟨72374,104610772411,31047174324,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 149274338, 149274338, 109528162, 155966978, 155966978, 125626654, 115021224, 228513154, 228513154, 228513154, 228513154, 115021224, 115021224, 115021224, 115021224, 76465209, 128913927, 128356731, 161930568, 177364765],[2789300, 2789300, 2789300, 2789300, 2789300, 2581987, 2581987, 3598641, 2470582, 2470582, 3109884, 3407729, 1626777, 1626777, 1626777, 1626777, 3407729, 3407729, 3407729, 3407729, 5236188, 3017883, 3033477, 2371313, 2145988]⟩]
private theorem success : checkAll pk1_30_14_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_14_4_0 lg mn ≤ 116102142969609974 := by decide +kernel
theorem cert : Cert pk1_30_14_4_0 ![5000000000000,1490000000000,0,0] 116102142969609974 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_14_4_0 116102142969609974 ≤ 118643962023806684 := by decide +kernel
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
  | none => ![1448377269396,121992892730,27724211651,382138641]
  | some i => match i.val with
    | 1 => ![440467563419,124543194252,18074326317,406356056]
    | 3 => ![415724972653,124543194252,18074326317,432056320]
    | 4 => ![415724972653,124543194252,18074326317,432056320]
    | 5 => ![1071753231742,102705240120,18044318830,660272977]
    | 7 => ![1233910723522,102705240120,18044318830,660272977]
    | 9 => ![1068516458122,102829820703,18044318830,660272977]
    | 10 => ![1172989062322,103116220754,18070936825,660272977]
    | 12 => ![998335379782,102705240120,18044318830,660272977]
    | 13 => ![1376326776442,102705240120,18044318830,660272977]
    | 15 => ![1108680326262,102705240120,18044318830,660272977]
    | 16 => ![1122453084382,103319961528,18044318830,660272977]
    | 17 => ![1197915231842,102783017966,18044318830,660272977]
    | 18 => ![1133514869396,103627883527,20754448697,566070353]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124542414249,18073250605,135946600,2862185,100334165,3945200,[67220893, 67220893, 67220893, 67220893, 67220893, 75466498, 75466498, 69653538, 75466498, 75466498, 64753350, 78418656, 107964386, 107964386, 107964386, 107964386, 78418656, 78418656, 78418656, 78418656, 60738826, 107646313, 109786145, 159667295, 175429710],[5983445, 5983445, 5983445, 5983445, 5983445, 5305243, 5305243, 5762733, 5305243, 5305243, 6216917, 5101118, 3652991, 3652991, 3652991, 3652991, 5101118, 5101118, 5101118, 5101118, 6641769, 3664045, 3589675, 2408987, 2169350]⟩,
⟨66736,124542414249,18073250605,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 107343770, 109786145, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 5458036, 5458036, 5931267, 5458036, 5458036, 6340786, 5202194, 3722938, 3722938, 3722938, 3722938, 5202194, 5202194, 5202194, 5202194, 6686174, 3674560, 3589675, 2410231, 2169350]⟩,
⟨66736,124542414249,18073250605,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 107343770, 109786145, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 5458036, 5458036, 5931267, 5458036, 5458036, 6340786, 5202194, 3722938, 3722938, 3722938, 3722938, 5202194, 5202194, 5202194, 5202194, 6686174, 3674560, 3589675, 2410231, 2169350]⟩,
⟨53888,102704460117,14587121316,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 104400062, 104400062, 97630684, 104400062, 104400062, 82933445, 87986220, 138276375, 138276375, 138276375, 138276375, 87986220, 87986220, 87986220, 87986220, 66542346, 109786145, 109786145, 160792938, 175429710],[3830309, 3830309, 3830309, 3830309, 3830309, 3776869, 3776869, 4059436, 3776869, 3776869, 4813467, 4522211, 2811045, 2811045, 2811045, 2811045, 4522211, 4522211, 4522211, 4522211, 6045009, 3589675, 3589675, 2390250, 2169350]⟩,
⟨49888,102704460117,12446734469,0,0,0,0,[118645210, 118645210, 118645210, 118645210, 118645210, 104400063, 104400063, 109804656, 104400063, 104400063, 90844330, 87986221, 151466330, 151466330, 151466330, 151466330, 87986221, 87986221, 87986221, 87986221, 69067689, 109786145, 109786145, 161282751, 175429710],[3305275, 3305275, 3305275, 3305275, 3305275, 3776869, 3776869, 3589032, 3776869, 3776869, 4377915, 4522211, 2545500, 2545500, 2545500, 2545500, 4522211, 4522211, 4522211, 4522211, 5815886, 3589675, 3589675, 2382096, 2169350]⟩,
⟨53272,102829040700,15494605172,0,0,0,0,[102741905, 102741905, 102741905, 102741905, 102741905, 105515182, 105515183, 97387662, 105515183, 105515183, 82775524, 87986220, 138013071, 138013071, 138013071, 138013071, 87986220, 87986220, 87986220, 87986220, 66491934, 110576383, 109786145, 160783161, 175429710],[3843461, 3843461, 3843461, 3843461, 3843461, 3738113, 3738113, 4069705, 3738113, 3738113, 4822855, 4522211, 2816824, 2816824, 2816824, 2816824, 4522211, 4522211, 4522211, 4522211, 6049583, 3562210, 3589675, 2390412, 2169350]⟩,
⟨58946,103115440751,18069890469,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 108078747, 108078748, 105230963, 108078748, 108078748, 87872255, 87986220, 146510938, 146510938, 146510938, 146510938, 87986220, 87986220, 87986220, 87986220, 68118931, 112393073, 109786145, 161098731, 175429710],[3485367, 3485367, 3485367, 3485367, 3485367, 3649016, 3649016, 3747991, 3649016, 3649016, 4527965, 4522211, 2630290, 2630290, 2630290, 2630290, 4522211, 4522211, 4522211, 4522211, 5901967, 3499071, 3589675, 2385159, 2169350]⟩,
⟨51784,102704460117,12969862798,0,0,0,0,[95993731, 95993731, 95993731, 95993731, 95993731, 99806624, 99806624, 92118817, 99806624, 99806624, 79351726, 87986220, 132304513, 132304513, 132304513, 132304513, 87986220, 87986220, 87986220, 87986220, 65398976, 109786145, 109786145, 160571172, 175429710],[4128605, 4128605, 4128605, 4128605, 4128605, 3967491, 3967491, 4313571, 3967491, 3967491, 5036601, 4522211, 2942131, 2942131, 2942131, 2942131, 4522211, 4522211, 4522211, 4522211, 6150663, 3589675, 3589675, 2393941, 2169350]⟩,
⟨46746,102704460117,10389388376,0,0,0,0,[131707428, 131707428, 131707428, 131707428, 131707428, 104400062, 104400062, 120496567, 104400062, 104400062, 97792142, 87986220, 163050538, 163050538, 163050538, 163050538, 87986220, 87986220, 87986220, 87986220, 71285596, 109786145, 109786145, 161712933, 175429710],[2955237, 2955237, 2955237, 2955237, 2955237, 3776869, 3776869, 3253461, 3776869, 3776869, 4052613, 4522211, 2352670, 2352670, 2352670, 2352670, 4522211, 4522211, 4522211, 4522211, 5630573, 3589675, 3589675, 2374935, 2169350]⟩,
⟨49416,102704460117,12270808535,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 104400063, 104400063, 100402980, 104400063, 104400063, 84734937, 87986220, 141280034, 141280034, 141280034, 141280034, 87986220, 87986220, 87986220, 87986220, 67117425, 109786145, 109786145, 160904480, 175429710],[3700277, 3700277, 3700277, 3700277, 3700277, 3776869, 3776869, 3942292, 3776869, 3776869, 4706369, 4522211, 2745112, 2745112, 2745112, 2745112, 4522211, 4522211, 4522211, 4522211, 5992833, 3589675, 3589675, 2388393, 2169350]⟩,
⟨48940,103319181525,12711448917,0,0,0,0,[107928138, 107928138, 107928138, 107928138, 107928138, 109902430, 109902430, 101436972, 109902430, 109902430, 85406846, 87986220, 142400318, 142400318, 142400318, 142400318, 87986220, 87986220, 87986220, 87986220, 67331914, 112822946, 109786145, 160946082, 175429710],[3654250, 3654250, 3654250, 3654250, 3654250, 3585633, 3585633, 3898601, 3585633, 3585633, 4666424, 4522211, 2720521, 2720521, 2720521, 2720521, 4522211, 4522211, 4522211, 4522211, 5973372, 3484130, 3589675, 2387700, 2169350]⟩,
⟨54848,102782237963,15118408326,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 105096251, 105096252, 107102304, 105096252, 105096252, 89088288, 87986221, 148538452, 148538452, 148538452, 148538452, 87986221, 87986221, 87986221, 87986221, 68507118, 110279505, 109786145, 161174023, 175429710],[3402140, 3402140, 3402140, 3402140, 3402140, 3752673, 3752673, 3682952, 3752673, 3752673, 4466572, 4522211, 2594237, 2594237, 2594237, 2594237, 4522211, 4522211, 4522211, 4522211, 5866747, 3572528, 3589675, 2383906, 2169350]⟩,
⟨50132,103627103524,12236674965,0,0,0,0,[108991740, 108991740, 108991740, 108991740, 108991740, 110802175, 110802175, 102267413, 110802175, 110802175, 85946482, 94698049, 143300063, 143300063, 143300063, 143300063, 94698049, 94698049, 94698049, 94698049, 67504179, 112958201, 112982428, 160979494, 176577609],[3617285, 3617285, 3617285, 3617285, 3617285, 3554363, 3554363, 3863511, 3554363, 3554363, 4634343, 4183354, 2700771, 2700771, 2700771, 2700771, 4183354, 4183354, 4183354, 4183354, 5957743, 3479430, 3478587, 2387144, 2155492]⟩,
⟨72374,121992112727,27723053214,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 136413246, 136413246, 125905739, 136413246, 136413246, 101307127, 122686606, 168911134, 168911134, 168911134, 168911134, 122686606, 122686606, 122686606, 122686606, 72407663, 116808223, 121161979, 161930568, 177364765],[2789300, 2789300, 2789300, 2789300, 2789300, 2851941, 2851941, 3102074, 2851941, 2851941, 3904088, 3192168, 2255115, 2255115, 2255115, 2255115, 3192168, 3192168, 3192168, 3192168, 5541289, 3356687, 3234838, 2371313, 2145988]⟩]
private theorem success : checkAll pk1_30_14_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_14_8_0 lg mn ≤ 115156196255611706 := by decide +kernel
theorem cert : Cert pk1_30_14_8_0 ![5000000000000,1490000000000,0,0] 115156196255611706 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_14_8_0 115156196255611706 ≤ 117698015309808416 := by decide +kernel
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
  | none => ![1448377216267,125378152200,27076792507,382135529]
  | some i => match i.val with
    | 1 => ![440467429084,128372963888,17210015895,406356056]
    | 3 => ![415725206353,128372963888,17210015895,432056320]
    | 4 => ![415725206353,128372963888,17210015895,432056320]
    | 5 => ![1118581203347,112332060482,17180008933,530236239]
    | 7 => ![1263110743307,112332060482,17180008933,530236239]
    | 9 => ![1135073950427,112359905515,17180008933,530236239]
    | 10 => ![1172988927987,112514522647,17180008933,530236239]
    | 12 => ![1045070303096,112332060482,18527775615,539605678]
    | 13 => ![1377360211427,112332060482,17180008933,530236239]
    | 15 => ![1108680191927,112332060482,17180008933,530236239]
    | 16 => ![1163461352247,112433951697,17180008933,530236239]
    | 17 => ![1197915428567,112349444625,17180008933,530236239]
    | 18 => ![1072928703096,112357459999,22949423151,524102117]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128372183885,17208940183,135946600,2862185,100334165,3945200,[67220893, 67220893, 67220893, 67220893, 67220893, 84037095, 84037095, 93311459, 84037095, 84037095, 121449995, 91930650, 168321974, 168321974, 168321974, 168321974, 91930650, 91930650, 91930650, 91930650, 67388104, 123213799, 119726616, 154422962, 169722927],[5983445, 5983445, 5983445, 5983445, 5983445, 4747855, 4747855, 4253358, 4747855, 4747855, 3226777, 4323071, 2264922, 2264922, 2264922, 2264922, 4323071, 4323071, 4323071, 4323071, 5968274, 3177413, 3275009, 2496284, 2241602]⟩,
⟨66736,128372183885,17208940183,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 154348225, 169722927],[6207840, 6207840, 6207840, 6207840, 6207840, 4847310, 4847310, 4347140, 4847310, 4847310, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨66736,128372183885,17208940183,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 154348225, 169722927],[6207840, 6207840, 6207840, 6207840, 6207840, 4847310, 4847310, 4347140, 4847310, 4847310, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨53888,112331280479,12451561890,0,0,0,0,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 124804219, 112399742, 112399742, 141914604, 103503336, 194418429, 194418429, 170456466, 194418429, 103503336, 103503336, 103503336, 103503336, 73920895, 123213798, 119726616, 155690054, 169722927],[3667189, 3667189, 3667189, 3667189, 3667189, 3498839, 3498839, 3132902, 3498839, 3498839, 2731183, 3811287, 1940102, 1940102, 2229391, 1940102, 3811287, 3811287, 3811287, 3811287, 5420879, 3177413, 3275009, 2475192, 2241602]⟩,
⟨49888,112331280479,10361101764,0,0,0,0,[121452922, 121452922, 121452922, 121452922, 121452922, 112399743, 112399743, 125398593, 112399743, 112399743, 148965514, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 76171713, 123213798, 119726616, 156126620, 169722927],[3226695, 3226695, 3226695, 3226695, 3226695, 3498839, 3498839, 3116267, 3498839, 3498839, 2587128, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5256482, 3177413, 3275009, 2467925, 2241602]⟩,
⟨53272,112359125512,13485540288,0,0,0,0,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 125398593, 113514862, 113514862, 142719201, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74177742, 123213798, 119726616, 155739872, 169722927],[3612074, 3612074, 3612074, 3612074, 3612074, 3460083, 3460083, 3116267, 3460083, 3460083, 2713522, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5400442, 3177413, 3275009, 2474363, 2241602]⟩,
⟨58946,112513742644,15989965019,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 125398593, 116078427, 116078427, 144568900, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74768209, 123213798, 119726616, 155854398, 169722927],[3485367, 3485367, 3485367, 3485367, 3485367, 3377111, 3377111, 3116267, 3377111, 3377111, 2672919, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5353526, 3177413, 3275009, 2472456, 2241602]⟩,
⟨51784,112331280479,10821914099,0,0,0,0,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 138328340, 104706585, 191714287, 191714287, 191714287, 191714287, 104706585, 104706585, 104706585, 104706585, 72776074, 123213798, 121316355, 155468006, 170649714],[3938723, 3938723, 3938723, 3938723, 3938723, 3671584, 3671584, 3287359, 3671584, 3671584, 2809904, 3766216, 1972748, 1972748, 1972748, 1972748, 3766216, 3766216, 3766216, 3766216, 5511974, 3177413, 3230517, 2478888, 2227058]⟩,
⟨46746,112331280479,8313939889,0,0,0,0,[125398593, 125398593, 125398593, 125398593, 125398593, 112399743, 112399743, 125398593, 112399743, 112399743, 154539202, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 77950968, 123213798, 119726616, 156471722, 169722927],[3116267, 3116267, 3116267, 3116267, 3116267, 3498839, 3498839, 3116267, 3498839, 3498839, 2494349, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5133456, 3177413, 3275009, 2462180, 2241602]⟩,
⟨49416,112331280479,10197200090,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 124060902, 111730305, 111730305, 141431582, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 73766703, 123213798, 119726616, 155660147, 169722927],[3700277, 3700277, 3700277, 3700277, 3700277, 3522105, 3522105, 3153705, 3522105, 3522105, 2741786, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5433148, 3177413, 3275009, 2475690, 2241602]⟩,
⟨48940,112433171694,10815638555,0,0,0,0,[111871235, 111871235, 111871235, 111871235, 111871235, 115434225, 115434225, 125398593, 115434225, 115434225, 144104086, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 74619830, 123213798, 119726616, 155825619, 169722927],[3517207, 3517207, 3517207, 3517207, 3517207, 3395141, 3395141, 3116267, 3395141, 3395141, 2683122, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5365264, 3177413, 3275009, 2472935, 2241602]⟩,
⟨54848,112348664622,12987216736,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095932, 125398593, 113095932, 113095932, 145784934, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 75156396, 123213798, 119726616, 155929691, 169722927],[3402140, 3402140, 3402140, 3402140, 3402140, 3474643, 3474643, 3116267, 3474643, 3474643, 2646227, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5326685, 3177413, 3275009, 2471203, 2241602]⟩,
⟨50132,112356679996,10332680918,0,0,0,0,[103166181, 103166181, 103166181, 103166181, 103166181, 109313024, 109313024, 121376849, 109313024, 109313024, 139687432, 105735340, 193597903, 193597903, 193597903, 193597903, 105735340, 105735340, 105735340, 105735340, 73209929, 123239060, 126530562, 155552156, 170719360],[3825533, 3825533, 3825533, 3825533, 3825533, 3606118, 3606118, 3228824, 3606118, 3606118, 2780071, 3730462, 1950008, 1950008, 1950008, 1950008, 3730462, 3730462, 3730462, 3730462, 5477452, 3176706, 3084587, 2477487, 2226217]⟩,
⟨72374,125377372197,27075634070,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 134698307, 134698307, 149563661, 134698307, 134698307, 158003772, 119599754, 218983186, 218983186, 202924354, 202924354, 119599754, 119599754, 119599754, 119599754, 79056941, 134074824, 131358217, 156686236, 171657981],[2789300, 2789300, 2789300, 2789300, 2789300, 2889586, 2889586, 2577171, 2889586, 2889586, 2436678, 3278560, 1705223, 1705223, 1837411, 1837411, 3278560, 3278560, 3278560, 3278560, 5056984, 2903271, 2962903, 2458609, 2214886]⟩]
private theorem success : checkAll pk1_30_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_18_0_0 lg mn ≤ 118692230050586650 := by decide +kernel
theorem cert : Cert pk1_30_18_0_0 ![5000000000000,1490000000000,0,0] 118692230050586650 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_18_0_0 118692230050586650 ≤ 121234049104783360 := by decide +kernel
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
  | none => ![1448377232244,149284153287,22504852632,382138128]
  | some i => match i.val with
    | 1 => ![440467445061,128372963888,17210015895,406356056]
    | 3 => ![415725217395,128372963888,17210015895,432056320]
    | 4 => ![415725217395,128372963888,17210015895,432056320]
    | 5 => ![1118581219324,112332060482,17180008958,530236240]
    | 7 => ![1263110759284,112332060482,17180008958,530236240]
    | 9 => ![1135073966404,112359905515,17180008958,530236240]
    | 10 => ![1172988943964,112514522647,17180008958,530236240]
    | 12 => ![1045070314138,112332060482,18527759481,539605678]
    | 13 => ![1304145977344,112332060482,17180008958,530236240]
    | 15 => ![1108680207904,112332060482,17180008958,530236240]
    | 16 => ![1163461368224,112433951697,17180008958,530236240]
    | 17 => ![1197915444544,112349444625,17180008958,530236240]
    | 18 => ![1072928714138,112357459999,18076798658,524102118]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128372183885,17208940183,135946600,2862185,100334165,3945200,[67220893, 67220893, 67220893, 67220893, 67220893, 84037095, 84037095, 93311459, 84037095, 84037095, 121449995, 91930650, 168321974, 168321974, 168321974, 168321974, 91930650, 91930650, 91930650, 91930650, 67388104, 123213799, 119726616, 148117535, 162860960],[5983445, 5983445, 5983445, 5983445, 5983445, 4747855, 4747855, 4253358, 4747855, 4747855, 3226777, 4323071, 2264922, 2264922, 2264922, 2264922, 4323071, 4323071, 4323071, 4323071, 5968274, 3177413, 3275009, 2601243, 2355825]⟩,
⟨66736,128372183885,17208940183,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 148042798, 162860960],[6207840, 6207840, 6207840, 6207840, 6207840, 4847310, 4847310, 4347140, 4847310, 4847310, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3177413, 3275009, 2602487, 2355825]⟩,
⟨66736,128372183885,17208940183,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213799, 119726616, 148042798, 162860960],[6207840, 6207840, 6207840, 6207840, 6207840, 4847310, 4847310, 4347140, 4847310, 4847310, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3177413, 3275009, 2602487, 2355825]⟩,
⟨53888,112331280479,12451561890,0,0,0,0,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 124804219, 112399742, 112399742, 141914604, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 73920895, 123213799, 119726616, 149384627, 162860960],[3667189, 3667189, 3667189, 3667189, 3667189, 3498839, 3498839, 3132902, 3498839, 3498839, 2731183, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5420879, 3177413, 3275009, 2580151, 2355825]⟩,
⟨49888,112331280479,10361101764,0,0,0,0,[121452922, 121452922, 121452922, 121452922, 121452922, 112399742, 112399742, 125398593, 112399742, 112399742, 148965514, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 76171713, 123213799, 119726616, 149821193, 162860960],[3226695, 3226695, 3226695, 3226695, 3226695, 3498839, 3498839, 3116267, 3498839, 3498839, 2587128, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5256482, 3177413, 3275009, 2572884, 2355825]⟩,
⟨53272,112359125512,13485540288,0,0,0,0,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 125398593, 113514862, 113514862, 142719201, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74177742, 123213799, 119726616, 149434445, 162860960],[3612074, 3612074, 3612074, 3612074, 3612074, 3460083, 3460083, 3116267, 3460083, 3460083, 2713522, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5400442, 3177413, 3275009, 2579322, 2355825]⟩,
⟨58946,112513742644,15989965019,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 125398593, 116078427, 116078427, 144568900, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74768209, 123213798, 119726616, 149548971, 162860960],[3485367, 3485367, 3485367, 3485367, 3485367, 3377111, 3377111, 3116267, 3377111, 3377111, 2672919, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5353526, 3177413, 3275009, 2577416, 2355825]⟩,
⟨51784,112331280479,10821914099,0,0,0,0,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 138328340, 104706585, 191714287, 191714287, 191714287, 191714287, 104706585, 104706585, 104706585, 104706585, 72776074, 123213798, 121316355, 149162579, 163787747],[3938723, 3938723, 3938723, 3938723, 3938723, 3671584, 3671584, 3287359, 3671584, 3671584, 2809904, 3766216, 1972748, 1972748, 1972748, 1972748, 3766216, 3766216, 3766216, 3766216, 5511974, 3177413, 3230517, 2583848, 2340398]⟩,
⟨46746,112331280479,8313939889,0,0,0,0,[125398593, 125398593, 125398593, 125398593, 125398593, 112399743, 112399743, 125398593, 112399743, 112399743, 150967415, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 76810768, 123213798, 119726616, 149945144, 162860960],[3116267, 3116267, 3116267, 3116267, 3116267, 3498839, 3498839, 3116267, 3498839, 3498839, 2553804, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5212294, 3177413, 3275009, 2570821, 2355825]⟩,
⟨49416,112331280479,10197200090,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 124060902, 111730305, 111730305, 141431582, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 73766703, 123213798, 119726616, 149354720, 162860960],[3700277, 3700277, 3700277, 3700277, 3700277, 3522105, 3522105, 3153705, 3522105, 3522105, 2741786, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5433148, 3177413, 3275009, 2580649, 2355825]⟩,
⟨48940,112433171694,10815638555,0,0,0,0,[111871235, 111871235, 111871235, 111871235, 111871235, 115434225, 115434225, 125398593, 115434225, 115434225, 144104086, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74619830, 123213799, 119726616, 149520192, 162860960],[3517207, 3517207, 3517207, 3517207, 3517207, 3395141, 3395141, 3116267, 3395141, 3395141, 2683122, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5365264, 3177413, 3275009, 2577895, 2355825]⟩,
⟨54848,112348664622,12987216736,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095932, 125398593, 113095932, 113095932, 145784934, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 75156396, 123213799, 119726616, 149624264, 162860960],[3402140, 3402140, 3402140, 3402140, 3402140, 3474643, 3474643, 3116267, 3474643, 3474643, 2646227, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5326685, 3177413, 3275009, 2576162, 2355825]⟩,
⟨50132,112356679996,10332680918,0,0,0,0,[103166181, 103166181, 103166181, 103166181, 103166181, 109313024, 109313024, 121376849, 109313024, 109313024, 139687432, 105735340, 193597903, 193597903, 193597903, 193597903, 105735340, 105735340, 105735340, 105735340, 73209929, 123239060, 120784151, 149246729, 163857393],[3825533, 3825533, 3825533, 3825533, 3825533, 3606118, 3606118, 3228824, 3606118, 3606118, 2780071, 3730462, 1950008, 1950008, 1950008, 1950008, 3730462, 3730462, 3730462, 3730462, 5477452, 3176706, 3245412, 2582447, 2339239]⟩,
⟨72374,149283373284,22503694195,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 134698307, 134698307, 149563661, 134698307, 134698307, 158003772, 119599754, 218983186, 218983186, 218983186, 202924354, 119599754, 119599754, 119599754, 119599754, 79056941, 129635714, 125966779, 150380809, 164796014],[2789300, 2789300, 2789300, 2789300, 2789300, 2889586, 2889586, 2577171, 2889586, 2889586, 2436678, 3278560, 1705223, 1705223, 1705223, 1837411, 3278560, 3278560, 3278560, 3278560, 5056984, 3000713, 3100365, 2563569, 2323615]⟩]
private theorem success : checkAll pk1_30_18_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_18_16_0 lg mn ≤ 116686007412851840 := by decide +kernel
theorem cert : Cert pk1_30_18_16_0 ![5000000000000,1490000000000,0,0] 116686007412851840 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_18_16_0 116686007412851840 ≤ 119227826467048550 := by decide +kernel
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
  | none => ![942322200796,128647698797,19738579353,461681268]
  | some i => match i.val with
    | 1 => ![440467429084,131011975903,16614438143,406356056]
    | 3 => ![415725206353,131011975903,16614438143,431393508]
    | 4 => ![415725206353,131011975903,16614438143,431393508]
    | 5 => ![757044002007,112236837597,16584431180,581668377]
    | 7 => ![980922002767,112190095337,16584431180,549144897]
    | 9 => ![777857413147,112272973414,16584431180,565399627]
    | 10 => ![828644003507,112323433471,16584431180,549144897]
    | 12 => ![699715666047,112190095337,16976091380,631337453]
    | 13 => ![1030461159047,112190095337,16584431180,549144897]
    | 15 => ![832988834947,112190095337,16584431180,549144897]
    | 16 => ![699715666047,112190095337,16584431180,631337453]
    | 17 => ![835221503587,112248959245,16584431180,549144897]
    | 18 => ![699715800796,112190095337,17099950280,631337453]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,131011195900,16613362431,135946600,2862185,100334165,3945200,[61152837, 61152837, 61152837, 61152837, 61152837, 90931436, 90931436, 100966662, 90931436, 90931436, 126768133, 95956174, 175692576, 175692576, 175692576, 175692576, 95956174, 95956174, 95956174, 95956174, 67388104, 123213798, 119726616, 154422962, 169722927],[6594058, 6594058, 6594058, 6594058, 6594058, 4373518, 4373518, 3918474, 4373518, 4373518, 3077938, 4130192, 2166176, 2166176, 2166176, 2166176, 4130192, 4130192, 4130192, 4130192, 5968274, 3177413, 3275009, 2496284, 2241602]⟩,
⟨66736,131011195900,16613362431,128310011,3034785,94698049,4183354,[58098201, 58098201, 58098201, 58098201, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 125561062, 95042491, 174019651, 174019651, 174019651, 174019651, 95042491, 95042491, 95042491, 95042491, 67002779, 123213798, 119726616, 154348225, 169722927],[6949780, 6949780, 6949780, 6949780, 6949780, 4457978, 4457978, 3996965, 4457978, 4457978, 3111720, 4168800, 2186373, 2186373, 2186373, 2186373, 4168800, 4168800, 4168800, 4168800, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨66736,131011195900,16613362431,128310011,3034785,94698049,4183354,[58098201, 58098201, 58098201, 58098201, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 125561062, 95042491, 174019651, 174019651, 174019651, 174019651, 95042491, 95042491, 95042491, 95042491, 67002779, 123213799, 119726616, 154348225, 169722927],[6949780, 6949780, 6949780, 6949780, 6949780, 4457978, 4457978, 3996965, 4457978, 4457978, 3111720, 4168800, 2186373, 2186373, 2186373, 2186373, 4168800, 4168800, 4168800, 4168800, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨53888,112236057594,12472685597,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 108586317, 108586318, 120614223, 108586318, 108586318, 139535502, 103503336, 193387337, 193387337, 193387337, 193387337, 103503336, 103503336, 103503336, 103503336, 71463753, 123213798, 119726616, 155213470, 169722927],[4245750, 4245750, 4245750, 4245750, 4245750, 3631375, 3631375, 3250168, 3631375, 3631375, 2783406, 3811287, 1952550, 1952550, 1952550, 1952550, 3811287, 3811287, 3811287, 3811287, 5616397, 3177413, 3275009, 2483125, 2241602]⟩,
⟨49888,112189315334,10391858249,0,0,0,0,[121051310, 121051310, 121051310, 121051310, 121051310, 106714413, 106714413, 121051310, 106714413, 106714413, 143349417, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74950300, 123213798, 119726616, 155889716, 169722927],[3237935, 3237935, 3237935, 3237935, 3237935, 3696434, 3696434, 3237935, 3696434, 3696434, 2699688, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5340936, 3177413, 3275009, 2471868, 2241602]⟩,
⟨53272,112272193411,13503866697,0,0,0,0,[96031722, 96031722, 96031722, 96031722, 96031722, 110033461, 110033461, 121051310, 110033461, 110033461, 140550891, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 71787889, 123213798, 119726616, 155276339, 169722927],[4127000, 4127000, 4127000, 4127000, 4127000, 3581079, 3581079, 3237935, 3581079, 3581079, 2761117, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5590605, 3177413, 3275009, 2482078, 2241602]⟩,
⟨58946,112322653468,16032254706,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 112054253, 112054253, 121051310, 112054253, 112054253, 143028525, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 72578809, 123213798, 119726616, 155429745, 169722927],[3862064, 3862064, 3862064, 3862064, 3862064, 3510846, 3510846, 3237935, 3510846, 3510846, 2706732, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5527671, 3177413, 3275009, 2479525, 2241602]⟩,
⟨51784,112189315334,10853589547,0,0,0,0,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 70570954, 123213798, 120188480, 155040304, 170158105],[4608298, 4608298, 4608298, 4608298, 4608298, 3764706, 3764706, 3370622, 3764706, 3764706, 2844797, 3811287, 1999346, 1999346, 1999346, 1999346, 3811287, 3811287, 3811287, 3811287, 5687438, 3177413, 3262083, 2486007, 2234358]⟩,
⟨46746,112189315334,8344546188,0,0,0,0,[121051310, 121051310, 121051310, 121051310, 121051310, 106714414, 106714414, 121051310, 106714414, 106714414, 143349417, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503336, 103503336, 103503336, 75721792, 123213798, 119726616, 156039354, 169722927],[3237935, 3237935, 3237935, 3237935, 3237935, 3696434, 3696434, 3237935, 3696434, 3696434, 2699688, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5287591, 3177413, 3275009, 2469377, 2241602]⟩,
⟨49416,112189315334,10227779254,0,0,0,0,[102838049, 102838049, 102838049, 102838049, 102838049, 106714413, 106714413, 121051310, 106714413, 106714413, 143240483, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 72646471, 123213798, 119726616, 155442869, 169722927],[3839399, 3839399, 3839399, 3839399, 3839399, 3696434, 3696434, 3237935, 3696434, 3696434, 2702079, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5522287, 3177413, 3275009, 2479306, 2241602]⟩,
⟨48940,112189315334,10866363364,0,0,0,0,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 70570954, 123213798, 119726616, 155040304, 169722927],[4608298, 4608298, 4608298, 4608298, 4608298, 3764706, 3764706, 3370622, 3764706, 3764706, 2844797, 3811287, 1999346, 1999346, 1999346, 1999346, 3811287, 3811287, 3811287, 3811287, 5687438, 3177413, 3275009, 2486007, 2241602]⟩,
⟨54848,112248179242,13009602691,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 109071757, 109071757, 121051310, 109071757, 109071757, 143349417, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 72681245, 123213798, 119726616, 155449613, 169722927],[3827750, 3827750, 3827750, 3827750, 3827750, 3614504, 3614504, 3237935, 3614504, 3614504, 2699688, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5519520, 3177413, 3275009, 2479194, 2241602]⟩,
⟨50132,112189315334,10369184558,0,0,0,0,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 70570954, 123213798, 120334539, 155040304, 170295726],[4608298, 4608298, 4608298, 4608298, 4608298, 3764706, 3764706, 3370622, 3764706, 3764706, 2844797, 3811287, 1999346, 1999346, 1999346, 1999346, 3811287, 3811287, 3811287, 3811287, 5687438, 3177413, 3257995, 2486007, 2232067]⟩,
⟨63174,128646918794,19737471516,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 121153441, 121153441, 134523979, 121153441, 121153441, 148574332, 112462211, 205914582, 205914582, 205914582, 205914582, 112462211, 112462211, 112462211, 112462211, 74349163, 127006467, 123411944, 155773121, 170902242],[3369903, 3369903, 3369903, 3369903, 3369903, 3235077, 3235077, 2893412, 3235077, 3235077, 2593640, 3496668, 1812797, 1812797, 1812797, 1812797, 3496668, 3496668, 3496668, 3496668, 5386801, 3071267, 3171868, 2473809, 2224009]⟩]
private theorem success : checkAll pk1_30_18_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_18_2_0 lg mn ≤ 110729375181976238 := by decide +kernel
theorem cert : Cert pk1_30_18_2_0 ![5000000000000,1490000000000,0,0] 110729375181976238 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_18_2_0 110729375181976238 ≤ 113163354366110848 := by decide +kernel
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
  | none => ![1448377232245,115751331838,28917888545,382135367]
  | some i => match i.val with
    | 1 => ![440467445062,124543194252,18074326317,406356056]
    | 3 => ![415725217396,124543194252,18074326317,432056320]
    | 4 => ![415725217396,124543194252,18074326317,432056320]
    | 5 => ![1071753444445,102705240120,18044319381,556763368]
    | 7 => ![1233910605165,102705240120,18044319381,556763368]
    | 9 => ![1068516339765,102829820703,18044319381,556763368]
    | 10 => ![1172988943965,103116220754,18070936825,556763368]
    | 12 => ![998335514139,102705240120,19757685952,565619512]
    | 13 => ![1376326989145,102705240120,18044319381,556763368]
    | 15 => ![1108680207905,102705240120,18044319381,556763368]
    | 16 => ![1122452966025,103319961528,18044319381,556763368]
    | 17 => ![1197915444545,102783017966,18044319381,556763368]
    | 18 => ![1137818714139,103459591617,22810150144,493598201]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124542414249,18073250605,135946600,2862185,100334165,3945200,[67220893, 67220893, 67220893, 67220893, 67220893, 75466498, 75466498, 69653538, 75466498, 75466498, 118315194, 89557786, 187224499, 187224499, 187224499, 187224499, 89557786, 89557786, 89557786, 89557786, 67388104, 123213798, 119726616, 148117535, 162860960],[5983445, 5983445, 5983445, 5983445, 5983445, 5305243, 5305243, 5762733, 5305243, 5305243, 3314511, 4442868, 2026953, 2026953, 2026953, 2026953, 4442868, 4442868, 4442868, 4442868, 5968274, 3177413, 3275009, 2601243, 2355825]⟩,
⟨66736,124542414249,18073250605,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 73453926, 73453926, 67795989, 73453926, 73453926, 117108122, 88644102, 187224499, 187224499, 187224499, 187224499, 88644102, 88644102, 88644102, 88644102, 67002779, 123213798, 119726616, 148042798, 162860960],[6207840, 6207840, 6207840, 6207840, 6207840, 5458036, 5458036, 5931267, 5458036, 5458036, 3348293, 4488997, 2026953, 2026953, 2026953, 2026953, 4488997, 4488997, 4488997, 4488997, 6003234, 3177413, 3275009, 2602487, 2355825]⟩,
⟨66736,124542414249,18073250605,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 73453926, 73453926, 67795989, 73453926, 73453926, 117108122, 88644102, 187224499, 187224499, 187224499, 187224499, 88644102, 88644102, 88644102, 88644102, 67002779, 123213798, 119726616, 148042798, 162860960],[6207840, 6207840, 6207840, 6207840, 6207840, 5458036, 5458036, 5931267, 5458036, 5458036, 3348293, 4488997, 2026953, 2026953, 2026953, 2026953, 4488997, 4488997, 4488997, 4488997, 6003234, 3177413, 3275009, 2602487, 2355825]⟩,
⟨53888,102704460117,14587121316,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 104400062, 104400062, 97630684, 104400062, 104400062, 136495289, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 73191624, 123213799, 119726616, 149243179, 162860960],[3830309, 3830309, 3830309, 3830309, 3830309, 3776869, 3776869, 4059436, 3776869, 3776869, 2850141, 3973118, 2026953, 2026953, 2026953, 2026953, 3973118, 3973118, 3973118, 3973118, 5478908, 3177413, 3275009, 2582506, 2355825]⟩,
⟨49888,102704460117,12446734469,0,0,0,0,[118645210, 118645210, 118645210, 118645210, 118645210, 104400062, 104400062, 109804656, 104400062, 104400062, 144406173, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 75716967, 123213798, 119726616, 149732991, 162860960],[3305275, 3305275, 3305275, 3305275, 3305275, 3776869, 3776869, 3589032, 3776869, 3776869, 2676491, 3973118, 2026953, 2026953, 2026953, 2026953, 3973118, 3973118, 3973118, 3973118, 5287925, 3177413, 3275009, 2574353, 2355825]⟩,
⟨53272,102829040700,15494605172,0,0,0,0,[102741905, 102741905, 102741905, 102741905, 102741905, 105515182, 105515182, 97387662, 105515182, 105515182, 136337368, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 73141212, 123213798, 119726616, 149233401, 162860960],[3843461, 3843461, 3843461, 3843461, 3843461, 3738113, 3738113, 4069705, 3738113, 3738113, 2853607, 3973118, 2026953, 2026953, 2026953, 2026953, 3973118, 3973118, 3973118, 3973118, 5482919, 3177413, 3275009, 2582669, 2355825]⟩,
⟨58946,103115440751,18069890469,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 108078747, 108078748, 105230963, 108078748, 108078748, 141434098, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 74768209, 123213799, 119726616, 149548971, 162860960],[3485367, 3485367, 3485367, 3485367, 3485367, 3649016, 3649016, 3747991, 3649016, 3649016, 2741730, 3973118, 2026953, 2026953, 2026953, 2026953, 3973118, 3973118, 3973118, 3973118, 5353526, 3177413, 3275009, 2577416, 2355825]⟩,
⟨51784,102704460117,12969862798,0,0,0,0,[95993731, 95993731, 95993731, 95993731, 95993731, 99806624, 99806624, 92118817, 99806624, 99806624, 132913570, 100607916, 198803656, 198803656, 198803656, 198803656, 100607916, 100607916, 100607916, 100607916, 72048254, 123213798, 121747506, 149021412, 163670910],[4128605, 4128605, 4128605, 4128605, 4128605, 3967491, 3967491, 4313571, 3967491, 3967491, 2928762, 3933633, 1887159, 1887159, 1887159, 1887159, 3933633, 3933633, 3933633, 3933633, 5569887, 3177413, 3218450, 2586197, 2342343]⟩,
⟨46746,102704460117,10389388376,0,0,0,0,[131707428, 131707428, 131707428, 131707428, 131707428, 104400062, 104400062, 120496567, 104400062, 104400062, 151353986, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 77934874, 123213798, 119726616, 150163174, 162860960],[2955237, 2955237, 2955237, 2955237, 2955237, 3776869, 3776869, 3253461, 3776869, 3776869, 2547370, 3973118, 2026953, 2026953, 2026953, 2026953, 3973118, 3973118, 3973118, 3973118, 5134569, 3177413, 3275009, 2567192, 2355825]⟩,
⟨49416,102704460117,12270808535,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 104400063, 104400063, 100402980, 104400063, 104400063, 138296781, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 73766703, 123213799, 119726616, 149354720, 162860960],[3700277, 3700277, 3700277, 3700277, 3700277, 3776869, 3776869, 3942292, 3776869, 3776869, 2810597, 3973118, 2026953, 2026953, 2026953, 2026953, 3973118, 3973118, 3973118, 3973118, 5433148, 3177413, 3275009, 2580649, 2355825]⟩,
⟨48940,103319181525,12711448917,0,0,0,0,[107928138, 107928138, 107928138, 107928138, 107928138, 109902430, 109902430, 101436972, 109902430, 109902430, 138968689, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 73981192, 123213799, 119726616, 149396322, 162860960],[3654250, 3654250, 3654250, 3654250, 3654250, 3585633, 3585633, 3898601, 3585633, 3585633, 2795848, 3973118, 2026953, 2026953, 2026953, 2026953, 3973118, 3973118, 3973118, 3973118, 5416081, 3177413, 3275009, 2579957, 2355825]⟩,
⟨54848,102782237963,15118408326,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 105096251, 105096252, 107102304, 105096252, 105096252, 142650132, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 75156396, 123213799, 119726616, 149624264, 162860960],[3402140, 3402140, 3402140, 3402140, 3402140, 3752673, 3752673, 3682952, 3752673, 3752673, 2715038, 3973118, 2026953, 2026953, 2026953, 2026953, 3973118, 3973118, 3973118, 3973118, 5326685, 3177413, 3275009, 2576162, 2355825]⟩,
⟨50132,103458811614,12273380846,0,0,0,0,[109405579, 109405579, 109405579, 109405579, 109405579, 111152258, 111152258, 102590530, 111152258, 111152258, 139718293, 105758699, 219428413, 219428413, 219428413, 219428413, 105758699, 105758699, 105758699, 105758699, 74220484, 123964045, 125347110, 149442735, 164019618],[3602902, 3602902, 3602902, 3602902, 3602902, 3542195, 3542195, 3849857, 3542195, 3542195, 2779394, 3729650, 1701558, 1701558, 1701558, 1701558, 3729650, 3729650, 3729650, 3729650, 5397041, 3156416, 3117708, 2579184, 2336539]⟩,
⟨72374,115750551835,28916730108,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 136413246, 136413246, 125905739, 136413246, 136413246, 154868971, 117226890, 250671240, 250671240, 202924354, 258215728, 117226890, 117226890, 117226890, 117226890, 79056941, 134074824, 132510087, 150380809, 164796014],[2789300, 2789300, 2789300, 2789300, 2789300, 2851941, 2851941, 3102074, 2851941, 2851941, 2488859, 3344969, 1444382, 1444382, 1837411, 1405741, 3344969, 3344969, 3344969, 3344969, 5056984, 2903271, 2937618, 2563569, 2323615]⟩]
private theorem success : checkAll pk1_30_22_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_22_16_0 lg mn ≤ 115246788401005572 := by decide +kernel
theorem cert : Cert pk1_30_22_16_0 ![5000000000000,1490000000000,0,0] 115246788401005572 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_22_16_0 115246788401005572 ≤ 117788607455202282 := by decide +kernel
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
  | none => ![2002550285197,139473460416,30482022444,328808023]
  | some i => match i.val with
    | 1 => ![440467756697,127599914951,17582311819,406357031]
    | 3 => ![440467756697,127599914951,17582311819,406357031]
    | 4 => ![440467756697,127599914951,17582311819,406357031]
    | 5 => ![1397627369328,112357102833,17552304857,603692510]
    | 7 => ![1449543536408,112357102833,17552304857,603692510]
    | 9 => ![1371752050788,112359905515,17552304857,603692510]
    | 10 => ![1529516376368,112829140152,17552304857,603692510]
    | 12 => ![1320535885197,112844139221,20939745203,525278789]
    | 13 => ![1821362981488,112357102833,17552304857,603692510]
    | 15 => ![1461173343148,112357102833,17552304857,603692510]
    | 16 => ![1614171728968,114298778882,19143538157,548388494]
    | 17 => ![1577562120988,112357102833,17552304857,603692510]
    | 18 => ![1628932685197,115852454197,23895770595,409060689]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126722536272,17581236107,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 80772198, 80772198, 89686247, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 4941953, 4941953, 4436383, 4941953, 4941953, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨66736,126722536272,17581236107,135946601,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 80772198, 80772198, 89686247, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 4941953, 4941953, 4436383, 4941953, 4941953, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨66736,126722536272,17581236107,135946601,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 80772198, 80772198, 89686247, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 4941953, 4941953, 4436383, 4941953, 4941953, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨53888,112356322830,12446006636,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 113402623, 113402623, 127985008, 113402623, 113402623, 118397947, 98102844, 164092029, 164092029, 164092029, 164092029, 98102844, 98102845, 98102845, 98102845, 72355659, 115463910, 112196064, 155889152, 169722927],[3519330, 3519330, 3519330, 3519330, 3519330, 3463984, 3463984, 3043881, 3463984, 3463984, 3312195, 4039485, 2335333, 2335333, 2335333, 2335333, 4039485, 4039485, 4039485, 4039485, 5545427, 3394310, 3505918, 2471878, 2241602]⟩,
⟨49888,112356322830,10355676386,0,0,0,0,[115963447, 115963447, 115963447, 115963447, 115963447, 113402623, 113402623, 128116082, 113402623, 113402623, 120930686, 98102844, 167602244, 167602244, 167602244, 167602244, 98102844, 98102844, 98102844, 98102844, 73164170, 115463911, 112196064, 156045970, 169722927],[3380329, 3380329, 3380329, 3380329, 3380329, 3463984, 3463984, 3040212, 3463984, 3463984, 3241311, 4039485, 2276902, 2276902, 2276902, 2276902, 4039485, 4039485, 4039485, 4039485, 5481093, 3394310, 3505918, 2469267, 2241602]⟩,
⟨53272,112359125512,13485540288,0,0,0,0,[109740122, 109740122, 109740122, 109740122, 109740122, 113514862, 113514862, 126042404, 113514862, 113514862, 117135605, 98102844, 162342504, 162342504, 162342504, 162342504, 98102844, 98102844, 98102844, 98102844, 71952690, 115463910, 112196064, 155810993, 169722927],[3591275, 3591275, 3591275, 3591275, 3591275, 3460083, 3460083, 3098249, 3460083, 3460083, 3347524, 4039485, 2364456, 2364456, 2364456, 2364456, 4039485, 4039485, 4039485, 4039485, 5577492, 3394310, 3505918, 2473179, 2241602]⟩,
⟨58946,112828360149,15920337446,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 118593940, 118593940, 128116082, 118593941, 118593941, 124832175, 98102844, 173009460, 173009460, 173009460, 173009460, 98102844, 98102844, 98102844, 98102844, 74409618, 115463910, 112196064, 156287536, 169722927],[3201273, 3201273, 3201273, 3201273, 3201273, 3306710, 3306710, 3040212, 3306709, 3306709, 3132119, 4039485, 2198569, 2198569, 2198569, 2198569, 4039485, 4039485, 4039485, 4039485, 5381991, 3394310, 3505918, 2465246, 2241602]⟩,
⟨51784,112843359218,10707658423,0,0,0,0,[105642827, 105642827, 105642827, 105642827, 105642827, 110051970, 110051970, 122197345, 110051970, 110051970, 114637011, 104959329, 158879611, 158879611, 158879611, 158879611, 104959329, 104959329, 104959329, 104959329, 71155079, 115948296, 116191079, 155656289, 170805546],[3733677, 3733677, 3733677, 3733677, 3733677, 3580436, 3580436, 3205861, 3580436, 3580436, 3421082, 3757432, 2422099, 2422099, 2422099, 2422099, 3757432, 3757432, 3757432, 3757432, 5640958, 3380753, 3373959, 2475754, 2225177]⟩,
⟨46746,112356322830,8308541003,0,0,0,0,[128116082, 128116082, 128116082, 128116082, 128116082, 113402623, 113402623, 128116082, 113402623, 113402623, 139069987, 98102844, 184274262, 184274262, 184274262, 184274262, 98102844, 98102844, 98102844, 98102844, 78954667, 115463910, 112196064, 157169088, 169722927],[3040212, 3040212, 3040212, 3040212, 3040212, 3463984, 3463984, 3040212, 3463984, 3463984, 2793624, 4039485, 2062571, 2062571, 2062571, 2062571, 4039485, 4039485, 4039485, 4039485, 5064055, 3394310, 3505918, 2450572, 2241602]⟩,
⟨49416,112356322830,10191805990,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 113402623, 113402623, 128116082, 113402623, 113402623, 121498049, 98102845, 168388574, 168388574, 168388574, 168388574, 98102845, 98102845, 98102845, 98102845, 73345286, 115463910, 112196064, 156081099, 169722927],[3354291, 3354291, 3354291, 3354291, 3354291, 3463984, 3463984, 3040212, 3463984, 3463984, 3225432, 4039485, 2263813, 2263813, 2263813, 2263813, 4039485, 4039485, 4039485, 4039485, 5466681, 3394310, 3505918, 2468682, 2241602]⟩,
⟨48940,114297998879,10427733956,0,0,0,0,[129133696, 129133696, 129133696, 129133696, 129133696, 129345521, 129345521, 139730928, 129345521, 129345521, 128962109, 103826708, 178733286, 178733286, 178733286, 178733286, 103826708, 103826708, 103826708, 103826708, 75727992, 117395020, 114072519, 156543246, 171490964],[3011732, 3011732, 3011732, 3011732, 3011732, 3007083, 3007083, 2779116, 3007083, 3007083, 3016535, 3797623, 2129466, 2129466, 2129466, 2129466, 3797623, 3797623, 3797623, 3797623, 5287162, 3340264, 3440701, 2460990, 2216902]⟩,
⟨54848,112356322830,12985510654,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 113402622, 113402622, 128116082, 113402622, 113402622, 127176096, 98102844, 176257986, 176257986, 176257986, 176257986, 98102844, 98102844, 98102844, 98102844, 75157854, 115463910, 112196064, 156432663, 169722927],[3093700, 3093700, 3093700, 3093700, 3093700, 3463984, 3463984, 3040212, 3463984, 3463984, 3066520, 4039485, 2159350, 2159350, 2159350, 2159350, 4039485, 4039485, 4039485, 4039485, 5326584, 3394310, 3505918, 2462830, 2241602]⟩,
⟨50132,115851674194,9570393289,0,0,0,0,[130314557, 130314557, 130314557, 130314557, 130314557, 130903669, 130903669, 145350245, 130903669, 130903669, 129682217, 117426958, 179731310, 179731310, 179731310, 179731310, 117426958, 117426958, 117426958, 117426958, 75957867, 118940240, 119676958, 156587832, 171576538],[2985812, 2985812, 2985812, 2985812, 2985812, 2972880, 2972880, 2655768, 2972880, 2972880, 2999692, 3339370, 2117417, 2117417, 2117417, 2117417, 3339370, 3339370, 3339370, 3339370, 5271268, 3297018, 3276399, 2460247, 2215869]⟩,
⟨80774,139472680413,30480817807,0,0,0,0,[160203981, 160203981, 160203981, 160203981, 160203981, 156165184, 156165184, 170456466, 156165184, 156165184, 147909254, 135422721, 204992825, 204992825, 202924354, 204992825, 135422721, 135422721, 135422721, 135422721, 81776372, 131110393, 127399722, 157716382, 172510582],[2400053, 2400053, 2400053, 2400053, 2400053, 2467283, 2467283, 2229391, 2467283, 2467283, 2604710, 2873684, 1820384, 1820384, 1837411, 1820384, 2873684, 2873684, 2873684, 2873684, 4882255, 2968343, 3060261, 2441462, 2204592]⟩]
private theorem success : checkAll pk1_30_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_24_0_0 lg mn ≤ 125497303254735971 := by decide +kernel
theorem cert : Cert pk1_30_24_0_0 ![5000000000000,1490000000000,0,0] 125497303254735971 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_24_0_0 125497303254735971 ≤ 128137584798989381 := by decide +kernel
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
  | none => ![1448377216268,130157914858,26162679460,382135475]
  | some i => match i.val with
    | 1 => ![440467429085,128372963888,17210015895,406356056]
    | 3 => ![415725206354,129249562563,17210015895,432056320]
    | 4 => ![415725206354,129249562563,17210015895,432056320]
    | 5 => ![1118581203348,112332060482,17180008933,598264470]
    | 7 => ![1263110743308,112332060482,17180008933,598264470]
    | 9 => ![1135073950428,112359905515,17180008933,598264470]
    | 10 => ![1172988927988,112514522647,17180008933,598264470]
    | 12 => ![1045070303097,112332060482,18527776079,598261484]
    | 13 => ![1377360211428,112332060482,17180008933,598264470]
    | 15 => ![1108680191928,112332060482,17180008933,598264470]
    | 16 => ![1163461352248,112433951697,17180008933,598264470]
    | 17 => ![1197915428568,112349444625,17180008933,598264470]
    | 18 => ![1067604303097,112565658240,18896257519,538604278]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128372183885,17208940183,135946600,2862185,100334165,3945200,[67220893, 67220893, 67220893, 67220893, 67220893, 84037095, 84037095, 93311459, 84037095, 84037095, 94717737, 86721645, 131272764, 131272764, 131272764, 131272764, 86721645, 86721645, 86721645, 86721645, 64796372, 115463910, 112196064, 154422962, 169722927],[5983445, 5983445, 5983445, 5983445, 5983445, 4747855, 4747855, 4253358, 4747855, 4747855, 4182522, 4588260, 2964778, 2964778, 2964778, 2964778, 4588260, 4588260, 4588260, 4588260, 6212502, 3394310, 3505918, 2496284, 2241602]⟩,
⟨66736,128372183885,17208940183,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[6207840, 6207840, 6207840, 6207840, 6207840, 4847310, 4847310, 4347140, 4847310, 4847310, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨66736,128372183885,17208940183,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[6207840, 6207840, 6207840, 6207840, 6207840, 4847310, 4847310, 4347140, 4847310, 4847310, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨53888,112331280479,12451561890,0,0,0,0,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 124804219, 112399742, 112399742, 115182346, 98102844, 159635411, 159635411, 159635411, 159635411, 98102845, 98102845, 98102845, 98102845, 71329163, 115463910, 112196064, 155690054, 169722927],[3667189, 3667189, 3667189, 3667189, 3667189, 3498839, 3498839, 3132902, 3498839, 3498839, 3402190, 4039485, 2409518, 2409518, 2409518, 2409518, 4039485, 4039485, 4039485, 4039485, 5627106, 3394310, 3505918, 2475192, 2241602]⟩,
⟨49888,112331280479,10361101764,0,0,0,0,[121452922, 121452922, 121452922, 121452922, 121452922, 112399742, 112399742, 125398593, 112399742, 112399742, 122233256, 98102844, 169407524, 169407524, 169407524, 169407524, 98102845, 98102845, 98102845, 98102845, 73579981, 115463911, 112196064, 156126620, 169722927],[3226695, 3226695, 3226695, 3226695, 3226695, 3498839, 3498839, 3116267, 3498839, 3498839, 3204856, 4039485, 2246852, 2246852, 2246852, 2246852, 4039485, 4039485, 4039485, 4039485, 5448006, 3394310, 3505918, 2467925, 2241602]⟩,
⟨53272,112359125512,13485540288,0,0,0,0,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 125398593, 113514862, 113514862, 115986943, 98102844, 160750531, 160750531, 160750531, 160750531, 98102844, 98102844, 98102844, 98102844, 71586010, 115463910, 112196064, 155739872, 169722927],[3612074, 3612074, 3612074, 3612074, 3612074, 3460083, 3460083, 3116267, 3460083, 3460083, 3379672, 4039485, 2390956, 2390956, 2390956, 2390956, 4039485, 4039485, 4039485, 4039485, 5606669, 3394310, 3505918, 2474363, 2241602]⟩,
⟨58946,112513742644,15989965019,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 125398593, 116078427, 116078427, 117836642, 98102844, 163314096, 163314096, 163314096, 163314096, 98102844, 98102844, 98102844, 98102844, 72176477, 115463910, 112196064, 155854398, 169722927],[3485367, 3485367, 3485367, 3485367, 3485367, 3377111, 3377111, 3116267, 3377111, 3377111, 3327904, 4039485, 2348283, 2348283, 2348283, 2348283, 4039485, 4039485, 4039485, 4039485, 5559685, 3394310, 3505918, 2472456, 2241602]⟩,
⟨51784,112331280479,10821914099,0,0,0,0,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 111596082, 98102844, 154665077, 154665077, 154665077, 154665077, 98102845, 98102845, 98102845, 98102845, 70184342, 115463910, 113785804, 155468006, 170649714],[3938723, 3938723, 3938723, 3938723, 3938723, 3671584, 3671584, 3287359, 3671584, 3671584, 3526770, 4039485, 2492253, 2492253, 2492253, 2492253, 4039485, 4039485, 4039485, 4039485, 5718201, 3394310, 3450666, 2478888, 2227058]⟩,
⟨46746,112331280479,8313939889,0,0,0,0,[125398593, 125398593, 125398593, 125398593, 125398593, 112399742, 112399742, 125398593, 112399742, 112399742, 127806945, 98102844, 177132302, 177132302, 177132302, 177132302, 98102844, 98102844, 98102844, 98102844, 75359236, 115463910, 112196064, 156471722, 169722927],[3116267, 3116267, 3116267, 3116267, 3116267, 3498839, 3498839, 3116267, 3498839, 3498839, 3048864, 4039485, 2148795, 2148795, 2148795, 2148795, 4039485, 4039485, 4039485, 4039485, 5312660, 3394310, 3505918, 2462180, 2241602]⟩,
⟨49416,112331280479,10197200090,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 124060902, 111730305, 111730305, 114699324, 98102844, 158965974, 158965974, 158965974, 158965974, 98102845, 98102845, 98102845, 98102845, 71174971, 115463910, 112196064, 155660147, 169722927],[3700277, 3700277, 3700277, 3700277, 3700277, 3522105, 3522105, 3153705, 3522105, 3522105, 3418916, 4039485, 2420661, 2420661, 2420661, 2420661, 4039485, 4039485, 4039485, 4039485, 5639376, 3394310, 3505918, 2475690, 2241602]⟩,
⟨48940,112433171694,10815638555,0,0,0,0,[111871235, 111871235, 111871235, 111871235, 111871235, 115434225, 115434225, 125398593, 115434225, 115434225, 117371828, 98102845, 162669894, 162669894, 162669894, 162669894, 98102845, 98102845, 98102845, 98102845, 72028098, 115463911, 112196064, 155825619, 169722927],[3517207, 3517207, 3517207, 3517207, 3517207, 3395141, 3395141, 3116267, 3395141, 3395141, 3340913, 4039485, 2359006, 2359006, 2359006, 2359006, 4039485, 4039485, 4039485, 4039485, 5571491, 3394310, 3505918, 2472935, 2241602]⟩,
⟨54848,112348664622,12987216736,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095932, 125398593, 113095932, 113095932, 119052676, 98102845, 164999442, 164999442, 164999442, 164999442, 98102845, 98102845, 98102845, 98102845, 72564664, 115463911, 112196064, 155929691, 169722927],[3402140, 3402140, 3402140, 3402140, 3402140, 3474643, 3474643, 3116267, 3474643, 3474643, 3293871, 4039485, 2320228, 2320228, 2320228, 2320228, 4039485, 4039485, 4039485, 4039485, 5528796, 3394310, 3505918, 2471203, 2241602]⟩,
⟨50132,112564878237,10287271130,0,0,0,0,[102654210, 102654210, 102654210, 102654210, 102654210, 108953018, 108953018, 120977112, 108953018, 108953018, 112695418, 103181646, 156188687, 156188687, 156188687, 156188687, 103181646, 103181646, 103181646, 103181646, 70535276, 115696237, 114220334, 155536073, 170706049],[3847167, 3847167, 3847167, 3847167, 3847167, 3618630, 3618630, 3240011, 3618630, 3618630, 3488563, 3824880, 2466892, 2466892, 2466892, 2466892, 3824880, 3824880, 3824880, 3824880, 5690277, 3387808, 3435564, 2477755, 2226378]⟩,
⟨72374,130157134855,26161521023,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 134698307, 134698307, 149563661, 134698307, 134698307, 131271514, 120189544, 181933976, 181933976, 181933976, 181933976, 120189544, 120189544, 120189544, 120189544, 76465209, 126324936, 122749702, 156686236, 171657981],[2789300, 2789300, 2789300, 2789300, 2789300, 2889586, 2889586, 2577171, 2889586, 2889586, 2964806, 3262053, 2090825, 2090825, 2090825, 2090825, 3262053, 3262053, 3262053, 3262053, 5236188, 3090341, 3190402, 2458609, 2214886]⟩]
private theorem success : checkAll pk1_30_26_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_0_0 lg mn ≤ 116913242811572546 := by decide +kernel
theorem cert : Cert pk1_30_26_0_0 ![5000000000000,1490000000000,0,0] 116913242811572546 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_0_0 116913242811572546 ≤ 119455061865769256 := by decide +kernel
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
  | none => ![942322200797,116460771943,22087021752,461677998]
  | some i => match i.val with
    | 1 => ![440467429085,131011975903,16614438143,406356056]
    | 3 => ![415725206354,131011975903,16614438143,431393508]
    | 4 => ![415725206354,131011975903,16614438143,431393508]
    | 5 => ![757044002008,112236837597,16584431180,642181724]
    | 7 => ![980922002768,112190095337,16584431180,642181724]
    | 9 => ![777857413148,112272973414,16584431180,642181724]
    | 10 => ![828644003508,112323433471,16584431180,642181724]
    | 12 => ![699715666048,112190095337,16976091380,642179228]
    | 13 => ![1017902397948,112190095337,16584431180,642181724]
    | 15 => ![823028232728,112190095337,16584431180,642181724]
    | 16 => ![681940061468,113438763916,16584431180,649210747]
    | 17 => ![835221503588,112248959245,16584431180,642181724]
    | 18 => ![686719000797,112190095337,17070707480,644405746]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,131011195900,16613362431,135946600,2862185,100334165,3945200,[61152837, 61152837, 61152837, 61152837, 61152837, 90931436, 90931436, 100966662, 90931436, 90931436, 66712717, 80791520, 92459585, 92459585, 92459585, 92459585, 80791520, 80791520, 80791520, 80791520, 60738826, 103705392, 103936882, 154422962, 169722927],[6594058, 6594058, 6594058, 6594058, 6594058, 4373518, 4373518, 3918474, 4373518, 4373518, 6029552, 4940804, 4296367, 4296367, 4296367, 4296367, 4940804, 4940804, 4940804, 4940804, 6641769, 3802749, 3792967, 2496284, 2241602]⟩,
⟨66736,131011195900,16613362431,128310011,3034785,94698049,4183354,[58098201, 58098201, 58098201, 58098201, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358206, 103936882, 154348225, 169722927],[6949780, 6949780, 6949780, 6949780, 6949780, 4457978, 4457978, 3996965, 4457978, 4457978, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨66736,131011195900,16613362431,128310011,3034785,94698049,4183354,[58098201, 58098201, 58098201, 58098201, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358206, 103936882, 154348225, 169722927],[6949780, 6949780, 6949780, 6949780, 6949780, 4457978, 4457978, 3996965, 4457978, 4457978, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨53888,112236057594,12472685597,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 108586317, 108586318, 120614223, 108586318, 108586318, 79480085, 91816082, 110154346, 110154346, 110154346, 110154346, 91816082, 91816082, 91816082, 91816082, 64814475, 104026232, 103936882, 155213470, 169722927],[4245750, 4245750, 4245750, 4245750, 4245750, 3631375, 3631375, 3250168, 3631375, 3631375, 5027726, 4328855, 3576878, 3576878, 3576878, 3576878, 4328855, 4328855, 4328855, 4328855, 6210644, 3789862, 3792967, 2483125, 2241602]⟩,
⟨49888,112189315334,10391858249,0,0,0,0,[121051310, 121051310, 121051310, 121051310, 121051310, 106714413, 106714413, 121051310, 106714413, 106714413, 90402036, 91816082, 125291476, 125291476, 125291476, 125291476, 91816082, 91816082, 91816082, 91816082, 68301022, 103936882, 103936882, 155889716, 169722927],[3237935, 3237935, 3237935, 3237935, 3237935, 3696434, 3696434, 3237935, 3696434, 3696434, 4400245, 4328855, 3119265, 3119265, 3119265, 3119265, 4328855, 4328855, 4328855, 4328855, 5885446, 3792967, 3792967, 2471868, 2241602]⟩,
⟨53272,112272193411,13503866697,0,0,0,0,[96031722, 96031722, 96031722, 96031722, 96031722, 110033461, 110033461, 121051310, 110033461, 110033461, 80495474, 91816082, 111561611, 111561611, 111561611, 111561611, 91816082, 91816082, 91816082, 91816082, 65138611, 104095307, 103936882, 155276339, 169722927],[4127000, 4127000, 4127000, 4127000, 4127000, 3581079, 3581079, 3237935, 3581079, 3581079, 4958404, 4328855, 3527968, 3527968, 3527968, 3527968, 4328855, 4328855, 4328855, 4328855, 6177382, 3787461, 3792967, 2482078, 2241602]⟩,
⟨58946,112322653468,16032254706,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 112054253, 112054253, 121051310, 112054253, 112054253, 82973108, 91816082, 114995454, 114995454, 114995454, 114995454, 91816082, 91816082, 91816082, 91816082, 65929531, 104191764, 103936882, 155429745, 169722927],[3862064, 3862064, 3862064, 3862064, 3862064, 3510846, 3510846, 3237935, 3510846, 3510846, 4811109, 4328855, 3408624, 3408624, 3408624, 3408624, 4328855, 4328855, 4328855, 4328855, 6100610, 3784109, 3792967, 2479525, 2241602]⟩,
⟨51784,112189315334,10853589547,0,0,0,0,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 76683307, 91816082, 106278189, 106278189, 106278189, 106278189, 91816082, 91816082, 91816082, 91816082, 63921676, 103936882, 104398746, 155040304, 170158105],[4608298, 4608298, 4608298, 4608298, 4608298, 3764706, 3764706, 3370622, 3764706, 3764706, 5221108, 4328855, 3711595, 3711595, 3711595, 3711595, 4328855, 4328855, 4328855, 4328855, 6302263, 3792967, 3776915, 2486007, 2234358]⟩,
⟨46746,112189315334,8344546188,0,0,0,0,[121051310, 121051310, 121051310, 121051310, 121051310, 106714413, 106714413, 121051310, 106714413, 106714413, 92206133, 91816082, 127791839, 127791839, 127791839, 127791839, 91816083, 91816082, 91816082, 91816082, 68876932, 103936882, 103936882, 156001419, 169722927],[3237935, 3237935, 3237935, 3237935, 3237935, 3696434, 3696434, 3237935, 3696434, 3696434, 4309163, 4328855, 3049287, 3049287, 3049287, 3049287, 4328855, 4328855, 4328855, 4328855, 5833194, 3792967, 3792967, 2470009, 2241602]⟩,
⟨49416,112189315334,10227779254,0,0,0,0,[101608375, 101608375, 101608375, 101608375, 101608375, 106714413, 106714413, 121051310, 106714413, 106714413, 82699147, 91816082, 114615762, 114615762, 114615762, 114615762, 91816082, 91816082, 91816083, 91816083, 65842076, 103936882, 103936882, 155412782, 169722927],[3891358, 3891358, 3891358, 3891358, 3891358, 3696434, 3696434, 3237935, 3696434, 3696434, 4827396, 4328855, 3421821, 3421821, 3421821, 3421821, 4328855, 4328855, 4328855, 4328855, 6108544, 3792967, 3792967, 2479807, 2241602]⟩,
⟨48940,113437983913,10606626543,0,0,0,0,[84190090, 84190090, 84190090, 84190090, 84190090, 103548187, 103548187, 114975802, 103548187, 103548187, 75816129, 91816082, 105076336, 105076336, 105076336, 105076336, 91816083, 91816083, 91816083, 91816083, 63644853, 106323776, 103936882, 154986611, 169722927],[4738760, 4738760, 4738760, 4738760, 4738760, 3809392, 3809392, 3409307, 3809392, 3809392, 5281068, 4328855, 3753365, 3753365, 3753365, 3753365, 4328855, 4328855, 4328855, 4328855, 6330670, 3710010, 3792967, 2486901, 2241602]⟩,
⟨54848,112248179242,13009602691,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 109071757, 109071757, 121051310, 109071757, 109071757, 83294000, 91816082, 115440190, 115440190, 115440190, 115440190, 91816082, 91816082, 91816082, 91816082, 66031967, 104049403, 103936882, 155449613, 169722927],[3827750, 3827750, 3827750, 3827750, 3827750, 3614504, 3614504, 3237935, 3614504, 3614504, 4792032, 4328855, 3394974, 3394974, 3394974, 3394974, 4328855, 4328855, 4328855, 4328855, 6091316, 3789057, 3792967, 2479194, 2241602]⟩,
⟨50132,112189315334,10369184558,0,0,0,0,[84780052, 84780052, 84780052, 84780052, 84780052, 103871289, 103871289, 115334562, 103871289, 103871289, 76049259, 91816082, 105399439, 105399439, 105399439, 105399439, 91816083, 91816083, 91816083, 91816083, 63719273, 103936882, 104510321, 155001046, 170263234],[4703687, 4703687, 4703687, 4703687, 4703687, 3795739, 3795739, 3397930, 3795739, 3795739, 5264949, 4328855, 3742136, 3742136, 3742136, 3742136, 4328855, 4328855, 4328855, 4328855, 6323033, 3792967, 3773037, 2486661, 2232608]⟩,
⟨63174,116459991940,22085913915,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 121153441, 121153441, 134523979, 121153441, 121153441, 88518916, 107199618, 122681591, 122681591, 122681591, 122681591, 107199618, 107199618, 107199618, 107199618, 67699885, 109977436, 110391600, 155773121, 170902242],[3369903, 3369903, 3369903, 3369903, 3369903, 3235077, 3235077, 2893412, 3235077, 3235077, 4495317, 3679570, 3192308, 3192308, 3192308, 3192308, 3679570, 3679570, 3679570, 3679570, 5939986, 3583027, 3568632, 2473809, 2224009]⟩]
private theorem success : checkAll pk1_30_26_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_10_0 lg mn ≤ 106521895363103446 := by decide +kernel
theorem cert : Cert pk1_30_26_10_0 ![5000000000000,1490000000000,0,0] 106521895363103446 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_10_0 106521895363103446 ≤ 108955874547238056 := by decide +kernel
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
  | none => ![1448377232244,123252516979,27483312878,382135388]
  | some i => match i.val with
    | 1 => ![440467445061,128372963888,17210015895,406356056]
    | 3 => ![415725217395,128372963888,17210015895,432056320]
    | 4 => ![415725217395,128372963888,17210015895,432056320]
    | 5 => ![1118581219324,112332060482,17180008958,598264471]
    | 7 => ![1263110759284,112332060482,17180008958,598264471]
    | 9 => ![1135073966404,112359905515,17180008958,598264471]
    | 10 => ![1172988943964,112514522647,17180008958,598264471]
    | 12 => ![1045070314138,112332060482,18527759945,598261484]
    | 13 => ![1377360227404,112332060482,17180008958,598264471]
    | 15 => ![1108680207904,112332060482,17180008958,598264471]
    | 16 => ![1163461368224,112433951697,17180008958,598264471]
    | 17 => ![1197915444544,112349444625,17180008958,598264471]
    | 18 => ![1067604314138,112565658240,23007988169,538601294]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128372183885,17208940183,135946600,2862185,100334165,3945200,[67220893, 67220893, 67220893, 67220893, 67220893, 84037095, 84037095, 93311459, 84037095, 84037095, 94717737, 86721645, 131272764, 131272764, 131272764, 131272764, 86721645, 86721645, 86721645, 86721645, 64796372, 115463910, 112196064, 148117535, 162860960],[5983445, 5983445, 5983445, 5983445, 5983445, 4747855, 4747855, 4253358, 4747855, 4747855, 4182522, 4588260, 2964778, 2964778, 2964778, 2964778, 4588260, 4588260, 4588260, 4588260, 6212502, 3394310, 3505918, 2601243, 2355825]⟩,
⟨66736,128372183885,17208940183,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 148042798, 162860960],[6207840, 6207840, 6207840, 6207840, 6207840, 4847310, 4847310, 4347140, 4847310, 4847310, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3394310, 3505918, 2602487, 2355825]⟩,
⟨66736,128372183885,17208940183,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463911, 112196064, 148042798, 162860960],[6207840, 6207840, 6207840, 6207840, 6207840, 4847310, 4847310, 4347140, 4847310, 4847310, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3394310, 3505918, 2602487, 2355825]⟩,
⟨53888,112331280479,12451561890,0,0,0,0,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 124804219, 112399742, 112399742, 115182346, 98102844, 159635411, 159635411, 159635411, 159635411, 98102845, 98102845, 98102845, 98102845, 71329163, 115463910, 112196064, 149384627, 162860960],[3667189, 3667189, 3667189, 3667189, 3667189, 3498839, 3498839, 3132902, 3498839, 3498839, 3402190, 4039485, 2409518, 2409518, 2409518, 2409518, 4039485, 4039485, 4039485, 4039485, 5627106, 3394310, 3505918, 2580151, 2355825]⟩,
⟨49888,112331280479,10361101764,0,0,0,0,[121452922, 121452922, 121452922, 121452922, 121452922, 112399742, 112399742, 125398593, 112399742, 112399742, 122233256, 98102844, 169407524, 169407524, 169407524, 169407524, 98102844, 98102844, 98102844, 98102844, 73579981, 115463910, 112196064, 149821193, 162860960],[3226695, 3226695, 3226695, 3226695, 3226695, 3498839, 3498839, 3116267, 3498839, 3498839, 3204856, 4039485, 2246852, 2246852, 2246852, 2246852, 4039485, 4039485, 4039485, 4039485, 5448006, 3394310, 3505918, 2572884, 2355825]⟩,
⟨53272,112359125512,13485540288,0,0,0,0,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 125398593, 113514862, 113514862, 115986943, 98102844, 160750531, 160750531, 160750531, 160750531, 98102844, 98102844, 98102844, 98102844, 71586010, 115463910, 112196064, 149434445, 162860960],[3612074, 3612074, 3612074, 3612074, 3612074, 3460083, 3460083, 3116267, 3460083, 3460083, 3379672, 4039485, 2390956, 2390956, 2390956, 2390956, 4039485, 4039485, 4039485, 4039485, 5606669, 3394310, 3505918, 2579322, 2355825]⟩,
⟨58946,112513742644,15989965019,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 125398593, 116078427, 116078427, 117836642, 98102844, 163314096, 163314096, 163314096, 163314096, 98102844, 98102844, 98102844, 98102844, 72176477, 115463910, 112196064, 149548971, 162860960],[3485367, 3485367, 3485367, 3485367, 3485367, 3377111, 3377111, 3116267, 3377111, 3377111, 3327904, 4039485, 2348283, 2348283, 2348283, 2348283, 4039485, 4039485, 4039485, 4039485, 5559685, 3394310, 3505918, 2577416, 2355825]⟩,
⟨51784,112331280479,10821914099,0,0,0,0,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 111596082, 98102844, 154665077, 154665077, 154665077, 154665077, 98102845, 98102845, 98102845, 98102845, 70184342, 115463910, 113785804, 149162579, 163787747],[3938723, 3938723, 3938723, 3938723, 3938723, 3671584, 3671584, 3287359, 3671584, 3671584, 3526770, 4039485, 2492253, 2492253, 2492253, 2492253, 4039485, 4039485, 4039485, 4039485, 5718201, 3394310, 3450666, 2583848, 2340398]⟩,
⟨46746,112331280479,8313939889,0,0,0,0,[125398593, 125398593, 125398593, 125398593, 125398593, 112399742, 112399742, 125398593, 112399742, 112399742, 127806945, 98102845, 177132302, 177132302, 177132302, 177132302, 98102845, 98102845, 98102844, 98102844, 75359236, 115463910, 112196064, 150166295, 162860960],[3116267, 3116267, 3116267, 3116267, 3116267, 3498839, 3498839, 3116267, 3498839, 3498839, 3048864, 4039485, 2148795, 2148795, 2148795, 2148795, 4039485, 4039485, 4039485, 4039485, 5312660, 3394310, 3505918, 2567140, 2355825]⟩,
⟨49416,112331280479,10197200090,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 124060902, 111730305, 111730305, 114699324, 98102844, 158965974, 158965974, 158965974, 158965974, 98102844, 98102844, 98102844, 98102844, 71174971, 115463910, 112196064, 149354720, 162860960],[3700277, 3700277, 3700277, 3700277, 3700277, 3522105, 3522105, 3153705, 3522105, 3522105, 3418916, 4039485, 2420661, 2420661, 2420661, 2420661, 4039485, 4039485, 4039485, 4039485, 5639376, 3394310, 3505918, 2580649, 2355825]⟩,
⟨48940,112433171694,10815638555,0,0,0,0,[111871235, 111871235, 111871235, 111871235, 111871235, 115434225, 115434225, 125398593, 115434225, 115434225, 117371828, 98102845, 162669894, 162669894, 162669894, 162669894, 98102845, 98102845, 98102845, 98102845, 72028098, 115463910, 112196064, 149520192, 162860960],[3517207, 3517207, 3517207, 3517207, 3517207, 3395141, 3395141, 3116267, 3395141, 3395141, 3340913, 4039485, 2359006, 2359006, 2359006, 2359006, 4039485, 4039485, 4039485, 4039485, 5571491, 3394310, 3505918, 2577895, 2355825]⟩,
⟨54848,112348664622,12987216736,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095932, 125398593, 113095932, 113095932, 119052676, 98102844, 164999442, 164999442, 164999442, 164999442, 98102844, 98102844, 98102844, 98102844, 72564664, 115463910, 112196064, 149624264, 162860960],[3402140, 3402140, 3402140, 3402140, 3402140, 3474643, 3474643, 3116267, 3474643, 3474643, 3293871, 4039485, 2320228, 2320228, 2320228, 2320228, 4039485, 4039485, 4039485, 4039485, 5528796, 3394310, 3505918, 2576162, 2355825]⟩,
⟨50132,112564878237,10287271130,0,0,0,0,[102654210, 102654210, 102654210, 102654210, 102654210, 108953018, 108953018, 120977112, 108953018, 108953018, 112695418, 103181646, 156188687, 156188687, 156188687, 156188687, 103181646, 103181646, 103181646, 103181646, 70535276, 115696237, 119069092, 149230646, 163844082],[3847167, 3847167, 3847167, 3847167, 3847167, 3618630, 3618630, 3240011, 3618630, 3618630, 3488563, 3824880, 2466892, 2466892, 2466892, 2466892, 3824880, 3824880, 3824880, 3824880, 5690277, 3387808, 3293411, 2582715, 2339461]⟩,
⟨72374,123251736976,27482154441,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 134698307, 134698307, 149563661, 134698307, 134698307, 131271514, 120189544, 181933976, 181933976, 181933976, 181933976, 120189544, 120189544, 120189544, 120189544, 76465209, 126324936, 124307053, 150380809, 164796014],[2789300, 2789300, 2789300, 2789300, 2789300, 2889586, 2889586, 2577171, 2889586, 2889586, 2964806, 3262053, 2090825, 2090825, 2090825, 2090825, 3262053, 3262053, 3262053, 3262053, 5236188, 3090341, 3146816, 2563569, 2323615]⟩]
private theorem success : checkAll pk1_30_26_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_16_0 lg mn ≤ 114816672047069748 := by decide +kernel
theorem cert : Cert pk1_30_26_16_0 ![5000000000000,1490000000000,0,0] 114816672047069748 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_16_0 114816672047069748 ≤ 117358491101266458 := by decide +kernel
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
  | none => ![1448377232244,124945885988,27159461922,382134875]
  | some i => match i.val with
    | 1 => ![440467445061,128372963888,17210015895,406356056]
    | 3 => ![415725217395,128372963888,17210015895,432056320]
    | 4 => ![415725217395,128372963888,17210015895,432056320]
    | 5 => ![1118581219324,112332060482,17180008958,652131509]
    | 7 => ![1263110759284,112332060482,17180008958,652131509]
    | 9 => ![1135073966404,112359905515,17180008958,652131509]
    | 10 => ![1172988943964,112514522647,17180008958,652131509]
    | 12 => ![1045070314138,112332060482,18527759721,652128730]
    | 13 => ![1377360227404,112332060482,17180008958,652131509]
    | 15 => ![1108680207904,112332060482,17180008958,652131509]
    | 16 => ![1163461368224,112433951697,17180008958,652131509]
    | 17 => ![1197915444544,112349444625,17180008958,652131509]
    | 18 => ![1063446714138,112728230837,23053730761,611679452]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128372183885,17208940183,135946600,2862185,100334165,3945200,[67220893, 67220893, 67220893, 67220893, 67220893, 84037095, 84037095, 93311459, 84037095, 84037095, 66712717, 80791520, 92459585, 92459585, 92459585, 92459585, 80791520, 80791520, 80791520, 80791520, 60738826, 103358207, 100432974, 148117535, 162860960],[5983445, 5983445, 5983445, 5983445, 5983445, 4747855, 4747855, 4253358, 4747855, 4747855, 6029552, 4940804, 4296367, 4296367, 4296367, 4296367, 4940804, 4940804, 4940804, 4940804, 6641769, 3817419, 3941025, 2601243, 2355825]⟩,
⟨66736,128372183885,17208940183,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358207, 100432974, 148042798, 162860960],[6207840, 6207840, 6207840, 6207840, 6207840, 4847310, 4847310, 4347140, 4847310, 4847310, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,128372183885,17208940183,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 100432974, 148042798, 162860960],[6207840, 6207840, 6207840, 6207840, 6207840, 4847310, 4847310, 4347140, 4847310, 4847310, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨53888,112331280479,12451561890,0,0,0,0,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 124804219, 112399742, 112399742, 87177326, 91816082, 120822232, 120822232, 120822232, 120822232, 91816082, 91816082, 91816082, 91816082, 67271617, 103358206, 100432974, 149384627, 162860960],[3667189, 3667189, 3667189, 3667189, 3667189, 3498839, 3498839, 3132902, 3498839, 3498839, 4563049, 4328855, 3244346, 3244346, 3244346, 3244346, 4328855, 4328855, 4328855, 4328855, 5978843, 3817419, 3941025, 2580151, 2355825]⟩,
⟨49888,112331280479,10361101764,0,0,0,0,[121452922, 121452922, 121452922, 121452922, 121452922, 112399742, 112399742, 125398593, 112399742, 112399742, 94228235, 91816082, 130594345, 130594345, 130594345, 130594345, 91816083, 91816083, 91816083, 91816083, 69522435, 103358207, 100432974, 149821193, 162860960],[3226695, 3226695, 3226695, 3226695, 3226695, 3498839, 3498839, 3116267, 3498839, 3498839, 4207074, 4328855, 2979670, 2979670, 2979670, 2979670, 4328855, 4328855, 4328855, 4328855, 5774628, 3817419, 3941025, 2572884, 2355825]⟩,
⟨53272,112359125512,13485540288,0,0,0,0,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 125398593, 113514862, 113514862, 87981922, 91816082, 121937352, 121937352, 121937352, 121937352, 91816082, 91816082, 91816082, 91816082, 67528464, 103358207, 100432974, 149434445, 162860960],[3612074, 3612074, 3612074, 3612074, 3612074, 3460083, 3460083, 3116267, 3460083, 3460083, 4522428, 4328855, 3213137, 3213137, 3213137, 3213137, 4328855, 4328855, 4328855, 4328855, 5955539, 3817419, 3941025, 2579322, 2355825]⟩,
⟨58946,112513742644,15989965019,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 125398593, 116078427, 116078427, 89831621, 91816082, 124500917, 124500917, 124500917, 124500917, 91816082, 91816082, 91816082, 91816082, 68118931, 103358207, 100432974, 149548971, 162860960],[3485367, 3485367, 3485367, 3485367, 3485367, 3377111, 3377111, 3116267, 3377111, 3377111, 4429043, 4328855, 3141390, 3141390, 3141390, 3141390, 4328855, 4328855, 4328855, 4328855, 5901967, 3817419, 3941025, 2577416, 2355825]⟩,
⟨51784,112331280479,10821914099,0,0,0,0,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 83591062, 91816082, 115851898, 115851898, 115851898, 115851898, 91816083, 91816083, 91816083, 91816083, 66126796, 103949432, 102022714, 149162579, 163787747],[3938723, 3938723, 3938723, 3938723, 3938723, 3671584, 3671584, 3287359, 3671584, 3671584, 4774372, 4328855, 3383451, 3383451, 3383451, 3383451, 4328855, 4328855, 4328855, 4328855, 6082712, 3792531, 3873851, 2583848, 2340398]⟩,
⟨46746,112331280479,8313939889,0,0,0,0,[125398593, 125398593, 125398593, 125398593, 125398593, 112399743, 112399743, 125398593, 112399743, 112399743, 99801924, 91816083, 138319123, 138319123, 138319123, 138319123, 91816083, 91816083, 91816083, 91816083, 71301690, 103358207, 100432974, 150166295, 162860960],[3116267, 3116267, 3116267, 3116267, 3116267, 3498839, 3498839, 3116267, 3498839, 3498839, 3967690, 4328855, 2810106, 2810106, 2810106, 2810106, 4328855, 4328855, 4328855, 4328855, 5629292, 3817419, 3941025, 2567140, 2355825]⟩,
⟨49416,112331280479,10197200090,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 124060902, 111730305, 111730305, 86694304, 91816083, 120152795, 120152795, 120152795, 120152795, 91816083, 91816083, 91816083, 91816083, 67117425, 103358207, 100432974, 149354720, 162860960],[3700277, 3700277, 3700277, 3700277, 3700277, 3522105, 3522105, 3153705, 3522105, 3522105, 4589885, 4328855, 3263082, 3263082, 3263082, 3263082, 4328855, 4328855, 4328855, 4328855, 5992833, 3817419, 3941025, 2580649, 2355825]⟩,
⟨48940,112433171694,10815638555,0,0,0,0,[111871235, 111871235, 111871235, 111871235, 111871235, 115434225, 115434225, 125398593, 115434225, 115434225, 89366808, 91816083, 123856715, 123856715, 123856715, 123856715, 91816083, 91816083, 91816083, 91816083, 67970552, 103358207, 100432974, 149520192, 162860960],[3517207, 3517207, 3517207, 3517207, 3517207, 3395141, 3395141, 3116267, 3395141, 3395141, 4452510, 4328855, 3159420, 3159420, 3159420, 3159420, 4328855, 4328855, 4328855, 4328855, 5915429, 3817419, 3941025, 2577895, 2355825]⟩,
⟨54848,112348664622,12987216736,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095932, 125398593, 113095932, 113095932, 91047655, 91816082, 126186263, 126186263, 126186263, 126186263, 91816082, 91816082, 91816082, 91816082, 68507118, 103358207, 100432974, 149624264, 162860960],[3402140, 3402140, 3402140, 3402140, 3402140, 3474643, 3474643, 3116267, 3474643, 3474643, 4367650, 4328855, 3094222, 3094222, 3094222, 3094222, 4328855, 4328855, 4328855, 4328855, 5866747, 3817419, 3941025, 2576162, 2355825]⟩,
⟨50132,112727450834,10251812680,0,0,0,0,[102254436, 102254436, 102254436, 102254436, 102254436, 108671906, 108671906, 120664976, 108671906, 108671906, 84487565, 94698049, 117094395, 117094395, 117094395, 117094395, 94698049, 94698049, 94698049, 94698049, 66412982, 104706732, 107359944, 149218087, 163833688],[3864059, 3864059, 3864059, 3864059, 3864059, 3628401, 3628401, 3248747, 3628401, 3628401, 4721075, 4183354, 3348677, 3348677, 3348677, 3348677, 4183354, 4183354, 4183354, 4183354, 6056746, 3766211, 3673998, 2582924, 2339634]⟩,
⟨72374,124945105985,27158303485,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 134698307, 134698307, 149563661, 134698307, 134698307, 103266494, 125059470, 143120797, 143120797, 143120797, 143120797, 125059470, 125059470, 125059470, 125059470, 72407663, 114219232, 112162064, 150380809, 164796014],[2789300, 2789300, 2789300, 2789300, 2789300, 2889586, 2889586, 2577171, 2889586, 2889586, 3821295, 3125758, 2704706, 2704706, 2704706, 2704706, 3125758, 3125758, 3125758, 3125758, 5541289, 3435602, 3507099, 2563569, 2323615]⟩]
private theorem success : checkAll pk1_30_26_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_24_0 lg mn ≤ 112455581994654303 := by decide +kernel
theorem cert : Cert pk1_30_26_24_0 ![5000000000000,1490000000000,0,0] 112455581994654303 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_24_0 112455581994654303 ≤ 114997401048851013 := by decide +kernel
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
  | none => ![942322211839,116460771943,22087021752,461677998]
  | some i => match i.val with
    | 1 => ![440467445062,131011975903,16614438143,406356056]
    | 3 => ![415725217396,131011975903,16614438143,431393508]
    | 4 => ![415725217396,131011975903,16614438143,431393508]
    | 5 => ![757044017985,112236837597,16584431206,642182008]
    | 7 => ![980922018745,112190095337,16584431206,642182008]
    | 9 => ![777857429125,112272973414,16584431206,642182008]
    | 10 => ![828644019485,112323433471,16584431206,642182008]
    | 12 => ![699715682025,112190095337,16976091406,642179228]
    | 13 => ![1017902413925,112190095337,16584431206,642182008]
    | 15 => ![823028248705,112190095337,16584431206,642182008]
    | 16 => ![681940077445,112190095337,16584431206,649210747]
    | 17 => ![835221519565,112248959245,16584431206,642182008]
    | 18 => ![686719011839,112190095337,17070707506,644405746]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,131011195900,16613362431,135946600,2862185,100334165,3945200,[61152837, 61152837, 61152837, 61152837, 61152837, 90931436, 90931436, 100966662, 90931436, 90931436, 66712717, 80791520, 92459585, 92459585, 92459585, 92459585, 80791520, 80791520, 80791520, 80791520, 60738826, 103358206, 100432974, 148117535, 162860960],[6594058, 6594058, 6594058, 6594058, 6594058, 4373518, 4373518, 3918474, 4373518, 4373518, 6029552, 4940804, 4296367, 4296367, 4296367, 4296367, 4940804, 4940804, 4940804, 4940804, 6641769, 3817419, 3941025, 2601243, 2355825]⟩,
⟨66736,131011195900,16613362431,128310011,3034785,94698049,4183354,[58098201, 58098201, 58098201, 58098201, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 100432974, 148042798, 162860960],[6949780, 6949780, 6949780, 6949780, 6949780, 4457978, 4457978, 3996965, 4457978, 4457978, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,131011195900,16613362431,128310011,3034785,94698049,4183354,[58098201, 58098201, 58098201, 58098201, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 100432974, 148042798, 162860960],[6949780, 6949780, 6949780, 6949780, 6949780, 4457978, 4457978, 3996965, 4457978, 4457978, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨53888,112236057594,12472685597,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 108586317, 108586318, 120614223, 108586318, 108586318, 79480085, 91816082, 110154346, 110154346, 110154346, 110154346, 91816082, 91816082, 91816082, 91816082, 64814475, 103358206, 100432974, 148908043, 162860960],[4245750, 4245750, 4245750, 4245750, 4245750, 3631375, 3631375, 3250168, 3631375, 3631375, 5027726, 4328855, 3576878, 3576878, 3576878, 3576878, 4328855, 4328855, 4328855, 4328855, 6210644, 3817419, 3941025, 2588085, 2355825]⟩,
⟨49888,112189315334,10391858249,0,0,0,0,[121051310, 121051310, 121051310, 121051310, 121051310, 106714413, 106714413, 121051310, 106714413, 106714413, 90402036, 91816082, 125291476, 125291476, 125291476, 125291476, 91816083, 91816083, 91816083, 91816083, 68301022, 103358206, 100432974, 149584289, 162860960],[3237935, 3237935, 3237935, 3237935, 3237935, 3696434, 3696434, 3237935, 3696434, 3696434, 4400245, 4328855, 3119265, 3119265, 3119265, 3119265, 4328855, 4328855, 4328855, 4328855, 5885446, 3817419, 3941025, 2576828, 2355825]⟩,
⟨53272,112272193411,13503866697,0,0,0,0,[96031722, 96031722, 96031722, 96031722, 96031722, 110033461, 110033461, 121051310, 110033461, 110033461, 80495474, 91816082, 111561611, 111561611, 111561611, 111561611, 91816082, 91816082, 91816082, 91816082, 65138611, 103358206, 100432974, 148970912, 162860960],[4127000, 4127000, 4127000, 4127000, 4127000, 3581079, 3581079, 3237935, 3581079, 3581079, 4958404, 4328855, 3527968, 3527968, 3527968, 3527968, 4328855, 4328855, 4328855, 4328855, 6177382, 3817419, 3941025, 2587038, 2355825]⟩,
⟨58946,112322653468,16032254706,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 112054253, 112054253, 121051310, 112054253, 112054253, 82973108, 91816082, 114995454, 114995454, 114995454, 114995454, 91816082, 91816082, 91816082, 91816082, 65929531, 103358206, 100432974, 149124318, 162860960],[3862064, 3862064, 3862064, 3862064, 3862064, 3510846, 3510846, 3237935, 3510846, 3510846, 4811109, 4328855, 3408624, 3408624, 3408624, 3408624, 4328855, 4328855, 4328855, 4328855, 6100610, 3817419, 3941025, 2584485, 2355825]⟩,
⟨51784,112189315334,10853589547,0,0,0,0,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 76683307, 91816082, 106278189, 106278189, 106278189, 106278189, 91816083, 91816083, 91816083, 91816083, 63921676, 103833523, 100894839, 148734877, 163296138],[4608298, 4608298, 4608298, 4608298, 4608298, 3764706, 3764706, 3370622, 3764706, 3764706, 5221108, 4328855, 3711595, 3711595, 3711595, 3711595, 4328855, 4328855, 4328855, 4328855, 6302263, 3797335, 3921509, 2590967, 2348582]⟩,
⟨46746,112189315334,8344546188,0,0,0,0,[121051310, 121051310, 121051310, 121051310, 121051310, 106714413, 106714413, 121051310, 106714413, 106714413, 92206133, 91816083, 127791839, 127791839, 127791839, 127791839, 91816083, 91816083, 91816083, 91816083, 68876932, 103358207, 100432974, 149695992, 162860960],[3237935, 3237935, 3237935, 3237935, 3237935, 3696434, 3696434, 3237935, 3696434, 3696434, 4309163, 4328855, 3049287, 3049287, 3049287, 3049287, 4328855, 4328855, 4328855, 4328855, 5833194, 3817419, 3941025, 2574968, 2355825]⟩,
⟨49416,112189315334,10227779254,0,0,0,0,[101608375, 101608375, 101608375, 101608375, 101608375, 106714413, 106714413, 121051310, 106714413, 106714413, 82699147, 91816082, 114615762, 114615762, 114615762, 114615762, 91816082, 91816083, 91816083, 91816083, 65842076, 103358206, 100432974, 149107355, 162860960],[3891358, 3891358, 3891358, 3891358, 3891358, 3696434, 3696434, 3237935, 3696434, 3696434, 4827396, 4328855, 3421821, 3421821, 3421821, 3421821, 4328855, 4328855, 4328855, 4328855, 6108544, 3817419, 3941025, 2584767, 2355825]⟩,
⟨48940,112189315334,10866363364,0,0,0,0,[84190090, 84190090, 84190090, 84190090, 84190090, 103548187, 103548187, 114975802, 103548187, 103548187, 75816129, 91816082, 105076336, 105076336, 105076336, 105076336, 91816082, 91816082, 91816082, 91816082, 63644853, 103358207, 100432974, 148681184, 162860960],[4738760, 4738760, 4738760, 4738760, 4738760, 3809392, 3809392, 3409307, 3809392, 3809392, 5281068, 4328855, 3753365, 3753365, 3753365, 3753365, 4328855, 4328855, 4328855, 4328855, 6330670, 3817419, 3941025, 2591861, 2355825]⟩,
⟨54848,112248179242,13009602691,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 109071757, 109071757, 121051310, 109071757, 109071757, 83294000, 91816082, 115440190, 115440190, 115440190, 115440190, 91816082, 91816082, 91816082, 91816082, 66031967, 103358206, 100432974, 149144186, 162860960],[3827750, 3827750, 3827750, 3827750, 3827750, 3614504, 3614504, 3237935, 3614504, 3614504, 4792032, 4328855, 3394974, 3394974, 3394974, 3394974, 4328855, 4328855, 4328855, 4328855, 6091316, 3817419, 3941025, 2584154, 2355825]⟩,
⟨50132,112189315334,10369184558,0,0,0,0,[84780052, 84780052, 84780052, 84780052, 84780052, 103871289, 103871289, 115334562, 103871289, 103871289, 76049259, 91816082, 105399439, 105399439, 105399439, 105399439, 91816083, 91816083, 91816083, 91816083, 63719273, 103948348, 101006414, 148695619, 163401267],[4703687, 4703687, 4703687, 4703687, 4703687, 3795739, 3795739, 3397930, 3795739, 3795739, 5264949, 4328855, 3742136, 3742136, 3742136, 3742136, 4328855, 4328855, 4328855, 4328855, 6323033, 3792569, 3916794, 2591621, 2346832]⟩,
⟨63174,116459991940,22085913915,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 121153441, 121153441, 134523979, 121153441, 121153441, 88518916, 107199618, 122681591, 122681591, 122681591, 122681591, 107199618, 107199618, 107199618, 107199618, 67699885, 109977436, 106887692, 149467694, 164040275],[3369903, 3369903, 3369903, 3369903, 3369903, 3235077, 3235077, 2893412, 3235077, 3235077, 4495317, 3679570, 3192308, 3192308, 3192308, 3192308, 3679570, 3679570, 3679570, 3679570, 5939986, 3583027, 3690411, 2578769, 2336195]⟩]
private theorem success : checkAll pk1_30_26_26_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_26_0 lg mn ≤ 104434322308430148 := by decide +kernel
theorem cert : Cert pk1_30_26_26_0 ![5000000000000,1490000000000,0,0] 104434322308430148 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_26_0 104434322308430148 ≤ 106868301492564758 := by decide +kernel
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
  | none => ![942322200796,118410663773,21711274141,461678174]
  | some i => match i.val with
    | 1 => ![440467429084,131011975903,16614438143,406356056]
    | 3 => ![415725206353,131011975903,16614438143,431393508]
    | 4 => ![415725206353,131011975903,16614438143,431393508]
    | 5 => ![757044002007,112236837597,16584431180,581668377]
    | 7 => ![980922002767,112190095337,16584431180,578545967]
    | 9 => ![777857413147,112272973414,16584431180,578545967]
    | 10 => ![828644003507,112323433471,16584431180,578545967]
    | 12 => ![699715666047,112190095337,16976091380,631337453]
    | 13 => ![1030461159047,112190095337,16584431180,578545967]
    | 15 => ![832988834947,112190095337,16584431180,578545967]
    | 16 => ![699715666047,112190095337,16584431180,631337453]
    | 17 => ![835221503587,112248959245,16584431180,578545967]
    | 18 => ![699715800796,112190095337,19595494359,631337453]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,131011195900,16613362431,135946600,2862185,100334165,3945200,[61152837, 61152837, 61152837, 61152837, 61152837, 90931436, 90931436, 100966662, 90931436, 90931436, 97177741, 88973974, 134682172, 134682172, 134682172, 134682172, 88973974, 88973974, 88973974, 88973974, 64796372, 115463911, 112196064, 154422962, 169722927],[6594058, 6594058, 6594058, 6594058, 6594058, 4373518, 4373518, 3918474, 4373518, 4373518, 4078575, 4472343, 2889940, 2889940, 2889940, 2889940, 4472343, 4472343, 4472343, 4472343, 6212502, 3394310, 3505918, 2496284, 2241602]⟩,
⟨66736,131011195900,16613362431,128310011,3034785,94698049,4183354,[58098201, 58098201, 58098201, 58098201, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 95970669, 87868804, 133009248, 133009248, 133009248, 133009248, 87868804, 87868804, 87868804, 87868804, 64411046, 115463910, 112196064, 154348225, 169722927],[6949780, 6949780, 6949780, 6949780, 6949780, 4457978, 4457978, 3996965, 4457978, 4457978, 4129580, 4528139, 2926661, 2926661, 2926661, 2926661, 4528139, 4528139, 4528139, 4528139, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨66736,131011195900,16613362431,128310011,3034785,94698049,4183354,[58098201, 58098201, 58098201, 58098201, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 95970669, 87868804, 133009248, 133009248, 133009248, 133009248, 87868804, 87868804, 87868804, 87868804, 64411046, 115463910, 112196064, 154348225, 169722927],[6949780, 6949780, 6949780, 6949780, 6949780, 4457978, 4457978, 3996965, 4457978, 4457978, 4129580, 4528139, 2926661, 2926661, 2926661, 2926661, 4528139, 4528139, 4528139, 4528139, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨53888,112236057594,12472685597,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 108586317, 108586318, 120614223, 108586318, 108586318, 109945109, 98102844, 152376933, 152376933, 152376933, 152376933, 98102845, 98102845, 98102845, 98102845, 68872021, 115463910, 112196064, 155213470, 169722927],[4245750, 4245750, 4245750, 4245750, 4245750, 3631375, 3631375, 3250168, 3631375, 3631375, 3584150, 4039485, 2530342, 2530342, 2530342, 2530342, 4039485, 4039485, 4039485, 4039485, 5833639, 3394310, 3505918, 2483125, 2241602]⟩,
⟨49888,112189315334,10391858249,0,0,0,0,[121051310, 121051310, 121051310, 121051310, 121051310, 106714413, 106714413, 121051310, 106714413, 106714413, 120867060, 98102844, 167514063, 167514063, 167514063, 167514063, 98102844, 98102845, 98102845, 98102845, 72358568, 115463910, 112196064, 155889716, 169722927],[3237935, 3237935, 3237935, 3237935, 3237935, 3696434, 3696434, 3237935, 3696434, 3696434, 3243092, 4039485, 2278370, 2278370, 2278370, 2278370, 4039485, 4039485, 4039485, 4039485, 5545195, 3394310, 3505918, 2471868, 2241602]⟩,
⟨53272,112272193411,13503866697,0,0,0,0,[96031722, 96031722, 96031722, 96031722, 96031722, 110033461, 110033461, 121051310, 110033461, 110033461, 110960498, 98102844, 153784198, 153784198, 153784198, 153784198, 98102845, 98102845, 98102845, 98102845, 69196157, 115463910, 112196064, 155276339, 169722927],[4127000, 4127000, 4127000, 4127000, 4127000, 3581079, 3581079, 3237935, 3581079, 3581079, 3548860, 4039485, 2506917, 2506917, 2506917, 2506917, 4039485, 4039485, 4039485, 4039485, 5804231, 3394310, 3505918, 2482078, 2241602]⟩,
⟨58946,112322653468,16032254706,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 112054253, 112054253, 121051310, 112054253, 112054253, 113438132, 98102844, 157218041, 157218041, 157218041, 157218041, 98102844, 98102844, 98102844, 98102844, 69987077, 115463910, 112196064, 155429745, 169722927],[3862064, 3862064, 3862064, 3862064, 3862064, 3510846, 3510846, 3237935, 3510846, 3510846, 3462749, 4039485, 2449757, 2449757, 2449757, 2449757, 4039485, 4039485, 4039485, 4039485, 5733898, 3394310, 3505918, 2479525, 2241602]⟩,
⟨51784,112189315334,10853589547,0,0,0,0,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 107148331, 98102844, 148500776, 148500776, 148500776, 148500776, 98102844, 98102844, 98102844, 98102844, 67979222, 115463910, 112657928, 155040304, 170158105],[4608298, 4608298, 4608298, 4608298, 4608298, 3764706, 3764706, 3370622, 3764706, 3764706, 3681353, 4039485, 2594864, 2594864, 2594864, 2594864, 4039485, 4039485, 4039485, 4039485, 5914642, 3394310, 3489866, 2486007, 2234358]⟩,
⟨46746,112189315334,8344546188,0,0,0,0,[121051310, 121051310, 121051310, 121051310, 121051310, 106714413, 106714413, 121051310, 106714413, 106714413, 123283836, 98102845, 170863562, 170863562, 170863562, 170863562, 98102845, 98102845, 98102845, 98102845, 73130060, 115463911, 112196064, 156039354, 169722927],[3237935, 3237935, 3237935, 3237935, 3237935, 3696434, 3696434, 3237935, 3696434, 3696434, 3175453, 4039485, 2224476, 2224476, 2224476, 2224476, 4039485, 4039485, 4039485, 4039485, 5483807, 3394310, 3505918, 2469377, 2241602]⟩,
⟨49416,112189315334,10227779254,0,0,0,0,[102838049, 102838049, 102838049, 102838049, 102838049, 106714413, 106714413, 121051310, 106714413, 106714413, 113650090, 98102844, 157511801, 157511801, 157511801, 157511801, 98102845, 98102844, 98102844, 98102844, 70054739, 115463910, 112196064, 155442869, 169722927],[3839399, 3839399, 3839399, 3839399, 3839399, 3696434, 3696434, 3237935, 3696434, 3696434, 3455383, 4039485, 2444867, 2444867, 2444867, 2444867, 4039485, 4039485, 4039485, 4039485, 5728514, 3394310, 3505918, 2479306, 2241602]⟩,
⟨48940,112189315334,10866363364,0,0,0,0,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 107148331, 98102844, 148500776, 148500776, 148500776, 148500776, 98102845, 98102845, 98102845, 98102845, 67979222, 115463910, 112196064, 155040304, 169722927],[4608298, 4608298, 4608298, 4608298, 4608298, 3764706, 3764706, 3370622, 3764706, 3764706, 3681353, 4039485, 2594864, 2594864, 2594864, 2594864, 4039485, 4039485, 4039485, 4039485, 5914642, 3394310, 3505918, 2486007, 2241602]⟩,
⟨54848,112248179242,13009602691,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 109071757, 109071757, 121051310, 109071757, 109071757, 113759024, 98102844, 157662778, 157662778, 157662778, 157662778, 98102844, 98102844, 98102844, 98102844, 70089513, 115463910, 112196064, 155449613, 169722927],[3827750, 3827750, 3827750, 3827750, 3827750, 3614504, 3614504, 3237935, 3614504, 3614504, 3451597, 4039485, 2442354, 2442354, 2442354, 2442354, 4039485, 4039485, 4039485, 4039485, 5725747, 3394310, 3505918, 2479194, 2241602]⟩,
⟨50132,112189315334,10369184558,0,0,0,0,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 107148331, 98102844, 148500776, 148500776, 148500776, 148500776, 98102844, 98102844, 98102844, 98102844, 67979222, 115463910, 115747238, 155040304, 170295726],[4608298, 4608298, 4608298, 4608298, 4608298, 3764706, 3764706, 3370622, 3764706, 3764706, 3681353, 4039485, 2594864, 2594864, 2594864, 2594864, 4039485, 4039485, 4039485, 4039485, 5914642, 3394310, 3386380, 2486007, 2232067]⟩,
⟨63174,118409883770,21710166304,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 121153441, 121153441, 134523979, 121153441, 121153441, 118983940, 108939289, 164904178, 164904178, 164904178, 164904178, 108939289, 108939289, 108939289, 108939289, 71757431, 121650626, 118207684, 155773121, 170902242],[3369903, 3369903, 3369903, 3369903, 3369903, 3235077, 3235077, 2893412, 3235077, 3235077, 3295795, 3619108, 2321814, 2321814, 2321814, 2321814, 3619108, 3619108, 3619108, 3619108, 5593029, 3221162, 3317520, 2473809, 2224009]⟩]
private theorem success : checkAll pk1_30_26_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_2_0 lg mn ≤ 108879462465563354 := by decide +kernel
theorem cert : Cert pk1_30_26_2_0 ![5000000000000,1490000000000,0,0] 108879462465563354 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_2_0 108879462465563354 ≤ 111313441649697964 := by decide +kernel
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
  | none => ![1448377216268,124945885988,27159461922,382134875]
  | some i => match i.val with
    | 1 => ![440467429085,128372963888,17210015895,406356056]
    | 3 => ![415725206354,128385488250,17210015895,432056320]
    | 4 => ![415725206354,128385488250,17210015895,432056320]
    | 5 => ![1118581203348,112332060482,17180008932,652131226]
    | 7 => ![1263110743308,112332060482,17180008932,652131226]
    | 9 => ![1135073950428,112359905515,17180008932,652131226]
    | 10 => ![1172988927988,112514522647,17180008932,652131226]
    | 12 => ![1045070303097,112332060482,18014117232,652128730]
    | 13 => ![1377360211428,112332060482,17180008932,652131226]
    | 15 => ![1108680191928,112332060482,17180008932,652131226]
    | 16 => ![1163461352248,113915741186,17180008932,652131226]
    | 17 => ![1197915428568,112349444625,17180008932,652131226]
    | 18 => ![1063446703097,112728230837,18055464132,621704986]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128372183885,17208940183,135946600,2862185,100334165,3945200,[67220893, 67220893, 67220893, 67220893, 67220893, 84037095, 84037095, 93311459, 84037095, 84037095, 66712717, 80791520, 92459585, 92459585, 92459585, 92459585, 80791520, 80791520, 80791520, 80791520, 60738826, 103705392, 103936882, 154422962, 169722927],[5983445, 5983445, 5983445, 5983445, 5983445, 4747855, 4747855, 4253358, 4747855, 4747855, 6029552, 4940804, 4296367, 4296367, 4296367, 4296367, 4940804, 4940804, 4940804, 4940804, 6641769, 3802749, 3792967, 2496284, 2241602]⟩,
⟨66736,128372183885,17208940183,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 103936882, 154348225, 169722927],[6207840, 6207840, 6207840, 6207840, 6207840, 4847310, 4847310, 4347140, 4847310, 4847310, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨66736,128372183885,17208940183,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353501, 103358207, 103936882, 154348225, 169722927],[6207840, 6207840, 6207840, 6207840, 6207840, 4847310, 4847310, 4347140, 4847310, 4847310, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨53888,112331280479,12451561890,0,0,0,0,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 124804219, 112399742, 112399742, 87177326, 91816082, 120822232, 120822232, 120822232, 120822232, 91816082, 91816083, 91816083, 91816083, 67271617, 103936882, 103936882, 155690054, 169722927],[3667189, 3667189, 3667189, 3667189, 3667189, 3498839, 3498839, 3132902, 3498839, 3498839, 4563049, 4328855, 3244346, 3244346, 3244346, 3244346, 4328855, 4328855, 4328855, 4328855, 5978843, 3792967, 3792967, 2475192, 2241602]⟩,
⟨49888,112331280479,10361101764,0,0,0,0,[121452922, 121452922, 121452922, 121452922, 121452922, 112399742, 112399742, 125398593, 112399742, 112399742, 94228235, 91816083, 130594345, 130594345, 130594345, 130594345, 91816083, 91816083, 91816083, 91816083, 69522435, 103936882, 103936882, 156126620, 169722927],[3226695, 3226695, 3226695, 3226695, 3226695, 3498839, 3498839, 3116267, 3498839, 3498839, 4207074, 4328855, 2979670, 2979670, 2979670, 2979670, 4328855, 4328855, 4328855, 4328855, 5774628, 3792967, 3792967, 2467925, 2241602]⟩,
⟨53272,112359125512,13485540288,0,0,0,0,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 125398593, 113514862, 113514862, 87981922, 91816082, 121937352, 121937352, 121937352, 121937352, 91816082, 91816082, 91816082, 91816082, 67528464, 103990109, 103936882, 155739872, 169722927],[3612074, 3612074, 3612074, 3612074, 3612074, 3460083, 3460083, 3116267, 3460083, 3460083, 4522428, 4328855, 3213137, 3213137, 3213137, 3213137, 4328855, 4328855, 4328855, 4328855, 5955539, 3791117, 3792967, 2474363, 2241602]⟩,
⟨58946,112513742644,15989965019,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 125398593, 116078427, 116078427, 89831621, 91816082, 124500917, 124500917, 124500917, 124500917, 91816082, 91816082, 91816082, 91816082, 68118931, 104285667, 103936882, 155854398, 169722927],[3485367, 3485367, 3485367, 3485367, 3485367, 3377111, 3377111, 3116267, 3377111, 3377111, 4429043, 4328855, 3141390, 3141390, 3141390, 3141390, 4328855, 4328855, 4328855, 4328855, 5901967, 3780845, 3792967, 2472456, 2241602]⟩,
⟨51784,112331280479,10821914099,0,0,0,0,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 83591062, 91816082, 115851898, 115851898, 115851898, 115851898, 91816083, 91816083, 91816083, 91816083, 66126796, 103936882, 104920500, 155468006, 170649714],[3938723, 3938723, 3938723, 3938723, 3938723, 3671584, 3671584, 3287359, 3671584, 3671584, 4774372, 4328855, 3383451, 3383451, 3383451, 3383451, 4328855, 4328855, 4328855, 4328855, 6082712, 3792967, 3758782, 2478888, 2227058]⟩,
⟨46746,112331280479,8313939889,0,0,0,0,[125398593, 125398593, 125398593, 125398593, 125398593, 112399742, 112399742, 125398593, 112399742, 112399742, 99801924, 91816083, 138319123, 138319123, 138319123, 138319123, 91816083, 91816083, 91816083, 91816083, 71301690, 103936882, 103936882, 156471722, 169722927],[3116267, 3116267, 3116267, 3116267, 3116267, 3498839, 3498839, 3116267, 3498839, 3498839, 3967690, 4328855, 2810106, 2810106, 2810106, 2810106, 4328855, 4328855, 4328855, 4328855, 5629292, 3792967, 3792967, 2462180, 2241602]⟩,
⟨49416,112331280479,10197200090,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 124060902, 111730305, 111730305, 86694304, 91816082, 120152795, 120152795, 120152795, 120152795, 91816082, 91816083, 91816082, 91816082, 67117425, 103936882, 103936882, 155660147, 169722927],[3700277, 3700277, 3700277, 3700277, 3700277, 3522105, 3522105, 3153705, 3522105, 3522105, 4589885, 4328855, 3263082, 3263082, 3263082, 3263082, 4328855, 4328855, 4328855, 4328855, 5992833, 3792967, 3792967, 2475690, 2241602]⟩,
⟨48940,113914961183,10507410016,0,0,0,0,[111871235, 111871235, 111871235, 111871235, 111871235, 115434225, 115434225, 125398593, 115434225, 115434225, 89366808, 91816082, 123856715, 123856715, 123856715, 123856715, 91816082, 91816082, 91816082, 91816082, 67970552, 106964169, 103936882, 155825619, 169722927],[3517207, 3517207, 3517207, 3517207, 3517207, 3395141, 3395141, 3116267, 3395141, 3395141, 4452510, 4328855, 3159420, 3159420, 3159420, 3159420, 4328855, 4328855, 4328855, 4328855, 5915429, 3687753, 3792967, 2472935, 2241602]⟩,
⟨54848,112348664622,12987216736,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095932, 125398593, 113095932, 113095932, 91047655, 91816082, 126186263, 126186263, 126186263, 126186263, 91816082, 91816082, 91816082, 91816082, 68507118, 103970112, 103936882, 155929691, 169722927],[3402140, 3402140, 3402140, 3402140, 3402140, 3474643, 3474643, 3116267, 3474643, 3474643, 4367650, 4328855, 3094222, 3094222, 3094222, 3094222, 4328855, 4328855, 4328855, 4328855, 5866747, 3791812, 3792967, 2471203, 2241602]⟩,
⟨50132,112727450834,10251812680,0,0,0,0,[102254436, 102254436, 102254436, 102254436, 102254436, 108671906, 108671906, 120664976, 108671906, 108671906, 84487565, 94698049, 117094395, 117094395, 117094395, 117094395, 94698049, 94698049, 94698049, 94698049, 66412982, 104694182, 104969259, 155523514, 170695655],[3864059, 3864059, 3864059, 3864059, 3864059, 3628401, 3628401, 3248747, 3628401, 3628401, 4721075, 4183354, 3348677, 3348677, 3348677, 3348677, 4183354, 4183354, 4183354, 4183354, 6056746, 3766647, 3757087, 2477964, 2226504]⟩,
⟨72374,124945105985,27158303485,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 134698307, 134698307, 149563661, 134698307, 134698307, 103266494, 125059470, 143120797, 143120797, 143120797, 143120797, 125059470, 125059470, 125059470, 125059470, 72407663, 114219232, 115665971, 156686236, 171657981],[2789300, 2789300, 2789300, 2789300, 2789300, 2889586, 2889586, 2577171, 2889586, 2889586, 3821295, 3125758, 2704706, 2704706, 2704706, 2704706, 3125758, 3125758, 3125758, 3125758, 5541289, 3435602, 3388655, 2458609, 2214886]⟩]
private theorem success : checkAll pk1_30_26_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_26_8_0 lg mn ≤ 114543922092731735 := by decide +kernel
theorem cert : Cert pk1_30_26_8_0 ![5000000000000,1490000000000,0,0] 114543922092731735 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_26_8_0 114543922092731735 ≤ 117085741146928445 := by decide +kernel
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
  | none => ![1448377269395,122780201625,27573641552,382135524]
  | some i => match i.val with
    | 1 => ![440467563418,128372963888,17210015895,406356056]
    | 3 => ![415724972652,128372963888,17210015895,432056320]
    | 4 => ![415724972652,128372963888,17210015895,432056320]
    | 5 => ![1118581337681,112332060482,17180008407,530236605]
    | 7 => ![1263110877641,112332060482,17180008407,530236605]
    | 9 => ![1135074084761,112359905515,17180008407,530236605]
    | 10 => ![1172989062321,112514522647,17180008407,530236605]
    | 12 => ![1045070126801,112332060482,18014116707,539605678]
    | 13 => ![1304145764641,112332060482,17180008407,530236605]
    | 15 => ![1108680326261,112332060482,17180008407,530236605]
    | 16 => ![1163461486581,112433951697,17180008407,530236605]
    | 17 => ![1197915231841,112349444625,17180008407,530236605]
    | 18 => ![1072928869395,112357459999,18076799007,524102062]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128372183885,17208940183,135946600,2862185,100334165,3945200,[67220893, 67220893, 67220893, 67220893, 67220893, 84037095, 84037095, 93311459, 84037095, 84037095, 121449995, 91930650, 168321974, 168321974, 168321974, 168321974, 91930650, 91930650, 91930650, 91930650, 67388104, 127199363, 123599381, 159667295, 175429710],[5983445, 5983445, 5983445, 5983445, 5983445, 4747855, 4747855, 4253358, 4747855, 4747855, 3226777, 4323071, 2264922, 2264922, 2264922, 2264922, 4323071, 4323071, 4323071, 4323071, 5968274, 3065869, 3166622, 2408987, 2169350]⟩,
⟨66736,128372183885,17208940183,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 127199362, 123599381, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 4847310, 4847310, 4347140, 4847310, 4847310, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨66736,128372183885,17208940183,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 127199362, 123599381, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 4847310, 4847310, 4347140, 4847310, 4847310, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨53888,112331280479,12451561890,0,0,0,0,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 124804219, 112399742, 112399742, 141914604, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 73920895, 127199362, 123599381, 160934387, 175429710],[3667189, 3667189, 3667189, 3667189, 3667189, 3498839, 3498839, 3132902, 3498839, 3498839, 2731183, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5420879, 3065869, 3166622, 2387895, 2169350]⟩,
⟨49888,112331280479,10361101764,0,0,0,0,[121452922, 121452922, 121452922, 121452922, 121452922, 112399742, 112399742, 125398593, 112399742, 112399742, 146945236, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 76171713, 127199363, 123599381, 161370953, 175429710],[3226695, 3226695, 3226695, 3226695, 3226695, 3498839, 3498839, 3116267, 3498839, 3498839, 2620757, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5256482, 3065869, 3166622, 2380628, 2169350]⟩,
⟨53272,112359125512,13485540288,0,0,0,0,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 125398593, 113514862, 113514862, 142719201, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74177742, 127199363, 123599381, 160984205, 175429710],[3612074, 3612074, 3612074, 3612074, 3612074, 3460083, 3460083, 3116267, 3460083, 3460083, 2713522, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5400442, 3065869, 3166622, 2387066, 2169350]⟩,
⟨58946,112513742644,15989965019,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 125398593, 116078427, 116078427, 144568900, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74768209, 127199362, 123599381, 161098731, 175429710],[3485367, 3485367, 3485367, 3485367, 3485367, 3377111, 3377111, 3116267, 3377111, 3377111, 2672919, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5353526, 3065869, 3166622, 2385159, 2169350]⟩,
⟨51784,112331280479,10821914099,0,0,0,0,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 138328340, 104706585, 191714287, 191714287, 191714287, 191714287, 104706585, 104706585, 104706585, 104706585, 72776074, 127199363, 124582999, 160712339, 176356497],[3938723, 3938723, 3938723, 3938723, 3938723, 3671584, 3671584, 3287359, 3671584, 3671584, 2809904, 3766216, 1972748, 1972748, 1972748, 1972748, 3766216, 3766216, 3766216, 3766216, 5511974, 3065869, 3139093, 2391591, 2158161]⟩,
⟨46746,112331280479,8313939889,0,0,0,0,[125398593, 125398593, 125398593, 125398593, 125398593, 112399742, 112399742, 125398593, 112399742, 112399742, 146945236, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 76810768, 127199363, 123599381, 161494903, 175429710],[3116267, 3116267, 3116267, 3116267, 3116267, 3498839, 3498839, 3116267, 3498839, 3498839, 2620757, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5212294, 3065869, 3166622, 2378565, 2169350]⟩,
⟨49416,112331280479,10197200090,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 124060902, 111730305, 111730305, 141431582, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 73766703, 127199363, 123599381, 160904480, 175429710],[3700277, 3700277, 3700277, 3700277, 3700277, 3522105, 3522105, 3153705, 3522105, 3522105, 2741786, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5433148, 3065869, 3166622, 2388393, 2169350]⟩,
⟨48940,112433171694,10815638555,0,0,0,0,[111871235, 111871235, 111871235, 111871235, 111871235, 115434225, 115434225, 125398593, 115434225, 115434225, 144104086, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74619830, 127199363, 123599381, 161069952, 175429710],[3517207, 3517207, 3517207, 3517207, 3517207, 3395141, 3395141, 3116267, 3395141, 3395141, 2683122, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5365264, 3065869, 3166622, 2385638, 2169350]⟩,
⟨54848,112348664622,12987216736,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095932, 125398593, 113095932, 113095932, 145784934, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 75156396, 127199363, 123599381, 161174023, 175429710],[3402140, 3402140, 3402140, 3402140, 3402140, 3474643, 3474643, 3116267, 3474643, 3474643, 2646227, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5326685, 3065869, 3166622, 2383906, 2169350]⟩,
⟨50132,112356679996,10332680918,0,0,0,0,[103166181, 103166181, 103166181, 103166181, 103166181, 109313024, 109313024, 121376849, 109313024, 109313024, 139687432, 105735340, 193597903, 193597903, 193597903, 193597903, 105735340, 105735340, 105735340, 105735340, 73209929, 127235078, 124656916, 160796489, 176426144],[3825533, 3825533, 3825533, 3825533, 3825533, 3606118, 3606118, 3228824, 3606118, 3606118, 2780071, 3730462, 1950008, 1950008, 1950008, 1950008, 3730462, 3730462, 3730462, 3730462, 5477452, 3064869, 3137024, 2390190, 2157320]⟩,
⟨72374,122779421622,27572483115,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 134698307, 134698307, 149563661, 134698307, 134698307, 158003772, 119599754, 218983186, 202924354, 218983186, 218983186, 119599754, 119599754, 119599754, 119599754, 79056941, 136663815, 135816889, 161930568, 177364765],[2789300, 2789300, 2789300, 2789300, 2789300, 2889586, 2889586, 2577171, 2889586, 2889586, 2436678, 3278560, 1705223, 1837411, 1705223, 1705223, 3278560, 3278560, 3278560, 3278560, 5056984, 2846441, 2865032, 2371313, 2145988]⟩]
private theorem success : checkAll pk1_30_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_2_0_0 lg mn ≤ 120722029551071113 := by decide +kernel
theorem cert : Cert pk1_30_2_0_0 ![5000000000000,1490000000000,0,0] 120722029551071113 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_2_0_0 120722029551071113 ≤ 123263848605267823 := by decide +kernel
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
  | none => ![942321967095,118184745289,21754809033,461678144]
  | some i => match i.val with
    | 1 => ![440467563418,131011975903,16614438143,406356056]
    | 3 => ![415724972652,131011975903,16614438143,431393508]
    | 4 => ![415724972652,131011975903,16614438143,431393508]
    | 5 => ![757044136341,112236837597,16584430655,581668377]
    | 7 => ![980516257541,112190095337,16584430655,549145201]
    | 9 => ![777857547481,112272973414,16584430655,565399627]
    | 10 => ![828644137841,112323433471,16584430655,549145201]
    | 12 => ![699715469321,112190095337,16976091755,631337453]
    | 13 => ![1030461293381,112190095337,16584430655,549145201]
    | 15 => ![832988638221,112190095337,16584430655,549145201]
    | 16 => ![699715469321,112190095337,16584430655,631337453]
    | 17 => ![835221637921,112248959245,16584430655,549145201]
    | 18 => ![699715567095,112190095337,17099949755,631337453]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,131011195900,16613362431,135946600,2862185,100334165,3945200,[61152837, 61152837, 61152837, 61152837, 61152837, 90931436, 90931436, 100966662, 90931436, 90931436, 126768133, 95956174, 175692576, 175692576, 175692576, 175692576, 95956174, 95956174, 95956174, 95956174, 67388104, 127199363, 123599381, 159667295, 175429710],[6594058, 6594058, 6594058, 6594058, 6594058, 4373518, 4373518, 3918474, 4373518, 4373518, 3077938, 4130192, 2166176, 2166176, 2166176, 2166176, 4130192, 4130192, 4130192, 4130192, 5968274, 3065869, 3166622, 2408987, 2169350]⟩,
⟨66736,131011195900,16613362431,128310011,3034785,94698049,4183354,[58098202, 58098202, 58098202, 58098202, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 125561062, 95042491, 174019651, 174019651, 174019651, 174019651, 95042491, 95042491, 95042491, 95042491, 67002779, 127199362, 123599381, 159592557, 175429710],[6949780, 6949780, 6949780, 6949780, 6949780, 4457978, 4457978, 3996965, 4457978, 4457978, 3111720, 4168800, 2186373, 2186373, 2186373, 2186373, 4168800, 4168800, 4168800, 4168800, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨66736,131011195900,16613362431,128310011,3034785,94698049,4183354,[58098201, 58098201, 58098201, 58098201, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 125561062, 95042491, 174019651, 174019651, 174019651, 174019651, 95042491, 95042491, 95042491, 95042491, 67002779, 127199362, 123599381, 159592557, 175429710],[6949780, 6949780, 6949780, 6949780, 6949780, 4457978, 4457978, 3996965, 4457978, 4457978, 3111720, 4168800, 2186373, 2186373, 2186373, 2186373, 4168800, 4168800, 4168800, 4168800, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨53888,112236057594,12472685597,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 108586317, 108586318, 120614223, 108586318, 108586318, 139535502, 103503337, 193387337, 193387337, 193387337, 193387337, 103503337, 103503337, 103503337, 103503337, 71463753, 127199363, 123599381, 160457803, 175429710],[4245750, 4245750, 4245750, 4245750, 4245750, 3631375, 3631375, 3250168, 3631375, 3631375, 2783406, 3811287, 1952550, 1952550, 1952550, 1952550, 3811287, 3811287, 3811287, 3811287, 5616397, 3065869, 3166622, 2395828, 2169350]⟩,
⟨49888,112189315334,10391858249,0,0,0,0,[121051310, 121051310, 121051310, 121051310, 121051310, 106714413, 106714413, 121051310, 106714413, 106714413, 150437644, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74943976, 127199362, 123599381, 161132823, 175429710],[3237935, 3237935, 3237935, 3237935, 3237935, 3696434, 3696434, 3237935, 3696434, 3696434, 2562623, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5341373, 3065869, 3166622, 2384592, 2169350]⟩,
⟨53272,112272193411,13503866697,0,0,0,0,[96031722, 96031722, 96031722, 96031722, 96031722, 110033461, 110033461, 121051310, 110033461, 110033461, 140550891, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 71787889, 127199362, 123599381, 160520672, 175429710],[4127000, 4127000, 4127000, 4127000, 4127000, 3581079, 3581079, 3237935, 3581079, 3581079, 2761117, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5590605, 3065869, 3166622, 2394782, 2169350]⟩,
⟨58946,112322653468,16032254706,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 112054253, 112054253, 121051310, 112054253, 112054253, 143028525, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 72578809, 127199362, 123599381, 160674078, 175429710],[3862064, 3862064, 3862064, 3862064, 3862064, 3510846, 3510846, 3237935, 3510846, 3510846, 2706732, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5527671, 3065869, 3166622, 2392228, 2169350]⟩,
⟨51784,112189315334,10853589547,0,0,0,0,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 70570954, 127199363, 124061245, 160284636, 175864889],[4608298, 4608298, 4608298, 4608298, 4608298, 3764706, 3764706, 3370622, 3764706, 3764706, 2844797, 3811287, 1999346, 1999346, 1999346, 1999346, 3811287, 3811287, 3811287, 3811287, 5687438, 3065869, 3153696, 2398711, 2164096]⟩,
⟨46746,112189315334,8344546188,0,0,0,0,[121051310, 121051310, 121051310, 121051310, 121051310, 106714413, 106714413, 121051310, 106714413, 106714413, 152874229, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 75721792, 127199362, 123599381, 161283687, 175429710],[3237935, 3237935, 3237935, 3237935, 3237935, 3696434, 3696434, 3237935, 3696434, 3696434, 2522064, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5287591, 3065869, 3166622, 2382081, 2169350]⟩,
⟨49416,112189315334,10227779254,0,0,0,0,[102838049, 102838049, 102838049, 102838049, 102838049, 106714413, 106714413, 121051310, 106714413, 106714413, 143240483, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 72646471, 127199363, 123599381, 160687201, 175429710],[3839399, 3839399, 3839399, 3839399, 3839399, 3696434, 3696434, 3237935, 3696434, 3696434, 2702079, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5522287, 3065869, 3166622, 2392010, 2169350]⟩,
⟨48940,112189315334,10866363364,0,0,0,0,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 70570954, 127199362, 123599381, 160284636, 175429710],[4608298, 4608298, 4608298, 4608298, 4608298, 3764706, 3764706, 3370622, 3764706, 3764706, 2844797, 3811287, 1999346, 1999346, 1999346, 1999346, 3811287, 3811287, 3811287, 3811287, 5687438, 3065869, 3166622, 2398711, 2169350]⟩,
⟨54848,112248179242,13009602691,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 109071757, 109071757, 121051310, 109071757, 109071757, 143349417, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 72681245, 127199362, 123599381, 160693946, 175429710],[3827750, 3827750, 3827750, 3827750, 3827750, 3614504, 3614504, 3237935, 3614504, 3614504, 2699688, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5519520, 3065869, 3166622, 2391897, 2169350]⟩,
⟨50132,112189315334,10369184558,0,0,0,0,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 70570954, 127199363, 124207304, 160284636, 176002509],[4608298, 4608298, 4608298, 4608298, 4608298, 3764706, 3764706, 3370622, 3764706, 3764706, 2844797, 3811287, 1999346, 1999346, 1999346, 1999346, 3811287, 3811287, 3811287, 3811287, 5687438, 3065869, 3149608, 2398711, 2162435]⟩,
⟨63174,118183965286,21753701196,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 121153441, 121153441, 134523979, 121153441, 121153441, 148574332, 112462211, 205914582, 205914582, 205914582, 202924354, 112462211, 112462211, 112462211, 112462211, 74349163, 132967453, 129662338, 161017453, 176609025],[3369903, 3369903, 3369903, 3369903, 3369903, 3235077, 3235077, 2893412, 3235077, 3235077, 2593640, 3496668, 1812797, 1812797, 1812797, 1837411, 3496668, 3496668, 3496668, 3496668, 5386801, 2927579, 3000128, 2386512, 2155112]⟩]
private theorem success : checkAll pk1_30_2_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_2_2_0 lg mn ≤ 112759167270754702 := by decide +kernel
theorem cert : Cert pk1_30_2_2_0 ![5000000000000,1490000000000,0,0] 112759167270754702 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_2_2_0 112759167270754702 ≤ 115193146454889312 := by decide +kernel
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
  | none => ![1448377216268,113625696617,29324408915,382135509]
  | some i => match i.val with
    | 1 => ![440467429085,124543194252,18074326317,406356056]
    | 3 => ![415725206354,124543194252,18074326317,432056320]
    | 4 => ![415725206354,124543194252,18074326317,432056320]
    | 5 => ![1071753428468,102705240120,18044319356,625764302]
    | 7 => ![1233910589188,102705240120,18044319356,625764302]
    | 9 => ![1068516323788,102829820703,18044319356,625764302]
    | 10 => ![1172988927988,103116220754,18070936825,625764302]
    | 12 => ![998335503097,102705240120,18773274356,604782373]
    | 13 => ![1376326973168,102705240120,18044319356,625764302]
    | 15 => ![1108680191928,102705240120,18044319356,625764302]
    | 16 => ![1122453281108,103319961528,18044319356,625764302]
    | 17 => ![1197915428568,102783017966,18044319356,625764302]
    | 18 => ![1137818703097,103459591617,22810165894,511188947]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124542414249,18073250605,135946600,2862185,100334165,3945200,[67220893, 67220893, 67220893, 67220893, 67220893, 75466498, 75466498, 69653538, 75466498, 75466498, 92126086, 84348781, 153603424, 153603424, 153603424, 153603424, 84348781, 84348781, 84348781, 84348781, 64796372, 115463910, 112196064, 154422962, 169722927],[5983445, 5983445, 5983445, 5983445, 5983445, 5305243, 5305243, 5762733, 5305243, 5305243, 4313204, 4729326, 2509926, 2509926, 2509926, 2509926, 4729326, 4729326, 4729326, 4729326, 6212502, 3394310, 3505918, 2496284, 2241602]⟩,
⟨66736,124542414249,18073250605,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463910, 112196064, 154348225, 169722927],[6207840, 6207840, 6207840, 6207840, 6207840, 5458036, 5458036, 5931267, 5458036, 5458036, 4374145, 4795028, 2543427, 2543427, 2543427, 2543427, 4795028, 4795028, 4795028, 4795028, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨66736,124542414249,18073250605,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463910, 112196064, 154348225, 169722927],[6207840, 6207840, 6207840, 6207840, 6207840, 5458036, 5458036, 5931267, 5458036, 5458036, 4374145, 4795028, 2543427, 2543427, 2543427, 2543427, 4795028, 4795028, 4795028, 4795028, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨53888,102704460117,14587121316,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 104400062, 104400062, 97630684, 104400062, 104400062, 110306180, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 70599892, 115463910, 112196064, 155548606, 169722927],[3830309, 3830309, 3830309, 3830309, 3830309, 3776869, 3776869, 4059436, 3776869, 3776869, 3571601, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5685135, 3394310, 3505918, 2477546, 2241602]⟩,
⟨49888,102704460117,12446734469,0,0,0,0,[118645210, 118645210, 118645210, 118645210, 118645210, 104400062, 104400062, 109804656, 104400062, 104400062, 118217065, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 73125235, 115463911, 112196064, 156038418, 169722927],[3305275, 3305275, 3305275, 3305275, 3305275, 3776869, 3776869, 3589032, 3776869, 3776869, 3317257, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5484191, 3394310, 3505918, 2469393, 2241602]⟩,
⟨53272,102829040700,15494605172,0,0,0,0,[102741905, 102741905, 102741905, 102741905, 102741905, 105515182, 105515183, 97387662, 105515183, 105515183, 110148260, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 70549480, 115463911, 112196064, 155538828, 169722927],[3843461, 3843461, 3843461, 3843461, 3843461, 3738113, 3738113, 4069705, 3738113, 3738113, 3577090, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5689147, 3394310, 3505918, 2477709, 2241602]⟩,
⟨58946,103115440751,18069890469,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 108078747, 108078748, 105230963, 108078748, 108078748, 115244990, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72176477, 115463911, 112196064, 155854398, 169722927],[3485367, 3485367, 3485367, 3485367, 3485367, 3649016, 3649016, 3747991, 3649016, 3649016, 3400437, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5559685, 3394310, 3505918, 2472456, 2241602]⟩,
⟨51784,102704460117,12969862798,0,0,0,0,[95993731, 95993731, 95993731, 95993731, 95993731, 99806624, 99806624, 92118817, 99806624, 99806624, 106724462, 95976096, 177943551, 177943551, 177943551, 177943551, 95976096, 95976096, 95976096, 95976096, 69456522, 115463911, 113055681, 155326839, 170532877],[4128605, 4128605, 4128605, 4128605, 4128605, 3967491, 3967491, 4313571, 3967491, 3967491, 3696084, 4129351, 2139001, 2139001, 2139001, 2139001, 4129351, 4129351, 4129351, 4129351, 5780608, 3394310, 3476042, 2481238, 2228469]⟩,
⟨46746,102704460117,10389388376,0,0,0,0,[131707428, 131707428, 131707428, 131707428, 131707428, 104400062, 104400062, 120496567, 104400062, 104400062, 125164877, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 75343142, 115463910, 112196064, 156468601, 169722927],[2955237, 2955237, 2955237, 2955237, 2955237, 3776869, 3776869, 3253461, 3776869, 3776869, 3122808, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5313773, 3394310, 3505918, 2462232, 2241602]⟩,
⟨49416,102704460117,12270808535,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 104400062, 104400062, 100402980, 104400062, 104400062, 112107673, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 71174971, 115463910, 112196064, 155660147, 169722927],[3700277, 3700277, 3700277, 3700277, 3700277, 3776869, 3776869, 3942292, 3776869, 3776869, 3508990, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5639376, 3394310, 3505918, 2475690, 2241602]⟩,
⟨48940,103319181525,12711448917,0,0,0,0,[107928138, 107928138, 107928138, 107928138, 107928138, 109902430, 109902430, 101436972, 109902430, 109902430, 112779581, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 71389460, 115463910, 112196064, 155701750, 169722927],[3654250, 3654250, 3654250, 3654250, 3654250, 3585633, 3585633, 3898601, 3585633, 3585633, 3485637, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5622308, 3394310, 3505918, 2474997, 2241602]⟩,
⟨54848,102782237963,15118408326,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 105096251, 105096252, 107102304, 105096252, 105096252, 116461024, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72564664, 115463910, 112196064, 155929691, 169722927],[3402140, 3402140, 3402140, 3402140, 3402140, 3752673, 3752673, 3682952, 3752673, 3752673, 3366404, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5528796, 3394310, 3505918, 2471203, 2241602]⟩,
⟨50132,103458811614,12273380846,0,0,0,0,[109405579, 109405579, 109405579, 109405579, 109405579, 111152258, 111152258, 102590530, 111152258, 111152258, 113529185, 103945026, 189289184, 189289184, 189289184, 189289184, 103945026, 103945026, 103945026, 103945026, 71628752, 116214157, 117816558, 155748162, 170881585],[3602902, 3602902, 3602902, 3602902, 3602902, 3542195, 3542195, 3849857, 3542195, 3542195, 3459585, 3792684, 2002026, 2002026, 2002026, 2002026, 3792684, 3792684, 3792684, 3792684, 5603268, 3373313, 3328466, 2474225, 2224259]⟩,
⟨72374,113624916614,29323250478,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 136413246, 136413246, 125905739, 136413246, 136413246, 128679863, 117816680, 202924354, 214550172, 202924354, 214550172, 117816680, 117816680, 117816680, 117816680, 76465209, 126324936, 125458923, 156686236, 171657981],[2789300, 2789300, 2789300, 2789300, 2789300, 2851941, 2851941, 3102074, 2851941, 2851941, 3024434, 3328463, 1837411, 1741713, 1837411, 1741713, 3328463, 3328463, 3328463, 3328463, 5236188, 3090341, 3114579, 2458609, 2214886]⟩]
private theorem success : checkAll pk1_30_30_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_0_0 lg mn ≤ 115470763288589677 := by decide +kernel
theorem cert : Cert pk1_30_30_0_0 ![5000000000000,1490000000000,0,0] 115470763288589677 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_0_0 115470763288589677 ≤ 118012582342786387 := by decide +kernel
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
  | none => ![942322200798,106163128353,24071395918,461680858]
  | some i => match i.val with
    | 1 => ![440467429086,124102328070,18173821920,406356056]
    | 3 => ![415725206355,124102328070,18173821920,431393508]
    | 4 => ![415725206355,124102328070,18173821920,431393508]
    | 5 => ![757044002009,102588107716,18143814957,666687402]
    | 7 => ![1016034888489,102588107716,18143814957,666687402]
    | 9 => ![774835166409,102616351356,18143814957,666687402]
    | 10 => ![828644003509,102666642281,18170432427,666687402]
    | 12 => ![714514379109,102588107716,18143814957,666687402]
    | 13 => ![1061357995669,102588107716,18143814957,666687402]
    | 15 => ![858971747989,102588107716,18143814957,666687402]
    | 16 => ![672098640849,103764533598,18143814957,666687402]
    | 17 => ![835221503589,102597581958,18143814957,666687402]
    | 18 => ![704846600798,102588107716,18670878357,666684801]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124101548067,18172746208,135946600,2862185,100334165,3945200,[61152837, 61152837, 61152837, 61152837, 61152837, 79299382, 79299382, 73191187, 79299382, 79299382, 64753350, 78418656, 107964386, 107964386, 107964386, 107964386, 78418656, 78418656, 78418656, 78418656, 60738826, 103705392, 103936882, 154422962, 169722927],[6594058, 6594058, 6594058, 6594058, 6594058, 5040220, 5040220, 5478943, 5040220, 5040220, 6216917, 5101118, 3652991, 3652991, 3652991, 3652991, 5101118, 5101118, 5101118, 5101118, 6641769, 3802749, 3792967, 2496284, 2241602]⟩,
⟨66736,124101548067,18172746208,128310011,3034785,94698049,4183354,[58098201, 58098201, 58098201, 58098201, 58098201, 77286811, 77286811, 71333638, 77286811, 77286811, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956849, 76956849, 76956849, 76956849, 60353500, 103358206, 103936882, 154348225, 169722927],[6949780, 6949780, 6949780, 6949780, 6949780, 5179379, 5179379, 5626750, 5179379, 5179379, 6340786, 5202194, 3722938, 3722938, 3722938, 3722938, 5202194, 5202194, 5202194, 5202194, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨66736,124101548067,18172746208,128310011,3034785,94698049,4183354,[58098201, 58098201, 58098201, 58098201, 58098201, 77286811, 77286811, 71333638, 77286811, 77286811, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358207, 103936882, 154348225, 169722927],[6949780, 6949780, 6949780, 6949780, 6949780, 5179379, 5179379, 5626750, 5179379, 5179379, 6340786, 5202194, 3722938, 3722938, 3722938, 3722938, 5202194, 5202194, 5202194, 5202194, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨53888,102587327713,14613105306,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 100586637, 100586638, 92838748, 100586637, 100586637, 77520718, 87986220, 129251642, 129251642, 129251642, 129251642, 87986220, 87986220, 87986220, 87986220, 64814475, 103936882, 103936882, 155213470, 169722927],[4245750, 4245750, 4245750, 4245750, 4245750, 3934532, 3934532, 4277224, 3934532, 3934532, 5163205, 4522211, 3009143, 3009143, 3009143, 3009143, 4522211, 4522211, 4522211, 4522211, 6210644, 3792967, 3792967, 2483125, 2241602]⟩,
⟨49888,102587327713,12472110987,0,0,0,0,[125436334, 125436334, 125436334, 125436334, 125436334, 100586637, 100586637, 112282502, 108644954, 108644954, 90155649, 87986220, 150318081, 150318081, 150318081, 150318081, 87986220, 87986220, 87986220, 87986220, 68847845, 103936882, 103936882, 155995778, 169722927],[3115211, 3115211, 3115211, 3115211, 3115211, 3934532, 3934532, 3502914, 3629337, 3629337, 4412684, 4522211, 2564613, 2564613, 2564613, 2564613, 4522211, 4522211, 4522211, 4522211, 5835833, 3792967, 3792967, 2470103, 2241602]⟩,
⟨53272,102615571353,15539607266,0,0,0,0,[95658604, 95658604, 95658604, 95658604, 95658604, 102033781, 102033781, 94174423, 102033781, 102033781, 78388666, 87986221, 130698786, 130698786, 130698786, 130698786, 87986221, 87986221, 87986221, 87986221, 65091544, 103990871, 103936882, 155267210, 169722927],[4142766, 4142766, 4142766, 4142766, 4142766, 3873383, 3873383, 4209790, 3873383, 3873383, 5103191, 4522211, 2977378, 2977378, 2977378, 2977378, 4522211, 4522211, 4522211, 4522211, 6182212, 3791091, 3792967, 2482230, 2241602]⟩,
⟨58946,102665862278,18169386071,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 104054573, 104054574, 98214122, 106410615, 106410615, 81013741, 87986220, 135075619, 135075619, 135075619, 135075619, 87986220, 87986220, 87986220, 87986220, 65929531, 104087004, 103936882, 155429745, 169722927],[3862064, 3862064, 3862064, 3862064, 3862064, 3788877, 3788877, 4034783, 3706992, 3706992, 4927593, 4522211, 2881303, 2881303, 2881303, 2881303, 4522211, 4522211, 4522211, 4522211, 6100610, 3787750, 3792967, 2479525, 2241602]⟩,
⟨51784,102587327713,12995997532,0,0,0,0,[88211587, 88211587, 88211587, 88211587, 88211587, 97127255, 97127255, 89645832, 97127255, 97127255, 75445899, 87986220, 125792260, 125792260, 125792260, 125792260, 87986220, 87986220, 87986220, 87986220, 64152143, 103936882, 103936882, 155085005, 169722927],[4510833, 4510833, 4510833, 4510833, 4510833, 4080708, 4080708, 4438423, 4080708, 4080708, 5306668, 4522211, 3105249, 3105249, 3105249, 3105249, 4522211, 4522211, 4522211, 4522211, 6278612, 3792967, 3792967, 2485263, 2241602]⟩,
⟨46746,102587327713,10414640979,0,0,0,0,[131031796, 131031796, 131031796, 131031796, 131031796, 100586637, 100586637, 115685148, 108644954, 108644954, 92366755, 87986220, 154004696, 154004696, 154004696, 154004696, 87986220, 87986220, 87986220, 87986220, 69553683, 103936882, 103936882, 156132681, 169722927],[2970068, 2970068, 2970068, 2970068, 2970068, 3934532, 3934532, 3388118, 3629337, 3629337, 4301053, 4522211, 2503246, 2503246, 2503246, 2503246, 4522211, 4522211, 4522211, 4522211, 5771792, 3792967, 3792967, 2467824, 2241602]⟩,
⟨49416,102587327713,12296038749,0,0,0,0,[106045839, 106045839, 106045839, 106045839, 106045839, 100586638, 100586638, 100490985, 108644954, 108644954, 82493291, 87986220, 137542498, 137542498, 137542498, 137542498, 87986220, 87986220, 87986220, 87986220, 66401838, 103936882, 103936882, 155521353, 169722927],[3719670, 3719670, 3719670, 3719670, 3719670, 3934532, 3934532, 3938574, 3629337, 3629337, 4839634, 4522211, 2827154, 2827154, 2827154, 2827154, 4522211, 4522211, 4522211, 4522211, 6057757, 3792967, 3792967, 2478000, 2241602]⟩,
⟨48940,103763753595,12618973029,0,0,0,0,[82975087, 82975087, 82975087, 82975087, 82975087, 93677145, 93677145, 86461474, 93677145, 93677145, 73376641, 87986220, 122342150, 122342150, 122342150, 122342150, 87986220, 87986220, 87986220, 87986220, 63491586, 106185681, 103936882, 154956884, 169722927],[4810991, 4810991, 4810991, 4810991, 4810991, 4234896, 4234896, 4603727, 4234896, 4234896, 5464186, 4522211, 3201808, 3201808, 3201808, 3201808, 4522211, 4522211, 4522211, 4522211, 6346398, 3714810, 3792967, 2487396, 2241602]⟩,
⟨54848,102596801955,15159719431,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 101072077, 101072078, 98707940, 106945645, 106945645, 81334634, 87986220, 135610649, 135610649, 135610649, 135610649, 87986220, 87986220, 87986220, 87986220, 66031967, 103954992, 103936882, 155449613, 169722927],[3827750, 3827750, 3827750, 3827750, 3827750, 3914020, 3914020, 4013916, 3688397, 3688397, 4908516, 4522211, 2869559, 2869559, 2869559, 2869559, 4522211, 4522211, 4522211, 4522211, 6091316, 3792338, 3792967, 2479194, 2241602]⟩,
⟨50132,102587327713,12463458814,0,0,0,0,[87018010, 87018010, 87018010, 87018010, 87018010, 96340857, 96340857, 88920008, 96340857, 96340857, 74974245, 87986220, 125005862, 125005862, 125005862, 125005862, 87986220, 87986220, 87986220, 87986220, 64001579, 103936882, 104558419, 155055802, 170308553],[4571093, 4571093, 4571093, 4571093, 4571093, 4113938, 4113938, 4475068, 4113938, 4113938, 5339280, 4522211, 3127258, 3127258, 3127258, 3127258, 4522211, 4522211, 4522211, 4522211, 6294063, 3792967, 3771366, 2485750, 2231853]⟩,
⟨63174,106162348350,24070288081,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 115657237, 115657237, 106748504, 115657237, 115657237, 86559549, 104172548, 144322241, 144322241, 144322241, 144322241, 104172548, 104172548, 104172548, 104172548, 67699885, 109977436, 110892768, 155773121, 170902242],[3369903, 3369903, 3369903, 3369903, 3369903, 3388899, 3388899, 3695249, 3388899, 3388899, 4597896, 3784777, 2678334, 2678334, 2678334, 2678334, 3784777, 3784777, 3784777, 3784777, 5939986, 3583027, 3551214, 2473809, 2224009]⟩]
private theorem success : checkAll pk1_30_30_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_10_0 lg mn ≤ 105169305047729313 := by decide +kernel
theorem cert : Cert pk1_30_30_10_0 ![5000000000000,1490000000000,0,0] 105169305047729313 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_10_0 105169305047729313 ≤ 107603284231863923 := by decide +kernel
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
  | none => ![1448377216268,104611552414,31048332761,382138182]
  | some i => match i.val with
    | 1 => ![440467429085,113516232823,20562914039,406356056]
    | 3 => ![415725206354,113750632414,20562914039,433304964]
    | 4 => ![415725206354,113750632414,20562914039,433304964]
    | 5 => ![1071753428468,90719532718,20532907076,755725070]
    | 7 => ![1243326928768,90719532718,20532907076,755725070]
    | 9 => ![1001533947168,90994697664,20532907076,755725070]
    | 10 => ![1172988927988,91514399850,20638520079,750265856]
    | 12 => ![985286846608,91520424577,21890198689,699266288]
    | 13 => ![1373351405888,90719532718,20532907076,755725070]
    | 15 => ![1108680191928,90719532718,20532907076,755725070]
    | 16 => ![1004379076808,92237423097,20532907076,755725070]
    | 17 => ![1197915428568,91823254502,20532907076,755725070]
    | 18 => ![1232252703097,92480070097,23425811361,645895712]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,113515452820,20561838327,135946600,2862185,100334165,3945200,[67220893, 67220893, 67220893, 67220893, 67220893, 74737790, 74737790, 53275960, 75864421, 75864421, 62445033, 75623200, 136839670, 136839670, 136839670, 136839670, 75623200, 75623200, 75623200, 75623200, 60738826, 103705392, 102812166, 154422962, 169722927],[5983445, 5983445, 5983445, 5983445, 5983445, 5355878, 5355878, 7599007, 5277729, 5277729, 6453795, 5294408, 2842581, 2842581, 2842581, 2842581, 5294408, 5294408, 5294408, 5294408, 6641769, 3802749, 3840492, 2496284, 2241602]⟩,
⟨66736,113515452820,20561838327,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 72092659, 72092659, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 102812166, 154348225, 169722927],[6207840, 6207840, 6207840, 6207840, 6207840, 5566354, 5566354, 7881696, 5476707, 5476707, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3817419, 3840492, 2497528, 2241602]⟩,
⟨66736,113515452820,20561838327,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 72092659, 72092659, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 102812166, 154348225, 169722927],[6207840, 6207840, 6207840, 6207840, 6207840, 5566354, 5566354, 7881696, 5476707, 5476707, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3817419, 3840492, 2497528, 2241602]⟩,
⟨53888,90718752715,17245962911,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 98492310, 98492310, 81253106, 115703589, 115703589, 80625128, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66542346, 103936882, 102812166, 155548606, 169722927],[3830309, 3830309, 3830309, 3830309, 3830309, 4023028, 4023028, 4913363, 3387602, 3387602, 4950696, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6045009, 3792967, 3840492, 2477546, 2241602]⟩,
⟨49888,90718752715,15043415659,0,0,0,0,[106603833, 106603833, 106603833, 106603833, 106603833, 98492310, 98492310, 94134004, 134045855, 134045855, 88995386, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 69214332, 103936882, 102812166, 156066861, 169722927],[3700277, 3700277, 3700277, 3700277, 3700277, 4023028, 4023028, 4211831, 2903907, 2903907, 4471262, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5802582, 3792967, 3840492, 2468919, 2241602]⟩,
⟨53272,90993917661,17989601866,0,0,0,0,[96301306, 96301306, 96301306, 96301306, 96301306, 100406547, 100406547, 75981388, 108196717, 108196717, 77199463, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65448792, 104462874, 102812166, 155336501, 169722927],[4115609, 4115609, 4115609, 4115609, 4115609, 3942142, 3942142, 5269641, 3644916, 3644916, 5185418, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6145551, 3774686, 3840492, 2481077, 2241602]⟩,
⟨58946,91513619847,20637473723,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 103994052, 103994052, 88853386, 126526309, 126526309, 85563937, 78169359, 146831634, 146831634, 146831634, 146831634, 78169359, 78169359, 78169359, 78169359, 68118931, 105456311, 102905321, 155854398, 169810699],[3485367, 3485367, 3485367, 3485367, 3485367, 3790980, 3790980, 4478431, 3084706, 3084706, 4657085, 5118355, 2623251, 2623251, 2623251, 2623251, 5118355, 5118355, 5118355, 5118355, 5901967, 3740159, 3836556, 2472456, 2240141]⟩,
⟨51784,91519644574,15465433411,0,0,0,0,[94739065, 94739065, 94739065, 94739065, 94739065, 104022218, 104022218, 74761620, 106459780, 106459780, 76406834, 82768741, 155471013, 155471013, 155471013, 155471013, 82768741, 82768741, 82768741, 82768741, 65195766, 105467828, 104413138, 155287425, 170500255],[4181621, 4181621, 4181621, 4181621, 4181621, 3790001, 3790001, 5353982, 3705284, 3705284, 5240224, 4823259, 2478838, 2478838, 2478838, 2478838, 4823259, 4823259, 4823259, 4823259, 6171517, 3739759, 3776415, 2481894, 2228863]⟩,
⟨46746,90718752715,12973389881,0,0,0,0,[106603833, 106603833, 106603833, 106603833, 106603833, 98492310, 98492310, 103895605, 138733145, 138733145, 95338665, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 71239257, 103936882, 102812166, 156459613, 169722927],[3700277, 3700277, 3700277, 3700277, 3700277, 4023028, 4023028, 3794712, 2801018, 2801018, 4156285, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5634260, 3792967, 3840492, 2462382, 2241602]⟩,
⟨49416,90718752715,14852519126,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 98492310, 98492310, 84025403, 119651311, 119651311, 82426620, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67117425, 103936882, 102812166, 155660147, 169722927],[3700277, 3700277, 3700277, 3700277, 3700277, 4023028, 4023028, 4748551, 3277117, 3277117, 4843598, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5992833, 3792967, 3840492, 2475690, 2241602]⟩,
⟨48940,92236643094,15016739006,0,0,0,0,[96574877, 96574877, 96574877, 96574877, 96574877, 107374248, 107374248, 76194987, 108500879, 108500879, 77338263, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 65493100, 105806695, 102812166, 155345095, 169722927],[4104049, 4104049, 4104049, 4104049, 4104049, 3673501, 3673501, 5254872, 3634345, 3634345, 5175821, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6141004, 3727982, 3840492, 2480934, 2241602]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 105437974, 105437974, 90724727, 129191079, 129191079, 86779971, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 68507118, 105806695, 102812166, 155929691, 169722927],[3402140, 3402140, 3402140, 3402140, 3402140, 3740797, 3740797, 4383954, 3010473, 3010473, 4584792, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5866747, 3727982, 3840492, 2471203, 2241602]⟩,
⟨50132,92479290094,14668106830,0,0,0,0,[118485792, 118485792, 118485792, 118485792, 118485792, 108508644, 108508644, 93302609, 132861957, 132861957, 88455129, 88292530, 165846779, 165846779, 165846779, 165846779, 88292530, 88292530, 88292530, 88292530, 69041869, 107302240, 106224002, 156033410, 171117670],[3309736, 3309736, 3309736, 3309736, 3309736, 3634075, 3634075, 4253805, 2929895, 2929895, 4498538, 4506747, 2306124, 2306124, 2306124, 2306124, 4506747, 4506747, 4506747, 4506747, 5818229, 3676004, 3713478, 2469476, 2221409]⟩,
⟨72374,104610772411,31047174324,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 149274338, 149274338, 109528162, 155966978, 155966978, 98998810, 115591104, 216942228, 216942228, 216942228, 216942228, 115591104, 115591104, 115591104, 115591104, 72407663, 114219232, 115173299, 156686236, 171657981],[2789300, 2789300, 2789300, 2789300, 2789300, 2581987, 2581987, 3598641, 2470582, 2470582, 4001626, 3390750, 1722023, 1722023, 1722023, 1722023, 3390750, 3390750, 3390750, 3390750, 5541289, 3435602, 3402443, 2458609, 2214886]⟩]
private theorem success : checkAll pk1_30_30_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_12_0 lg mn ≤ 111949325828957764 := by decide +kernel
theorem cert : Cert pk1_30_30_12_0 ![5000000000000,1490000000000,0,0] 111949325828957764 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_12_0 111949325828957764 ≤ 114491144883154474 := by decide +kernel
end pk1_30_30_12_0_v
end
end Band78A1.Early80

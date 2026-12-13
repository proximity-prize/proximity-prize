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
def pk1_30_30_14_0 : Profile := ⟨HS220, ML436, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk1_30_30_14_0_seedTab (i : ℕ) : Mass := ML277.getD i (fun _ => 0)
private theorem pk1_30_30_14_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_14_0.cutWeight 0) i k = pk1_30_30_14_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_14_0.cutWeight 0) pk1_30_30_14_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_14_0_seedLimit_eq : pk1_30_30_14_0.seedLimit = (54120940653571 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_14_0.cutWeight 0) pk1_30_30_14_0.history pk1_30_30_14_0_seedTab pk1_30_30_14_0_seedRun]; decide +kernel
private def pk1_30_30_14_0_pointTab (i : ℕ) : Mass := ML278.getD i (fun _ => 0)
private theorem pk1_30_30_14_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_14_0.cutWeight 2) i k = pk1_30_30_14_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_14_0.cutWeight 2) pk1_30_30_14_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_14_0_pointLimit_eq : pk1_30_30_14_0.pointLimit = 519663806096 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_14_0.cutWeight 2) (fun _ => pk1_30_30_14_0.initialMass) pk1_30_30_14_0_pointTab pk1_30_30_14_0_pointRun]; decide +kernel
theorem pk1_30_30_14_0_valid : pk1_30_30_14_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_14_0 W97 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_14_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_14_0

section Prof_pk1_30_30_16_0
def pk1_30_30_16_0 : Profile := ⟨HS221, ML437, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk1_30_30_16_0_seedTab (i : ℕ) : Mass := ML280.getD i (fun _ => 0)
private theorem pk1_30_30_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_16_0.cutWeight 0) i k = pk1_30_30_16_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_16_0.cutWeight 0) pk1_30_30_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_16_0_seedLimit_eq : pk1_30_30_16_0.seedLimit = (60805568571050 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_16_0.cutWeight 0) pk1_30_30_16_0.history pk1_30_30_16_0_seedTab pk1_30_30_16_0_seedRun]; decide +kernel
private def pk1_30_30_16_0_pointTab (i : ℕ) : Mass := ML281.getD i (fun _ => 0)
private theorem pk1_30_30_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_16_0.cutWeight 2) i k = pk1_30_30_16_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_16_0.cutWeight 2) pk1_30_30_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_16_0_pointLimit_eq : pk1_30_30_16_0.pointLimit = 545787794896 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_16_0.cutWeight 2) (fun _ => pk1_30_30_16_0.initialMass) pk1_30_30_16_0_pointTab pk1_30_30_16_0_pointRun]; decide +kernel
theorem pk1_30_30_16_0_valid : pk1_30_30_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_16_0 W98 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_16_0

section Prof_pk1_30_30_24_0
def pk1_30_30_24_0 : Profile := ⟨HS222, ML438, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk1_30_30_24_0_seedTab (i : ℕ) : Mass := ML439.getD i (fun _ => 0)
private theorem pk1_30_30_24_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_24_0.cutWeight 0) i k = pk1_30_30_24_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_24_0.cutWeight 0) pk1_30_30_24_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_24_0_seedLimit_eq : pk1_30_30_24_0.seedLimit = (59162017570671 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_24_0.cutWeight 0) pk1_30_30_24_0.history pk1_30_30_24_0_seedTab pk1_30_30_24_0_seedRun]; decide +kernel
private def pk1_30_30_24_0_pointTab (i : ℕ) : Mass := ML440.getD i (fun _ => 0)
private theorem pk1_30_30_24_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_24_0.cutWeight 2) i k = pk1_30_30_24_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_24_0.cutWeight 2) pk1_30_30_24_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_24_0_pointLimit_eq : pk1_30_30_24_0.pointLimit = 545787794896 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_24_0.cutWeight 2) (fun _ => pk1_30_30_24_0.initialMass) pk1_30_30_24_0_pointTab pk1_30_30_24_0_pointRun]; decide +kernel
theorem pk1_30_30_24_0_valid : pk1_30_30_24_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_24_0 W147 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_24_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_24_0

section Prof_pk1_30_30_26_0
def pk1_30_30_26_0 : Profile := ⟨HS223, ML441, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk1_30_30_26_0_seedTab (i : ℕ) : Mass := ML287.getD i (fun _ => 0)
private theorem pk1_30_30_26_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_26_0.cutWeight 0) i k = pk1_30_30_26_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_26_0.cutWeight 0) pk1_30_30_26_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_26_0_seedLimit_eq : pk1_30_30_26_0.seedLimit = (54713908044621 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_26_0.cutWeight 0) pk1_30_30_26_0.history pk1_30_30_26_0_seedTab pk1_30_30_26_0_seedRun]; decide +kernel
private def pk1_30_30_26_0_pointTab (i : ℕ) : Mass := ML288.getD i (fun _ => 0)
private theorem pk1_30_30_26_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_26_0.cutWeight 2) i k = pk1_30_30_26_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_26_0.cutWeight 2) pk1_30_30_26_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_26_0_pointLimit_eq : pk1_30_30_26_0.pointLimit = 519663806096 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_26_0.cutWeight 2) (fun _ => pk1_30_30_26_0.initialMass) pk1_30_30_26_0_pointTab pk1_30_30_26_0_pointRun]; decide +kernel
theorem pk1_30_30_26_0_valid : pk1_30_30_26_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_26_0 W100 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_26_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_26_0

section Prof_pk1_30_30_28_0
def pk1_30_30_28_0 : Profile := ⟨HS224, ML442, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk1_30_30_28_0_seedTab (i : ℕ) : Mass := ML443.getD i (fun _ => 0)
private theorem pk1_30_30_28_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_28_0.cutWeight 0) i k = pk1_30_30_28_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_28_0.cutWeight 0) pk1_30_30_28_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_28_0_seedLimit_eq : pk1_30_30_28_0.seedLimit = (58580369039761 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_28_0.cutWeight 0) pk1_30_30_28_0.history pk1_30_30_28_0_seedTab pk1_30_30_28_0_seedRun]; decide +kernel
private def pk1_30_30_28_0_pointTab (i : ℕ) : Mass := ML444.getD i (fun _ => 0)
private theorem pk1_30_30_28_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_28_0.cutWeight 2) i k = pk1_30_30_28_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_28_0.cutWeight 2) pk1_30_30_28_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_28_0_pointLimit_eq : pk1_30_30_28_0.pointLimit = 545787794896 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_28_0.cutWeight 2) (fun _ => pk1_30_30_28_0.initialMass) pk1_30_30_28_0_pointTab pk1_30_30_28_0_pointRun]; decide +kernel
theorem pk1_30_30_28_0_valid : pk1_30_30_28_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_28_0 W148 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_28_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_28_0

section Prof_pk1_30_30_2_0
def pk1_30_30_2_0 : Profile := ⟨HS225, ML445, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk1_30_30_2_0_seedTab (i : ℕ) : Mass := ML446.getD i (fun _ => 0)
private theorem pk1_30_30_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_2_0.cutWeight 0) i k = pk1_30_30_2_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_2_0.cutWeight 0) pk1_30_30_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_2_0_seedLimit_eq : pk1_30_30_2_0.seedLimit = (56357459045000 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_2_0.cutWeight 0) pk1_30_30_2_0.history pk1_30_30_2_0_seedTab pk1_30_30_2_0_seedRun]; decide +kernel
private def pk1_30_30_2_0_pointTab (i : ℕ) : Mass := ML447.getD i (fun _ => 0)
private theorem pk1_30_30_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_2_0.cutWeight 2) i k = pk1_30_30_2_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_2_0.cutWeight 2) pk1_30_30_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_2_0_pointLimit_eq : pk1_30_30_2_0.pointLimit = 519663806096 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_2_0.cutWeight 2) (fun _ => pk1_30_30_2_0.initialMass) pk1_30_30_2_0_pointTab pk1_30_30_2_0_pointRun]; decide +kernel
theorem pk1_30_30_2_0_valid : pk1_30_30_2_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_2_0 W149 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_2_0

section Prof_pk1_30_30_30_0
def pk1_30_30_30_0 : Profile := ⟨HS226, ML448, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk1_30_30_30_0_seedTab (i : ℕ) : Mass := ML290.getD i (fun _ => 0)
private theorem pk1_30_30_30_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_30_0.cutWeight 0) i k = pk1_30_30_30_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_30_0.cutWeight 0) pk1_30_30_30_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_30_0_seedLimit_eq : pk1_30_30_30_0.seedLimit = (54120940653571 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_30_0.cutWeight 0) pk1_30_30_30_0.history pk1_30_30_30_0_seedTab pk1_30_30_30_0_seedRun]; decide +kernel
private def pk1_30_30_30_0_pointTab (i : ℕ) : Mass := ML291.getD i (fun _ => 0)
private theorem pk1_30_30_30_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_30_0.cutWeight 2) i k = pk1_30_30_30_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_30_0.cutWeight 2) pk1_30_30_30_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_30_0_pointLimit_eq : pk1_30_30_30_0.pointLimit = 519663806096 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_30_0.cutWeight 2) (fun _ => pk1_30_30_30_0.initialMass) pk1_30_30_30_0_pointTab pk1_30_30_30_0_pointRun]; decide +kernel
theorem pk1_30_30_30_0_valid : pk1_30_30_30_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_30_0 W101 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_30_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_30_0

section Prof_pk1_30_30_4_0
def pk1_30_30_4_0 : Profile := ⟨HS227, ML449, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk1_30_30_4_0_seedTab (i : ℕ) : Mass := ML450.getD i (fun _ => 0)
private theorem pk1_30_30_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_4_0.cutWeight 0) i k = pk1_30_30_4_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_4_0.cutWeight 0) pk1_30_30_4_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_4_0_seedLimit_eq : pk1_30_30_4_0.seedLimit = (60252960753960 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_4_0.cutWeight 0) pk1_30_30_4_0.history pk1_30_30_4_0_seedTab pk1_30_30_4_0_seedRun]; decide +kernel
private def pk1_30_30_4_0_pointTab (i : ℕ) : Mass := ML451.getD i (fun _ => 0)
private theorem pk1_30_30_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_4_0.cutWeight 2) i k = pk1_30_30_4_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_4_0.cutWeight 2) pk1_30_30_4_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_4_0_pointLimit_eq : pk1_30_30_4_0.pointLimit = 545787794896 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_4_0.cutWeight 2) (fun _ => pk1_30_30_4_0.initialMass) pk1_30_30_4_0_pointTab pk1_30_30_4_0_pointRun]; decide +kernel
theorem pk1_30_30_4_0_valid : pk1_30_30_4_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_4_0 W150 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_4_0

section Prof_pk1_30_30_8_0
def pk1_30_30_8_0 : Profile := ⟨HS228, ML452, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk1_30_30_8_0_seedTab (i : ℕ) : Mass := ML453.getD i (fun _ => 0)
private theorem pk1_30_30_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_8_0.cutWeight 0) i k = pk1_30_30_8_0_seedTab i k := running_eq_table_fast 25 (pk1_30_30_8_0.cutWeight 0) pk1_30_30_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_8_0_seedLimit_eq : pk1_30_30_8_0.seedLimit = (59162017570671 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_8_0.cutWeight 0) pk1_30_30_8_0.history pk1_30_30_8_0_seedTab pk1_30_30_8_0_seedRun]; decide +kernel
private def pk1_30_30_8_0_pointTab (i : ℕ) : Mass := ML454.getD i (fun _ => 0)
private theorem pk1_30_30_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_8_0.cutWeight 2) i k = pk1_30_30_8_0_pointTab i k := running_eq_table_fast 25 (pk1_30_30_8_0.cutWeight 2) pk1_30_30_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_8_0_pointLimit_eq : pk1_30_30_8_0.pointLimit = 545787794896 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_30_30_8_0.cutWeight 2) (fun _ => pk1_30_30_8_0.initialMass) pk1_30_30_8_0_pointTab pk1_30_30_8_0_pointRun]; decide +kernel
theorem pk1_30_30_8_0_valid : pk1_30_30_8_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_8_0 W151 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_8_0

section Prof_pk2_0_0_0_0
def pk2_0_0_0_0 : Profile := ⟨HS229, ML455, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def pk2_0_0_0_0_seedTab (i : ℕ) : Mass := ML456.getD i (fun _ => 0)
private theorem pk2_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_0_0_0_0.cutWeight 0) i k = pk2_0_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_0_0_0_0.cutWeight 0) pk2_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_0_0_0_0_seedLimit_eq : pk2_0_0_0_0.seedLimit = (81588447205433 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_0_0_0_0.cutWeight 0) pk2_0_0_0_0.history pk2_0_0_0_0_seedTab pk2_0_0_0_0_seedRun]; decide +kernel
private def pk2_0_0_0_0_pointTab (i : ℕ) : Mass := ML457.getD i (fun _ => 0)
private theorem pk2_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_0_0_0_0.cutWeight 2) i k = pk2_0_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_0_0_0_0.cutWeight 2) pk2_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_0_0_0_0_pointLimit_eq : pk2_0_0_0_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_0_0_0_0.cutWeight 2) (fun _ => pk2_0_0_0_0.initialMass) pk2_0_0_0_0_pointTab pk2_0_0_0_0_pointRun]; decide +kernel
theorem pk2_0_0_0_0_valid : pk2_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_0_0_0_0 W152 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_0_0_0_0

section Prof_pk2_12_0_0_0
def pk2_12_0_0_0 : Profile := ⟨HS230, ML458, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def pk2_12_0_0_0_seedTab (i : ℕ) : Mass := ML459.getD i (fun _ => 0)
private theorem pk2_12_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_0_0_0.cutWeight 0) i k = pk2_12_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_12_0_0_0.cutWeight 0) pk2_12_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_12_0_0_0_seedLimit_eq : pk2_12_0_0_0.seedLimit = (73788717351363 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_12_0_0_0.cutWeight 0) pk2_12_0_0_0.history pk2_12_0_0_0_seedTab pk2_12_0_0_0_seedRun]; decide +kernel
private def pk2_12_0_0_0_pointTab (i : ℕ) : Mass := ML460.getD i (fun _ => 0)
private theorem pk2_12_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_0_0_0.cutWeight 2) i k = pk2_12_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_12_0_0_0.cutWeight 2) pk2_12_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_12_0_0_0_pointLimit_eq : pk2_12_0_0_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_12_0_0_0.cutWeight 2) (fun _ => pk2_12_0_0_0.initialMass) pk2_12_0_0_0_pointTab pk2_12_0_0_0_pointRun]; decide +kernel
theorem pk2_12_0_0_0_valid : pk2_12_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_12_0_0_0 W153 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_12_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_12_0_0_0

section Prof_pk2_12_12_0_0
def pk2_12_12_0_0 : Profile := ⟨HS231, ML461, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def pk2_12_12_0_0_seedTab (i : ℕ) : Mass := ML462.getD i (fun _ => 0)
private theorem pk2_12_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_12_0_0.cutWeight 0) i k = pk2_12_12_0_0_seedTab i k := running_eq_table_fast 25 (pk2_12_12_0_0.cutWeight 0) pk2_12_12_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_12_12_0_0_seedLimit_eq : pk2_12_12_0_0.seedLimit = (67364978235963 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_12_12_0_0.cutWeight 0) pk2_12_12_0_0.history pk2_12_12_0_0_seedTab pk2_12_12_0_0_seedRun]; decide +kernel
private def pk2_12_12_0_0_pointTab (i : ℕ) : Mass := ML463.getD i (fun _ => 0)
private theorem pk2_12_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_12_0_0.cutWeight 2) i k = pk2_12_12_0_0_pointTab i k := running_eq_table_fast 25 (pk2_12_12_0_0.cutWeight 2) pk2_12_12_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_12_12_0_0_pointLimit_eq : pk2_12_12_0_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_12_12_0_0.cutWeight 2) (fun _ => pk2_12_12_0_0.initialMass) pk2_12_12_0_0_pointTab pk2_12_12_0_0_pointRun]; decide +kernel
theorem pk2_12_12_0_0_valid : pk2_12_12_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_12_12_0_0 W154 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_12_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_12_12_0_0

section Prof_pk2_12_12_12_0
def pk2_12_12_12_0 : Profile := ⟨HS232, ML464, [], [], ![0, 0, 0, 0], 0, 0, 257, 7127⟩
private def pk2_12_12_12_0_seedTab (i : ℕ) : Mass := ML465.getD i (fun _ => 0)
private theorem pk2_12_12_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_12_12_0.cutWeight 0) i k = pk2_12_12_12_0_seedTab i k := running_eq_table_fast 25 (pk2_12_12_12_0.cutWeight 0) pk2_12_12_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_12_12_12_0_seedLimit_eq : pk2_12_12_12_0.seedLimit = (59214218663418 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_12_12_12_0.cutWeight 0) pk2_12_12_12_0.history pk2_12_12_12_0_seedTab pk2_12_12_12_0_seedRun]; decide +kernel
private def pk2_12_12_12_0_pointTab (i : ℕ) : Mass := ML466.getD i (fun _ => 0)
private theorem pk2_12_12_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_12_12_0.cutWeight 2) i k = pk2_12_12_12_0_pointTab i k := running_eq_table_fast 25 (pk2_12_12_12_0.cutWeight 2) pk2_12_12_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_12_12_12_0_pointLimit_eq : pk2_12_12_12_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_12_12_12_0.cutWeight 2) (fun _ => pk2_12_12_12_0.initialMass) pk2_12_12_12_0_pointTab pk2_12_12_12_0_pointRun]; decide +kernel
theorem pk2_12_12_12_0_valid : pk2_12_12_12_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_12_12_12_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_12_12_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_12_12_12_0

section Prof_pk2_12_4_4_0
def pk2_12_4_4_0 : Profile := ⟨HS233, ML467, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def pk2_12_4_4_0_seedTab (i : ℕ) : Mass := ML468.getD i (fun _ => 0)
private theorem pk2_12_4_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_4_4_0.cutWeight 0) i k = pk2_12_4_4_0_seedTab i k := running_eq_table_fast 25 (pk2_12_4_4_0.cutWeight 0) pk2_12_4_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_12_4_4_0_seedLimit_eq : pk2_12_4_4_0.seedLimit = (61955966635945 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_12_4_4_0.cutWeight 0) pk2_12_4_4_0.history pk2_12_4_4_0_seedTab pk2_12_4_4_0_seedRun]; decide +kernel
private def pk2_12_4_4_0_pointTab (i : ℕ) : Mass := ML469.getD i (fun _ => 0)
private theorem pk2_12_4_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_4_4_0.cutWeight 2) i k = pk2_12_4_4_0_pointTab i k := running_eq_table_fast 25 (pk2_12_4_4_0.cutWeight 2) pk2_12_4_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_12_4_4_0_pointLimit_eq : pk2_12_4_4_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_12_4_4_0.cutWeight 2) (fun _ => pk2_12_4_4_0.initialMass) pk2_12_4_4_0_pointTab pk2_12_4_4_0_pointRun]; decide +kernel
theorem pk2_12_4_4_0_valid : pk2_12_4_4_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_12_4_4_0 W155 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_12_4_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_12_4_4_0

section Prof_pk2_12_8_8_0
def pk2_12_8_8_0 : Profile := ⟨HS234, ML470, [], [], ![0, 0, 0, 0], 0, 0, 257, 7127⟩
private def pk2_12_8_8_0_seedTab (i : ℕ) : Mass := ML471.getD i (fun _ => 0)
private theorem pk2_12_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_8_8_0.cutWeight 0) i k = pk2_12_8_8_0_seedTab i k := running_eq_table_fast 25 (pk2_12_8_8_0.cutWeight 0) pk2_12_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_12_8_8_0_seedLimit_eq : pk2_12_8_8_0.seedLimit = (71142389853514 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_12_8_8_0.cutWeight 0) pk2_12_8_8_0.history pk2_12_8_8_0_seedTab pk2_12_8_8_0_seedRun]; decide +kernel
private def pk2_12_8_8_0_pointTab (i : ℕ) : Mass := ML472.getD i (fun _ => 0)
private theorem pk2_12_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_12_8_8_0.cutWeight 2) i k = pk2_12_8_8_0_pointTab i k := running_eq_table_fast 25 (pk2_12_8_8_0.cutWeight 2) pk2_12_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_12_8_8_0_pointLimit_eq : pk2_12_8_8_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_12_8_8_0.cutWeight 2) (fun _ => pk2_12_8_8_0.initialMass) pk2_12_8_8_0_pointTab pk2_12_8_8_0_pointRun]; decide +kernel
theorem pk2_12_8_8_0_valid : pk2_12_8_8_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_12_8_8_0 W156 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_12_8_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_12_8_8_0

section Prof_pk2_13_0_0_0
def pk2_13_0_0_0 : Profile := ⟨HS235, ML473, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def pk2_13_0_0_0_seedTab (i : ℕ) : Mass := ML459.getD i (fun _ => 0)
private theorem pk2_13_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_0_0_0.cutWeight 0) i k = pk2_13_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_0_0_0.cutWeight 0) pk2_13_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_0_0_0_seedLimit_eq : pk2_13_0_0_0.seedLimit = (73295108693403 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_0_0_0.cutWeight 0) pk2_13_0_0_0.history pk2_13_0_0_0_seedTab pk2_13_0_0_0_seedRun]; decide +kernel
private def pk2_13_0_0_0_pointTab (i : ℕ) : Mass := ML460.getD i (fun _ => 0)
private theorem pk2_13_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_0_0_0.cutWeight 2) i k = pk2_13_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_0_0_0.cutWeight 2) pk2_13_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_0_0_0_pointLimit_eq : pk2_13_0_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_0_0_0.cutWeight 2) (fun _ => pk2_13_0_0_0.initialMass) pk2_13_0_0_0_pointTab pk2_13_0_0_0_pointRun]; decide +kernel
theorem pk2_13_0_0_0_valid : pk2_13_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_13_0_0_0 W153 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_0_0_0

section Prof_pk2_13_12_8_0
def pk2_13_12_8_0 : Profile := ⟨HS236, ML474, [], [], ![0, 0, 0, 0], 0, 0, 257, 7127⟩
private def pk2_13_12_8_0_seedTab (i : ℕ) : Mass := ML475.getD i (fun _ => 0)
private theorem pk2_13_12_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_12_8_0.cutWeight 0) i k = pk2_13_12_8_0_seedTab i k := running_eq_table_fast 25 (pk2_13_12_8_0.cutWeight 0) pk2_13_12_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_12_8_0_seedLimit_eq : pk2_13_12_8_0.seedLimit = (65227818577624 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_12_8_0.cutWeight 0) pk2_13_12_8_0.history pk2_13_12_8_0_seedTab pk2_13_12_8_0_seedRun]; decide +kernel
private def pk2_13_12_8_0_pointTab (i : ℕ) : Mass := ML476.getD i (fun _ => 0)
private theorem pk2_13_12_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_12_8_0.cutWeight 2) i k = pk2_13_12_8_0_pointTab i k := running_eq_table_fast 25 (pk2_13_12_8_0.cutWeight 2) pk2_13_12_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_12_8_0_pointLimit_eq : pk2_13_12_8_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_12_8_0.cutWeight 2) (fun _ => pk2_13_12_8_0.initialMass) pk2_13_12_8_0_pointTab pk2_13_12_8_0_pointRun]; decide +kernel
theorem pk2_13_12_8_0_valid : pk2_13_12_8_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_13_12_8_0 W157 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_12_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_12_8_0

section Prof_pk2_13_13_0_0
def pk2_13_13_0_0 : Profile := ⟨HS237, ML477, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def pk2_13_13_0_0_seedTab (i : ℕ) : Mass := ML462.getD i (fun _ => 0)
private theorem pk2_13_13_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_0_0.cutWeight 0) i k = pk2_13_13_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_13_0_0.cutWeight 0) pk2_13_13_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_13_0_0_seedLimit_eq : pk2_13_13_0_0.seedLimit = (66444133157667 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_0_0.cutWeight 0) pk2_13_13_0_0.history pk2_13_13_0_0_seedTab pk2_13_13_0_0_seedRun]; decide +kernel
private def pk2_13_13_0_0_pointTab (i : ℕ) : Mass := ML463.getD i (fun _ => 0)
private theorem pk2_13_13_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_0_0.cutWeight 2) i k = pk2_13_13_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_13_0_0.cutWeight 2) pk2_13_13_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_13_0_0_pointLimit_eq : pk2_13_13_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_0_0.cutWeight 2) (fun _ => pk2_13_13_0_0.initialMass) pk2_13_13_0_0_pointTab pk2_13_13_0_0_pointRun]; decide +kernel
theorem pk2_13_13_0_0_valid : pk2_13_13_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_13_13_0_0 W158 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_13_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_13_0_0

section Prof_pk2_13_13_12_0
def pk2_13_13_12_0 : Profile := ⟨HS238, ML478, [], [], ![0, 0, 0, 0], 0, 0, 257, 7127⟩
private def pk2_13_13_12_0_seedTab (i : ℕ) : Mass := ML465.getD i (fun _ => 0)
private theorem pk2_13_13_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_12_0.cutWeight 0) i k = pk2_13_13_12_0_seedTab i k := running_eq_table_fast 25 (pk2_13_13_12_0.cutWeight 0) pk2_13_13_12_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_13_12_0_seedLimit_eq : pk2_13_13_12_0.seedLimit = (58293373585122 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_12_0.cutWeight 0) pk2_13_13_12_0.history pk2_13_13_12_0_seedTab pk2_13_13_12_0_seedRun]; decide +kernel
private def pk2_13_13_12_0_pointTab (i : ℕ) : Mass := ML466.getD i (fun _ => 0)
private theorem pk2_13_13_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_12_0.cutWeight 2) i k = pk2_13_13_12_0_pointTab i k := running_eq_table_fast 25 (pk2_13_13_12_0.cutWeight 2) pk2_13_13_12_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_13_12_0_pointLimit_eq : pk2_13_13_12_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_12_0.cutWeight 2) (fun _ => pk2_13_13_12_0.initialMass) pk2_13_13_12_0_pointTab pk2_13_13_12_0_pointRun]; decide +kernel
theorem pk2_13_13_12_0_valid : pk2_13_13_12_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_13_13_12_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_13_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_13_12_0

section Prof_pk2_13_13_5_0
def pk2_13_13_5_0 : Profile := ⟨HS239, ML479, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def pk2_13_13_5_0_seedTab (i : ℕ) : Mass := ML480.getD i (fun _ => 0)
private theorem pk2_13_13_5_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_5_0.cutWeight 0) i k = pk2_13_13_5_0_seedTab i k := running_eq_table_fast 25 (pk2_13_13_5_0.cutWeight 0) pk2_13_13_5_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_13_5_0_seedLimit_eq : pk2_13_13_5_0.seedLimit = (59795851581041 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_5_0.cutWeight 0) pk2_13_13_5_0.history pk2_13_13_5_0_seedTab pk2_13_13_5_0_seedRun]; decide +kernel
private def pk2_13_13_5_0_pointTab (i : ℕ) : Mass := ML481.getD i (fun _ => 0)
private theorem pk2_13_13_5_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_5_0.cutWeight 2) i k = pk2_13_13_5_0_pointTab i k := running_eq_table_fast 25 (pk2_13_13_5_0.cutWeight 2) pk2_13_13_5_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_13_5_0_pointLimit_eq : pk2_13_13_5_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_5_0.cutWeight 2) (fun _ => pk2_13_13_5_0.initialMass) pk2_13_13_5_0_pointTab pk2_13_13_5_0_pointRun]; decide +kernel
theorem pk2_13_13_5_0_valid : pk2_13_13_5_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_13_13_5_0 W14 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_13_5_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_13_5_0

section Prof_pk2_13_13_9_0
def pk2_13_13_9_0 : Profile := ⟨HS240, ML482, [], [], ![0, 0, 0, 0], 0, 0, 257, 7127⟩
private def pk2_13_13_9_0_seedTab (i : ℕ) : Mass := ML475.getD i (fun _ => 0)
private theorem pk2_13_13_9_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_9_0.cutWeight 0) i k = pk2_13_13_9_0_seedTab i k := running_eq_table_fast 25 (pk2_13_13_9_0.cutWeight 0) pk2_13_13_9_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_13_9_0_seedLimit_eq : pk2_13_13_9_0.seedLimit = (64630468439008 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_9_0.cutWeight 0) pk2_13_13_9_0.history pk2_13_13_9_0_seedTab pk2_13_13_9_0_seedRun]; decide +kernel
private def pk2_13_13_9_0_pointTab (i : ℕ) : Mass := ML476.getD i (fun _ => 0)
private theorem pk2_13_13_9_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_13_9_0.cutWeight 2) i k = pk2_13_13_9_0_pointTab i k := running_eq_table_fast 25 (pk2_13_13_9_0.cutWeight 2) pk2_13_13_9_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_13_9_0_pointLimit_eq : pk2_13_13_9_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_13_9_0.cutWeight 2) (fun _ => pk2_13_13_9_0.initialMass) pk2_13_13_9_0_pointTab pk2_13_13_9_0_pointRun]; decide +kernel
theorem pk2_13_13_9_0_valid : pk2_13_13_9_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_13_13_9_0 W157 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_13_9_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_13_9_0

section Prof_pk2_13_1_0_0
def pk2_13_1_0_0 : Profile := ⟨HS241, ML483, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def pk2_13_1_0_0_seedTab (i : ℕ) : Mass := ML459.getD i (fun _ => 0)
private theorem pk2_13_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_1_0_0.cutWeight 0) i k = pk2_13_1_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_1_0_0.cutWeight 0) pk2_13_1_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_1_0_0_seedLimit_eq : pk2_13_1_0_0.seedLimit = (72867872273067 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_1_0_0.cutWeight 0) pk2_13_1_0_0.history pk2_13_1_0_0_seedTab pk2_13_1_0_0_seedRun]; decide +kernel
private def pk2_13_1_0_0_pointTab (i : ℕ) : Mass := ML460.getD i (fun _ => 0)
private theorem pk2_13_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_1_0_0.cutWeight 2) i k = pk2_13_1_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_1_0_0.cutWeight 2) pk2_13_1_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_1_0_0_pointLimit_eq : pk2_13_1_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_1_0_0.cutWeight 2) (fun _ => pk2_13_1_0_0.initialMass) pk2_13_1_0_0_pointTab pk2_13_1_0_0_pointRun]; decide +kernel
theorem pk2_13_1_0_0_valid : pk2_13_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_13_1_0_0 W153 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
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
def pk2_13_4_4_0 : Profile := ⟨HS242, ML484, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def pk2_13_4_4_0_seedTab (i : ℕ) : Mass := ML468.getD i (fun _ => 0)
private theorem pk2_13_4_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_4_4_0.cutWeight 0) i k = pk2_13_4_4_0_seedTab i k := running_eq_table_fast 25 (pk2_13_4_4_0.cutWeight 0) pk2_13_4_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_4_4_0_seedLimit_eq : pk2_13_4_4_0.seedLimit = (61462357977985 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_4_4_0.cutWeight 0) pk2_13_4_4_0.history pk2_13_4_4_0_seedTab pk2_13_4_4_0_seedRun]; decide +kernel
private def pk2_13_4_4_0_pointTab (i : ℕ) : Mass := ML469.getD i (fun _ => 0)
private theorem pk2_13_4_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_4_4_0.cutWeight 2) i k = pk2_13_4_4_0_pointTab i k := running_eq_table_fast 25 (pk2_13_4_4_0.cutWeight 2) pk2_13_4_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_4_4_0_pointLimit_eq : pk2_13_4_4_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_4_4_0.cutWeight 2) (fun _ => pk2_13_4_4_0.initialMass) pk2_13_4_4_0_pointTab pk2_13_4_4_0_pointRun]; decide +kernel
theorem pk2_13_4_4_0_valid : pk2_13_4_4_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_13_4_4_0 W155 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_4_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_4_4_0

section Prof_pk2_13_5_0_0
def pk2_13_5_0_0 : Profile := ⟨HS243, ML485, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def pk2_13_5_0_0_seedTab (i : ℕ) : Mass := ML486.getD i (fun _ => 0)
private theorem pk2_13_5_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_5_0_0.cutWeight 0) i k = pk2_13_5_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_5_0_0.cutWeight 0) pk2_13_5_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_5_0_0_seedLimit_eq : pk2_13_5_0_0.seedLimit = (67513289415995 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_5_0_0.cutWeight 0) pk2_13_5_0_0.history pk2_13_5_0_0_seedTab pk2_13_5_0_0_seedRun]; decide +kernel
private def pk2_13_5_0_0_pointTab (i : ℕ) : Mass := ML487.getD i (fun _ => 0)
private theorem pk2_13_5_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_5_0_0.cutWeight 2) i k = pk2_13_5_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_5_0_0.cutWeight 2) pk2_13_5_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_5_0_0_pointLimit_eq : pk2_13_5_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_5_0_0.cutWeight 2) (fun _ => pk2_13_5_0_0.initialMass) pk2_13_5_0_0_pointTab pk2_13_5_0_0_pointRun]; decide +kernel
theorem pk2_13_5_0_0_valid : pk2_13_5_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_13_5_0_0 W159 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_5_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_5_0_0

section Prof_pk2_13_5_4_0
def pk2_13_5_4_0 : Profile := ⟨HS244, ML488, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def pk2_13_5_4_0_seedTab (i : ℕ) : Mass := ML468.getD i (fun _ => 0)
private theorem pk2_13_5_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_5_4_0.cutWeight 0) i k = pk2_13_5_4_0_seedTab i k := running_eq_table_fast 25 (pk2_13_5_4_0.cutWeight 0) pk2_13_5_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_5_4_0_seedLimit_eq : pk2_13_5_4_0.seedLimit = (61035121557649 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_5_4_0.cutWeight 0) pk2_13_5_4_0.history pk2_13_5_4_0_seedTab pk2_13_5_4_0_seedRun]; decide +kernel
private def pk2_13_5_4_0_pointTab (i : ℕ) : Mass := ML469.getD i (fun _ => 0)
private theorem pk2_13_5_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_5_4_0.cutWeight 2) i k = pk2_13_5_4_0_pointTab i k := running_eq_table_fast 25 (pk2_13_5_4_0.cutWeight 2) pk2_13_5_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_5_4_0_pointLimit_eq : pk2_13_5_4_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_5_4_0.cutWeight 2) (fun _ => pk2_13_5_4_0.initialMass) pk2_13_5_4_0_pointTab pk2_13_5_4_0_pointRun]; decide +kernel
theorem pk2_13_5_4_0_valid : pk2_13_5_4_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_13_5_4_0 W155 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_5_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_5_4_0

section Prof_pk2_13_8_0_0
def pk2_13_8_0_0 : Profile := ⟨HS245, ML489, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def pk2_13_8_0_0_seedTab (i : ℕ) : Mass := ML490.getD i (fun _ => 0)
private theorem pk2_13_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_8_0_0.cutWeight 0) i k = pk2_13_8_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_8_0_0.cutWeight 0) pk2_13_8_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_8_0_0_seedLimit_eq : pk2_13_8_0_0.seedLimit = (72225952435075 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_8_0_0.cutWeight 0) pk2_13_8_0_0.history pk2_13_8_0_0_seedTab pk2_13_8_0_0_seedRun]; decide +kernel
private def pk2_13_8_0_0_pointTab (i : ℕ) : Mass := ML491.getD i (fun _ => 0)
private theorem pk2_13_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_8_0_0.cutWeight 2) i k = pk2_13_8_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_8_0_0.cutWeight 2) pk2_13_8_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_8_0_0_pointLimit_eq : pk2_13_8_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_8_0_0.cutWeight 2) (fun _ => pk2_13_8_0_0.initialMass) pk2_13_8_0_0_pointTab pk2_13_8_0_0_pointRun]; decide +kernel
theorem pk2_13_8_0_0_valid : pk2_13_8_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_13_8_0_0 W160 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_8_0_0

section Prof_pk2_13_8_8_0
def pk2_13_8_8_0 : Profile := ⟨HS246, ML492, [], [], ![0, 0, 0, 0], 0, 0, 257, 7127⟩
private def pk2_13_8_8_0_seedTab (i : ℕ) : Mass := ML471.getD i (fun _ => 0)
private theorem pk2_13_8_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_8_8_0.cutWeight 0) i k = pk2_13_8_8_0_seedTab i k := running_eq_table_fast 25 (pk2_13_8_8_0.cutWeight 0) pk2_13_8_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_8_8_0_seedLimit_eq : pk2_13_8_8_0.seedLimit = (70648781195554 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_8_8_0.cutWeight 0) pk2_13_8_8_0.history pk2_13_8_8_0_seedTab pk2_13_8_8_0_seedRun]; decide +kernel
private def pk2_13_8_8_0_pointTab (i : ℕ) : Mass := ML472.getD i (fun _ => 0)
private theorem pk2_13_8_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_8_8_0.cutWeight 2) i k = pk2_13_8_8_0_pointTab i k := running_eq_table_fast 25 (pk2_13_8_8_0.cutWeight 2) pk2_13_8_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_8_8_0_pointLimit_eq : pk2_13_8_8_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_8_8_0.cutWeight 2) (fun _ => pk2_13_8_8_0.initialMass) pk2_13_8_8_0_pointTab pk2_13_8_8_0_pointRun]; decide +kernel
theorem pk2_13_8_8_0_valid : pk2_13_8_8_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_13_8_8_0 W156 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_8_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_8_8_0

section Prof_pk2_13_9_0_0
def pk2_13_9_0_0 : Profile := ⟨HS247, ML493, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def pk2_13_9_0_0_seedTab (i : ℕ) : Mass := ML490.getD i (fun _ => 0)
private theorem pk2_13_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_9_0_0.cutWeight 0) i k = pk2_13_9_0_0_seedTab i k := running_eq_table_fast 25 (pk2_13_9_0_0.cutWeight 0) pk2_13_9_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_9_0_0_seedLimit_eq : pk2_13_9_0_0.seedLimit = (71798716014739 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_9_0_0.cutWeight 0) pk2_13_9_0_0.history pk2_13_9_0_0_seedTab pk2_13_9_0_0_seedRun]; decide +kernel
private def pk2_13_9_0_0_pointTab (i : ℕ) : Mass := ML491.getD i (fun _ => 0)
private theorem pk2_13_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_9_0_0.cutWeight 2) i k = pk2_13_9_0_0_pointTab i k := running_eq_table_fast 25 (pk2_13_9_0_0.cutWeight 2) pk2_13_9_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_9_0_0_pointLimit_eq : pk2_13_9_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_9_0_0.cutWeight 2) (fun _ => pk2_13_9_0_0.initialMass) pk2_13_9_0_0_pointTab pk2_13_9_0_0_pointRun]; decide +kernel
theorem pk2_13_9_0_0_valid : pk2_13_9_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_13_9_0_0 W160 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_9_0_0

section Prof_pk2_13_9_8_0
def pk2_13_9_8_0 : Profile := ⟨HS248, ML494, [], [], ![0, 0, 0, 0], 0, 0, 257, 7127⟩
private def pk2_13_9_8_0_seedTab (i : ℕ) : Mass := ML471.getD i (fun _ => 0)
private theorem pk2_13_9_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_9_8_0.cutWeight 0) i k = pk2_13_9_8_0_seedTab i k := running_eq_table_fast 25 (pk2_13_9_8_0.cutWeight 0) pk2_13_9_8_0_seedTab (by decide) (by decide +kernel)
theorem pk2_13_9_8_0_seedLimit_eq : pk2_13_9_8_0.seedLimit = (70221544775218 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_13_9_8_0.cutWeight 0) pk2_13_9_8_0.history pk2_13_9_8_0_seedTab pk2_13_9_8_0_seedRun]; decide +kernel
private def pk2_13_9_8_0_pointTab (i : ℕ) : Mass := ML472.getD i (fun _ => 0)
private theorem pk2_13_9_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_13_9_8_0.cutWeight 2) i k = pk2_13_9_8_0_pointTab i k := running_eq_table_fast 25 (pk2_13_9_8_0.cutWeight 2) pk2_13_9_8_0_pointTab (by decide) (by decide +kernel)
theorem pk2_13_9_8_0_pointLimit_eq : pk2_13_9_8_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_13_9_8_0.cutWeight 2) (fun _ => pk2_13_9_8_0.initialMass) pk2_13_9_8_0_pointTab pk2_13_9_8_0_pointRun]; decide +kernel
theorem pk2_13_9_8_0_valid : pk2_13_9_8_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_13_9_8_0 W156 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_13_9_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_13_9_8_0

section Prof_pk2_16_16_16_0
def pk2_16_16_16_0 : Profile := ⟨HS249, ML495, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk2_16_16_16_0_seedTab (i : ℕ) : Mass := ML496.getD i (fun _ => 0)
private theorem pk2_16_16_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_16_16_16_0.cutWeight 0) i k = pk2_16_16_16_0_seedTab i k := running_eq_table_fast 25 (pk2_16_16_16_0.cutWeight 0) pk2_16_16_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_16_16_16_0_seedLimit_eq : pk2_16_16_16_0.seedLimit = (81446728439545 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_16_16_16_0.cutWeight 0) pk2_16_16_16_0.history pk2_16_16_16_0_seedTab pk2_16_16_16_0_seedRun]; decide +kernel
private def pk2_16_16_16_0_pointTab (i : ℕ) : Mass := ML497.getD i (fun _ => 0)
private theorem pk2_16_16_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_16_16_16_0.cutWeight 2) i k = pk2_16_16_16_0_pointTab i k := running_eq_table_fast 25 (pk2_16_16_16_0.cutWeight 2) pk2_16_16_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_16_16_16_0_pointLimit_eq : pk2_16_16_16_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_16_16_16_0.cutWeight 2) (fun _ => pk2_16_16_16_0.initialMass) pk2_16_16_16_0_pointTab pk2_16_16_16_0_pointRun]; decide +kernel
theorem pk2_16_16_16_0_valid : pk2_16_16_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_16_16_16_0 W161 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_16_16_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_16_16_16_0

section Prof_pk2_20_0_0_0
def pk2_20_0_0_0 : Profile := ⟨HS250, ML498, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk2_20_0_0_0_seedTab (i : ℕ) : Mass := ML499.getD i (fun _ => 0)
private theorem pk2_20_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_0_0_0.cutWeight 0) i k = pk2_20_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_20_0_0_0.cutWeight 0) pk2_20_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_0_0_0_seedLimit_eq : pk2_20_0_0_0.seedLimit = (75171567991216 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_0_0_0.cutWeight 0) pk2_20_0_0_0.history pk2_20_0_0_0_seedTab pk2_20_0_0_0_seedRun]; decide +kernel
private def pk2_20_0_0_0_pointTab (i : ℕ) : Mass := ML500.getD i (fun _ => 0)
private theorem pk2_20_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_0_0_0.cutWeight 2) i k = pk2_20_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_20_0_0_0.cutWeight 2) pk2_20_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_0_0_0_pointLimit_eq : pk2_20_0_0_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_0_0_0.cutWeight 2) (fun _ => pk2_20_0_0_0.initialMass) pk2_20_0_0_0_pointTab pk2_20_0_0_0_pointRun]; decide +kernel
theorem pk2_20_0_0_0_valid : pk2_20_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_20_0_0_0 W162 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_0_0_0

section Prof_pk2_20_16_16_0
def pk2_20_16_16_0 : Profile := ⟨HS251, ML501, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk2_20_16_16_0_seedTab (i : ℕ) : Mass := ML502.getD i (fun _ => 0)
private theorem pk2_20_16_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_16_16_0.cutWeight 0) i k = pk2_20_16_16_0_seedTab i k := running_eq_table_fast 25 (pk2_20_16_16_0.cutWeight 0) pk2_20_16_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_16_16_0_seedLimit_eq : pk2_20_16_16_0.seedLimit = (75118463852744 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_16_16_0.cutWeight 0) pk2_20_16_16_0.history pk2_20_16_16_0_seedTab pk2_20_16_16_0_seedRun]; decide +kernel
private def pk2_20_16_16_0_pointTab (i : ℕ) : Mass := ML503.getD i (fun _ => 0)
private theorem pk2_20_16_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_16_16_0.cutWeight 2) i k = pk2_20_16_16_0_pointTab i k := running_eq_table_fast 25 (pk2_20_16_16_0.cutWeight 2) pk2_20_16_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_16_16_0_pointLimit_eq : pk2_20_16_16_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_16_16_0.cutWeight 2) (fun _ => pk2_20_16_16_0.initialMass) pk2_20_16_16_0_pointTab pk2_20_16_16_0_pointRun]; decide +kernel
theorem pk2_20_16_16_0_valid : pk2_20_16_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_20_16_16_0 W163 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_16_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_16_16_0

section Prof_pk2_20_20_0_0
def pk2_20_20_0_0 : Profile := ⟨HS252, ML504, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_20_20_0_0_seedTab (i : ℕ) : Mass := ML505.getD i (fun _ => 0)
private theorem pk2_20_20_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_0_0.cutWeight 0) i k = pk2_20_20_0_0_seedTab i k := running_eq_table_fast 25 (pk2_20_20_0_0.cutWeight 0) pk2_20_20_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_20_0_0_seedLimit_eq : pk2_20_20_0_0.seedLimit = (69763880995672 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_0_0.cutWeight 0) pk2_20_20_0_0.history pk2_20_20_0_0_seedTab pk2_20_20_0_0_seedRun]; decide +kernel
private def pk2_20_20_0_0_pointTab (i : ℕ) : Mass := ML506.getD i (fun _ => 0)
private theorem pk2_20_20_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_0_0.cutWeight 2) i k = pk2_20_20_0_0_pointTab i k := running_eq_table_fast 25 (pk2_20_20_0_0.cutWeight 2) pk2_20_20_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_20_0_0_pointLimit_eq : pk2_20_20_0_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_0_0.cutWeight 2) (fun _ => pk2_20_20_0_0.initialMass) pk2_20_20_0_0_pointTab pk2_20_20_0_0_pointRun]; decide +kernel
theorem pk2_20_20_0_0_valid : pk2_20_20_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_20_20_0_0 W164 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_20_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_20_0_0

section Prof_pk2_20_20_16_0
def pk2_20_20_16_0 : Profile := ⟨HS253, ML507, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk2_20_20_16_0_seedTab (i : ℕ) : Mass := ML508.getD i (fun _ => 0)
private theorem pk2_20_20_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_16_0.cutWeight 0) i k = pk2_20_20_16_0_seedTab i k := running_eq_table_fast 25 (pk2_20_20_16_0.cutWeight 0) pk2_20_20_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_20_16_0_seedLimit_eq : pk2_20_20_16_0.seedLimit = (69763880995672 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_16_0.cutWeight 0) pk2_20_20_16_0.history pk2_20_20_16_0_seedTab pk2_20_20_16_0_seedRun]; decide +kernel
private def pk2_20_20_16_0_pointTab (i : ℕ) : Mass := ML509.getD i (fun _ => 0)
private theorem pk2_20_20_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_16_0.cutWeight 2) i k = pk2_20_20_16_0_pointTab i k := running_eq_table_fast 25 (pk2_20_20_16_0.cutWeight 2) pk2_20_20_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_20_16_0_pointLimit_eq : pk2_20_20_16_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_16_0.cutWeight 2) (fun _ => pk2_20_20_16_0.initialMass) pk2_20_20_16_0_pointTab pk2_20_20_16_0_pointRun]; decide +kernel
theorem pk2_20_20_16_0_valid : pk2_20_20_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_20_20_16_0 W165 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_20_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_20_16_0

section Prof_pk2_20_20_4_0
def pk2_20_20_4_0 : Profile := ⟨HS254, ML510, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_20_20_4_0_seedTab (i : ℕ) : Mass := ML511.getD i (fun _ => 0)
private theorem pk2_20_20_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_4_0.cutWeight 0) i k = pk2_20_20_4_0_seedTab i k := running_eq_table_fast 25 (pk2_20_20_4_0.cutWeight 0) pk2_20_20_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_20_4_0_seedLimit_eq : pk2_20_20_4_0.seedLimit = (63396789874190 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_4_0.cutWeight 0) pk2_20_20_4_0.history pk2_20_20_4_0_seedTab pk2_20_20_4_0_seedRun]; decide +kernel
private def pk2_20_20_4_0_pointTab (i : ℕ) : Mass := ML512.getD i (fun _ => 0)
private theorem pk2_20_20_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_20_4_0.cutWeight 2) i k = pk2_20_20_4_0_pointTab i k := running_eq_table_fast 25 (pk2_20_20_4_0.cutWeight 2) pk2_20_20_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_20_4_0_pointLimit_eq : pk2_20_20_4_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_20_4_0.cutWeight 2) (fun _ => pk2_20_20_4_0.initialMass) pk2_20_20_4_0_pointTab pk2_20_20_4_0_pointRun]; decide +kernel
theorem pk2_20_20_4_0_valid : pk2_20_20_4_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_20_20_4_0 W32 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_20_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_20_4_0

section Prof_pk2_20_4_0_0
def pk2_20_4_0_0 : Profile := ⟨HS255, ML513, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk2_20_4_0_0_seedTab (i : ℕ) : Mass := ML514.getD i (fun _ => 0)
private theorem pk2_20_4_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_4_0_0.cutWeight 0) i k = pk2_20_4_0_0_seedTab i k := running_eq_table_fast 25 (pk2_20_4_0_0.cutWeight 0) pk2_20_4_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_4_0_0_seedLimit_eq : pk2_20_4_0_0.seedLimit = (69816985134144 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_4_0_0.cutWeight 0) pk2_20_4_0_0.history pk2_20_4_0_0_seedTab pk2_20_4_0_0_seedRun]; decide +kernel
private def pk2_20_4_0_0_pointTab (i : ℕ) : Mass := ML515.getD i (fun _ => 0)
private theorem pk2_20_4_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_4_0_0.cutWeight 2) i k = pk2_20_4_0_0_pointTab i k := running_eq_table_fast 25 (pk2_20_4_0_0.cutWeight 2) pk2_20_4_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_4_0_0_pointLimit_eq : pk2_20_4_0_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_4_0_0.cutWeight 2) (fun _ => pk2_20_4_0_0.initialMass) pk2_20_4_0_0_pointTab pk2_20_4_0_0_pointRun]; decide +kernel
theorem pk2_20_4_0_0_valid : pk2_20_4_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_20_4_0_0 W166 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_4_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_4_0_0

section Prof_pk2_20_4_4_0
def pk2_20_4_4_0 : Profile := ⟨HS256, ML516, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk2_20_4_4_0_seedTab (i : ℕ) : Mass := ML517.getD i (fun _ => 0)
private theorem pk2_20_4_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_4_4_0.cutWeight 0) i k = pk2_20_4_4_0_seedTab i k := running_eq_table_fast 25 (pk2_20_4_4_0.cutWeight 0) pk2_20_4_4_0_seedTab (by decide) (by decide +kernel)
theorem pk2_20_4_4_0_seedLimit_eq : pk2_20_4_4_0.seedLimit = (63449894012662 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_20_4_4_0.cutWeight 0) pk2_20_4_4_0.history pk2_20_4_4_0_seedTab pk2_20_4_4_0_seedRun]; decide +kernel
private def pk2_20_4_4_0_pointTab (i : ℕ) : Mass := ML518.getD i (fun _ => 0)
private theorem pk2_20_4_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_20_4_4_0.cutWeight 2) i k = pk2_20_4_4_0_pointTab i k := running_eq_table_fast 25 (pk2_20_4_4_0.cutWeight 2) pk2_20_4_4_0_pointTab (by decide) (by decide +kernel)
theorem pk2_20_4_4_0_pointLimit_eq : pk2_20_4_4_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_20_4_4_0.cutWeight 2) (fun _ => pk2_20_4_4_0.initialMass) pk2_20_4_4_0_pointTab pk2_20_4_4_0_pointRun]; decide +kernel
theorem pk2_20_4_4_0_valid : pk2_20_4_4_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_20_4_4_0 W167 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_20_4_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_20_4_4_0

section Prof_pk2_21_0_0_0
def pk2_21_0_0_0 : Profile := ⟨HS257, ML519, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk2_21_0_0_0_seedTab (i : ℕ) : Mass := ML499.getD i (fun _ => 0)
private theorem pk2_21_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_0_0_0.cutWeight 0) i k = pk2_21_0_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_0_0_0.cutWeight 0) pk2_21_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_0_0_0_seedLimit_eq : pk2_21_0_0_0.seedLimit = (74677959333256 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_0_0_0.cutWeight 0) pk2_21_0_0_0.history pk2_21_0_0_0_seedTab pk2_21_0_0_0_seedRun]; decide +kernel
private def pk2_21_0_0_0_pointTab (i : ℕ) : Mass := ML500.getD i (fun _ => 0)
private theorem pk2_21_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_0_0_0.cutWeight 2) i k = pk2_21_0_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_0_0_0.cutWeight 2) pk2_21_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_0_0_0_pointLimit_eq : pk2_21_0_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_0_0_0.cutWeight 2) (fun _ => pk2_21_0_0_0.initialMass) pk2_21_0_0_0_pointTab pk2_21_0_0_0_pointRun]; decide +kernel
theorem pk2_21_0_0_0_valid : pk2_21_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_21_0_0_0 W162 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_0_0_0

section Prof_pk2_21_16_0_0
def pk2_21_16_0_0 : Profile := ⟨HS258, ML520, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_21_16_0_0_seedTab (i : ℕ) : Mass := ML521.getD i (fun _ => 0)
private theorem pk2_21_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_16_0_0.cutWeight 0) i k = pk2_21_16_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_16_0_0.cutWeight 0) pk2_21_16_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_16_0_0_seedLimit_eq : pk2_21_16_0_0.seedLimit = (74624855194784 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_16_0_0.cutWeight 0) pk2_21_16_0_0.history pk2_21_16_0_0_seedTab pk2_21_16_0_0_seedRun]; decide +kernel
private def pk2_21_16_0_0_pointTab (i : ℕ) : Mass := ML522.getD i (fun _ => 0)
private theorem pk2_21_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_16_0_0.cutWeight 2) i k = pk2_21_16_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_16_0_0.cutWeight 2) pk2_21_16_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_16_0_0_pointLimit_eq : pk2_21_16_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_16_0_0.cutWeight 2) (fun _ => pk2_21_16_0_0.initialMass) pk2_21_16_0_0_pointTab pk2_21_16_0_0_pointRun]; decide +kernel
theorem pk2_21_16_0_0_valid : pk2_21_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_21_16_0_0 W168 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_16_0_0

section Prof_pk2_21_17_0_0
def pk2_21_17_0_0 : Profile := ⟨HS259, ML523, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_21_17_0_0_seedTab (i : ℕ) : Mass := ML521.getD i (fun _ => 0)
private theorem pk2_21_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_17_0_0.cutWeight 0) i k = pk2_21_17_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_17_0_0.cutWeight 0) pk2_21_17_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_17_0_0_seedLimit_eq : pk2_21_17_0_0.seedLimit = (74197618774448 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_17_0_0.cutWeight 0) pk2_21_17_0_0.history pk2_21_17_0_0_seedTab pk2_21_17_0_0_seedRun]; decide +kernel
private def pk2_21_17_0_0_pointTab (i : ℕ) : Mass := ML522.getD i (fun _ => 0)
private theorem pk2_21_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_17_0_0.cutWeight 2) i k = pk2_21_17_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_17_0_0.cutWeight 2) pk2_21_17_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_17_0_0_pointLimit_eq : pk2_21_17_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_17_0_0.cutWeight 2) (fun _ => pk2_21_17_0_0.initialMass) pk2_21_17_0_0_pointTab pk2_21_17_0_0_pointRun]; decide +kernel
theorem pk2_21_17_0_0_valid : pk2_21_17_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_21_17_0_0 W168 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_17_0_0

section Prof_pk2_21_17_16_0
def pk2_21_17_16_0 : Profile := ⟨HS260, ML524, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk2_21_17_16_0_seedTab (i : ℕ) : Mass := ML502.getD i (fun _ => 0)
private theorem pk2_21_17_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_17_16_0.cutWeight 0) i k = pk2_21_17_16_0_seedTab i k := running_eq_table_fast 25 (pk2_21_17_16_0.cutWeight 0) pk2_21_17_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_17_16_0_seedLimit_eq : pk2_21_17_16_0.seedLimit = (74197618774448 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_17_16_0.cutWeight 0) pk2_21_17_16_0.history pk2_21_17_16_0_seedTab pk2_21_17_16_0_seedRun]; decide +kernel
private def pk2_21_17_16_0_pointTab (i : ℕ) : Mass := ML503.getD i (fun _ => 0)
private theorem pk2_21_17_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_17_16_0.cutWeight 2) i k = pk2_21_17_16_0_pointTab i k := running_eq_table_fast 25 (pk2_21_17_16_0.cutWeight 2) pk2_21_17_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_17_16_0_pointLimit_eq : pk2_21_17_16_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_17_16_0.cutWeight 2) (fun _ => pk2_21_17_16_0.initialMass) pk2_21_17_16_0_pointTab pk2_21_17_16_0_pointRun]; decide +kernel
theorem pk2_21_17_16_0_valid : pk2_21_17_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_21_17_16_0 W163 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_17_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_17_16_0

section Prof_pk2_21_1_0_0
def pk2_21_1_0_0 : Profile := ⟨HS261, ML525, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def pk2_21_1_0_0_seedTab (i : ℕ) : Mass := ML499.getD i (fun _ => 0)
private theorem pk2_21_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_1_0_0.cutWeight 0) i k = pk2_21_1_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_1_0_0.cutWeight 0) pk2_21_1_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_1_0_0_seedLimit_eq : pk2_21_1_0_0.seedLimit = (74250722912920 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_1_0_0.cutWeight 0) pk2_21_1_0_0.history pk2_21_1_0_0_seedTab pk2_21_1_0_0_seedRun]; decide +kernel
private def pk2_21_1_0_0_pointTab (i : ℕ) : Mass := ML500.getD i (fun _ => 0)
private theorem pk2_21_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_1_0_0.cutWeight 2) i k = pk2_21_1_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_1_0_0.cutWeight 2) pk2_21_1_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_1_0_0_pointLimit_eq : pk2_21_1_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_1_0_0.cutWeight 2) (fun _ => pk2_21_1_0_0.initialMass) pk2_21_1_0_0_pointTab pk2_21_1_0_0_pointRun]; decide +kernel
theorem pk2_21_1_0_0_valid : pk2_21_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_21_1_0_0 W162 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_1_0_0

section Prof_pk2_21_20_0_0
def pk2_21_20_0_0 : Profile := ⟨HS262, ML526, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk2_21_20_0_0_seedTab (i : ℕ) : Mass := ML505.getD i (fun _ => 0)
private theorem pk2_21_20_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_20_0_0.cutWeight 0) i k = pk2_21_20_0_0_seedTab i k := running_eq_table_fast 25 (pk2_21_20_0_0.cutWeight 0) pk2_21_20_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_20_0_0_seedLimit_eq : pk2_21_20_0_0.seedLimit = (69270272337712 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_0_0.cutWeight 0) pk2_21_20_0_0.history pk2_21_20_0_0_seedTab pk2_21_20_0_0_seedRun]; decide +kernel
private def pk2_21_20_0_0_pointTab (i : ℕ) : Mass := ML506.getD i (fun _ => 0)
private theorem pk2_21_20_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_20_0_0.cutWeight 2) i k = pk2_21_20_0_0_pointTab i k := running_eq_table_fast 25 (pk2_21_20_0_0.cutWeight 2) pk2_21_20_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_20_0_0_pointLimit_eq : pk2_21_20_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_0_0.cutWeight 2) (fun _ => pk2_21_20_0_0.initialMass) pk2_21_20_0_0_pointTab pk2_21_20_0_0_pointRun]; decide +kernel
theorem pk2_21_20_0_0_valid : pk2_21_20_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_21_20_0_0 W169 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_20_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_21_20_0_0

section Prof_pk2_21_20_16_0
def pk2_21_20_16_0 : Profile := ⟨HS263, ML527, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk2_21_20_16_0_seedTab (i : ℕ) : Mass := ML508.getD i (fun _ => 0)
private theorem pk2_21_20_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_20_16_0.cutWeight 0) i k = pk2_21_20_16_0_seedTab i k := running_eq_table_fast 25 (pk2_21_20_16_0.cutWeight 0) pk2_21_20_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_21_20_16_0_seedLimit_eq : pk2_21_20_16_0.seedLimit = (69270272337712 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_16_0.cutWeight 0) pk2_21_20_16_0.history pk2_21_20_16_0_seedTab pk2_21_20_16_0_seedRun]; decide +kernel
private def pk2_21_20_16_0_pointTab (i : ℕ) : Mass := ML509.getD i (fun _ => 0)
private theorem pk2_21_20_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_21_20_16_0.cutWeight 2) i k = pk2_21_20_16_0_pointTab i k := running_eq_table_fast 25 (pk2_21_20_16_0.cutWeight 2) pk2_21_20_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_21_20_16_0_pointLimit_eq : pk2_21_20_16_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_21_20_16_0.cutWeight 2) (fun _ => pk2_21_20_16_0.initialMass) pk2_21_20_16_0_pointTab pk2_21_20_16_0_pointRun]; decide +kernel
theorem pk2_21_20_16_0_valid : pk2_21_20_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_21_20_16_0 W170 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_21_20_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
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

namespace pk1_30_30_14_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![55721774001,0,0,519068693],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![135009587827,0,0,41884866],
![0,0,0,0],
![78437439037,22833710510,0,124640990],
![0,0,0,0],
![0,0,0,449217411],
![570362486472,51581747597,3483740417,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2620163221008,304707784682,0,1875335488],
![3490506966796,113260815024,64140816472,0],
![43732597226555,0,0,58967910],
![0,907879778645,42849646916,0],
![16790647291951,0,24108083920,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942322180354,93917703564,26433436000,462896095]
  | some i => match i.val with
    | 1 => ![440467429084,123991851784,18198754439,406520032]
    | 3 => ![415725206353,123991851784,18198754439,431584661]
    | 4 => ![415725206353,123991851784,18198754439,431584661]
    | 5 => ![757043957365,89953906388,18168747475,813199131]
    | 7 => ![983962413165,89921408971,18168747475,813199131]
    | 9 => ![731274909085,90050224329,18192989717,813199131]
    | 10 => ![828644180354,91955334325,20540937468,667691487]
    | 12 => ![689532180354,90093558311,20121338539,690260303]
    | 13 => ![1057877848305,89921408971,18168747475,813199131]
    | 15 => ![856235492445,89921408971,18168747475,813199131]
    | 16 => ![666032252765,92143026115,18168747475,813199131]
    | 17 => ![835221790005,89986217715,18168747475,813199131]
    | 18 => ![683193780354,90646361407,20679959387,661919999]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123991071781,18197678727,135946600,2863339,100334165,3946792,[61257872, 61257872, 61257872, 61257872, 61257872, 67478977, 67478977, 53275960, 75864421, 75864421, 62445033, 75623200, 136839670, 136839670, 136839670, 136839670, 75623200, 75623200, 75623200, 75623200, 60738826, 103705392, 101170876, 154422962, 169722927],[6584609, 6584609, 6584609, 6584609, 6584609, 5962434, 5962434, 7602072, 5279858, 5279858, 6456399, 5296544, 2843728, 2843728, 2843728, 2843728, 5296544, 5296544, 5296544, 5296544, 6644448, 3804283, 3911422, 2497291, 2242506]⟩,
⟨66736,123991071781,18197678727,128310011,3036009,94698049,4185042,[58203236, 58203236, 58203236, 58203236, 58203236, 64833846, 64833846, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 101170876, 154348225, 169722927],[6939071, 6939071, 6939071, 6939071, 6939071, 6211161, 6211161, 7884876, 5478916, 5478916, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3818959, 3911422, 2498535, 2242506]⟩,
⟨66736,123991071781,18197678727,128310011,3036009,94698049,4185042,[58203236, 58203236, 58203236, 58203236, 58203236, 64833847, 64833847, 51418412, 73219290, 73219290, 61237961, 74161393, 134194540, 134194540, 134194540, 134194540, 74161393, 74161393, 74161393, 74161393, 60353500, 103358206, 101170876, 154348225, 169722927],[6939071, 6939071, 6939071, 6939071, 6939071, 6211161, 6211161, 7884876, 5478916, 5478916, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3818959, 3911422, 2498535, 2242506]⟩,
⟨53888,89937441756,17419284519,0,61995776,0,61995776,[93462160, 93462160, 93462160, 93462160, 93462160, 91163937, 91163937, 72859649, 103751393, 103751393, 75170896, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64801225, 104117601, 101170876, 155210900, 169722927],[4247463, 4247463, 4247463, 4247463, 4247463, 4363539, 4363539, 5507545, 3802339, 3802339, 5327831, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6214510, 3788214, 3911422, 2484170, 2242506]⟩,
⟨49888,89812493742,15239754978,0,61995776,0,61995776,[121476764, 121476764, 121476764, 121476764, 121476764, 89292033, 89292034, 89895557, 122759093, 122759093, 86241160, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 68335117, 104082791, 101170876, 155896330, 169722927],[3227329, 3227329, 3227329, 3227329, 3227329, 4458083, 4458083, 4427601, 3191426, 3191426, 4618687, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5884725, 3789424, 3911422, 2472755, 2242506]⟩,
⟨53272,90034037398,18191957015,0,61995776,0,61995776,[90280799, 90280799, 90280799, 90280799, 90280799, 92611081, 92611082, 70925037, 100996525, 100996525, 73913747, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64399913, 104117601, 101170876, 155133062, 169722927],[4408144, 4408144, 4408144, 4408144, 4408144, 4290448, 4290448, 5661546, 3918793, 3918793, 5423635, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6255709, 3788214, 3911422, 2485466, 2242506]⟩,
⟨58946,91954554322,20539891112,0,61995776,0,61995776,[102301664, 102301664, 102301664, 102301664, 102301664, 103020427, 103020427, 78235023, 111405870, 111405870, 78663919, 86322514, 162146343, 162146343, 162146343, 162146343, 86322514, 86322514, 86322514, 86322514, 65916281, 106964169, 103936882, 155427175, 170615920],[3863622, 3863622, 3863622, 3863622, 3863622, 3833238, 3833238, 5115878, 3534807, 3534807, 5086210, 4613849, 2368676, 2368676, 2368676, 2368676, 4613849, 4613849, 4613849, 4613849, 6104273, 3689241, 3794498, 2480568, 2228365]⟩,
⟨51784,89736163545,15863366021,0,61995776,0,61995776,[85127338, 85127338, 85127338, 85127338, 85127338, 88148495, 88148496, 67791176, 96533939, 96533939, 71877303, 84910107, 157509189, 157509189, 157509189, 157509189, 84910107, 84910107, 84910107, 84910107, 63749832, 103936882, 103473852, 155006973, 170268140],[4684930, 4684930, 4684930, 4684930, 4684930, 4515840, 4515840, 5934097, 4107435, 4107435, 5585743, 4697850, 2445897, 2445897, 2445897, 2445897, 4697850, 4697850, 4697850, 4697850, 6322447, 3794498, 3814071, 2487565, 2233427]⟩,
⟨46746,89812493742,13168770468,0,61995776,0,61995776,[130602161, 130602161, 130602161, 130602161, 130602161, 89292034, 89292034, 95444785, 122759093, 122759093, 89847157, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 69486237, 104082791, 101170876, 156119599, 169722927],[2980701, 2980701, 2980701, 2980701, 2980701, 4458083, 4458083, 4153476, 3191426, 3191426, 4430046, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5780243, 3789424, 3911422, 2469037, 2242506]⟩,
⟨49416,89812493742,15047726493,0,61995776,0,61995776,[105708013, 105708013, 105708013, 105708013, 105708013, 89292034, 89292034, 80306451, 114355562, 114355562, 80009973, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66345974, 104082791, 101170876, 155510518, 169722927],[3732917, 3732917, 3732917, 3732917, 3732917, 4458083, 4458083, 4972592, 3432248, 3432248, 4993100, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6065272, 3789424, 3911422, 2479180, 2242506]⟩,
⟨48940,90661880330,15344307010,0,61995776,0,61995776,[82226155, 82226155, 82226155, 82226155, 82226155, 85636245, 85636245, 66026943, 94021689, 94021689, 70730870, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 63383863, 104117601, 101170876, 154935990, 169722927],[4857474, 4857474, 4857474, 4857474, 4857474, 4654664, 4654664, 6094229, 4219203, 4219203, 5677002, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6360018, 3788214, 3911422, 2488748, 2242506]⟩,
⟨54848,89969844467,17972730659,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 91649377, 91649378, 78728841, 112109062, 112109062, 78984811, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 66018718, 104117601, 101170876, 155447044, 169722927],[3829294, 3829294, 3829294, 3829294, 3829294, 4339021, 4339021, 5081719, 3510357, 3510357, 5064013, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6094976, 3788214, 3911422, 2480237, 2242506]⟩,
⟨50132,89736163545,15266405801,0,61995776,0,61995776,[84344815, 84344815, 84344815, 84344815, 84344815, 87470877, 87470877, 67315318, 95856321, 95856321, 71568081, 86671542, 156831571, 156831571, 156831571, 156831571, 86671542, 86671542, 86671542, 86671542, 63651121, 103936882, 104132603, 154987827, 170252294],[4731470, 4731470, 4731470, 4731470, 4731470, 4550064, 4550064, 5977288, 4136080, 4136080, 5610358, 4593091, 2457181, 2457181, 2457181, 2457181, 4593091, 4593091, 4593091, 4593091, 6332581, 3794498, 3787692, 2487884, 2233691]⟩,
⟨63174,93904858148,26432328163,0,61995776,0,61995776,[116335981, 116335981, 116335981, 116335981, 116335981, 115173299, 115173299, 86769405, 123558743, 123558743, 84209726, 101981033, 184533992, 184533992, 184533992, 184533992, 101981033, 101981033, 101981033, 101981033, 67686635, 109965498, 110882785, 155770551, 170900115],[3371263, 3371263, 3371263, 3371263, 3371263, 3403816, 3403816, 4587270, 3169037, 3169037, 4739504, 3877175, 2060266, 2060266, 2060266, 2060266, 3877175, 3877175, 3877175, 3877175, 5943585, 3584887, 3552994, 2474850, 2224932]⟩]
private theorem success : checkAll pk1_30_30_14_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_14_0 lg mn ≤ 103739910808201723 := by decide +kernel
theorem cert : Cert pk1_30_30_14_0 ![5000000000000,1490000000000,0,0] 103739910808201723 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_14_0 103739910808201723 ≤ 106173911031325135 := by decide +kernel
end pk1_30_30_14_0_v

namespace pk1_30_30_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258630296743,0,0,418418387],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,39953221],
![228687835844,0,0,0],
![0,0,0,0],
![0,0,0,2896742],
![0,0,0,0],
![0,0,0,0],
![960615374436,25352854682,0,0],
![0,59598860219,8163971378,500328512],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2272304145072,254980500124,0,530347584],
![4092688924309,145653913024,68934372844,1194895608],
![40782397446694,0,0,78836343],
![0,901709411838,51432601297,0],
![16133335159506,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448377232245,113713793359,29324408915,382722611]
  | some i => match i.val with
    | 1 => ![440467445062,124543194252,18074326317,406520032]
    | 3 => ![415725217396,125581735591,18074326317,432399505]
    | 4 => ![415725217396,125581735591,18074326317,432399505]
    | 5 => ![1071753444445,102802067565,18044319381,626963374]
    | 7 => ![1233910605165,102802064565,18044319381,626963374]
    | 9 => ![1068516339765,102847584750,18044319381,626963374]
    | 10 => ![1172988943965,103133545183,18070936825,626963374]
    | 12 => ![998335514139,102802064565,18773274381,605245243]
    | 13 => ![1369757765565,102802064565,18044319381,626963374]
    | 15 => ![1108680207905,102802064565,18044319381,626963374]
    | 16 => ![1122452966025,103336971829,18044319381,626963374]
    | 17 => ![1197915444545,102802064565,18044319381,626963374]
    | 18 => ![1137818714139,103555863235,22810149760,512313533]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124542414249,18073250605,135946600,2863339,100334165,3946792,[67220893, 67220893, 67220893, 67220893, 67220893, 75466498, 75466498, 69653538, 75466498, 75466498, 92126086, 84348781, 153603424, 153603424, 153603424, 153603424, 84348781, 84348781, 84348781, 84348781, 64796372, 115463910, 112196064, 148117535, 162860960],[5985859, 5985859, 5985859, 5985859, 5985859, 5307384, 5307384, 5765058, 5307384, 5307384, 4314944, 4731234, 2510938, 2510938, 2510938, 2510938, 4731234, 4731234, 4731234, 4731234, 6215008, 3395679, 3507332, 2602293, 2356776]⟩,
⟨66736,124542414249,18073250605,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463910, 112196064, 148042798, 162860960],[6210345, 6210345, 6210345, 6210345, 6210345, 5460238, 5460238, 5933660, 5460238, 5460238, 4375909, 4796962, 2544453, 2544453, 2544453, 2544453, 4796962, 4796962, 4796962, 4796962, 6254566, 3395679, 3507332, 2603537, 2356776]⟩,
⟨66736,124542414249,18073250605,128310011,3036009,94698049,4185042,[64841801, 64841801, 64841801, 64841801, 64841801, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463910, 112196064, 148042798, 162860960],[6210345, 6210345, 6210345, 6210345, 6210345, 5460238, 5460238, 5933660, 5460238, 5460238, 4375909, 4796962, 2544453, 2544453, 2544453, 2544453, 4796962, 4796962, 4796962, 4796962, 6254566, 3395679, 3507332, 2603537, 2356776]⟩,
⟨53888,102704460117,14587121316,0,61995776,0,61995776,[103053160, 103053160, 103053160, 103053160, 103053160, 104400062, 104400062, 97630684, 104400062, 104400062, 110306180, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 70599892, 115463911, 112196064, 149243179, 162860960],[3831854, 3831854, 3831854, 3831854, 3831854, 3778393, 3778393, 4061074, 3778393, 3778393, 3573042, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5687429, 3395679, 3507332, 2583548, 2356776]⟩,
⟨49888,102704460117,12446734469,0,61995776,0,61995776,[118645210, 118645210, 118645210, 118645210, 118645210, 104400062, 104400062, 109804656, 104400062, 104400062, 118217065, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 73125235, 115463910, 112196064, 149732991, 162860960],[3306608, 3306608, 3306608, 3306608, 3306608, 3778393, 3778393, 3590480, 3778393, 3778393, 3318595, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5486403, 3395679, 3507332, 2575391, 2356776]⟩,
⟨53272,102829040700,15494605172,0,61995776,0,61995776,[102741905, 102741905, 102741905, 102741905, 102741905, 105515182, 105515183, 97387662, 105515183, 105515183, 110148260, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 70549480, 115463911, 112196064, 149233401, 162860960],[3845012, 3845012, 3845012, 3845012, 3845012, 3739621, 3739621, 4071347, 3739621, 3739621, 3578533, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5691442, 3395679, 3507332, 2583711, 2356776]⟩,
⟨58946,103115440751,18069890469,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 108078747, 108078748, 105230963, 108078748, 108078748, 115244990, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72176477, 115463911, 112196064, 149548971, 162860960],[3486773, 3486773, 3486773, 3486773, 3486773, 3650488, 3650488, 3749503, 3650488, 3650488, 3401809, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5561928, 3395679, 3507332, 2578456, 2356776]⟩,
⟨51784,102704460117,12969862798,0,61995776,0,61995776,[95993731, 95993731, 95993731, 95993731, 95993731, 99806624, 99806624, 92118817, 99806624, 99806624, 106724462, 95976096, 177943551, 177943551, 177943551, 177943551, 95976096, 95976096, 95976096, 95976096, 69456522, 115463910, 113055681, 149021412, 163670910],[4130271, 4130271, 4130271, 4130271, 4130271, 3969092, 3969092, 4315311, 3969092, 3969092, 3697576, 4131016, 2139864, 2139864, 2139864, 2139864, 4131016, 4131016, 4131016, 4131016, 5782940, 3395679, 3477444, 2587241, 2343288]⟩,
⟨46746,102704460117,10389388376,0,61995776,0,61995776,[131707428, 131707428, 131707428, 131707428, 131707428, 104400062, 104400062, 120003385, 104400062, 104400062, 124844398, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 75240837, 115463910, 112196064, 150143331, 162860960],[2956430, 2956430, 2956430, 2956430, 2956430, 3778393, 3778393, 3268581, 3778393, 3778393, 3133041, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5322993, 3395679, 3507332, 2568558, 2356776]⟩,
⟨49416,102704460117,12270808535,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 104400062, 104400062, 100402980, 104400062, 104400062, 112107673, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 71174971, 115463910, 112196064, 149354720, 162860960],[3701770, 3701770, 3701770, 3701770, 3701770, 3778393, 3778393, 3943883, 3778393, 3778393, 3510405, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5641651, 3395679, 3507332, 2581690, 2356776]⟩,
⟨48940,103319181525,12711448917,0,61995776,0,61995776,[107928138, 107928138, 107928138, 107928138, 107928138, 109902430, 109902430, 101436972, 109902430, 109902430, 112779581, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 71389460, 115463911, 112196064, 149396322, 162860960],[3655725, 3655725, 3655725, 3655725, 3655725, 3587080, 3587080, 3900174, 3587080, 3587080, 3487044, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5624577, 3395679, 3507332, 2580998, 2356776]⟩,
⟨54848,102782237963,15118408326,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 105096251, 105096252, 107102304, 105096252, 105096252, 116461024, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72564664, 115463910, 112196064, 149624264, 162860960],[3403513, 3403513, 3403513, 3403513, 3403513, 3754187, 3754187, 3684438, 3754187, 3754187, 3367762, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5531027, 3395679, 3507332, 2577202, 2356776]⟩,
⟨50132,103458811614,12273380846,0,61995776,0,61995776,[109405579, 109405579, 109405579, 109405579, 109405579, 111152258, 111152258, 102590530, 111152258, 111152258, 113529185, 103945026, 189289184, 189289184, 189289184, 189289184, 103945026, 103945026, 103945026, 103945026, 71628752, 116214157, 117816558, 149442735, 164019618],[3604355, 3604355, 3604355, 3604355, 3604355, 3543624, 3543624, 3851411, 3543624, 3543624, 3460981, 3794214, 2002834, 2002834, 2002834, 2002834, 3794214, 3794214, 3794214, 3794214, 5605528, 3374674, 3329809, 2580225, 2337481]⟩,
⟨72374,113624916614,29323250478,0,61995776,0,61995776,[139266981, 139266981, 139266981, 139266981, 139266981, 136413246, 136413246, 125905739, 136413246, 136413246, 128679863, 117816680, 214550172, 214550172, 214550172, 214550172, 117816680, 117816680, 117816680, 117816680, 76465209, 126324936, 125458923, 150380809, 164796014],[2790425, 2790425, 2790425, 2790425, 2790425, 2853092, 2853092, 3103325, 2853092, 2853092, 3025654, 3329806, 1742416, 1742416, 1742416, 1742416, 3329806, 3329806, 3329806, 3329806, 5238300, 3091588, 3115835, 2564603, 2324552]⟩]
private theorem success : checkAll pk1_30_30_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_16_0 lg mn ≤ 113504053810868244 := by decide +kernel
theorem cert : Cert pk1_30_30_16_0 ![5000000000000,1490000000000,0,0] 113504053810868244 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_16_0 113504053810868244 ≤ 116045893904053756 := by decide +kernel
end pk1_30_30_16_0_v

namespace pk1_30_30_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258630296743,0,0,418418387],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,39953221],
![228687835844,0,0,0],
![0,0,0,0],
![0,0,0,2896742],
![0,0,0,0],
![0,0,0,0],
![399529043004,39418120630,0,554055910],
![0,21702688450,6416251542,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2572847332752,418301517858,0,561438250],
![3490506966796,0,60706992585,1350125842],
![0,0,0,173250144],
![41645122547958,721123819574,38567293076,0],
![16133335159506,186749393375,22840408317,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448377232246,114636741320,29135073080,382756819]
  | some i => match i.val with
    | 1 => ![440467445063,124543194252,18074326317,406520032]
    | 3 => ![415725217397,124543194252,18074326317,432399505]
    | 4 => ![415725217397,124543194252,18074326317,432399505]
    | 5 => ![1071753444446,102814229156,18044319380,661621259]
    | 7 => ![1233910605166,102814229156,18044319380,661621259]
    | 9 => ![1068516339766,102847584750,18044319380,661621259]
    | 10 => ![1172988943966,103133545183,18070936825,661621259]
    | 12 => ![998335514140,103050097948,19757686191,660777405]
    | 13 => ![1376326989146,102814229156,18044319380,661621259]
    | 15 => ![1108680207906,102814229156,18044319380,661621259]
    | 16 => ![1122452966026,103336971829,18044319380,661621259]
    | 17 => ![1197915444546,102814229156,18044319380,661621259]
    | 18 => ![1133514714140,103734392636,22857501855,567310795]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124542414249,18073250605,135946600,2863339,100334165,3946792,[67220893, 67220893, 67220893, 67220893, 67220893, 75466498, 75466498, 69653538, 75466498, 75466498, 64753350, 78418656, 107964386, 107964386, 107964386, 107964386, 78418656, 78418656, 78418656, 78418656, 60738826, 103358206, 100432974, 148117535, 162860960],[5985859, 5985859, 5985859, 5985859, 5985859, 5307384, 5307384, 5765058, 5307384, 5307384, 6219425, 5103176, 3654464, 3654464, 3654464, 3654464, 5103176, 5103176, 5103176, 5103176, 6644448, 3818959, 3942615, 2602293, 2356776]⟩,
⟨66736,124542414249,18073250605,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358206, 100432974, 148042798, 162860960],[6210345, 6210345, 6210345, 6210345, 6210345, 5460238, 5460238, 5933660, 5460238, 5460238, 6343344, 5204292, 3724440, 3724440, 3724440, 3724440, 5204292, 5204292, 5204292, 5204292, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,124542414249,18073250605,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358206, 100432974, 148042798, 162860960],[6210345, 6210345, 6210345, 6210345, 6210345, 5460238, 5460238, 5933660, 5460238, 5460238, 6343344, 5204292, 3724440, 3724440, 3724440, 3724440, 5204292, 5204292, 5204292, 5204292, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨53888,102704460117,14587121316,0,61995776,0,61995776,[103053160, 103053160, 103053160, 103053160, 103053160, 104400062, 104400062, 97630684, 104400062, 104400062, 82933445, 87986220, 138276375, 138276375, 138276375, 138276375, 87986220, 87986220, 87986220, 87986220, 66542346, 103358207, 100432974, 149243179, 162860960],[3831854, 3831854, 3831854, 3831854, 3831854, 3778393, 3778393, 4061074, 3778393, 3778393, 4815409, 4524036, 2812179, 2812179, 2812179, 2812179, 4524036, 4524036, 4524036, 4524036, 6047448, 3818959, 3942615, 2583548, 2356776]⟩,
⟨49888,102704460117,12446734469,0,61995776,0,61995776,[118645210, 118645210, 118645210, 118645210, 118645210, 104400063, 104400063, 109804656, 104400063, 104400063, 90844330, 87986220, 151466330, 151466330, 151466330, 151466330, 87986220, 87986220, 87986220, 87986220, 69067689, 103358207, 100432974, 149732991, 162860960],[3306608, 3306608, 3306608, 3306608, 3306608, 3778393, 3778393, 3590480, 3778393, 3778393, 4379681, 4524036, 2546527, 2546527, 2546527, 2546527, 4524036, 4524036, 4524036, 4524036, 5818233, 3818959, 3942615, 2575391, 2356776]⟩,
⟨53272,102829040700,15494605172,0,61995776,0,61995776,[102741905, 102741905, 102741905, 102741905, 102741905, 105515182, 105515183, 97387662, 105515183, 105515183, 82775524, 87986220, 138013071, 138013071, 138013071, 138013071, 87986220, 87986220, 87986220, 87986220, 66491934, 103358207, 100432974, 149233401, 162860960],[3845012, 3845012, 3845012, 3845012, 3845012, 3739621, 3739621, 4071347, 3739621, 3739621, 4824801, 4524036, 2817961, 2817961, 2817961, 2817961, 4524036, 4524036, 4524036, 4524036, 6052024, 3818959, 3942615, 2583711, 2356776]⟩,
⟨58946,103115440751,18069890469,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 108078747, 108078748, 105230963, 108078748, 108078748, 87872255, 87986220, 146510938, 146510938, 146510938, 146510938, 87986220, 87986220, 87986220, 87986220, 68118931, 103358207, 100432974, 149548971, 162860960],[3486773, 3486773, 3486773, 3486773, 3486773, 3650488, 3650488, 3749503, 3650488, 3650488, 4529792, 4524036, 2631352, 2631352, 2631352, 2631352, 4524036, 4524036, 4524036, 4524036, 5904348, 3818959, 3942615, 2578456, 2356776]⟩,
⟨51784,102704460117,12969862798,0,61995776,0,61995776,[95993731, 95993731, 95993731, 95993731, 95993731, 99806624, 99806624, 92118817, 99806624, 99806624, 79351726, 87986220, 132304513, 132304513, 132304513, 132304513, 87986220, 87986220, 87986220, 87986220, 65398976, 103949432, 102453865, 149021412, 163670910],[4130271, 4130271, 4130271, 4130271, 4130271, 3969092, 3969092, 4315311, 3969092, 3969092, 5038633, 4524036, 2943318, 2943318, 2943318, 2943318, 4524036, 4524036, 4524036, 4524036, 6153145, 3794061, 3857188, 2587241, 2343288]⟩,
⟨46746,102704460117,10389388376,0,61995776,0,61995776,[131707428, 131707428, 131707428, 131707428, 131707428, 104400063, 104400063, 120496567, 104400063, 104400063, 97792142, 87986221, 163050538, 163050538, 163050538, 163050538, 87986221, 87986220, 87986220, 87986220, 71285596, 103358207, 100432974, 150163174, 162860960],[2956430, 2956430, 2956430, 2956430, 2956430, 3778393, 3778393, 3254773, 3778393, 3778393, 4054248, 4524036, 2353619, 2353619, 2353619, 2353619, 4524036, 4524036, 4524036, 4524036, 5632845, 3818959, 3942615, 2568227, 2356776]⟩,
⟨49416,102704460117,12270808535,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 104400062, 104400062, 100402980, 104400062, 104400062, 84734937, 87986220, 141280034, 141280034, 141280034, 141280034, 87986220, 87986220, 87986220, 87986220, 67117425, 103358207, 100432974, 149354720, 162860960],[3701770, 3701770, 3701770, 3701770, 3701770, 3778393, 3778393, 3943883, 3778393, 3778393, 4708268, 4524036, 2746220, 2746220, 2746220, 2746220, 4524036, 4524036, 4524036, 4524036, 5995250, 3818959, 3942615, 2581690, 2356776]⟩,
⟨48940,103319181525,12711448917,0,61995776,0,61995776,[107928138, 107928138, 107928138, 107928138, 107928138, 109902430, 109902430, 101436972, 109902430, 109902430, 85406846, 87986220, 142400318, 142400318, 142400318, 142400318, 87986220, 87986220, 87986220, 87986220, 67331914, 103358207, 100432974, 149396322, 162860960],[3655725, 3655725, 3655725, 3655725, 3655725, 3587080, 3587080, 3900174, 3587080, 3587080, 4668307, 4524036, 2721619, 2721619, 2721619, 2721619, 4524036, 4524036, 4524036, 4524036, 5975782, 3818959, 3942615, 2580998, 2356776]⟩,
⟨54848,102782237963,15118408326,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 105096251, 105096252, 107102304, 105096252, 105096252, 89088288, 87986220, 148538452, 148538452, 148538452, 148538452, 87986220, 87986220, 87986220, 87986220, 68507118, 103358207, 100432974, 149624264, 162860960],[3403513, 3403513, 3403513, 3403513, 3403513, 3754187, 3754187, 3684438, 3754187, 3754187, 4468374, 4524036, 2595283, 2595283, 2595283, 2595283, 4524036, 4524036, 4524036, 4524036, 5869114, 3818959, 3942615, 2577202, 2356776]⟩,
⟨50132,103627103524,12236674965,0,61995776,0,61995776,[108991740, 108991740, 108991740, 108991740, 108991740, 110802175, 110802175, 102267413, 110802175, 110802175, 85946482, 94698049, 143300063, 143300063, 143300063, 143300063, 94698049, 94698049, 94698049, 94698049, 67504179, 105713113, 106109308, 149429735, 164008858],[3618744, 3618744, 3618744, 3618744, 3618744, 3555797, 3555797, 3865069, 3555797, 3555797, 4636213, 4185042, 2701861, 2701861, 2701861, 2701861, 4185042, 4185042, 4185042, 4185042, 5960146, 3732739, 3718964, 2580441, 2337660]⟩,
⟨72374,114614925844,29133914643,0,61995776,0,61995776,[139266981, 139266981, 139266981, 139266981, 139266981, 136413246, 136413246, 125905739, 136413246, 136413246, 101307127, 122686606, 168911134, 168911134, 168911134, 168911134, 122686606, 122686606, 122686606, 122686606, 72407663, 114219232, 113472560, 150380809, 164796014],[2790425, 2790425, 2790425, 2790425, 2790425, 2853092, 2853092, 3103325, 2853092, 2853092, 3905663, 3193456, 2256025, 2256025, 2256025, 2256025, 3193456, 3193456, 3193456, 3193456, 5543524, 3436988, 3462949, 2564603, 2324552]⟩]
private theorem success : checkAll pk1_30_30_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_24_0 lg mn ≤ 111143644568283410 := by decide +kernel
theorem cert : Cert pk1_30_30_24_0 ![5000000000000,1490000000000,0,0] 111143644568283410 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_24_0 111143644568283410 ≤ 113685484661468922 := by decide +kernel
end pk1_30_30_24_0_v

namespace pk1_30_30_26_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54870994443,0,0,520726979],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,39880351],
![479568619278,0,0,0],
![0,0,0,4692001],
![0,591369301,0,0],
![0,0,0,0],
![0,0,0,0],
![352407561870,60646572182,6316755940,123662702],
![0,0,0,415935168],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2572847332752,418301517858,60706992585,605469213],
![3490506966797,0,0,1301097435],
![0,0,0,178247589],
![41645122547958,721804339608,38290495211,0],
![16133335159506,186068873341,23117206182,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942322211839,108469003221,23627049746,462871882]
  | some i => match i.val with
    | 1 => ![440467445062,124102328070,18173821920,406520032]
    | 3 => ![415725217396,124102328070,18173821920,431777519]
    | 4 => ![415725217396,124102328070,18173821920,431777519]
    | 5 => ![757044017985,102697096753,18143814982,674356909]
    | 7 => ![1016034904465,102697096753,18143814982,674356909]
    | 9 => ![774835182385,102697096753,18143814982,674356909]
    | 10 => ![828644019485,102697096753,18170432427,674356909]
    | 12 => ![714514395085,102860122131,18143814982,674356909]
    | 13 => ![1061358011645,102697096753,18143814982,674356909]
    | 15 => ![858971763965,102697096753,18143814982,674356909]
    | 16 => ![672098656825,103182241171,18143814982,674356909]
    | 17 => ![835221519565,102697096753,18143814982,674356909]
    | 18 => ![704846611839,102933408291,20575836353,673513056]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124101548067,18172746208,135946600,2863339,100334165,3946792,[61152837, 61152837, 61152837, 61152837, 61152837, 79299382, 79299382, 73191187, 79299382, 79299382, 64753350, 78418656, 107964386, 107964386, 107964386, 107964386, 78418656, 78418656, 78418656, 78418656, 60738826, 103358206, 100432974, 148117535, 162860960],[6596718, 6596718, 6596718, 6596718, 6596718, 5042254, 5042254, 5481153, 5042254, 5042254, 6219425, 5103176, 3654464, 3654464, 3654464, 3654464, 5103176, 5103176, 5103176, 5103176, 6644448, 3818959, 3942615, 2602293, 2356776]⟩,
⟨66736,124101548067,18172746208,128310011,3036009,94698049,4185042,[58098201, 58098201, 58098201, 58098201, 58098201, 77286811, 77286811, 71333638, 77286811, 77286811, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358206, 100432974, 148042798, 162860960],[6952583, 6952583, 6952583, 6952583, 6952583, 5181468, 5181468, 5629020, 5181468, 5181468, 6343344, 5204292, 3724440, 3724440, 3724440, 3724440, 5204292, 5204292, 5204292, 5204292, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,124101548067,18172746208,128310011,3036009,94698049,4185042,[58098201, 58098201, 58098201, 58098201, 58098201, 77286811, 77286811, 71333638, 77286811, 77286811, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956849, 76956849, 76956849, 76956849, 60353500, 103358206, 100432974, 148042798, 162860960],[6952583, 6952583, 6952583, 6952583, 6952583, 5181468, 5181468, 5629020, 5181468, 5181468, 6343344, 5204292, 3724440, 3724440, 3724440, 3724440, 5204292, 5204292, 5204292, 5204292, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨53888,102587327713,14613105306,0,61995776,0,61995776,[93462160, 93462160, 93462160, 93462160, 93462160, 100586637, 100586638, 92838748, 100586637, 100586637, 77520718, 87986220, 129251642, 129251642, 129251642, 129251642, 87986220, 87986220, 87986220, 87986220, 64814475, 103358207, 100432974, 148908043, 162860960],[4247463, 4247463, 4247463, 4247463, 4247463, 3936119, 3936119, 4278950, 3936119, 3936119, 5165288, 4524036, 3010357, 3010357, 3010357, 3010357, 4524036, 4524036, 4524036, 4524036, 6213150, 3818959, 3942615, 2589129, 2356776]⟩,
⟨49888,102587327713,12472110987,0,61995776,0,61995776,[125436334, 125436334, 125436334, 125436334, 125436334, 100586637, 100586637, 112282502, 108644954, 108644954, 90155649, 87986220, 150318081, 150318081, 150318081, 150318081, 87986220, 87986220, 87986220, 87986220, 68847845, 103358207, 100432974, 149690351, 162860960],[3116468, 3116468, 3116468, 3116468, 3116468, 3936119, 3936119, 3504327, 3630802, 3630802, 4414465, 4524036, 2565648, 2565648, 2565648, 2565648, 4524036, 4524036, 4524036, 4524036, 5838187, 3818959, 3942615, 2576101, 2356776]⟩,
⟨53272,102615571353,15539607266,0,61995776,0,61995776,[95658604, 95658604, 95658604, 95658604, 95658604, 102033781, 102033781, 94174423, 102033781, 102033781, 78388666, 87986220, 130698786, 130698786, 130698786, 130698786, 87986220, 87986220, 87986220, 87986220, 65091544, 103358207, 100432974, 148961783, 162860960],[4144437, 4144437, 4144437, 4144437, 4144437, 3874946, 3874946, 4211489, 3874946, 3874946, 5105250, 4524036, 2978579, 2978579, 2978579, 2978579, 4524036, 4524036, 4524036, 4524036, 6184706, 3818959, 3942615, 2588234, 2356776]⟩,
⟨58946,102665862278,18169386071,0,61995776,0,61995776,[102301664, 102301664, 102301664, 102301664, 102301664, 104054573, 104054574, 98214122, 106410615, 106410615, 81013741, 87986220, 135075619, 135075619, 135075619, 135075619, 87986220, 87986220, 87986220, 87986220, 65929531, 103358207, 100432974, 149124318, 162860960],[3863622, 3863622, 3863622, 3863622, 3863622, 3790406, 3790406, 4036410, 3708488, 3708488, 4929581, 4524036, 2882466, 2882466, 2882466, 2882466, 4524036, 4524036, 4524036, 4524036, 6103071, 3818959, 3942615, 2585527, 2356776]⟩,
⟨51784,102587327713,12995997532,0,61995776,0,61995776,[88211587, 88211587, 88211587, 88211587, 88211587, 97127255, 97127255, 89645832, 97127255, 97127255, 75445899, 87986220, 125792260, 125792260, 125792260, 125792260, 87986220, 87986220, 87986220, 87986220, 64152143, 103358207, 100432974, 148779578, 162860960],[4512653, 4512653, 4512653, 4512653, 4512653, 4082355, 4082355, 4440214, 4082355, 4082355, 5308809, 4524036, 3106502, 3106502, 3106502, 3106502, 4524036, 4524036, 4524036, 4524036, 6281145, 3818959, 3942615, 2591268, 2356776]⟩,
⟨46746,102587327713,10414640979,0,61995776,0,61995776,[131031796, 131031796, 131031796, 131031796, 131031796, 100586637, 100586637, 115685148, 108644954, 108644954, 92366755, 87986220, 154004696, 154004696, 154004696, 154004696, 87986220, 87986220, 87986220, 87986220, 69553683, 103358207, 100432974, 149827254, 162860960],[2971266, 2971266, 2971266, 2971266, 2971266, 3936119, 3936119, 3389485, 3630802, 3630802, 4302788, 4524036, 2504256, 2504256, 2504256, 2504256, 4524036, 4524036, 4524036, 4524036, 5774121, 3818959, 3942615, 2573821, 2356776]⟩,
⟨49416,102587327713,12296038749,0,61995776,0,61995776,[106045839, 106045839, 106045839, 106045839, 106045839, 100586637, 100586637, 100490985, 108644954, 108644954, 82493291, 87986220, 137542498, 137542498, 137542498, 137542498, 87986220, 87986220, 87986220, 87986220, 66401838, 103358207, 100432974, 149215926, 162860960],[3721171, 3721171, 3721171, 3721171, 3721171, 3936119, 3936119, 3940163, 3630802, 3630802, 4841587, 4524036, 2828294, 2828294, 2828294, 2828294, 4524036, 4524036, 4524036, 4524036, 6060201, 3818959, 3942615, 2584002, 2356776]⟩,
⟨48940,103096387827,12757792461,0,61995776,0,61995776,[82975087, 82975087, 82975087, 82975087, 82975087, 93677145, 93677145, 86461474, 93677145, 93677145, 73376641, 87986220, 122342150, 122342150, 122342150, 122342150, 87986220, 87986220, 87986220, 87986220, 63491586, 103358207, 100432974, 148651457, 162860960],[4812932, 4812932, 4812932, 4812932, 4812932, 4236605, 4236605, 4605584, 4236605, 4236605, 5466391, 4524036, 3203100, 3203100, 3203100, 3203100, 4524036, 4524036, 4524036, 4524036, 6348959, 3818959, 3942615, 2593402, 2356776]⟩,
⟨54848,102596801955,15159719431,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 101072077, 101072078, 98707940, 106945645, 106945645, 81334634, 87986220, 135610649, 135610649, 135610649, 135610649, 87986220, 87986220, 87986220, 87986220, 66031967, 103358207, 100432974, 149144186, 162860960],[3829294, 3829294, 3829294, 3829294, 3829294, 3915599, 3915599, 4015536, 3689885, 3689885, 4910496, 4524036, 2870717, 2870717, 2870717, 2870717, 4524036, 4524036, 4524036, 4524036, 6093773, 3818959, 3942615, 2585196, 2356776]⟩,
⟨50132,102587327713,12463458814,0,61995776,0,61995776,[87018010, 87018010, 87018010, 87018010, 87018010, 96340857, 96340857, 88920008, 96340857, 96340857, 74974245, 87986220, 125005862, 125005862, 125005862, 125005862, 87986220, 87986220, 87986220, 87986220, 64001579, 103949432, 103301335, 148750375, 163446586],[4572937, 4572937, 4572937, 4572937, 4572937, 4115597, 4115597, 4476873, 4115597, 4115597, 5341434, 4524036, 3128520, 3128520, 3128520, 3128520, 4524036, 4524036, 4524036, 4524036, 6296602, 3794061, 3821363, 2591754, 2347024]⟩,
⟨63174,108468223218,23625941909,0,61995776,0,61995776,[116335981, 116335981, 116335981, 116335981, 116335981, 115657237, 115657237, 106748504, 115657237, 115657237, 86559549, 104826754, 144322241, 144322241, 144322241, 144322241, 104826754, 104826754, 104826754, 104826754, 67699885, 109977436, 106864867, 149467694, 164040275],[3371263, 3371263, 3371263, 3371263, 3371263, 3390266, 3390266, 3696740, 3390266, 3390266, 4599751, 3763557, 2679414, 2679414, 2679414, 2679414, 3763557, 3763557, 3763557, 3763557, 5942383, 3584472, 3692694, 2579809, 2337137]⟩]
private theorem success : checkAll pk1_30_30_26_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_26_0 lg mn ≤ 103090409821688814 := by decide +kernel
theorem cert : Cert pk1_30_30_26_0 ![5000000000000,1490000000000,0,0] 103090409821688814 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_26_0 103090409821688814 ≤ 105524410044812226 := by decide +kernel
end pk1_30_30_26_0_v

namespace pk1_30_30_28_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258630296743,0,0,418418387],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,228069628],
![10538504121,16428580186,0,0],
![0,0,0,0],
![0,0,0,424310841],
![570362486472,36905229931,1202788085,0],
![0,20175389019,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2620163221008,417898835205,0,505963652],
![3490506966796,0,63515075588,1412022015],
![0,0,0,0],
![41645122547958,720824394681,38560134789,0],
![16133335159506,187048818268,22847566605,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448377232245,104620521987,31048332761,383329408]
  | some i => match i.val with
    | 1 => ![440467445062,113884925208,20479706770,406520032]
    | 3 => ![415725217396,113884925208,20479706770,433740624]
    | 4 => ![415725217396,113884925208,20479706770,433740624]
    | 5 => ![1071753444445,90828518753,20449699833,776561929]
    | 7 => ![1241332308245,90828521753,20449699833,776561929]
    | 9 => ![1001533963145,91339500778,20449699833,776561929]
    | 10 => ![1172988943965,91528248050,20638520079,766118304]
    | 12 => ![985286862585,91562983357,21890201729,712068480]
    | 13 => ![1373451070925,90828521753,20449699833,776561929]
    | 15 => ![1108680207905,90828521753,20449699833,776561929]
    | 16 => ![1008326983285,92340736086,20449699833,776561929]
    | 17 => ![1197915444545,91836754490,20449699833,776561929]
    | 18 => ![1232252714139,92493187370,23370492185,649493712]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,113884145205,20478631058,135946600,2863339,100334165,3946792,[67220893, 67220893, 67220893, 67220893, 67220893, 74737790, 74737790, 53275960, 75864421, 75864421, 62445033, 75623200, 136839670, 136839670, 136839670, 136839670, 75623200, 75623200, 75623200, 75623200, 60738826, 103358207, 100432974, 148117535, 162860960],[5985859, 5985859, 5985859, 5985859, 5985859, 5358039, 5358039, 7602072, 5279858, 5279858, 6456399, 5296544, 2843728, 2843728, 2843728, 2843728, 5296544, 5296544, 5296544, 5296544, 6644448, 3818959, 3942615, 2602293, 2356776]⟩,
⟨66736,113884145205,20478631058,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 72092659, 72092659, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 100432974, 148042798, 162860960],[6210345, 6210345, 6210345, 6210345, 6210345, 5568600, 5568600, 7884876, 5478916, 5478916, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,113884145205,20478631058,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 72092659, 72092659, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 100432974, 148042798, 162860960],[6210345, 6210345, 6210345, 6210345, 6210345, 5568600, 5568600, 7884876, 5478916, 5478916, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨53888,90718752715,17245962911,0,61995776,0,61995776,[103053160, 103053160, 103053160, 103053160, 103053160, 98492310, 98492310, 81253106, 115703589, 115703589, 80625128, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66542346, 103358206, 100432974, 149243179, 162860960],[3831854, 3831854, 3831854, 3831854, 3831854, 4024651, 4024651, 4915345, 3388969, 3388969, 4952693, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6047448, 3818959, 3942615, 2583548, 2356776]⟩,
⟨49888,90718752715,15043415659,0,61995776,0,61995776,[106603833, 106603833, 106603833, 106603833, 106603833, 98492310, 98492310, 93984264, 133832628, 133832628, 88898082, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 69183270, 103358207, 100432974, 149755409, 162860960],[3701770, 3701770, 3701770, 3701770, 3701770, 4024651, 4024651, 4221093, 2909761, 2909761, 4477980, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5807742, 3818959, 3942615, 2575018, 2356776]⟩,
⟨53272,90993917661,17989601866,0,61995776,0,61995776,[96301306, 96301306, 96301306, 96301306, 96301306, 100406547, 100406547, 75981388, 108196717, 108196717, 77199463, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65448792, 103358207, 100432974, 149031074, 162860960],[4117269, 4117269, 4117269, 4117269, 4117269, 3943732, 3943732, 5271767, 3646386, 3646386, 5187510, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6148031, 3818959, 3942615, 2587080, 2356776]⟩,
⟨58946,91513619847,20637473723,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 103994052, 103994052, 88853386, 126526309, 126526309, 85563937, 78468666, 147393845, 147393845, 147393845, 147393845, 78468666, 78468666, 78468666, 78468666, 68118931, 103555055, 100624251, 149548971, 163041185],[3486773, 3486773, 3486773, 3486773, 3486773, 3792510, 3792510, 4480238, 3085950, 3085950, 4658964, 5099716, 2614344, 2614344, 2614344, 2614344, 5099716, 5099716, 5099716, 5099716, 5904348, 3810638, 3934529, 2578456, 2353775]⟩,
⟨51784,91519644574,15465433411,0,61995776,0,61995776,[94739065, 94739065, 94739065, 94739065, 94739065, 104022218, 104022218, 74761620, 106459780, 106459780, 76406834, 83068047, 156033224, 156033224, 156033224, 156033224, 83068047, 83068047, 83068047, 83068047, 65195766, 105106788, 102132067, 148981998, 163638288],[4183308, 4183308, 4183308, 4183308, 4183308, 3791530, 3791530, 5356142, 3706778, 3706778, 5242338, 4807404, 2470476, 2470476, 2470476, 2470476, 4807404, 4807404, 4807404, 4807404, 6174006, 3753821, 3870791, 2587897, 2343831]⟩,
⟨46746,90718752715,12973389881,0,61995776,0,61995776,[106603833, 106603833, 106603833, 106603833, 106603833, 98492310, 98492310, 103903074, 138170933, 138170933, 95343518, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 71240807, 103358207, 100432974, 150154487, 162860960],[3701770, 3701770, 3701770, 3701770, 3701770, 4024651, 4024651, 3795927, 2814494, 2814494, 4157757, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5636410, 3818959, 3942615, 2568372, 2356776]⟩,
⟨49416,90718752715,14852519126,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 98492310, 98492310, 84025403, 119651311, 119651311, 82426620, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 67117425, 103358207, 100432974, 149354720, 162860960],[3701770, 3701770, 3701770, 3701770, 3701770, 4024651, 4024651, 4750466, 3278439, 3278439, 4845552, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5995250, 3818959, 3942615, 2581690, 2356776]⟩,
⟨48940,92326919697,14997960478,0,61995776,0,61995776,[96954479, 96954479, 96954479, 96954479, 96954479, 107796299, 107796299, 76491373, 108922930, 108922930, 77530861, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 65554582, 103358207, 100432974, 149051593, 162860960],[4089658, 4089658, 4089658, 4089658, 4089658, 3660309, 3660309, 5236490, 3621137, 3621137, 5164587, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6137170, 3818959, 3942615, 2586738, 2356776]⟩,
⟨54848,91822474499,17560005021,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 105437974, 105437974, 90724727, 129191079, 129191079, 86779971, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 68507118, 103358207, 100432974, 149624264, 162860960],[3403513, 3403513, 3403513, 3403513, 3403513, 3742306, 3742306, 4385722, 3011687, 3011687, 4586642, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5869114, 3818959, 3942615, 2577202, 2356776]⟩,
⟨50132,92479290094,14668106830,0,61995776,0,61995776,[118485792, 118485792, 118485792, 118485792, 118485792, 108508644, 108508644, 93302609, 132861957, 132861957, 88455129, 88392833, 166035186, 166035186, 166035186, 166035186, 88392833, 88392833, 88392833, 88392833, 69041869, 106903257, 103877693, 149727983, 164255703],[3311072, 3311072, 3311072, 3311072, 3311072, 3635541, 3635541, 4255521, 2931077, 2931077, 4500353, 4503499, 2303917, 2303917, 2303917, 2303917, 4503499, 4503499, 4503499, 4503499, 5820576, 3691359, 3797000, 2575475, 2333550]⟩,
⟨72374,104610772411,31047174324,0,61995776,0,61995776,[139266981, 139266981, 139266981, 139266981, 139266981, 149274338, 149274338, 109528162, 155966978, 155966978, 98998810, 115890410, 216942228, 216942228, 216942228, 216942228, 115890410, 115890410, 115890410, 115890410, 72407663, 114219232, 112892229, 150380809, 164796014],[2790425, 2790425, 2790425, 2790425, 2790425, 2583029, 2583029, 3600093, 2471579, 2471579, 4003240, 3383738, 1722717, 1722717, 1722717, 1722717, 3383738, 3383738, 3383738, 3383738, 5543524, 3436988, 3483127, 2564603, 2324552]⟩]
private theorem success : checkAll pk1_30_30_28_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_28_0 lg mn ≤ 109850837163838769 := by decide +kernel
theorem cert : Cert pk1_30_30_28_0 ![5000000000000,1490000000000,0,0] 109850837163838769 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_28_0 109850837163838769 ≤ 112392677257024281 := by decide +kernel
end pk1_30_30_28_0_v

namespace pk1_30_30_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54870994443,0,0,520726979],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,44698835],
![466893487523,0,0,0],
![0,0,0,0],
![0,591369301,0,4404462],
![0,0,0,0],
![0,0,0,0],
![926169025058,84477478002,0,0],
![0,0,8064475776,540020204],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2272304145072,258229760088,68934372844,1627972693],
![4092688924308,142404653060,0,0],
![0,0,0,176106842],
![42869872125291,699712754445,57608371622,0],
![16790647291951,201996657394,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942322200797,109187764377,23506206930,462101965]
  | some i => match i.val with
    | 1 => ![440467429085,124102328070,18173821920,406520032]
    | 3 => ![415725206354,124102328070,18173821920,431777519]
    | 4 => ![415725206354,124102328070,18173821920,431777519]
    | 5 => ![769718965168,102684932163,18143814958,581018348]
    | 7 => ![1025541276388,102684935163,18143814958,581018348]
    | 9 => ![787510460628,102684935163,18143814958,581018348]
    | 10 => ![828644003508,102684935163,18170432427,581018348]
    | 12 => ![727189342268,102845866784,18143814958,607406293]
    | 13 => ![1093450289948,102684935163,18143814958,581018348]
    | 15 => ![884424302908,102684935163,18143814958,581018348]
    | 16 => ![717521397088,102919484004,18143814958,615665201]
    | 17 => ![835221503588,102684932163,18143814958,581018348]
    | 18 => ![717521800797,102919484004,20436399960,615665201]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124101548067,18172746208,135946600,2863339,100334165,3946792,[61152837, 61152837, 61152837, 61152837, 61152837, 78268381, 78268381, 72239600, 78268381, 78268381, 92126086, 84348781, 153603424, 153603424, 153603424, 153603424, 84348781, 84348781, 84348781, 84348781, 64796372, 115463911, 112196064, 154422962, 169722927],[6596718, 6596718, 6596718, 6596718, 6596718, 5113570, 5113570, 5556903, 5113570, 5113570, 4314944, 4731234, 2510938, 2510938, 2510938, 2510938, 4731234, 4731234, 4731234, 4731234, 6215008, 3395679, 3507332, 2497291, 2242506]⟩,
⟨66736,124101548067,18172746208,128310011,3036009,94698049,4185042,[58098201, 58098201, 58098201, 58098201, 58098201, 76255809, 76255809, 70382051, 76255809, 76255809, 90919014, 83243611, 151590853, 151590853, 151590853, 151590853, 83243611, 83243611, 83243611, 83243611, 64411046, 115463911, 112196064, 154348225, 169722927],[6952583, 6952583, 6952583, 6952583, 6952583, 5252785, 5252785, 5704770, 5252785, 5252785, 4375909, 4796962, 2544453, 2544453, 2544453, 2544453, 4796962, 4796962, 4796962, 4796962, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨66736,124101548067,18172746208,128310011,3036009,94698049,4185042,[58098201, 58098201, 58098201, 58098201, 58098201, 76255809, 76255809, 70382051, 76255809, 76255809, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463910, 112196064, 154348225, 169722927],[6952583, 6952583, 6952583, 6952583, 6952583, 5252785, 5252785, 5704770, 5252785, 5252785, 4375909, 4796962, 2544453, 2544453, 2544453, 2544453, 4796962, 4796962, 4796962, 4796962, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨53888,102587327713,14613105306,0,61995776,0,61995776,[95026992, 95026992, 95026992, 95026992, 95026992, 100586637, 100586637, 92838748, 100586637, 100586637, 105511813, 94272982, 175921681, 175921681, 175921681, 175921681, 94272982, 94272982, 94272982, 94272982, 69069416, 115463910, 112196064, 155251756, 169722927],[4171137, 4171137, 4171137, 4171137, 4171137, 3936119, 3936119, 4278950, 3936119, 3936119, 3739738, 4206511, 2164283, 2164283, 2164283, 2164283, 4206511, 4206511, 4206511, 4206511, 5818076, 3395679, 3507332, 2483489, 2242506]⟩,
⟨49888,102587327713,12472110987,0,61995776,0,61995776,[126609957, 126609957, 126609957, 126609957, 126609957, 100586638, 100586638, 112044605, 108644954, 108644954, 117992154, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 73053438, 115463911, 112196064, 156024493, 169722927],[3083608, 3083608, 3083608, 3083608, 3083608, 3936119, 3936119, 3512598, 3630802, 3630802, 3324893, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5492119, 3395679, 3507332, 2470621, 2242506]⟩,
⟨53272,102615571353,15539607266,0,61995776,0,61995776,[97223435, 97223435, 97223435, 97223435, 97223435, 102033781, 102033781, 94174423, 102033781, 102033781, 106379761, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 69346485, 115463911, 112196064, 155305497, 169722927],[4078289, 4078289, 4078289, 4078289, 4078289, 3874946, 3874946, 4211489, 3874946, 3874946, 3709561, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5792928, 3395679, 3507332, 2482594, 2242506]⟩,
⟨58946,102665862278,18169386071,0,61995776,0,61995776,[102301664, 102301664, 102301664, 102301664, 102301664, 104054573, 104054574, 97262535, 105379614, 105379614, 108386477, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 69987077, 115463911, 112196064, 155429745, 169722927],[3863622, 3863622, 3863622, 3863622, 3863622, 3790406, 3790406, 4076636, 3744335, 3744335, 3639789, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5736211, 3395679, 3507332, 2480525, 2242506]⟩,
⟨51784,102587327713,12995997532,0,61995776,0,61995776,[89776418, 89776418, 89776418, 89776418, 89776418, 97127255, 97127255, 89645832, 97127255, 97127255, 103436994, 94272982, 172462299, 172462299, 172462299, 172462299, 94272982, 94272982, 94272982, 94272982, 68407084, 115463911, 112196064, 155123291, 169722927],[4433618, 4433618, 4433618, 4433618, 4433618, 4082355, 4082355, 4440214, 4082355, 4082355, 3815629, 4206511, 2206065, 2206065, 2206065, 2206065, 4206511, 4206511, 4206511, 4206511, 5878193, 3395679, 3507332, 2485628, 2242506]⟩,
⟨46746,102587327713,10414640979,0,61995776,0,61995776,[132433674, 132433674, 132433674, 132433674, 132433674, 100586638, 100586638, 117142886, 108644954, 108644954, 121305116, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 74111014, 115463911, 112196064, 156229619, 169722927],[2940482, 2940482, 2940482, 2940482, 2940482, 3936119, 3936119, 3348671, 3630802, 3630802, 3232135, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5407932, 3395679, 3507332, 2467205, 2242506]⟩,
⟨49416,102587327713,12296038749,0,61995776,0,61995776,[109188115, 109188115, 109188115, 109188115, 109188115, 100586638, 100586638, 101450242, 108644954, 108644954, 111107730, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 70855765, 115463911, 112196064, 155598235, 169722927],[3611916, 3611916, 3611916, 3611916, 3611916, 3936119, 3936119, 3899613, 3630802, 3630802, 3545173, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5667060, 3395679, 3507332, 2477719, 2242506]⟩,
⟨48940,102587327713,12863682573,0,61995776,0,61995776,[88582841, 88582841, 88582841, 88582841, 88582841, 96340857, 96340857, 88920008, 96340857, 96340857, 102965340, 94272982, 171675901, 171675901, 171675901, 171675901, 94272982, 94272982, 94272982, 94272982, 68256521, 115463911, 112196064, 155094088, 169722927],[4493902, 4493902, 4493902, 4493902, 4493902, 4115597, 4115597, 4476873, 4115597, 4115597, 3835567, 4206511, 2215563, 2215563, 2215563, 2215563, 4206511, 4206511, 4206511, 4206511, 5891859, 3395679, 3507332, 2486115, 2242506]⟩,
⟨54848,102596801955,15159719431,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 101072077, 101072078, 97756353, 105914643, 105914643, 108707369, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 70089513, 115463910, 112196064, 155449613, 169722927],[3829294, 3829294, 3829294, 3829294, 3829294, 3915599, 3915599, 4055761, 3725732, 3725732, 3628631, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5728057, 3395679, 3507332, 2480194, 2242506]⟩,
⟨50132,102587327713,12463458814,0,61995776,0,61995776,[88582841, 88582841, 88582841, 88582841, 88582841, 96340857, 96340857, 88920008, 96340857, 96340857, 102965340, 94272982, 171675901, 171675901, 171675901, 171675901, 94272982, 94272982, 94272982, 94272982, 68256521, 115463910, 114899976, 155094088, 170340241],[4493902, 4493902, 4493902, 4493902, 4493902, 4115597, 4115597, 4476873, 4115597, 4115597, 3835567, 4206511, 2215563, 2215563, 2215563, 2215563, 4206511, 4206511, 4206511, 4206511, 5891859, 3395679, 3413319, 2486115, 2232226]⟩,
⟨63174,109095320803,23505099093,0,61995776,0,61995776,[116335981, 116335981, 116335981, 116335981, 116335981, 114626236, 114626236, 105796917, 114626236, 114626236, 113932285, 104314095, 189961279, 189961279, 189961279, 189961279, 104314095, 104314095, 104314095, 104314095, 71757431, 121936486, 118485454, 155773121, 170902242],[3371263, 3371263, 3371263, 3371263, 3371263, 3422837, 3422837, 3729826, 3422837, 3422837, 3446965, 3781382, 1994717, 1994717, 1994717, 1994717, 3781382, 3781382, 3781382, 3781382, 5595285, 3214458, 3311081, 2474807, 2224907]⟩]
private theorem success : checkAll pk1_30_30_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_2_0 lg mn ≤ 107454874009906223 := by decide +kernel
theorem cert : Cert pk1_30_30_2_0 ![5000000000000,1490000000000,0,0] 107454874009906223 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_2_0 107454874009906223 ≤ 109888874233029635 := by decide +kernel
end pk1_30_30_2_0_v

namespace pk1_30_30_30_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![55721774001,0,0,519068693],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![135009587827,0,0,41884866],
![0,0,0,0],
![78437439037,22833710510,0,124640990],
![0,0,0,0],
![0,0,0,0],
![570362486472,37482795587,0,449217411],
![0,14098952011,3483740417,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2620163221008,417968599705,63515075588,574230357],
![3490506966796,0,0,1301105131],
![41645122547958,0,0,80715666],
![0,721981575723,38279715911,0],
![16133335159506,185898202923,23127985482,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942322191396,93917703564,26433436000,462904627]
  | some i => match i.val with
    | 1 => ![440467445061,123991851784,18198754439,406520032]
    | 3 => ![415725217395,123991851784,18198754439,431584661]
    | 4 => ![415725217395,123991851784,18198754439,431584661]
    | 5 => ![757043973342,89953906388,18168747502,813199131]
    | 7 => ![983962429142,89852495281,18168747502,813199131]
    | 9 => ![731274925062,90050224329,18192989717,813199131]
    | 10 => ![828644191396,90277190697,20936112991,655689795]
    | 12 => ![689532191396,90034238484,20425246441,676145251]
    | 13 => ![1057877864282,89852495281,18168747502,813199131]
    | 15 => ![856235508422,89852495281,18168747502,813199131]
    | 16 => ![666032268742,90708807689,18168747502,813199131]
    | 17 => ![835221474922,89986217715,18168747502,813199131]
    | 18 => ![683193791396,90082408624,20830640473,661137301]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123991071781,18197678727,135946600,2863339,100334165,3946792,[61257872, 61257872, 61257872, 61257872, 61257872, 67478977, 67478977, 53275960, 75864421, 75864421, 62445033, 75623200, 136839670, 136839670, 136839670, 136839670, 75623200, 75623200, 75623200, 75623200, 60738826, 103358206, 100432974, 148117535, 162860960],[6584609, 6584609, 6584609, 6584609, 6584609, 5962434, 5962434, 7602072, 5279858, 5279858, 6456399, 5296544, 2843728, 2843728, 2843728, 2843728, 5296544, 5296544, 5296544, 5296544, 6644448, 3818959, 3942615, 2602293, 2356776]⟩,
⟨66736,123991071781,18197678727,128310011,3036009,94698049,4185042,[58203236, 58203236, 58203236, 58203236, 58203236, 64833846, 64833846, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 100432974, 148042798, 162860960],[6939071, 6939071, 6939071, 6939071, 6939071, 6211161, 6211161, 7884876, 5478916, 5478916, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,123991071781,18197678727,128310011,3036009,94698049,4185042,[58203236, 58203236, 58203236, 58203236, 58203236, 64833846, 64833846, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 100432974, 148042798, 162860960],[6939071, 6939071, 6939071, 6939071, 6939071, 6211161, 6211161, 7884876, 5478916, 5478916, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨53888,89937441756,17419284519,0,61995776,0,61995776,[93462160, 93462160, 93462160, 93462160, 93462160, 91163937, 91163937, 72859649, 103751393, 103751393, 75170896, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64801225, 103358206, 100432974, 148905473, 162860960],[4247463, 4247463, 4247463, 4247463, 4247463, 4363539, 4363539, 5507545, 3802339, 3802339, 5327831, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6214510, 3818959, 3942615, 2589172, 2356776]⟩,
⟨49888,89812493742,15239754978,0,61995776,0,61995776,[121476764, 121476764, 121476764, 121476764, 121476764, 89292033, 89292034, 89895557, 122759093, 122759093, 86241160, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 68335117, 103358206, 100432974, 149590903, 162860960],[3227329, 3227329, 3227329, 3227329, 3227329, 4458083, 4458083, 4427601, 3191426, 3191426, 4618687, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5884725, 3818959, 3942615, 2577757, 2356776]⟩,
⟨53272,90034037398,18191957015,0,61995776,0,61995776,[90280799, 90280799, 90280799, 90280799, 90280799, 92611081, 92611082, 70925037, 100996525, 100996525, 73913747, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64399913, 103358206, 100432974, 148827635, 162860960],[4408144, 4408144, 4408144, 4408144, 4408144, 4290448, 4290448, 5661546, 3918793, 3918793, 5423635, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6255709, 3818959, 3942615, 2590468, 2356776]⟩,
⟨58946,90168923560,20935066635,0,61995776,0,61995776,[102301664, 102301664, 102301664, 102301664, 102301664, 94631873, 94631874, 78235023, 111405870, 111405870, 78663919, 87744008, 164816448, 164816448, 164816448, 164816448, 87744008, 87744008, 87744008, 87744008, 65916281, 104764125, 103664988, 149121748, 163753953],[3863622, 3863622, 3863622, 3863622, 3863622, 4188384, 4188384, 5115878, 3534807, 3534807, 5086210, 4536269, 2324212, 2324212, 2324212, 2324212, 4536269, 4536269, 4536269, 4536269, 6104273, 3765735, 3805991, 2585570, 2341905]⟩,
⟨51784,89736163545,15863366021,0,61995776,0,61995776,[85127338, 85127338, 85127338, 85127338, 85127338, 88148495, 88148496, 67791176, 96533939, 96533939, 71877303, 86003358, 157509189, 157509189, 157509189, 157509189, 86003358, 86003358, 86003358, 86003358, 63749832, 103936882, 103094351, 148701546, 163406173],[4684930, 4684930, 4684930, 4684930, 4684930, 4515840, 4515840, 5934097, 4107435, 4107435, 5585743, 4632830, 2445897, 2445897, 2445897, 2445897, 4632830, 4632830, 4632830, 4632830, 6322447, 3794498, 3830113, 2592567, 2347697]⟩,
⟨46746,89812493742,13168770468,0,61995776,0,61995776,[130602161, 130602161, 130602161, 130602161, 130602161, 89292034, 89292034, 95444785, 122759093, 122759093, 89847157, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 69486237, 103358206, 100432974, 149814172, 162860960],[2980701, 2980701, 2980701, 2980701, 2980701, 4458083, 4458083, 4153476, 3191426, 3191426, 4430046, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5780243, 3818959, 3942615, 2574039, 2356776]⟩,
⟨49416,89812493742,15047726493,0,61995776,0,61995776,[105708013, 105708013, 105708013, 105708013, 105708013, 89292034, 89292034, 80306451, 114355562, 114355562, 80009973, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66345974, 103358206, 100432974, 149205091, 162860960],[3732917, 3732917, 3732917, 3732917, 3732917, 4458083, 4458083, 4972592, 3432248, 3432248, 4993100, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6065272, 3818959, 3942615, 2584182, 2356776]⟩,
⟨48940,90661880330,15344307010,0,61995776,0,61995776,[82226155, 82226155, 82226155, 82226155, 82226155, 85636245, 85636245, 66026943, 94021689, 94021689, 70730870, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 63383863, 103358206, 100432974, 148630563, 162860960],[4857474, 4857474, 4857474, 4857474, 4857474, 4654664, 4654664, 6094229, 4219203, 4219203, 5677002, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6360018, 3818959, 3942615, 2593749, 2356776]⟩,
⟨54848,89969844467,17972730659,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 91649377, 91649378, 78728841, 112109062, 112109062, 78984811, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 66018718, 103358207, 100432974, 149141616, 162860960],[3829294, 3829294, 3829294, 3829294, 3829294, 4339021, 4339021, 5081719, 3510357, 3510357, 5064013, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6094976, 3818959, 3942615, 2585239, 2356776]⟩,
⟨50132,89736163545,15266405801,0,61995776,0,61995776,[84344815, 84344815, 84344815, 84344815, 84344815, 87470877, 87470877, 67315318, 95856321, 95856321, 71568081, 86671542, 156831571, 156831571, 156831571, 156831571, 86671542, 86671542, 86671542, 86671542, 63651121, 103936882, 103572410, 148682400, 163390327],[4731470, 4731470, 4731470, 4731470, 4731470, 4550064, 4550064, 5977288, 4136080, 4136080, 5610358, 4593091, 2457181, 2457181, 2457181, 2457181, 4593091, 4593091, 4593091, 4593091, 6332581, 3794498, 3809905, 2592886, 2347961]⟩,
⟨63174,93904858148,26432328163,0,61995776,0,61995776,[116335981, 116335981, 116335981, 116335981, 116335981, 115173299, 115173299, 86769405, 123558743, 123558743, 84209726, 101981033, 184533992, 184533992, 184533992, 184533992, 101981033, 101981033, 101981033, 101981033, 67686635, 109965498, 110144883, 149465124, 164038148],[3371263, 3371263, 3371263, 3371263, 3371263, 3403816, 3403816, 4587270, 3169037, 3169037, 4739504, 3877175, 2060266, 2060266, 2060266, 2060266, 3877175, 3877175, 3877175, 3877175, 5943585, 3584887, 3578650, 2579852, 2337173]⟩]
private theorem success : checkAll pk1_30_30_30_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_30_0 lg mn ≤ 101641417806742590 := by decide +kernel
theorem cert : Cert pk1_30_30_30_0 ![5000000000000,1490000000000,0,0] 101641417806742590 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_30_0 101641417806742590 ≤ 104075418029866002 := by decide +kernel
end pk1_30_30_30_0_v

namespace pk1_30_30_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258630296743,0,0,418418387],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![10538504121,16703745132,0,228069628],
![0,0,0,0],
![0,0,0,398336908],
![1116180037232,21296024957,0,0],
![0,60895536121,2805200852,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2334888814001,398676529240,71742455848,1537900348],
![4092688924308,0,0,0],
![42869872125291,0,0,117860038],
![0,699104104160,33780274154,0],
![16790647291951,202605307679,23828097468,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448377216267,104620521987,31048332761,383212862]
  | some i => match i.val with
    | 1 => ![440467429084,113241067876,20625013840,406520032]
    | 3 => ![415725206353,113517825068,20625013840,433740624]
    | 4 => ![415725206353,113517825068,20625013840,433740624]
    | 5 => ![1071753428467,90816357164,20595006878,692054462]
    | 7 => ![1244815374527,90816360164,20595006878,692054462]
    | 9 => ![1001533947167,91050309070,20595006878,692054462]
    | 10 => ![1172988927987,91528248050,20638520079,691466798]
    | 12 => ![985723903096,91598397226,21884912440,647194414]
    | 13 => ![1373277248447,90816357164,20595006878,692054462]
    | 15 => ![1108680191927,90816357164,20595006878,692054462]
    | 16 => ![1001432973867,92183177669,20595006878,692054462]
    | 17 => ![1197915428567,91836754490,20595006878,692054462]
    | 18 => ![1197803103096,93921486120,23846121896,583925134]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,113240287873,20623938128,135946600,2863339,100334165,3946792,[67220893, 67220893, 67220893, 67220893, 67220893, 74737790, 74737790, 53275960, 75864421, 75864421, 89072877, 81553325, 158106798, 158106798, 158106798, 158106798, 81553325, 81553325, 81553325, 81553325, 64796372, 115463911, 112196064, 154422962, 169722927],[5985859, 5985859, 5985859, 5985859, 5985859, 5358039, 5358039, 7602072, 5279858, 5279858, 4469152, 4897490, 2435945, 2435945, 2435945, 2435945, 4897490, 4897490, 4897490, 4897490, 6215008, 3395679, 3507332, 2497291, 2242506]⟩,
⟨66736,113240287873,20623938128,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 72092659, 72092659, 51418411, 73219290, 73219290, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463910, 112196064, 154348225, 169722927],[6210345, 6210345, 6210345, 6210345, 6210345, 5568600, 5568600, 7884876, 5478916, 5478916, 4530117, 4963218, 2435945, 2435945, 2435945, 2435945, 4963218, 4963218, 4963218, 4963218, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨66736,113240287873,20623938128,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 72092659, 72092659, 51418411, 73219290, 73219290, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463910, 112196064, 154348225, 169722927],[6210345, 6210345, 6210345, 6210345, 6210345, 5568600, 5568600, 7884876, 5478916, 5478916, 4530117, 4963218, 2435945, 2435945, 2435945, 2435945, 4963218, 4963218, 4963218, 4963218, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨53888,90718752715,17245962911,0,61995776,0,61995776,[103053160, 103053160, 103053160, 103053160, 103053160, 98492310, 98492310, 81253106, 115703589, 115703589, 107252972, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 70599892, 115463910, 112196064, 155548606, 169722927],[3831854, 3831854, 3831854, 3831854, 3831854, 4024651, 4024651, 4915345, 3388969, 3388969, 3679200, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5687429, 3395679, 3507332, 2478546, 2242506]⟩,
⟨49888,90718752715,15043415659,0,61995776,0,61995776,[106603833, 106603833, 106603833, 106603833, 106603833, 98492310, 98492310, 94245758, 134204992, 134204992, 115695850, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 73295060, 115463911, 112196064, 156071357, 169722927],[3701770, 3701770, 3701770, 3701770, 3701770, 4024651, 4024651, 4207886, 2901584, 2901584, 3389185, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5472885, 3395679, 3507332, 2469841, 2242506]⟩,
⟨53272,90718752715,18047610188,0,61995776,0,61995776,[96301306, 96301306, 96301306, 96301306, 96301306, 98492310, 98492310, 75981388, 108196717, 108196717, 103827307, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 69506338, 115463910, 112196064, 155336501, 169722927],[4117269, 4117269, 4117269, 4117269, 4117269, 4024651, 4024651, 5271767, 3646386, 3646386, 3799130, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5778418, 3395679, 3507332, 2482078, 2242506]⟩,
⟨58946,91513619847,20637473723,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 103994052, 103994052, 88853386, 126526309, 126526309, 112191782, 84232741, 158220958, 158220958, 158220958, 158220958, 84232741, 84232741, 84232741, 84232741, 72176477, 115484415, 112215988, 155854398, 169741700],[3486773, 3486773, 3486773, 3486773, 3486773, 3792510, 3792510, 4480238, 3085950, 3085950, 3507481, 4738135, 2434044, 2434044, 2434044, 2434044, 4738135, 4738135, 4738135, 4738135, 5561928, 3395105, 3506639, 2473454, 2242193]⟩,
⟨51784,91501391156,15469506137,0,61995776,0,61995776,[94781093, 94781093, 94781093, 94781093, 94781093, 103936882, 103936882, 74794435, 106506508, 106506508, 103056001, 88813108, 166824621, 166824621, 166824621, 166824621, 88813108, 88813108, 88813108, 88813108, 69260119, 116242290, 113717571, 155288745, 170501348],[4181532, 4181532, 4181532, 4181532, 4181532, 3794498, 3794498, 5353872, 3705154, 3705154, 3831734, 4482272, 2290770, 2290770, 2290770, 2290770, 4482272, 4482272, 4482272, 4482272, 5800767, 3373886, 3454431, 2482873, 2229749]⟩,
⟨46746,90718752715,12973389881,0,61995776,0,61995776,[106603833, 106603833, 106603833, 106603833, 106603833, 98492310, 98492310, 103890031, 139152738, 139152738, 121962887, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 75295647, 115463910, 112196064, 156459389, 169722927],[3701770, 3701770, 3701770, 3701770, 3701770, 4024651, 4024651, 3796478, 2792934, 2792934, 3213718, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5319202, 3395679, 3507332, 2463379, 2242506]⟩,
⟨49416,90718752715,14852519126,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 98492310, 98492310, 84025403, 119651311, 119651311, 109054464, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 71174971, 115463910, 112196064, 155660147, 169722927],[3701770, 3701770, 3701770, 3701770, 3701770, 4024651, 4024651, 4750466, 3278439, 3278439, 3616563, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5641651, 3395679, 3507332, 2476688, 2242506]⟩,
⟨48940,92169267260,15030753921,0,61995776,0,61995776,[96291570, 96291570, 96291570, 96291570, 96291570, 107059260, 107059260, 75973786, 108185891, 108185891, 103822367, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 69504761, 115463910, 112196064, 155336196, 169722927],[4117681, 4117681, 4117681, 4117681, 4117681, 3685935, 3685935, 5272293, 3646763, 3646763, 3799338, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5778561, 3395679, 3507332, 2482083, 2242506]⟩,
⟨54848,91822474499,17560005021,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 105437974, 105437974, 90724727, 129191079, 129191079, 113407815, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 72564664, 115463910, 112196064, 155929691, 169722927],[3403513, 3403513, 3403513, 3403513, 3403513, 3742306, 3742306, 4385722, 3011687, 3011687, 3465200, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5531027, 3395679, 3507332, 2472200, 2242506]⟩,
⟨50132,93826351031,14374301511,0,61995776,0,61995776,[115173299, 115173299, 115173299, 115173299, 115173299, 114806271, 114806271, 90716277, 129179048, 129179048, 113402325, 95867818, 180076036, 180076036, 180076036, 180076036, 95867818, 95867818, 95867818, 95867818, 72562912, 118554597, 116030318, 155929351, 171031546],[3403816, 3403816, 3403816, 3403816, 3403816, 3416577, 3416577, 4386149, 3011952, 3011952, 3465391, 4135594, 2114108, 2114108, 2114108, 2114108, 4135594, 4135594, 4135594, 4135594, 5531166, 3309145, 3379821, 2472205, 2223345]⟩,
⟨72374,104610772411,31047174324,0,61995776,0,61995776,[139266981, 139266981, 139266981, 139266981, 139266981, 149274338, 149274338, 109528162, 155966978, 155966978, 125626654, 115021224, 228513154, 228513154, 228513154, 202924354, 115021224, 115021224, 115021224, 115021224, 76465209, 126324936, 124483966, 156686236, 171657981],[2790425, 2790425, 2790425, 2790425, 2790425, 2583029, 2583029, 3600093, 2471579, 2471579, 3111139, 3409104, 1627433, 1627433, 1627433, 1838152, 3409104, 3409104, 3409104, 3409104, 5238300, 3091588, 3143132, 2459601, 2215779]⟩]
private theorem success : checkAll pk1_30_30_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_4_0 lg mn ≤ 114113136317773947 := by decide +kernel
theorem cert : Cert pk1_30_30_4_0 ![5000000000000,1490000000000,0,0] 114113136317773947 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_4_0 114113136317773947 ≤ 116654976410959459 := by decide +kernel
end pk1_30_30_4_0_v

namespace pk1_30_30_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258630296743,0,0,418418387],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,39953221],
![228687835844,0,0,0],
![0,0,0,0],
![0,0,0,2896742],
![0,0,0,0],
![0,0,0,0],
![399529043004,39418120630,6416251542,554055910],
![0,21702688450,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2572847332752,418294952161,63678305990,1959261335],
![3490506966796,0,0,0],
![43732597226555,0,0,0],
![0,907879778645,64612158312,0],
![16790647291951,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448377216269,114636741320,29135073080,382306189]
  | some i => match i.val with
    | 1 => ![440467429086,124543194252,18074326317,406520032]
    | 3 => ![415725206355,124543194252,18074326317,432399505]
    | 4 => ![415725206355,124543194252,18074326317,432399505]
    | 5 => ![1071753428469,102813582227,18044319356,661570944]
    | 7 => ![1233910589189,102813582227,18044319356,661570944]
    | 9 => ![1068516323789,102937925747,18044319356,661570944]
    | 10 => ![1172988927989,103223781437,18070936825,661570944]
    | 12 => ![998335503098,102813582227,18773274356,660777405]
    | 13 => ![1376326973169,102813582227,18044319356,661570944]
    | 15 => ![1108680191929,102813582227,18044319356,661570944]
    | 16 => ![1122453281109,104394197865,18044319356,661570944]
    | 17 => ![1197915428569,102891165007,18044319356,661570944]
    | 18 => ![1133514703098,103734448575,20754435320,567330160]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124542414249,18073250605,135946600,2863339,100334165,3946792,[67220893, 67220893, 67220893, 67220893, 67220893, 75466498, 75466498, 69653538, 75466498, 75466498, 64753350, 78418656, 107964386, 107964386, 107964386, 107964386, 78418656, 78418656, 78418656, 78418656, 60738826, 103705392, 103936882, 154422962, 169722927],[5985859, 5985859, 5985859, 5985859, 5985859, 5307384, 5307384, 5765058, 5307384, 5307384, 6219425, 5103176, 3654464, 3654464, 3654464, 3654464, 5103176, 5103176, 5103176, 5103176, 6644448, 3804283, 3794498, 2497291, 2242506]⟩,
⟨66736,124542414249,18073250605,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358206, 103936882, 154348225, 169722927],[6210345, 6210345, 6210345, 6210345, 6210345, 5460238, 5460238, 5933660, 5460238, 5460238, 6343344, 5204292, 3724440, 3724440, 3724440, 3724440, 5204292, 5204292, 5204292, 5204292, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨66736,124542414249,18073250605,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358206, 103936882, 154348225, 169722927],[6210345, 6210345, 6210345, 6210345, 6210345, 5460238, 5460238, 5933660, 5460238, 5460238, 6343344, 5204292, 3724440, 3724440, 3724440, 3724440, 5204292, 5204292, 5204292, 5204292, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨53888,102704460117,14587121316,0,61995776,0,61995776,[103053160, 103053160, 103053160, 103053160, 103053160, 104400062, 104400062, 97630684, 104400062, 104400062, 82933445, 87986220, 138276375, 138276375, 138276375, 138276375, 87986220, 87986220, 87986220, 87986220, 66542346, 103936882, 103936882, 155548606, 169722927],[3831854, 3831854, 3831854, 3831854, 3831854, 3778393, 3778393, 4061074, 3778393, 3778393, 4815409, 4524036, 2812179, 2812179, 2812179, 2812179, 4524036, 4524036, 4524036, 4524036, 6047448, 3794498, 3794498, 2478546, 2242506]⟩,
⟨49888,102704460117,12446734469,0,61995776,0,61995776,[118645210, 118645210, 118645210, 118645210, 118645210, 104400062, 104400062, 109804656, 104400062, 104400062, 90844330, 87986220, 151466330, 151466330, 151466330, 151466330, 87986220, 87986220, 87986220, 87986220, 69067689, 103936882, 103936882, 156038418, 169722927],[3306608, 3306608, 3306608, 3306608, 3306608, 3778393, 3778393, 3590480, 3778393, 3778393, 4379681, 4524036, 2546527, 2546527, 2546527, 2546527, 4524036, 4524036, 4524036, 4524036, 5818233, 3794498, 3794498, 2470389, 2242506]⟩,
⟨53272,102829040700,15494605172,0,61995776,0,61995776,[102741905, 102741905, 102741905, 102741905, 102741905, 105515182, 105515183, 97387662, 105515183, 105515183, 82775524, 87986220, 138013071, 138013071, 138013071, 138013071, 87986220, 87986220, 87986220, 87986220, 66491934, 104175024, 103936882, 155538828, 169722927],[3845012, 3845012, 3845012, 3845012, 3845012, 3739621, 3739621, 4071347, 3739621, 3739621, 4824801, 4524036, 2817961, 2817961, 2817961, 2817961, 4524036, 4524036, 4524036, 4524036, 6052024, 3786218, 3794498, 2478709, 2242506]⟩,
⟨58946,103115440751,18069890469,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 108078747, 108078748, 105230963, 108078748, 108078748, 87872255, 87986220, 146510938, 146510938, 146510938, 146510938, 87986220, 87986220, 87986220, 87986220, 68118931, 104722492, 103936882, 155854398, 169722927],[3486773, 3486773, 3486773, 3486773, 3486773, 3650488, 3650488, 3749503, 3650488, 3650488, 4529792, 4524036, 2631352, 2631352, 2631352, 2631352, 4524036, 4524036, 4524036, 4524036, 5904348, 3767183, 3794498, 2473454, 2242506]⟩,
⟨51784,102704460117,12969862798,0,61995776,0,61995776,[95993731, 95993731, 95993731, 95993731, 95993731, 99806624, 99806624, 92118817, 99806624, 99806624, 79351726, 87986220, 132304513, 132304513, 132304513, 132304513, 87986220, 87986220, 87986220, 87986220, 65398976, 103936882, 104796499, 155326839, 170532877],[4130271, 4130271, 4130271, 4130271, 4130271, 3969092, 3969092, 4315311, 3969092, 3969092, 5038633, 4524036, 2943318, 2943318, 2943318, 2943318, 4524036, 4524036, 4524036, 4524036, 6153145, 3794498, 3764609, 2482239, 2229368]⟩,
⟨46746,102704460117,10389388376,0,61995776,0,61995776,[131707428, 131707428, 131707428, 131707428, 131707428, 104400063, 104400063, 120496567, 104400063, 104400063, 97792142, 87986220, 163050538, 163050538, 163050538, 163050538, 87986220, 87986220, 87986220, 87986220, 71285596, 103936882, 103936882, 156468601, 169722927],[2956430, 2956430, 2956430, 2956430, 2956430, 3778393, 3778393, 3254773, 3778393, 3778393, 4054248, 4524036, 2353619, 2353619, 2353619, 2353619, 4524036, 4524036, 4524036, 4524036, 5632845, 3794498, 3794498, 2463226, 2242506]⟩,
⟨49416,102704460117,12270808535,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 104400062, 104400062, 100402980, 104400062, 104400062, 84734937, 87986220, 141280034, 141280034, 141280034, 141280034, 87986220, 87986220, 87986220, 87986220, 67117425, 103936882, 103936882, 155660147, 169722927],[3701770, 3701770, 3701770, 3701770, 3701770, 3778393, 3778393, 3943883, 3778393, 3778393, 4708268, 4524036, 2746220, 2746220, 2746220, 2746220, 4524036, 4524036, 4524036, 4524036, 5995250, 3794498, 3794498, 2476688, 2242506]⟩,
⟨48940,104288140821,12509894709,0,61995776,0,61995776,[107928138, 107928138, 107928138, 107928138, 107928138, 109902430, 109902430, 101436972, 109902430, 109902430, 85406846, 87986220, 142400318, 142400318, 142400318, 142400318, 87986220, 87986220, 87986220, 87986220, 67331914, 106964169, 103936882, 155701750, 169722927],[3655725, 3655725, 3655725, 3655725, 3655725, 3587080, 3587080, 3900174, 3587080, 3587080, 4668307, 4524036, 2721619, 2721619, 2721619, 2721619, 4524036, 4524036, 4524036, 4524036, 5975782, 3689241, 3794498, 2475996, 2242506]⟩,
⟨54848,102782237963,15118408326,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 105096251, 105096252, 107102304, 105096252, 105096252, 89088288, 87986220, 148538452, 148538452, 148538452, 148538452, 87986220, 87986220, 87986220, 87986220, 68507118, 104085558, 103936882, 155929691, 169722927],[3403513, 3403513, 3403513, 3403513, 3403513, 3754187, 3754187, 3684438, 3754187, 3754187, 4468374, 4524036, 2595283, 2595283, 2595283, 2595283, 4524036, 4524036, 4524036, 4524036, 5869114, 3789328, 3794498, 2472200, 2242506]⟩,
⟨50132,103627103524,12236674965,0,61995776,0,61995776,[108991740, 108991740, 108991740, 108991740, 108991740, 110802175, 110802175, 102267413, 110802175, 110802175, 85946482, 94698049, 143300063, 143300063, 143300063, 143300063, 94698049, 94698049, 94698049, 94698049, 67504179, 105700562, 107133165, 155735162, 170870825],[3618744, 3618744, 3618744, 3618744, 3618744, 3555797, 3555797, 3865069, 3555797, 3555797, 4636213, 4185042, 2701861, 2701861, 2701861, 2701861, 4185042, 4185042, 4185042, 4185042, 5960146, 3733176, 3683365, 2475439, 2225286]⟩,
⟨72374,114614925844,29133914643,0,61995776,0,61995776,[139266981, 139266981, 139266981, 139266981, 139266981, 136413246, 136413246, 125905739, 136413246, 136413246, 101307127, 122686606, 168911134, 168911134, 168911134, 168911134, 122686606, 122686606, 122686606, 122686606, 72407663, 114219232, 116976467, 156686236, 171657981],[2790425, 2790425, 2790425, 2790425, 2790425, 2853092, 2853092, 3103325, 2853092, 2853092, 3905663, 3193456, 2256025, 2256025, 2256025, 2256025, 3193456, 3193456, 3193456, 3193456, 5543524, 3436988, 3353330, 2459601, 2215779]⟩]
private theorem success : checkAll pk1_30_30_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_8_0 lg mn ≤ 113230316805153106 := by decide +kernel
theorem cert : Cert pk1_30_30_8_0 ![5000000000000,1490000000000,0,0] 113230316805153106 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_8_0 113230316805153106 ≤ 115772156898338618 := by decide +kernel
end pk1_30_30_8_0_v

namespace pk2_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1184559481225,0,0,246247515],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1724815024896,25868521754,10843630416,0],
![0,76081023610,0,519162754],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1166621130336,206171277133,90408794008,1268963300],
![9768778871604,265043262622,0,0],
![0,0,0,73191022],
![40821032811375,558265056968,18653759347,0],
![18052455836401,233144323764,27449014301,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2741456971589,127771158751,22525946570,389265232]
  | some i => match i.val with
    | 1 => ![440467644163,128358599433,17282353443,406619652]
    | 3 => ![440467644163,128358599433,17282353443,406619652]
    | 4 => ![440467644163,128358599433,17282353443,406619652]
    | 5 => ![2523622802189,125534407441,20890199752,436986990]
    | 7 => ![2563325925388,125850634381,21062221426,431006098]
    | 9 => ![2300708725388,125534410441,22673023482,451725399]
    | 10 => ![2761396725388,128035622731,22689787802,384677954]
    | 12 => ![2738847556669,130743315661,26593743106,375431399]
    | 13 => ![2950070325388,125534407441,20890199752,436986990]
    | 15 => ![2681043525388,126969874441,22029544330,403163564]
    | 16 => ![3070262452989,136506161671,28655861274,330083755]
    | 17 => ![2891424725388,129761347831,23758192330,355308740]
    | 18 => ![3531713925388,140368458301,33243619310,284289447]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128051655358,17281277731,135946600,2863339,100334165,3946792,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 143815982, 139745719, 166454040, 182896826],[4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2690532, 2779913, 2296942, 2080039]⟩,
⟨66736,128051655358,17281277731,135946601,2863339,100334165,3946792,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 143815982, 139745719, 166454040, 182896826],[4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2690532, 2779913, 2296942, 2080039]⟩,
⟨66736,128051655358,17281277731,135946601,2863339,100334165,3946792,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 143815982, 139745719, 166454040, 182896826],[4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2690532, 2779913, 2296942, 2080039]⟩,
⟨53888,125426534153,9546584819,0,61995776,0,61995776,[140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 170456466, 114150348, 170456466, 170456466, 170456466, 214417546, 114150348, 114150348, 114150348, 114150348, 84330942, 143815982, 143815982, 169168339, 185143315],[2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2230291, 3439383, 2230291, 2230291, 2230291, 1743508, 3439383, 3439383, 3439383, 3439383, 4732295, 2690532, 2690532, 2251741, 2052907]⟩,
⟨49888,125743118578,7455452015,0,61995776,0,61995776,[142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 209197981, 114769131, 170456466, 215579854, 215579854, 215579854, 114769131, 114769131, 114769131, 114769131, 84949252, 144202230, 144202230, 169288266, 185242573],[2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 1786490, 3417869, 2230291, 1733936, 1733936, 1733936, 3417869, 3417869, 3417869, 3417869, 4695522, 2682050, 2682050, 2249744, 2051708]⟩,
⟨53272,125426534153,10730761884,0,61995776,0,61995776,[127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 196386144, 120563383, 170456466, 223491182, 170456466, 223491182, 120563383, 120563383, 120563383, 120563383, 80859408, 143815982, 143815983, 168495004, 184586030],[3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 1917119, 3252902, 2230291, 1668788, 2230291, 1668788, 3252902, 3252902, 3252902, 3252902, 4938760, 2690532, 2690532, 2262954, 2059638]⟩,
⟨58946,127930526978,12578097380,0,61995776,0,61995776,[153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 218860928, 120623446, 170456466, 170456466, 170456466, 226576472, 120623446, 120623446, 120623446, 120623446, 88033895, 146870971, 146158151, 169886559, 185737750],[2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 1706917, 3251221, 2230291, 2230291, 2230291, 1643381, 3251221, 3251221, 3251221, 3251221, 4521628, 2623445, 2639099, 2239781, 2045727]⟩,
⟨51784,130639529052,6736953829,0,61995776,0,61995776,[152056801, 152056801, 152056801, 152056801, 152056801, 152056801, 152056801, 152056801, 152056801, 152056801, 217760861, 134666691, 170456466, 247816019, 247816019, 202924354, 134666691, 134666691, 134666691, 134666691, 87682727, 148911824, 148911824, 169818447, 185681377],[2536694, 2536694, 2536694, 2536694, 2536694, 2536694, 2536694, 2536694, 2536694, 2536694, 1715976, 2891446, 2230291, 1468477, 1468477, 1838152, 2891446, 2891446, 2891446, 2891446, 4539364, 2589066, 2589066, 2240915, 2046408]⟩,
⟨46746,125426534153,5490731040,0,61995776,0,61995776,[140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 214417546, 114150348, 170456466, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 90972185, 143815982, 143815982, 170456466, 186209434],[2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 1743508, 3439383, 2230291, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 4373224, 2690532, 2690532, 2230291, 2040031]⟩,
⟨49416,126863547761,7066962792,0,61995776,0,61995776,[148847592, 148847592, 148847592, 148847592, 148847593, 148847593, 148847593, 148847592, 148847592, 148847592, 214940866, 118248468, 222115366, 222115366, 222115366, 222115366, 118248468, 118248468, 118248468, 118248468, 86782518, 145569206, 145379562, 169643844, 185536867],[2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 1739198, 3317716, 1680118, 1680118, 1680118, 1680118, 3317716, 3317716, 3317716, 3317716, 4586490, 2652032, 2656196, 2243823, 2048154]⟩,
⟨48940,136405219930,5829188425,0,61995776,0,61995776,[170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 233929013, 142084140, 170456466, 266215684, 266215684, 266215684, 142084140, 142084140, 142084140, 142084140, 92843986, 153193615, 153193615, 170819519, 186509914],[2230291, 2230291, 2230291, 2230291, 2230291, 2230291, 2230291, 2230291, 2230291, 2230291, 1582834, 2728562, 2230291, 1365317, 1365317, 1365317, 2728562, 2728562, 2728562, 2728562, 4278685, 2517763, 2517763, 2225906, 2036401]⟩,
⟨54848,129657109942,9131271939,0,61995776,0,61995776,[160527648, 160527648, 160527649, 160527648, 160527648, 160527649, 160527649, 160527649, 160527649, 160527649, 225204363, 124466628, 170456466, 233795422, 233795422, 233795422, 124466628, 124466628, 124466628, 124466628, 90058870, 148182248, 147418062, 170279321, 186062820],[2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 1654680, 3143618, 2230291, 1583934, 1583934, 1583934, 3143618, 3143618, 3143618, 3143618, 4419353, 2601215, 2613941, 2233241, 2041801]⟩,
⟨50016,140269481307,4244687028,0,61995776,0,61995776,[196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 250671240, 158587109, 291834794, 291834794, 291834794, 170456466, 158587109, 158587109, 158587109, 158587109, 100030360, 156063341, 156063341, 172213379, 187663543],[1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1444965, 2427947, 1234047, 1234047, 1234047, 2230291, 2427947, 2427947, 2427947, 2427947, 3959634, 2469974, 2469974, 2209071, 2022468]⟩,
⟨65075,127665752845,21991140892,0,61995776,0,61995776,[152201661, 152201661, 152201661, 152201661, 152201661, 152201662, 152201661, 152201662, 152201662, 152201662, 170456466, 120034088, 225469435, 170456466, 170456466, 225469435, 120034088, 120034088, 120034088, 120034088, 87723362, 146547934, 145964942, 169826329, 185687900],[2534281, 2534281, 2534281, 2534281, 2534281, 2534281, 2534281, 2534281, 2534281, 2534281, 2230291, 3267722, 1652497, 2230291, 2230291, 1652497, 3267722, 3267722, 3267722, 3267722, 4537312, 2630539, 2643341, 2240784, 2046329]⟩]
private theorem success : checkAll pk2_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_0_0_0_0 lg mn ≤ 133316959570750177 := by decide +kernel
theorem cert : Cert pk2_0_0_0_0 ![5000000000000,1490000000000,0,0] 133316959570750177 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_0_0_0_0 133316959570750177 ≤ 135846821569316778 := by decide +kernel
end pk2_0_0_0_0_v

namespace pk2_12_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754153824421,0,0,325053333],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1270118630860,21060117497,3549457980,610413590],
![0,70918934509,5394339289,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1837642941656,243339679880,81518517088,370825652],
![8992943482884,241197514820,0,985153243],
![0,0,0,140311248],
![41810948439615,566336865156,30009266584,0],
![18052455836401,233240996713,24305431736,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2076746910385,133946494200,20811843696,415570032]
  | some i => match i.val with
    | 1 => ![440467644163,116934629658,19860538839,406651362]
    | 3 => ![440467644163,116934629658,19860538839,406651362]
    | 4 => ![440467644163,116934629658,19860538839,406651362]
    | 5 => ![1873480705225,114022534364,19830531623,456117151]
    | 7 => ![1889593395425,114022534364,19830531623,451602855]
    | 9 => ![1726134268584,114022534364,21739287837,497796254]
    | 10 => ![2050184311285,116196620658,20516102123,424811864]
    | 12 => ![1986492671065,115371906344,23134698973,429083471]
    | 13 => ![2457624157065,114064449012,19830531623,449552752]
    | 15 => ![1967954966365,115005595246,19830531623,449552752]
    | 16 => ![2243559468584,119370211407,23074480621,376324727]
    | 17 => ![2124119610025,117267490306,21255952523,399694707]
    | 18 => ![2448001567105,123416309324,28570178845,342256755]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 133850054, 130061845, 166454040, 182896826],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 2909379, 2992566, 2296942, 2080039]⟩,
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 133850054, 130061845, 166454040, 182896826],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 2909379, 2992566, 2296942, 2080039]⟩,
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 133850054, 130061845, 166454040, 182896826],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 2909379, 2992566, 2296942, 2080039]⟩,
⟨53888,113905891428,12102259096,0,61995776,0,61995776,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 153361249, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77574937, 133850054, 130061845, 168504603, 182896826],[3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 2514971, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5161538, 2909379, 2992566, 2262794, 2080039]⟩,
⟨49888,113974958739,10005001930,0,61995776,0,61995776,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 154147314, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77825867, 133850054, 130061845, 168553273, 182896826],[3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 2501881, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5144180, 2909379, 2992566, 2261984, 2080039]⟩,
⟨53272,113905891428,13159462069,0,61995776,0,61995776,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 146172903, 105235633, 202586354, 202586354, 202586354, 202586354, 105235633, 105235633, 105235633, 105235633, 75280246, 133850054, 132313092, 168059528, 184225608],[3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 2638775, 3749341, 1842234, 1842234, 1842234, 1842234, 3749341, 3749341, 3749341, 3749341, 5320267, 2909379, 2943129, 2270206, 2063991]⟩,
⟨58946,116179877941,15178617587,0,61995776,0,61995776,[138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619601, 138619601, 138619601, 138619601, 161981780, 105969418, 170456466, 199050663, 199050663, 199050663, 105969418, 105969418, 105969418, 105969418, 80326816, 134682058, 130870301, 169038354, 183658571],[2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2371417, 3723828, 2230291, 1884938, 1884938, 1884938, 3723828, 3723828, 3723828, 3723828, 4971183, 2891108, 2974812, 2253906, 2070839]⟩,
⟨51784,115256802047,10169167916,0,61995776,0,61995776,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 158874566, 115389913, 216745918, 216745918, 216745918, 216745918, 115389913, 115389913, 115389913, 115389913, 79334919, 135498228, 133958624, 168845967, 184876504],[2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2423160, 3397751, 1724334, 1724334, 1724334, 1724334, 3397751, 3397751, 3397751, 3397751, 5039795, 2873185, 2906994, 2257110, 2056129]⟩,
⟨46746,114044285285,7944632776,0,61995776,0,61995776,[128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 157970190, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 86672045, 133850054, 130061845, 170269067, 182896826],[3035846, 3035846, 3035846, 3035846, 3035846, 3035846, 3035846, 3035846, 3035846, 3035846, 2438220, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 4593061, 2909379, 2992566, 2233411, 2080039]⟩,
⟨49416,114988134672,9624916087,0,61995776,0,61995776,[133059792, 133059792, 133059792, 133059792, 133059793, 133059792, 133059793, 133059793, 133059792, 133059793, 157970190, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 79046221, 133850054, 130061845, 168789972, 182896826],[2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2438220, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5059765, 2909379, 2992566, 2258042, 2080039]⟩,
⟨48940,119355037472,9375814216,0,61995776,0,61995776,[151694312, 151694312, 151694312, 151694312, 151694312, 151694312, 151694312, 151694312, 151694312, 151694312, 170456466, 115173299, 216339034, 216339034, 216339034, 216339034, 115173299, 115173299, 115173299, 115173299, 83338324, 137787251, 133887611, 169622463, 185519171],[2542730, 2542730, 2542730, 2542730, 2542730, 2542730, 2542730, 2542730, 2542730, 2542730, 2230291, 3403816, 1727685, 1727685, 1727685, 1727685, 3403816, 3403816, 3403816, 3403816, 4791329, 2822920, 2908554, 2244179, 2048367]⟩,
⟨54848,117251410459,11894991701,0,61995776,0,61995776,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 143618593, 165588722, 108630752, 204049655, 204049655, 204049655, 204049655, 108630752, 108630752, 108630752, 108630752, 81478237, 135579935, 131742767, 169261683, 184480627],[2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2311351, 3631295, 1828885, 1828885, 1828885, 1828885, 3631295, 3631295, 3631295, 3631295, 4901956, 2871391, 2955654, 2250187, 2060911]⟩,
⟨50132,123402504521,7923493690,0,61995776,0,61995776,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 170456466, 134941997, 251394156, 251394156, 250671240, 251394156, 134941997, 134941997, 134941997, 134941997, 86522185, 144456787, 140368388, 170240001, 186030276],[2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2230291, 2885400, 1441261, 1441261, 1444965, 1441261, 2885400, 2885400, 2885400, 2885400, 4601973, 2676460, 2766239, 2233895, 2042194]⟩,
⟨65075,133945714197,20810717487,0,61995776,0,61995776,[140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 163277644, 106925554, 200846648, 200846648, 170456466, 200846648, 106925554, 106925554, 106925554, 106925554, 80740486, 135004638, 131183752, 169118589, 183953911],[2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2349837, 3690584, 1863246, 1863246, 2230291, 1863246, 3690584, 3690584, 3690584, 3690584, 4945832, 2884024, 2967929, 2252570, 2067272]⟩]
private theorem success : checkAll pk2_12_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_12_0_0_0 lg mn ≤ 123445478032676855 := by decide +kernel
theorem cert : Cert pk2_12_0_0_0 ![5000000000000,1490000000000,0,0] 123445478032676855 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_12_0_0_0 123445478032676855 ≤ 125975340031243456 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487318132587,0,0,378820374],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,68121618],
![0,284070029,0,0],
![0,0,0,0],
![0,0,0,0],
![960615374436,81111877189,6890990565,582549681],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2272304145073,498232738739,77698647788,1384748734],
![8389567403028,0,0,0],
![0,0,0,156956796],
![42580744814655,570257233015,35608285761,0],
![18052455836401,233853853232,25092320270,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1614021226407,126622252108,22188557071,439812235]
  | some i => match i.val with
    | 1 => ![440467374901,118902601312,19347307131,406673145]
    | 3 => ![415725093820,118902601312,19347307131,431240375]
    | 4 => ![415725093820,118902601312,19347307131,431240375]
    | 5 => ![1429347366568,106384334773,19317299916,519364811]
    | 7 => ![1460425624068,106384334773,19317299916,519364811]
    | 9 => ![1329850925228,106661943408,19317299916,539799755]
    | 10 => ![1564293050588,106384334773,19317299916,519364811]
    | 12 => ![1392856826407,106740602323,21954881217,513427783]
    | 13 => ![1849896526228,106384334773,19317299916,519364811]
    | 15 => ![1485476934268,106384334773,19317299916,519364811]
    | 16 => ![1663228345228,108742906057,20022990816,499606411]
    | 17 => ![1604608213148,107020857409,19317299916,519364811]
    | 18 => ![1736394826407,110004933193,24992015265,406574003]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,118901821309,19346231419,135946600,2863339,100334165,3946792,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 92126086, 84348781, 153603424, 153603424, 153603424, 153603424, 84348781, 84348781, 84348781, 84348781, 64796372, 126100166, 122531294, 166528777, 182896826],[5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5765058, 5307384, 5307384, 4314944, 4731234, 2510938, 2510938, 2510938, 2510938, 4731234, 4731234, 4731234, 4731234, 6215008, 3097881, 3197804, 2295697, 2080039]⟩,
⟨66736,118901821309,19346231419,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 126100166, 122531294, 166454040, 182896826],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 4375909, 4796962, 2544453, 2544453, 2544453, 2544453, 4796962, 4796962, 4796962, 4796962, 6254566, 3097881, 3197804, 2296942, 2080039]⟩,
⟨66736,118901821309,19346231419,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411047, 126100166, 122531294, 166454040, 182896826],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 4375909, 4796962, 2544453, 2544453, 2544453, 2544453, 4796962, 4796962, 4796962, 4796962, 6254566, 3097881, 3197804, 2296942, 2080039]⟩,
⟨53888,106260227800,13798329907,0,61995776,0,61995776,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 103936882, 116263772, 116263772, 116594897, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72607400, 126100166, 122531294, 168043795, 182896826],[3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3794498, 3373284, 3373284, 3364014, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5527625, 3097881, 3197804, 2270468, 2080039]⟩,
⟨49888,106260227800,11676384022,0,61995776,0,61995776,[118791706, 118791706, 118791706, 118791706, 118791706, 118791706, 118791706, 103936882, 118791706, 118791706, 118111065, 94272983, 177080332, 177080332, 177080332, 177080332, 94272983, 94272983, 94272983, 94272983, 73091397, 126100166, 122531294, 168137670, 182896826],[3302506, 3302506, 3302506, 3302506, 3302506, 3302506, 3302506, 3794498, 3302506, 3302506, 3321563, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5489097, 3097881, 3197804, 2268905, 2080039]⟩,
⟨53272,106357917379,14750672421,0,61995776,0,61995776,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 111740941, 94272983, 177080332, 177080332, 177080332, 177080332, 94272983, 94272983, 94272983, 94272983, 71057901, 126100167, 122531294, 167743256, 182896826],[3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3967740, 3647291, 3647291, 3523156, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5650970, 3097881, 3197804, 2275473, 2080039]⟩,
⟨58946,106260227800,17373921911,0,61995776,0,61995776,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 103936882, 127240336, 127240336, 123178265, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 74708968, 126100166, 122531294, 168451412, 182896826],[3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3794498, 3065958, 3065958, 3179690, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5360333, 3097881, 3197804, 2263680, 2080039]⟩,
⟨51784,106618327099,12096595698,0,61995776,0,61995776,[113295596, 113295596, 113295596, 113295596, 113295596, 113295596, 113295596, 104568773, 113295596, 113295596, 114814686, 103761766, 191432522, 191432522, 191432522, 191432522, 103761766, 103761766, 103761766, 103761766, 72039114, 127727579, 125642004, 167933571, 184121360],[3469102, 3469102, 3469102, 3469102, 3469102, 3469102, 3469102, 3772527, 3469102, 3469102, 3416285, 3801900, 1976947, 1976947, 1976947, 1976947, 3801900, 3801900, 3801900, 3801900, 5572862, 3052316, 3110709, 2272304, 2065250]⟩,
⟨46746,106260227800,9622799577,0,61995776,0,61995776,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 103936882, 128697654, 128697654, 137111487, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 79156784, 126100166, 122531294, 169314106, 182896826],[3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3794498, 3025156, 3025156, 2837759, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5052117, 3097881, 3197804, 2249314, 2080039]⟩,
⟨49416,106260227800,11504899375,0,61995776,0,61995776,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 103936882, 120829392, 120829392, 119333200, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 73481531, 126100166, 122531294, 168213340, 182896826],[3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3794498, 3245455, 3245455, 3287345, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5458041, 3097881, 3197804, 2267645, 2080039]⟩,
⟨48940,108726077475,11586754993,0,61995776,0,61995776,[135287768, 135287768, 135287768, 135287768, 135287768, 135287768, 135287768, 124866953, 135287768, 135287768, 128004839, 96811440, 181848515, 181848515, 181848515, 181848515, 96811440, 96811440, 96811440, 96811440, 76249725, 126956588, 123363477, 168750256, 183680927],[2877807, 2877807, 2877807, 2877807, 2877807, 2877807, 2877807, 3132409, 2877807, 2877807, 3044554, 4095705, 2092701, 2092701, 2092701, 2092701, 4095705, 4095705, 4095705, 4095705, 5253206, 3073903, 3174504, 2258704, 2070569]⟩,
⟨54848,107002290169,14178272569,0,61995776,0,61995776,[130519584, 130519585, 130519584, 130519584, 130519585, 130519585, 130519585, 113693081, 130519585, 130519585, 125145046, 94272983, 177080332, 177080332, 177080332, 177080332, 94272983, 94272983, 94272983, 94272983, 75336811, 126100167, 122531294, 168573188, 182896826],[2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 3455282, 2982514, 2982514, 3124623, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5316354, 3097881, 3197804, 2261652, 2080039]⟩,
⟨50132,109887339935,10871264753,0,61995776,0,61995776,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 131574278, 114686711, 215425037, 215425037, 215425037, 215425037, 114686711, 114686711, 114686711, 114686711, 77389175, 132744555, 129223530, 168971262, 184980205],[2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2986020, 2747117, 2747117, 2959353, 3420734, 1735211, 1735211, 1735211, 1735211, 3420734, 3420734, 3420734, 3420734, 5174387, 2933655, 3010975, 2255023, 2054877]⟩,
⟨65075,126621472105,22187430862,0,61995776,0,61995776,[131285217, 131285217, 131285217, 131285217, 131285217, 131285217, 131285217, 121172708, 131285217, 131285217, 125604246, 104493564, 196278450, 196278450, 196278450, 196278450, 104493564, 104493564, 104493564, 104493564, 75483399, 129548372, 125881909, 168601620, 184674271],[2965701, 2965701, 2965701, 2965701, 2965701, 2965701, 2965701, 3235842, 2965701, 2965701, 3111766, 3775142, 1918420, 1918420, 1918420, 1918420, 3775142, 3775142, 3775142, 3775142, 5306215, 3003841, 3103992, 2261179, 2058572]⟩]
private theorem success : checkAll pk2_12_12_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_12_12_0_0 lg mn ≤ 116676237758903832 := by decide +kernel
theorem cert : Cert pk2_12_12_0_0 ![5000000000000,1490000000000,0,0] 116676237758903832 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_12_12_0_0 116676237758903832 ≤ 119206099757470433 := by decide +kernel
end pk2_12_12_0_0_v

namespace pk2_12_12_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![190731361827,0,0,486717486],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,192271513],
![112502033677,19868137274,0,0],
![0,0,0,0],
![0,0,0,0],
![536297891832,39336036321,0,675079203],
![0,13508036366,1506523602,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2620163221008,1325772048153,79437420154,1361119611],
![7447650968460,0,0,0],
![43629213805662,0,0,0],
![0,0,37240039594,0],
![18005194100537,0,25824779185,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1127444780061,95402259794,28059037331,482467953]
  | some i => match i.val with
    | 1 => ![440467389574,115230780851,20175971253,406520032]
    | 3 => ![415725016997,115230780851,20175971253,432535029]
    | 4 => ![415725016997,115230780851,20175971253,432535029]
    | 5 => ![972853664581,91550838783,20145963865,562143793]
    | 7 => ![1171212898421,91550837791,20145963865,562143793]
    | 9 => ![917749058641,91550837791,20145963865,598022363]
    | 10 => ![1064830740141,93632014531,20172581761,562143793]
    | 12 => ![849604378824,93091863394,21517303174,648316611]
    | 13 => ![1231089403201,91550838783,20145963865,562143793]
    | 15 => ![995484926181,92047252403,20145963865,562143793]
    | 16 => ![820727952921,94237546627,20145963865,671392623]
    | 17 => ![1076556554281,93899995019,20145963865,562143793]
    | 18 => ![1044082878881,93157864635,22875171654,522056331]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,115230000848,20174895541,135946600,2863339,100334165,3946792,[67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 55833362, 79506135, 79506135, 62445033, 75623200, 136839670, 136839670, 136839670, 136839670, 75623200, 75623200, 75623200, 75623200, 60738826, 114243557, 119209324, 166063633, 182393695],[5962434, 5962434, 5962434, 5962434, 5962434, 5962434, 5962434, 7243946, 5027952, 5027952, 6456399, 5296544, 2843728, 2843728, 2843728, 2843728, 5296544, 5296544, 5296544, 5296544, 6644448, 3436142, 3290814, 2303443, 2086116]⟩,
⟨66736,115230000848,20174895541,128310011,3036009,94698049,4185042,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 113994462, 119209324, 165988896, 182393695],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3444803, 3290814, 2304688, 2086116]⟩,
⟨66736,115230000848,20174895541,128310011,3036009,94698049,4185042,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 113994462, 119209324, 165988896, 182393695],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3444803, 3290814, 2304688, 2086116]⟩,
⟨53888,91515741889,17069163337,0,61995776,0,61995776,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 116031130, 116031130, 79112747, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 66059558, 117683150, 119209324, 167095636, 182393695],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 4901665, 3379798, 3379798, 5055164, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6091269, 3333544, 3290814, 2286257, 2086116]⟩,
⟨49888,91515741889,14870749438,0,61995776,0,61995776,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 96374955, 136118666, 136118666, 88789750, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 69148688, 119680122, 119209324, 167694800, 182393695],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 4114156, 2859561, 2859561, 4483452, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5810881, 3277632, 3290814, 2276280, 2086116]⟩,
⟨53272,91515741889,17879594584,0,61995776,0,61995776,[98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 76424453, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65201390, 117128387, 119209324, 166929187, 182393695],[4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 5177364, 3578816, 3578816, 5241120, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6173429, 3349077, 3290814, 2289029, 2086116]⟩,
⟨58946,93618997701,20171535405,0,61995776,0,61995776,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 83599867, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 67491953, 118609124, 119209324, 167373462, 182393695],[3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 4503728, 3104493, 3104493, 4775774, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5961256, 3307618, 3290814, 2281631, 2086116]⟩,
⟨51784,93062006962,15121299506,0,61995776,0,61995776,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 73099999, 82819159, 155565717, 155565717, 155565717, 155565717, 82819159, 82819159, 82819159, 82819159, 64140145, 116442344, 120826824, 166723349, 183001565],[4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 5557653, 3840230, 3840230, 5488412, 4822206, 2478261, 2478261, 2478261, 2478261, 4822206, 4822206, 4822206, 4822206, 6282377, 3368285, 3245526, 2292457, 2078774]⟩,
⟨46746,91515741889,12801566796,0,61995776,0,61995776,[104003973, 104003973, 104003973, 104003973, 104003973, 104003973, 104003973, 100870191, 136118666, 136118666, 91710842, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 70081170, 120282926, 119209324, 167875663, 182393695],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3924133, 2859561, 2859561, 4335917, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5728721, 3260755, 3290814, 2273268, 2086116]⟩,
⟨49416,92033255248,14569376463,0,61995776,0,61995776,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423393, 83182166, 118450550, 118450550, 80216818, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 66412004, 117910989, 119209324, 167163996, 182393695],[3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 3708043, 4800617, 3312058, 3312058, 4978792, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6059279, 3327165, 3290814, 2285119, 2086116]⟩,
⟨48940,94191242027,14610160894,0,61995776,0,61995776,[87740788, 87740788, 87740788, 87740788, 87740788, 87740788, 87740788, 70062265, 99767946, 99767946, 71691251, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 63690440, 116151631, 119209324, 166636125, 182393695],[4536432, 4536432, 4536432, 4536432, 4536432, 4536432, 4536432, 5730226, 3970727, 3970727, 5600553, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6328544, 3376424, 3290814, 2293909, 2086116]⟩,
⟨54848,93887139874,17100042525,0,61995776,0,61995776,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 127117622, 127117622, 84171926, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67674568, 118727176, 119209324, 167408881, 182393695],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 4459265, 3069394, 3069394, 4741752, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5944681, 3304313, 3290814, 2281041, 2086116]⟩,
⟨50132,93144553019,14523007391,0,61995776,0,61995776,[111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 86830657, 123645964, 123645964, 82587679, 87703578, 164740504, 164740504, 164740504, 164740504, 87703578, 87703578, 87703578, 87703578, 67168839, 118400246, 122428084, 167310791, 183487761],[3527403, 3527403, 3527403, 3527403, 3527403, 3527403, 3527403, 4583627, 3166595, 3166595, 4835973, 4538311, 2325477, 2325477, 2325477, 2325477, 4538311, 4538311, 4538311, 4538311, 5990584, 3313467, 3200694, 2282674, 2072902]⟩,
⟨65075,95389975859,28057911122,0,61995776,0,61995776,[120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 93089053, 132557855, 132557855, 86654507, 104941751, 189891391, 189891391, 189891391, 189891391, 104941751, 104941751, 104941751, 104941751, 68467067, 119239488, 128505477, 167562594, 183696166],[3253818, 3253818, 3253818, 3253818, 3253818, 3253818, 3253818, 4266307, 2937755, 2937755, 4594104, 3759559, 1995561, 1995561, 1995561, 1995561, 3759559, 3759559, 3759559, 3759559, 5872749, 3289969, 3030537, 2278481, 2070385]⟩]
private theorem success : checkAll pk2_12_12_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_12_12_12_0 lg mn ≤ 109645066258068634 := by decide +kernel
theorem cert : Cert pk2_12_12_12_0 ![5000000000000,1490000000000,0,0] 109645066258068634 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_12_12_12_0 109645066258068634 ≤ 112174928256635235 := by decide +kernel
end pk2_12_12_12_0_v

namespace pk2_12_4_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![190731361827,0,0,486717486],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,192271513],
![112502033677,19868137274,0,0],
![0,0,0,0],
![0,0,0,0],
![1605823504520,21267605539,4755580214,0],
![0,76497196598,0,390464749],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1977601047257,224336030091,0,1237385146],
![8992943482885,256937426742,85391301728,0],
![14185458280,0,0,64375437],
![41796762981335,566697778719,28420380100,0],
![18052455836401,232880083150,25894318219,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1127444855645,96043666876,27957186344,482329275]
  | some i => match i.val with
    | 1 => ![440467374899,115230780851,20175971253,406520032]
    | 3 => ![415725093818,115230780851,20175971253,432535029]
    | 4 => ![415725093818,115230780851,20175971253,432535029]
    | 5 => ![972853649906,91632384826,20145964039,653202971]
    | 7 => ![1171212883746,91632384826,20145964039,653202971]
    | 9 => ![917749043966,91820371017,20145964039,653202971]
    | 10 => ![1064830725466,93632014531,20172581761,653202971]
    | 12 => ![849604455645,93091863394,21517302996,648316611]
    | 13 => ![1231089388526,91632384826,20145964039,653202971]
    | 15 => ![995484911506,92047252403,20145964039,653202971]
    | 16 => ![820727938246,94339053214,20145964039,671392623]
    | 17 => ![1076556539606,93899995019,20145964039,653202971]
    | 18 => ![1044082864206,93259400956,22875171276,593263787]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,115230000848,20174895541,135946600,2863339,100334165,3946792,[67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 55833362, 79506135, 79506135, 114622104, 86762330, 168250965, 168250965, 168250965, 168250965, 86762330, 86762330, 86762330, 86762330, 67388104, 133850054, 130061845, 166528777, 182896826],[5962434, 5962434, 5962434, 5962434, 5962434, 5962434, 5962434, 7243946, 5027952, 5027952, 3422981, 4587691, 2267018, 2267018, 2267018, 2267018, 4587691, 4587691, 4587691, 4587691, 5970682, 2909379, 2992566, 2295697, 2080039]⟩,
⟨66736,115230000848,20174895541,128310011,3036009,94698049,4185042,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002778, 133850054, 130061845, 166454040, 182896826],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 3464950, 4642031, 2267018, 2267018, 2267018, 2267018, 4642031, 4642031, 4642031, 4642031, 6005656, 2909379, 2992566, 2296942, 2080039]⟩,
⟨66736,115230000848,20174895541,128310011,3036009,94698049,4185042,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002779, 133850054, 130061845, 166454040, 182896826],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 3464950, 4642031, 2267018, 2267018, 2267018, 2267018, 4642031, 4642031, 4642031, 4642031, 6005656, 2909379, 2992566, 2296942, 2080039]⟩,
⟨53888,91515741889,17069163337,0,61995776,0,61995776,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 116031130, 116031130, 131289819, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 72708836, 133850054, 130061845, 167560780, 182896826],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 4901665, 3379798, 3379798, 2965600, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5519550, 2909379, 2992566, 2278512, 2080039]⟩,
⟨49888,91515741889,14870749438,0,61995776,0,61995776,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 96374955, 136118666, 136118666, 140966821, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 75797966, 133850054, 130061845, 168159944, 182896826],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 4114156, 2859561, 2859561, 2753098, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5284455, 2909379, 2992566, 2268534, 2080039]⟩,
⟨53272,91515741889,17879594584,0,61995776,0,61995776,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 128601524, 89572457, 168250965, 168250965, 168250965, 168250965, 89572457, 89572457, 89572457, 89572457, 71850668, 133850054, 130061845, 167394331, 182896826],[4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 5177364, 3578816, 3578816, 3027847, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5587863, 2909379, 2992566, 2281283, 2080039]⟩,
⟨58946,93618997701,20171535405,0,61995776,0,61995776,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 135776939, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 74141231, 133850054, 130061845, 167838606, 182896826],[3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 4503728, 3104493, 3104493, 2867065, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5405527, 2909379, 2992566, 2273885, 2080039]⟩,
⟨51784,93062006962,15121299506,0,61995776,0,61995776,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 125277070, 94506413, 177518802, 177518802, 177518802, 177518802, 94506413, 94506413, 94506413, 94506413, 70789423, 135514666, 131679345, 167188493, 183504696],[4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 5557653, 3840230, 3840230, 3120927, 4194721, 2144994, 2144994, 2144994, 2144994, 4194721, 4194721, 4194721, 4194721, 5672341, 2872824, 2957046, 2284711, 2072698]⟩,
⟨46746,91515741889,12801566796,0,61995776,0,61995776,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 100870191, 136118666, 136118666, 143887914, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 76730448, 133850054, 130061845, 168340807, 182896826],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3924133, 2859561, 2859561, 2688952, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5219953, 2909379, 2992566, 2265522, 2080039]⟩,
⟨49416,92033255248,14569376463,0,61995776,0,61995776,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423393, 83182166, 118450550, 118450550, 132393890, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 73061282, 133850054, 130061845, 167629140, 182896826],[3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 3708043, 4800617, 3312058, 3312058, 2941355, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5491494, 2909379, 2992566, 2277373, 2080039]⟩,
⟨48940,94191242027,14610160894,0,61995776,0,61995776,[87740788, 87740788, 87740788, 87740788, 87740788, 87740788, 87740788, 70062265, 99767946, 99767946, 123868323, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 70339718, 133850054, 130061845, 167101269, 182896826],[4536432, 4536432, 4536432, 4536432, 4536432, 4536432, 4536432, 5730226, 3970727, 3970727, 3160369, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5708139, 2909379, 2992566, 2286164, 2080039]⟩,
⟨54848,93887139874,17100042525,0,61995776,0,61995776,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 127117622, 127117622, 136348997, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 74323846, 133850054, 130061845, 167874025, 182896826],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 4459265, 3069394, 3069394, 2854503, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5390990, 2909379, 2992566, 2273295, 2080039]⟩,
⟨50132,93144553019,14523007391,0,61995776,0,61995776,[111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 86830657, 123645964, 123645964, 134764751, 99390832, 186693589, 186693589, 186693589, 186693589, 99390832, 99390832, 99390832, 99390832, 73818117, 135837280, 133280605, 167775935, 183990892],[3527403, 3527403, 3527403, 3527403, 3527403, 3527403, 3527403, 4583627, 3166595, 3166595, 2889292, 3986668, 2034183, 2034183, 2034183, 2034183, 3986668, 3986668, 3986668, 3986668, 5431248, 2865740, 2921883, 2274929, 2066825]⟩,
⟨65075,95931832500,27956060135,0,61995776,0,61995776,[120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 93089053, 132557855, 132557855, 138831578, 105087507, 220827226, 220827226, 220827226, 202924354, 105087507, 105087507, 105087507, 105087507, 75116345, 139095080, 139237891, 168027738, 184199297],[3253818, 3253818, 3253818, 3253818, 3253818, 3253818, 3253818, 4266307, 2937755, 2937755, 2799987, 3754491, 1690725, 1690725, 1690725, 1838152, 3754491, 3754491, 3754491, 3754491, 5331605, 2794200, 2791064, 2270735, 2064308]⟩]
private theorem success : checkAll pk2_12_4_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_12_4_4_0 lg mn ≤ 113948975834166598 := by decide +kernel
theorem cert : Cert pk2_12_4_4_0 ![5000000000000,1490000000000,0,0] 113948975834166598 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_12_4_4_0 113948975834166598 ≤ 116478837832733199 := by decide +kernel
end pk2_12_4_4_0_v

namespace pk2_12_8_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754153824420,0,0,325053333],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![148113896893,48202193657,5070505915,177173157],
![0,0,0,587119960],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2532684236688,521669637690,78877716974,1452025267],
![7447650968460,0,0,0],
![43629213805662,803978620064,2120272777,0],
![0,0,33393714151,0],
![18005194100537,0,24861985133,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2076746925057,133946494200,20811843696,423092301]
  | some i => match i.val with
    | 1 => ![440467567340,116657176601,19860538839,406818909]
    | 3 => ![440467567340,116657176601,19860538839,406818909]
    | 4 => ![440467567340,116657176601,19860538839,406818909]
    | 5 => ![1873480719897,116179113205,20454766050,457952720]
    | 7 => ![1889593410097,116179113205,20454766050,454210112]
    | 9 => ![1726134191760,116179114197,22124784368,497399827]
    | 10 => ![2050184325957,116209374723,20516101950,436517477]
    | 12 => ![1909887791760,118482497153,24061137248,449496832]
    | 13 => ![2456877962497,116272994233,20454766050,439615231]
    | 15 => ![1967954981037,116179114197,20454766050,439615231]
    | 16 => ![2291505391760,120319109084,22930642160,368335095]
    | 17 => ![2124119624697,117267490306,21255953250,399738768]
    | 18 => ![2448001581777,123425888841,26784606272,342256755]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 113994462, 124880455, 165988896, 182393695],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3444803, 3132031, 2304688, 2086116]⟩,
⟨66736,116627685582,19859463127,135946601,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353501, 113994463, 124880455, 165988896, 182393695],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3444803, 3132031, 2304688, 2086116]⟩,
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 113994462, 124880455, 165988896, 182393695],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3444803, 3132031, 2304688, 2086116]⟩,
⟨53888,116149548592,11604538870,0,61995776,0,61995776,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 98623971, 91816082, 136686555, 136686555, 136686555, 136686555, 91816082, 91816082, 91816082, 91816082, 70925659, 120828847, 125616581, 168039459, 183087289],[3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 4019085, 4330601, 2847090, 2847090, 2847090, 2847090, 4330601, 4330601, 4330601, 4330601, 5661497, 3245470, 3111421, 2270540, 2077739]⟩,
⟨49888,116149548592,9533881088,0,61995776,0,61995776,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 99410035, 91816082, 137775991, 137775991, 137775991, 137775991, 91816082, 91816082, 91816082, 91816082, 71176589, 120991062, 125616581, 168088129, 183087289],[3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3985857, 4330601, 2823167, 2823167, 2823167, 2823167, 4330601, 4330601, 4330601, 4330601, 5641522, 3240928, 3111421, 2269730, 2077739]⟩,
⟨53272,116149548592,12686470180,0,61995776,0,61995776,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 91435625, 91816082, 126723965, 126723965, 126723965, 126723965, 91816083, 91816083, 91816083, 91816083, 68630968, 119345441, 127586297, 167594384, 183722477],[3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 4349817, 4330601, 3080416, 3080416, 3080416, 3080416, 4330601, 4330601, 4330601, 4330601, 5857872, 3287003, 3056272, 2277952, 2070067]⟩,
⟨58946,116179877941,15178617587,0,61995776,0,61995776,[138619600, 138619600, 138619600, 138619600, 138619601, 138619600, 138619600, 138619600, 138619600, 138619600, 107244501, 92036715, 148634063, 148634063, 148634063, 148634063, 92036715, 92036715, 92036715, 92036715, 73677538, 122607803, 125688911, 168573210, 183155440],[2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 3679494, 4319458, 2593691, 2593691, 2593691, 2593691, 4319458, 4319458, 4319458, 4319458, 5442438, 3195662, 3109396, 2261652, 2076916]⟩,
⟨51784,118455908850,9455379039,0,61995776,0,61995776,[129133696, 129133696, 129133696, 129133696, 129133696, 129133696, 129133696, 129133696, 129133696, 129133696, 100400100, 101599234, 139148158, 139148158, 139148158, 139148158, 101599234, 101599234, 101599234, 101599234, 71492642, 121195374, 129869732, 168149430, 184181861],[3012947, 3012947, 3012947, 3012947, 3012947, 3012947, 3012947, 3012947, 3012947, 3012947, 3944005, 3893315, 2793035, 2793035, 2793035, 2793035, 3893315, 3893315, 3893315, 3893315, 5616363, 3235208, 2996784, 2268709, 2064519]⟩,
⟨46746,116149548592,7490758560,0,61995776,0,61995776,[138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 127085146, 91816082, 172465344, 172465344, 172465344, 172465344, 91816082, 91816082, 91816082, 91816082, 80011144, 126702170, 125616581, 169801669, 183087289],[2813742, 2813742, 2813742, 2813742, 2813742, 2813742, 2813742, 2813742, 2813742, 2813742, 3070304, 4330601, 2206028, 2206028, 2206028, 2206028, 4330601, 4330601, 4330601, 4330601, 4993019, 3081026, 3111421, 2241195, 2077739]⟩,
⟨49416,116149548592,9374748573,0,61995776,0,61995776,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 103232912, 91816082, 143074255, 143074255, 143074255, 143074255, 91816082, 91816082, 91816083, 91816083, 72396943, 121779960, 125616581, 168324828, 183087289],[2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 3824256, 4330601, 2706820, 2706820, 2706820, 2706820, 4330601, 4330601, 4330601, 4330601, 5544378, 3218840, 3111421, 2265788, 2077739]⟩,
⟨48940,120304253734,9178366776,0,61995776,0,61995776,[154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 119017404, 100723194, 164950557, 164950557, 164950557, 164950557, 100723194, 100723194, 100723194, 100723194, 77435728, 125037290, 128536601, 169302144, 185135905],[2488746, 2488746, 2488746, 2488746, 2488746, 2488746, 2488746, 2488746, 2488746, 2488746, 3296187, 3930347, 2321979, 2321979, 2321979, 2321979, 3930347, 3930347, 3930347, 3930347, 5171167, 3127640, 3029665, 2249513, 2052996]⟩,
⟨54848,117251410459,11894991701,0,61995776,0,61995776,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 143618593, 143618592, 110851443, 94698049, 153633055, 153633055, 153633055, 153633055, 94698049, 94698049, 94698049, 94698049, 74828959, 123352141, 126561377, 168796539, 183977497],[2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 3554084, 4185042, 2510445, 2510445, 2510445, 2510445, 4185042, 4185042, 4185042, 4185042, 5351484, 3174822, 3084968, 2257933, 2066987]⟩,
⟨50132,123402504521,7923493690,0,61995776,0,61995776,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 126652104, 114586374, 175531767, 175531767, 175531767, 175531767, 114586374, 114586374, 114586374, 114586374, 79872907, 126612807, 133081370, 169774857, 185527145],[2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 3082428, 3424223, 2168993, 2168993, 2168993, 2168993, 3424223, 3424223, 3424223, 3424223, 5002581, 3083528, 2926258, 2241641, 2048271]⟩,
⟨65075,133945714197,20810717487,0,61995776,0,61995776,[140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 108540365, 92992851, 150430048, 150430048, 150430048, 150430048, 92992851, 92992851, 92992851, 92992851, 74091208, 122875221, 126002362, 168653445, 183450780],[2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 3634438, 4271166, 2563783, 2563783, 2563783, 2563783, 4271166, 4271166, 4271166, 4271166, 5409509, 3188175, 3100620, 2260316, 2073349]⟩]
private theorem success : checkAll pk2_12_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_12_8_8_0 lg mn ≤ 118763320199124619 := by decide +kernel
theorem cert : Cert pk2_12_8_8_0 ![5000000000000,1490000000000,0,0] 118763320199124619 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_12_8_8_0 118763320199124619 ≤ 121293182197691220 := by decide +kernel
end pk2_12_8_8_0_v

namespace pk2_13_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754153824421,0,0,325053333],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1270118630860,26870562406,7100699296,0],
![0,65039422290,1858685228,609871852],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1837642941657,243339679880,81518517088,1496489730],
![8992943482884,241197514820,0,0],
![41810948439615,0,0,0],
![0,566336865156,30009312971,0],
![18052455836401,233240996713,24305385349,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1935070114444,114529293314,19814944368,450094490]
  | some i => match i.val with
    | 1 => ![440467644162,117003696968,19844951584,406651362]
    | 3 => ![440467644162,117003696968,19844951584,406651362]
    | 4 => ![440467644162,117003696968,19844951584,406651362]
    | 5 => ![1873480705224,114091601674,19814944368,456117151]
    | 7 => ![1889593395424,114091601674,19814944368,451602855]
    | 9 => ![1726134268583,114091505344,21023495958,497399827]
    | 10 => ![2050184311284,116196620658,20516101968,424811502]
    | 12 => ![1986492671064,115372038484,23134698806,429083471]
    | 13 => ![2457643027484,114091601674,19814944368,450094490]
    | 15 => ![1967954966364,115005595246,19814944368,450094490]
    | 16 => ![2274467529484,119981905739,22760149078,371174179]
    | 17 => ![2124119610024,117267490306,21255953268,399694266]
    | 18 => ![2448001567104,123416309324,28570178678,342256755]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116696752892,19843875872,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 133850054, 130061845, 166454040, 182896826],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 2909379, 2992566, 2296942, 2080039]⟩,
⟨66736,116696752892,19843875872,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 133850054, 130061845, 166454040, 182896826],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 2909379, 2992566, 2296942, 2080039]⟩,
⟨66736,116696752892,19843875872,135946601,2863339,100334165,3946792,[80772199, 80772199, 80772199, 80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 80772199, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 133850054, 130061845, 166454040, 182896826],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 2909379, 2992566, 2296942, 2080039]⟩,
⟨53888,113974958739,12086937594,0,61995776,0,61995776,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 153361249, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77574937, 133850054, 130061845, 168504603, 182896826],[3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 2514971, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5161538, 2909379, 2992566, 2262794, 2080039]⟩,
⟨49888,113974958739,10005001930,0,61995776,0,61995776,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 154147314, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77825867, 133850054, 130061845, 168553273, 182896826],[3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 2501881, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5144180, 2909379, 2992566, 2261984, 2080039]⟩,
⟨53272,113974958739,13144901788,0,61995776,0,61995776,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 146172903, 105235633, 202586354, 202586354, 202586354, 202586354, 105235633, 105235633, 105235633, 105235633, 75280246, 133850055, 131487379, 168059528, 184225608],[3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 2638775, 3749341, 1842234, 1842234, 1842234, 1842234, 3749341, 3749341, 3749341, 3749341, 5320267, 2909378, 2961262, 2270206, 2063991]⟩,
⟨58946,116179877941,15178617587,0,61995776,0,61995776,[138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619600, 138619600, 138619600, 138619600, 161981780, 106025487, 199155982, 199155982, 199155982, 199155982, 106025487, 106025487, 106025487, 106025487, 80326816, 134700974, 130888683, 169038354, 183675890],[2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2371417, 3721878, 1883666, 1883666, 1883666, 1883666, 3721878, 3721878, 3721878, 3721878, 4971183, 2890693, 2974409, 2253906, 2070630]⟩,
⟨51784,115256802047,10169167916,0,61995776,0,61995776,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 158874566, 115445983, 216851237, 216851237, 216851237, 216851237, 115445983, 115445983, 115445983, 115445983, 79334919, 135413963, 133977005, 168845967, 184876504],[2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2423160, 3396181, 1723467, 1723467, 1723467, 1723467, 3396181, 3396181, 3396181, 3396181, 5039795, 2875036, 2906591, 2257110, 2056129]⟩,
⟨46746,114027927428,7948159370,0,61995776,0,61995776,[128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 181859745, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 86672336, 133850054, 130061845, 170269124, 182896826],[3039508, 3039508, 3039508, 3039508, 3039508, 3039508, 3039508, 3039508, 3039508, 3039508, 2092565, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 4593043, 2909379, 2992566, 2233410, 2080039]⟩,
⟨49416,114988134672,9624916087,0,61995776,0,61995776,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 133059793, 157970190, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 79046221, 133850054, 130061845, 168789972, 182896826],[2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2438220, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5059765, 2909379, 2992566, 2258042, 2080039]⟩,
⟨48940,119966944847,9248530741,0,61995776,0,61995776,[153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 172923486, 114098680, 214320492, 214320492, 214320492, 214320492, 114098680, 114098680, 114098680, 114098680, 83819669, 137424697, 133535319, 169715824, 185596441],[2507929, 2507929, 2507929, 2507929, 2507929, 2507929, 2507929, 2507929, 2507929, 2507929, 2200495, 3441180, 1744307, 1744307, 1744307, 1744307, 3441180, 3441180, 3441180, 3441180, 4762702, 2830881, 2916290, 2242624, 2047434]⟩,
⟨54848,117251410459,11894991701,0,61995776,0,61995776,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 165588722, 108686821, 204154974, 204154974, 204154974, 204154974, 108686821, 108686821, 108686821, 108686821, 81478237, 135598852, 131761148, 169261683, 184497947],[2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2311351, 3629346, 1828018, 1828018, 1828018, 1828018, 3629346, 3629346, 3629346, 3629346, 4901956, 2870976, 2955250, 2250187, 2060701]⟩,
⟨50132,123402504521,7923493690,0,61995776,0,61995776,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 181389383, 134998067, 250671240, 251394156, 250671240, 250671240, 134998067, 134998067, 134998067, 134998067, 86522185, 144475704, 140386769, 170240001, 186030276],[2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2098246, 2884169, 1444965, 1441261, 1444965, 1444965, 2884169, 2884169, 2884169, 2884169, 4601973, 2676044, 2765835, 2233895, 2042194]⟩,
⟨57995,114511539438,19353456226,0,61995776,0,61995776,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 156365898, 103503336, 170456466, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 78534092, 133850054, 130061845, 168690640, 182896826],[2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2464936, 3812824, 2230291, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5095191, 2909379, 2992566, 2259696, 2080039]⟩]
private theorem success : checkAll pk2_13_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_0_0_0 lg mn ≤ 120363226595292984 := by decide +kernel
theorem cert : Cert pk2_13_0_0_0 ![5000000000000,1490000000000,0,0] 120363226595292984 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_0_0_0 120363226595292984 ≤ 122810098780811795 := by decide +kernel
end pk2_13_0_0_0_v

namespace pk2_13_12_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487318132587,0,0,378820374],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,68121618],
![0,690724517,0,0],
![0,0,0,0],
![0,0,0,0],
![399529043004,42019573782,0,92885916],
![0,14854743098,5628599432,630430507],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2572847332752,310585875938,0,339394789],
![7447650968460,210912818748,80487713158,1095849842],
![969940880386,572087755259,0,0],
![42659272925277,0,34185105848,0],
![18005194100537,232588280862,25021336922,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1496253614061,117139475511,18858678634,476695663]
  | some i => match i.val with
    | 1 => ![440467389574,121053098501,18861978427,406673145]
    | 3 => ![415725016997,121567011933,18861978427,431240375]
    | 4 => ![415725016997,121567011933,18861978427,431240375]
    | 5 => ![1429347381241,106291123171,18831971040,499703770]
    | 7 => ![1448792190341,106291123171,18831971040,492692835]
    | 9 => ![1329850939901,106565329798,18831971040,539799755]
    | 10 => ![1564293065261,106291123171,18831971040,466245237]
    | 12 => ![1379338349584,107211445095,21745109428,519355312]
    | 13 => ![1850476558021,106387238697,18831971040,466245237]
    | 15 => ![1485476948941,106291123171,18831971040,480328027]
    | 16 => ![1651501221521,108190058665,19881814740,431423200]
    | 17 => ![1604608227821,107020312526,19317299640,442314832]
    | 18 => ![1736394749584,109913170487,24992015780,411705704]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2863339,100334165,3946792,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 64753350, 78418656, 107964386, 107964386, 107964386, 107964386, 78418656, 78418656, 78418656, 78418656, 60738826, 114243557, 123759296, 166063633, 182393695],[5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5765058, 5307384, 5307384, 6219425, 5103176, 3654464, 3654464, 3654464, 3654464, 5103176, 5103176, 5103176, 5103176, 6644448, 3436142, 3163422, 2303443, 2086116]⟩,
⟨66736,121052318498,18860902715,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956849, 76956849, 76956849, 76956849, 60353500, 113994462, 123759296, 165988896, 182393695],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 6343344, 5204292, 3724440, 3724440, 3724440, 3724440, 5204292, 5204292, 5204292, 5204292, 6688871, 3444803, 3163422, 2304688, 2086116]⟩,
⟨66736,121052318498,18860902715,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956849, 105951815, 105951815, 105951815, 105951815, 76956849, 76956849, 76956849, 76956849, 60353500, 113994462, 123759296, 165988896, 182393695],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 6343344, 5204292, 3724440, 3724440, 3724440, 3724440, 5204292, 5204292, 5204292, 5204292, 6688871, 3444803, 3163422, 2304688, 2086116]⟩,
⟨53888,106260227800,13798329907,0,61995776,0,61995776,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 89222161, 87986220, 148761661, 148761661, 148761661, 148761661, 87986220, 87986220, 87986220, 87986220, 68549854, 119293005, 123759296, 167578651, 182393695],[3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3677275, 3373284, 3373284, 4461612, 4524036, 2591566, 2591566, 2591566, 2591566, 4524036, 4524036, 4524036, 4524036, 5865235, 3288471, 3163422, 2278214, 2086116]⟩,
⟨49888,106260227800,11676384022,0,61995776,0,61995776,[117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 108768140, 117845422, 117845422, 90170781, 87986220, 150343311, 150343311, 150343311, 150343311, 87986220, 87986220, 87986220, 87986220, 68852676, 119488765, 123759296, 167637386, 182393695],[3329001, 3329001, 3329001, 3329001, 3329001, 3329001, 3329001, 3626518, 3329001, 3329001, 4413700, 4524036, 2565228, 2565228, 2565228, 2565228, 4524036, 4524036, 4524036, 4524036, 5837749, 3282990, 3163422, 2277236, 2086116]⟩,
⟨53272,106260227800,14771266645,0,61995776,0,61995776,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 84368205, 87986220, 140668575, 140668575, 140668575, 140668575, 87986220, 87986220, 87986220, 87986220, 67000355, 118291330, 123759296, 167278112, 182393695],[3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3967740, 3647291, 3647291, 4730079, 4524036, 2759647, 2759647, 2759647, 2759647, 4524036, 4524036, 4524036, 4524036, 6005876, 3316516, 3163422, 2283219, 2086116]⟩,
⟨58946,106260227800,17373921911,0,61995776,0,61995776,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 109283336, 127240336, 127240336, 95805530, 87986220, 159738225, 159738225, 159738225, 159738225, 87986220, 87986220, 87986220, 87986220, 70651422, 120651566, 123759296, 167986268, 182393695],[3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3608605, 3065958, 3065958, 4138227, 4524036, 2408778, 2408778, 2408778, 2408778, 4524036, 4524036, 4524036, 4524036, 5683327, 3250433, 3163422, 2271426, 2086116]⟩,
⟨51784,107182871207,11970633882,0,61995776,0,61995776,[112196002, 112196002, 112196002, 112196002, 112196002, 112196002, 112196002, 103553878, 112196002, 112196002, 86782452, 94698049, 144693891, 144693891, 144693891, 144693891, 94698049, 94698049, 94698049, 94698049, 67771040, 118789540, 127194955, 167427593, 183584433],[3507334, 3507334, 3507334, 3507334, 3507334, 3507334, 3507334, 3810688, 3507334, 3507334, 4586494, 4185042, 2671253, 2671253, 2671253, 2671253, 4185042, 4185042, 4185042, 4185042, 5935924, 3302567, 3067229, 2280729, 2071735]⟩,
⟨46746,106260227800,9622799577,0,61995776,0,61995776,[127240337, 127240337, 127240337, 127240337, 127240337, 127240337, 127240337, 109283336, 127240337, 127240337, 109767061, 87986220, 165271414, 165271414, 165271414, 165271414, 87986220, 87986220, 87986220, 87986220, 75108275, 123532705, 123759296, 168850714, 182393695],[3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3608605, 3065958, 3065958, 3591787, 4524036, 2316635, 2316635, 2316635, 2316635, 4524036, 4524036, 4524036, 4524036, 5332163, 3169766, 3163422, 2257031, 2086116]⟩,
⟨49416,106260227800,11504899375,0,61995776,0,61995776,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 109283336, 120829392, 120829392, 91960464, 87986220, 153327281, 153327281, 153327281, 153327281, 87986220, 87986220, 87986220, 87986220, 69423985, 119858089, 123759296, 167748196, 182393695],[3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3608605, 3245455, 3245455, 4323309, 4524036, 2515537, 2515537, 2515537, 2515537, 4524036, 4524036, 4524036, 4524036, 5785893, 3272649, 3163422, 2275391, 2086116]⟩,
⟨48940,108173087259,11701783050,0,61995776,0,61995776,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 100059992, 91762637, 166831765, 166831765, 166831765, 166831765, 91762637, 91762637, 91762637, 91762637, 72009548, 121529528, 124997319, 168249689, 183560188],[2898754, 2898754, 2898754, 2898754, 2898754, 2898754, 2898754, 3157060, 2898754, 2898754, 3958382, 4333301, 2290652, 2290652, 2290652, 2290652, 4333301, 4333301, 4333301, 4333301, 5575216, 3225852, 3128759, 2267039, 2072027]⟩,
⟨54848,107002290169,14178272569,0,61995776,0,61995776,[130519585, 130519585, 130519585, 130519585, 130519584, 130519585, 130519585, 116942536, 130519585, 130519585, 97772310, 89732007, 163017473, 163017473, 163017473, 163017473, 89732007, 89732007, 89732007, 89732007, 71279265, 121057436, 124331617, 168108044, 182932949],[2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 3354280, 2982514, 2982514, 4055087, 4435861, 2354170, 2354170, 2354170, 2354170, 4435861, 4435861, 4435861, 4435861, 5633348, 3239070, 3147398, 2269398, 2079603]⟩,
⟨50132,109887339935,10871264753,0,61995776,0,61995776,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 104201542, 104301572, 173737043, 173737043, 173737043, 173737043, 104301572, 104301572, 104301572, 104301572, 73331629, 122384190, 131023854, 168506118, 184477074],[2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2986020, 2747117, 2747117, 3785296, 3781818, 2190669, 2190669, 2190669, 2190669, 3781818, 3781818, 3781818, 3781818, 5469974, 3201923, 2971440, 2262769, 2060953]⟩,
⟨57995,117138695508,18857591365,0,61995776,0,61995776,[121705977, 121705977, 121705977, 121705977, 121705977, 121705977, 121705977, 112331328, 121705977, 121705977, 92486210, 87986220, 154203866, 154203866, 154203866, 154203866, 87986220, 87986220, 87986220, 87986220, 69591816, 119966583, 123759296, 167780748, 182393695],[3220912, 3220912, 3220912, 3220912, 3220912, 3220912, 3220912, 3502629, 3220912, 3220912, 4296755, 4524036, 2500939, 2500939, 2500939, 2500939, 4524036, 4524036, 4524036, 4524036, 5770660, 3269612, 3163422, 2274848, 2086116]⟩]
private theorem success : checkAll pk2_13_12_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_12_8_0 lg mn ≤ 110770172038399524 := by decide +kernel
theorem cert : Cert pk2_13_12_8_0 ![5000000000000,1490000000000,0,0] 110770172038399524 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_12_8_0 110770172038399524 ≤ 113217044223918335 := by decide +kernel
end pk2_13_12_8_0_v

namespace pk2_13_13_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487318132587,0,0,378820374],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,68121618],
![0,2832716998,0,0],
![0,0,0,0],
![0,0,0,0],
![960615374436,25774906881,1465120041,638102420],
![0,55336970309,5911199228,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2272304145073,259477716589,77698647788,330791090],
![8389567403028,238755022150,0,1059792373],
![0,0,0,159019405],
![42580744814655,570257233015,35609730075,0],
![18052455836401,233853853232,25090875957,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1394321880688,103835687803,18831971211,512814471]
  | some i => match i.val with
    | 1 => ![440467374901,121053098501,18861978427,406673145]
    | 3 => ![415725093820,122091639839,18861978427,431240375]
    | 4 => ![415725093820,122091639839,18861978427,431240375]
    | 5 => ![1429347366568,104137327143,18831971211,499665892]
    | 7 => ![1448792175668,104181321455,18831971211,498311063]
    | 9 => ![1329850925228,104113296438,18831971211,539799755]
    | 10 => ![1564293050588,106275429295,18831971211,463187290]
    | 12 => ![1446249303808,104405127468,20935906113,493840680]
    | 13 => ![1850476543348,103927946329,18831971211,503765455]
    | 15 => ![1485476934268,105026666597,18831971211,480328027]
    | 16 => ![1651501206848,108043241379,19881814911,429016279]
    | 17 => ![1604608213148,107017083970,19317299811,442326382]
    | 18 => ![1736394826407,109900961482,24992015617,406574003]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2863339,100334165,3946792,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 92126086, 84348781, 153603424, 153603424, 153603424, 153603424, 84348781, 84348781, 84348781, 84348781, 64796372, 126100166, 122531294, 166528777, 182896826],[5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5765058, 5307384, 5307384, 4314944, 4731234, 2510938, 2510938, 2510938, 2510938, 4731234, 4731234, 4731234, 4731234, 6215008, 3097881, 3197804, 2295697, 2080039]⟩,
⟨66736,121052318498,18860902715,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 126100166, 122531294, 166454040, 182896826],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 4375909, 4796962, 2544453, 2544453, 2544453, 2544453, 4796962, 4796962, 4796962, 4796962, 6254566, 3097881, 3197804, 2296942, 2080039]⟩,
⟨66736,121052318498,18860902715,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 126100167, 122531294, 166454040, 182896826],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 4375909, 4796962, 2544453, 2544453, 2544453, 2544453, 4796962, 4796962, 4796962, 4796962, 6254566, 3097881, 3197804, 2296942, 2080039]⟩,
⟨53888,104120602478,14272972297,0,61995776,0,61995776,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 116594897, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72607400, 126100166, 122531294, 168043795, 182896826],[3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3677275, 3373284, 3373284, 3364014, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5527625, 3097881, 3197804, 2270468, 2080039]⟩,
⟨49888,104164620824,12130393371,0,61995776,0,61995776,[116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 108768140, 117845422, 117845422, 117543516, 94272983, 177080332, 177080332, 177080332, 177080332, 94272983, 94272983, 94272983, 94272983, 72910222, 126100166, 122531294, 168102530, 182896826],[3366962, 3366962, 3366962, 3366962, 3366962, 3366962, 3366962, 3626518, 3329001, 3329001, 3337454, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5503519, 3097881, 3197804, 2269490, 2080039]⟩,
⟨53272,103809270410,15287960098,0,61995776,0,61995776,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 111740941, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 71057901, 126100166, 122531294, 167743256, 182896826],[3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3967740, 3647291, 3647291, 3523156, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5650970, 3097881, 3197804, 2275473, 2080039]⟩,
⟨58946,106260227800,17373921911,0,61995776,0,61995776,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 117439392, 127240336, 127240336, 123178265, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 74708968, 126100166, 122531294, 168451412, 182896826],[3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3340369, 3065958, 3065958, 3179690, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5360333, 3097881, 3197804, 2263680, 2080039]⟩,
⟨51784,104388589030,12594097761,0,61995776,0,61995776,[117638579, 117638579, 117638579, 117638579, 117638579, 117638579, 117638579, 108577229, 117638579, 117638579, 117419459, 101842175, 191298138, 191298138, 191298138, 191298138, 101842175, 101842175, 101842175, 101842175, 72870620, 128653850, 125012704, 168094849, 184254841],[3334792, 3334792, 3334792, 3334792, 3334792, 3334792, 3334792, 3633156, 3334792, 3334792, 3340927, 3883045, 1978570, 1978570, 1978570, 1978570, 3883045, 3883045, 3883045, 3883045, 5506671, 3026382, 3128329, 2269618, 2063638]⟩,
⟨46746,103908040080,10129908286,0,61995776,0,61995776,[115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 106519812, 127240336, 127240336, 137139796, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 79165821, 126100166, 122531294, 169315858, 182896826],[3403816, 3403816, 3403816, 3403816, 3403816, 3403816, 3403816, 3704691, 3065958, 3065958, 2837137, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5051492, 3097881, 3197804, 2249285, 2080039]⟩,
⟨49416,105010563687,11774075901,0,61995776,0,61995776,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 111522264, 120829392, 120829392, 119333200, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 73481531, 126100166, 122531294, 168213340, 182896826],[3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3530760, 3245455, 3245455, 3287345, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5458041, 3097881, 3197804, 2267645, 2080039]⟩,
⟨48940,108028863112,11731783261,0,61995776,0,61995776,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 127432728, 98049399, 184173871, 184173871, 184173871, 184173871, 98049399, 98049399, 98049399, 98049399, 76067094, 127374249, 123769317, 168714833, 184063319],[2898754, 2898754, 2898754, 2898754, 2898754, 2898754, 2898754, 3157060, 2898754, 2898754, 3060572, 4043374, 2064615, 2064615, 2064615, 2064615, 4043374, 4043374, 4043374, 4043374, 5265839, 3062209, 3163141, 2259293, 2065951]⟩,
⟨54848,107002290169,14178272569,0,61995776,0,61995776,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 120466049, 130519585, 130519585, 125145046, 96018769, 180359580, 180359580, 180359580, 180359580, 96018769, 96018769, 96018769, 96018769, 75336811, 126689158, 123103615, 168573188, 183436080],[2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 3255628, 2982514, 2982514, 3124623, 4129213, 2110683, 2110683, 2110683, 2110683, 4129213, 4129213, 4129213, 4129213, 5316354, 3081391, 3181780, 2261652, 2073526]⟩,
⟨50132,109887339935,10871264753,0,61995776,0,61995776,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 131574278, 116432497, 218704285, 218704285, 218704285, 218704285, 116432497, 116432497, 116432497, 116432497, 77389175, 133576313, 129795852, 168971262, 184980205],[2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2986020, 2747117, 2747117, 2959353, 3368560, 1708207, 1708207, 1708207, 1708207, 3368560, 3368560, 3368560, 3368560, 5174387, 2915390, 2998407, 2255023, 2054877]⟩,
⟨51867,103711580830,16957365854,0,61995776,0,61995776,[113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 103936882, 113414793, 113414793, 114886177, 94272983, 177080332, 177080332, 177080332, 177080332, 94272983, 94272983, 94272983, 94272983, 72061936, 126100166, 122531294, 167937997, 182896826],[3464958, 3464958, 3464958, 3464958, 3464958, 3464958, 3464958, 3794498, 3464958, 3464958, 3413799, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5571045, 3097881, 3197804, 2272230, 2080039]⟩]
private theorem success : checkAll pk2_13_13_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_13_0_0 lg mn ≤ 111796612991699797 := by decide +kernel
theorem cert : Cert pk2_13_13_0_0 ![5000000000000,1490000000000,0,0] 111796612991699797 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_13_0_0 111796612991699797 ≤ 114171654446377244 := by decide +kernel
end pk2_13_13_0_0_v

namespace pk2_13_13_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![165988811485,0,0,511247368],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,924377093],
![112502033677,15408121839,0,0],
![0,0,0,0],
![0,0,0,0],
![536297891832,38926849916,0,0],
![0,16005840221,4576190849,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2620163221008,297921307598,0,223589942],
![7447650968460,223698122448,77491491621,1069700997],
![43629213805662,0,4369498435,0],
![0,804152618108,60641248877,0],
![18005194100537,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![960284640621,102964517903,17100209986,569573063]
  | some i => match i.val with
    | 1 => ![440467567339,128832512484,17106304006,408005147]
    | 3 => ![440467567339,128832512484,17106304006,408005147]
    | 4 => ![440467567339,128832512484,17106304006,408005147]
    | 5 => ![972853664581,93922235776,17076296618,561241107]
    | 7 => ![1058282378824,93887919877,18092905118,514244743]
    | 9 => ![917749058641,95243934484,17100539285,598022363]
    | 10 => ![1064830778824,99418893596,18889187285,510642423]
    | 12 => ![849604378824,98768897182,20530263401,648316611]
    | 13 => ![1234759534361,93922236768,17076296618,505089976]
    | 15 => ![995484926181,93922236768,17076296618,548791199]
    | 16 => ![966371840841,93924673128,17076296618,565501879]
    | 17 => ![1076556554281,93922235776,17101068729,505089976]
    | 18 => ![1020028378824,94208454738,21098855033,535289307]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2863339,100334165,3946792,[64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 53975814, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353501, 113994462, 122067307, 165988896, 182393695],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502177, 5210922, 5210922, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3444803, 3210795, 2304688, 2086116]⟩,
⟨66736,128831732481,17105228294,135946600,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 113994462, 122067307, 165988896, 182393695],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3444803, 3210795, 2304688, 2086116]⟩,
⟨66736,128831732481,17105228294,135946600,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 113994462, 122067307, 165988896, 182393695],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3444803, 3210795, 2304688, 2086116]⟩,
⟨53888,93887139874,16543105809,0,61995776,0,61995776,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 79112747, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66059558, 117683150, 122067307, 167095636, 182393695],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 4901665, 3398094, 3398094, 5055164, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6091269, 3333544, 3210795, 2286257, 2086116]⟩,
⟨49888,93887139874,14356990481,0,61995776,0,61995776,[113136829, 113136829, 113136829, 113136829, 113136829, 113136829, 113136829, 87896692, 122246649, 122246649, 83280409, 81542068, 153166858, 153166858, 153166858, 153166858, 81542068, 81542068, 81542068, 81542068, 67389975, 118543200, 123266138, 167353682, 183523260],[3474622, 3474622, 3474622, 3474622, 3474622, 3474622, 3474622, 4528557, 3205774, 3205774, 4794774, 4898159, 2518208, 2518208, 2518208, 2518208, 4898159, 4898159, 4898159, 4898159, 5970512, 3309464, 3177230, 2281960, 2072473]⟩,
⟨53272,95216122534,17099506583,0,61995776,0,61995776,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 76424453, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65201390, 117128387, 122067307, 166929187, 182393695],[4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 5177364, 3578816, 3578816, 5241120, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6173429, 3349077, 3210795, 2289029, 2086116]⟩,
⟨58946,99418113593,18888140929,0,61995776,0,61995776,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 83599867, 84310644, 158367291, 158367291, 158367291, 158367291, 84310644, 84310644, 84310644, 84310644, 67491953, 118609124, 124173761, 167373462, 183539631],[3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 4503728, 3104493, 3104493, 4775774, 4733502, 2431607, 2431607, 2431607, 2431607, 4733502, 4733502, 4733502, 4733502, 5961256, 3307618, 3151818, 2281631, 2072276]⟩,
⟨51784,97522022397,14126175052,0,61995776,0,61995776,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 73099999, 88526750, 160188558, 160188558, 160188558, 160188558, 88526750, 88526750, 88526750, 88526750, 64140145, 116442344, 126140736, 166723349, 183001565],[4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 5557653, 3840230, 3840230, 5488412, 4496735, 2401278, 2401278, 2401278, 2401278, 4496735, 4496735, 4496735, 4496735, 6282377, 3368285, 3096745, 2292457, 2078774]⟩,
⟨46746,93887139874,12290316541,0,61995776,0,61995776,[115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 101145736, 115377671, 115377671, 91889896, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 70138328, 120319876, 122067307, 167886749, 182393695],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3912485, 3398094, 3398094, 4326873, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5724171, 3259720, 3210795, 2273083, 2086116]⟩,
⟨49416,93887139874,14170051382,0,61995776,0,61995776,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 80216818, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 66412004, 117910989, 122067307, 167163996, 182393695],[3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 4800617, 3398094, 3398094, 4978792, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6059279, 3327165, 3210795, 2285119, 2086116]⟩,
⟨48940,93898177097,14671121628,0,61995776,0,61995776,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 78796525, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65958612, 117617894, 122067307, 167076057, 182393695],[3820954, 3820954, 3820954, 3820954, 3820954, 3820954, 3820954, 4930607, 3399200, 3399200, 5077037, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6100431, 3335371, 3210795, 2286583, 2086116]⟩,
⟨54848,93887139874,17100042525,0,61995776,0,61995776,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 84171926, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67674568, 118727176, 122067307, 167408881, 182393695],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 4459265, 3398094, 3398094, 4741752, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5944681, 3304313, 3210795, 2281041, 2086116]⟩,
⟨50132,94085138959,14317857687,0,61995776,0,61995776,[109047213, 109047213, 109047213, 109047213, 109047213, 109047213, 109047213, 85024750, 121074371, 121074371, 81414166, 92355918, 173479360, 173479360, 173479360, 173479360, 92355918, 92355918, 92355918, 92355918, 66794225, 118158077, 126811245, 167238131, 183427625],[3616815, 3616815, 3616815, 3616815, 3616815, 3616815, 3616815, 4691031, 3238596, 3238596, 4905766, 4303336, 2193781, 2193781, 2193781, 2193781, 4303336, 4303336, 4303336, 4303336, 6024586, 3320247, 3077972, 2283884, 2073628]⟩,
⟨51867,102963737900,17099156421,0,61995776,0,61995776,[102660274, 102660273, 102660274, 102660274, 102660273, 102660274, 102660274, 80539507, 114687431, 114687431, 78499567, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 65863816, 117556613, 122067307, 167057670, 182393695],[3848462, 3848462, 3848462, 3848462, 3848462, 3848462, 3848462, 4957785, 3420709, 3420709, 5097579, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6109035, 3337087, 3210795, 2286890, 2086116]⟩]
private theorem success : checkAll pk2_13_13_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_13_12_0 lg mn ≤ 103508415719921613 := by decide +kernel
theorem cert : Cert pk2_13_13_12_0 ![5000000000000,1490000000000,0,0] 103508415719921613 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_13_12_0 103508415719921613 ≤ 105883457174599060 := by decide +kernel
end pk2_13_13_12_0_v

namespace pk2_13_13_5_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![165988811485,0,0,511247368],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,192271513],
![112502033677,15408121839,0,0],
![0,0,0,0],
![0,0,0,0],
![1082115442592,80318797212,6323910685,0],
![0,0,0,621415552],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2334888814000,496274854831,80506730792,237747139],
![8389567403028,0,0,1155222011],
![0,0,0,0],
![42580744814655,804111086247,34815422983,0],
![18052455836401,0,25885183049,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1036033802428,94011246848,17076296791,526484195]
  | some i => match i.val with
    | 1 => ![440467644162,128832512484,17106304006,408005147]
    | 3 => ![440467644162,128832512484,17106304006,408005147]
    | 4 => ![440467644162,128832512484,17106304006,408005147]
    | 5 => ![972853649908,94011246848,17076296791,561241107]
    | 7 => ![1047918055647,94352549318,18360381901,519946591]
    | 9 => ![917749043968,95243934484,17100539285,598022363]
    | 10 => ![1064830855647,99418893596,18889187285,510642423]
    | 12 => ![849604455647,97551878829,20530262957,648316611]
    | 13 => ![1234759519688,94011246848,17076296791,505085425]
    | 15 => ![995484911508,94011246848,17076296791,548791199]
    | 16 => ![966371826168,94011246848,17076296791,565501879]
    | 17 => ![1076556539608,94011246848,17101068729,505085425]
    | 18 => ![1018357255647,94273228538,21117238381,536208535]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2863339,100334165,3946792,[64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 53975814, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 126100166, 122531294, 166454040, 182896826],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502177, 5210922, 5210922, 4530117, 4963218, 2435945, 2435945, 2435945, 2435945, 4963218, 4963218, 4963218, 4963218, 6254566, 3097881, 3197804, 2296942, 2080039]⟩,
⟨66736,128831732481,17105228294,135946600,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 126100166, 122531294, 166454040, 182896826],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 4530117, 4963218, 2435945, 2435945, 2435945, 2435945, 4963218, 4963218, 4963218, 4963218, 6254566, 3097881, 3197804, 2296942, 2080039]⟩,
⟨66736,128831732481,17105228294,135946600,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 126100166, 122531294, 166454040, 182896826],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 4530117, 4963218, 2435945, 2435945, 2435945, 2435945, 4963218, 4963218, 4963218, 4963218, 6254566, 3097881, 3197804, 2296942, 2080039]⟩,
⟨53888,93887139874,16543105809,0,61995776,0,61995776,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 105740591, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70117104, 126100166, 122531294, 167560780, 182896826],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 4901665, 3398094, 3398094, 3731784, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5725860, 3097881, 3197804, 2278512, 2080039]⟩,
⟨49888,94230124108,14282683585,0,61995776,0,61995776,[112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 87118573, 124055953, 124055953, 109402617, 88792057, 166785079, 166785079, 166785079, 166785079, 88792057, 88792057, 88792057, 88792057, 71286110, 127658887, 124045900, 167787519, 184000480],[3513148, 3513148, 3513148, 3513148, 3513148, 3513148, 3513148, 4567858, 3155116, 3155116, 3604458, 4483335, 2291429, 2291429, 2291429, 2291429, 4483335, 4483335, 4483335, 4483335, 5632804, 3054240, 3155398, 2274736, 2066710]⟩,
⟨53272,95216122534,17099506583,0,61995776,0,61995776,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 103052297, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 69258936, 126100166, 122531294, 167394331, 182896826],[4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 5177364, 3578816, 3578816, 3831891, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5800874, 3097881, 3197804, 2281283, 2080039]⟩,
⟨58946,99418113593,18888140929,0,61995776,0,61995776,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 110227711, 90597406, 170176208, 170176208, 170176208, 170176208, 90597406, 90597406, 90597406, 90597406, 71549499, 128267973, 124637748, 167838606, 184042762],[3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 4503728, 3104493, 3104493, 3575770, 4392153, 2234958, 2234958, 2234958, 2234958, 4392153, 4392153, 4392153, 4392153, 5611837, 3037186, 3138827, 2273885, 2066199]⟩,
⟨51784,97522022397,14126175052,0,61995776,0,61995776,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 99727843, 91308796, 181446440, 181446440, 181446440, 181446440, 91308796, 91308796, 91308796, 91308796, 68197691, 128548048, 126604722, 167188493, 183504696],[4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 5557653, 3840230, 3840230, 3972422, 4356223, 2097557, 2097557, 2097557, 2097557, 4356223, 4356223, 4356223, 4356223, 5897199, 3029345, 3083755, 2284711, 2072698]⟩,
⟨46746,93887139874,12290316541,0,61995776,0,61995776,[115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 101145736, 115377671, 115377671, 118517741, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 74195874, 126100166, 122531294, 168351893, 182896826],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3912485, 3398094, 3398094, 3310177, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5401177, 3097881, 3197804, 2265337, 2080039]⟩,
⟨49416,93887139874,14170051382,0,61995776,0,61995776,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 106844663, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 70469550, 126100166, 122531294, 167629140, 182896826],[3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 4800617, 3398094, 3398094, 3693396, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5697804, 3097881, 3197804, 2277373, 2080039]⟩,
⟨48940,93898177097,14671121628,0,61995776,0,61995776,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 105424369, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70016158, 126100166, 122531294, 167541201, 182896826],[3820954, 3820954, 3820954, 3820954, 3820954, 3820954, 3820954, 4930607, 3399200, 3399200, 3742779, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5733896, 3097881, 3197804, 2278838, 2080039]⟩,
⟨54848,93887139874,17100042525,0,61995776,0,61995776,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 110799770, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 71732114, 126100166, 122531294, 167874025, 182896826],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 4459265, 3398094, 3398094, 3555880, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5597300, 3097881, 3197804, 2273295, 2080039]⟩,
⟨50132,94150473839,14303607600,0,61995776,0,61995776,[108868586, 108868586, 108868586, 108868586, 108868586, 108868586, 108868586, 84899308, 120895743, 120895743, 107960495, 98708807, 185412488, 185412488, 185412488, 185412488, 98708807, 98708807, 98708807, 98708807, 70825750, 127296910, 127296910, 167698228, 183926578],[3623026, 3623026, 3623026, 3623026, 3623026, 3623026, 3623026, 4698492, 3243597, 3243597, 3654600, 4015499, 2049656, 2049656, 2049656, 2049656, 4015499, 4015499, 4015499, 4015499, 5669450, 3064374, 3064374, 2276223, 2067602]⟩,
⟨45067,93887139874,13881537132,0,61995776,0,61995776,[110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 86226384, 115377671, 115377671, 108822855, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 71101036, 126100166, 122531294, 167751622, 182896826],[3557321, 3557321, 3557321, 3557321, 3557321, 3557321, 3557321, 4619566, 3398094, 3398094, 3624616, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5647536, 3097881, 3197804, 2275333, 2080039]⟩]
private theorem success : checkAll pk2_13_13_5_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_13_5_0 lg mn ≤ 105192106945400385 := by decide +kernel
theorem cert : Cert pk2_13_13_5_0 ![5000000000000,1490000000000,0,0] 105192106945400385 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_13_5_0 105192106945400385 ≤ 107538547391061362 := by decide +kernel
end pk2_13_13_5_0_v

namespace pk2_13_13_9_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487318132587,0,0,378820374],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,68121618],
![0,690724517,0,0],
![0,0,0,0],
![0,0,0,0],
![399529043005,56874316879,0,723316423],
![0,0,5628599433,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2572847332752,310585875938,80487713158,339394789],
![7447650968460,210912818748,0,1095849842],
![969940880386,804676036120,0,0],
![42659272925277,0,34185105848,0],
![18005194100537,0,25021336922,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1281212266820,106291123172,18831971039,560158339]
  | some i => match i.val with
    | 1 => ![440467389573,121053098501,18861978427,406673145]
    | 3 => ![415725016996,121225540310,18861978427,431240375]
    | 4 => ![415725016996,121225540310,18861978427,431240375]
    | 5 => ![1429347381240,106291123172,18831971039,499703770]
    | 7 => ![1448792190340,106291123172,18831971039,492692835]
    | 9 => ![1329850939900,106291123172,18831971039,539799755]
    | 10 => ![1564293065260,106291123172,18831971039,466245237]
    | 12 => ![1379338349583,107211445096,21745109427,519355312]
    | 13 => ![1850476558020,106387238698,18831971039,466245237]
    | 15 => ![1485476948940,106291123172,18831971039,480328027]
    | 16 => ![1651501221520,108190058665,19881814739,431423200]
    | 17 => ![1604608227820,107020312526,19317299639,442314832]
    | 18 => ![1736394749583,109913170488,24992015779,411705704]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2863339,100334165,3946792,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 64753350, 78418656, 107964386, 107964386, 107964386, 107964386, 78418656, 78418656, 78418656, 78418656, 60738826, 114243557, 123759296, 166063633, 182393695],[5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5765058, 5307384, 5307384, 6219425, 5103176, 3654464, 3654464, 3654464, 3654464, 5103176, 5103176, 5103176, 5103176, 6644448, 3436142, 3163422, 2303443, 2086116]⟩,
⟨66736,121052318498,18860902715,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956849, 105951815, 105951815, 105951815, 105951815, 76956849, 76956849, 76956849, 76956849, 60353500, 113994462, 123759296, 165988896, 182393695],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 6343344, 5204292, 3724440, 3724440, 3724440, 3724440, 5204292, 5204292, 5204292, 5204292, 6688871, 3444803, 3163422, 2304688, 2086116]⟩,
⟨66736,121052318498,18860902715,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 113994462, 123759296, 165988896, 182393695],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 6343344, 5204292, 3724440, 3724440, 3724440, 3724440, 5204292, 5204292, 5204292, 5204292, 6688871, 3444803, 3163422, 2304688, 2086116]⟩,
⟨53888,106260227800,13798329907,0,61995776,0,61995776,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 89222161, 87986220, 148761661, 148761661, 148761661, 148761661, 87986220, 87986220, 87986220, 87986220, 68549854, 119293005, 123759296, 167578651, 182393695],[3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3677275, 3373284, 3373284, 4461612, 4524036, 2591566, 2591566, 2591566, 2591566, 4524036, 4524036, 4524036, 4524036, 5865235, 3288471, 3163422, 2278214, 2086116]⟩,
⟨49888,106260227800,11676384022,0,61995776,0,61995776,[117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 108768140, 117845422, 117845422, 90170781, 87986220, 150343311, 150343311, 150343311, 150343311, 87986220, 87986220, 87986220, 87986220, 68852676, 119488765, 123759296, 167637386, 182393695],[3329001, 3329001, 3329001, 3329001, 3329001, 3329001, 3329001, 3626518, 3329001, 3329001, 4413700, 4524036, 2565228, 2565228, 2565228, 2565228, 4524036, 4524036, 4524036, 4524036, 5837749, 3282990, 3163422, 2277236, 2086116]⟩,
⟨53272,106260227800,14771266645,0,61995776,0,61995776,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 84368205, 87986220, 140668575, 140668575, 140668575, 140668575, 87986220, 87986220, 87986220, 87986220, 67000355, 118291330, 123759296, 167278112, 182393695],[3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3967740, 3647291, 3647291, 4730079, 4524036, 2759647, 2759647, 2759647, 2759647, 4524036, 4524036, 4524036, 4524036, 6005876, 3316516, 3163422, 2283219, 2086116]⟩,
⟨58946,106260227800,17373921911,0,61995776,0,61995776,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 109283336, 127240336, 127240336, 95805530, 87986220, 159738225, 159738225, 159738225, 159738225, 87986220, 87986220, 87986220, 87986220, 70651422, 120651566, 123759296, 167986268, 182393695],[3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3608605, 3065958, 3065958, 4138227, 4524036, 2408778, 2408778, 2408778, 2408778, 4524036, 4524036, 4524036, 4524036, 5683327, 3250433, 3163422, 2271426, 2086116]⟩,
⟨51784,107182871207,11970633882,0,61995776,0,61995776,[112196002, 112196002, 112196002, 112196002, 112196002, 112196002, 112196002, 103553878, 112196002, 112196002, 86782452, 94698049, 144693891, 144693891, 144693891, 144693891, 94698049, 94698049, 94698049, 94698049, 67771040, 118789540, 127194955, 167427593, 183584433],[3507334, 3507334, 3507334, 3507334, 3507334, 3507334, 3507334, 3810688, 3507334, 3507334, 4586494, 4185042, 2671253, 2671253, 2671253, 2671253, 4185042, 4185042, 4185042, 4185042, 5935924, 3302567, 3067229, 2280729, 2071735]⟩,
⟨46746,106260227800,9622799577,0,61995776,0,61995776,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 109283336, 127240336, 127240336, 109767061, 87986220, 165271414, 165271414, 165271414, 165271414, 87986220, 87986220, 87986220, 87986220, 75108275, 123532705, 123759296, 168850714, 182393695],[3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3608605, 3065958, 3065958, 3591787, 4524036, 2316635, 2316635, 2316635, 2316635, 4524036, 4524036, 4524036, 4524036, 5332163, 3169766, 3163422, 2257031, 2086116]⟩,
⟨49416,106260227800,11504899375,0,61995776,0,61995776,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 109283336, 120829392, 120829392, 91960464, 87986220, 153327281, 153327281, 153327281, 153327281, 87986220, 87986220, 87986220, 87986220, 69423985, 119858089, 123759296, 167748196, 182393695],[3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3608605, 3245455, 3245455, 4323309, 4524036, 2515537, 2515537, 2515537, 2515537, 4524036, 4524036, 4524036, 4524036, 5785893, 3272649, 3163422, 2275391, 2086116]⟩,
⟨48940,108173087259,11701783050,0,61995776,0,61995776,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 100059992, 91762637, 166831765, 166831765, 166831765, 166831765, 91762637, 91762637, 91762637, 91762637, 72009548, 121529528, 124997319, 168249689, 183560188],[2898754, 2898754, 2898754, 2898754, 2898754, 2898754, 2898754, 3157060, 2898754, 2898754, 3958382, 4333301, 2290652, 2290652, 2290652, 2290652, 4333301, 4333301, 4333301, 4333301, 5575216, 3225852, 3128759, 2267039, 2072027]⟩,
⟨54848,107002290169,14178272569,0,61995776,0,61995776,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519584, 116942536, 130519585, 130519585, 97772310, 89732007, 163017473, 163017473, 163017473, 163017473, 89732007, 89732007, 89732007, 89732007, 71279265, 121057436, 124331617, 168108044, 182932949],[2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 3354280, 2982514, 2982514, 4055087, 4435861, 2354170, 2354170, 2354170, 2354170, 4435861, 4435861, 4435861, 4435861, 5633348, 3239070, 3147398, 2269398, 2079603]⟩,
⟨50132,109887339935,10871264753,0,61995776,0,61995776,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 104201542, 104301572, 173737043, 173737043, 173737043, 173737043, 104301572, 104301572, 104301572, 104301572, 73331629, 122384190, 131023854, 168506118, 184477074],[2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2986020, 2747117, 2747117, 3785296, 3781818, 2190669, 2190669, 2190669, 2190669, 3781818, 3781818, 3781818, 3781818, 5469974, 3201923, 2971440, 2262769, 2060953]⟩,
⟨45067,106260227800,11520359996,0,61995776,0,61995776,[104214393, 104214393, 104214393, 104214393, 104214393, 104214393, 104214393, 96187069, 104214393, 104214393, 81995356, 87986220, 136712282, 136712282, 136712282, 136712282, 87986220, 87986220, 87986220, 87986220, 66242885, 117801663, 123759296, 167131194, 182393695],[3784849, 3784849, 3784849, 3784849, 3784849, 3784849, 3784849, 4122098, 3784849, 3784849, 4871201, 4524036, 2846525, 2846525, 2846525, 2846525, 4524036, 4524036, 4524036, 4524036, 6074629, 3330226, 3163422, 2285665, 2086116]⟩]
private theorem success : checkAll pk2_13_13_9_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_13_9_0 lg mn ≤ 108778810919693290 := by decide +kernel
theorem cert : Cert pk2_13_13_9_0 ![5000000000000,1490000000000,0,0] 108778810919693290 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_13_9_0 108778810919693290 ≤ 111125251365354267 := by decide +kernel
end pk2_13_13_9_0_v

namespace pk2_13_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754153824421,0,0,325053333],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1270118630860,92562400472,8943797268,610413590],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1837642941657,242756331414,0,1496290142],
![8992943482884,241780863286,81518517089,0],
![41810948439615,0,0,0],
![0,565753516690,30009266584,0],
![18052455836401,233824345179,24305431736,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1812443504084,113439185898,19830531623,473218255]
  | some i => match i.val with
    | 1 => ![440467644162,116934629658,19860538839,406651362]
    | 3 => ![440467644162,116934629658,19860538839,406651362]
    | 4 => ![440467644162,116934629658,19860538839,406651362]
    | 5 => ![1873480705224,113857086386,19830531623,456117151]
    | 7 => ![1889593395424,113993167271,19830531623,451602855]
    | 9 => ![1726134268583,113439185898,21739287837,497399827]
    | 10 => ![2050184311284,116196620658,20516102123,424811864]
    | 12 => ![1986492671064,115371367638,23134698973,429083471]
    | 13 => ![2457624157064,114062393093,19830531623,449552752]
    | 15 => ![1967954966364,115005594707,19830531623,449552752]
    | 16 => ![2274882678724,119990125844,22764302749,371105063]
    | 17 => ![2124119610024,117267489767,21255952523,399694708]
    | 18 => ![2448001567104,123416309324,28570178845,342256755]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 133850054, 130061845, 166454040, 182896826],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 2909379, 2992566, 2296942, 2080039]⟩,
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 133850054, 130061845, 166454040, 182896826],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 2909379, 2992566, 2296942, 2080039]⟩,
⟨66736,116627685582,19859463127,135946601,2863339,100334165,3946792,[80772199, 80772199, 80772199, 80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 80772199, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 133850054, 130061845, 166454040, 182896826],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 2909379, 2992566, 2296942, 2080039]⟩,
⟨53888,113838701985,12117164022,0,61995776,0,61995776,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672093, 153361249, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77574937, 133850055, 130061845, 168504603, 182896826],[3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 2514971, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5161538, 2909378, 2992566, 2262794, 2080039]⟩,
⟨49888,113974958739,10005001930,0,61995776,0,61995776,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 154147314, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77825867, 133850055, 130061845, 168553273, 182896826],[3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 2501881, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5144180, 2909378, 2992566, 2261984, 2080039]⟩,
⟨53272,113322542962,13282439455,0,61995776,0,61995776,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 146172903, 105235633, 202586354, 202586354, 202586354, 202586354, 105235633, 105235633, 105235633, 105235633, 75280246, 133850054, 132313092, 168059528, 184225608],[3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 2638775, 3749341, 1842234, 1842234, 1842234, 1842234, 3749341, 3749341, 3749341, 3749341, 5320267, 2909379, 2943129, 2270206, 2063991]⟩,
⟨58946,116179877941,15178617587,0,61995776,0,61995776,[138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619601, 138619601, 138619601, 138619600, 161981780, 105969418, 199050663, 199050663, 199050663, 199050663, 105969418, 105969418, 105969418, 105969418, 80326816, 134682058, 130870301, 169038354, 183658571],[2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2371417, 3723828, 1884938, 1884938, 1884938, 1884938, 3723828, 3723828, 3723828, 3723828, 4971183, 2891108, 2974812, 2253906, 2070839]⟩,
⟨51784,115256802047,10169167916,0,61995776,0,61995776,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 158874566, 115389913, 216745918, 216745918, 216745918, 216745918, 115389913, 115389913, 115389913, 115389913, 79334919, 136209941, 133958624, 168845967, 184876504],[2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2423160, 3397751, 1724334, 1724334, 1724334, 1724334, 3397751, 3397751, 3397751, 3397751, 5039795, 2857557, 2906994, 2257110, 2056129]⟩,
⟨46746,114044285285,7944632776,0,61995776,0,61995776,[128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 181858836, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 86672045, 133850055, 130061845, 170269067, 182896826],[3035846, 3035846, 3035846, 3035846, 3035846, 3035846, 3035846, 3035846, 3035846, 3035846, 2092576, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 4593061, 2909378, 2992566, 2233411, 2080039]⟩,
⟨49416,114988134672,9624916087,0,61995776,0,61995776,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 157970190, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 79046221, 133850055, 130061845, 168789972, 182896826],[2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2438220, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5059765, 2909378, 2992566, 2258042, 2080039]⟩,
⟨48940,119975162320,9246821416,0,61995776,0,61995776,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 172943736, 114057551, 214243237, 214243237, 214243237, 214243237, 114057551, 114057551, 114057551, 114057551, 83826133, 137410821, 133521836, 169717078, 185597479],[2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2200250, 3442610, 1744943, 1744943, 1744943, 1744943, 3442610, 3442610, 3442610, 3442610, 4762318, 2831186, 2916586, 2242603, 2047422]⟩,
⟨54848,117251410459,11894991701,0,61995776,0,61995776,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 165588722, 108630752, 204049655, 170456466, 204049655, 202924354, 108630752, 108630752, 108630752, 108630752, 81478237, 135579935, 131742767, 169261683, 184480627],[2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2311351, 3631295, 1828885, 2230291, 1828885, 1838152, 3631295, 3631295, 3631295, 3631295, 4901956, 2871391, 2955654, 2250187, 2060911]⟩,
⟨50132,123402504521,7923493690,0,61995776,0,61995776,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 181389383, 134941997, 251394156, 251394156, 251394156, 251394156, 134941997, 134941997, 134941997, 134941997, 86522185, 144456787, 140368388, 170240001, 186030276],[2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2098246, 2885400, 1441261, 1441261, 1441261, 1441261, 2885400, 2885400, 2885400, 2885400, 4601973, 2676460, 2766239, 2233895, 2042194]⟩,
⟨51867,113322542962,15135133252,0,61995776,0,61995776,[122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 150383529, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 76624378, 133850054, 130061845, 168320234, 182896826],[3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 2564558, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5227290, 2909379, 2992566, 2265865, 2080039]⟩]
private theorem success : checkAll pk2_13_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_1_0_0 lg mn ≤ 119460034732148728 := by decide +kernel
theorem cert : Cert pk2_13_1_0_0 ![5000000000000,1490000000000,0,0] 119460034732148728 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_1_0_0 119460034732148728 ≤ 121835076186826175 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![165988811484,0,0,511247368],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112502033677,18307969505,0,192271513],
![0,0,0,0],
![0,0,0,0],
![1605823504520,98524436927,3629413081,488096516],
![0,0,3584509064,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1977601047257,222854002078,0,311326468],
![8992943482885,258419454756,85391301728,864543220],
![41810948439615,0,0,125890895],
![0,566697778719,54314698319,0],
![18052455836401,232880083150,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1037840455645,116138680058,19047574644,526293156]
  | some i => match i.val with
    | 1 => ![440467644161,126123722824,17717629323,408005147]
    | 3 => ![440467644161,126123722824,17717629323,408005147]
    | 4 => ![440467644161,126123722824,17717629323,408005147]
    | 5 => ![972853649906,92432917804,17687622108,561241107]
    | 7 => ![1063118055645,93695090314,18957596881,527676244]
    | 9 => ![917749043966,92620903995,17711864601,598022363]
    | 10 => ![1064830855645,95648379137,19723634728,511445524]
    | 12 => ![849604455645,94769060390,21172024225,648316611]
    | 13 => ![1234028870266,92432917804,17687622108,555571204]
    | 15 => ![995484911506,92432917804,17687622108,555571204]
    | 16 => ![937366666386,92472249835,17687622108,584901423]
    | 17 => ![1076556539606,93899995019,17687622108,555571204]
    | 18 => ![1044082864206,93260299774,21240663041,522809019]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126122942821,17716553611,135946600,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002779, 133850055, 130061845, 166454040, 182896826],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 3464950, 4642031, 2267018, 2267018, 2267018, 2267018, 4642031, 4642031, 4642031, 4642031, 6005656, 2909378, 2992566, 2296942, 2080039]⟩,
⟨66736,126122942821,17716553611,135946601,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002779, 133850054, 130061845, 166454040, 182896826],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 3464950, 4642031, 2267018, 2267018, 2267018, 2267018, 4642031, 4642031, 4642031, 4642031, 6005656, 2909379, 2992566, 2296942, 2080039]⟩,
⟨66736,126122942821,17716553611,135946600,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002779, 133850054, 130061845, 166454040, 182896826],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 3464950, 4642031, 2267018, 2267018, 2267018, 2267018, 4642031, 4642031, 4642031, 4642031, 6005656, 2909379, 2992566, 2296942, 2080039]⟩,
⟨53888,92316274869,16891577625,0,61995776,0,61995776,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 116031130, 116031130, 131289819, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 72708836, 133850054, 130061845, 167560780, 182896826],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 4901665, 3379798, 3379798, 2965600, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5519550, 2909379, 2992566, 2278512, 2080039]⟩,
⟨49888,93579830310,14423568526,0,61995776,0,61995776,[113653766, 113653766, 113653766, 113653766, 113653766, 113653766, 113653766, 88259712, 125680923, 125680923, 135693378, 94141793, 176833908, 176833908, 176833908, 176833908, 94141793, 94141793, 94141793, 94141793, 74114557, 135391651, 131559812, 167833432, 184038480],[3456649, 3456649, 3456649, 3456649, 3456649, 3456649, 3456649, 4510222, 3109620, 3109620, 2868900, 4213137, 2153266, 2153266, 2153266, 2153266, 4213137, 4213137, 4213137, 4213137, 5407650, 2875526, 2959671, 2273971, 2066251]⟩,
⟨53272,92316274869,17710831899,0,61995776,0,61995776,[98112947, 98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 128601524, 89572457, 168250965, 168250965, 168250965, 168250965, 89572457, 89572457, 89572457, 89572457, 71850668, 133850054, 130061845, 167394331, 182896826],[4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 5177364, 3578816, 3578816, 3027847, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5587863, 2909379, 2992566, 2281283, 2080039]⟩,
⟨58946,95647599134,19722588372,0,61995776,0,61995776,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 135776939, 96800496, 181827958, 181827958, 181827958, 181827958, 96800496, 96800496, 96800496, 96800496, 74141231, 136288641, 132431415, 167838606, 184042762],[3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 4503728, 3104493, 3104493, 2867065, 4096167, 2092949, 2092949, 2092949, 2092949, 4096167, 4096167, 4096167, 4096167, 5405527, 2855828, 2940531, 2273885, 2066199]⟩,
⟨51784,94622174731,14773192841,0,61995776,0,61995776,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 125277070, 94827526, 191796257, 191796257, 191796257, 191796257, 94827526, 94827526, 94827526, 94827526, 70789423, 136297936, 134171165, 167188493, 183504696],[4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 5557653, 3840230, 3840230, 3120927, 4179569, 1972554, 1972554, 1972554, 1972554, 4179569, 4179569, 4179569, 4179569, 5672341, 2855624, 2902327, 2284711, 2072698]⟩,
⟨46746,92316274869,12628979700,0,61995776,0,61995776,[107746534, 107746534, 107746534, 107746534, 107746534, 107746534, 107746534, 101090861, 119508248, 119508248, 144031309, 89572457, 168250965, 168250965, 168250965, 168250965, 89572457, 89572457, 89572457, 89572457, 76776223, 133850054, 130061845, 168349686, 182896826],[3662039, 3662039, 3662039, 3662039, 3662039, 3662039, 3662039, 3914805, 3282444, 3282444, 2685803, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5216787, 2909379, 2992566, 2265374, 2080039]⟩,
⟨49416,92316274869,14508414291,0,61995776,0,61995776,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 118450550, 118450550, 132393890, 89572457, 168250965, 168250965, 168250965, 168250965, 89572457, 89572457, 89572457, 89572457, 73061282, 133850054, 130061845, 167629140, 182896826],[3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 4800617, 3312058, 3312058, 2941355, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5491494, 2909379, 2992566, 2277373, 2080039]⟩,
⟨48940,92316274869,15000174719,0,61995776,0,61995776,[100210199, 100210199, 100210199, 100210199, 100210199, 100210199, 100210199, 78818937, 112237357, 112237357, 129558579, 89572457, 168250965, 168250965, 168250965, 168250965, 89572457, 89572457, 89572457, 89572457, 72156183, 133850054, 130061845, 167453588, 182896826],[3952032, 3952032, 3952032, 3952032, 3952032, 3952032, 3952032, 5075487, 3505896, 3505896, 3003617, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5563543, 2909379, 2992566, 2280297, 2080039]⟩,
⟨54848,93887139874,17100042525,0,61995776,0,61995776,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 119508248, 119508248, 136348997, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 74323846, 133850054, 130061845, 167874025, 182896826],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 4459265, 3282444, 3282444, 2854503, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5390990, 2909379, 2992566, 2273295, 2080039]⟩,
⟨50132,93144553019,14523007391,0,61995776,0,61995776,[111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 86830657, 123645964, 123645964, 134764751, 102009153, 192260030, 192260030, 192260030, 192260030, 102009153, 102009153, 102009153, 102009153, 73818117, 134860592, 134252107, 167775935, 183990892],[3527403, 3527403, 3527403, 3527403, 3527403, 3527403, 3527403, 4583627, 3166595, 3166595, 2889292, 3875987, 1966953, 1966953, 1966953, 1966953, 3875987, 3875987, 3875987, 3875987, 5431248, 2887188, 2900550, 2274929, 2066825]⟩,
⟨57995,116137900055,19046487375,0,61995776,0,61995776,[110951457, 110951457, 110951457, 110951457, 110951457, 110951457, 110951457, 86362010, 122978615, 122978615, 134460215, 94368302, 177259378, 177259378, 177259378, 177259378, 94368302, 94368302, 94368302, 94368302, 73720902, 135468070, 131634068, 167757079, 183975286],[3550606, 3550606, 3550606, 3550606, 3550606, 3550606, 3550606, 4611500, 3185280, 3185280, 2895980, 4201697, 2148127, 2148127, 2148127, 2148127, 4201697, 4201697, 4201697, 4201697, 5438986, 2873848, 2958040, 2275243, 2067014]⟩]
private theorem success : checkAll pk2_13_4_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_4_4_0 lg mn ≤ 110264740919676729 := by decide +kernel
theorem cert : Cert pk2_13_4_4_0 ![5000000000000,1490000000000,0,0] 110264740919676729 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_4_4_0 110264740919676729 ≤ 112711613105195540 := by decide +kernel
end pk2_13_4_4_0_v

namespace pk2_13_5_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487318132587,0,0,378820374],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,68121618],
![0,2832716998,0,0],
![0,0,0,0],
![0,0,0,0],
![1497439715916,26662077778,3274801440,0],
![0,73261725125,5602854605,574663408],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1901900098776,483954037403,0,343512596],
![8992943482884,0,82583218724,958175803],
![41810948439615,0,0,140311248],
![0,565724008637,54314698319,0],
![18052455836401,233853853232,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1394321880689,103828223766,18831971212,512814471]
  | some i => match i.val with
    | 1 => ![440467374902,121053098501,18861978427,406673145]
    | 3 => ![415725093821,121053098501,18861978427,431240375]
    | 4 => ![415725093821,121053098501,18861978427,431240375]
    | 5 => ![1429347366569,104137327143,18831971212,499246719]
    | 7 => ![1448792175669,104181321455,18831971212,498311063]
    | 9 => ![1329850925229,104113296439,18831971212,539799755]
    | 10 => ![1564293050589,106275429295,18831971212,462188682]
    | 12 => ![1446249303809,104504422896,20935905649,493549903]
    | 13 => ![1850476543349,103929396850,18831971212,503765455]
    | 15 => ![1485476934269,105026666597,18831971212,480328027]
    | 16 => ![1651501206849,108043241379,19881814912,429860567]
    | 17 => ![1604608213149,107017083970,19317299812,442257479]
    | 18 => ![1736394826408,109949360676,24992015153,406574003]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2863339,100334165,3946792,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 118315194, 89557786, 187224499, 187224499, 187224499, 187224499, 89557786, 89557786, 89557786, 89557786, 67388104, 133850054, 130061845, 166528777, 182896826],[5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5765058, 5307384, 5307384, 3315848, 4444661, 2027771, 2027771, 2027771, 2027771, 4444661, 4444661, 4444661, 4444661, 5970682, 2909379, 2992566, 2295697, 2080039]⟩,
⟨66736,121052318498,18860902715,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 117108122, 88644102, 187224499, 187224499, 187224499, 187224499, 88644102, 88644102, 88644102, 88644102, 67002779, 133850054, 130061845, 166454040, 182896826],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 3349644, 4490808, 2027771, 2027771, 2027771, 2027771, 4490808, 4490808, 4490808, 4490808, 6005656, 2909379, 2992566, 2296942, 2080039]⟩,
⟨66736,121052318498,18860902715,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 117108122, 88644102, 187224499, 187224499, 187224499, 187224499, 88644102, 88644102, 88644102, 88644102, 67002779, 133850054, 130061845, 166454040, 182896826],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 3349644, 4490808, 2027771, 2027771, 2027771, 2027771, 4490808, 4490808, 4490808, 4490808, 6005656, 2909379, 2992566, 2296942, 2080039]⟩,
⟨53888,104120602478,14272972297,0,61995776,0,61995776,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 142784005, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 75199132, 133850054, 130061845, 168043795, 182896826],[3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3677275, 3373284, 3373284, 2713193, 3974721, 2027771, 2027771, 2027771, 2027771, 3974721, 3974721, 3974721, 3974721, 5325878, 2909379, 2992566, 2270468, 2080039]⟩,
⟨49888,104164620824,12130393371,0,61995776,0,61995776,[116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 108768140, 117845422, 117845422, 143732625, 99673475, 187224499, 187224499, 187224499, 187224499, 99673475, 99673475, 99673475, 99673475, 75501954, 133850054, 130061845, 168102530, 182896826],[3366962, 3366962, 3366962, 3366962, 3366962, 3366962, 3366962, 3626518, 3329001, 3329001, 2692362, 3974721, 2027771, 2027771, 2027771, 2027771, 3974721, 3974721, 3974721, 3974721, 5304931, 2909379, 2992566, 2269490, 2080039]⟩,
⟨53272,103809270410,15287960098,0,61995776,0,61995776,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 137930049, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 73649633, 133850054, 130061845, 167743256, 182896826],[3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3967740, 3647291, 3647291, 2819784, 3974721, 2027771, 2027771, 2027771, 2027771, 3974721, 3974721, 3974721, 3974721, 5444660, 2909379, 2992566, 2275473, 2080039]⟩,
⟨58946,106260227800,17373921911,0,61995776,0,61995776,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 117439392, 127240336, 127240336, 149367373, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673475, 99673474, 99673474, 77300700, 133850054, 130061845, 168451412, 182896826],[3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3340369, 3065958, 3065958, 2581480, 3974721, 2027771, 2027771, 2027771, 2027771, 3974721, 3974721, 3974721, 3974721, 5180507, 2909379, 2992566, 2263680, 2080039]⟩,
⟨51784,104388589030,12594097761,0,61995776,0,61995776,[117638579, 117638579, 117638579, 117638579, 117638579, 117638579, 117638579, 108577229, 117638579, 117638579, 143608567, 107242667, 201442306, 201442306, 201442306, 201442306, 107242667, 107242667, 107242667, 107242667, 75462352, 134676036, 132543255, 168094849, 184254841],[3334792, 3334792, 3334792, 3334792, 3334792, 3334792, 3334792, 3633156, 3334792, 3334792, 2695086, 3679558, 1856052, 1856052, 1856052, 1856052, 3679558, 3679558, 3679558, 3679558, 5307670, 2891240, 2938075, 2269618, 2063638]⟩,
⟨46746,103908040080,10129908286,0,61995776,0,61995776,[115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 106519812, 127240336, 127240336, 149367373, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 81757553, 133850054, 130061845, 169315858, 182896826],[3403816, 3403816, 3403816, 3403816, 3403816, 3403816, 3403816, 3704691, 3065958, 3065958, 2581480, 3974721, 2027771, 2027771, 2027771, 2027771, 3974721, 3974721, 3974721, 3974721, 4885344, 2909379, 2992566, 2249285, 2080039]⟩,
⟨49416,105010563687,11774075901,0,61995776,0,61995776,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 111522264, 120829392, 120829392, 145522308, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 76073263, 133850054, 130061845, 168213340, 182896826],[3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3530760, 3245455, 3245455, 2653061, 3974721, 2027771, 2027771, 2027771, 2027771, 3974721, 3974721, 3974721, 3974721, 5265412, 2909379, 2992566, 2267645, 2080039]⟩,
⟨48940,108028863112,11731783261,0,61995776,0,61995776,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 153621836, 103449891, 194318038, 194318038, 194318038, 194318038, 103449891, 103449891, 103449891, 103449891, 78658826, 135124137, 131299869, 168714833, 184063319],[2898754, 2898754, 2898754, 2898754, 2898754, 2898754, 2898754, 3157060, 2898754, 2898754, 2510632, 3815084, 1942097, 1942097, 1942097, 1942097, 3815084, 3815084, 3815084, 3815084, 5086562, 2881400, 2965379, 2259293, 2065951]⟩,
⟨54848,107002290169,14178272569,0,61995776,0,61995776,[130519584, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 120466049, 130519585, 130519585, 151334154, 101419261, 190503747, 190503747, 190503747, 190503747, 101419261, 101419261, 101419261, 101419261, 77928543, 134439046, 130634167, 168573188, 183436080],[2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 3255628, 2982514, 2982514, 2548728, 3900923, 1988165, 1988165, 1988165, 1988165, 3900923, 3900923, 3900923, 3900923, 5137078, 2896445, 2979998, 2261652, 2073526]⟩,
⟨50132,109887339935,10871264753,0,61995776,0,61995776,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 157763386, 119417795, 228848452, 228848452, 228848452, 228848452, 119417795, 119417795, 119417795, 119417795, 79980907, 141326201, 137326403, 168971262, 184980205],[2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2986020, 2747117, 2747117, 2441664, 3284977, 1624672, 1624672, 1624672, 1624672, 3284977, 3284977, 3284977, 3284977, 4995111, 2745206, 2833040, 2255023, 2054877]⟩,
⟨51867,103711580830,16957365854,0,61995776,0,61995776,[113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 103936882, 113414793, 113414793, 141075285, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 74653668, 133850054, 130061845, 167937997, 182896826],[3464958, 3464958, 3464958, 3464958, 3464958, 3464958, 3464958, 3794498, 3464958, 3464958, 2750716, 3974721, 2027771, 2027771, 2027771, 2027771, 3974721, 3974721, 3974721, 3974721, 5364735, 2909379, 2992566, 2272230, 2080039]⟩]
private theorem success : checkAll pk2_13_5_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_5_0_0 lg mn ≤ 113589084404430757 := by decide +kernel
theorem cert : Cert pk2_13_5_0_0 ![5000000000000,1490000000000,0,0] 113589084404430757 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_5_0_0 113589084404430757 ≤ 115964125859108204 := by decide +kernel
end pk2_13_5_0_0_v

namespace pk2_13_5_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![165988811485,0,0,511247368],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112502033677,15408121839,0,730923745],
![0,0,0,0],
![0,0,0,0],
![1605823504520,23372168728,4246015888,0],
![0,76481250860,3579231573,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1977601047257,481273456833,0,263179340],
![8992943482884,0,85391301728,898269995],
![0,0,0,140311248],
![41810948439615,566317980910,28429515271,0],
![18052455836401,233259880960,25885183049,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![960284625947,102964517903,17100209986,569573063]
  | some i => match i.val with
    | 1 => ![440467644161,128832512484,17106304006,408005147]
    | 3 => ![440467644161,128832512484,17106304006,408005147]
    | 4 => ![440467644161,128832512484,17106304006,408005147]
    | 5 => ![972853649907,94153546550,17076296791,561241107]
    | 7 => ![1047918055646,95279979240,18360381565,519946591]
    | 9 => ![917749043967,95243934484,17100539285,598022363]
    | 10 => ![1064830855646,99418893596,18889187285,510642423]
    | 12 => ![849604455646,97551878829,20530263341,648316611]
    | 13 => ![1234759519687,94003782810,17076296791,505015488]
    | 15 => ![995484911507,94003782810,17076296791,548791199]
    | 16 => ![966371826167,94202735110,17076296791,565501879]
    | 17 => ![1076556539607,94003782810,17101068729,505015488]
    | 18 => ![1025092055646,94003782810,20338364977,532503651]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2863339,100334165,3946792,[64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 53975814, 76861004, 76861004, 113415033, 85848647, 168250965, 168250965, 168250965, 168250965, 85848647, 85848647, 85848647, 85848647, 67002779, 133850054, 130061845, 166454040, 182896826],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502177, 5210922, 5210922, 3464950, 4642031, 2267018, 2267018, 2267018, 2267018, 4642031, 4642031, 4642031, 4642031, 6005656, 2909379, 2992566, 2296942, 2080039]⟩,
⟨66736,128831732481,17105228294,135946600,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002779, 133850054, 130061845, 166454040, 182896826],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 3464950, 4642031, 2267018, 2267018, 2267018, 2267018, 4642031, 4642031, 4642031, 4642031, 6005656, 2909379, 2992566, 2296942, 2080039]⟩,
⟨66736,128831732481,17105228294,135946600,2863339,100334165,3946792,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975814, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002779, 133850054, 130061845, 166454040, 182896826],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502177, 5210922, 5210922, 3464950, 4642031, 2267018, 2267018, 2267018, 2267018, 4642031, 4642031, 4642031, 4642031, 6005656, 2909379, 2992566, 2296942, 2080039]⟩,
⟨53888,93887139874,16543105809,0,61995776,0,61995776,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 131289819, 89572457, 168250965, 168250965, 168250965, 168250965, 89572457, 89572457, 89572457, 89572457, 72708836, 133850054, 130061845, 167560780, 182896826],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 4901665, 3398094, 3398094, 2965600, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5519550, 2909379, 2992566, 2278512, 2080039]⟩,
⟨49888,95164730767,14080202793,0,61995776,0,61995776,[112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 87118573, 124055953, 124055953, 134951844, 94192549, 176929247, 176929247, 176929247, 176929247, 94192549, 94192549, 94192549, 94192549, 73877842, 135408775, 131576451, 167787519, 184000480],[3513148, 3513148, 3513148, 3513148, 3513148, 3513148, 3513148, 4567858, 3155116, 3155116, 2885184, 4210573, 2152114, 2152114, 2152114, 2152114, 4210573, 4210573, 4210573, 4210573, 5426493, 2875150, 2959306, 2274736, 2066710]⟩,
⟨53272,95216122534,17099506583,0,61995776,0,61995776,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 128601524, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 71850668, 133850054, 130061845, 167394331, 182896826],[4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 5177364, 3578816, 3578816, 3027847, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5587863, 2909379, 2992566, 2281283, 2080039]⟩,
⟨58946,99418113593,18888140929,0,61995776,0,61995776,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 135776939, 95997898, 180320376, 180320376, 180320376, 180320376, 95997898, 95997898, 95997898, 95997898, 74141231, 136017861, 132168299, 167838606, 184042762],[3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 4503728, 3104493, 3104493, 2867065, 4130095, 2111157, 2111157, 2111157, 2111157, 4130095, 4130095, 4130095, 4130095, 5405527, 2861775, 2946309, 2273885, 2066199]⟩,
⟨51784,97522022397,14126175052,0,61995776,0,61995776,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 125277070, 94827526, 191590608, 191590608, 191590608, 191590608, 94827526, 94827526, 94827526, 94827526, 70789423, 136297936, 134135274, 167188493, 183504696],[4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 5557653, 3840230, 3840230, 3120927, 4179569, 1975038, 1975038, 1975038, 1975038, 4179569, 4179569, 4179569, 4179569, 5672341, 2855624, 2903115, 2284711, 2072698]⟩,
⟨46746,93887139874,12290316541,0,61995776,0,61995776,[115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 101145736, 115377671, 115377671, 144066968, 89572457, 168250965, 168250965, 168250965, 168250965, 89572457, 89572457, 89572457, 89572457, 76787606, 133850054, 130061845, 168351893, 182896826],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3912485, 3398094, 3398094, 2685020, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5215999, 2909379, 2992566, 2265337, 2080039]⟩,
⟨49416,93887139874,14170051382,0,61995776,0,61995776,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 132393890, 89572457, 168250965, 168250965, 168250965, 168250965, 89572457, 89572457, 89572457, 89572457, 73061282, 133850054, 130061845, 167629140, 182896826],[3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 3708044, 4800617, 3398094, 3398094, 2941355, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5491494, 2909379, 2992566, 2277373, 2080039]⟩,
⟨48940,93898177097,14671121628,0,61995776,0,61995776,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 130973597, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 72607890, 133850054, 130061845, 167541201, 182896826],[3820954, 3820954, 3820954, 3820954, 3820954, 3820954, 3820954, 4930607, 3399200, 3399200, 2972544, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5527586, 2909379, 2992566, 2278838, 2080039]⟩,
⟨54848,93887139874,17100042525,0,61995776,0,61995776,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 136348997, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 74323846, 133850054, 130061845, 167874025, 182896826],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 4459265, 3398094, 3398094, 2854503, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5390990, 2909379, 2992566, 2273295, 2080039]⟩,
⟨50132,93887139874,14361042953,0,61995776,0,61995776,[109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 85404904, 121615707, 121615707, 133838269, 101307860, 190294493, 190294493, 190294493, 190294493, 101307860, 101307860, 101307860, 101307860, 73522362, 133850054, 133850054, 167718571, 183943415],[3597993, 3597993, 3597993, 3597993, 3597993, 3597993, 3597993, 4668422, 3223439, 3223439, 2909637, 3905632, 1990692, 1990692, 1990692, 1990692, 3905632, 3905632, 3905632, 3905632, 5454791, 2909379, 2909379, 2275884, 2067399]⟩,
⟨51867,102963737900,17099156421,0,61995776,0,61995776,[102660274, 102660273, 102660274, 102660274, 102660274, 102660274, 102660274, 80539507, 114687431, 114687431, 130676639, 89572457, 168250965, 168250965, 168250965, 168250965, 89572457, 89572457, 89572457, 89572457, 72513094, 133850054, 130061845, 167522814, 182896826],[3848462, 3848462, 3848462, 3848462, 3848462, 3848462, 3848462, 4957785, 3420709, 3420709, 2979065, 4443920, 2267018, 2267018, 2267018, 2267018, 4443920, 4443920, 4443920, 4443920, 5535132, 2909379, 2992566, 2279144, 2080039]⟩]
private theorem success : checkAll pk2_13_5_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_5_4_0 lg mn ≤ 107834445928633916 := by decide +kernel
theorem cert : Cert pk2_13_5_4_0 ![5000000000000,1490000000000,0,0] 107834445928633916 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_5_4_0 107834445928633916 ≤ 110209487383311363 := by decide +kernel
end pk2_13_5_4_0_v

namespace pk2_13_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754153824421,0,0,325053333],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![722160811492,73242454658,1917764646,26755096],
![0,0,5524695847,637311038],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2219180465841,274604489033,0,373000947],
![8389567403028,223530430626,76633946152,1235004081],
![42580744814655,0,0,0],
![0,571475737544,36395174296,0],
![18052455836401,232635348703,24305431736,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1935070114444,114635646413,19830531623,459364828]
  | some i => match i.val with
    | 1 => ![440467644162,117667006925,19860538839,406651362]
    | 3 => ![440467644162,117667006925,19860538839,406651362]
    | 4 => ![440467644162,117667006925,19860538839,406651362]
    | 5 => ![1873480705224,114635646413,19830531623,459364828]
    | 7 => ![1889593395424,114635646413,19830531623,459364828]
    | 9 => ![1726134268583,114635646413,21739288301,497818893]
    | 10 => ![2050184311284,116196620658,20516102123,430384440]
    | 12 => ![1961298268583,116402225423,23439395165,434619855]
    | 13 => ![2457624157064,114635646413,19830531623,459364828]
    | 15 => ![1967954966364,115005595246,19830531623,459364828]
    | 16 => ![2274882678724,119990125844,22764302365,371105063]
    | 17 => ![2124119610024,117267489767,21255952523,399761054]
    | 18 => ![2448001567104,123416309324,28570178461,342267459]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 126100166, 122531294, 166454040, 182896826],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3097881, 3197804, 2296942, 2080039]⟩,
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 126100166, 122531294, 166454040, 182896826],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3097881, 3197804, 2296942, 2080039]⟩,
⟨66736,116627685582,19859463127,135946601,2863339,100334165,3946792,[80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 126100166, 122531294, 166454040, 182896826],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3097881, 3197804, 2296942, 2080039]⟩,
⟨53888,114511539438,11967905564,0,61995776,0,61995776,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126628991, 98102844, 175499734, 175499734, 175499734, 175499734, 98102844, 98102844, 98102844, 98102844, 74983205, 126100166, 122531294, 168504603, 182896826],[3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3083075, 4041114, 2169379, 2169379, 2169379, 2169379, 4041114, 4041114, 4041114, 4041114, 5340814, 3097881, 3197804, 2262794, 2080039]⟩,
⟨49888,114511539438,9888752721,0,61995776,0,61995776,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127415056, 98102844, 176589170, 176589170, 176589170, 176589170, 98102844, 98102844, 98102844, 98102844, 75234135, 126100166, 122531294, 168553273, 182896826],[3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3061067, 4041114, 2156222, 2156222, 2156222, 2156222, 4041114, 4041114, 4041114, 4041114, 5323457, 3097881, 3197804, 2261984, 2080039]⟩,
⟨53272,114511539438,13031783651,0,61995776,0,61995776,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 119440646, 98102844, 165537144, 165537144, 165537144, 165537144, 98102845, 98102845, 98102845, 98102845, 72688514, 126100166, 124782541, 168059528, 184225608],[3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3284337, 4041114, 2312210, 2312210, 2312210, 2312210, 4041114, 4041114, 4041114, 4041114, 5521168, 3097881, 3134773, 2270206, 2063991]⟩,
⟨58946,116179877941,15178617587,0,61995776,0,61995776,[138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619601, 138619601, 138619601, 138619600, 135249522, 100568926, 187447242, 187447242, 187447242, 187447242, 100568926, 100568926, 100568926, 100568926, 77735084, 126932170, 123339750, 169038354, 183658571],[2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2878647, 3936868, 2025081, 2025081, 2025081, 2025081, 3936868, 3936868, 3936868, 3936868, 5150460, 3074587, 3175169, 2253906, 2070839]⟩,
⟨51784,116308955319,9934410107,0,61995776,0,61995776,[132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 130913186, 111085450, 181437355, 181437355, 181437355, 181437355, 111085450, 111085450, 111085450, 111085450, 76350822, 130480220, 126787384, 168769864, 184813518],[2936616, 2936616, 2936616, 2936616, 2936616, 2936616, 2936616, 2936616, 2936616, 2936616, 2973871, 3545947, 2097666, 2097666, 2097666, 2097666, 3545947, 3545947, 3545947, 3545947, 5246213, 2983378, 3078640, 2258377, 2056890]⟩,
⟨46746,114511539438,7843897342,0,61995776,0,61995776,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 146945236, 98102844, 184274262, 184274262, 184274262, 184274262, 98102844, 98102844, 98102844, 98102844, 84080313, 126100166, 122531294, 170269067, 182896826],[2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2621815, 4041114, 2063403, 2063403, 2063403, 2063403, 4041114, 4041114, 4041114, 4041114, 4747201, 3097881, 3197804, 2233411, 2080039]⟩,
⟨49416,114988134672,9624916087,0,61995776,0,61995776,[133059793, 133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 133059792, 131237933, 98102844, 181887434, 181887434, 181887434, 181887434, 98102844, 98102844, 98102844, 98102844, 76454489, 126100166, 122531294, 168789972, 182896826],[2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2966739, 4041114, 2092230, 2092230, 2092230, 2092230, 4041114, 4041114, 4041114, 4041114, 5239042, 3097881, 3197804, 2258042, 2080039]⟩,
⟨48940,119975162320,9246821416,0,61995776,0,61995776,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 146211478, 108657059, 202639816, 202639816, 202639816, 202639816, 108657059, 108657059, 108657059, 108657059, 81234401, 129660933, 125991284, 169717078, 185597479],[2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2637928, 3630381, 1841589, 1841589, 1841589, 1841589, 3630381, 3630381, 3630381, 3630381, 4916457, 3001370, 3100930, 2242603, 2047422]⟩,
⟨54848,117251410459,11894991701,0,61995776,0,61995776,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 138856464, 103230260, 192446234, 192446234, 192446234, 192446234, 103230260, 103230260, 103230260, 103230260, 78886505, 127830047, 124212215, 169261683, 184480627],[2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2799440, 3824368, 1964704, 1964704, 1964704, 1964704, 3824368, 3824368, 3824368, 3824368, 5070813, 3049448, 3150741, 2250187, 2060911]⟩,
⟨50132,123402504521,7923493690,0,61995776,0,61995776,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 154657125, 129541505, 214344946, 214344946, 214344946, 214344946, 129541505, 129541505, 129541505, 129541505, 83930453, 136706899, 132837836, 170240001, 186030276],[2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2493391, 3003992, 1744106, 1744106, 1744106, 1744106, 3003992, 3003992, 3003992, 3003992, 4756113, 2846644, 2931606, 2233895, 2042194]⟩,
⟨57995,114511539438,19353456226,0,61995776,0,61995776,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 129633641, 98102844, 179663987, 179663987, 179663987, 179663987, 98102844, 98102844, 98102844, 98102844, 75942360, 126100166, 122531294, 168690640, 182896826],[2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 3001969, 4041114, 2119085, 2119085, 2119085, 2119085, 4041114, 4041114, 4041114, 4041114, 5274467, 3097881, 3197804, 2259696, 2080039]⟩]
private theorem success : checkAll pk2_13_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_8_0_0 lg mn ≤ 118562029267064985 := by decide +kernel
theorem cert : Cert pk2_13_8_0_0 ![5000000000000,1490000000000,0,0] 118562029267064985 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_8_0_0 118562029267064985 ≤ 121008901452583796 := by decide +kernel
end pk2_13_8_0_0_v

namespace pk2_13_8_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754153824421,0,0,325053333],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![148113896892,49840202810,5694740656,177173157],
![0,0,0,560742910],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2532684236688,322735347441,80373755008,1478402317],
![7447650968461,198935943651,0,0],
![43629213805662,803976966663,0,0],
![0,0,34019806584,0],
![18005194100537,0,24235892701,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1935070129117,114541104052,19830531451,465992281]
  | some i => match i.val with
    | 1 => ![440467567339,116800908385,19860538839,406818909]
    | 3 => ![440467567339,116800907393,19860538839,406818909]
    | 4 => ![440467567339,116800907393,19860538839,406818909]
    | 5 => ![1873480719897,114541104052,19830531451,465992281]
    | 7 => ![1889593410097,114541104052,19830531451,465992281]
    | 9 => ![1726134191760,114541105044,21739287810,497399827]
    | 10 => ![2050184325957,116196620658,20516101951,431366269]
    | 12 => ![1986492991760,115285011238,23134698946,431704200]
    | 13 => ![2457624171737,114635014378,19830531451,465992281]
    | 15 => ![1967954981037,115005595246,19830531451,465992281]
    | 16 => ![2274882693397,119990125844,22764302722,371105063]
    | 17 => ![2124119624697,117267490306,21255953251,399738768]
    | 18 => ![2448001581777,123425223490,27075029314,342256755]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353501, 113994463, 124880455, 165988896, 182393695],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3444803, 3132031, 2304688, 2086116]⟩,
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 113994462, 124880455, 165988896, 182393695],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3444803, 3132031, 2304688, 2086116]⟩,
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 113994463, 124880455, 165988896, 182393695],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3444803, 3132031, 2304688, 2086116]⟩,
⟨53888,114511539438,11967905564,0,61995776,0,61995776,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 98623971, 91816082, 136686555, 136686555, 136686555, 136686555, 91816082, 91816082, 91816082, 91816082, 70925659, 120828847, 124880455, 168039459, 182393695],[3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 4019085, 4330601, 2847090, 2847090, 2847090, 2847090, 4330601, 4330601, 4330601, 4330601, 5661497, 3245470, 3132031, 2270540, 2086116]⟩,
⟨49888,114511539438,9888752721,0,61995776,0,61995776,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 99410035, 91816082, 137775991, 137775991, 137775991, 137775991, 91816082, 91816082, 91816082, 91816082, 71176589, 120991062, 124880455, 168088129, 182393695],[3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3985857, 4330601, 2823167, 2823167, 2823167, 2823167, 4330601, 4330601, 4330601, 4330601, 5641522, 3240928, 3132031, 2269730, 2086116]⟩,
⟨53272,114511539438,13031783651,0,61995776,0,61995776,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 91435625, 91816082, 126723965, 126723965, 126723965, 126723965, 91816083, 91816083, 91816083, 91816083, 68630968, 119345441, 127131702, 167594384, 183722477],[3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 4349817, 4330601, 3080416, 3080416, 3080416, 3080416, 4330601, 4330601, 4330601, 4330601, 5857872, 3287003, 3069000, 2277952, 2070067]⟩,
⟨58946,116179877941,15178617587,0,61995776,0,61995776,[138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619601, 138619601, 138619601, 138619601, 107244501, 94282164, 148634063, 148634063, 148634063, 148634063, 94282164, 94282164, 94282164, 94282164, 73677538, 122607803, 125688911, 168573210, 183155440],[2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 3679494, 4206047, 2593691, 2593691, 2593691, 2593691, 4206047, 4206047, 4206047, 4206047, 5442438, 3195662, 3109396, 2261652, 2076916]⟩,
⟨51784,115256802047,10169167916,0,61995776,0,61995776,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 104137287, 95959259, 144327661, 144327661, 144327661, 144327661, 95959259, 95959259, 95959259, 95959259, 72685641, 121966590, 128777234, 168380823, 184373374],[2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 3787530, 4131728, 2679295, 2679295, 2679295, 2679295, 4131728, 4131728, 4131728, 4131728, 5521396, 3213615, 3022928, 2264856, 2062206]⟩,
⟨46746,114511539438,7843897342,0,61995776,0,61995776,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 127121557, 91816082, 172465344, 172465344, 172465344, 172465344, 91816082, 91816082, 91816082, 91816082, 80022767, 126709684, 124880455, 169803923, 182393695],[2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 3069284, 4330601, 2206028, 2206028, 2206028, 2206028, 4330601, 4330601, 4330601, 4330601, 4992215, 3080816, 3132031, 2241157, 2086116]⟩,
⟨49416,114988134672,9624916087,0,61995776,0,61995776,[133059793, 133059792, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 133059793, 133059793, 103232912, 91816082, 143074255, 143074255, 143074255, 143074255, 91816082, 91816082, 91816082, 91816082, 72396943, 121779960, 124880455, 168324828, 182393695],[2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 3824256, 4330601, 2706820, 2706820, 2706820, 2706820, 4330601, 4330601, 4330601, 4330601, 5544378, 3218840, 3132031, 2265788, 2086116]⟩,
⟨48940,119975162320,9246821416,0,61995776,0,61995776,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 118206457, 102370297, 163826637, 163826637, 163826637, 163826637, 102370297, 102370297, 102370297, 102370297, 77176855, 124869941, 128340446, 169251934, 185094348],[2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 3318892, 3860720, 2340695, 2340695, 2340695, 2340695, 3860720, 3860720, 3860720, 3860720, 5189074, 3132326, 3035157, 2250349, 2053498]⟩,
⟨54848,117251410459,11894991701,0,61995776,0,61995776,[143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 143618593, 143618593, 143618593, 110851443, 96943498, 153633055, 153633055, 153633055, 153633055, 96943498, 96943498, 96943498, 96943498, 74828959, 123352141, 126561377, 168796539, 183977497],[2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 3554084, 4090122, 2510445, 2510445, 2510445, 2510445, 4090122, 4090122, 4090122, 4090122, 5351484, 3174822, 3084968, 2257933, 2066987]⟩,
⟨50132,123402504521,7923493690,0,61995776,0,61995776,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 126652104, 117876509, 175531767, 175531767, 175531767, 175531767, 117876509, 117876509, 117876509, 117876509, 79872907, 126612807, 133423850, 169774857, 185527145],[2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 3082428, 3328130, 2168993, 2168993, 2168993, 2168993, 3328130, 3328130, 3328130, 3328130, 5002581, 3083528, 2918738, 2241641, 2048271]⟩,
⟨57995,114511539438,19353456226,0,61995776,0,61995776,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 101628620, 91816082, 140850808, 140850808, 140850808, 140850808, 91816082, 91816082, 91816082, 91816082, 71884814, 121448895, 124880455, 168225496, 182393695],[2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 3892073, 4330601, 2755645, 2755645, 2755645, 2755645, 4330601, 4330601, 4330601, 4330601, 5585145, 3228109, 3132031, 2267442, 2086116]⟩]
private theorem success : checkAll pk2_13_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_8_8_0 lg mn ≤ 115705985997948360 := by decide +kernel
theorem cert : Cert pk2_13_8_8_0 ![5000000000000,1490000000000,0,0] 115705985997948360 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_8_8_0 115705985997948360 ≤ 118152858183467171 := by decide +kernel
end pk2_13_8_8_0_v

namespace pk2_13_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754153824420,0,0,325053333],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![722160811492,74431451135,7442460492,664066134],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2219180465840,498134919659,0,373000947],
![8389567403028,0,76633946152,1075984676],
![42580744814655,0,0,159019405],
![0,804111086247,36395174296,0],
![18052455836401,0,24305431736,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1812443504085,113446649936,19830531624,473218255]
  | some i => match i.val with
    | 1 => ![440467644164,116657176601,19860538839,406651362]
    | 3 => ![440467644164,116657176601,19860538839,406651362]
    | 4 => ![440467644164,116657177140,19860538839,406651362]
    | 5 => ![1873480705225,113857086386,19830531624,459364828]
    | 7 => ![1889593395425,113993167271,19830531624,459364828]
    | 9 => ![1726134268584,113446652936,21739288302,497818893]
    | 10 => ![2050184311285,116196620658,20516102124,430384440]
    | 12 => ![1986492671065,115274101120,23134699438,429083471]
    | 13 => ![2457624157065,113767292341,19830531624,459364828]
    | 15 => ![1967954966365,115005595246,19830531624,459364828]
    | 16 => ![2274882678725,119990125844,22764302366,371105063]
    | 17 => ![2124119610025,117267490306,21255952524,399761054]
    | 18 => ![2448001567105,123416309324,28570178462,342256755]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 126100166, 122531294, 166454040, 182896826],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3097881, 3197804, 2296942, 2080039]⟩,
⟨66736,116627685582,19859463127,135946601,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 126100166, 122531294, 166454040, 182896826],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3097881, 3197804, 2296942, 2080039]⟩,
⟨66736,116627685582,19859463127,135946601,2863339,100334165,3946792,[80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 126100166, 122531294, 166454040, 182896826],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3097881, 3197804, 2296942, 2080039]⟩,
⟨53888,113838701985,12117164022,0,61995776,0,61995776,[126672092, 126672092, 126672092, 126672092, 126672092, 126672093, 126672093, 126672093, 126672093, 126672093, 126628991, 98102844, 175499734, 175499734, 175499734, 175499734, 98102844, 98102844, 98102844, 98102844, 74983205, 126100166, 122531294, 168504603, 182896826],[3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3083075, 4041114, 2169379, 2169379, 2169379, 2169379, 4041114, 4041114, 4041114, 4041114, 5340814, 3097881, 3197804, 2262794, 2080039]⟩,
⟨49888,113974958739,10005001930,0,61995776,0,61995776,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127415056, 98102844, 176589170, 176589170, 176589170, 176589170, 98102844, 98102844, 98102844, 98102844, 75234135, 126100166, 122531294, 168553273, 182896826],[3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3061067, 4041114, 2156222, 2156222, 2156222, 2156222, 4041114, 4041114, 4041114, 4041114, 5323457, 3097881, 3197804, 2261984, 2080039]⟩,
⟨53272,113322542962,13282439455,0,61995776,0,61995776,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 119440646, 98102845, 165537144, 165537144, 165537144, 165537144, 98102845, 98102845, 98102845, 98102845, 72688514, 126100167, 124782541, 168059528, 184225608],[3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3284337, 4041114, 2312210, 2312210, 2312210, 2312210, 4041114, 4041114, 4041114, 4041114, 5521168, 3097881, 3134773, 2270206, 2063991]⟩,
⟨58946,116179877941,15178617587,0,61995776,0,61995776,[138619600, 138619600, 138619600, 138619600, 138619600, 138619601, 138619600, 138619600, 138619601, 138619600, 135249522, 100568926, 187447242, 187447242, 187447242, 187447242, 100568926, 100568926, 100568926, 100568926, 77735084, 126932170, 123339750, 169038354, 183658571],[2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2878647, 3936868, 2025081, 2025081, 2025081, 2025081, 3936868, 3936868, 3936868, 3936868, 5150460, 3074587, 3175169, 2253906, 2070839]⟩,
⟨51784,115256802047,10169167916,0,61995776,0,61995776,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 132142308, 109989421, 183140840, 183140840, 183140840, 183140840, 109989421, 109989421, 109989421, 109989421, 76743187, 130110444, 126428073, 168845967, 184876504],[2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2946880, 3584055, 2077092, 2077092, 2077092, 2077092, 3584055, 3584055, 3584055, 3584055, 5219072, 2991499, 3088701, 2257110, 2056129]⟩,
⟨46746,113748781668,8008340471,0,61995776,0,61995776,[125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 155126578, 98102844, 184274262, 184274262, 184274262, 184274262, 98102844, 98102844, 98102844, 98102844, 84080313, 126100166, 122531294, 170269067, 182896826],[3101998, 3101998, 3101998, 3101998, 3101998, 3101998, 3101998, 3101998, 3101998, 3101998, 2485574, 4041114, 2063403, 2063403, 2063403, 2063403, 4041114, 4041114, 4041114, 4041114, 4747201, 3097881, 3197804, 2233411, 2080039]⟩,
⟨49416,114988134672,9624916087,0,61995776,0,61995776,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059792, 133059792, 133059792, 131237933, 98102844, 170456466, 181887434, 181887434, 181887434, 98102844, 98102844, 98102844, 98102844, 76454489, 126100166, 122531294, 168789972, 182896826],[2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2966739, 4041114, 2230291, 2092230, 2092230, 2092230, 4041114, 4041114, 4041114, 4041114, 5239042, 3097881, 3197804, 2258042, 2080039]⟩,
⟨48940,119975162320,9246821416,0,61995776,0,61995776,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 146211478, 108657059, 202639816, 202639816, 202639816, 202639816, 108657059, 108657059, 108657059, 108657059, 81234401, 129660933, 125991284, 169717078, 185597479],[2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2637928, 3630381, 1841589, 1841589, 1841589, 1841589, 3630381, 3630381, 3630381, 3630381, 4916457, 3001370, 3100930, 2242603, 2047422]⟩,
⟨54848,117251410459,11894991701,0,61995776,0,61995776,[143618592, 143618593, 143618593, 143618593, 143618592, 143618593, 143618592, 143618593, 143618593, 143618592, 138856464, 103230260, 192446234, 192446234, 192446234, 192446234, 103230260, 103230260, 103230260, 103230260, 78886505, 127830047, 124212215, 169261683, 184480627],[2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2799440, 3824368, 1964704, 1964704, 1964704, 1964704, 3824368, 3824368, 3824368, 3824368, 5070813, 3049448, 3150741, 2250187, 2060911]⟩,
⟨50132,123402504521,7923493690,0,61995776,0,61995776,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 154657125, 129541505, 214344946, 214344946, 214344946, 214344946, 129541505, 129541505, 129541505, 129541505, 83930453, 136706899, 132837836, 170240001, 186030276],[2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2493391, 3003992, 1744106, 1744106, 1744106, 1744106, 3003992, 3003992, 3003992, 3003992, 4756113, 2846644, 2931606, 2233895, 2042194]⟩,
⟨51867,113322542962,15135133252,0,61995776,0,61995776,[122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 123651271, 98102844, 171372803, 171372803, 171372803, 171372803, 98102844, 98102844, 98102844, 98102844, 74032646, 126100166, 122531294, 168320234, 182896826],[3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3166446, 4041114, 2219223, 2219223, 2219223, 2219223, 4041114, 4041114, 4041114, 4041114, 5414170, 3097881, 3197804, 2265865, 2080039]⟩]
private theorem success : checkAll pk2_13_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_9_0_0 lg mn ≤ 117521380903554232 := by decide +kernel
theorem cert : Cert pk2_13_9_0_0 ![5000000000000,1490000000000,0,0] 117521380903554232 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_9_0_0 117521380903554232 ≤ 119896422358231679 := by decide +kernel
end pk2_13_9_0_0_v

namespace pk2_13_9_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754153824421,0,0,325053333],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![148113896893,44518472250,5694740656,737916067],
![0,6510727037,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2532684236688,321546350965,80373755008,1478402317],
![7447650968460,199897837210,0,0],
![1081305680428,804204069579,0,0],
![42547908125235,0,34019806584,0],
![18005194100537,0,24235892701,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1812443518756,113352108567,19830531451,473218255]
  | some i => match i.val with
    | 1 => ![440467567338,116800907392,19860538839,406651362]
    | 3 => ![440467567338,116800907392,19860538839,406651362]
    | 4 => ![440467567338,116800907392,19860538839,406651362]
    | 5 => ![1873480719896,113857086386,19830531451,465992281]
    | 7 => ![1889593410096,113993167810,19830531451,465992281]
    | 9 => ![1726134191759,113352108567,21739287810,497399827]
    | 10 => ![2050184325956,116196620658,20516101951,431366269]
    | 12 => ![1962088597836,116301861797,23199812626,437372496]
    | 13 => ![2457624171736,113673120818,19830531451,465992281]
    | 15 => ![1967954981036,115005595246,19830531451,465992281]
    | 16 => ![2274882693396,119990125844,22764302722,371105063]
    | 17 => ![2124119624696,117267490306,21255953251,399738768]
    | 18 => ![2448001581776,123424790449,28570178818,342256755]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 113994462, 124880455, 165988896, 182393695],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3444803, 3132031, 2304688, 2086116]⟩,
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 113994462, 124880455, 165988896, 182393695],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3444803, 3132031, 2304688, 2086116]⟩,
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 113994462, 124880455, 165988896, 182393695],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3444803, 3132031, 2304688, 2086116]⟩,
⟨53888,113838701985,12117164022,0,61995776,0,61995776,[126672092, 126672092, 126672092, 126672092, 126672092, 126672093, 126672093, 126672093, 126672093, 126672093, 98623971, 91816082, 136686555, 136686555, 136686555, 136686555, 91816082, 91816082, 91816082, 91816082, 70925659, 120828847, 124880455, 168039459, 182393695],[3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 4019085, 4330601, 2847090, 2847090, 2847090, 2847090, 4330601, 4330601, 4330601, 4330601, 5661497, 3245470, 3132031, 2270540, 2086116]⟩,
⟨49888,113974958739,10005001930,0,61995776,0,61995776,[127761528, 127761528, 127761528, 127761528, 127761529, 127761529, 127761529, 127761529, 127761529, 127761528, 99410035, 91816082, 137775991, 137775991, 137775991, 137775991, 91816082, 91816082, 91816082, 91816082, 71176589, 120991062, 124880455, 168088129, 182393695],[3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3985857, 4330601, 2823167, 2823167, 2823167, 2823167, 4330601, 4330601, 4330601, 4330601, 5641522, 3240928, 3132031, 2269730, 2086116]⟩,
⟨53272,113322542962,13282439455,0,61995776,0,61995776,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 91435625, 91816083, 126723965, 126723965, 126723965, 126723965, 91816083, 91816083, 91816083, 91816083, 68630968, 119345441, 127131702, 167594384, 183722477],[3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 4349817, 4330601, 3080416, 3080416, 3080416, 3080416, 4330601, 4330601, 4330601, 4330601, 5857872, 3287003, 3069000, 2277952, 2070067]⟩,
⟨58946,116179877941,15178617587,0,61995776,0,61995776,[138619600, 138619600, 138619600, 138619600, 138619601, 138619600, 138619600, 138619600, 138619600, 138619601, 107244501, 94282164, 148634063, 148634063, 148634063, 148634063, 94282164, 94282164, 94282164, 94282164, 73677538, 122607803, 125688911, 168573210, 183155440],[2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 3679494, 4206047, 2593691, 2593691, 2593691, 2593691, 4206047, 4206047, 4206047, 4206047, 5442438, 3195662, 3109396, 2261652, 2076916]⟩,
⟨51784,116275944260,9941775577,0,61995776,0,61995776,[132663160, 132663160, 132663160, 132663160, 132663160, 132663160, 132663160, 132663160, 132663160, 132663160, 102946729, 103936882, 142677623, 142677623, 142677623, 142677623, 103936882, 103936882, 103936882, 103936882, 72305586, 121720903, 128854019, 168307108, 184312363],[2935442, 2935442, 2935442, 2935442, 2935442, 2935442, 2935442, 2935442, 2935442, 2935442, 3836353, 3794498, 2715529, 2715529, 2715529, 2715529, 3794498, 3794498, 3794498, 3794498, 5551650, 3220494, 3020778, 2266083, 2062943]⟩,
⟨46746,113549645878,8051272203,0,61995776,0,61995776,[124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 127121557, 91816082, 172465344, 172465344, 172465344, 172465344, 91816082, 91816082, 91816082, 91816082, 80022767, 126709684, 124880455, 169803923, 182393695],[3146576, 3146576, 3146576, 3146576, 3146576, 3146576, 3146576, 3146576, 3146576, 3146576, 3069284, 4330601, 2206028, 2206028, 2206028, 2206028, 4330601, 4330601, 4330601, 4330601, 4992215, 3080816, 3132031, 2241157, 2086116]⟩,
⟨49416,114988134672,9624916087,0,61995776,0,61995776,[133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 133059793, 133059793, 103232912, 91816082, 143074255, 143074255, 143074255, 143074255, 91816082, 91816082, 91816082, 91816082, 72396943, 121779960, 124880455, 168324828, 182393695],[2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 3824256, 4330601, 2706820, 2706820, 2706820, 2706820, 4330601, 4330601, 4330601, 4330601, 5544378, 3218840, 3132031, 2265788, 2086116]⟩,
⟨48940,119975162320,9246821416,0,61995776,0,61995776,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 118206457, 102370297, 163826637, 163826637, 163826637, 163826637, 102370297, 102370297, 102370297, 102370297, 77176855, 124869941, 128340446, 169251934, 185094348],[2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 3318892, 3860720, 2340695, 2340695, 2340695, 2340695, 3860720, 3860720, 3860720, 3860720, 5189074, 3132326, 3035157, 2250349, 2053498]⟩,
⟨54848,117251410459,11894991701,0,61995776,0,61995776,[143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 143618592, 143618592, 143618593, 110851443, 96943498, 153633055, 153633055, 153633055, 153633055, 96943498, 96943498, 96943498, 96943498, 74828959, 123352141, 126561377, 168796539, 183977497],[2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 3554084, 4090122, 2510445, 2510445, 2510445, 2510445, 4090122, 4090122, 4090122, 4090122, 5351484, 3174822, 3084968, 2257933, 2066987]⟩,
⟨50132,123402504521,7923493690,0,61995776,0,61995776,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 126652104, 120170582, 175531767, 175531767, 175531767, 175531767, 120170582, 120170582, 120170582, 120170582, 79872907, 126612807, 135186998, 169774857, 185527145],[2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 3082428, 3263900, 2168993, 2168993, 2168993, 2168993, 3263900, 3263900, 3263900, 3263900, 5002581, 3083528, 2880020, 2241641, 2048271]⟩,
⟨51867,113322542962,15135133252,0,61995776,0,61995776,[122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 95646250, 91816082, 132559624, 132559624, 132559624, 132559624, 91816083, 91816083, 91816083, 91816083, 69975100, 120214357, 124880455, 167855090, 182393695],[3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 4144960, 4330601, 2937716, 2937716, 2937716, 2937716, 4330601, 4330601, 4330601, 4330601, 5737164, 3262675, 3132031, 2273610, 2086116]⟩]
private theorem success : checkAll pk2_13_9_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_9_8_0 lg mn ≤ 114800718936414754 := by decide +kernel
theorem cert : Cert pk2_13_9_8_0 ![5000000000000,1490000000000,0,0] 114800718936414754 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_9_8_0 114800718936414754 ≤ 117175760391092201 := by decide +kernel
end pk2_13_9_8_0_v

namespace pk2_16_16_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1184559481225,0,0,246247515],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1724815024896,101949545364,10843630416,519162754],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1166621130336,380467835105,81644519064,1481612675],
![4974723732660,0,0,0],
![0,0,0,50796306],
![39519862103638,882156085380,13023235220,0],
![16133335159506,0,23811533694,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2741456848964,127748838099,22525899094,389265232]
  | some i => match i.val with
    | 1 => ![440467767739,128104010926,17282353443,406619652]
    | 3 => ![440467767739,128104010926,17282353443,406619652]
    | 4 => ![440467767739,128104010926,17282353443,406619652]
    | 5 => ![2523622872350,125510639865,20890219878,436986990]
    | 7 => ![2563325648964,125827043627,21062240918,431006098]
    | 9 => ![2300708848964,125510639865,22673043206,451725399]
    | 10 => ![2761396848964,128013488799,22689740326,384677954]
    | 12 => ![2776294848964,129158161543,26140887478,370307491]
    | 13 => ![3398562806990,125510639865,20890567706,436986990]
    | 15 => ![2681043248964,126946961919,22029496854,403163564]
    | 16 => ![3259464848964,142107976185,26782256634,311307291]
    | 17 => ![2891424573270,129739336005,23758144854,355385137]
    | 18 => ![3531714048964,140347033821,33243638806,284289447]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128051655358,17281277731,135946600,2863339,100334165,3946792,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 148042798, 162860960],[4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2924099, 3006869, 2603537, 2356776]⟩,
⟨66736,128051655358,17281277731,135946601,2863339,100334165,3946792,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 148042798, 162860960],[4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2924099, 3006869, 2603537, 2356776]⟩,
⟨66736,128051655358,17281277731,135946601,2863339,100334165,3946792,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 148042798, 162860960],[4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 4411260, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2924099, 3006869, 2603537, 2356776]⟩,
⟨53888,125426534153,9546584819,0,61995776,0,61995776,[140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 207261065, 114150348, 214417546, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 84330942, 133179726, 133700845, 150757097, 165107449],[2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 1802440, 3439383, 1743508, 1743508, 1743508, 2230291, 3439383, 3439383, 3439383, 3439383, 4732295, 2924099, 2912655, 2558337, 2319366]⟩,
⟨49888,125743118578,7455452015,0,61995776,0,61995776,[142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 170456466, 114769131, 215579854, 215579854, 215579854, 215579854, 114769131, 114769131, 114769131, 114769131, 84949252, 133400241, 133903700, 150877023, 165206706],[2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2723556, 2230291, 3417869, 1733936, 1733936, 1733936, 1733936, 3417869, 3417869, 3417869, 3417869, 4695522, 2919256, 2908200, 2556340, 2317713]⟩,
⟨53272,125426534153,10730761884,0,61995776,0,61995776,[127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 196386144, 120563383, 223491182, 223491182, 223491182, 170456466, 120563383, 120563383, 120563383, 120563383, 80859408, 133179726, 135803231, 150083762, 164550164],[3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 3052194, 1917119, 3252902, 1668788, 1668788, 1668788, 2230291, 3252902, 3252902, 3252902, 3252902, 4938760, 2924099, 2866488, 2569550, 2328646]⟩,
⟨58946,127930526978,12578097380,0,61995776,0,61995776,[153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 218860928, 120623446, 226576472, 226576472, 226576472, 226576472, 120623446, 120623446, 120623446, 120623446, 88033895, 134923862, 135822921, 151475317, 165701884],[2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 2515846, 1706917, 3251221, 1643381, 1643381, 1643381, 1643381, 3251221, 3251221, 3251221, 3251221, 4521628, 2885798, 2866055, 2546377, 2309467]⟩,
⟨51784,129075693064,7085878951,0,61995776,0,61995776,[154135813, 154135813, 154135813, 154135813, 154135813, 154135813, 154135813, 154135813, 154135813, 154135813, 219587730, 133037642, 249895030, 249895030, 170456466, 249895030, 133037642, 133037642, 133037642, 133037642, 88265907, 135721518, 139892670, 151520318, 165739129],[2502073, 2502073, 2502073, 2502073, 2502073, 2502073, 2502073, 2502073, 2502073, 2502073, 1700932, 2927219, 1451357, 1451357, 2230291, 1451357, 2927219, 2927219, 2927219, 2927219, 4509910, 2868282, 2776686, 2545627, 2308847]⟩,
⟨46746,125426534153,5490731040,0,61995776,0,61995776,[140107833, 140107833, 140107833, 140107833, 140107833, 140107833, 140107833, 140107833, 140107833, 140107833, 214417546, 114150348, 170456466, 170456466, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 97956745, 133179726, 133700845, 153399941, 166903428],[2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 2771961, 1743508, 3439383, 2230291, 2230291, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 4047290, 2924099, 2912655, 2514327, 2289458]⟩,
⟨49416,126863547761,7066962792,0,61995776,0,61995776,[148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847593, 148847592, 148847592, 148847592, 170456466, 118248468, 170456466, 222115366, 222115366, 222115366, 118248468, 118248468, 118248468, 118248468, 86782518, 134180666, 135044332, 151232601, 165501000],[2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2590135, 2230291, 3317716, 2230291, 1680118, 1680118, 1680118, 3317716, 3317716, 3317716, 3317716, 4586490, 2902118, 2883153, 2550419, 2312812]⟩,
⟨48940,142031174150,4658927967,0,61995776,0,61995776,[180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 170456466, 135344658, 250671240, 170456466, 170456466, 170456466, 135344658, 135344658, 135344658, 135344658, 95790513, 144745551, 140648979, 152979781, 166947054],[2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2103423, 2230291, 2876558, 1444965, 2230291, 2230291, 2230291, 2876558, 2876558, 2876558, 2876558, 4138861, 2670119, 2760077, 2521324, 2288732]⟩,
⟨54848,129657109942,9131271939,0,61995776,0,61995776,[160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 225204363, 124466628, 233795422, 233795422, 233795422, 233795422, 124466628, 124466628, 124466628, 124466628, 90058870, 136126499, 137082832, 151868079, 166026953],[2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 2395632, 1654680, 3143618, 1583934, 1583934, 1583934, 1583934, 3143618, 3143618, 3143618, 3143618, 4419353, 2859389, 2838388, 2539836, 2304054]⟩,
⟨50016,140269481307,4244687028,0,61995776,0,61995776,[196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 256441034, 158587109, 170456466, 202924354, 170456466, 291834794, 158587109, 158587109, 158587109, 158587109, 100030360, 143518459, 148268556, 153802137, 167627677],[1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1920870, 1415401, 2427947, 2230291, 1838152, 2230291, 1234047, 2427947, 2427947, 2427947, 2427947, 3959634, 2697065, 2599778, 2507629, 2277397]⟩,
⟨65075,127665752845,21991140892,0,61995776,0,61995776,[152201661, 152201661, 152201661, 152201661, 152201661, 152201661, 152201661, 152201661, 152201661, 152201661, 217888153, 120034088, 225469435, 170456466, 225469435, 170456466, 120034088, 120034088, 120034088, 120034088, 87723362, 134739436, 135629712, 151415086, 165652034],[2534281, 2534281, 2534281, 2534281, 2534281, 2534281, 2534281, 2534281, 2534281, 2534281, 1714928, 3267722, 1652497, 2230291, 1652497, 2230291, 3267722, 3267722, 3267722, 3267722, 4537312, 2889848, 2870298, 2547380, 2310297]⟩]
private theorem success : checkAll pk2_16_16_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_16_16_16_0 lg mn ≤ 126465420348390173 := by decide +kernel
theorem cert : Cert pk2_16_16_16_0 ![5000000000000,1490000000000,0,0] 126465420348390173 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_16_16_16_0 126465420348390173 ≤ 128995282346956774 := by decide +kernel
end pk2_16_16_16_0_v

namespace pk2_20_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754153824421,0,0,325053333],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2053651791652,114625536681,9206737119,0],
![0,0,1678046698,543780977],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1268190020385,414782765169,0,1502958938],
![6701189126324,0,82309285005,0],
![0,0,0,0],
![41617060137217,630672607524,44862539728,0],
![17337171977006,215944131890,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2076747098902,133946494200,20811843696,414715921]
  | some i => match i.val with
    | 1 => ![440467522995,116949629806,19860538839,406651362]
    | 3 => ![440467522995,116949629806,19860538839,406651362]
    | 4 => ![440467522995,116949629806,19860538839,406651362]
    | 5 => ![1873480893742,114068514364,19830531350,456117151]
    | 7 => ![1889593583942,114068593146,19830531350,451602855]
    | 9 => ![1726134147416,114068593146,21739270656,497399827]
    | 10 => ![2050184499802,116196620658,20516101850,423957753]
    | 12 => ![1986492947416,115349598498,23000534976,429083471]
    | 13 => ![2036137955062,114114591660,19830531350,447794585]
    | 15 => ![1967954823822,115005595246,19830531350,447794585]
    | 16 => ![2224992147416,119078058408,23258324432,379418815]
    | 17 => ![2124119467482,117267490306,21255953150,399670157]
    | 18 => ![2448001424562,123490434868,26871271680,342256755]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 158467783, 97998933, 207533203, 207533203, 207533203, 207533203, 97998933, 97998933, 97998933, 97998933, 70336738, 137165290, 133283254, 159592557, 175429710],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 2429934, 4045507, 1800199, 1800199, 1800199, 1800199, 4045507, 4045507, 4045507, 4045507, 5708377, 2836578, 2921825, 2411203, 2170225]⟩,
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998933, 207533203, 207533203, 207533203, 207533203, 97998933, 97998933, 97998933, 97998933, 70336738, 137165290, 133283254, 159592557, 175429710],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 2429934, 4045507, 1800199, 1800199, 1800199, 1800199, 4045507, 4045507, 4045507, 4045507, 5708377, 2836578, 2921825, 2411203, 2170225]⟩,
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998933, 207533203, 207533203, 170456466, 207533203, 97998932, 97998933, 97998933, 97998933, 70336738, 137165291, 133283254, 159592557, 175429710],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 2429934, 4045507, 1800199, 1800199, 2230291, 1800199, 4045507, 4045507, 4045507, 4045507, 5708377, 2836577, 2921825, 2411203, 2170225]⟩,
⟨53888,113974958739,12086937594,0,61995776,0,61995776,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 191586108, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 80908897, 137165291, 133283254, 161643121, 175429710],[3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 1975092, 3566814, 1800199, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 4935816, 2836577, 2921825, 2377056, 2170225]⟩,
⟨49888,113974958739,10005001930,0,61995776,0,61995776,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761529, 127761529, 127761529, 127761529, 192372173, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 81159827, 137165290, 133283254, 161691791, 175429710],[3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 1965599, 3566814, 1800199, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 4920893, 2836578, 2921825, 2376246, 2170225]⟩,
⟨53272,113974958739,13144901788,0,61995776,0,61995776,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 184397763, 114034434, 220432238, 202924354, 202924354, 220432238, 114034434, 114034434, 114034434, 114034434, 78614206, 137165290, 135534501, 161198045, 176758492],[3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 2061911, 3443413, 1693978, 1838152, 1838152, 1693978, 3443413, 3443413, 3443413, 3443413, 5089649, 2836578, 2872389, 2384468, 2154176]⟩,
⟨58946,116179877941,15178617587,0,61995776,0,61995776,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619601, 138619601, 170456466, 112951384, 212165437, 202924354, 212165437, 212165437, 112951384, 112951384, 112951384, 112951384, 83660776, 137997294, 134091710, 162176872, 176191455],[2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2230291, 3481070, 1762053, 1838152, 1762053, 1762053, 3481070, 3481070, 3481070, 3481070, 4772152, 2818307, 2904072, 2368168, 2161025]⟩,
⟨51784,115256802047,10169167916,0,61995776,0,61995776,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 197099425, 121889339, 228954298, 228954298, 228954298, 202924354, 121889339, 121889339, 121889339, 121889339, 82668879, 138229210, 137021841, 161984485, 177409389],[2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 1908504, 3215778, 1623800, 1623800, 1623800, 1838152, 3215778, 3215778, 3215778, 3215778, 4831144, 2813214, 2839728, 2371372, 2146315]⟩,
⟨46746,114096544022,7933366303,0,61995776,0,61995776,[128733659, 128733659, 128733659, 128733659, 128733659, 128733659, 128733659, 128733659, 128733659, 128733659, 196195050, 110485302, 207533203, 207533203, 170456466, 207533203, 110485302, 110485302, 110485302, 110485302, 83442026, 137165291, 133283254, 162134443, 175429710],[3024148, 3024148, 3024148, 3024148, 3024148, 3024148, 3024148, 3024148, 3024148, 3024148, 1919427, 3566814, 1800199, 1800199, 2230291, 1800199, 3566814, 3566814, 3566814, 3566814, 4785162, 2836577, 2921825, 2368874, 2170225]⟩,
⟨49416,114988134672,9624916087,0,61995776,0,61995776,[133059793, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 133059793, 133059793, 133059793, 196195050, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 82380181, 137165291, 133283254, 161928489, 175429710],[2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 1919427, 3566814, 1800199, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 4848314, 2836577, 2921825, 2372304, 2170225]⟩,
⟨48940,118987451768,9452276092,0,61995776,0,61995776,[150438925, 150438925, 150438925, 150438925, 150438925, 150438925, 150438925, 150438925, 150438925, 150438925, 208734681, 122816637, 230696114, 230696114, 202924354, 230696114, 122816637, 122816637, 122816637, 122816637, 86383130, 141325619, 137325838, 162704896, 178005637],[2563636, 2563636, 2563636, 2563636, 2563636, 2563636, 2563636, 2563636, 2563636, 2563636, 1790305, 3189815, 1609457, 1609457, 1838152, 1609457, 3189815, 3189815, 3189815, 3189815, 4610244, 2745219, 2833052, 2359375, 2139114]⟩,
⟨54848,117251410459,11894991701,0,61995776,0,61995776,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 143618593, 143618593, 203813581, 115612718, 202924354, 202924354, 217164429, 217164429, 115612718, 115612718, 115612718, 115612718, 84812197, 138895171, 134964176, 162400200, 177013512],[2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 1830829, 3391513, 1838152, 1838152, 1720888, 1720888, 3391513, 3391513, 3391513, 3391513, 4703673, 2798590, 2884913, 2364449, 2151096]⟩,
⟨50132,123402504521,7923493690,0,61995776,0,61995776,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 170456466, 135812850, 202924354, 202924354, 202924354, 250671240, 135812850, 135812850, 135812850, 135812850, 89856145, 144990077, 141586389, 163378518, 178563160],[2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2230291, 2866276, 1838152, 1838152, 1838152, 1444965, 2866276, 2866276, 2866276, 2866276, 4429592, 2664749, 2739492, 2348157, 2132380]⟩,
⟨65075,133945714197,20810717487,0,61995776,0,61995776,[140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 170456466, 113907520, 213961422, 213961422, 213961422, 213961422, 113907520, 113907520, 113907520, 113907520, 84074446, 138319874, 134405160, 162257107, 176486795],[2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2230291, 3447826, 1747264, 1747264, 1747264, 1747264, 3447826, 3447826, 3447826, 3447826, 4747549, 2811223, 2897189, 2366832, 2157458]⟩]
private theorem success : checkAll pk2_20_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_0_0_0 lg mn ≤ 123156770165929524 := by decide +kernel
theorem cert : Cert pk2_20_0_0_0 ![5000000000000,1490000000000,0,0] 123156770165929524 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_0_0_0 123156770165929524 ≤ 125686632164496125 := by decide +kernel
end pk2_20_0_0_0_v

namespace pk2_20_16_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754153824420,0,0,325053333],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2053651791652,30981122811,9206737119,0],
![0,83644413871,1678046698,543780977],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1268190020385,379243419202,0,1575047209],
![4974723732660,0,79025180268,0],
![39519862103638,0,0,0],
![0,882156085380,36834768913,0],
![16133335159506,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2076746980545,133946494200,20811843696,414715921]
  | some i => match i.val with
    | 1 => ![440467767739,116681779876,19860538839,406651362]
    | 3 => ![440467767739,116681780868,19860538839,406651362]
    | 4 => ![440467767739,116681780868,19860538839,406651362]
    | 5 => ![1873480775385,114059064450,19830531902,456117151]
    | 7 => ![1889593465585,114059064450,19830531902,451602855]
    | 9 => ![1726133992159,114059064450,21026434802,497399827]
    | 10 => ![2050184381445,116196620658,20516102402,423957753]
    | 12 => ![1986492792159,115340325988,23134651977,429083471]
    | 13 => ![2457624227225,114114591660,19830531902,447794585]
    | 15 => ![1967954705465,115005595246,19830531902,447794585]
    | 16 => ![2274882792159,119990125844,22764274237,371105063]
    | 17 => ![2124119349125,117267490306,21255952802,399699198]
    | 18 => ![2448001592159,123482404718,26871241865,342256755]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998932, 207533203, 207533203, 207533203, 202924354, 97998932, 97998932, 97998932, 97998932, 70336738, 133179726, 129410489, 148042798, 162860960],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 2429934, 4045507, 1800199, 1800199, 1800199, 1838152, 4045507, 4045507, 4045507, 4045507, 5708377, 2924099, 3006869, 2603537, 2356776]⟩,
⟨66736,116627685582,19859463127,135946601,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998932, 207533203, 207533203, 207533203, 207533203, 97998933, 97998933, 97998933, 97998933, 70336738, 133179726, 129410489, 148042798, 162860960],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 2429934, 4045507, 1800199, 1800199, 1800199, 1800199, 4045507, 4045507, 4045507, 4045507, 5708377, 2924099, 3006869, 2603537, 2356776]⟩,
⟨66736,116627685582,19859463127,135946601,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998933, 207533203, 207533203, 207533203, 207533203, 97998933, 97998933, 97998933, 97998933, 70336738, 133179726, 129410489, 148042798, 162860960],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 2429934, 4045507, 1800199, 1800199, 1800199, 1800199, 4045507, 4045507, 4045507, 4045507, 5708377, 2924099, 3006869, 2603537, 2356776]⟩,
⟨53888,113974958739,12086937594,0,61995776,0,61995776,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 191586108, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 80908897, 133179726, 129410489, 150093361, 162860960],[3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 1975092, 3566814, 1800199, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 4935816, 2924099, 3006869, 2569390, 2356776]⟩,
⟨49888,113974958739,10005001930,0,61995776,0,61995776,[127761528, 127761528, 127761528, 127761528, 127761528, 127761529, 127761529, 127761529, 127761529, 127761528, 192372173, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 81159827, 133179726, 129410489, 150142031, 162860960],[3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 1965599, 3566814, 1800199, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 4920893, 2924099, 3006869, 2568580, 2356776]⟩,
⟨53272,113974958739,13144901788,0,61995776,0,61995776,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 184397763, 114034434, 215613633, 215613633, 202924354, 215613633, 114034434, 114034434, 114034434, 114034434, 78614206, 133179726, 130820753, 149648285, 164189741],[3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 2061911, 3443413, 1733658, 1733658, 1838152, 1733658, 3443413, 3443413, 3443413, 3443413, 5089649, 2924099, 2975900, 2576802, 2334648]⟩,
⟨58946,116179877941,15178617587,0,61995776,0,61995776,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619601, 138619600, 200206639, 112951384, 212165437, 202924354, 212165437, 202924354, 112951384, 112951384, 112951384, 112951384, 83660776, 134011730, 130218945, 150627112, 163622705],[2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 1870976, 3481070, 1762053, 1838152, 1762053, 1838152, 3481070, 3481070, 3481070, 3481070, 4772152, 2905828, 2989116, 2560502, 2344091]⟩,
⟨51784,115256802047,10169167916,0,61995776,0,61995776,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 197099425, 121889339, 229860692, 229860692, 202924354, 229860692, 121889339, 121889339, 121889339, 121889339, 82668879, 134072584, 133307268, 150434725, 164840638],[2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 1908504, 3215778, 1616336, 1616336, 1838152, 1616336, 3215778, 3215778, 3215778, 3215778, 4831144, 2904492, 2921298, 2563705, 2323809]⟩,
⟨46746,114096544022,7933366303,0,61995776,0,61995776,[128733659, 128733659, 128733659, 128733659, 128733659, 128733659, 128733659, 128733659, 128733659, 128733659, 196195050, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 90006005, 133179726, 129410489, 151857825, 162860960],[3024148, 3024148, 3024148, 3024148, 3024148, 3024148, 3024148, 3024148, 3024148, 3024148, 1919427, 3566814, 1800199, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 4422023, 2924099, 3006869, 2540007, 2356776]⟩,
⟨49416,114988134672,9624916087,0,61995776,0,61995776,[133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059792, 133059792, 133059792, 133059792, 196195050, 110485302, 207533203, 207533203, 207533203, 202924354, 110485302, 110485302, 110485302, 110485302, 82380181, 133179726, 129410489, 150378729, 162860960],[2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 1919427, 3566814, 1800199, 1800199, 1800199, 1838152, 3566814, 3566814, 3566814, 3566814, 4848314, 2924099, 3006869, 2564638, 2356776]⟩,
⟨48940,119975162320,9246821416,0,61995776,0,61995776,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 211168595, 121039517, 227358011, 227358011, 227358011, 227358011, 121039517, 121039517, 121039517, 121039517, 87160093, 136740493, 132870479, 151305835, 165561613],[2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 2507462, 1770262, 3239571, 1636945, 1636945, 1636945, 1636945, 3239571, 3239571, 3239571, 3239571, 4565761, 2845906, 2930889, 2549199, 2311803]⟩,
⟨54848,117251410459,11894991701,0,61995776,0,61995776,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 143618593, 143618593, 203813581, 115612718, 217164429, 202924354, 217164429, 217164429, 115612718, 115612718, 115612718, 115612718, 84812197, 134909607, 131091411, 150850440, 164444761],[2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 1830829, 3391513, 1720888, 1838152, 1720888, 1720888, 3391513, 3391513, 3391513, 3391513, 4703673, 2886111, 2969957, 2556783, 2330401]⟩,
⟨50132,123402504521,7923493690,0,61995776,0,61995776,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 219614242, 135812850, 250671240, 250671240, 250671240, 250671240, 135812850, 135812850, 135812850, 135812850, 89856145, 139746406, 137713624, 151828758, 165994410],[2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 1700714, 2866276, 1444965, 1444965, 1444965, 1444965, 2866276, 2866276, 2866276, 2866276, 4429592, 2779897, 2824536, 2540491, 2304596]⟩,
⟨65075,133945714197,20810717487,0,61995776,0,61995776,[140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 170456466, 113907520, 213961422, 213961422, 202924354, 213961422, 113907520, 113907520, 113907520, 113907520, 84074446, 134334310, 130532395, 150707347, 163918044],[2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2765203, 2230291, 3447826, 1747264, 1747264, 1838152, 1747264, 3447826, 3447826, 3447826, 3447826, 4747549, 2898744, 2982233, 2559166, 2339173]⟩]
private theorem success : checkAll pk2_20_16_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_16_16_0 lg mn ≤ 119087638485952692 := by decide +kernel
theorem cert : Cert pk2_20_16_16_0 ![5000000000000,1490000000000,0,0] 119087638485952692 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_16_16_0 119087638485952692 ≤ 121617500484519293 := by decide +kernel
end pk2_20_16_16_0_v

namespace pk2_20_20_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487318132587,0,0,378820374],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,68121618],
![0,284070029,0,0],
![0,0,0,0],
![0,0,0,0],
![2266579083684,121847809498,8351467436,0],
![0,0,1981846453,449105095],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1346840970529,379451807296,0,1439152595],
![4974723732660,0,80089881904,0],
![41607336782235,0,0,81465589],
![0,678697490061,43010539238,0],
![16790647291951,203458595319,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1614020965252,124238355938,22636650089,439750375]
  | some i => match i.val with
    | 1 => ![440467429085,118902601312,19347307131,406673145]
    | 3 => ![415725206354,118902601312,19347307131,431240375]
    | 4 => ![415725206354,118902601312,19347307131,431240375]
    | 5 => ![1429347420752,106344333511,19317300169,511983863]
    | 7 => ![1460425678252,106344333511,19317300169,511983863]
    | 9 => ![1329850979412,106688950136,19317300169,539799755]
    | 10 => ![1564293104772,106344333511,19317300169,511983863]
    | 12 => ![1401431738941,106344333511,21851147123,509838635]
    | 13 => ![1582209409852,106344333511,19317300169,511983863]
    | 15 => ![1485476988452,106344333511,19317300169,511983863]
    | 16 => ![1663228399412,108742906057,20022991069,496487511]
    | 17 => ![1604608267332,107020857409,19317300169,511983863]
    | 18 => ![1736394938941,109969800831,24079564771,407400023]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,118901821309,19346231419,135946600,2863339,100334165,3946792,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 155837848, 96372540, 200339273, 200339273, 200339273, 200339273, 96372540, 96372540, 96372540, 96372540, 70722064, 133179726, 129410489, 154422962, 169722927],[5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5765058, 5307384, 5307384, 2473729, 4114258, 1869374, 1869374, 1869374, 1869374, 4114258, 4114258, 4114258, 4114258, 5677703, 2924099, 3006869, 2497291, 2242506]⟩,
⟨66736,118901821309,19346231419,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 154630777, 95626068, 200339273, 200339273, 200339273, 200339273, 95626068, 95626068, 95626068, 95626068, 70336738, 133179726, 129410489, 154348225, 169722927],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 2493830, 4145813, 1869374, 1869374, 1869374, 1869374, 4145813, 4145813, 4145813, 4145813, 5708377, 2924099, 3006869, 2498535, 2242506]⟩,
⟨66736,118901821309,19346231419,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 154630777, 95626068, 200339273, 200339273, 200339273, 200339273, 95626068, 95626068, 95626068, 95626068, 70336738, 133179726, 129410489, 154348225, 169722927],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 2493830, 4145813, 1869374, 1869374, 1869374, 1869374, 4145813, 4145813, 4145813, 4145813, 5708377, 2924099, 3006869, 2498535, 2242506]⟩,
⟨53888,106260227800,13798329907,0,61995776,0,61995776,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 103936882, 116263772, 116263772, 180306660, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 78533092, 133179726, 129410489, 155937980, 169722927],[3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3794498, 3373284, 3373284, 2111323, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 5095260, 2924099, 3006869, 2472062, 2242506]⟩,
⟨49888,106260227800,11676384022,0,61995776,0,61995776,[118791706, 118791706, 118791706, 118791706, 118791706, 118791706, 118791706, 103936882, 118791706, 118791706, 181822828, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 79017089, 133179726, 129410489, 156031855, 169722927],[3302506, 3302506, 3302506, 3302506, 3302506, 3302506, 3302506, 3794498, 3302506, 3302506, 2093011, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 5061780, 2924099, 3006869, 2470498, 2242506]⟩,
⟨53272,106357917379,14750672421,0,61995776,0,61995776,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 175452703, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 76983593, 133179726, 129410489, 155637441, 169722927],[3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3967740, 3647291, 3647291, 2169947, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 5202442, 2924099, 3006869, 2477067, 2242506]⟩,
⟨58946,106260227800,17373921911,0,61995776,0,61995776,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 103936882, 127240336, 127240336, 186890028, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 80634660, 133179726, 129410489, 156345597, 169722927],[3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3794498, 3065958, 3065958, 2031810, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 4952126, 2924099, 3006869, 2465274, 2242506]⟩,
⟨51784,106260227800,12176495281,0,61995776,0,61995776,[113993085, 113993085, 113993085, 113993085, 113993085, 113993085, 113993085, 103936882, 113993085, 113993085, 170456466, 110662224, 217462104, 217462104, 217462104, 217462104, 110662224, 110662224, 110662224, 110662224, 78098347, 133179726, 132398908, 155853657, 170968898],[3444851, 3444851, 3444851, 3444851, 3444851, 3444851, 3444851, 3794498, 3444851, 3444851, 2230291, 3560663, 1718436, 1718436, 1718436, 1718436, 3560663, 3560663, 3560663, 3560663, 5125332, 2924099, 2941245, 2473466, 2224102]⟩,
⟨46746,106260227800,9622799577,0,61995776,0,61995776,[127240337, 127240337, 127240337, 127240337, 127240337, 127240337, 127240337, 103936882, 128697654, 128697654, 186948419, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 80913677, 133179726, 129410489, 156399715, 169722927],[3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3794498, 3025156, 3025156, 2031105, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 4935532, 2924099, 3006869, 2464373, 2242506]⟩,
⟨49416,106260227800,11504899375,0,61995776,0,61995776,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 103936882, 120829392, 120829392, 183044962, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 79407223, 133179726, 129410489, 156107525, 169722927],[3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3794498, 3245455, 3245455, 2078250, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 5034794, 2924099, 3006869, 2469238, 2242506]⟩,
⟨48940,108726077475,11586754993,0,61995776,0,61995776,[135287768, 135287768, 135287768, 135287768, 135287768, 135287768, 135287768, 124866953, 135287768, 135287768, 191716602, 109193898, 202924354, 205107456, 205107456, 205107456, 109193898, 109193898, 109193898, 109193898, 82175417, 134036148, 130242672, 156644441, 170507028],[2877807, 2877807, 2877807, 2877807, 2877807, 2877807, 2877807, 3132409, 2877807, 2877807, 1973516, 3611715, 1838152, 1820175, 1820175, 1820175, 3611715, 3611715, 3611715, 3611715, 4860492, 2905292, 2988595, 2460297, 2229680]⟩,
⟨54848,107002290169,14178272569,0,61995776,0,61995776,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 113693081, 130519585, 130519585, 186948419, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 81262503, 133179726, 129410489, 156467373, 169722927],[2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 3455282, 2982514, 2982514, 2031105, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 4914786, 2924099, 3006869, 2463246, 2242506]⟩,
⟨50132,109887339935,10871264753,0,61995776,0,61995776,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 195286040, 120767914, 232518984, 202924354, 232518984, 202924354, 120767914, 120767914, 120767914, 120767914, 83314867, 135706161, 135026759, 156865447, 171806306],[2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2986020, 2747117, 2747117, 1930406, 3247176, 1594446, 1838152, 1594446, 1838152, 3247176, 3247176, 3247176, 3247176, 4792724, 2868619, 2883539, 2456617, 2213988]⟩,
⟨65075,124237575935,22635523880,0,61995776,0,61995776,[131285217, 131285217, 131285217, 131285217, 131285217, 131285217, 131285217, 121172708, 131285217, 131285217, 189316009, 117075954, 222565047, 222565047, 222565047, 222565047, 117075954, 117075954, 117075954, 117075954, 81409091, 137171734, 133289516, 156495805, 171500371],[2965701, 2965701, 2965701, 2965701, 2965701, 2965701, 2965701, 3235842, 2965701, 2965701, 2002510, 3350545, 1676415, 1676415, 1676415, 1676415, 3350545, 3350545, 3350545, 3350545, 4906068, 2836436, 2921688, 2462772, 2217683]⟩]
private theorem success : checkAll pk2_20_20_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_20_0_0 lg mn ≤ 116094053397940224 := by decide +kernel
theorem cert : Cert pk2_20_20_0_0 ![5000000000000,1490000000000,0,0] 116094053397940224 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_20_0_0 116094053397940224 ≤ 118623915396506825 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487318132587,0,0,378820374],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,284070029,0,68121618],
![0,0,0,0],
![0,0,0,0],
![2266579083684,121847809498,10333313889,0],
![0,0,0,449105095],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1346840970529,379451807296,80089881904,408203889],
![4974723732660,0,0,1112414295],
![0,0,0,0],
![39519862103638,882156085380,14603864739,0],
![16133335159506,0,22230904175,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1614020981229,124238355938,22636650089,439750375]
  | some i => match i.val with
    | 1 => ![440467445062,118902601312,19347307131,406673145]
    | 3 => ![415725217396,118902601312,19347307131,431240375]
    | 4 => ![415725217396,118902601312,19347307131,431240375]
    | 5 => ![1429347436729,106344333511,19317300193,511983863]
    | 7 => ![1460425694229,106344333511,19317300193,511983863]
    | 9 => ![1329850995389,106379243490,19317300193,539799755]
    | 10 => ![1564293120749,106344333511,19317300193,511983863]
    | 12 => ![1401431749983,106344333511,21851130989,509838635]
    | 13 => ![1849896265329,106344333511,19317300193,511983863]
    | 15 => ![1485477004429,106344333511,19317300193,511983863]
    | 16 => ![1663228415389,108742906057,20022991093,496487511]
    | 17 => ![1604608283309,107020857409,19317300193,511983863]
    | 18 => ![1736394949983,109969800831,24991967805,406947940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,118901821309,19346231419,135946600,2863339,100334165,3946792,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 155837848, 96372540, 200339273, 200339273, 200339273, 200339273, 96372540, 96372540, 96372540, 96372540, 70722064, 133179726, 129410489, 148117535, 162860960],[5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5765058, 5307384, 5307384, 2473729, 4114258, 1869374, 1869374, 1869374, 1869374, 4114258, 4114258, 4114258, 4114258, 5677703, 2924099, 3006869, 2602293, 2356776]⟩,
⟨66736,118901821309,19346231419,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 154630777, 95626068, 200339273, 200339273, 200339273, 200339273, 95626068, 95626068, 95626068, 95626068, 70336738, 133179726, 129410489, 148042798, 162860960],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 2493830, 4145813, 1869374, 1869374, 1869374, 1869374, 4145813, 4145813, 4145813, 4145813, 5708377, 2924099, 3006869, 2603537, 2356776]⟩,
⟨66736,118901821309,19346231419,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 154630777, 95626068, 200339273, 200339273, 200339273, 200339273, 95626068, 95626068, 95626068, 95626068, 70336738, 133179726, 129410489, 148042798, 162860960],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 2493830, 4145813, 1869374, 1869374, 1869374, 1869374, 4145813, 4145813, 4145813, 4145813, 5708377, 2924099, 3006869, 2603537, 2356776]⟩,
⟨53888,106260227800,13798329907,0,61995776,0,61995776,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 103936882, 116263772, 116263772, 180306660, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 78533092, 133179726, 129410489, 149632553, 162860960],[3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3794498, 3373284, 3373284, 2111323, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 5095260, 2924099, 3006869, 2577064, 2356776]⟩,
⟨49888,106260227800,11676384022,0,61995776,0,61995776,[118791706, 118791706, 118791706, 118791706, 118791706, 118791706, 118791706, 103936882, 118791706, 118791706, 181822828, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 79017089, 133179726, 129410489, 149726428, 162860960],[3302506, 3302506, 3302506, 3302506, 3302506, 3302506, 3302506, 3794498, 3302506, 3302506, 2093011, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 5061780, 2924099, 3006869, 2575500, 2356776]⟩,
⟨53272,106357917379,14750672421,0,61995776,0,61995776,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 175452703, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 76983593, 133179726, 129410489, 149332014, 162860960],[3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3967740, 3647291, 3647291, 2169947, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 5202442, 2924099, 3006869, 2582068, 2356776]⟩,
⟨58946,106260227800,17373921911,0,61995776,0,61995776,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 103936882, 127240336, 127240336, 170456466, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 80634660, 133179726, 129410489, 150040170, 162860960],[3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3794498, 3065958, 3065958, 2230291, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 4952126, 2924099, 3006869, 2570276, 2356776]⟩,
⟨51784,106260227800,12176495281,0,61995776,0,61995776,[113993085, 113993085, 113993085, 113993085, 113993085, 113993085, 113993085, 103936882, 113993085, 113993085, 178944779, 110662224, 217462104, 217462104, 217462104, 217462104, 110662224, 110662224, 110662224, 110662224, 78098347, 133179726, 132398908, 149548230, 164106931],[3444851, 3444851, 3444851, 3444851, 3444851, 3444851, 3444851, 3794498, 3444851, 3444851, 2127771, 3560663, 1718436, 1718436, 1718436, 1718436, 3560663, 3560663, 3560663, 3560663, 5125332, 2924099, 2941245, 2578468, 2336027]⟩,
⟨46746,106260227800,9622799577,0,61995776,0,61995776,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 103936882, 128697654, 128697654, 200339273, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 85082476, 133179726, 129410489, 150902863, 162860960],[3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3794498, 3025156, 3025156, 1869374, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 4687598, 2924099, 3006869, 2555910, 2356776]⟩,
⟨49416,106260227800,11504899375,0,61995776,0,61995776,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 103936882, 120829392, 120829392, 183044962, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 79407223, 133179726, 129410489, 149802098, 162860960],[3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3794498, 3245455, 3245455, 2078250, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 5034794, 2924099, 3006869, 2574240, 2356776]⟩,
⟨48940,108726077475,11586754993,0,61995776,0,61995776,[135287768, 135287768, 135287768, 135287768, 135287768, 135287768, 135287768, 124866953, 135287768, 135287768, 191716602, 109193898, 205107456, 205107456, 202924354, 205107456, 109193898, 109193898, 109193898, 109193898, 82175417, 134036148, 130242672, 150339014, 163645061],[2877807, 2877807, 2877807, 2877807, 2877807, 2877807, 2877807, 3132409, 2877807, 2877807, 1973516, 3611715, 1820175, 1820175, 1838152, 1820175, 3611715, 3611715, 3611715, 3611715, 4860492, 2905292, 2988595, 2565299, 2343719]⟩,
⟨54848,107002290169,14178272569,0,61995776,0,61995776,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 113693081, 130519585, 130519585, 188856808, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 81262503, 133179726, 129410489, 150161946, 162860960],[2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 3455282, 2982514, 2982514, 2008056, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 4914786, 2924099, 3006869, 2568248, 2356776]⟩,
⟨50132,109887339935,10871264753,0,61995776,0,61995776,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 170456466, 120767914, 238683978, 238683978, 238683978, 238683978, 120767914, 120767914, 120767914, 120767914, 83314867, 135706161, 136102725, 150560020, 164944339],[2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2986020, 2747117, 2747117, 2230291, 3247176, 1543678, 1543678, 1543678, 1543678, 3247176, 3247176, 3247176, 3247176, 4792724, 2868619, 2859911, 2561619, 2322082]⟩,
⟨65075,124237575935,22635523880,0,61995776,0,61995776,[131285217, 131285217, 131285217, 131285217, 131285217, 131285217, 131285217, 121172708, 131285217, 131285217, 189316009, 117075954, 222565047, 202924354, 222565047, 222565047, 117075954, 117075954, 117075954, 117075954, 81409091, 137171734, 133289516, 150190378, 164638404],[2965701, 2965701, 2965701, 2965701, 2965701, 2965701, 2965701, 3235842, 2965701, 2965701, 2002510, 3350545, 1676415, 1838152, 1676415, 1676415, 3350545, 3350545, 3350545, 3350545, 4906068, 2836436, 2921688, 2567774, 2327177]⟩]
private theorem success : checkAll pk2_20_20_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_20_16_0 lg mn ≤ 114135012430175367 := by decide +kernel
theorem cert : Cert pk2_20_20_16_0 ![5000000000000,1490000000000,0,0] 114135012430175367 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_20_16_0 114135012430175367 ≤ 116664874428741968 := by decide +kernel
end pk2_20_20_16_0_v

namespace pk2_20_20_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![190731361827,0,0,486717486],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112502033677,19868137274,0,528515914],
![0,0,0,0],
![0,0,0,0],
![2358005636192,28290902457,6696566762,0],
![0,92168645493,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1439499155105,187913966119,0,407615574],
![4974723732660,188086521390,82897964908,899097605],
![41607336782235,0,0,100917458],
![0,679671260144,18997538678,0],
![16790647291951,202484825237,24013000561,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1127444568180,102090588291,26814481151,481943890]
  | some i => match i.val with
    | 1 => ![440467429084,115230780851,20175971253,406520032]
    | 3 => ![415725206353,115230780851,20175971253,432535029]
    | 4 => ![415725206353,115230780851,20175971253,432535029]
    | 5 => ![972853704091,91599847601,20145964291,613682209]
    | 7 => ![1171212937931,91599847601,20145964291,613682209]
    | 9 => ![917749098151,91847377743,20145964291,613682209]
    | 10 => ![1064830779651,93632014531,20172581761,613682209]
    | 12 => ![849604568180,93145381169,21517271934,648316611]
    | 13 => ![1231089442711,91599847601,20145964291,613682209]
    | 15 => ![995484965691,92047252403,20145964291,613682209]
    | 16 => ![820727992431,94332180165,20145964291,671392623]
    | 17 => ![1076556593791,93899995019,20145964291,613682209]
    | 18 => ![1044082968180,93227931477,22875140414,553743873]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,115230000848,20174895541,135946600,2863339,100334165,3946792,[67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 55833362, 79506135, 79506135, 151317496, 93577084, 181365739, 181365739, 181365739, 170456466, 93577084, 93577084, 93577084, 93577084, 70722064, 133179726, 129410489, 154422962, 169722927],[5962434, 5962434, 5962434, 5962434, 5962434, 5962434, 5962434, 7243946, 5027952, 5027952, 2549005, 4241659, 2098531, 2098531, 2098531, 2230291, 4241659, 4241659, 4241659, 4241659, 5677703, 2924099, 3006869, 2497291, 2242506]⟩,
⟨66736,115230000848,20174895541,128310011,3036009,94698049,4185042,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 133179726, 129410489, 154348225, 169722927],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 2569106, 4279361, 2098531, 2098531, 2098531, 2098531, 4279361, 4279361, 4279361, 4279361, 5708377, 2924099, 3006869, 2498535, 2242506]⟩,
⟨66736,115230000848,20174895541,128310011,3036009,94698049,4185042,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 133179726, 129410489, 154348225, 169722927],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 2569106, 4279361, 2098531, 2098531, 2098531, 2098531, 4279361, 4279361, 4279361, 4279361, 5708377, 2924099, 3006869, 2498535, 2242506]⟩,
⟨53888,91515741889,17069163337,0,61995776,0,61995776,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 116031130, 116031130, 167985210, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 76042796, 133179726, 129410489, 155454965, 169722927],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 4901665, 3379798, 3379798, 2271444, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 5267520, 2924099, 3006869, 2480105, 2242506]⟩,
⟨49888,91515741889,14870749438,0,61995776,0,61995776,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 96374955, 136118666, 136118666, 177662213, 96554423, 181365739, 181365739, 181365739, 181365739, 96554423, 96554423, 96554423, 96554423, 79131926, 133179726, 129410489, 156054129, 169722927],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 4114156, 2859561, 2859561, 2143262, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 5053837, 2924099, 3006869, 2470128, 2242506]⟩,
⟨53272,91515741889,17879594584,0,61995776,0,61995776,[98112947, 98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 165296916, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 75184628, 133179726, 129410489, 155288516, 169722927],[4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 5177364, 3578816, 3578816, 2316211, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 5326881, 2924099, 3006869, 2482877, 2242506]⟩,
⟨58946,93618997701,20171535405,0,61995776,0,61995776,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 172472330, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 77475191, 133179726, 129410489, 155732791, 169722927],[3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 4503728, 3104493, 3104493, 2205944, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 5168437, 2924099, 3006869, 2475479, 2242506]⟩,
⟨51784,93062006962,15121299506,0,61995776,0,61995776,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 161972462, 100166280, 190633576, 190633576, 190633576, 190633576, 100166280, 100166280, 100166280, 100166280, 74123383, 134256765, 131027989, 155082678, 170330797],[4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 5557653, 3840230, 3840230, 2371572, 3953889, 1986597, 1986597, 1986597, 1986597, 3953889, 3953889, 3953889, 3953889, 5406948, 2900447, 2971350, 2486305, 2232383]⟩,
⟨46746,91515741889,12801566796,0,61995776,0,61995776,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 100870191, 136118666, 136118666, 177662213, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 80064408, 133179726, 129410489, 156234992, 169722927],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3924133, 2859561, 2859561, 2143262, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 4989335, 2924099, 3006869, 2467116, 2242506]⟩,
⟨49416,92033255248,14569376463,0,61995776,0,61995776,[106423392, 106423392, 106423392, 106423392, 106423393, 106423392, 106423393, 83182166, 118450550, 118450550, 169089281, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 76395242, 133179726, 129410489, 155523325, 169722927],[3708044, 3708044, 3708044, 3708044, 3708043, 3708044, 3708043, 4800617, 3312058, 3312058, 2253058, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 5243140, 2924099, 3006869, 2478967, 2242506]⟩,
⟨48940,94191242027,14610160894,0,61995776,0,61995776,[87740788, 87740788, 87740788, 87740788, 87740788, 87740788, 87740788, 70062265, 99767946, 99767946, 160563714, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 73673678, 133179726, 129410489, 154995454, 169722927],[4536432, 4536432, 4536432, 4536432, 4536432, 4536432, 4536432, 5730226, 3970727, 3970727, 2395031, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 5442745, 2924099, 3006869, 2487757, 2242506]⟩,
⟨54848,93887139874,17100042525,0,61995776,0,61995776,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 127117622, 127117622, 173044389, 96554423, 181365739, 181365739, 181365739, 181365739, 96554423, 96554423, 96554423, 96554423, 77657806, 133179726, 129410489, 155768210, 169722927],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 4459265, 3069394, 3069394, 2199034, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 5155805, 2924099, 3006869, 2474889, 2242506]⟩,
⟨50132,93144553019,14523007391,0,61995776,0,61995776,[111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 86830657, 123645964, 123645964, 171460142, 106033609, 199808363, 199808363, 199808363, 199808363, 106033609, 106033609, 106033609, 106033609, 77152077, 134314261, 132629249, 155670120, 170816993],[3527403, 3527403, 3527403, 3527403, 3527403, 3527403, 3527403, 4583627, 3166595, 3166595, 2218169, 3721596, 1875786, 1875786, 1875786, 1875786, 3721596, 3721596, 3721596, 3721596, 5190788, 2899185, 2936187, 2476522, 2225936]⟩,
⟨65075,102011129487,26813354942,0,61995776,0,61995776,[120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 93089053, 132557855, 132557855, 175526969, 108548598, 202924354, 226221019, 226221019, 226221019, 108548598, 108548598, 108548598, 108548598, 78450305, 140490202, 137239005, 155921922, 171025397],[3253818, 3253818, 3253818, 3253818, 3253818, 3253818, 3253818, 4266307, 2937755, 2937755, 2169051, 3634152, 1838152, 1646308, 1646308, 1646308, 3634152, 3634152, 3634152, 3634152, 5100986, 2763564, 2834959, 2472329, 2223419]⟩]
private theorem success : checkAll pk2_20_20_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_20_4_0 lg mn ≤ 111407388747080815 := by decide +kernel
theorem cert : Cert pk2_20_20_4_0 ![5000000000000,1490000000000,0,0] 111407388747080815 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_20_4_0 111407388747080815 ≤ 113937250745647416 := by decide +kernel
end pk2_20_20_4_0_v

namespace pk2_20_4_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487318132587,0,0,378820374],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,68121618],
![0,284070029,0,0],
![0,0,0,0],
![0,0,0,0],
![2266579083684,35820672272,8342825572,0],
![0,86027137227,1990488317,449105095],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1346840970529,414991153263,0,1448529912],
![6701189126324,0,83373986640,0],
![41617060137217,0,0,0],
![0,629990683694,44862539728,0],
![17337171977006,216626055720,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1614021105240,124238355938,22636650089,439721335]
  | some i => match i.val with
    | 1 => ![440467563419,118902601312,19347307131,406673145]
    | 3 => ![415724972653,118902601312,19347307131,431240375]
    | 4 => ![415724972653,118902601312,19347307131,431240375]
    | 5 => ![1429347224026,106353862205,19317299643,511954823]
    | 7 => ![1460425812586,106353862205,19317299643,511954823]
    | 9 => ![1329850782686,106677274615,19317299643,539799755]
    | 10 => ![1564293239106,106353862205,19317299643,511954823]
    | 12 => ![1401431582706,106353862205,21851160805,509838635]
    | 13 => ![1582209544186,106353862205,19317299643,511954823]
    | 15 => ![1485477122786,106353862205,19317299643,511954823]
    | 16 => ![1610033150826,108154826415,20549754243,484890903]
    | 17 => ![1604608401666,107020857409,19317299643,511954823]
    | 18 => ![1736394780106,109978757967,24079578453,407370983]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,118901821309,19346231419,135946600,2863339,100334165,3946792,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 155837848, 96372540, 200339273, 200339273, 200339273, 200339273, 96372540, 96372540, 96372540, 96372540, 70722064, 137165290, 133283254, 159667295, 175429710],[5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5765058, 5307384, 5307384, 2473729, 4114258, 1869374, 1869374, 1869374, 1869374, 4114258, 4114258, 4114258, 4114258, 5677703, 2836578, 2921825, 2409959, 2170225]⟩,
⟨66736,118901821309,19346231419,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 154630777, 95626068, 200339273, 200339273, 200339273, 200339273, 95626068, 95626068, 95626068, 95626068, 70336738, 137165290, 133283254, 159592557, 175429710],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 2493830, 4145813, 1869374, 1869374, 1869374, 1869374, 4145813, 4145813, 4145813, 4145813, 5708377, 2836578, 2921825, 2411203, 2170225]⟩,
⟨66736,118901821309,19346231419,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 154630777, 95626068, 200339273, 200339273, 200339273, 200339273, 95626068, 95626068, 95626068, 95626068, 70336738, 137165290, 133283254, 159592557, 175429710],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 2493830, 4145813, 1869374, 1869374, 1869374, 1869374, 4145813, 4145813, 4145813, 4145813, 5708377, 2836578, 2921825, 2411203, 2170225]⟩,
⟨53888,106260227800,13798329907,0,61995776,0,61995776,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 103936882, 116263772, 116263772, 180306660, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 78533092, 137165290, 133283254, 161182312, 175429710],[3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3794498, 3373284, 3373284, 2111323, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 5095260, 2836578, 2921825, 2384730, 2170225]⟩,
⟨49888,106260227800,11676384022,0,61995776,0,61995776,[118791706, 118791706, 118791706, 118791706, 118791706, 118791706, 118791706, 103936882, 118791706, 118791706, 181822828, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 79017089, 137165290, 133283254, 161276188, 175429710],[3302506, 3302506, 3302506, 3302506, 3302506, 3302506, 3302506, 3794498, 3302506, 3302506, 2093011, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 5061780, 2836578, 2921825, 2383167, 2170225]⟩,
⟨53272,106357917379,14750672421,0,61995776,0,61995776,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 175452703, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 76983593, 137165290, 133283254, 160881773, 175429710],[3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3967740, 3647291, 3647291, 2169947, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 5202442, 2836578, 2921825, 2389735, 2170225]⟩,
⟨58946,106260227800,17373921911,0,61995776,0,61995776,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 103936882, 127240336, 127240336, 186890028, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 80634660, 137165290, 133283254, 161589930, 175429710],[3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3794498, 3065958, 3065958, 2031810, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 4952126, 2836578, 2921825, 2377942, 2170225]⟩,
⟨51784,106260227800,12176495281,0,61995776,0,61995776,[113993085, 113993085, 113993085, 113993085, 113993085, 113993085, 113993085, 103936882, 113993085, 113993085, 170456466, 110662224, 217462104, 217462104, 217462104, 217462104, 110662224, 110662224, 110662224, 110662224, 78098347, 137165290, 136271673, 161097990, 176675681],[3444851, 3444851, 3444851, 3444851, 3444851, 3444851, 3444851, 3794498, 3444851, 3444851, 2230291, 3560663, 1718436, 1718436, 1718436, 1718436, 3560663, 3560663, 3560663, 3560663, 5125332, 2836578, 2856201, 2386134, 2155177]⟩,
⟨46746,106260227800,9622799577,0,61995776,0,61995776,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 103936882, 128697654, 128697654, 186890028, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 80913677, 137165290, 133283254, 161644048, 175429710],[3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3794498, 3025156, 3025156, 2031810, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 4935532, 2836578, 2921825, 2377041, 2170225]⟩,
⟨49416,106260227800,11504899375,0,61995776,0,61995776,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 103936882, 120829392, 120829392, 183044962, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 79407223, 137165290, 133283254, 161351858, 175429710],[3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3794498, 3245455, 3245455, 2078250, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 5034794, 2836578, 2921825, 2381906, 2170225]⟩,
⟨48940,108062290320,11724830034,0,61995776,0,61995776,[130960860, 130960860, 130960860, 130960860, 130960860, 130960860, 130960860, 120873334, 130960860, 130960860, 189121470, 111088730, 202924354, 208666669, 208666669, 208666669, 111088730, 111088730, 111088730, 111088730, 81346990, 138660988, 134736620, 161728092, 176799104],[2972824, 2972824, 2972824, 2972824, 2972824, 2972824, 2972824, 3244224, 2972824, 2972824, 2004860, 3545833, 1838152, 1790865, 1790865, 1790865, 3545833, 3545833, 3545833, 3545833, 4909761, 2803733, 2889910, 2375641, 2153686]⟩,
⟨54848,107002290169,14178272569,0,61995776,0,61995776,[130519584, 130519584, 130519584, 130519585, 130519584, 130519584, 130519584, 113693081, 130519585, 130519585, 186890028, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 81262503, 137165290, 133283254, 161711706, 175429710],[2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 3455282, 2982514, 2982514, 2031810, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 4914786, 2836578, 2921825, 2375914, 2170225]⟩,
⟨50132,109887339935,10871264753,0,61995776,0,61995776,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 195286040, 120767914, 232518984, 232518984, 232518984, 202924354, 120767914, 120767914, 120767914, 120767914, 83314867, 140175764, 138899524, 162109780, 177513089],[2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2986020, 2747117, 2747117, 1930406, 3247176, 1594446, 1594446, 1594446, 1838152, 3247176, 3247176, 3247176, 3247176, 4792724, 2770469, 2798495, 2369285, 2145063]⟩,
⟨65075,124237575935,22635523880,0,61995776,0,61995776,[131285217, 131285217, 131285217, 131285217, 131285217, 131285217, 131285217, 121172708, 131285217, 131285217, 189316009, 117075954, 222565047, 222565047, 222565047, 222565047, 117075954, 117075954, 117075954, 117075954, 81409091, 141157298, 137162281, 161740138, 177207155],[2965701, 2965701, 2965701, 2965701, 2965701, 2965701, 2965701, 3235842, 2965701, 2965701, 2002510, 3350545, 1676415, 1676415, 1676415, 1676415, 3350545, 3350545, 3350545, 3350545, 4906068, 2748915, 2836644, 2375441, 2148758]⟩]
private theorem success : checkAll pk2_20_4_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_4_0_0 lg mn ≤ 118169731449167127 := by decide +kernel
theorem cert : Cert pk2_20_4_0_0 ![5000000000000,1490000000000,0,0] 118169731449167127 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_4_0_0 118169731449167127 ≤ 120699593447733728 := by decide +kernel
end pk2_20_4_0_0_v

namespace pk2_20_4_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![190731361827,0,0,486717486],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112502033677,19868137274,0,528515914],
![0,0,0,0],
![0,0,0,0],
![2358005636192,29142489656,6696566762,0],
![0,91317058294,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1439499155104,187913966119,0,407615574],
![6701189126325,223625867358,86182069644,823077775],
![41617060137217,0,0,104849016],
![0,630964453776,20034763999,0],
![17337171977006,215652285638,24827775729,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1127444734479,99280005969,27344560115,481943890]
  | some i => match i.val with
    | 1 => ![440467563418,115230780851,20175971253,406520032]
    | 3 => ![415724972652,115230780851,20175971253,432535029]
    | 4 => ![415724972652,115230780851,20175971253,432535029]
    | 5 => ![972853507365,91609376295,20145963766,613653169]
    | 7 => ![1171212741205,91609376295,20145963766,613653169]
    | 9 => ![917748901425,91835702223,20145963766,613653169]
    | 10 => ![1064830582925,93632014531,20172581761,613653169]
    | 12 => ![849604334479,93154678189,21517285616,648316611]
    | 13 => ![1231089245985,91609376295,20145963766,613653169]
    | 15 => ![995484768965,92047252403,20145963766,613653169]
    | 16 => ![820727795705,94332180165,20145963766,671392623]
    | 17 => ![1076556728125,93899995019,20145963766,613653169]
    | 18 => ![1044082734479,93237135279,22875154096,553714833]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,115230000848,20174895541,135946600,2863339,100334165,3946792,[67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 55833362, 79506135, 79506135, 151317496, 93577084, 181365739, 181365739, 181365739, 170456466, 93577084, 93577084, 93577084, 93577084, 70722064, 137165291, 133283254, 159667295, 175429710],[5962434, 5962434, 5962434, 5962434, 5962434, 5962434, 5962434, 7243946, 5027952, 5027952, 2549005, 4241659, 2098531, 2098531, 2098531, 2230291, 4241659, 4241659, 4241659, 4241659, 5677703, 2836577, 2921825, 2409959, 2170225]⟩,
⟨66736,115230000848,20174895541,128310011,3036009,94698049,4185042,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 137165290, 133283254, 159592557, 175429710],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502178, 5210922, 5210922, 2569106, 4279361, 2098531, 2098531, 2098531, 2098531, 4279361, 4279361, 4279361, 4279361, 5708377, 2836578, 2921825, 2411203, 2170225]⟩,
⟨66736,115230000848,20174895541,128310011,3036009,94698049,4185042,[64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 53975814, 76861004, 76861004, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 137165291, 133283254, 159592557, 175429710],[6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 6211161, 7502177, 5210922, 5210922, 2569106, 4279361, 2098531, 2098531, 2098531, 2098531, 4279361, 4279361, 4279361, 4279361, 5708377, 2836577, 2921825, 2411203, 2170225]⟩,
⟨53888,91515741889,17069163337,0,61995776,0,61995776,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 116031130, 116031130, 167985210, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 76042796, 137165290, 133283254, 160699297, 175429710],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 4901665, 3379798, 3379798, 2271444, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 5267520, 2836578, 2921825, 2392773, 2170225]⟩,
⟨49888,91515741889,14870749438,0,61995776,0,61995776,[104003973, 104003973, 104003973, 104003973, 104003973, 104003973, 104003973, 96374955, 136118666, 136118666, 177662213, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554423, 96554422, 96554422, 79131926, 137165290, 133283254, 161298461, 175429710],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 4114156, 2859561, 2859561, 2143262, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 5053837, 2836578, 2921825, 2382796, 2170225]⟩,
⟨53272,91515741889,17879594584,0,61995776,0,61995776,[98112947, 98112947, 98112947, 98112946, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 165296916, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 75184628, 137165291, 133283254, 160532848, 175429710],[4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 4040687, 5177364, 3578816, 3578816, 2316211, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 5326881, 2836577, 2921825, 2395545, 2170225]⟩,
⟨58946,93618997701,20171535405,0,61995776,0,61995776,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 172472330, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 77475191, 137165290, 133283254, 160977123, 175429710],[3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 3450282, 4503728, 3104493, 3104493, 2205944, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 5168437, 2836578, 2921825, 2388147, 2170225]⟩,
⟨51784,93062006962,15121299506,0,61995776,0,61995776,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 161972462, 100166280, 190633576, 190633576, 190633576, 190633576, 100166280, 100166280, 100166280, 100166280, 74123383, 138448678, 134900754, 160327010, 176037580],[4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 4380513, 5557653, 3840230, 3840230, 2371572, 3953889, 1986597, 1986597, 1986597, 1986597, 3953889, 3953889, 3953889, 3953889, 5406948, 2808395, 2886306, 2398973, 2162883]⟩,
⟨46746,91515741889,12801566796,0,61995776,0,61995776,[104003973, 104003973, 104003973, 104003973, 104003973, 104003973, 104003973, 100870191, 136118666, 136118666, 180583305, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 80064408, 137165290, 133283254, 161479324, 175429710],[3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3792165, 3924133, 2859561, 2859561, 2107981, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 4989335, 2836578, 2921825, 2379784, 2170225]⟩,
⟨49416,92033255248,14569376463,0,61995776,0,61995776,[106423392, 106423393, 106423393, 106423393, 106423392, 106423393, 106423392, 83182166, 118450550, 118450550, 169089281, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 76395242, 137165291, 133283254, 160767657, 175429710],[3708044, 3708043, 3708043, 3708043, 3708044, 3708043, 3708044, 4800617, 3312058, 3312058, 2253058, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 5243140, 2836577, 2921825, 2391635, 2170225]⟩,
⟨48940,94191242027,14610160894,0,61995776,0,61995776,[87740788, 87740788, 87740788, 87740788, 87740788, 87740788, 87740788, 70062265, 99767946, 99767946, 160563714, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 73673678, 137165291, 133283254, 160239786, 175429710],[4536432, 4536432, 4536432, 4536432, 4536432, 4536432, 4536432, 5730226, 3970727, 3970727, 2395031, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 5442745, 2836577, 2921825, 2400425, 2170225]⟩,
⟨54848,93887139874,17100042525,0,61995776,0,61995776,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 127117622, 127117622, 173044389, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 77657806, 137165290, 133283254, 161012543, 175429710],[3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 3406696, 4459265, 3069394, 3069394, 2199034, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 5155805, 2836578, 2921825, 2387557, 2170225]⟩,
⟨50132,93144553019,14523007391,0,61995776,0,61995776,[111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 86830657, 123645964, 123645964, 171460142, 106033609, 199808363, 199808363, 199808363, 199808363, 106033609, 106033609, 106033609, 106033609, 77152077, 138517191, 136502014, 160914452, 176523776],[3527403, 3527403, 3527403, 3527403, 3527403, 3527403, 3527403, 4583627, 3166595, 3166595, 2218169, 3721596, 1875786, 1875786, 1875786, 1875786, 3721596, 3721596, 3721596, 3721596, 5190788, 2806890, 2851143, 2389190, 2157011]⟩,
⟨65075,99191060525,27343433906,0,61995776,0,61995776,[120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 93089053, 132557855, 132557855, 175526969, 108548598, 202924354, 229802634, 229802634, 229802634, 108548598, 108548598, 108548598, 108548598, 78450305, 143535743, 141736863, 161166255, 176732181],[3253818, 3253818, 3253818, 3253818, 3253818, 3253818, 3253818, 4266307, 2937755, 2937755, 2169051, 3634152, 1838152, 1616814, 1616814, 1616814, 3634152, 3634152, 3634152, 3634152, 5100986, 2696685, 2736188, 2384997, 2154494]⟩]
private theorem success : checkAll pk2_20_4_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_4_4_0 lg mn ≤ 113483636362179616 := by decide +kernel
theorem cert : Cert pk2_20_4_4_0 ![5000000000000,1490000000000,0,0] 113483636362179616 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_4_4_0 113483636362179616 ≤ 116013498360746217 := by decide +kernel
end pk2_20_4_4_0_v

namespace pk2_21_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754153824421,0,0,325053333],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2053651791652,114017243294,9344018043,0],
![0,0,1678046698,539938883],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1268190020385,204919255591,82309285004,1503787625],
![6701189126324,210471802966,0,0],
![0,0,0,0],
![41617060137217,630064314136,44862539728,0],
![17337171977006,216552425277,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1935069971902,114529293314,19693250427,451636679]
  | some i => match i.val with
    | 1 => ![440467522995,117557923193,19723257915,406651362]
    | 3 => ![440467522995,117557923193,19723257915,406651362]
    | 4 => ![440467522995,117557923193,19723257915,406651362]
    | 5 => ![1873480893742,114068593145,19693250427,456117151]
    | 7 => ![1889593583942,114068593145,19693250427,451636679]
    | 9 => ![1726134147416,114068593145,21654492805,497399827]
    | 10 => ![2050184499802,116196620658,20516102427,423026865]
    | 12 => ![1986492947416,115349598497,23134681893,429083471]
    | 13 => ![1944201268822,114068593145,19693250427,451636679]
    | 15 => ![1967954823822,115005595246,19693250427,451636679]
    | 16 => ![2227743747416,119132481881,23158296997,378960311]
    | 17 => ![2124119467482,117267490306,21255952827,399668924]
    | 18 => ![2448001424562,123490434867,26733990757,342256755]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,117235978969,19722182203,135946600,2863339,100334165,3946792,[80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 158467783, 97998933, 207533203, 207533203, 207533203, 207533203, 97998933, 97998933, 97998933, 97998933, 70336738, 137165290, 133283254, 159592557, 175429710],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 2429934, 4045507, 1800199, 1800199, 1800199, 1800199, 4045507, 4045507, 4045507, 4045507, 5708377, 2836578, 2921825, 2411203, 2170225]⟩,
⟨66736,117235978969,19722182203,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998932, 207533203, 207533203, 207533203, 170456466, 97998933, 97998933, 97998933, 97998933, 70336738, 137165290, 133283254, 159592557, 175429710],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 2429934, 4045507, 1800199, 1800199, 1800199, 2230291, 4045507, 4045507, 4045507, 4045507, 5708377, 2836578, 2921825, 2411203, 2170225]⟩,
⟨66736,117235978969,19722182203,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998933, 207533203, 207533203, 207533203, 207533203, 97998933, 97998933, 97998933, 97998933, 70336738, 137165290, 133283254, 159592557, 175429710],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 2429934, 4045507, 1800199, 1800199, 1800199, 1800199, 4045507, 4045507, 4045507, 4045507, 5708377, 2836578, 2921825, 2411203, 2170225]⟩,
⟨53888,113974958739,12086937594,0,61995776,0,61995776,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 191586108, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 80908897, 137165290, 133283254, 161643121, 175429710],[3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 1975092, 3566814, 1800199, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 4935816, 2836578, 2921825, 2377056, 2170225]⟩,
⟨49888,113974958739,10005001930,0,61995776,0,61995776,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 170456466, 110485302, 207533203, 207533203, 207533203, 202924354, 110485302, 110485302, 110485302, 110485302, 81159827, 137165290, 133283254, 161691791, 175429710],[3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 2230291, 3566814, 1800199, 1800199, 1800199, 1838152, 3566814, 3566814, 3566814, 3566814, 4920893, 2836578, 2921825, 2376246, 2170225]⟩,
⟨53272,113974958739,13144901788,0,61995776,0,61995776,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 184397763, 114034434, 220786988, 220786988, 170456466, 220786988, 114034434, 114034434, 114034434, 114034434, 78614206, 137165290, 135596415, 161198045, 176758492],[3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 2061911, 3443413, 1691057, 1691057, 2230291, 1691057, 3443413, 3443413, 3443413, 3443413, 5089649, 2836578, 2871029, 2384468, 2154176]⟩,
⟨58946,116179877941,15178617587,0,61995776,0,61995776,[138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619600, 138619600, 138619601, 138619601, 200206639, 113445200, 213093011, 213093011, 213093011, 213093011, 113445200, 113445200, 113445200, 113445200, 83660776, 138163897, 134253598, 162176872, 176343990],[2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 1870976, 3463901, 1754415, 1754415, 1754415, 1754415, 3463901, 3463901, 3463901, 3463901, 4772152, 2814649, 2900517, 2368168, 2159183]⟩,
⟨51784,115256802047,10169167916,0,61995776,0,61995776,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 170456466, 121889339, 230788266, 230788266, 230788266, 230788266, 121889339, 121889339, 121889339, 121889339, 82668879, 138229210, 137341921, 161984485, 177409389],[2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2230291, 3215778, 1608698, 1608698, 1608698, 1608698, 3215778, 3215778, 3215778, 3215778, 4831144, 2813214, 2832699, 2371372, 2146315]⟩,
⟨46746,113980531520,7958377465,0,61995776,0,61995776,[127806085, 127806085, 127806085, 127806085, 127806085, 127806085, 127806085, 127806085, 127806085, 127806085, 170456466, 110485302, 207533203, 202924354, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 82010256, 137165290, 133283254, 161856739, 175429710],[3050118, 3050118, 3050118, 3050118, 3050118, 3050118, 3050118, 3050118, 3050118, 3050118, 2230291, 3566814, 1800199, 1838152, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 4870314, 2836578, 2921825, 2373499, 2170225]⟩,
⟨49416,114988134672,9624916087,0,61995776,0,61995776,[133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 133059793, 133059793, 196195050, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 82380181, 137165290, 133283254, 161928489, 175429710],[2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 1919427, 3566814, 1800199, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 4848314, 2836578, 2921825, 2372304, 2170225]⟩,
⟨48940,119041923072,9440945461,0,61995776,0,61995776,[150624957, 150624957, 150624957, 150624957, 150624957, 150624957, 150624957, 150624957, 150624957, 150624957, 208868910, 122950643, 230947828, 202924354, 230947828, 230947828, 122950643, 122950643, 122950643, 122950643, 86425979, 141370830, 137369769, 162713207, 178012516],[2560538, 2560538, 2560538, 2560538, 2560538, 2560538, 2560538, 2560538, 2560538, 2560538, 1789200, 3186063, 1607384, 1838152, 1607384, 1607384, 3186063, 3186063, 3186063, 3186063, 4607695, 2744226, 2832087, 2359236, 2139031]⟩,
⟨54848,117251410459,11894991701,0,61995776,0,61995776,[143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618592, 143618592, 143618593, 143618593, 170456466, 116106534, 218092003, 218092003, 218092003, 202924354, 116106534, 116106534, 116106534, 116106534, 84812197, 139061774, 135126063, 162400200, 177166046],[2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2230291, 3377687, 1713249, 1713249, 1713249, 1838152, 3377687, 3377687, 3377687, 3377687, 4703673, 2794932, 2881358, 2364449, 2149254]⟩,
⟨50132,123402504521,7923493690,0,61995776,0,61995776,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 219614242, 135812850, 250671240, 255107921, 255107921, 202924354, 135812850, 135812850, 135812850, 135812850, 89856145, 144990077, 141586389, 163378518, 178563160],[2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 1700714, 2866276, 1444965, 1422232, 1422232, 1838152, 2866276, 2866276, 2866276, 2866276, 4429592, 2664749, 2739492, 2348157, 2132380]⟩,
⟨57995,114511539438,19353456226,0,61995776,0,61995776,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 194590757, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 81868052, 137165290, 133283254, 161829157, 175429710],[2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 1938803, 3566814, 1800199, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 4878772, 2836578, 2921825, 2373958, 2170225]⟩]
private theorem success : checkAll pk2_21_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_0_0_0 lg mn ≤ 120074248730266739 := by decide +kernel
theorem cert : Cert pk2_21_0_0_0 ![5000000000000,1490000000000,0,0] 120074248730266739 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_0_0_0 120074248730266739 ≤ 122521120915785550 := by decide +kernel
end pk2_21_0_0_0_v

namespace pk2_21_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754153824421,0,0,325053333],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2053651791652,114017243294,9344018043,0],
![0,0,1678046698,539938883],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1268190020385,204919255591,79025180268,1575875896],
![4974723732661,174932456999,0,0],
![0,0,0,0],
![41607336782235,678771120504,43010539238,0],
![16790647291951,203384964877,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1935070168627,114529293314,19693250953,451636679]
  | some i => match i.val with
    | 1 => ![440467756695,117569598712,19723257915,406651362]
    | 3 => ![440467756695,117569598712,19723257915,406651362]
    | 4 => ![440467756695,117569598712,19723257915,406651362]
    | 5 => ![1873480759407,114059064450,19693250953,456117151]
    | 7 => ![1889593449607,114059064450,19693250953,451636679]
    | 9 => ![1726133981116,114059064450,21654479123,497399827]
    | 10 => ![2050184365467,116196620119,20516102053,423026865]
    | 12 => ![1986492781116,115340325988,23134668211,429083471]
    | 13 => ![1944201134487,114059064450,19693250953,451636679]
    | 15 => ![1967954689487,115005595246,19693250953,451636679]
    | 16 => ![2271227181116,119917776315,22727692705,371714231]
    | 17 => ![2124119333147,117267490306,21255953353,399697965]
    | 18 => ![2448001581116,123482404718,26733977075,342256755]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,117235978969,19722182203,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998932, 207533203, 207533203, 207533203, 207533203, 97998932, 97998932, 97998932, 97998932, 70336738, 133179726, 129410489, 154348225, 169722927],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 2429934, 4045507, 1800199, 1800199, 1800199, 1800199, 4045507, 4045507, 4045507, 4045507, 5708377, 2924099, 3006869, 2498535, 2242506]⟩,
⟨66736,117235978969,19722182203,135946601,2863339,100334165,3946792,[80772199, 80772199, 80772199, 80772199, 80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 158467783, 97998932, 207533203, 207533203, 207533203, 170456466, 97998932, 97998932, 97998932, 97998932, 70336738, 133179726, 129410489, 154348225, 169722927],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 2429934, 4045507, 1800199, 1800199, 1800199, 2230291, 4045507, 4045507, 4045507, 4045507, 5708377, 2924099, 3006869, 2498535, 2242506]⟩,
⟨66736,117235978969,19722182203,135946601,2863339,100334165,3946792,[80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 158467783, 97998933, 207533203, 207533203, 207533203, 207533203, 97998932, 97998933, 97998933, 97998933, 70336738, 133179727, 129410489, 154348225, 169722927],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 2429934, 4045507, 1800199, 1800199, 1800199, 1800199, 4045507, 4045507, 4045507, 4045507, 5708377, 2924099, 3006869, 2498535, 2242506]⟩,
⟨53888,113974958739,12086937594,0,61995776,0,61995776,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 191586108, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 80908897, 133179726, 129410489, 156398788, 169722927],[3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 1975092, 3566814, 1800199, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 4935816, 2924099, 3006869, 2464388, 2242506]⟩,
⟨49888,113974958739,10005001930,0,61995776,0,61995776,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 170456466, 110485302, 207533203, 207533203, 207533203, 202924354, 110485302, 110485302, 110485302, 110485302, 81159827, 133179726, 129410489, 156447458, 169722927],[3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 2230291, 3566814, 1800199, 1800199, 1800199, 1838152, 3566814, 3566814, 3566814, 3566814, 4920893, 2924099, 3006869, 2463578, 2242506]⟩,
⟨53272,113974958739,13144901788,0,61995776,0,61995776,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 184397763, 114034434, 220786988, 220786988, 170456466, 220786988, 114034434, 114034434, 114034434, 114034434, 78614206, 133179726, 131723650, 155953712, 171051708],[3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 2061911, 3443413, 1691057, 1691057, 2230291, 1691057, 3443413, 3443413, 3443413, 3443413, 5089649, 2924099, 2956073, 2471800, 2223102]⟩,
⟨58946,116179877941,15178617587,0,61995776,0,61995776,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 200206639, 113445200, 213093011, 213093011, 213093011, 213093011, 113445200, 113445200, 113445200, 113445200, 83660776, 134178333, 130380833, 156932539, 170637206],[2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 1870976, 3463901, 1754415, 1754415, 1754415, 1754415, 3463901, 3463901, 3463901, 3463901, 4772152, 2902170, 2985561, 2455500, 2228108]⟩,
⟨51784,115256802047,10169167916,0,61995776,0,61995776,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 170456466, 121889339, 230788266, 230788266, 230788266, 230788266, 121889339, 121889339, 121889339, 121889339, 82668879, 134072584, 133469156, 156740152, 171702605],[2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2230291, 3215778, 1608698, 1608698, 1608698, 1608698, 3215778, 3215778, 3215778, 3215778, 4831144, 2904492, 2917743, 2458703, 2215240]⟩,
⟨46746,113980531520,7958377465,0,61995776,0,61995776,[127806085, 127806085, 127806085, 127806085, 127806085, 127806085, 127806085, 127806085, 127806085, 127806085, 170456466, 110485302, 207533203, 202924354, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 82010256, 133179726, 129410489, 156612406, 169722927],[3050118, 3050118, 3050118, 3050118, 3050118, 3050118, 3050118, 3050118, 3050118, 3050118, 2230291, 3566814, 1800199, 1838152, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 4870314, 2924099, 3006869, 2460831, 2242506]⟩,
⟨49416,114988134672,9624916087,0,61995776,0,61995776,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 133059792, 196195050, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 82380181, 133179726, 129410489, 156684156, 169722927],[2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 1919427, 3566814, 1800199, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 4848314, 2924099, 3006869, 2459636, 2242506]⟩,
⟨48940,119902788947,9261875875,0,61995776,0,61995776,[153565004, 153565004, 153565004, 153565004, 153565004, 153565004, 153565004, 153565004, 153565004, 153565004, 210990253, 121401746, 228038414, 228038414, 228038414, 228038414, 121401746, 121401746, 121401746, 121401746, 87103162, 136862701, 132989229, 157600220, 172414441],[2511578, 2511578, 2511578, 2511578, 2511578, 2511578, 2511578, 2511578, 2511578, 2511578, 1771731, 3229430, 1631342, 1631342, 1631342, 1631342, 3229430, 3229430, 3229430, 3229430, 4568636, 2843222, 2928282, 2444381, 2206643]⟩,
⟨54848,117251410459,11894991701,0,61995776,0,61995776,[143618593, 143618593, 143618593, 143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618592, 170456466, 116106534, 218092003, 218092003, 218092003, 202924354, 116106534, 116106534, 116106534, 116106534, 84812197, 135076210, 131253298, 157155867, 171459263],[2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2230291, 3377687, 1713249, 1713249, 1713249, 1838152, 3377687, 3377687, 3377687, 3377687, 4703673, 2882453, 2966402, 2451781, 2218179]⟩,
⟨50132,123402504521,7923493690,0,61995776,0,61995776,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 219614242, 135812850, 250671240, 250671240, 250671240, 202924354, 135812850, 135812850, 135812850, 135812850, 89856145, 139746406, 137713624, 158134185, 172856377],[2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 1700714, 2866276, 1444965, 1444965, 1444965, 1838152, 2866276, 2866276, 2866276, 2866276, 4429592, 2779897, 2824536, 2435489, 2201305]⟩,
⟨57995,114511539438,19353456226,0,61995776,0,61995776,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 194590757, 110485303, 207533203, 207533203, 207533203, 207533203, 110485303, 110485303, 110485303, 110485303, 81868052, 133179726, 129410489, 156584825, 169722927],[2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 2975558, 1938803, 3566814, 1800199, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 4878772, 2924099, 3006869, 2461290, 2242506]⟩]
private theorem success : checkAll pk2_21_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_16_0_0 lg mn ≤ 118000107071373569 := by decide +kernel
theorem cert : Cert pk2_21_16_0_0 ![5000000000000,1490000000000,0,0] 118000107071373569 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_16_0_0 118000107071373569 ≤ 120446979256892380 := by decide +kernel
end pk2_21_16_0_0_v

namespace pk2_21_17_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754153824420,0,0,325053333],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2053651791652,114456800965,10922864446,542715211],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1268190020385,204919255591,0,1434965833],
![4974723732660,175145315104,79025180268,0],
![0,0,0,140311248],
![41607336782235,678558262398,20586538487,0],
![16790647291951,203597822983,22424000752,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1812443558268,113406648674,19792451247,473218255]
  | some i => match i.val with
    | 1 => ![440467756697,117130041042,19822458210,406651362]
    | 3 => ![440467756697,117130041042,19822458210,406651362]
    | 4 => ![440467756697,117130041042,19822458210,406651362]
    | 5 => ![1873480759408,113857085847,19792451247,456117151]
    | 7 => ![1889593449608,113993167810,19792451247,451602855]
    | 9 => ![1726133981117,113406651674,21715739898,497399827]
    | 10 => ![2050184365468,116196620658,20516102547,423699683]
    | 12 => ![1986492781117,115340051798,23134667770,429083471]
    | 13 => ![2457669897528,114082453581,19792451247,448860351]
    | 15 => ![1967954689488,115005594707,19792451247,448860351]
    | 16 => ![2273868781117,119970060567,22754127208,371274079]
    | 17 => ![2124119333148,117267489767,21255952947,399698964]
    | 18 => ![2448001581117,123482127528,26833177370,342256755]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116796421298,19821382498,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998932, 207533203, 207533203, 207533203, 207533203, 97998932, 97998932, 97998932, 97998932, 70336738, 133179726, 129410489, 154348225, 169722927],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 2429934, 4045507, 1800199, 1800199, 1800199, 1800199, 4045507, 4045507, 4045507, 4045507, 5708377, 2924099, 3006869, 2498535, 2242506]⟩,
⟨66736,116796421298,19821382498,135946601,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998932, 207533203, 207533203, 207533203, 202924354, 97998932, 97998932, 97998932, 97998932, 70336738, 133179726, 129410489, 154348225, 169722927],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 2429934, 4045507, 1800199, 1800199, 1800199, 1838152, 4045507, 4045507, 4045507, 4045507, 5708377, 2924099, 3006869, 2498535, 2242506]⟩,
⟨66736,116796421298,19821382498,135946601,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998932, 207533203, 207533203, 202924354, 170456466, 97998933, 97998933, 97998933, 97998933, 70336738, 133179726, 129410489, 154348225, 169722927],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 2429934, 4045507, 1800199, 1800199, 1838152, 2230291, 4045507, 4045507, 4045507, 4045507, 5708377, 2924099, 3006869, 2498535, 2242506]⟩,
⟨53888,113838701985,12117164022,0,61995776,0,61995776,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 191586108, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 80908897, 133179726, 129410489, 156398788, 169722927],[3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 1975092, 3566814, 1800199, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 4935816, 2924099, 3006869, 2464388, 2242506]⟩,
⟨49888,113974958739,10005001930,0,61995776,0,61995776,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761529, 127761529, 127761529, 127761529, 192372173, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 81159827, 133179726, 129410489, 156447458, 169722927],[3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 1965599, 3566814, 1800199, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 4920893, 2924099, 3006869, 2463578, 2242506]⟩,
⟨53272,113322542962,13282439455,0,61995776,0,61995776,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 184397763, 114034434, 220530643, 220530643, 220530643, 220530643, 114034434, 114034434, 114034434, 114034434, 78614206, 133179727, 131678910, 155953712, 171051708],[3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 2061911, 3443413, 1693167, 1693167, 1693167, 1693167, 3443413, 3443413, 3443413, 3443413, 5089649, 2924099, 2957056, 2471800, 2223102]⟩,
⟨58946,116179877941,15178617587,0,61995776,0,61995776,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619601, 138619600, 138619600, 138619600, 170456466, 113088365, 212422739, 212422739, 212422739, 212422739, 113088365, 113088365, 113088365, 113088365, 83660776, 134057944, 130263851, 156932539, 170526984],[2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2230291, 3476308, 1759935, 1759935, 1759935, 1759935, 3476308, 3476308, 3476308, 3476308, 4772152, 2904813, 2988130, 2455500, 2229439]⟩,
⟨51784,115256802047,10169167916,0,61995776,0,61995776,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 197099425, 121889339, 230117994, 230117994, 230117994, 230117994, 121889339, 121889339, 121889339, 121889339, 82668879, 134527019, 133352174, 156740152, 171702605],[2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 1908504, 3215778, 1614217, 1614217, 1614217, 1614217, 3215778, 3215778, 3215778, 3215778, 4831144, 2894513, 2920312, 2458703, 2215240]⟩,
⟨46746,114064363082,7940304199,0,61995776,0,61995776,[128476358, 128476358, 128476358, 128476358, 128476358, 128476358, 128476358, 128476358, 128476358, 128476358, 207533203, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 90006714, 133179726, 129410489, 158163390, 169722927],[3031352, 3031352, 3031352, 3031352, 3031352, 3031352, 3031352, 3031352, 3031352, 3031352, 1800199, 3566814, 1800199, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 4421987, 2924099, 3006869, 2435003, 2242506]⟩,
⟨49416,114988134672,9624916087,0,61995776,0,61995776,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 170456466, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 82380181, 133179726, 129410489, 156684156, 169722927],[2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2230291, 3566814, 1800199, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 4848314, 2924099, 3006869, 2459636, 2242506]⟩,
⟨48940,119955086525,9250997402,0,61995776,0,61995776,[153743612, 153743612, 153743612, 153743612, 153743612, 153743612, 153743612, 153743612, 153743612, 153743612, 211119124, 121139996, 227546750, 227546750, 227546750, 227546750, 121139996, 121139996, 121139996, 121139996, 87144301, 136774393, 132903419, 157608199, 172421045],[2508604, 2508604, 2508604, 2508604, 2508604, 2508604, 2508604, 2508604, 2508604, 2508604, 1770670, 3236758, 1635391, 1635391, 1635391, 1635391, 3236758, 3236758, 3236758, 3236758, 4566558, 2845161, 2930166, 2444248, 2206563]⟩,
⟨54848,117251410459,11894991701,0,61995776,0,61995776,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 203813581, 115749699, 217421731, 217421731, 217421731, 217421731, 115749699, 115749699, 115749699, 115749699, 84812197, 134955821, 131136317, 157155867, 171349040],[2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 1830829, 3387678, 1718769, 1718769, 1718769, 1718769, 3387678, 3387678, 3387678, 3387678, 4703673, 2885096, 2968971, 2451781, 2219510]⟩,
⟨50132,123402504521,7923493690,0,61995776,0,61995776,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 219614242, 135812850, 255107921, 255107921, 255107921, 255107921, 135812850, 135812850, 135812850, 135812850, 89856145, 140200840, 137713624, 158134185, 172856377],[2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 1700714, 2866276, 1422232, 1422232, 1422232, 1422232, 2866276, 2866276, 2866276, 2866276, 4429592, 2769918, 2824536, 2435489, 2201305]⟩,
⟨51867,113322542962,15135133252,0,61995776,0,61995776,[122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 170456466, 110485302, 202924354, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 79958338, 133179726, 129410489, 156214419, 169722927],[3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 2230291, 3566814, 1838152, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 4996672, 2924099, 3006869, 2467458, 2242506]⟩]
private theorem success : checkAll pk2_21_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_17_0_0 lg mn ≤ 117090302630833022 := by decide +kernel
theorem cert : Cert pk2_21_17_0_0 ![5000000000000,1490000000000,0,0] 117090302630833022 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_17_0_0 117090302630833022 ≤ 119465344085510469 := by decide +kernel
end pk2_21_17_0_0_v

namespace pk2_21_17_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754153824420,0,0,325053333],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2053651791652,30084517680,8562694406,0],
![0,84372283286,2360170041,542715211],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1268190020385,380064570695,79025180268,374438018],
![4974723732660,0,0,1200839062],
![0,0,0,0],
![39519862103638,694389916755,36834768913,0],
![16133335159506,187766168626,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1812443574245,113406648673,19792451272,473218255]
  | some i => match i.val with
    | 1 => ![440467767739,117144067804,19822458210,406651362]
    | 3 => ![440467767739,117144067804,19822458210,406651362]
    | 4 => ![440467767739,117144067804,19822458210,406651362]
    | 5 => ![1873480775385,113857086386,19792451272,456117151]
    | 7 => ![1889593465585,113993167271,19792451272,451602855]
    | 9 => ![1726133992159,113406648673,20988354172,497770463]
    | 10 => ![2050184381445,116196620119,20516102572,423699683]
    | 12 => ![1986492792159,115340051797,23134651635,429083471]
    | 13 => ![2457669913505,114082453581,19792451272,448860351]
    | 15 => ![1967954705465,115005595246,19792451272,448860351]
    | 16 => ![2262521992159,119745496031,22866485375,373164779]
    | 17 => ![2124119349125,117267489767,21255952972,399698965]
    | 18 => ![2448001592159,123482127527,26833161235,342256755]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116796421298,19821382498,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998932, 207533203, 207533203, 207533203, 202924354, 97998932, 97998932, 97998932, 97998932, 70336738, 133179726, 129410489, 148042798, 162860960],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 2429934, 4045507, 1800199, 1800199, 1800199, 1838152, 4045507, 4045507, 4045507, 4045507, 5708377, 2924099, 3006869, 2603537, 2356776]⟩,
⟨66736,116796421298,19821382498,135946601,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998933, 207533203, 207533203, 207533203, 207533203, 97998933, 97998933, 97998933, 97998933, 70336738, 133179726, 129410489, 148042798, 162860960],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 2429934, 4045507, 1800199, 1800199, 1800199, 1800199, 4045507, 4045507, 4045507, 4045507, 5708377, 2924099, 3006869, 2603537, 2356776]⟩,
⟨66736,116796421298,19821382498,135946601,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998932, 207533203, 207533203, 207533203, 207533203, 97998933, 97998933, 97998933, 97998933, 70336738, 133179726, 129410489, 148042798, 162860960],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 2429934, 4045507, 1800199, 1800199, 1800199, 1800199, 4045507, 4045507, 4045507, 4045507, 5708377, 2924099, 3006869, 2603537, 2356776]⟩,
⟨53888,113838701985,12117164022,0,61995776,0,61995776,[126672092, 126672092, 126672092, 126672092, 126672092, 126672093, 126672092, 126672092, 126672092, 126672092, 191586108, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 80908897, 133179726, 129410489, 150093361, 162860960],[3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 1975092, 3566814, 1800199, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 4935816, 2924099, 3006869, 2569390, 2356776]⟩,
⟨49888,113974958739,10005001930,0,61995776,0,61995776,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 191586108, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 81159827, 133179726, 129410489, 150142031, 162860960],[3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 1975092, 3566814, 1800199, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 4920893, 2924099, 3006869, 2568580, 2356776]⟩,
⟨53272,113322542962,13282439455,0,61995776,0,61995776,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 184397763, 114034434, 215613633, 215613633, 215613633, 215613633, 114034434, 114034434, 114034434, 114034434, 78614206, 133179726, 130820753, 149648285, 164189741],[3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 2061911, 3443413, 1733658, 1733658, 1733658, 1733658, 3443413, 3443413, 3443413, 3443413, 5089649, 2924099, 2975900, 2576802, 2334648]⟩,
⟨58946,116179877941,15178617587,0,61995776,0,61995776,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 170456466, 113088365, 202924354, 212422739, 212422739, 212422739, 113088365, 113088365, 113088365, 113088365, 83660776, 134057944, 130263851, 150627112, 163665017],[2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2230291, 3476308, 1838152, 1759935, 1759935, 1759935, 3476308, 3476308, 3476308, 3476308, 4772152, 2904813, 2988130, 2560502, 2343386]⟩,
⟨51784,115256802047,10169167916,0,61995776,0,61995776,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 197099425, 121889339, 230117994, 230117994, 202924354, 230117994, 121889339, 121889339, 121889339, 121889339, 82668879, 134527019, 133352174, 150434725, 164840638],[2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 1908504, 3215778, 1614217, 1614217, 1838152, 1614217, 3215778, 3215778, 3215778, 3215778, 4831144, 2894513, 2920312, 2563705, 2323809]⟩,
⟨46746,114064363082,7940304199,0,61995776,0,61995776,[128476358, 128476358, 128476358, 128476358, 128476358, 128476358, 128476358, 128476358, 128476358, 128476358, 170456466, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 90006714, 133179726, 129410489, 151857963, 162860960],[3031352, 3031352, 3031352, 3031352, 3031352, 3031352, 3031352, 3031352, 3031352, 3031352, 2230291, 3566814, 1800199, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 4421987, 2924099, 3006869, 2540005, 2356776]⟩,
⟨49416,114988134672,9624916087,0,61995776,0,61995776,[133059792, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 133059793, 133059792, 133059792, 191586108, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 82380181, 133179726, 129410489, 150378729, 162860960],[2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 1975092, 3566814, 1800199, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 4848314, 2924099, 3006869, 2564638, 2356776]⟩,
⟨48940,119730452966,9297723657,0,61995776,0,61995776,[152976438, 152976438, 152976438, 152976438, 152976438, 152976438, 152976438, 152976438, 152976438, 152976438, 170456466, 121544164, 228305930, 228305930, 228305930, 228305930, 121544164, 121544164, 121544164, 121544164, 86967597, 136910750, 133035918, 151268499, 165530711],[2521379, 2521379, 2521379, 2521379, 2521379, 2521379, 2521379, 2521379, 2521379, 2521379, 2230291, 3225442, 1629139, 1629139, 1629139, 1629139, 3225442, 3225442, 3225442, 3225442, 4575483, 2842167, 2927257, 2549821, 2312318]⟩,
⟨54848,117251410459,11894991701,0,61995776,0,61995776,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 170456466, 115749699, 217421731, 217421731, 217421731, 217421731, 115749699, 115749699, 115749699, 115749699, 84812197, 134955821, 131136317, 150850440, 164487073],[2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2230291, 3387678, 1718769, 1718769, 1718769, 1718769, 3387678, 3387678, 3387678, 3387678, 4703673, 2885096, 2968971, 2556783, 2329697]⟩,
⟨50132,123402504521,7923493690,0,61995776,0,61995776,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 219614242, 135812850, 255107921, 202924354, 202924354, 255107921, 135812850, 135812850, 135812850, 135812850, 89856145, 140200840, 137713624, 151828758, 165994410],[2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 1700714, 2866276, 1422232, 1838152, 1838152, 1422232, 2866276, 2866276, 2866276, 2866276, 4429592, 2769918, 2824536, 2540491, 2304596]⟩,
⟨51867,113322542962,15135133252,0,61995776,0,61995776,[122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 188608388, 110485302, 202924354, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 79958338, 133179726, 129410489, 149908992, 162860960],[3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 2011057, 3566814, 1838152, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 4996672, 2924099, 3006869, 2572460, 2356776]⟩]
private theorem success : checkAll pk2_21_17_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_17_16_0 lg mn ≤ 115134453425668188 := by decide +kernel
theorem cert : Cert pk2_21_17_16_0 ![5000000000000,1490000000000,0,0] 115134453425668188 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_17_16_0 115134453425668188 ≤ 117509494880345635 := by decide +kernel
end pk2_21_17_16_0_v

namespace pk2_21_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754153824420,0,0,325053333],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2053651791652,114456800965,10922864446,542715211],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1268190020385,204919255591,0,1503188809],
![6701189126324,210684661072,82309285004,0],
![0,0,0,0],
![41617060137217,629851456030,21623763808,0],
![17337171977006,216765283383,23238775920,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1812443361542,113416177368,19792450722,473218255]
  | some i => match i.val with
    | 1 => ![440467522996,117118365522,19822458210,406651362]
    | 3 => ![440467522996,117118365522,19822458210,406651362]
    | 4 => ![440467522996,117118365522,19822458210,406651362]
    | 5 => ![1873480893742,113857086386,19792450722,456117151]
    | 7 => ![1889593583942,113993167271,19792450722,451602855]
    | 9 => ![1726134147416,113416098586,21715753580,497399827]
    | 10 => ![2050184499802,116196620658,20516102022,423699683]
    | 12 => ![1986492947416,115349212958,23134681452,429083471]
    | 13 => ![2457669700802,114082453581,19792450722,448860351]
    | 15 => ![1967954823822,115005595246,19792450722,448860351]
    | 16 => ![2273868547416,119970060567,22754137724,371274079]
    | 17 => ![2124119467482,117267489767,21255953322,399669924]
    | 18 => ![2448001424562,123490049328,26833191052,342256755]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116796421298,19821382498,135946600,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998932, 207533203, 207533203, 207533203, 207533203, 97998932, 97998932, 97998932, 97998932, 70336738, 137165290, 133283254, 159592557, 175429710],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 2429934, 4045507, 1800199, 1800199, 1800199, 1800199, 4045507, 4045507, 4045507, 4045507, 5708377, 2836578, 2921825, 2411203, 2170225]⟩,
⟨66736,116796421298,19821382498,135946601,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998933, 207533203, 207533203, 207533203, 202924354, 97998933, 97998933, 97998933, 97998933, 70336739, 137165290, 133283254, 159592557, 175429710],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 2429934, 4045507, 1800199, 1800199, 1800199, 1838152, 4045507, 4045507, 4045507, 4045507, 5708377, 2836578, 2921825, 2411203, 2170225]⟩,
⟨66736,116796421298,19821382498,135946601,2863339,100334165,3946792,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998933, 207533203, 207533203, 207533203, 202924354, 97998932, 97998933, 97998933, 97998933, 70336738, 137165290, 133283254, 159592557, 175429710],[4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 4943946, 2429934, 4045507, 1800199, 1800199, 1800199, 1838152, 4045507, 4045507, 4045507, 4045507, 5708377, 2836578, 2921825, 2411203, 2170225]⟩,
⟨53888,113838701985,12117164022,0,61995776,0,61995776,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672093, 191586108, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 80908897, 137165290, 133283254, 161643121, 175429710],[3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 3081868, 1975092, 3566814, 1800199, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 4935816, 2836578, 2921825, 2377056, 2170225]⟩,
⟨49888,113974958739,10005001930,0,61995776,0,61995776,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 192372173, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 81159827, 137165290, 133283254, 161691791, 175429710],[3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 3051366, 1965599, 3566814, 1800199, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 4920893, 2836578, 2921825, 2376246, 2170225]⟩,
⟨53272,113322542962,13282439455,0,61995776,0,61995776,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 184397763, 114034434, 220530643, 220530643, 220530643, 220530643, 114034434, 114034434, 114034434, 114034434, 78614206, 137165291, 135551675, 161198045, 176758492],[3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 3360805, 2061911, 3443413, 1693167, 1693167, 1693167, 1693167, 3443413, 3443413, 3443413, 3443413, 5089649, 2836577, 2872012, 2384468, 2154176]⟩,
⟨58946,116179877941,15178617587,0,61995776,0,61995776,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619601, 138619601, 170456466, 113088365, 212422739, 212422739, 212422739, 212422739, 113088365, 113088365, 113088365, 113088365, 83660776, 138043508, 134136616, 162176872, 176233767],[2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2804642, 2230291, 3476308, 1759935, 1759935, 1759935, 1759935, 3476308, 3476308, 3476308, 3476308, 4772152, 2817292, 2903086, 2368168, 2160514]⟩,
⟨51784,115256802047,10169167916,0,61995776,0,61995776,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 197099425, 121889339, 230117994, 230117994, 202924354, 230117994, 121889339, 121889339, 121889339, 121889339, 82668879, 138770710, 137224939, 161984485, 177409389],[2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 2899208, 1908504, 3215778, 1614217, 1614217, 1838152, 1614217, 3215778, 3215778, 3215778, 3215778, 4831144, 2801323, 2835268, 2371372, 2146315]⟩,
⟨46746,114064363082,7940304199,0,61995776,0,61995776,[128476358, 128476358, 128476358, 128476358, 128476358, 128476358, 128476358, 128476358, 128476358, 128476358, 207533203, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 90006714, 137165290, 133283254, 163407722, 175429710],[3031352, 3031352, 3031352, 3031352, 3031352, 3031352, 3031352, 3031352, 3031352, 3031352, 1800199, 3566814, 1800199, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 4421987, 2836578, 2921825, 2347671, 2170225]⟩,
⟨49416,114988134672,9624916087,0,61995776,0,61995776,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 196195050, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 82380181, 137165290, 133283254, 161928489, 175429710],[2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 2926732, 1919427, 3566814, 1800199, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 4848314, 2836578, 2921825, 2372304, 2170225]⟩,
⟨48940,119955086525,9250997402,0,61995776,0,61995776,[153743612, 153743612, 153743612, 153743612, 153743612, 153743612, 153743612, 153743612, 153743612, 153743612, 211119124, 121139996, 227546750, 227546750, 227546750, 227546750, 121139996, 121139996, 121139996, 121139996, 87144301, 140759957, 136776184, 162852532, 178127828],[2508604, 2508604, 2508604, 2508604, 2508604, 2508604, 2508604, 2508604, 2508604, 2508604, 1770670, 3236758, 1635391, 1635391, 1635391, 1635391, 3236758, 3236758, 3236758, 3236758, 4566558, 2757640, 2845122, 2356916, 2137638]⟩,
⟨54848,117251410459,11894991701,0,61995776,0,61995776,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 203813581, 115749699, 217421731, 217421731, 217421731, 217421731, 115749699, 115749699, 115749699, 115749699, 84812197, 138941385, 135009082, 162400200, 177055824],[2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 2694866, 1830829, 3387678, 1718769, 1718769, 1718769, 1718769, 3387678, 3387678, 3387678, 3387678, 4703673, 2797575, 2883927, 2364449, 2150585]⟩,
⟨50132,123402504521,7923493690,0,61995776,0,61995776,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 219614242, 135812850, 250671240, 255107921, 250671240, 202924354, 135812850, 135812850, 135812850, 135812850, 89856145, 145531577, 141586389, 163378518, 178563160],[2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 2312541, 1700714, 2866276, 1444965, 1422232, 1444965, 1838152, 2866276, 2866276, 2866276, 2866276, 4429592, 2652858, 2739492, 2348157, 2132380]⟩,
⟨51867,113322542962,15135133252,0,61995776,0,61995776,[122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 170456466, 110485303, 202924354, 207533203, 207533203, 207533203, 110485303, 110485303, 110485303, 110485303, 79958338, 137165290, 133283254, 161458751, 175429710],[3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 3197416, 2230291, 3566814, 1838152, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 4996672, 2836578, 2921825, 2380126, 2170225]⟩]
private theorem success : checkAll pk2_21_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_1_0_0 lg mn ≤ 119164600249107169 := by decide +kernel
theorem cert : Cert pk2_21_1_0_0 ![5000000000000,1490000000000,0,0] 119164600249107169 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_1_0_0 119164600249107169 ≤ 121539641703784616 := by decide +kernel
end pk2_21_1_0_0_v

namespace pk2_21_20_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487318132587,0,0,378820374],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,803620566,0,68121618],
![0,0,0,0],
![0,0,0,0],
![2266579083684,39221985546,10818642593,501954909],
![0,82106273415,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1346840970529,379451807296,0,1387825698],
![4974723732660,0,80089881904,0],
![0,0,0,139006901],
![41607336782235,882156085380,43010539238,0],
![16790647291951,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1496253653572,117139475511,18858678634,476695663]
  | some i => match i.val with
    | 1 => ![440467429085,121053098501,18861978427,406673145]
    | 3 => ![415725206354,121053098501,18861978427,431240375]
    | 4 => ![415725206354,121053098501,18861978427,431240375]
    | 5 => ![1429347420752,106344333511,18831971465,499246719]
    | 7 => ![1448792229852,106344333511,18831971465,492692835]
    | 9 => ![1329850979412,106344333511,18831971465,539799755]
    | 10 => ![1564293104772,106344333511,18831971465,458517793]
    | 12 => ![1401431738941,106344333511,21477887555,509838635]
    | 13 => ![1850476597532,106344333511,18831971465,458517793]
    | 15 => ![1485476988452,106344333511,18831971465,480328027]
    | 16 => ![1651501261032,108172631097,19881815165,429865906]
    | 17 => ![1604608267332,107086027145,19317300065,442261970]
    | 18 => ![1736394938941,109969800831,22754906867,406574003]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2863339,100334165,3946792,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 155837848, 96372540, 200339273, 200339273, 200339273, 200339273, 96372540, 96372540, 96372540, 96372540, 70722064, 133179726, 129410489, 154422962, 169722927],[5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5765058, 5307384, 5307384, 2473729, 4114258, 1869374, 1869374, 1869374, 1869374, 4114258, 4114258, 4114258, 4114258, 5677703, 2924099, 3006869, 2497291, 2242506]⟩,
⟨66736,121052318498,18860902715,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 154630777, 95626068, 200339273, 200339273, 200339273, 200339273, 95626068, 95626068, 95626068, 95626068, 70336738, 133179726, 129410489, 154348225, 169722927],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 2493830, 4145813, 1869374, 1869374, 1869374, 1869374, 4145813, 4145813, 4145813, 4145813, 5708377, 2924099, 3006869, 2498535, 2242506]⟩,
⟨66736,121052318498,18860902715,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 154630777, 95626068, 200339273, 200339273, 200339273, 200339273, 95626068, 95626068, 95626068, 95626068, 70336738, 133179726, 129410489, 154348225, 169722927],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 2493830, 4145813, 1869374, 1869374, 1869374, 1869374, 4145813, 4145813, 4145813, 4145813, 5708377, 2924099, 3006869, 2498535, 2242506]⟩,
⟨53888,106260227800,13798329907,0,61995776,0,61995776,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 170456466, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 78533092, 133179726, 129410489, 155937980, 169722927],[3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3677275, 3373284, 3373284, 2230291, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 5095260, 2924099, 3006869, 2472062, 2242506]⟩,
⟨49888,106260227800,11676384022,0,61995776,0,61995776,[117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 108768140, 117845422, 117845422, 181255279, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 78835914, 133179726, 129410489, 155996715, 169722927],[3329001, 3329001, 3329001, 3329001, 3329001, 3329001, 3329001, 3626518, 3329001, 3329001, 2099865, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 5074313, 2924099, 3006869, 2471084, 2242506]⟩,
⟨53272,106260227800,14771266645,0,61995776,0,61995776,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 175452703, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 76983593, 133179726, 129410489, 155637441, 169722927],[3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3967740, 3647291, 3647291, 2169947, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 5202442, 2924099, 3006869, 2477067, 2242506]⟩,
⟨58946,106260227800,17373921911,0,61995776,0,61995776,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 110767627, 127240336, 127240336, 186890028, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 80634660, 133179726, 129410489, 156345597, 169722927],[3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3556998, 3065958, 3065958, 2031810, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 4952126, 2924099, 3006869, 2465274, 2242506]⟩,
⟨51784,106260227800,12176495281,0,61995776,0,61995776,[113993085, 113993085, 113993085, 113993085, 113993085, 113993085, 113993085, 105212537, 113993085, 113993085, 178944779, 110662224, 218219330, 218219330, 218219330, 218219330, 110662224, 110662224, 110662224, 110662224, 78098347, 133179726, 132531065, 155853657, 170968898],[3444851, 3444851, 3444851, 3444851, 3444851, 3444851, 3444851, 3750144, 3444851, 3444851, 2127771, 3560663, 1712201, 1712201, 1712201, 1712201, 3560663, 3560663, 3560663, 3560663, 5125332, 2924099, 2938343, 2473466, 2224102]⟩,
⟨46746,106260227800,9622799577,0,61995776,0,61995776,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 110767627, 127240336, 127240336, 200339273, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 85091513, 133179726, 129410489, 157210043, 169722927],[3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3556998, 3065958, 3065958, 1869374, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 4687061, 2924099, 3006869, 2450879, 2242506]⟩,
⟨49416,106260227800,11504899375,0,61995776,0,61995776,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 110767627, 120829392, 120829392, 183044962, 106655440, 200339273, 200339273, 170456466, 200339273, 106655440, 106655440, 106655440, 106655440, 79407223, 133179726, 129410489, 156107525, 169722927],[3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3556998, 3245455, 3245455, 2078250, 3699975, 1869374, 1869374, 2230291, 1869374, 3699975, 3699975, 3699975, 3699975, 5034794, 2924099, 3006869, 2469238, 2242506]⟩,
⟨48940,108089382139,11719194637,0,61995776,0,61995776,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 191144490, 110431857, 207432812, 207432812, 207432812, 207432812, 110431857, 110431857, 110431857, 110431857, 81992786, 134453809, 130648512, 156609018, 170889420],[2898754, 2898754, 2898754, 2898754, 2898754, 2898754, 2898754, 3157060, 2898754, 2898754, 1980426, 3568672, 1801026, 1801026, 1801026, 1801026, 3568672, 3568672, 3568672, 3568672, 4871353, 2896120, 2979683, 2460887, 2225062]⟩,
⟨54848,107002290169,14178272569,0,61995776,0,61995776,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519584, 117621765, 130519585, 130519585, 170456466, 108401227, 203618521, 203618521, 203618521, 202924354, 108401227, 108401227, 108401227, 108401227, 81262503, 133696604, 129982811, 156467373, 170262181],[2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 3335263, 2982514, 2982514, 2230291, 3639276, 1832436, 1832436, 1832436, 1838152, 3639276, 3639276, 3639276, 3639276, 4914786, 2912748, 2994301, 2463246, 2233526]⟩,
⟨50132,109887339935,10871264753,0,61995776,0,61995776,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 195286040, 120767914, 226847837, 226847837, 226847837, 226847837, 120767914, 120767914, 120767914, 120767914, 83314867, 135706161, 134036984, 156865447, 171806306],[2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2986020, 2747117, 2747117, 1930406, 3247176, 1641146, 1641146, 1641146, 1641146, 3247176, 3247176, 3247176, 3247176, 4792724, 2868619, 2905274, 2456617, 2213988]⟩,
⟨57995,117138695508,18857591365,0,61995776,0,61995776,[121705977, 121705977, 121705977, 121705977, 121705977, 121705977, 121705977, 112331328, 121705977, 121705977, 183570708, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 79575054, 133179726, 129410489, 156140077, 169722927],[3220912, 3220912, 3220912, 3220912, 3220912, 3220912, 3220912, 3502629, 3220912, 3220912, 2071900, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 5023185, 2924099, 3006869, 2468696, 2242506]⟩]
private theorem success : checkAll pk2_21_20_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_20_0_0 lg mn ≤ 112837598309804863 := by decide +kernel
theorem cert : Cert pk2_21_20_0_0 ![5000000000000,1490000000000,0,0] 112837598309804863 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_20_0_0 112837598309804863 ≤ 115284470495323674 := by decide +kernel
end pk2_21_20_0_0_v

namespace pk2_21_20_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487318132587,0,0,378820374],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,803620566,0,68121618],
![0,0,0,0],
![0,0,0,0],
![2266579083684,121328258961,8828154276,0],
![0,0,1990488317,501954909],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1346840970529,192988279829,80089881904,355354075],
![4974723732660,186463527467,0,1032471623],
![0,0,0,139006901],
![39519862103638,882156085380,13893005610,0],
![16133335159506,0,22941763303,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1496253669549,117139475511,18858678634,476695663]
  | some i => match i.val with
    | 1 => ![440467445062,121053098501,18861978427,406673145]
    | 3 => ![415725217396,121200189656,18861978427,431240375]
    | 4 => ![415725217396,121200189656,18861978427,431240375]
    | 5 => ![1429347436729,106344333511,18831971490,499246719]
    | 7 => ![1448792245829,106344333511,18831971490,492692835]
    | 9 => ![1329850995389,106344333511,18831971490,539799755]
    | 10 => ![1564293120749,106344333511,18831971490,458517793]
    | 12 => ![1401431749983,106344333511,19953345390,509838635]
    | 13 => ![1564293120749,106344333511,18831971490,458517793]
    | 15 => ![1485477004429,106344333511,18831971490,480328027]
    | 16 => ![1651501277009,108172631097,19881815190,429865906]
    | 17 => ![1604608283309,107086027145,19317300090,442261970]
    | 18 => ![1736394949983,109969800831,22754890733,406947940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2863339,100334165,3946792,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 155837848, 96372540, 200339273, 200339273, 200339273, 200339273, 96372540, 96372540, 96372540, 96372540, 70722064, 133179726, 129410489, 148117535, 162860960],[5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5307384, 5765058, 5307384, 5307384, 2473729, 4114258, 1869374, 1869374, 1869374, 1869374, 4114258, 4114258, 4114258, 4114258, 5677703, 2924099, 3006869, 2602293, 2356776]⟩,
⟨66736,121052318498,18860902715,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 154630777, 95626068, 200339273, 200339273, 200339273, 200339273, 95626068, 95626068, 95626068, 95626068, 70336738, 133179726, 129410489, 148042798, 162860960],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 2493830, 4145813, 1869374, 1869374, 1869374, 1869374, 4145813, 4145813, 4145813, 4145813, 5708377, 2924099, 3006869, 2603537, 2356776]⟩,
⟨66736,121052318498,18860902715,128310011,3036009,94698049,4185042,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 154630777, 95626068, 200339273, 200339273, 200339273, 200339273, 95626068, 95626068, 95626068, 95626068, 70336738, 133179726, 129410489, 148042798, 162860960],[5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5460238, 5933660, 5460238, 5460238, 2493830, 4145813, 1869374, 1869374, 1869374, 1869374, 4145813, 4145813, 4145813, 4145813, 5708377, 2924099, 3006869, 2603537, 2356776]⟩,
⟨53888,106260227800,13798329907,0,61995776,0,61995776,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 180306660, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 78533092, 133179726, 129410489, 149632553, 162860960],[3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3373284, 3677275, 3373284, 3373284, 2111323, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 5095260, 2924099, 3006869, 2577064, 2356776]⟩,
⟨49888,106260227800,11676384022,0,61995776,0,61995776,[117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 108768140, 117845422, 117845422, 181255279, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 78835914, 133179726, 129410489, 149691288, 162860960],[3329001, 3329001, 3329001, 3329001, 3329001, 3329001, 3329001, 3626518, 3329001, 3329001, 2099865, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 5074313, 2924099, 3006869, 2576086, 2356776]⟩,
⟨53272,106260227800,14771266645,0,61995776,0,61995776,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 175452703, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 76983593, 133179726, 129410489, 149332014, 162860960],[3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3647291, 3967740, 3647291, 3647291, 2169947, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 5202442, 2924099, 3006869, 2582068, 2356776]⟩,
⟨58946,106260227800,17373921911,0,61995776,0,61995776,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 110767627, 127240336, 127240336, 186890028, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 80634660, 133179726, 129410489, 150040170, 162860960],[3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3556998, 3065958, 3065958, 2031810, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 4952126, 2924099, 3006869, 2570276, 2356776]⟩,
⟨51784,106260227800,12176495281,0,61995776,0,61995776,[113993085, 113993085, 113993085, 113993085, 113993085, 113993085, 113993085, 105212537, 113993085, 113993085, 178944779, 110662224, 207916124, 207916124, 207916124, 207916124, 110662224, 110662224, 110662224, 110662224, 78098347, 133179726, 130732864, 149548230, 164106931],[3444851, 3444851, 3444851, 3444851, 3444851, 3444851, 3444851, 3750144, 3444851, 3444851, 2127771, 3560663, 1797046, 1797046, 1797046, 1797046, 3560663, 3560663, 3560663, 3560663, 5125332, 2924099, 2977830, 2578468, 2336027]⟩,
⟨46746,106260227800,9622799577,0,61995776,0,61995776,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 110767627, 127240336, 127240336, 186890028, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 80634660, 133179726, 129410489, 150040170, 162860960],[3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3065958, 3556998, 3065958, 3065958, 2031810, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 4952126, 2924099, 3006869, 2570276, 2356776]⟩,
⟨49416,106260227800,11504899375,0,61995776,0,61995776,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 110767627, 120829392, 120829392, 183044962, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 79407223, 133179726, 129410489, 149802098, 162860960],[3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3245455, 3556998, 3245455, 3245455, 2078250, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 5034794, 2924099, 3006869, 2574240, 2356776]⟩,
⟨48940,108089382139,11719194637,0,61995776,0,61995776,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 191144490, 110431857, 207432812, 207432812, 207432812, 207432812, 110431857, 110431857, 110431857, 110431857, 81992786, 134453809, 130648512, 150303591, 164027453],[2898754, 2898754, 2898754, 2898754, 2898754, 2898754, 2898754, 3157060, 2898754, 2898754, 1980426, 3568672, 1801026, 1801026, 1801026, 1801026, 3568672, 3568672, 3568672, 3568672, 4871353, 2896120, 2979683, 2565889, 2337351]⟩,
⟨54848,107002290169,14178272569,0,61995776,0,61995776,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519584, 117621765, 130519585, 130519585, 188856808, 108401227, 203618521, 202924354, 203618521, 203618521, 108401227, 108401227, 108401227, 108401227, 81262503, 133696604, 129982811, 150161946, 163400214],[2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 2982514, 3335263, 2982514, 2982514, 2008056, 3639276, 1832436, 1838152, 1832436, 1832436, 3639276, 3639276, 3639276, 3639276, 4914786, 2912748, 2994301, 2568248, 2347796]⟩,
⟨50132,109887339935,10871264753,0,61995776,0,61995776,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 195286040, 120767914, 226847837, 226847837, 226847837, 226847837, 120767914, 120767914, 120767914, 120767914, 83314867, 135706161, 134036984, 150560020, 164944339],[2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2747117, 2986020, 2747117, 2747117, 1930406, 3247176, 1641146, 1641146, 1641146, 1641146, 3247176, 3247176, 3247176, 3247176, 4792724, 2868619, 2905274, 2561619, 2322082]⟩,
⟨57995,117138695508,18857591365,0,61995776,0,61995776,[121705977, 121705977, 121705977, 121705977, 121705977, 121705977, 121705977, 112331328, 121705977, 121705977, 183570708, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 79575054, 133179726, 129410489, 149834650, 162860960],[3220912, 3220912, 3220912, 3220912, 3220912, 3220912, 3220912, 3502629, 3220912, 3220912, 2071900, 3699975, 1869374, 1869374, 1869374, 1869374, 3699975, 3699975, 3699975, 3699975, 5023185, 2924099, 3006869, 2573698, 2356776]⟩]
private theorem success : checkAll pk2_21_20_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_20_16_0 lg mn ≤ 110888886059994245 := by decide +kernel
theorem cert : Cert pk2_21_20_16_0 ![5000000000000,1490000000000,0,0] 110888886059994245 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_20_16_0 110888886059994245 ≤ 113335758245513056 := by decide +kernel
end pk2_21_20_16_0_v
end
end Band78A1.Early80

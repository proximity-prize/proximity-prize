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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![55735147227,0,0,519193270],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![135041990129,0,0,41894919],
![0,0,0,0],
![78456264023,22839190601,0,124670904],
![0,0,0,0],
![0,0,0,449325224],
![570499373469,51594127217,3484576515,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2620792060182,304780914551,0,1875785569],
![3491344688469,113287997620,64156210268,0],
![43743093049890,0,0,58982063],
![0,908097669792,42859930832,0],
![16794677047302,0,24113869861,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942548337678,93928175505,26439780025,461792081]
  | some i => match i.val with
    | 1 => ![440573141267,124021609829,18203122141,406453582]
    | 3 => ![415824980403,124021609829,18203122141,431304824]
    | 4 => ![415824980403,124021609829,18203122141,431304824]
    | 5 => ![757225647915,89959806933,18173107975,812817867]
    | 7 => ![984198564145,89834828931,18173107975,812817867]
    | 9 => ![731450415064,90056425758,18197356035,812817867]
    | 10 => ![828843054958,91977403606,20545867293,666553134]
    | 12 => ![689697668078,89951400868,20126167661,689899030]
    | 13 => ![1058131738989,89834828931,18173107975,812817867]
    | 15 => ![856440988964,89834828931,18173107975,812817867]
    | 16 => ![666192100506,92000397133,18173107975,812817867]
    | 17 => ![835422243235,89992217420,18173107975,812817867]
    | 18 => ![683357746862,90504079727,20684922578,660783654]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123991071781,18197678727,135946600,2862858,100334165,3946129,[61257872, 61257872, 61257872, 61257872, 61257872, 67478977, 67478977, 53275960, 75864421, 75864421, 62445033, 75623200, 136839670, 136839670, 136839670, 136839670, 75623200, 75623200, 75623200, 75623200, 60738826, 103705392, 101170876, 154422962, 169722927],[6583503, 6583503, 6583503, 6583503, 6583503, 5961432, 5961432, 7600796, 5278972, 5278972, 6455314, 5295655, 2843250, 2843250, 2843250, 2843250, 5295655, 5295655, 5295655, 5295655, 6643332, 3803644, 3910765, 2496871, 2242129]⟩,
⟨66736,123991071781,18197678727,128310011,3035499,94698049,4184339,[58203236, 58203236, 58203236, 58203236, 58203236, 64833846, 64833846, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 101170876, 154348225, 169722927],[6937906, 6937906, 6937906, 6937906, 6937906, 6210118, 6210118, 7883552, 5477996, 5477996, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3818318, 3910765, 2498116, 2242129]⟩,
⟨66736,123991071781,18197678727,128310011,3035499,94698049,4184339,[58203236, 58203236, 58203236, 58203236, 58203236, 64833847, 64833847, 51418412, 73219290, 73219290, 61237961, 74161393, 134194540, 134194540, 134194540, 134194540, 74161393, 74161393, 74161393, 74161393, 60353500, 103358206, 101170876, 154348225, 169722927],[6937906, 6937906, 6937906, 6937906, 6937906, 6210118, 6210118, 7883552, 5477996, 5477996, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3818318, 3910765, 2498116, 2242129]⟩,
⟨53888,89937441756,17419284519,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 91163937, 91163937, 72859649, 103751393, 103751393, 75170896, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64801225, 104117601, 101170876, 155210900, 169722927],[4246750, 4246750, 4246750, 4246750, 4246750, 4362806, 4362806, 5506620, 3801700, 3801700, 5326936, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6213466, 3787578, 3910765, 2483752, 2242129]⟩,
⟨49888,89812493742,15239754978,0,0,0,0,[121476764, 121476764, 121476764, 121476764, 121476764, 89292033, 89292034, 89895557, 122759093, 122759093, 86241160, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 68335117, 104082791, 101170876, 155896330, 169722927],[3226787, 3226787, 3226787, 3226787, 3226787, 4457334, 4457334, 4426857, 3190890, 3190890, 4617911, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5883737, 3788788, 3910765, 2472340, 2242129]⟩,
⟨53272,90034037398,18191957015,0,0,0,0,[90280799, 90280799, 90280799, 90280799, 90280799, 92611081, 92611082, 70925037, 100996525, 100996525, 73913747, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64399913, 104117601, 101170876, 155133062, 169722927],[4407403, 4407403, 4407403, 4407403, 4407403, 4289728, 4289728, 5660595, 3918134, 3918134, 5422724, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6254658, 3787578, 3910765, 2485048, 2242129]⟩,
⟨58946,91954554322,20539891112,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 103020427, 103020427, 78235023, 111405870, 111405870, 78663919, 86322514, 162146343, 162146343, 162146343, 162146343, 86322514, 86322514, 86322514, 86322514, 65916281, 106964169, 103936882, 155427175, 170615920],[3862973, 3862973, 3862973, 3862973, 3862973, 3832594, 3832594, 5115019, 3534213, 3534213, 5085356, 4613074, 2368278, 2368278, 2368278, 2368278, 4613074, 4613074, 4613074, 4613074, 6103248, 3688621, 3793860, 2480151, 2227991]⟩,
⟨51784,89736163545,15863366021,0,0,0,0,[85127338, 85127338, 85127338, 85127338, 85127338, 88148495, 88148496, 67791176, 96533939, 96533939, 71877303, 84910107, 157509189, 157509189, 157509189, 157509189, 84910107, 84910107, 84910107, 84910107, 63749832, 103936882, 103473852, 155006973, 170268140],[4684143, 4684143, 4684143, 4684143, 4684143, 4515081, 4515081, 5933100, 4106745, 4106745, 5584805, 4697061, 2445486, 2445486, 2445486, 2445486, 4697061, 4697061, 4697061, 4697061, 6321385, 3793860, 3813430, 2487148, 2233052]⟩,
⟨46746,89812493742,13168770468,0,0,0,0,[130602161, 130602161, 130602161, 130602161, 130602161, 89292034, 89292034, 95444785, 122759093, 122759093, 89847157, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 69486237, 104082791, 101170876, 156119599, 169722927],[2980200, 2980200, 2980200, 2980200, 2980200, 4457334, 4457334, 4152778, 3190890, 3190890, 4429301, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5779272, 3788788, 3910765, 2468623, 2242129]⟩,
⟨49416,89812493742,15047726493,0,0,0,0,[105708013, 105708013, 105708013, 105708013, 105708013, 89292034, 89292034, 80306451, 114355562, 114355562, 80009973, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66345974, 104082791, 101170876, 155510518, 169722927],[3732290, 3732290, 3732290, 3732290, 3732290, 4457334, 4457334, 4971757, 3431672, 3431672, 4992262, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6064253, 3788788, 3910765, 2478764, 2242129]⟩,
⟨48940,90661880330,15344307010,0,0,0,0,[82226155, 82226155, 82226155, 82226155, 82226155, 85636245, 85636245, 66026943, 94021689, 94021689, 70730870, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 63383863, 104117601, 101170876, 154935990, 169722927],[4856658, 4856658, 4856658, 4856658, 4856658, 4653882, 4653882, 6093205, 4218494, 4218494, 5676049, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6358949, 3787578, 3910765, 2488330, 2242129]⟩,
⟨54848,89969844467,17972730659,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 91649377, 91649378, 78728841, 112109062, 112109062, 78984811, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 66018718, 104117601, 101170876, 155447044, 169722927],[3828651, 3828651, 3828651, 3828651, 3828651, 4338292, 4338292, 5080866, 3509768, 3509768, 5063163, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6093952, 3787578, 3910765, 2479821, 2242129]⟩,
⟨50132,89736163545,15266405801,0,0,0,0,[84344815, 84344815, 84344815, 84344815, 84344815, 87470877, 87470877, 67315318, 95856321, 95856321, 71568081, 86671542, 156831571, 156831571, 156831571, 156831571, 86671542, 86671542, 86671542, 86671542, 63651121, 103936882, 104132603, 154987827, 170252294],[4730675, 4730675, 4730675, 4730675, 4730675, 4549300, 4549300, 5976284, 4135385, 4135385, 5609415, 4592319, 2456768, 2456768, 2456768, 2456768, 4592319, 4592319, 4592319, 4592319, 6331517, 3793860, 3787056, 2487466, 2233316]⟩,
⟨63174,93904858148,26432328163,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 115173299, 115173299, 86769405, 123558743, 123558743, 84209726, 101981033, 184533992, 184533992, 184533992, 184533992, 101981033, 101981033, 101981033, 101981033, 67686635, 109965498, 110882785, 155770551, 170900115],[3370697, 3370697, 3370697, 3370697, 3370697, 3403244, 3403244, 4586500, 3168505, 3168505, 4738708, 3876524, 2059920, 2059920, 2059920, 2059920, 3876524, 3876524, 3876524, 3876524, 5942587, 3584285, 3552397, 2474434, 2224559]⟩]
private theorem success : checkAll pk1_30_30_14_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_14_0 lg mn ≤ 103756963062123186 := by decide +kernel
theorem cert : Cert pk1_30_30_14_0 ![5000000000000,1490000000000,0,0] 103756963062123186 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_14_0 103756963062123186 ≤ 106190954522614085 := by decide +kernel
end pk1_30_30_14_0_v

namespace pk1_30_30_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258692368015,0,0,418518808],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,39962810],
![228742720925,0,0,0],
![0,0,0,0],
![0,0,0,2897438],
![0,0,0,0],
![0,0,0,0],
![960845922126,25358939368,0,0],
![0,59613163946,8165930732,500448591],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2272849498067,255041695445,0,530474868],
![4093671169651,145688869964,68950917094,1195182383],
![40792185222082,0,0,78855264],
![0,901925822097,51444945122,0],
![16137207159945,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448724842781,113652966785,29331446774,382227222]
  | some i => match i.val with
    | 1 => ![440573157249,124573084619,18078664156,406453582]
    | 3 => ![415824991449,125449893678,18078664156,432160014]
    | 4 => ![415824991449,125449893678,18078664156,432160014]
    | 5 => ![1072010665272,102729889378,18048650018,625914486]
    | 7 => ![1234206743711,102729889378,18048650018,625914486]
    | 9 => ![1068772783687,102854499860,18048650018,625914486]
    | 10 => ![1173270461312,103140968647,18075273850,625914486]
    | 12 => ![998575114663,102729889378,18777779967,604927521]
    | 13 => ![1370086507429,102729889378,18048650018,625914486]
    | 15 => ![1108946291155,102729889378,18048650018,625914486]
    | 16 => ![1122722354737,103344758319,18048650018,625914486]
    | 17 => ![1198202944252,102807685891,18048650018,625914486]
    | 18 => ![1138091790631,103484421919,22815624196,511314756]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124542414249,18073250605,135946600,2862858,100334165,3946129,[67220893, 67220893, 67220893, 67220893, 67220893, 75466498, 75466498, 69653538, 75466498, 75466498, 92126086, 84348781, 153603424, 153603424, 153603424, 153603424, 84348781, 84348781, 84348781, 84348781, 64796372, 115463910, 112196064, 148117535, 162860960],[5984854, 5984854, 5984854, 5984854, 5984854, 5306492, 5306492, 5764089, 5306492, 5306492, 4314219, 4730439, 2510517, 2510517, 2510517, 2510517, 4730439, 4730439, 4730439, 4730439, 6213965, 3395109, 3506743, 2601856, 2356380]⟩,
⟨66736,124542414249,18073250605,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463910, 112196064, 148042798, 162860960],[6209301, 6209301, 6209301, 6209301, 6209301, 5459321, 5459321, 5932663, 5459321, 5459321, 4375174, 4796157, 2544026, 2544026, 2544026, 2544026, 4796157, 4796157, 4796157, 4796157, 6253516, 3395109, 3506743, 2603100, 2356380]⟩,
⟨66736,124542414249,18073250605,128310011,3035499,94698049,4184339,[64841801, 64841801, 64841801, 64841801, 64841801, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463910, 112196064, 148042798, 162860960],[6209302, 6209302, 6209302, 6209302, 6209302, 5459321, 5459321, 5932663, 5459321, 5459321, 4375174, 4796157, 2544026, 2544026, 2544026, 2544026, 4796157, 4796157, 4796157, 4796157, 6253516, 3395109, 3506743, 2603100, 2356380]⟩,
⟨53888,102704460117,14587121316,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 104400062, 104400062, 97630684, 104400062, 104400062, 110306180, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 70599892, 115463911, 112196064, 149243179, 162860960],[3831211, 3831211, 3831211, 3831211, 3831211, 3777759, 3777759, 4060391, 3777759, 3777759, 3572442, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5686474, 3395109, 3506743, 2583114, 2356380]⟩,
⟨49888,102704460117,12446734469,0,0,0,0,[118645210, 118645210, 118645210, 118645210, 118645210, 104400062, 104400062, 109804656, 104400062, 104400062, 118217065, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 73125235, 115463910, 112196064, 149732991, 162860960],[3306053, 3306053, 3306053, 3306053, 3306053, 3777759, 3777759, 3589877, 3777759, 3777759, 3318038, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5485482, 3395109, 3506743, 2574959, 2356380]⟩,
⟨53272,102829040700,15494605172,0,0,0,0,[102741905, 102741905, 102741905, 102741905, 102741905, 105515182, 105515183, 97387662, 105515183, 105515183, 110148260, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 70549480, 115463911, 112196064, 149233401, 162860960],[3844366, 3844366, 3844366, 3844366, 3844366, 3738993, 3738993, 4070663, 3738993, 3738993, 3577932, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5690486, 3395109, 3506743, 2583277, 2356380]⟩,
⟨58946,103115440751,18069890469,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 108078747, 108078748, 105230963, 108078748, 108078748, 115244990, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72176477, 115463911, 112196064, 149548971, 162860960],[3486187, 3486187, 3486187, 3486187, 3486187, 3649875, 3649875, 3748874, 3649875, 3649875, 3401237, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5560993, 3395109, 3506743, 2578023, 2356380]⟩,
⟨51784,102704460117,12969862798,0,0,0,0,[95993731, 95993731, 95993731, 95993731, 95993731, 99806624, 99806624, 92118817, 99806624, 99806624, 106724462, 95976096, 177943551, 177943551, 177943551, 177943551, 95976096, 95976096, 95976096, 95976096, 69456522, 115463910, 113055681, 149021412, 163670910],[4129577, 4129577, 4129577, 4129577, 4129577, 3968425, 3968425, 4314586, 3968425, 3968425, 3696955, 4130323, 2139504, 2139504, 2139504, 2139504, 4130323, 4130323, 4130323, 4130323, 5781969, 3395109, 3476860, 2586806, 2342895]⟩,
⟨46746,102704460117,10389388376,0,0,0,0,[131707428, 131707428, 131707428, 131707428, 131707428, 104400062, 104400062, 120003385, 104400062, 104400062, 124844398, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 75240837, 115463910, 112196064, 150143331, 162860960],[2955933, 2955933, 2955933, 2955933, 2955933, 3777759, 3777759, 3268032, 3777759, 3777759, 3132515, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5322099, 3395109, 3506743, 2568127, 2356380]⟩,
⟨49416,102704460117,12270808535,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 104400062, 104400062, 100402980, 104400062, 104400062, 112107673, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 71174971, 115463910, 112196064, 149354720, 162860960],[3701148, 3701148, 3701148, 3701148, 3701148, 3777759, 3777759, 3943220, 3777759, 3777759, 3509816, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5640703, 3395109, 3506743, 2581257, 2356380]⟩,
⟨48940,103319181525,12711448917,0,0,0,0,[107928138, 107928138, 107928138, 107928138, 107928138, 109902430, 109902430, 101436972, 109902430, 109902430, 112779581, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 71389460, 115463911, 112196064, 149396322, 162860960],[3655111, 3655111, 3655111, 3655111, 3655111, 3586478, 3586478, 3899519, 3586478, 3586478, 3486458, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5623632, 3395109, 3506743, 2580564, 2356380]⟩,
⟨54848,102782237963,15118408326,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 105096251, 105096252, 107102304, 105096252, 105096252, 116461024, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72564664, 115463910, 112196064, 149624264, 162860960],[3402941, 3402941, 3402941, 3402941, 3402941, 3753557, 3753557, 3683819, 3753557, 3753557, 3367196, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5530098, 3395109, 3506743, 2576769, 2356380]⟩,
⟨50132,103458811614,12273380846,0,0,0,0,[109405579, 109405579, 109405579, 109405579, 109405579, 111152258, 111152258, 102590530, 111152258, 111152258, 113529185, 103945026, 189289184, 189289184, 189289184, 189289184, 103945026, 103945026, 103945026, 103945026, 71628752, 116214157, 117816558, 149442735, 164019618],[3603750, 3603750, 3603750, 3603750, 3603750, 3543029, 3543029, 3850764, 3543029, 3543029, 3460399, 3793577, 2002498, 2002498, 2002498, 2002498, 3793577, 3793577, 3793577, 3793577, 5604587, 3374107, 3329250, 2579791, 2337089]⟩,
⟨72374,113624916614,29323250478,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 136413246, 136413246, 125905739, 136413246, 136413246, 128679863, 117816680, 214550172, 214550172, 214550172, 214550172, 117816680, 117816680, 117816680, 117816680, 76465209, 126324936, 125458923, 150380809, 164796014],[2789957, 2789957, 2789957, 2789957, 2789957, 2852613, 2852613, 3102804, 2852613, 2852613, 3025146, 3329246, 1742123, 1742123, 1742123, 1742123, 3329246, 3329246, 3329246, 3329246, 5237421, 3091069, 3115312, 2564173, 2324162]⟩]
private theorem success : checkAll pk1_30_30_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_16_0 lg mn ≤ 113508804593903442 := by decide +kernel
theorem cert : Cert pk1_30_30_16_0 ![5000000000000,1490000000000,0,0] 113508804593903442 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_16_0 113508804593903442 ≤ 116050635924456441 := by decide +kernel
end pk1_30_30_16_0_v

namespace pk1_30_30_24_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258692368015,0,0,418518808],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,39962810],
![228742720925,0,0,0],
![0,0,0,0],
![0,0,0,2897438],
![0,0,0,0],
![0,0,0,0],
![399624929975,39427580979,0,554188884],
![0,21707897096,6417791443,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2573464816112,418401910223,0,561572996],
![3491344688469,0,60721562264,1350449873],
![0,0,0,173291725],
![41655117377370,721296889291,38576549227,0],
![16137207159945,186794213230,22845890015,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448724842782,114643213617,29142065498,382227202]
  | some i => match i.val with
    | 1 => ![440573157250,124573084619,18078664156,406453582]
    | 3 => ![415824991450,124573084619,18078664156,432160014]
    | 4 => ![415824991450,124573084619,18078664156,432160014]
    | 5 => ![1072010665273,102729889378,18048650017,660431405]
    | 7 => ![1234206743712,102729889378,18048650017,660431405]
    | 9 => ![1068772783688,102854499860,18048650017,660431405]
    | 10 => ![1173270461313,103140968647,18075273850,660431405]
    | 12 => ![998575114664,102729889378,19762428036,660428520]
    | 13 => ![1376657307624,102729889378,18048650017,660431405]
    | 15 => ![1108946291156,102729889378,18048650017,660431405]
    | 16 => ![1122722354738,103344758319,18048650017,660431405]
    | 17 => ![1198202944253,102807685891,18048650017,660431405]
    | 18 => ![1133786757672,103652754220,22862987656,566206532]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124542414249,18073250605,135946600,2862858,100334165,3946129,[67220893, 67220893, 67220893, 67220893, 67220893, 75466498, 75466498, 69653538, 75466498, 75466498, 64753350, 78418656, 107964386, 107964386, 107964386, 107964386, 78418656, 78418656, 78418656, 78418656, 60738826, 103358206, 100432974, 148117535, 162860960],[5984854, 5984854, 5984854, 5984854, 5984854, 5306492, 5306492, 5764089, 5306492, 5306492, 6218380, 5102318, 3653851, 3653851, 3653851, 3653851, 5102318, 5102318, 5102318, 5102318, 6643332, 3818318, 3941953, 2601856, 2356380]⟩,
⟨66736,124542414249,18073250605,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358206, 100432974, 148042798, 162860960],[6209301, 6209301, 6209301, 6209301, 6209301, 5459321, 5459321, 5932663, 5459321, 5459321, 6342278, 5203418, 3723814, 3723814, 3723814, 3723814, 5203418, 5203418, 5203418, 5203418, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,124542414249,18073250605,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358206, 100432974, 148042798, 162860960],[6209301, 6209301, 6209301, 6209301, 6209301, 5459321, 5459321, 5932663, 5459321, 5459321, 6342278, 5203418, 3723814, 3723814, 3723814, 3723814, 5203418, 5203418, 5203418, 5203418, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨53888,102704460117,14587121316,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 104400062, 104400062, 97630684, 104400062, 104400062, 82933445, 87986220, 138276375, 138276375, 138276375, 138276375, 87986220, 87986220, 87986220, 87986220, 66542346, 103358207, 100432974, 149243179, 162860960],[3831211, 3831211, 3831211, 3831211, 3831211, 3777759, 3777759, 4060391, 3777759, 3777759, 4814600, 4523276, 2811706, 2811706, 2811706, 2811706, 4523276, 4523276, 4523276, 4523276, 6046432, 3818318, 3941953, 2583114, 2356380]⟩,
⟨49888,102704460117,12446734469,0,0,0,0,[118645210, 118645210, 118645210, 118645210, 118645210, 104400063, 104400063, 109804656, 104400063, 104400063, 90844330, 87986220, 151466330, 151466330, 151466330, 151466330, 87986220, 87986220, 87986220, 87986220, 69067689, 103358207, 100432974, 149732991, 162860960],[3306053, 3306053, 3306053, 3306053, 3306053, 3777758, 3777758, 3589877, 3777758, 3777758, 4378946, 4523276, 2546099, 2546099, 2546099, 2546099, 4523276, 4523276, 4523276, 4523276, 5817256, 3818318, 3941953, 2574959, 2356380]⟩,
⟨53272,102829040700,15494605172,0,0,0,0,[102741905, 102741905, 102741905, 102741905, 102741905, 105515182, 105515183, 97387662, 105515183, 105515183, 82775524, 87986220, 138013071, 138013071, 138013071, 138013071, 87986220, 87986220, 87986220, 87986220, 66491934, 103358207, 100432974, 149233401, 162860960],[3844366, 3844366, 3844366, 3844366, 3844366, 3738993, 3738993, 4070663, 3738993, 3738993, 4823991, 4523276, 2817487, 2817487, 2817487, 2817487, 4523276, 4523276, 4523276, 4523276, 6051007, 3818318, 3941953, 2583277, 2356380]⟩,
⟨58946,103115440751,18069890469,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 108078747, 108078748, 105230963, 108078748, 108078748, 87872255, 87986220, 146510938, 146510938, 146510938, 146510938, 87986220, 87986220, 87986220, 87986220, 68118931, 103358207, 100432974, 149548971, 162860960],[3486187, 3486187, 3486187, 3486187, 3486187, 3649875, 3649875, 3748874, 3649875, 3649875, 4529031, 4523276, 2630910, 2630910, 2630910, 2630910, 4523276, 4523276, 4523276, 4523276, 5903356, 3818318, 3941953, 2578023, 2356380]⟩,
⟨51784,102704460117,12969862798,0,0,0,0,[95993731, 95993731, 95993731, 95993731, 95993731, 99806624, 99806624, 92118817, 99806624, 99806624, 79351726, 87986220, 132304513, 132304513, 132304513, 132304513, 87986220, 87986220, 87986220, 87986220, 65398976, 103949432, 102453865, 149021412, 163670910],[4129577, 4129577, 4129577, 4129577, 4129577, 3968425, 3968425, 4314586, 3968425, 3968425, 5037787, 4523276, 2942823, 2942823, 2942823, 2942823, 4523276, 4523276, 4523276, 4523276, 6152111, 3793424, 3856540, 2586806, 2342895]⟩,
⟨46746,102704460117,10389388376,0,0,0,0,[131707428, 131707428, 131707428, 131707428, 131707428, 104400063, 104400063, 120496567, 104400063, 104400063, 97792142, 87986221, 163050538, 163050538, 163050538, 163050538, 87986221, 87986220, 87986220, 87986220, 71285596, 103358207, 100432974, 150163174, 162860960],[2955933, 2955933, 2955933, 2955933, 2955933, 3777758, 3777758, 3254226, 3777758, 3777758, 4053567, 4523276, 2353224, 2353224, 2353224, 2353224, 4523276, 4523276, 4523276, 4523276, 5631898, 3818318, 3941953, 2567796, 2356380]⟩,
⟨49416,102704460117,12270808535,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 104400062, 104400062, 100402980, 104400062, 104400062, 84734937, 87986220, 141280034, 141280034, 141280034, 141280034, 87986220, 87986220, 87986220, 87986220, 67117425, 103358207, 100432974, 149354720, 162860960],[3701148, 3701148, 3701148, 3701148, 3701148, 3777759, 3777759, 3943220, 3777759, 3777759, 4707477, 4523276, 2745758, 2745758, 2745758, 2745758, 4523276, 4523276, 4523276, 4523276, 5994243, 3818318, 3941953, 2581257, 2356380]⟩,
⟨48940,103319181525,12711448917,0,0,0,0,[107928138, 107928138, 107928138, 107928138, 107928138, 109902430, 109902430, 101436972, 109902430, 109902430, 85406846, 87986220, 142400318, 142400318, 142400318, 142400318, 87986220, 87986220, 87986220, 87986220, 67331914, 103358207, 100432974, 149396322, 162860960],[3655111, 3655111, 3655111, 3655111, 3655111, 3586478, 3586478, 3899519, 3586478, 3586478, 4667523, 4523276, 2721162, 2721162, 2721162, 2721162, 4523276, 4523276, 4523276, 4523276, 5974778, 3818318, 3941953, 2580564, 2356380]⟩,
⟨54848,102782237963,15118408326,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 105096251, 105096252, 107102304, 105096252, 105096252, 89088288, 87986220, 148538452, 148538452, 148538452, 148538452, 87986220, 87986220, 87986220, 87986220, 68507118, 103358207, 100432974, 149624264, 162860960],[3402941, 3402941, 3402941, 3402941, 3402941, 3753557, 3753557, 3683819, 3753557, 3753557, 4467623, 4523276, 2594847, 2594847, 2594847, 2594847, 4523276, 4523276, 4523276, 4523276, 5868128, 3818318, 3941953, 2576769, 2356380]⟩,
⟨50132,103627103524,12236674965,0,0,0,0,[108991740, 108991740, 108991740, 108991740, 108991740, 110802175, 110802175, 102267413, 110802175, 110802175, 85946482, 94698049, 143300063, 143300063, 143300063, 143300063, 94698049, 94698049, 94698049, 94698049, 67504179, 105713113, 106109308, 149429735, 164008858],[3618136, 3618136, 3618136, 3618136, 3618136, 3555199, 3555199, 3864420, 3555199, 3555199, 4635434, 4184339, 2701407, 2701407, 2701407, 2701407, 4184339, 4184339, 4184339, 4184339, 5959145, 3732112, 3718339, 2580008, 2337268]⟩,
⟨72374,114614925844,29133914643,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 136413246, 136413246, 125905739, 136413246, 136413246, 101307127, 122686606, 168911134, 168911134, 168911134, 168911134, 122686606, 122686606, 122686606, 122686606, 72407663, 114219232, 113472560, 150380809, 164796014],[2789957, 2789957, 2789957, 2789957, 2789957, 2852613, 2852613, 3102804, 2852613, 2852613, 3905007, 3192919, 2255646, 2255646, 2255646, 2255646, 3192919, 3192919, 3192919, 3192919, 5542593, 3436411, 3462368, 2564173, 2324162]⟩]
private theorem success : checkAll pk1_30_30_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_24_0 lg mn ≤ 111160795178485910 := by decide +kernel
theorem cert : Cert pk1_30_30_24_0 ![5000000000000,1490000000000,0,0] 111160795178485910 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_24_0 111160795178485910 ≤ 113702626509038909 := by decide +kernel
end pk1_30_30_24_0_v

namespace pk1_30_30_26_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54884163482,0,0,520851954],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,39889923],
![479683715747,0,0,0],
![0,0,0,4693128],
![0,591511230,0,0],
![0,0,0,0],
![0,0,0,0],
![352492139685,60661127360,6318271962,123692382],
![0,0,0,416034993],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2573464816112,418401910223,60721562264,605614526],
![3491344688470,0,0,1301409699],
![0,0,0,178290369],
![41655117377370,721977572650,38299684930,0],
![16137207159945,186113529871,23122754312,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942548369170,108495035782,23632720238,461792006]
  | some i => match i.val with
    | 1 => ![440573157249,124132112629,18178183638,406453582]
    | 3 => ![415824991449,124132112629,18178183638,431497043]
    | 4 => ![415824991449,124132112629,18178183638,431497043]
    | 5 => ![757225708550,102612728862,18148169498,673170112]
    | 7 => ![1016278752843,102612728862,18148169498,673170112]
    | 9 => ![775021142829,102640979281,18148169498,673170112]
    | 10 => ![828842894050,102691282276,18174793331,673170112]
    | 12 => ![714685878540,102612728862,18148169498,673170112]
    | 13 => ![1061612737568,102612728862,18148169498,673170112]
    | 15 => ![859177917189,102612728862,18148169498,673170112]
    | 16 => ![672259960503,103121911151,18148169498,673170112]
    | 17 => ![835421972730,102622205378,18148169498,673170112]
    | 18 => ![705015775026,102612728862,20580774554,673167228]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124101548067,18172746208,135946600,2862858,100334165,3946129,[61152837, 61152837, 61152837, 61152837, 61152837, 79299382, 79299382, 73191187, 79299382, 79299382, 64753350, 78418656, 107964386, 107964386, 107964386, 107964386, 78418656, 78418656, 78418656, 78418656, 60738826, 103358206, 100432974, 148117535, 162860960],[6595610, 6595610, 6595610, 6595610, 6595610, 5041407, 5041407, 5480233, 5041407, 5041407, 6218380, 5102318, 3653851, 3653851, 3653851, 3653851, 5102318, 5102318, 5102318, 5102318, 6643332, 3818318, 3941953, 2601856, 2356380]⟩,
⟨66736,124101548067,18172746208,128310011,3035499,94698049,4184339,[58098201, 58098201, 58098201, 58098201, 58098201, 77286811, 77286811, 71333638, 77286811, 77286811, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358206, 100432974, 148042798, 162860960],[6951416, 6951416, 6951416, 6951416, 6951416, 5180598, 5180598, 5628075, 5180598, 5180598, 6342278, 5203418, 3723814, 3723814, 3723814, 3723814, 5203418, 5203418, 5203418, 5203418, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,124101548067,18172746208,128310011,3035499,94698049,4184339,[58098201, 58098201, 58098201, 58098201, 58098201, 77286811, 77286811, 71333638, 77286811, 77286811, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956849, 76956849, 76956849, 76956849, 60353500, 103358206, 100432974, 148042798, 162860960],[6951416, 6951416, 6951416, 6951416, 6951416, 5180598, 5180598, 5628075, 5180598, 5180598, 6342278, 5203418, 3723814, 3723814, 3723814, 3723814, 5203418, 5203418, 5203418, 5203418, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨53888,102587327713,14613105306,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 100586637, 100586638, 92838748, 100586637, 100586637, 77520718, 87986220, 129251642, 129251642, 129251642, 129251642, 87986220, 87986220, 87986220, 87986220, 64814475, 103358207, 100432974, 148908043, 162860960],[4246750, 4246750, 4246750, 4246750, 4246750, 3935458, 3935458, 4278231, 3935458, 3935458, 5164421, 4523276, 3009852, 3009852, 3009852, 3009852, 4523276, 4523276, 4523276, 4523276, 6212106, 3818318, 3941953, 2588694, 2356380]⟩,
⟨49888,102587327713,12472110987,0,0,0,0,[125436334, 125436334, 125436334, 125436334, 125436334, 100586637, 100586637, 112282502, 108644954, 108644954, 90155649, 87986220, 150318081, 150318081, 150318081, 150318081, 87986220, 87986220, 87986220, 87986220, 68847845, 103358207, 100432974, 149690351, 162860960],[3115944, 3115944, 3115944, 3115944, 3115944, 3935458, 3935458, 3503738, 3630192, 3630192, 4413723, 4523276, 2565217, 2565217, 2565217, 2565217, 4523276, 4523276, 4523276, 4523276, 5837207, 3818318, 3941953, 2575669, 2356380]⟩,
⟨53272,102615571353,15539607266,0,0,0,0,[95658604, 95658604, 95658604, 95658604, 95658604, 102033781, 102033781, 94174423, 102033781, 102033781, 78388666, 87986220, 130698786, 130698786, 130698786, 130698786, 87986220, 87986220, 87986220, 87986220, 65091544, 103358207, 100432974, 148961783, 162860960],[4143741, 4143741, 4143741, 4143741, 4143741, 3874295, 3874295, 4210781, 3874295, 3874295, 5104393, 4523276, 2978079, 2978079, 2978079, 2978079, 4523276, 4523276, 4523276, 4523276, 6183667, 3818318, 3941953, 2587799, 2356380]⟩,
⟨58946,102665862278,18169386071,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 104054573, 104054574, 98214122, 106410615, 106410615, 81013741, 87986220, 135075619, 135075619, 135075619, 135075619, 87986220, 87986220, 87986220, 87986220, 65929531, 103358207, 100432974, 149124318, 162860960],[3862973, 3862973, 3862973, 3862973, 3862973, 3789769, 3789769, 4035732, 3707865, 3707865, 4928753, 4523276, 2881982, 2881982, 2881982, 2881982, 4523276, 4523276, 4523276, 4523276, 6102046, 3818318, 3941953, 2585093, 2356380]⟩,
⟨51784,102587327713,12995997532,0,0,0,0,[88211587, 88211587, 88211587, 88211587, 88211587, 97127255, 97127255, 89645832, 97127255, 97127255, 75445899, 87986220, 125792260, 125792260, 125792260, 125792260, 87986220, 87986220, 87986220, 87986220, 64152143, 103358207, 100432974, 148779578, 162860960],[4511895, 4511895, 4511895, 4511895, 4511895, 4081669, 4081669, 4439468, 4081669, 4081669, 5307917, 4523276, 3105980, 3105980, 3105980, 3105980, 4523276, 4523276, 4523276, 4523276, 6280090, 3818318, 3941953, 2590833, 2356380]⟩,
⟨46746,102587327713,10414640979,0,0,0,0,[131031796, 131031796, 131031796, 131031796, 131031796, 100586637, 100586637, 115685148, 108644954, 108644954, 92366755, 87986220, 154004696, 154004696, 154004696, 154004696, 87986220, 87986220, 87986220, 87986220, 69553683, 103358207, 100432974, 149827254, 162860960],[2970767, 2970767, 2970767, 2970767, 2970767, 3935458, 3935458, 3388916, 3630192, 3630192, 4302066, 4523276, 2503835, 2503835, 2503835, 2503835, 4523276, 4523276, 4523276, 4523276, 5773151, 3818318, 3941953, 2573389, 2356380]⟩,
⟨49416,102587327713,12296038749,0,0,0,0,[106045839, 106045839, 106045839, 106045839, 106045839, 100586637, 100586637, 100490985, 108644954, 108644954, 82493291, 87986220, 137542498, 137542498, 137542498, 137542498, 87986220, 87986220, 87986220, 87986220, 66401838, 103358207, 100432974, 149215926, 162860960],[3720546, 3720546, 3720546, 3720546, 3720546, 3935458, 3935458, 3939501, 3630192, 3630192, 4840773, 4523276, 2827819, 2827819, 2827819, 2827819, 4523276, 4523276, 4523276, 4523276, 6059183, 3818318, 3941953, 2583568, 2356380]⟩,
⟨48940,103096387827,12757792461,0,0,0,0,[82975087, 82975087, 82975087, 82975087, 82975087, 93677145, 93677145, 86461474, 93677145, 93677145, 73376641, 87986220, 122342150, 122342150, 122342150, 122342150, 87986220, 87986220, 87986220, 87986220, 63491586, 103358207, 100432974, 148651457, 162860960],[4812124, 4812124, 4812124, 4812124, 4812124, 4235893, 4235893, 4604811, 4235893, 4235893, 5465472, 4523276, 3202562, 3202562, 3202562, 3202562, 4523276, 4523276, 4523276, 4523276, 6347892, 3818318, 3941953, 2592966, 2356380]⟩,
⟨54848,102596801955,15159719431,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 101072077, 101072078, 98707940, 106945645, 106945645, 81334634, 87986220, 135610649, 135610649, 135610649, 135610649, 87986220, 87986220, 87986220, 87986220, 66031967, 103358207, 100432974, 149144186, 162860960],[3828651, 3828651, 3828651, 3828651, 3828651, 3914941, 3914941, 4014861, 3689265, 3689265, 4909671, 4523276, 2870235, 2870235, 2870235, 2870235, 4523276, 4523276, 4523276, 4523276, 6092750, 3818318, 3941953, 2584762, 2356380]⟩,
⟨50132,102587327713,12463458814,0,0,0,0,[87018010, 87018010, 87018010, 87018010, 87018010, 96340857, 96340857, 88920008, 96340857, 96340857, 74974245, 87986220, 125005862, 125005862, 125005862, 125005862, 87986220, 87986220, 87986220, 87986220, 64001579, 103949432, 103301335, 148750375, 163446586],[4572169, 4572169, 4572169, 4572169, 4572169, 4114906, 4114906, 4476121, 4114906, 4114906, 5340537, 4523276, 3127995, 3127995, 3127995, 3127995, 4523276, 4523276, 4523276, 4523276, 6295545, 3793424, 3820722, 2591319, 2346629]⟩,
⟨63174,108468223218,23625941909,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 115657237, 115657237, 106748504, 115657237, 115657237, 86559549, 104826754, 144322241, 144322241, 144322241, 144322241, 104826754, 104826754, 104826754, 104826754, 67699885, 109977436, 106864867, 149467694, 164040275],[3370697, 3370697, 3370697, 3370697, 3370697, 3389697, 3389697, 3696119, 3389697, 3389697, 4598979, 3762925, 2678964, 2678964, 2678964, 2678964, 3762925, 3762925, 3762925, 3762925, 5941385, 3583870, 3692074, 2579376, 2336745]⟩]
private theorem success : checkAll pk1_30_30_26_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_26_0 lg mn ≤ 103104509199865480 := by decide +kernel
theorem cert : Cert pk1_30_30_26_0 ![5000000000000,1490000000000,0,0] 103104509199865480 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_26_0 103104509199865480 ≤ 105538500660356379 := by decide +kernel
end pk1_30_30_26_0_v

namespace pk1_30_30_28_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258692368015,0,0,418518808],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,228124365],
![10541033362,16432523046,0,0],
![0,0,0,0],
![0,0,0,424412676],
![570499373469,36914087187,1203076755,0],
![0,20180231113,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2620792060182,417999130926,0,506085084],
![3491344688469,0,63530319207,1412360901],
![0,0,0,0],
![41655117377370,720997392536,38569389222,0],
![16137207159945,187093709985,22853050021,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448724842781,104636659187,31055784361,382229682]
  | some i => match i.val with
    | 1 => ![440573157249,113912257591,20484621900,406453582]
    | 3 => ![415824991449,113912257591,20484621900,433408958]
    | 4 => ![415824991449,113912257591,20484621900,433408958]
    | 5 => ![1072010665272,90741305406,20454607761,776171872]
    | 7 => ![1241630227999,90741305406,20454607761,776171872]
    | 9 => ![1001774331297,91016536392,20454607761,776171872]
    | 10 => ![1173270461312,91536363306,20643473324,764956922]
    | 12 => ![985523331433,91542389479,21895455378,710915331]
    | 13 => ![1373780699183,90741305406,20454607761,776171872]
    | 15 => ![1108946291155,90741305406,20454607761,776171872]
    | 16 => ![1008568981761,92349858348,20454607761,776171872]
    | 17 => ![1198202944252,91845292084,20454607761,776171872]
    | 18 => ![1232548454791,92502265314,23376101104,648350143]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,113884145205,20478631058,135946600,2862858,100334165,3946129,[67220893, 67220893, 67220893, 67220893, 67220893, 74737790, 74737790, 53275960, 75864421, 75864421, 62445033, 75623200, 136839670, 136839670, 136839670, 136839670, 75623200, 75623200, 75623200, 75623200, 60738826, 103358207, 100432974, 148117535, 162860960],[5984854, 5984854, 5984854, 5984854, 5984854, 5357139, 5357139, 7600796, 5278972, 5278972, 6455314, 5295655, 2843250, 2843250, 2843250, 2843250, 5295655, 5295655, 5295655, 5295655, 6643332, 3818318, 3941953, 2601856, 2356380]⟩,
⟨66736,113884145205,20478631058,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 72092659, 72092659, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 100432974, 148042798, 162860960],[6209301, 6209301, 6209301, 6209301, 6209301, 5567664, 5567664, 7883552, 5477996, 5477996, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,113884145205,20478631058,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 72092659, 72092659, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 100432974, 148042798, 162860960],[6209301, 6209301, 6209301, 6209301, 6209301, 5567664, 5567664, 7883552, 5477996, 5477996, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨53888,90718752715,17245962911,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 98492310, 98492310, 81253106, 115703589, 115703589, 80625128, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66542346, 103358206, 100432974, 149243179, 162860960],[3831211, 3831211, 3831211, 3831211, 3831211, 4023975, 4023975, 4914519, 3388400, 3388400, 4951861, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6046432, 3818318, 3941953, 2583114, 2356380]⟩,
⟨49888,90718752715,15043415659,0,0,0,0,[106603833, 106603833, 106603833, 106603833, 106603833, 98492310, 98492310, 93984264, 133832628, 133832628, 88898082, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 69183270, 103358207, 100432974, 149755409, 162860960],[3701148, 3701148, 3701148, 3701148, 3701148, 4023975, 4023975, 4220384, 2909272, 2909272, 4477228, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5806766, 3818318, 3941953, 2574585, 2356380]⟩,
⟨53272,90993917661,17989601866,0,0,0,0,[96301306, 96301306, 96301306, 96301306, 96301306, 100406547, 100406547, 75981388, 108196717, 108196717, 77199463, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65448792, 103358207, 100432974, 149031074, 162860960],[4116578, 4116578, 4116578, 4116578, 4116578, 3943070, 3943070, 5270882, 3645774, 3645774, 5186639, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6146998, 3818318, 3941953, 2586645, 2356380]⟩,
⟨58946,91513619847,20637473723,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 103994052, 103994052, 88853386, 126526309, 126526309, 85563937, 78468666, 147393845, 147393845, 147393845, 147393845, 78468666, 78468666, 78468666, 78468666, 68118931, 103555055, 100624251, 149548971, 163041185],[3486187, 3486187, 3486187, 3486187, 3486187, 3791873, 3791873, 4479485, 3085432, 3085432, 4658181, 5098860, 2613905, 2613905, 2613905, 2613905, 5098860, 5098860, 5098860, 5098860, 5903356, 3809998, 3933868, 2578023, 2353379]⟩,
⟨51784,91519644574,15465433411,0,0,0,0,[94739065, 94739065, 94739065, 94739065, 94739065, 104022218, 104022218, 74761620, 106459780, 106459780, 76406834, 83068047, 156033224, 156033224, 156033224, 156033224, 83068047, 83068047, 83068047, 83068047, 65195766, 105106788, 102132067, 148981998, 163638288],[4182606, 4182606, 4182606, 4182606, 4182606, 3790894, 3790894, 5355242, 3706156, 3706156, 5241458, 4806596, 2470061, 2470061, 2470061, 2470061, 4806596, 4806596, 4806596, 4806596, 6172969, 3753190, 3870141, 2587463, 2343438]⟩,
⟨46746,90718752715,12973389881,0,0,0,0,[106603833, 106603833, 106603833, 106603833, 106603833, 98492310, 98492310, 103903074, 138170933, 138170933, 95343518, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 71240807, 103358207, 100432974, 150154487, 162860960],[3701148, 3701148, 3701148, 3701148, 3701148, 4023975, 4023975, 3795289, 2814021, 2814021, 4157058, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5635463, 3818318, 3941953, 2567941, 2356380]⟩,
⟨49416,90718752715,14852519126,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 98492310, 98492310, 84025403, 119651311, 119651311, 82426620, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 67117425, 103358207, 100432974, 149354720, 162860960],[3701148, 3701148, 3701148, 3701148, 3701148, 4023975, 4023975, 4749668, 3277888, 3277888, 4844738, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5994243, 3818318, 3941953, 2581257, 2356380]⟩,
⟨48940,92326919697,14997960478,0,0,0,0,[96954479, 96954479, 96954479, 96954479, 96954479, 107796299, 107796299, 76491373, 108922930, 108922930, 77530861, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 65554582, 103358207, 100432974, 149051593, 162860960],[4088971, 4088971, 4088971, 4088971, 4088971, 3659694, 3659694, 5235611, 3620528, 3620528, 5163719, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6136139, 3818318, 3941953, 2586304, 2356380]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 105437974, 105437974, 90724727, 129191079, 129191079, 86779971, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 68507118, 103358207, 100432974, 149624264, 162860960],[3402941, 3402941, 3402941, 3402941, 3402941, 3741677, 3741677, 4384986, 3011181, 3011181, 4585872, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5868128, 3818318, 3941953, 2576769, 2356380]⟩,
⟨50132,92479290094,14668106830,0,0,0,0,[118485792, 118485792, 118485792, 118485792, 118485792, 108508644, 108508644, 93302609, 132861957, 132861957, 88455129, 88392833, 166035186, 166035186, 166035186, 166035186, 88392833, 88392833, 88392833, 88392833, 69041869, 106903257, 103877693, 149727983, 164255703],[3310515, 3310515, 3310515, 3310515, 3310515, 3634930, 3634930, 4254807, 2930584, 2930584, 4499597, 4502742, 2303530, 2303530, 2303530, 2303530, 4502742, 4502742, 4502742, 4502742, 5819599, 3690739, 3796362, 2575042, 2333158]⟩,
⟨72374,104610772411,31047174324,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 149274338, 149274338, 109528162, 155966978, 155966978, 98998810, 115890410, 216942228, 216942228, 216942228, 216942228, 115890410, 115890410, 115890410, 115890410, 72407663, 114219232, 112892229, 150380809, 164796014],[2789957, 2789957, 2789957, 2789957, 2789957, 2582595, 2582595, 3599488, 2471164, 2471164, 4002568, 3383170, 1722428, 1722428, 1722428, 1722428, 3383170, 3383170, 3383170, 3383170, 5542593, 3436411, 3482542, 2564173, 2324162]⟩]
private theorem success : checkAll pk1_30_30_28_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_28_0 lg mn ≤ 109868329707367473 := by decide +kernel
theorem cert : Cert pk1_30_30_28_0 ![5000000000000,1490000000000,0,0] 109868329707367473 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_28_0 109868329707367473 ≤ 112410161037920472 := by decide +kernel
end pk1_30_30_28_0_v

namespace pk1_30_30_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54884163482,0,0,520851954],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,44709563],
![467005541961,0,0,0],
![0,0,0,0],
![0,591511230,0,4405520],
![0,0,0,0],
![0,0,0,0],
![926391305625,84497752597,0,0],
![0,0,8066411251,540149809],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2272849498067,258291735231,68950917094,1628363407],
![4093671169650,142438830177,0,0],
![0,0,0,176149108],
![42880160894602,699880685507,57622197632,0],
![16794677047302,202045136592,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942548358126,109122283871,23511848420,461788818]
  | some i => match i.val with
    | 1 => ![440573141268,124132112629,18178183638,406453582]
    | 3 => ![415824980404,124132112629,18178183638,431497043]
    | 4 => ![415824980404,124132112629,18178183638,431497043]
    | 5 => ![769903697720,102612728862,18148169474,579958433]
    | 7 => ![1025787406295,102612728862,18148169474,579958433]
    | 9 => ![787699463139,102640979281,18148169474,579958433]
    | 10 => ![828842878069,102691282276,18174793331,579958433]
    | 12 => ![727363867711,102612728862,18148169474,607307056]
    | 13 => ![1093712718018,102612728862,18148169474,579958433]
    | 15 => ![884636564741,102612728862,18148169474,579958433]
    | 16 => ![717693602224,102612728862,18148169474,615564658]
    | 17 => ![835421956749,102622205378,18148169474,579958433]
    | 18 => ![717694006030,102612728862,20441304696,615564658]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124101548067,18172746208,135946600,2862858,100334165,3946129,[61152837, 61152837, 61152837, 61152837, 61152837, 78268381, 78268381, 72239600, 78268381, 78268381, 92126086, 84348781, 153603424, 153603424, 153603424, 153603424, 84348781, 84348781, 84348781, 84348781, 64796372, 115463911, 112196064, 154422962, 169722927],[6595610, 6595610, 6595610, 6595610, 6595610, 5112712, 5112712, 5555969, 5112712, 5112712, 4314219, 4730439, 2510517, 2510517, 2510517, 2510517, 4730439, 4730439, 4730439, 4730439, 6213965, 3395109, 3506743, 2496871, 2242129]⟩,
⟨66736,124101548067,18172746208,128310011,3035499,94698049,4184339,[58098201, 58098201, 58098201, 58098201, 58098201, 76255809, 76255809, 70382051, 76255809, 76255809, 90919014, 83243611, 151590853, 151590853, 151590853, 151590853, 83243611, 83243611, 83243611, 83243611, 64411046, 115463911, 112196064, 154348225, 169722927],[6951416, 6951416, 6951416, 6951416, 6951416, 5251903, 5251903, 5703811, 5251903, 5251903, 4375174, 4796157, 2544026, 2544026, 2544026, 2544026, 4796157, 4796157, 4796157, 4796157, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨66736,124101548067,18172746208,128310011,3035499,94698049,4184339,[58098201, 58098201, 58098201, 58098201, 58098201, 76255809, 76255809, 70382051, 76255809, 76255809, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463910, 112196064, 154348225, 169722927],[6951416, 6951416, 6951416, 6951416, 6951416, 5251903, 5251903, 5703811, 5251903, 5251903, 4375174, 4796157, 2544026, 2544026, 2544026, 2544026, 4796157, 4796157, 4796157, 4796157, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨53888,102587327713,14613105306,0,0,0,0,[95026992, 95026992, 95026992, 95026992, 95026992, 100586637, 100586637, 92838748, 100586637, 100586637, 105511813, 94272982, 175921681, 175921681, 175921681, 175921681, 94272982, 94272982, 94272982, 94272982, 69069416, 115463910, 112196064, 155251756, 169722927],[4170436, 4170436, 4170436, 4170436, 4170436, 3935458, 3935458, 4278231, 3935458, 3935458, 3739110, 4205804, 2163920, 2163920, 2163920, 2163920, 4205804, 4205804, 4205804, 4205804, 5817099, 3395109, 3506743, 2483072, 2242129]⟩,
⟨49888,102587327713,12472110987,0,0,0,0,[126609957, 126609957, 126609957, 126609957, 126609957, 100586638, 100586638, 112044605, 108644954, 108644954, 117992154, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 73053438, 115463911, 112196064, 156024493, 169722927],[3083090, 3083090, 3083090, 3083090, 3083090, 3935458, 3935458, 3512008, 3630192, 3630192, 3324334, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5491196, 3395109, 3506743, 2470206, 2242129]⟩,
⟨53272,102615571353,15539607266,0,0,0,0,[97223435, 97223435, 97223435, 97223435, 97223435, 102033781, 102033781, 94174423, 102033781, 102033781, 106379761, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 69346485, 115463911, 112196064, 155305497, 169722927],[4077604, 4077604, 4077604, 4077604, 4077604, 3874295, 3874295, 4210781, 3874295, 3874295, 3708937, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5791955, 3395109, 3506743, 2482177, 2242129]⟩,
⟨58946,102665862278,18169386071,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 104054573, 104054574, 97262535, 105379614, 105379614, 108386477, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 69987077, 115463911, 112196064, 155429745, 169722927],[3862973, 3862973, 3862973, 3862973, 3862973, 3789769, 3789769, 4075951, 3743706, 3743706, 3639177, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5735247, 3395109, 3506743, 2480109, 2242129]⟩,
⟨51784,102587327713,12995997532,0,0,0,0,[89776418, 89776418, 89776418, 89776418, 89776418, 97127255, 97127255, 89645832, 97127255, 97127255, 103436994, 94272982, 172462299, 172462299, 172462299, 172462299, 94272982, 94272982, 94272982, 94272982, 68407084, 115463911, 112196064, 155123291, 169722927],[4432874, 4432874, 4432874, 4432874, 4432874, 4081669, 4081669, 4439468, 4081669, 4081669, 3814988, 4205804, 2205694, 2205694, 2205694, 2205694, 4205804, 4205804, 4205804, 4205804, 5877206, 3395109, 3506743, 2485211, 2242129]⟩,
⟨46746,102587327713,10414640979,0,0,0,0,[132433674, 132433674, 132433674, 132433674, 132433674, 100586638, 100586638, 117142886, 108644954, 108644954, 121305116, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 74111014, 115463911, 112196064, 156229619, 169722927],[2939988, 2939988, 2939988, 2939988, 2939988, 3935458, 3935458, 3348108, 3630192, 3630192, 3231592, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5407024, 3395109, 3506743, 2466791, 2242129]⟩,
⟨49416,102587327713,12296038749,0,0,0,0,[109188115, 109188115, 109188115, 109188115, 109188115, 100586638, 100586638, 101450242, 108644954, 108644954, 111107730, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 70855765, 115463911, 112196064, 155598235, 169722927],[3611310, 3611310, 3611310, 3611310, 3611310, 3935458, 3935458, 3898958, 3630192, 3630192, 3544577, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5666109, 3395109, 3506743, 2477303, 2242129]⟩,
⟨48940,102587327713,12863682573,0,0,0,0,[88582841, 88582841, 88582841, 88582841, 88582841, 96340857, 96340857, 88920008, 96340857, 96340857, 102965340, 94272982, 171675901, 171675901, 171675901, 171675901, 94272982, 94272982, 94272982, 94272982, 68256521, 115463911, 112196064, 155094088, 169722927],[4493147, 4493147, 4493147, 4493147, 4493147, 4114906, 4114906, 4476121, 4114906, 4114906, 3834922, 4205804, 2215191, 2215191, 2215191, 2215191, 4205804, 4205804, 4205804, 4205804, 5890870, 3395109, 3506743, 2485697, 2242129]⟩,
⟨54848,102596801955,15159719431,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 101072077, 101072078, 97756353, 105914643, 105914643, 108707369, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 70089513, 115463910, 112196064, 155449613, 169722927],[3828651, 3828651, 3828651, 3828651, 3828651, 3914941, 3914941, 4055080, 3725107, 3725107, 3628022, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5727095, 3395109, 3506743, 2479778, 2242129]⟩,
⟨50132,102587327713,12463458814,0,0,0,0,[88582841, 88582841, 88582841, 88582841, 88582841, 96340857, 96340857, 88920008, 96340857, 96340857, 102965340, 94272982, 171675901, 171675901, 171675901, 171675901, 94272982, 94272982, 94272982, 94272982, 68256521, 115463910, 114899976, 155094088, 170340241],[4493147, 4493147, 4493147, 4493147, 4493147, 4114906, 4114906, 4476121, 4114906, 4114906, 3834922, 4205804, 2215191, 2215191, 2215191, 2215191, 4205804, 4205804, 4205804, 4205804, 5890870, 3395109, 3412746, 2485697, 2231851]⟩,
⟨63174,109095320803,23505099093,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 114626236, 114626236, 105796917, 114626236, 114626236, 113932285, 104314095, 189961279, 189961279, 189961279, 189961279, 104314095, 104314095, 104314095, 104314095, 71757431, 121936486, 118485454, 155773121, 170902242],[3370697, 3370697, 3370697, 3370697, 3370697, 3422262, 3422262, 3729199, 3422262, 3422262, 3446386, 3780747, 1994382, 1994382, 1994382, 1994382, 3780747, 3780747, 3780747, 3780747, 5594345, 3213918, 3310525, 2474391, 2224533]⟩]
private theorem success : checkAll pk1_30_30_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_2_0 lg mn ≤ 107466330849619922 := by decide +kernel
theorem cert : Cert pk1_30_30_2_0 ![5000000000000,1490000000000,0,0] 107466330849619922 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_2_0 107466330849619922 ≤ 109900322310110821 := by decide +kernel
end pk1_30_30_2_0_v

namespace pk1_30_30_30_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![55735147227,0,0,519193270],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![135041990129,0,0,41894919],
![0,0,0,0],
![78456264023,22839190601,0,124670904],
![0,0,0,0],
![0,0,0,0],
![570499373469,37491791458,0,449325224],
![0,14102335760,3484576515,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2620792060182,418068912169,63530319207,574368173],
![3491344688469,0,0,1301417397],
![41655117377370,0,0,80735038],
![0,722154851302,38288903043,0],
![16137207159945,185942818492,23133536199,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942548348722,93928175505,26439780025,461792081]
  | some i => match i.val with
    | 1 => ![440573157248,124021609829,18203122141,406453582]
    | 3 => ![415824991448,124021609829,18203122141,431304824]
    | 4 => ![415824991448,124021609829,18203122141,431304824]
    | 5 => ![757225663896,89959806933,18173108002,812817867]
    | 7 => ![984198580125,89834828931,18173108002,812817867]
    | 9 => ![731450431045,90056425758,18197356035,812817867]
    | 10 => ![828843066002,90191344292,20941137659,654545169]
    | 12 => ![689697679122,89758480415,20430148501,674997900]
    | 13 => ![1058131754970,89834828931,18173108002,812817867]
    | 15 => ![856441004945,89834828931,18173108002,812817867]
    | 16 => ![666192116487,90684419372,18173108002,812817867]
    | 17 => ![835421928076,89992217420,18173108002,812817867]
    | 18 => ![683357757906,89758480415,20835639827,660780717]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123991071781,18197678727,135946600,2862858,100334165,3946129,[61257872, 61257872, 61257872, 61257872, 61257872, 67478977, 67478977, 53275960, 75864421, 75864421, 62445033, 75623200, 136839670, 136839670, 136839670, 136839670, 75623200, 75623200, 75623200, 75623200, 60738826, 103358206, 100432974, 148117535, 162860960],[6583503, 6583503, 6583503, 6583503, 6583503, 5961432, 5961432, 7600796, 5278972, 5278972, 6455314, 5295655, 2843250, 2843250, 2843250, 2843250, 5295655, 5295655, 5295655, 5295655, 6643332, 3818318, 3941953, 2601856, 2356380]⟩,
⟨66736,123991071781,18197678727,128310011,3035499,94698049,4184339,[58203236, 58203236, 58203236, 58203236, 58203236, 64833846, 64833846, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 100432974, 148042798, 162860960],[6937906, 6937906, 6937906, 6937906, 6937906, 6210118, 6210118, 7883552, 5477996, 5477996, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,123991071781,18197678727,128310011,3035499,94698049,4184339,[58203236, 58203236, 58203236, 58203236, 58203236, 64833846, 64833846, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 100432974, 148042798, 162860960],[6937906, 6937906, 6937906, 6937906, 6937906, 6210118, 6210118, 7883552, 5477996, 5477996, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨53888,89937441756,17419284519,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 91163937, 91163937, 72859649, 103751393, 103751393, 75170896, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64801225, 103358206, 100432974, 148905473, 162860960],[4246750, 4246750, 4246750, 4246750, 4246750, 4362806, 4362806, 5506620, 3801700, 3801700, 5326936, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6213466, 3818318, 3941953, 2588737, 2356380]⟩,
⟨49888,89812493742,15239754978,0,0,0,0,[121476764, 121476764, 121476764, 121476764, 121476764, 89292033, 89292034, 89895557, 122759093, 122759093, 86241160, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 68335117, 103358206, 100432974, 149590903, 162860960],[3226787, 3226787, 3226787, 3226787, 3226787, 4457334, 4457334, 4426857, 3190890, 3190890, 4617911, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5883737, 3818318, 3941953, 2577324, 2356380]⟩,
⟨53272,90034037398,18191957015,0,0,0,0,[90280799, 90280799, 90280799, 90280799, 90280799, 92611081, 92611082, 70925037, 100996525, 100996525, 73913747, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64399913, 103358206, 100432974, 148827635, 162860960],[4407403, 4407403, 4407403, 4407403, 4407403, 4289728, 4289728, 5660595, 3918134, 3918134, 5422724, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6254658, 3818318, 3941953, 2590033, 2356380]⟩,
⟨58946,90168923560,20935066635,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 94631873, 94631874, 78235023, 111405870, 111405870, 78663919, 87744008, 164816448, 164816448, 164816448, 164816448, 87744008, 87744008, 87744008, 87744008, 65916281, 104764125, 103664988, 149121748, 163753953],[3862973, 3862973, 3862973, 3862973, 3862973, 4187681, 4187681, 5115019, 3534213, 3534213, 5085356, 4535507, 2323821, 2323821, 2323821, 2323821, 4535507, 4535507, 4535507, 4535507, 6103248, 3765102, 3805352, 2585136, 2341512]⟩,
⟨51784,89736163545,15863366021,0,0,0,0,[85127338, 85127338, 85127338, 85127338, 85127338, 88148495, 88148496, 67791176, 96533939, 96533939, 71877303, 86003358, 157509189, 157509189, 157509189, 157509189, 86003358, 86003358, 86003358, 86003358, 63749832, 103936882, 103094351, 148701546, 163406173],[4684143, 4684143, 4684143, 4684143, 4684143, 4515081, 4515081, 5933100, 4106745, 4106745, 5584805, 4632052, 2445486, 2445486, 2445486, 2445486, 4632052, 4632052, 4632052, 4632052, 6321385, 3793860, 3829470, 2592132, 2347302]⟩,
⟨46746,89812493742,13168770468,0,0,0,0,[130602161, 130602161, 130602161, 130602161, 130602161, 89292034, 89292034, 95444785, 122759093, 122759093, 89847157, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 69486237, 103358206, 100432974, 149814172, 162860960],[2980200, 2980200, 2980200, 2980200, 2980200, 4457334, 4457334, 4152778, 3190890, 3190890, 4429301, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5779272, 3818318, 3941953, 2573607, 2356380]⟩,
⟨49416,89812493742,15047726493,0,0,0,0,[105708013, 105708013, 105708013, 105708013, 105708013, 89292034, 89292034, 80306451, 114355562, 114355562, 80009973, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66345974, 103358206, 100432974, 149205091, 162860960],[3732290, 3732290, 3732290, 3732290, 3732290, 4457334, 4457334, 4971757, 3431672, 3431672, 4992262, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6064253, 3818318, 3941953, 2583748, 2356380]⟩,
⟨48940,90661880330,15344307010,0,0,0,0,[82226155, 82226155, 82226155, 82226155, 82226155, 85636245, 85636245, 66026943, 94021689, 94021689, 70730870, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 63383863, 103358206, 100432974, 148630563, 162860960],[4856658, 4856658, 4856658, 4856658, 4856658, 4653882, 4653882, 6093205, 4218494, 4218494, 5676049, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6358949, 3818318, 3941953, 2593314, 2356380]⟩,
⟨54848,89969844467,17972730659,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 91649377, 91649378, 78728841, 112109062, 112109062, 78984811, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 66018718, 103358207, 100432974, 149141616, 162860960],[3828651, 3828651, 3828651, 3828651, 3828651, 4338292, 4338292, 5080866, 3509768, 3509768, 5063163, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6093952, 3818318, 3941953, 2584805, 2356380]⟩,
⟨50132,89736163545,15266405801,0,0,0,0,[84344815, 84344815, 84344815, 84344815, 84344815, 87470877, 87470877, 67315318, 95856321, 95856321, 71568081, 86671542, 156831571, 156831571, 156831571, 156831571, 86671542, 86671542, 86671542, 86671542, 63651121, 103936882, 103572410, 148682400, 163390327],[4730675, 4730675, 4730675, 4730675, 4730675, 4549300, 4549300, 5976284, 4135385, 4135385, 5609415, 4592319, 2456768, 2456768, 2456768, 2456768, 4592319, 4592319, 4592319, 4592319, 6331517, 3793860, 3809265, 2592451, 2347566]⟩,
⟨63174,93904858148,26432328163,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 115173299, 115173299, 86769405, 123558743, 123558743, 84209726, 101981033, 184533992, 184533992, 184533992, 184533992, 101981033, 101981033, 101981033, 101981033, 67686635, 109965498, 110144883, 149465124, 164038148],[3370697, 3370697, 3370697, 3370697, 3370697, 3403244, 3403244, 4586500, 3168505, 3168505, 4738708, 3876524, 2059920, 2059920, 2059920, 2059920, 3876524, 3876524, 3876524, 3876524, 5942587, 3584285, 3578049, 2579419, 2336780]⟩]
private theorem success : checkAll pk1_30_30_30_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_30_0 lg mn ≤ 101655719225914180 := by decide +kernel
theorem cert : Cert pk1_30_30_30_0 ![5000000000000,1490000000000,0,0] 101655719225914180 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_30_0 101655719225914180 ≤ 104089710686405079 := by decide +kernel
end pk1_30_30_30_0_v

namespace pk1_30_30_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258692368015,0,0,418518808],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![10541033362,16707754031,0,228124365],
![0,0,0,0],
![0,0,0,398432509],
![1116447920441,21301136003,0,0],
![0,60910151050,2805874101,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2335449187317,398772211608,71759674038,1538269445],
![4093671169650,0,0,0],
![42880160894602,0,0,117888325],
![0,699271889145,33788381420,0],
![16794677047302,202653932953,23833816212,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448724826799,104636659187,31055784361,382230160]
  | some i => match i.val with
    | 1 => ![440573141267,113268245733,20629963844,406453582]
    | 3 => ![415824980403,113502701581,20629963844,433408958]
    | 4 => ![415824980403,113502701581,20629963844,433408958]
    | 5 => ![1072010649290,90741305406,20599949680,691435325]
    | 7 => ![1245114130217,90741305406,20599949680,691435325]
    | 9 => ![1001774315315,90741305406,20599949680,691435325]
    | 10 => ![1173270445330,91536363306,20643473324,690433391]
    | 12 => ![985960476833,91524131681,21890164819,646167345]
    | 13 => ![1373606834987,90741305406,20599949680,691435325]
    | 15 => ![1108946275174,90741305406,20599949680,691435325]
    | 16 => ![1001673317781,92192168075,20599949680,691435325]
    | 17 => ![1198202928270,91845292084,20599949680,691435325]
    | 18 => ![1198090575841,93849649546,23851844966,582909175]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,113240287873,20623938128,135946600,2862858,100334165,3946129,[67220893, 67220893, 67220893, 67220893, 67220893, 74737790, 74737790, 53275960, 75864421, 75864421, 89072877, 81553325, 158106798, 158106798, 158106798, 158106798, 81553325, 81553325, 81553325, 81553325, 64796372, 115463911, 112196064, 154422962, 169722927],[5984854, 5984854, 5984854, 5984854, 5984854, 5357139, 5357139, 7600796, 5278972, 5278972, 4468401, 4896667, 2435536, 2435536, 2435536, 2435536, 4896667, 4896667, 4896667, 4896667, 6213965, 3395109, 3506743, 2496871, 2242129]⟩,
⟨66736,113240287873,20623938128,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 72092659, 72092659, 51418411, 73219290, 73219290, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463910, 112196064, 154348225, 169722927],[6209301, 6209301, 6209301, 6209301, 6209301, 5567664, 5567664, 7883552, 5477996, 5477996, 4529357, 4962385, 2435536, 2435536, 2435536, 2435536, 4962385, 4962385, 4962385, 4962385, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨66736,113240287873,20623938128,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 72092659, 72092659, 51418411, 73219290, 73219290, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463910, 112196064, 154348225, 169722927],[6209301, 6209301, 6209301, 6209301, 6209301, 5567664, 5567664, 7883552, 5477996, 5477996, 4529357, 4962385, 2435536, 2435536, 2435536, 2435536, 4962385, 4962385, 4962385, 4962385, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨53888,90718752715,17245962911,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 98492310, 98492310, 81253106, 115703589, 115703589, 107252972, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 70599892, 115463910, 112196064, 155548606, 169722927],[3831211, 3831211, 3831211, 3831211, 3831211, 4023975, 4023975, 4914519, 3388400, 3388400, 3678582, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5686474, 3395109, 3506743, 2478130, 2242129]⟩,
⟨49888,90718752715,15043415659,0,0,0,0,[106603833, 106603833, 106603833, 106603833, 106603833, 98492310, 98492310, 94245758, 134204992, 134204992, 115695850, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 73295060, 115463911, 112196064, 156071357, 169722927],[3701148, 3701148, 3701148, 3701148, 3701148, 4023975, 4023975, 4207179, 2901097, 2901097, 3388616, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5471965, 3395109, 3506743, 2469426, 2242129]⟩,
⟨53272,90718752715,18047610188,0,0,0,0,[96301306, 96301306, 96301306, 96301306, 96301306, 98492310, 98492310, 75981388, 108196717, 108196717, 103827307, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 69506338, 115463910, 112196064, 155336501, 169722927],[4116578, 4116578, 4116578, 4116578, 4116578, 4023975, 4023975, 5270882, 3645774, 3645774, 3798491, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5777448, 3395109, 3506743, 2481661, 2242129]⟩,
⟨58946,91513619847,20637473723,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 103994052, 103994052, 88853386, 126526309, 126526309, 112191782, 84232741, 158220958, 158220958, 158220958, 158220958, 84232741, 84232741, 84232741, 84232741, 72176477, 115484415, 112215988, 155854398, 169741700],[3486187, 3486187, 3486187, 3486187, 3486187, 3791873, 3791873, 4479485, 3085432, 3085432, 3506892, 4737339, 2433635, 2433635, 2433635, 2433635, 4737339, 4737339, 4737339, 4737339, 5560993, 3394535, 3506050, 2473038, 2241817]⟩,
⟨51784,91501391156,15469506137,0,0,0,0,[94781093, 94781093, 94781093, 94781093, 94781093, 103936882, 103936882, 74794435, 106506508, 106506508, 103056001, 88813108, 166824621, 166824621, 166824621, 166824621, 88813108, 88813108, 88813108, 88813108, 69260119, 116242290, 113717571, 155288745, 170501348],[4180829, 4180829, 4180829, 4180829, 4180829, 3793860, 3793860, 5352973, 3704531, 3704531, 3831091, 4481519, 2290386, 2290386, 2290386, 2290386, 4481519, 4481519, 4481519, 4481519, 5799792, 3373319, 3453850, 2482456, 2229374]⟩,
⟨46746,90718752715,12973389881,0,0,0,0,[106603833, 106603833, 106603833, 106603833, 106603833, 98492310, 98492310, 103890031, 139152738, 139152738, 121962887, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 75295647, 115463910, 112196064, 156459389, 169722927],[3701148, 3701148, 3701148, 3701148, 3701148, 4023975, 4023975, 3795840, 2792465, 2792465, 3213179, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5318308, 3395109, 3506743, 2462965, 2242129]⟩,
⟨49416,90718752715,14852519126,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 98492310, 98492310, 84025403, 119651311, 119651311, 109054464, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 71174971, 115463910, 112196064, 155660147, 169722927],[3701148, 3701148, 3701148, 3701148, 3701148, 4023975, 4023975, 4749668, 3277888, 3277888, 3615956, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5640703, 3395109, 3506743, 2476272, 2242129]⟩,
⟨48940,92169267260,15030753921,0,0,0,0,[96291570, 96291570, 96291570, 96291570, 96291570, 107059260, 107059260, 75973786, 108185891, 108185891, 103822367, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 69504761, 115463910, 112196064, 155336196, 169722927],[4116989, 4116989, 4116989, 4116989, 4116989, 3685316, 3685316, 5271408, 3646150, 3646150, 3798700, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5777591, 3395109, 3506743, 2481666, 2242129]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 105437974, 105437974, 90724727, 129191079, 129191079, 113407815, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 72564664, 115463910, 112196064, 155929691, 169722927],[3402941, 3402941, 3402941, 3402941, 3402941, 3741677, 3741677, 4384986, 3011181, 3011181, 3464618, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5530098, 3395109, 3506743, 2471785, 2242129]⟩,
⟨50132,93826351031,14374301511,0,0,0,0,[115173299, 115173299, 115173299, 115173299, 115173299, 114806271, 114806271, 90716277, 129179048, 129179048, 113402325, 95867818, 180076036, 180076036, 180076036, 180076036, 95867818, 95867818, 95867818, 95867818, 72562912, 118554597, 116030318, 155929351, 171031546],[3403244, 3403244, 3403244, 3403244, 3403244, 3416003, 3416003, 4385412, 3011446, 3011446, 3464809, 4134899, 2113753, 2113753, 2113753, 2113753, 4134899, 4134899, 4134899, 4134899, 5530237, 3308589, 3379253, 2471790, 2222972]⟩,
⟨72374,104610772411,31047174324,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 149274338, 149274338, 109528162, 155966978, 155966978, 125626654, 115021224, 228513154, 228513154, 228513154, 202924354, 115021224, 115021224, 115021224, 115021224, 76465209, 126324936, 124483966, 156686236, 171657981],[2789957, 2789957, 2789957, 2789957, 2789957, 2582595, 2582595, 3599488, 2471164, 2471164, 3110616, 3408531, 1627160, 1627160, 1627160, 1837843, 3408531, 3408531, 3408531, 3408531, 5237421, 3091069, 3142604, 2459188, 2215407]⟩]
private theorem success : checkAll pk1_30_30_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_4_0 lg mn ≤ 114128701141550420 := by decide +kernel
theorem cert : Cert pk1_30_30_4_0 ![5000000000000,1490000000000,0,0] 114128701141550420 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_4_0 114128701141550420 ≤ 116670532472103419 := by decide +kernel
end pk1_30_30_4_0_v

namespace pk1_30_30_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258692368015,0,0,418518808],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,39962810],
![228742720925,0,0,0],
![0,0,0,0],
![0,0,0,2897438],
![0,0,0,0],
![0,0,0,0],
![399624929975,39427580979,6417791443,554188884],
![0,21707897096,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2573464816112,418395342950,63693588784,1959731558],
![3491344688469,0,0,0],
![43743093049890,0,0,0],
![0,908097669792,64627665230,0],
![16794677047302,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448724826801,114643213617,29142065498,382226515]
  | some i => match i.val with
    | 1 => ![440573141269,124573084619,18078664156,406453582]
    | 3 => ![415824980405,124573084619,18078664156,432160014]
    | 4 => ![415824980405,124573084619,18078664156,432160014]
    | 5 => ![1072010649292,102729889378,18048649993,660431122]
    | 7 => ![1234206727731,102729889378,18048649993,660431122]
    | 9 => ![1068772767707,102854499860,18048649993,660431122]
    | 10 => ![1173270445332,103140968647,18075273850,660431122]
    | 12 => ![998575103619,102729889378,18777779942,660428520]
    | 13 => ![1376657291643,102729889378,18048649993,660431122]
    | 15 => ![1108946275176,102729889378,18048649993,660431122]
    | 16 => ![1122722669897,104313950165,18048649993,660431122]
    | 17 => ![1198202928272,102807685891,18048649993,660431122]
    | 18 => ![1133786746627,103652754220,20759416385,566206738]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124542414249,18073250605,135946600,2862858,100334165,3946129,[67220893, 67220893, 67220893, 67220893, 67220893, 75466498, 75466498, 69653538, 75466498, 75466498, 64753350, 78418656, 107964386, 107964386, 107964386, 107964386, 78418656, 78418656, 78418656, 78418656, 60738826, 103705392, 103936882, 154422962, 169722927],[5984854, 5984854, 5984854, 5984854, 5984854, 5306492, 5306492, 5764089, 5306492, 5306492, 6218380, 5102318, 3653851, 3653851, 3653851, 3653851, 5102318, 5102318, 5102318, 5102318, 6643332, 3803644, 3793860, 2496871, 2242129]⟩,
⟨66736,124542414249,18073250605,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358206, 103936882, 154348225, 169722927],[6209301, 6209301, 6209301, 6209301, 6209301, 5459321, 5459321, 5932663, 5459321, 5459321, 6342278, 5203418, 3723814, 3723814, 3723814, 3723814, 5203418, 5203418, 5203418, 5203418, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨66736,124542414249,18073250605,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358206, 103936882, 154348225, 169722927],[6209301, 6209301, 6209301, 6209301, 6209301, 5459321, 5459321, 5932663, 5459321, 5459321, 6342278, 5203418, 3723814, 3723814, 3723814, 3723814, 5203418, 5203418, 5203418, 5203418, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨53888,102704460117,14587121316,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 104400062, 104400062, 97630684, 104400062, 104400062, 82933445, 87986220, 138276375, 138276375, 138276375, 138276375, 87986220, 87986220, 87986220, 87986220, 66542346, 103936882, 103936882, 155548606, 169722927],[3831211, 3831211, 3831211, 3831211, 3831211, 3777759, 3777759, 4060391, 3777759, 3777759, 4814600, 4523276, 2811706, 2811706, 2811706, 2811706, 4523276, 4523276, 4523276, 4523276, 6046432, 3793860, 3793860, 2478130, 2242129]⟩,
⟨49888,102704460117,12446734469,0,0,0,0,[118645210, 118645210, 118645210, 118645210, 118645210, 104400062, 104400062, 109804656, 104400062, 104400062, 90844330, 87986220, 151466330, 151466330, 151466330, 151466330, 87986220, 87986220, 87986220, 87986220, 69067689, 103936882, 103936882, 156038418, 169722927],[3306053, 3306053, 3306053, 3306053, 3306053, 3777759, 3777759, 3589877, 3777759, 3777759, 4378946, 4523276, 2546099, 2546099, 2546099, 2546099, 4523276, 4523276, 4523276, 4523276, 5817256, 3793860, 3793860, 2469974, 2242129]⟩,
⟨53272,102829040700,15494605172,0,0,0,0,[102741905, 102741905, 102741905, 102741905, 102741905, 105515182, 105515183, 97387662, 105515183, 105515183, 82775524, 87986220, 138013071, 138013071, 138013071, 138013071, 87986220, 87986220, 87986220, 87986220, 66491934, 104175024, 103936882, 155538828, 169722927],[3844366, 3844366, 3844366, 3844366, 3844366, 3738993, 3738993, 4070663, 3738993, 3738993, 4823991, 4523276, 2817487, 2817487, 2817487, 2817487, 4523276, 4523276, 4523276, 4523276, 6051007, 3785582, 3793860, 2478292, 2242129]⟩,
⟨58946,103115440751,18069890469,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 108078747, 108078748, 105230963, 108078748, 108078748, 87872255, 87986220, 146510938, 146510938, 146510938, 146510938, 87986220, 87986220, 87986220, 87986220, 68118931, 104722492, 103936882, 155854398, 169722927],[3486187, 3486187, 3486187, 3486187, 3486187, 3649875, 3649875, 3748874, 3649875, 3649875, 4529031, 4523276, 2630910, 2630910, 2630910, 2630910, 4523276, 4523276, 4523276, 4523276, 5903356, 3766550, 3793860, 2473038, 2242129]⟩,
⟨51784,102704460117,12969862798,0,0,0,0,[95993731, 95993731, 95993731, 95993731, 95993731, 99806624, 99806624, 92118817, 99806624, 99806624, 79351726, 87986220, 132304513, 132304513, 132304513, 132304513, 87986220, 87986220, 87986220, 87986220, 65398976, 103936882, 104796499, 155326839, 170532877],[4129577, 4129577, 4129577, 4129577, 4129577, 3968425, 3968425, 4314586, 3968425, 3968425, 5037787, 4523276, 2942823, 2942823, 2942823, 2942823, 4523276, 4523276, 4523276, 4523276, 6152111, 3793860, 3763977, 2481822, 2228993]⟩,
⟨46746,102704460117,10389388376,0,0,0,0,[131707428, 131707428, 131707428, 131707428, 131707428, 104400063, 104400063, 120496567, 104400063, 104400063, 97792142, 87986220, 163050538, 163050538, 163050538, 163050538, 87986220, 87986220, 87986220, 87986220, 71285596, 103936882, 103936882, 156468601, 169722927],[2955933, 2955933, 2955933, 2955933, 2955933, 3777758, 3777758, 3254226, 3777758, 3777758, 4053567, 4523276, 2353224, 2353224, 2353224, 2353224, 4523276, 4523276, 4523276, 4523276, 5631898, 3793860, 3793860, 2462812, 2242129]⟩,
⟨49416,102704460117,12270808535,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 104400062, 104400062, 100402980, 104400062, 104400062, 84734937, 87986220, 141280034, 141280034, 141280034, 141280034, 87986220, 87986220, 87986220, 87986220, 67117425, 103936882, 103936882, 155660147, 169722927],[3701148, 3701148, 3701148, 3701148, 3701148, 3777759, 3777759, 3943220, 3777759, 3777759, 4707477, 4523276, 2745758, 2745758, 2745758, 2745758, 4523276, 4523276, 4523276, 4523276, 5994243, 3793860, 3793860, 2476272, 2242129]⟩,
⟨48940,104288140821,12509894709,0,0,0,0,[107928138, 107928138, 107928138, 107928138, 107928138, 109902430, 109902430, 101436972, 109902430, 109902430, 85406846, 87986220, 142400318, 142400318, 142400318, 142400318, 87986220, 87986220, 87986220, 87986220, 67331914, 106964169, 103936882, 155701750, 169722927],[3655111, 3655111, 3655111, 3655111, 3655111, 3586478, 3586478, 3899519, 3586478, 3586478, 4667523, 4523276, 2721162, 2721162, 2721162, 2721162, 4523276, 4523276, 4523276, 4523276, 5974778, 3688621, 3793860, 2475580, 2242129]⟩,
⟨54848,102782237963,15118408326,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 105096251, 105096252, 107102304, 105096252, 105096252, 89088288, 87986220, 148538452, 148538452, 148538452, 148538452, 87986220, 87986220, 87986220, 87986220, 68507118, 104085558, 103936882, 155929691, 169722927],[3402941, 3402941, 3402941, 3402941, 3402941, 3753557, 3753557, 3683819, 3753557, 3753557, 4467623, 4523276, 2594847, 2594847, 2594847, 2594847, 4523276, 4523276, 4523276, 4523276, 5868128, 3788692, 3793860, 2471785, 2242129]⟩,
⟨50132,103627103524,12236674965,0,0,0,0,[108991740, 108991740, 108991740, 108991740, 108991740, 110802175, 110802175, 102267413, 110802175, 110802175, 85946482, 94698049, 143300063, 143300063, 143300063, 143300063, 94698049, 94698049, 94698049, 94698049, 67504179, 105700562, 107133165, 155735162, 170870825],[3618136, 3618136, 3618136, 3618136, 3618136, 3555199, 3555199, 3864420, 3555199, 3555199, 4635434, 4184339, 2701407, 2701407, 2701407, 2701407, 4184339, 4184339, 4184339, 4184339, 5959145, 3732549, 3682747, 2475023, 2224912]⟩,
⟨72374,114614925844,29133914643,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 136413246, 136413246, 125905739, 136413246, 136413246, 101307127, 122686606, 168911134, 168911134, 168911134, 168911134, 122686606, 122686606, 122686606, 122686606, 72407663, 114219232, 116976467, 156686236, 171657981],[2789957, 2789957, 2789957, 2789957, 2789957, 2852613, 2852613, 3102804, 2852613, 2852613, 3905007, 3192919, 2255646, 2255646, 2255646, 2255646, 3192919, 3192919, 3192919, 3192919, 5542593, 3436411, 3352767, 2459188, 2215407]⟩]
private theorem success : checkAll pk1_30_30_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_8_0 lg mn ≤ 113248867643180735 := by decide +kernel
theorem cert : Cert pk1_30_30_8_0 ![5000000000000,1490000000000,0,0] 113248867643180735 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_8_0 113248867643180735 ≤ 115790698973733734 := by decide +kernel
end pk1_30_30_8_0_v

namespace pk2_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1184843775501,0,0,246306615],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1725228980502,25874730200,10846232888,0],
![0,76099283056,0,519287354],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1166901119408,206220758240,90430492119,1269267852],
![9771123378534,265106873006,0,0],
![0,0,0,73208588],
![40830829859250,558399040582,18658236250,0],
![18056788425802,233200278402,27455602065,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2742114921263,127697172816,22531352798,388992164]
  | some i => match i.val with
    | 1 => ![440573356398,128083167946,17286501208,406453886]
    | 3 => ![440573356398,128083167946,17286501208,406453886]
    | 4 => ![440573356398,128083167946,17286501208,406453886]
    | 5 => ![2524228471662,125457416712,20895213400,436706189]
    | 7 => ![2563941123611,125774077117,21067276360,430726086]
    | 9 => ![2301260895483,125457416712,22678465008,451651582]
    | 10 => ![2762059460603,127962010495,22695233352,384405732]
    | 12 => ![2739504880083,130671662730,26600125605,375370063]
    | 13 => ![2950778342267,125457416712,20895213400,436706189]
    | 15 => ![2681686975835,126894775203,22034831421,402888270]
    | 16 => ![3070999315978,136438737373,28662738681,330029744]
    | 17 => ![2892118667323,129689007839,23763894297,354500008]
    | 18 => ![3532561536731,140303926173,33251597779,284242949]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128051655358,17281277731,135946600,2862858,100334165,3946129,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 143815982, 139745719, 166454040, 182896826],[4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2690080, 2779446, 2296556, 2079690]⟩,
⟨66736,128051655358,17281277731,135946601,2862858,100334165,3946129,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 143815982, 139745719, 166454040, 182896826],[4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2690080, 2779446, 2296556, 2079690]⟩,
⟨66736,128051655358,17281277731,135946601,2862858,100334165,3946129,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 143815982, 139745719, 166454040, 182896826],[4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2690080, 2779446, 2296556, 2079690]⟩,
⟨53888,125426534153,9546584819,0,0,0,0,[140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 170456466, 114150348, 170456466, 170456466, 170456466, 214417546, 114150348, 114150348, 114150348, 114150348, 84330942, 143815982, 143815982, 169168339, 185143315],[2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2229916, 3438806, 2229916, 2229916, 2229916, 1743215, 3438806, 3438806, 3438806, 3438806, 4731500, 2690080, 2690080, 2251363, 2052562]⟩,
⟨49888,125743118578,7455452015,0,0,0,0,[142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 209197981, 114769131, 170456466, 215579854, 215579854, 215579854, 114769131, 114769131, 114769131, 114769131, 84949252, 144202230, 144202230, 169288266, 185242573],[2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 1786190, 3417295, 2229916, 1733645, 1733645, 1733645, 3417295, 3417295, 3417295, 3417295, 4694733, 2681599, 2681599, 2249366, 2051363]⟩,
⟨53272,125426534153,10730761884,0,0,0,0,[127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 196386144, 120563383, 170456466, 223491182, 170456466, 223491182, 120563383, 120563383, 120563383, 120563383, 80859408, 143815982, 143815983, 168495004, 184586030],[3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 1916797, 3252356, 2229916, 1668508, 2229916, 1668508, 3252356, 3252356, 3252356, 3252356, 4937930, 2690080, 2690080, 2262574, 2059292]⟩,
⟨58946,127930526978,12578097380,0,0,0,0,[153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 218860928, 120623446, 170456466, 170456466, 170456466, 226576472, 120623446, 120623446, 120623446, 120623446, 88033895, 146870971, 146158151, 169886559, 185737750],[2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 1706631, 3250675, 2229916, 2229916, 2229916, 1643105, 3250675, 3250675, 3250675, 3250675, 4520868, 2623005, 2638655, 2239405, 2045384]⟩,
⟨51784,130639529052,6736953829,0,0,0,0,[152056801, 152056801, 152056801, 152056801, 152056801, 152056801, 152056801, 152056801, 152056801, 152056801, 217760861, 134666691, 170456466, 247816019, 247816019, 202924354, 134666691, 134666691, 134666691, 134666691, 87682727, 148911824, 148911824, 169818447, 185681377],[2536268, 2536268, 2536268, 2536268, 2536268, 2536268, 2536268, 2536268, 2536268, 2536268, 1715688, 2890960, 2229916, 1468231, 1468231, 1837843, 2890960, 2890960, 2890960, 2890960, 4538602, 2588631, 2588631, 2240539, 2046065]⟩,
⟨46746,125426534153,5490731040,0,0,0,0,[140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 214417546, 114150348, 170456466, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 90972185, 143815982, 143815982, 170456466, 186209434],[2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 1743215, 3438806, 2229916, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 4372489, 2690080, 2690080, 2229916, 2039688]⟩,
⟨49416,126863547761,7066962792,0,0,0,0,[148847592, 148847592, 148847592, 148847592, 148847593, 148847593, 148847593, 148847592, 148847592, 148847592, 214940866, 118248468, 222115366, 222115366, 222115366, 222115366, 118248468, 118248468, 118248468, 118248468, 86782518, 145569206, 145379562, 169643844, 185536867],[2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 1738906, 3317159, 1679835, 1679835, 1679835, 1679835, 3317159, 3317159, 3317159, 3317159, 4585720, 2651586, 2655750, 2243446, 2047810]⟩,
⟨48940,136405219930,5829188425,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 233929013, 142084140, 170456466, 266215684, 266215684, 266215684, 142084140, 142084140, 142084140, 142084140, 92843986, 153193615, 153193615, 170819519, 186509914],[2229916, 2229916, 2229916, 2229916, 2229916, 2229916, 2229916, 2229916, 2229916, 2229916, 1582568, 2728104, 2229916, 1365088, 1365088, 1365088, 2728104, 2728104, 2728104, 2728104, 4277966, 2517340, 2517340, 2225532, 2036059]⟩,
⟨54848,129657109942,9131271939,0,0,0,0,[160527648, 160527648, 160527649, 160527648, 160527648, 160527649, 160527649, 160527649, 160527649, 160527649, 225204363, 124466628, 170456466, 233795422, 233795422, 233795422, 124466628, 124466628, 124466628, 124466628, 90058870, 148182248, 147418062, 170279321, 186062820],[2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 1654402, 3143090, 2229916, 1583668, 1583668, 1583668, 3143090, 3143090, 3143090, 3143090, 4418610, 2600778, 2613502, 2232866, 2041458]⟩,
⟨50016,140269481307,4244687028,0,0,0,0,[196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 250671240, 158587109, 291834794, 291834794, 291834794, 170456466, 158587109, 158587109, 158587109, 158587109, 100030360, 156063341, 156063341, 172213379, 187663543],[1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1444722, 2427539, 1233840, 1233840, 1233840, 2229916, 2427539, 2427539, 2427539, 2427539, 3958969, 2469559, 2469559, 2208700, 2022128]⟩,
⟨65075,127665752845,21991140892,0,0,0,0,[152201661, 152201661, 152201661, 152201661, 152201661, 152201662, 152201661, 152201662, 152201662, 152201662, 170456466, 120034088, 225469435, 170456466, 170456466, 225469435, 120034088, 120034088, 120034088, 120034088, 87723362, 146547934, 145964942, 169826329, 185687900],[2533856, 2533856, 2533856, 2533856, 2533856, 2533856, 2533856, 2533856, 2533856, 2533856, 2229916, 3267173, 1652220, 2229916, 2229916, 1652220, 3267173, 3267173, 3267173, 3267173, 4536550, 2630097, 2642897, 2240408, 2045986]⟩]
private theorem success : checkAll pk2_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_0_0_0_0 lg mn ≤ 133293702702576961 := by decide +kernel
theorem cert : Cert pk2_0_0_0_0 ![5000000000000,1490000000000,0,0] 133293702702576961 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_0_0_0_0 133293702702576961 ≤ 135823555913414011 := by decide +kernel
end pk2_0_0_0_0_v

namespace pk2_12_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754334821339,0,0,325131346],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1270423459332,21065171926,3550309850,610560090],
![0,70935955054,5395633931,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838083975962,243398081404,81538081533,370914651],
![8995101789320,241255402224,0,985389680],
![0,0,0,140344923],
![41820983067241,566472786004,30016468808,0],
![18056788425802,233296974553,24311265040,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2077245329644,133978641359,20816838539,415255728]
  | some i => match i.val with
    | 1 => ![440573356398,116656456417,19865305369,406453776]
    | 3 => ![440573356398,116656456417,19865305369,406453924]
    | 4 => ![440573356398,116656456417,19865305369,406453924]
    | 5 => ![1873930340595,113934009033,19835290951,456042760]
    | 7 => ![1890046897840,114003092920,19835290951,451529008]
    | 9 => ![1726548540809,113934009033,21744505267,497319272]
    | 10 => ![2050676355520,116208541302,20521025988,424496163]
    | 12 => ![1986969429307,115285243870,23140251301,429013398]
    | 13 => ![2458213986863,114072436104,19835290951,449233257]
    | 15 => ![1968427275557,115016512015,19835290951,449233257]
    | 16 => ![2244097922857,119384462872,23080018497,376263309]
    | 17 => ![2124629398732,117280330988,21261053952,398779576]
    | 18 => ![2448589087482,123432901313,28577035688,342200780]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 133850054, 130061845, 166454040, 182896826],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 133850054, 130061845, 166454040, 182896826],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 133850054, 130061845, 166454040, 182896826],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨53888,113905891428,12102259096,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 153361249, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77574937, 133850054, 130061845, 168504603, 182896826],[3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 2514549, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5160671, 2908890, 2992063, 2262414, 2079690]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 154147314, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77825867, 133850054, 130061845, 168553273, 182896826],[3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 2501461, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5143316, 2908890, 2992063, 2261604, 2079690]⟩,
⟨53272,113905891428,13159462069,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 146172903, 105235633, 202586354, 202586354, 202586354, 202586354, 105235633, 105235633, 105235633, 105235633, 75280246, 133850054, 132313092, 168059528, 184225608],[3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 2638331, 3748711, 1841925, 1841925, 1841925, 1841925, 3748711, 3748711, 3748711, 3748711, 5319374, 2908890, 2942635, 2269825, 2063644]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619601, 138619601, 138619601, 138619601, 161981780, 105969418, 170456466, 199050663, 199050663, 199050663, 105969418, 105969418, 105969418, 105969418, 80326816, 134682058, 130870301, 169038354, 183658571],[2804171, 2804171, 2804171, 2804171, 2804170, 2804170, 2804170, 2804170, 2804170, 2804170, 2371018, 3723202, 2229916, 1884621, 1884621, 1884621, 3723202, 3723202, 3723202, 3723202, 4970348, 2890623, 2974313, 2253527, 2070491]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 158874566, 115389913, 216745918, 216745918, 216745918, 216745918, 115389913, 115389913, 115389913, 115389913, 79334919, 135498228, 133958624, 168845967, 184876504],[2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2422753, 3397180, 1724044, 1724044, 1724044, 1724044, 3397180, 3397180, 3397180, 3397180, 5038949, 2872703, 2906506, 2256731, 2055784]⟩,
⟨46746,114044285285,7944632776,0,0,0,0,[128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 157970190, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 86672045, 133850054, 130061845, 170269067, 182896826],[3035337, 3035337, 3035337, 3035337, 3035337, 3035337, 3035337, 3035337, 3035337, 3035337, 2437811, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 4592289, 2908890, 2992063, 2233036, 2079690]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059793, 133059792, 133059793, 133059793, 133059792, 133059793, 157970190, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 79046221, 133850054, 130061845, 168789972, 182896826],[2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2437811, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5058916, 2908890, 2992063, 2257663, 2079690]⟩,
⟨48940,119355037472,9375814216,0,0,0,0,[151694312, 151694312, 151694312, 151694312, 151694312, 151694312, 151694312, 151694312, 151694312, 151694312, 170456466, 115173299, 216339034, 216339034, 216339034, 216339034, 115173299, 115173299, 115173299, 115173299, 83338324, 137787251, 133887611, 169622463, 185519171],[2542303, 2542303, 2542303, 2542303, 2542303, 2542303, 2542303, 2542303, 2542303, 2542303, 2229916, 3403244, 1727394, 1727394, 1727394, 1727394, 3403244, 3403244, 3403244, 3403244, 4790525, 2822445, 2908065, 2243802, 2048023]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 143618593, 165588722, 108630752, 204049655, 204049655, 204049655, 204049655, 108630752, 108630752, 108630752, 108630752, 81478237, 135579935, 131742767, 169261683, 184480627],[2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2310963, 3630685, 1828578, 1828578, 1828578, 1828578, 3630685, 3630685, 3630685, 3630685, 4901132, 2870909, 2955157, 2249809, 2060564]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 170456466, 134941997, 251394156, 251394156, 250671240, 251394156, 134941997, 134941997, 134941997, 134941997, 86522185, 144456787, 140368388, 170240001, 186030276],[2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2229916, 2884915, 1441019, 1441019, 1444722, 1441019, 2884915, 2884915, 2884915, 2884915, 4601200, 2676010, 2765774, 2233520, 2041851]⟩,
⟨65075,133945714197,20810717487,0,0,0,0,[140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 163277644, 106925554, 200846648, 200846648, 170456466, 200846648, 106925554, 106925554, 106925554, 106925554, 80740486, 135004638, 131183752, 169118589, 183953911],[2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2349442, 3689964, 1862933, 1862933, 2229916, 1862933, 3689964, 3689964, 3689964, 3689964, 4945002, 2883540, 2967431, 2252192, 2066925]⟩]
private theorem success : checkAll pk2_12_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_12_0_0_0 lg mn ≤ 123428960718675521 := by decide +kernel
theorem cert : Cert pk2_12_0_0_0 ![5000000000000,1490000000000,0,0] 123428960718675521 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_12_0_0_0 123428960718675521 ≤ 125958813929512571 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487435088939,0,0,378911291],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,68137968],
![0,284138206,0,0],
![0,0,0,0],
![0,0,0,0],
![960845922126,81131344040,6892644403,582689493],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2272849498068,498352314597,77717295464,1385081074],
![8391580899205,0,0,0],
![0,0,0,156994466],
![42590964193411,570394094751,35616831750,0],
![18056788425802,233909978157,25098342427,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1614408591502,126652641449,22193882325,438856212]
  | some i => match i.val with
    | 1 => ![440573087071,118931137937,19351950485,406453803]
    | 3 => ![415824867843,118931137937,19351950485,430989624]
    | 4 => ![415824867843,118931137937,19351950485,430989624]
    | 5 => ![1429690409936,106286510445,19321936068,518395277]
    | 7 => ![1460776126218,106286510445,19321936068,518395277]
    | 9 => ![1330170089451,106384223470,19321936068,539711695]
    | 10 => ![1564668480921,106286510445,19321936068,518395277]
    | 12 => ![1393191112046,106644695688,21960150389,513343904]
    | 13 => ![1850340501395,106286510445,19321936068,518395277]
    | 15 => ![1485833448733,106286510445,19321936068,518395277]
    | 16 => ![1663627520031,108752951924,20027796334,498640617]
    | 17 => ![1604993319120,107028750909,19321936068,518395277]
    | 18 => ![1736811561166,109914493087,24998013349,406507706]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,118901821309,19346231419,135946600,2862858,100334165,3946129,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 92126086, 84348781, 153603424, 153603424, 153603424, 153603424, 84348781, 84348781, 84348781, 84348781, 64796372, 126100166, 122531294, 166528777, 182896826],[5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5764089, 5306492, 5306492, 4314219, 4730439, 2510517, 2510517, 2510517, 2510517, 4730439, 4730439, 4730439, 4730439, 6213965, 3097361, 3197267, 2295311, 2079690]⟩,
⟨66736,118901821309,19346231419,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 126100166, 122531294, 166454040, 182896826],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 4375174, 4796157, 2544026, 2544026, 2544026, 2544026, 4796157, 4796157, 4796157, 4796157, 6253516, 3097361, 3197267, 2296556, 2079690]⟩,
⟨66736,118901821309,19346231419,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411047, 126100166, 122531294, 166454040, 182896826],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 4375174, 4796157, 2544026, 2544026, 2544026, 2544026, 4796157, 4796157, 4796157, 4796157, 6253516, 3097361, 3197267, 2296556, 2079690]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 103936882, 116263772, 116263772, 116594897, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72607400, 126100166, 122531294, 168043795, 182896826],[3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3793860, 3372718, 3372718, 3363449, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5526696, 3097361, 3197267, 2270087, 2079690]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[118791706, 118791706, 118791706, 118791706, 118791706, 118791706, 118791706, 103936882, 118791706, 118791706, 118111065, 94272983, 177080332, 177080332, 177080332, 177080332, 94272983, 94272983, 94272983, 94272983, 73091397, 126100166, 122531294, 168137670, 182896826],[3301952, 3301952, 3301952, 3301952, 3301952, 3301952, 3301952, 3793860, 3301952, 3301952, 3321005, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5488175, 3097361, 3197267, 2268524, 2079690]⟩,
⟨53272,106357917379,14750672421,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 111740941, 94272983, 177080332, 177080332, 177080332, 177080332, 94272983, 94272983, 94272983, 94272983, 71057901, 126100167, 122531294, 167743256, 182896826],[3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3967073, 3646679, 3646679, 3522565, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5650021, 3097361, 3197267, 2275091, 2079690]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 103936882, 127240336, 127240336, 123178265, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 74708968, 126100166, 122531294, 168451412, 182896826],[3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3793860, 3065443, 3065443, 3179156, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5359433, 3097361, 3197267, 2263300, 2079690]⟩,
⟨51784,106618327099,12096595698,0,0,0,0,[113295596, 113295596, 113295596, 113295596, 113295596, 113295596, 113295596, 104568773, 113295596, 113295596, 114814686, 103761766, 191432522, 191432522, 191432522, 191432522, 103761766, 103761766, 103761766, 103761766, 72039114, 127727579, 125642004, 167933571, 184121360],[3468520, 3468520, 3468520, 3468520, 3468520, 3468520, 3468520, 3771894, 3468520, 3468520, 3415711, 3801262, 1976615, 1976615, 1976615, 1976615, 3801262, 3801262, 3801262, 3801262, 5571926, 3051804, 3110187, 2271922, 2064903]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 103936882, 128697654, 128697654, 137111487, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 79156784, 126100166, 122531294, 169314106, 182896826],[3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3793860, 3024648, 3024648, 2837282, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5051269, 3097361, 3197267, 2248936, 2079690]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 103936882, 120829392, 120829392, 119333200, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 73481531, 126100166, 122531294, 168213340, 182896826],[3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3793860, 3244909, 3244909, 3286793, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5457124, 3097361, 3197267, 2267264, 2079690]⟩,
⟨48940,108726077475,11586754993,0,0,0,0,[135287768, 135287768, 135287768, 135287768, 135287768, 135287768, 135287768, 124866953, 135287768, 135287768, 128004839, 96811440, 181848515, 181848515, 181848515, 181848515, 96811440, 96811440, 96811440, 96811440, 76249725, 126956588, 123363477, 168750256, 183680927],[2877324, 2877324, 2877324, 2877324, 2877324, 2877324, 2877324, 3131883, 2877324, 2877324, 3044042, 4095017, 2092349, 2092349, 2092349, 2092349, 4095017, 4095017, 4095017, 4095017, 5252324, 3073387, 3173971, 2258324, 2070221]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519584, 130519585, 130519584, 130519584, 130519585, 130519585, 130519585, 113693081, 130519585, 130519585, 125145046, 94272983, 177080332, 177080332, 177080332, 177080332, 94272983, 94272983, 94272983, 94272983, 75336811, 126100167, 122531294, 168573188, 182896826],[2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 3454702, 2982013, 2982013, 3124098, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5315461, 3097361, 3197267, 2261272, 2079690]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 131574278, 114686711, 215425037, 215425037, 215425037, 215425037, 114686711, 114686711, 114686711, 114686711, 77389175, 132744555, 129223530, 168971262, 184980205],[2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2985519, 2746656, 2746656, 2958856, 3420160, 1734920, 1734920, 1734920, 1734920, 3420160, 3420160, 3420160, 3420160, 5173518, 2933162, 3010469, 2254645, 2054532]⟩,
⟨65075,126621472105,22187430862,0,0,0,0,[131285217, 131285217, 131285217, 131285217, 131285217, 131285217, 131285217, 121172708, 131285217, 131285217, 125604246, 104493564, 196278450, 196278450, 196278450, 196278450, 104493564, 104493564, 104493564, 104493564, 75483399, 129548372, 125881909, 168601620, 184674271],[2965203, 2965203, 2965203, 2965203, 2965203, 2965203, 2965203, 3235299, 2965203, 2965203, 3111244, 3774508, 1918097, 1918097, 1918097, 1918097, 3774508, 3774508, 3774508, 3774508, 5305323, 3003337, 3103471, 2260799, 2058226]⟩]
private theorem success : checkAll pk2_12_12_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_12_12_0_0 lg mn ≤ 116693746965460774 := by decide +kernel
theorem cert : Cert pk2_12_12_0_0 ![5000000000000,1490000000000,0,0] 116693746965460774 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_12_12_0_0 116693746965460774 ≤ 119223600176297824 := by decide +kernel
end pk2_12_12_0_0_v

namespace pk2_12_12_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![190777137354,0,0,486834299],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,192317659],
![112529034166,19872905627,0,0],
![0,0,0,0],
![0,0,0,0],
![536426603327,39345476970,0,675241223],
![0,13511278295,1506885168,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2620792060182,1326090233445,79456485135,1361446280],
![7449438404693,0,0,0],
![43639684816976,0,0,0],
![0,0,37248977204,0],
![18009515347122,0,25830977133,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1127715366809,95413649644,28065771500,481490860]
  | some i => match i.val with
    | 1 => ![440573101748,115258436239,20180813487,406453582]
    | 3 => ![415824791002,115258436239,20180813487,432268157]
    | 4 => ![415824791002,115258436239,20180813487,432268157]
    | 5 => ![973087149461,91538485858,20150798897,561153142]
    | 7 => ![1171493989517,91538485858,20150798897,561153142]
    | 9 => ![917969318416,91538485858,20150798897,597924739]
    | 10 => ![1065086299519,93642246451,20177423181,561153142]
    | 12 => ![849808283875,93085122034,21522467327,648210777]
    | 13 => ![1231384864658,91538485858,20150798897,561153142]
    | 15 => ![995723842564,92056123420,20150798897,561153142]
    | 16 => ![820924927630,94214628116,20150798897,671282853]
    | 17 => ![1076814927855,93910452978,20150798897,561153142]
    | 18 => ![1044333458772,93167687902,22880661696,521970970]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,115230000848,20174895541,135946600,2862858,100334165,3946129,[67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 55833362, 79506135, 79506135, 62445033, 75623200, 136839670, 136839670, 136839670, 136839670, 75623200, 75623200, 75623200, 75623200, 60738826, 114243557, 119209324, 166063633, 182393695],[5961432, 5961432, 5961432, 5961432, 5961432, 5961432, 5961432, 7242730, 5027107, 5027107, 6455314, 5295655, 2843250, 2843250, 2843250, 2843250, 5295655, 5295655, 5295655, 5295655, 6643332, 3435565, 3290261, 2303056, 2085766]⟩,
⟨66736,115230000848,20174895541,128310011,3035499,94698049,4184339,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 113994462, 119209324, 165988896, 182393695],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3444225, 3290261, 2304300, 2085766]⟩,
⟨66736,115230000848,20174895541,128310011,3035499,94698049,4184339,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 113994462, 119209324, 165988896, 182393695],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3444225, 3290261, 2304300, 2085766]⟩,
⟨53888,91515741889,17069163337,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 116031130, 116031130, 79112747, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 66059558, 117683150, 119209324, 167095636, 182393695],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 4900842, 3379230, 3379230, 5054315, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6090246, 3332984, 3290261, 2285873, 2085766]⟩,
⟨49888,91515741889,14870749438,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 96374955, 136118666, 136118666, 88789750, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 69148688, 119680122, 119209324, 167694800, 182393695],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 4113465, 2859081, 2859081, 4482699, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5809905, 3277082, 3290261, 2275897, 2085766]⟩,
⟨53272,91515741889,17879594584,0,0,0,0,[98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 76424453, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65201390, 117128387, 119209324, 166929187, 182393695],[4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 5176495, 3578215, 3578215, 5240239, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6172392, 3348514, 3290261, 2288645, 2085766]⟩,
⟨58946,93618997701,20171535405,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 83599867, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 67491953, 118609124, 119209324, 167373462, 182393695],[3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 4502971, 3103971, 3103971, 4774972, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5960255, 3307063, 3290261, 2281248, 2085766]⟩,
⟨51784,93062006962,15121299506,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 73099999, 82819159, 155565717, 155565717, 155565717, 155565717, 82819159, 82819159, 82819159, 82819159, 64140145, 116442344, 120826824, 166723349, 183001565],[4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 5556720, 3839585, 3839585, 5487490, 4821396, 2477845, 2477845, 2477845, 2477845, 4821396, 4821396, 4821396, 4821396, 6281322, 3367719, 3244981, 2292072, 2078425]⟩,
⟨46746,91515741889,12801566796,0,0,0,0,[104003973, 104003973, 104003973, 104003973, 104003973, 104003973, 104003973, 100870191, 136118666, 136118666, 91710842, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 70081170, 120282926, 119209324, 167875663, 182393695],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3923474, 2859081, 2859081, 4335188, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5727759, 3260207, 3290261, 2272886, 2085766]⟩,
⟨49416,92033255248,14569376463,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423393, 83182166, 118450550, 118450550, 80216818, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 66412004, 117910989, 119209324, 167163996, 182393695],[3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 4799810, 3311502, 3311502, 4977956, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6058261, 3326606, 3290261, 2284735, 2085766]⟩,
⟨48940,94191242027,14610160894,0,0,0,0,[87740788, 87740788, 87740788, 87740788, 87740788, 87740788, 87740788, 70062265, 99767946, 99767946, 71691251, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 63690440, 116151631, 119209324, 166636125, 182393695],[4535670, 4535670, 4535670, 4535670, 4535670, 4535670, 4535670, 5729263, 3970060, 3970060, 5599612, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6327481, 3375857, 3290261, 2293524, 2085766]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 127117622, 127117622, 84171926, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67674568, 118727176, 119209324, 167408881, 182393695],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 4458516, 3068879, 3068879, 4740956, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5943682, 3303758, 3290261, 2280658, 2085766]⟩,
⟨50132,93144553019,14523007391,0,0,0,0,[111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 86830657, 123645964, 123645964, 82587679, 87703578, 164740504, 164740504, 164740504, 164740504, 87703578, 87703578, 87703578, 87703578, 67168839, 118400246, 122428084, 167310791, 183487761],[3526811, 3526811, 3526811, 3526811, 3526811, 3526811, 3526811, 4582858, 3166063, 3166063, 4835161, 4537549, 2325086, 2325086, 2325086, 2325086, 4537549, 4537549, 4537549, 4537549, 5989578, 3312910, 3200156, 2282291, 2072554]⟩,
⟨65075,95389975859,28057911122,0,0,0,0,[120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 93089053, 132557855, 132557855, 86654507, 104941751, 189891391, 189891391, 189891391, 189891391, 104941751, 104941751, 104941751, 104941751, 68467067, 119239488, 128505477, 167562594, 183696166],[3253271, 3253271, 3253271, 3253271, 3253271, 3253271, 3253271, 4265591, 2937261, 2937261, 4593332, 3758928, 1995226, 1995226, 1995226, 1995226, 3758928, 3758928, 3758928, 3758928, 5871762, 3289417, 3030028, 2278099, 2070037]⟩]
private theorem success : checkAll pk2_12_12_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_12_12_12_0 lg mn ≤ 109665198941919546 := by decide +kernel
theorem cert : Cert pk2_12_12_12_0 ![5000000000000,1490000000000,0,0] 109665198941919546 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_12_12_12_0 109665198941919546 ≤ 112195052152756596 := by decide +kernel
end pk2_12_12_12_0_v

namespace pk2_12_4_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![190777137354,0,0,486834299],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,192317659],
![112529034166,19872905627,0,0],
![0,0,0,0],
![0,0,0,0],
![1606208902162,21272709765,4756721554,0],
![0,76515555926,0,390558461],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1978075671509,224389870739,0,1237682119],
![8995101789321,256999091725,85411795641,0],
![14188862790,0,0,64390888],
![41806794204451,566833786186,28427200992,0],
![18056788425802,232935974370,25900532856,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1127715442411,95955636331,27963896069,481490806]
  | some i => match i.val with
    | 1 => ![440573087069,115258436239,20180813487,406453582]
    | 3 => ![415824867841,115258436239,20180813487,432268157]
    | 4 => ![415824867841,115258436239,20180813487,432268157]
    | 5 => ![973087134782,91538485858,20150799071,652335959]
    | 7 => ![1171493974839,91538485858,20150799071,652335959]
    | 9 => ![917969303737,91538485858,20150799071,652335959]
    | 10 => ![1065086284841,93642246451,20177423181,652335959]
    | 12 => ![849808360715,93085122034,21522467149,648210777]
    | 13 => ![1231384849980,91538485858,20150799071,652335959]
    | 15 => ![995723827885,92056123420,20150799071,652335959]
    | 16 => ![820924912952,94214628116,20150799071,671282853]
    | 17 => ![1076814913176,93910452978,20150799071,652335959]
    | 18 => ![1044333444094,93167687902,22880661318,592406987]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,115230000848,20174895541,135946600,2862858,100334165,3946129,[67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 55833362, 79506135, 79506135, 114622104, 86762330, 168250965, 168250965, 168250965, 168250965, 86762330, 86762330, 86762330, 86762330, 67388104, 133850054, 130061845, 166528777, 182896826],[5961432, 5961432, 5961432, 5961432, 5961432, 5961432, 5961432, 7242730, 5027107, 5027107, 3422406, 4586921, 2266637, 2266637, 2266637, 2266637, 4586921, 4586921, 4586921, 4586921, 5969679, 2908890, 2992063, 2295311, 2079690]⟩,
⟨66736,115230000848,20174895541,128310011,3035499,94698049,4184339,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002778, 133850054, 130061845, 166454040, 182896826],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 3464368, 4641252, 2266637, 2266637, 2266637, 2266637, 4641252, 4641252, 4641252, 4641252, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨66736,115230000848,20174895541,128310011,3035499,94698049,4184339,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002779, 133850054, 130061845, 166454040, 182896826],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 3464368, 4641252, 2266637, 2266637, 2266637, 2266637, 4641252, 4641252, 4641252, 4641252, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨53888,91515741889,17069163337,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 116031130, 116031130, 131289819, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 72708836, 133850054, 130061845, 167560780, 182896826],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 4900842, 3379230, 3379230, 2965102, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5518623, 2908890, 2992063, 2278129, 2079690]⟩,
⟨49888,91515741889,14870749438,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 96374955, 136118666, 136118666, 140966821, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 75797966, 133850054, 130061845, 168159944, 182896826],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 4113465, 2859081, 2859081, 2752635, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5283568, 2908890, 2992063, 2268153, 2079690]⟩,
⟨53272,91515741889,17879594584,0,0,0,0,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 128601524, 89572457, 168250965, 168250965, 168250965, 168250965, 89572457, 89572457, 89572457, 89572457, 71850668, 133850054, 130061845, 167394331, 182896826],[4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 5176495, 3578215, 3578215, 3027339, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5586924, 2908890, 2992063, 2280900, 2079690]⟩,
⟨58946,93618997701,20171535405,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 135776939, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 74141231, 133850054, 130061845, 167838606, 182896826],[3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 4502971, 3103971, 3103971, 2866583, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5404619, 2908890, 2992063, 2273503, 2079690]⟩,
⟨51784,93062006962,15121299506,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 125277070, 94506413, 177518802, 177518802, 177518802, 177518802, 94506413, 94506413, 94506413, 94506413, 70789423, 135514666, 131679345, 167188493, 183504696],[4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 5556720, 3839585, 3839585, 3120403, 4194016, 2144633, 2144633, 2144633, 2144633, 4194016, 4194016, 4194016, 4194016, 5671389, 2872342, 2956550, 2284327, 2072349]⟩,
⟨46746,91515741889,12801566796,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 100870191, 136118666, 136118666, 143887914, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 76730448, 133850054, 130061845, 168340807, 182896826],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3923474, 2859081, 2859081, 2688500, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5219076, 2908890, 2992063, 2265141, 2079690]⟩,
⟨49416,92033255248,14569376463,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423393, 83182166, 118450550, 118450550, 132393890, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 73061282, 133850054, 130061845, 167629140, 182896826],[3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 4799810, 3311502, 3311502, 2940861, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5490572, 2908890, 2992063, 2276991, 2079690]⟩,
⟨48940,94191242027,14610160894,0,0,0,0,[87740788, 87740788, 87740788, 87740788, 87740788, 87740788, 87740788, 70062265, 99767946, 99767946, 123868323, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 70339718, 133850054, 130061845, 167101269, 182896826],[4535670, 4535670, 4535670, 4535670, 4535670, 4535670, 4535670, 5729263, 3970060, 3970060, 3159839, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5707181, 2908890, 2992063, 2285780, 2079690]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 127117622, 127117622, 136348997, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 74323846, 133850054, 130061845, 167874025, 182896826],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 4458516, 3068879, 3068879, 2854023, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5390085, 2908890, 2992063, 2272913, 2079690]⟩,
⟨50132,93144553019,14523007391,0,0,0,0,[111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 86830657, 123645964, 123645964, 134764751, 99390832, 186693589, 186693589, 186693589, 186693589, 99390832, 99390832, 99390832, 99390832, 73818117, 135837280, 133280605, 167775935, 183990892],[3526811, 3526811, 3526811, 3526811, 3526811, 3526811, 3526811, 4582858, 3166063, 3166063, 2888807, 3985999, 2033841, 2033841, 2033841, 2033841, 3985999, 3985999, 3985999, 3985999, 5430335, 2865259, 2921393, 2274547, 2066478]⟩,
⟨65075,95931832500,27956060135,0,0,0,0,[120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 93089053, 132557855, 132557855, 138831578, 105087507, 220827226, 220827226, 220827226, 202924354, 105087507, 105087507, 105087507, 105087507, 75116345, 139095080, 139237891, 168027738, 184199297],[3253271, 3253271, 3253271, 3253271, 3253271, 3253271, 3253271, 4265591, 2937261, 2937261, 2799516, 3753861, 1690441, 1690441, 1690441, 1837843, 3753861, 3753861, 3753861, 3753861, 5330709, 2793731, 2790595, 2270354, 2063962]⟩]
private theorem success : checkAll pk2_12_4_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_12_4_4_0 lg mn ≤ 113961175844486863 := by decide +kernel
theorem cert : Cert pk2_12_4_4_0 ![5000000000000,1490000000000,0,0] 113961175844486863 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_12_4_4_0 113961175844486863 ≤ 116491029055323913 := by decide +kernel
end pk2_12_4_4_0_v

namespace pk2_12_8_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754334821338,0,0,325131346],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![148149444229,48213762184,5071722837,177215679],
![0,0,0,587260869],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533292080905,521794838404,78896647627,1452373754],
![7449438404693,0,0,0],
![43639684816976,804171574933,2120781643,0],
![0,0,33401728643,0],
![18009515347122,0,24867952010,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2077245344320,133978641359,20816838539,422715013]
  | some i => match i.val with
    | 1 => ![440573279557,116656456417,19865305369,406549862]
    | 3 => ![440573279557,116656456417,19865305369,406549862]
    | 4 => ![440573279557,116656456417,19865305369,406549862]
    | 5 => ![1873930355270,116178204674,20459675194,456983754]
    | 7 => ![1890046912516,116178204674,20459675194,453241896]
    | 9 => ![1726548463967,116178204674,22130094317,497318467]
    | 10 => ![2050676370196,116208541302,20521025815,436137849]
    | 12 => ![1910346164831,118485118459,24066911921,448529134]
    | 13 => ![2457467613208,116178204674,20459675194,439235235]
    | 15 => ![1968427290233,116178204674,20459675194,439235235]
    | 16 => ![2292055353055,120333906946,22936145515,368274868]
    | 17 => ![2124629413407,117280330988,21261054679,398779101]
    | 18 => ![2448589102157,123432901313,26791034578,342200780]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 113994462, 124880455, 165988896, 182393695],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3444225, 3131505, 2304300, 2085766]⟩,
⟨66736,116627685582,19859463127,135946601,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353501, 113994463, 124880455, 165988896, 182393695],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3444225, 3131505, 2304300, 2085766]⟩,
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 113994462, 124880455, 165988896, 182393695],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3444225, 3131505, 2304300, 2085766]⟩,
⟨53888,116149548592,11604538870,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 98623971, 91816082, 136686555, 136686555, 136686555, 136686555, 91816082, 91816082, 91816082, 91816082, 70925659, 120828847, 125616581, 168039459, 183087289],[3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 4018410, 4329874, 2846612, 2846612, 2846612, 2846612, 4329874, 4329874, 4329874, 4329874, 5660546, 3244925, 3110898, 2270159, 2077390]⟩,
⟨49888,116149548592,9533881088,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 99410035, 91816082, 137775991, 137775991, 137775991, 137775991, 91816082, 91816082, 91816082, 91816082, 71176589, 120991062, 125616581, 168088129, 183087289],[3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3985187, 4329874, 2822693, 2822693, 2822693, 2822693, 4329874, 4329874, 4329874, 4329874, 5640574, 3240384, 3110898, 2269349, 2077390]⟩,
⟨53272,116149548592,12686470180,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 91435625, 91816082, 126723965, 126723965, 126723965, 126723965, 91816083, 91816083, 91816083, 91816083, 68630968, 119345441, 127586297, 167594384, 183722477],[3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 4349086, 4329874, 3079899, 3079899, 3079899, 3079899, 4329874, 4329874, 4329874, 4329874, 5856888, 3286451, 3055759, 2277569, 2069720]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619601, 138619600, 138619600, 138619600, 138619600, 138619600, 107244501, 92036715, 148634063, 148634063, 148634063, 148634063, 92036715, 92036715, 92036715, 92036715, 73677538, 122607803, 125688911, 168573210, 183155440],[2804171, 2804171, 2804171, 2804171, 2804170, 2804171, 2804171, 2804171, 2804171, 2804171, 3678876, 4318732, 2593256, 2593256, 2593256, 2593256, 4318732, 4318732, 4318732, 4318732, 5441524, 3195125, 3108874, 2261272, 2076567]⟩,
⟨51784,118455908850,9455379039,0,0,0,0,[129133696, 129133696, 129133696, 129133696, 129133696, 129133696, 129133696, 129133696, 129133696, 129133696, 100400100, 101599234, 139148158, 139148158, 139148158, 139148158, 101599234, 101599234, 101599234, 101599234, 71492642, 121195374, 129869732, 168149430, 184181861],[3012441, 3012441, 3012441, 3012441, 3012441, 3012441, 3012441, 3012441, 3012441, 3012441, 3943342, 3892661, 2792566, 2792566, 2792566, 2792566, 3892661, 3892661, 3892661, 3892661, 5615420, 3234664, 2996281, 2268328, 2064172]⟩,
⟨46746,116149548592,7490758560,0,0,0,0,[138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 127085146, 91816082, 172465344, 172465344, 172465344, 172465344, 91816082, 91816082, 91816082, 91816082, 80011144, 126702170, 125616581, 169801669, 183087289],[2813270, 2813270, 2813270, 2813270, 2813270, 2813270, 2813270, 2813270, 2813270, 2813270, 3069788, 4329874, 2205657, 2205657, 2205657, 2205657, 4329874, 4329874, 4329874, 4329874, 4992181, 3080509, 3110898, 2240818, 2077390]⟩,
⟨49416,116149548592,9374748573,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 103232912, 91816082, 143074255, 143074255, 143074255, 143074255, 91816082, 91816082, 91816083, 91816083, 72396943, 121779960, 125616581, 168324828, 183087289],[2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 3823614, 4329874, 2706365, 2706365, 2706365, 2706365, 4329874, 4329874, 4329874, 4329874, 5543446, 3218300, 3110898, 2265408, 2077390]⟩,
⟨48940,120304253734,9178366776,0,0,0,0,[154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 119017404, 100723194, 164950557, 164950557, 164950557, 164950557, 100723194, 100723194, 100723194, 100723194, 77435728, 125037290, 128536601, 169302144, 185135905],[2488328, 2488328, 2488328, 2488328, 2488328, 2488328, 2488328, 2488328, 2488328, 2488328, 3295634, 3929687, 2321589, 2321589, 2321589, 2321589, 3929687, 3929687, 3929687, 3929687, 5170299, 3127115, 3029156, 2249135, 2052651]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 143618593, 143618592, 110851443, 94698049, 153633055, 153633055, 153633055, 153633055, 94698049, 94698049, 94698049, 94698049, 74828959, 123352141, 126561377, 168796539, 183977497],[2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 3553487, 4184339, 2510023, 2510023, 2510023, 2510023, 4184339, 4184339, 4184339, 4184339, 5350585, 3174288, 3084450, 2257554, 2066640]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 126652104, 114586374, 175531767, 175531767, 175531767, 175531767, 114586374, 114586374, 114586374, 114586374, 79872907, 126612807, 133081370, 169774857, 185527145],[2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 3081910, 3423648, 2168628, 2168628, 2168628, 2168628, 3423648, 3423648, 3423648, 3423648, 5001741, 3083010, 2925767, 2241265, 2047927]⟩,
⟨65075,133945714197,20810717487,0,0,0,0,[140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 108540365, 92992851, 150430048, 150430048, 150430048, 150430048, 92992851, 92992851, 92992851, 92992851, 74091208, 122875221, 126002362, 168653445, 183450780],[2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 3633828, 4270449, 2563353, 2563353, 2563353, 2563353, 4270449, 4270449, 4270449, 4270449, 5408600, 3187639, 3100099, 2259936, 2073001]⟩]
private theorem success : checkAll pk2_12_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_12_8_8_0 lg mn ≤ 118783139010206353 := by decide +kernel
theorem cert : Cert pk2_12_8_8_0 ![5000000000000,1490000000000,0,0] 118783139010206353 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_12_8_8_0 118783139010206353 ≤ 121312992221043403 := by decide +kernel
end pk2_12_8_8_0_v

namespace pk2_13_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754334821339,0,0,325131346],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1270423459332,26877011341,7102403464,0],
![0,65055031752,1859131313,610018222],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838083975963,243398081404,81538081533,1496848888],
![8995101789320,241255402224,0,0],
![41820983067241,0,0,0],
![0,566472786004,30016515207,0],
![18056788425802,233296974553,24311218642,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1935534531272,114539802398,19819699955,449775125]
  | some i => match i.val with
    | 1 => ![440573356397,116725540303,19849714373,406453924]
    | 3 => ![440573356397,116725540303,19849714373,406453924]
    | 4 => ![440573356397,116725540303,19849714373,406453924]
    | 5 => ![1873930340594,114003092920,19819699955,456042760]
    | 7 => ![1890046897839,114003092920,19819699955,451529008]
    | 9 => ![1726548540808,114003092920,21028541598,497318467]
    | 10 => ![2050676355519,116208541302,20521025833,424496079]
    | 12 => ![1986969429306,115285243870,23140251134,429013398]
    | 13 => ![2458232861811,114056074321,19819699955,449775125]
    | 15 => ![1968427275556,115016512015,19819699955,449775125]
    | 16 => ![2275013401692,119996517104,22765611514,371113597]
    | 17 => ![2124629398731,117280330988,21261054697,398779135]
    | 18 => ![2448589087481,123432901313,28577035521,342200780]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116696752892,19843875872,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 133850054, 130061845, 166454040, 182896826],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨66736,116696752892,19843875872,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 133850054, 130061845, 166454040, 182896826],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨66736,116696752892,19843875872,135946601,2862858,100334165,3946129,[80772199, 80772199, 80772199, 80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 80772199, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 133850054, 130061845, 166454040, 182896826],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨53888,113974958739,12086937594,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 153361249, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77574937, 133850054, 130061845, 168504603, 182896826],[3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 2514549, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5160671, 2908890, 2992063, 2262414, 2079690]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 154147314, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77825867, 133850054, 130061845, 168553273, 182896826],[3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 2501461, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5143316, 2908890, 2992063, 2261604, 2079690]⟩,
⟨53272,113974958739,13144901788,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 146172903, 105235633, 202586354, 202586354, 202586354, 202586354, 105235633, 105235633, 105235633, 105235633, 75280246, 133850055, 131487379, 168059528, 184225608],[3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 2638331, 3748711, 1841925, 1841925, 1841925, 1841925, 3748711, 3748711, 3748711, 3748711, 5319374, 2908890, 2960764, 2269825, 2063644]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619600, 138619600, 138619600, 138619600, 161981780, 106025487, 199155982, 199155982, 199155982, 199155982, 106025487, 106025487, 106025487, 106025487, 80326816, 134700974, 130888683, 169038354, 183675890],[2804171, 2804171, 2804171, 2804171, 2804170, 2804170, 2804171, 2804171, 2804171, 2804171, 2371018, 3721253, 1883349, 1883349, 1883349, 1883349, 3721253, 3721253, 3721253, 3721253, 4970348, 2890207, 2973909, 2253527, 2070282]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 158874566, 115445983, 216851237, 216851237, 216851237, 216851237, 115445983, 115445983, 115445983, 115445983, 79334919, 135413963, 133977005, 168845967, 184876504],[2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2422753, 3395611, 1723177, 1723177, 1723177, 1723177, 3395611, 3395611, 3395611, 3395611, 5038949, 2874553, 2906103, 2256731, 2055784]⟩,
⟨46746,114027927428,7948159370,0,0,0,0,[128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 181859745, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 86672336, 133850054, 130061845, 170269124, 182896826],[3038998, 3038998, 3038998, 3038998, 3038998, 3038998, 3038998, 3038998, 3038998, 3038998, 2092213, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 4592272, 2908890, 2992063, 2233035, 2079690]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 133059793, 157970190, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 79046221, 133850054, 130061845, 168789972, 182896826],[2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2437811, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5058916, 2908890, 2992063, 2257663, 2079690]⟩,
⟨48940,119966944847,9248530741,0,0,0,0,[153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 172923486, 114098680, 214320492, 214320492, 214320492, 214320492, 114098680, 114098680, 114098680, 114098680, 83819669, 137424697, 133535319, 169715824, 185596441],[2507508, 2507508, 2507508, 2507508, 2507508, 2507508, 2507508, 2507508, 2507508, 2507508, 2200125, 3440602, 1744014, 1744014, 1744014, 1744014, 3440602, 3440602, 3440602, 3440602, 4761902, 2830406, 2915800, 2242248, 2047090]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 165588722, 108686821, 204154974, 204154974, 204154974, 204154974, 108686821, 108686821, 108686821, 108686821, 81478237, 135598852, 131761148, 169261683, 184497947],[2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2310963, 3628736, 1827711, 1827711, 1827711, 1827711, 3628736, 3628736, 3628736, 3628736, 4901132, 2870494, 2954754, 2249809, 2060355]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 181389383, 134998067, 250671240, 251394156, 250671240, 250671240, 134998067, 134998067, 134998067, 134998067, 86522185, 144475704, 140386769, 170240001, 186030276],[2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2097893, 2883684, 1444722, 1441019, 1444722, 1444722, 2883684, 2883684, 2883684, 2883684, 4601200, 2675595, 2765371, 2233520, 2041851]⟩,
⟨57995,114511539438,19353456226,0,0,0,0,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 156365898, 103503336, 170456466, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 78534092, 133850054, 130061845, 168690640, 182896826],[2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2464522, 3812184, 2229916, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5094335, 2908890, 2992063, 2259317, 2079690]⟩]
private theorem success : checkAll pk2_13_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_0_0_0 lg mn ≤ 120344989279570837 := by decide +kernel
theorem cert : Cert pk2_13_0_0_0 ![5000000000000,1490000000000,0,0] 120344989279570837 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_0_0_0 120344989279570837 ≤ 122791852677360097 := by decide +kernel
end pk2_13_0_0_0_v

namespace pk2_13_12_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487435088939,0,0,378911291],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,68137968],
![0,690890291,0,0],
![0,0,0,0],
![0,0,0,0],
![399624929975,42029658480,0,92908209],
![0,14858308237,5629950296,630581811],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2573464816112,310660416549,0,339476244],
![7449438404693,210963437825,80507030210,1096112846],
![970173666198,572225056321,0,0],
![42669511150780,0,34193310274,0],
![18009515347122,232644102050,25027342043,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1496612714929,117167588986,18863204717,476617772]
  | some i => match i.val with
    | 1 => ![440573101748,121082151245,18866505302,406453803]
    | 3 => ![415824791002,121543741548,18866505302,430989624]
    | 4 => ![415824791002,121543741548,18866505302,430989624]
    | 5 => ![1429690424613,106286510445,18836490714,499165794]
    | 7 => ![1449139900467,106286510445,18836490714,492612270]
    | 9 => ![1330170104127,106286510445,18836490714,539711695]
    | 10 => ![1564668495597,106286510445,18836490714,465849665]
    | 12 => ![1379669390788,107209375287,21750328255,519001378]
    | 13 => ![1850920672395,106286510445,18836490714,465849665]
    | 15 => ![1485833463409,106286510445,18836490714,480249528]
    | 16 => ![1651897581815,108199828991,19886586376,430454461]
    | 17 => ![1604993333796,107028750909,19321935792,441344466]
    | 18 => ![1736811484324,109914493087,24998013864,410739650]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2862858,100334165,3946129,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 64753350, 78418656, 107964386, 107964386, 107964386, 107964386, 78418656, 78418656, 78418656, 78418656, 60738826, 114243557, 123759296, 166063633, 182393695],[5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5764089, 5306492, 5306492, 6218380, 5102318, 3653851, 3653851, 3653851, 3653851, 5102318, 5102318, 5102318, 5102318, 6643332, 3435565, 3162891, 2303056, 2085766]⟩,
⟨66736,121052318498,18860902715,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956849, 76956849, 76956849, 76956849, 60353500, 113994462, 123759296, 165988896, 182393695],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 6342278, 5203418, 3723814, 3723814, 3723814, 3723814, 5203418, 5203418, 5203418, 5203418, 6687748, 3444225, 3162891, 2304300, 2085766]⟩,
⟨66736,121052318498,18860902715,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956849, 105951815, 105951815, 105951815, 105951815, 76956849, 76956849, 76956849, 76956849, 60353500, 113994462, 123759296, 165988896, 182393695],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 6342278, 5203418, 3723814, 3723814, 3723814, 3723814, 5203418, 5203418, 5203418, 5203418, 6687748, 3444225, 3162891, 2304300, 2085766]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 89222161, 87986220, 148761661, 148761661, 148761661, 148761661, 87986220, 87986220, 87986220, 87986220, 68549854, 119293005, 123759296, 167578651, 182393695],[3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3676658, 3372718, 3372718, 4460863, 4523276, 2591131, 2591131, 2591131, 2591131, 4523276, 4523276, 4523276, 4523276, 5864249, 3287919, 3162891, 2277831, 2085766]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 108768140, 117845422, 117845422, 90170781, 87986220, 150343311, 150343311, 150343311, 150343311, 87986220, 87986220, 87986220, 87986220, 68852676, 119488765, 123759296, 167637386, 182393695],[3328442, 3328442, 3328442, 3328442, 3328442, 3328442, 3328442, 3625909, 3328442, 3328442, 4412959, 4523276, 2564797, 2564797, 2564797, 2564797, 4523276, 4523276, 4523276, 4523276, 5836768, 3282438, 3162891, 2276853, 2085766]⟩,
⟨53272,106260227800,14771266645,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 84368205, 87986220, 140668575, 140668575, 140668575, 140668575, 87986220, 87986220, 87986220, 87986220, 67000355, 118291330, 123759296, 167278112, 182393695],[3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3967073, 3646679, 3646679, 4729284, 4523276, 2759184, 2759184, 2759184, 2759184, 4523276, 4523276, 4523276, 4523276, 6004868, 3315959, 3162891, 2282835, 2085766]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 109283336, 127240336, 127240336, 95805530, 87986220, 159738225, 159738225, 159738225, 159738225, 87986220, 87986220, 87986220, 87986220, 70651422, 120651566, 123759296, 167986268, 182393695],[3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3607999, 3065443, 3065443, 4137532, 4523276, 2408373, 2408373, 2408373, 2408373, 4523276, 4523276, 4523276, 4523276, 5682372, 3249887, 3162891, 2271044, 2085766]⟩,
⟨51784,107182871207,11970633882,0,0,0,0,[112196002, 112196002, 112196002, 112196002, 112196002, 112196002, 112196002, 103553878, 112196002, 112196002, 86782452, 94698049, 144693891, 144693891, 144693891, 144693891, 94698049, 94698049, 94698049, 94698049, 67771040, 118789540, 127194955, 167427593, 183584433],[3506745, 3506745, 3506745, 3506745, 3506745, 3506745, 3506745, 3810048, 3506745, 3506745, 4585724, 4184339, 2670804, 2670804, 2670804, 2670804, 4184339, 4184339, 4184339, 4184339, 5934927, 3302012, 3066714, 2280346, 2071387]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240337, 127240337, 127240337, 127240337, 127240337, 127240337, 127240337, 109283336, 127240337, 127240337, 109767061, 87986220, 165271414, 165271414, 165271414, 165271414, 87986220, 87986220, 87986220, 87986220, 75108275, 123532705, 123759296, 168850714, 182393695],[3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3607999, 3065443, 3065443, 3591183, 4523276, 2316246, 2316246, 2316246, 2316246, 4523276, 4523276, 4523276, 4523276, 5331267, 3169234, 3162891, 2256652, 2085766]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 109283336, 120829392, 120829392, 91960464, 87986220, 153327281, 153327281, 153327281, 153327281, 87986220, 87986220, 87986220, 87986220, 69423985, 119858089, 123759296, 167748196, 182393695],[3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3607999, 3244909, 3244909, 4322583, 4523276, 2515114, 2515114, 2515114, 2515114, 4523276, 4523276, 4523276, 4523276, 5784921, 3272100, 3162891, 2275008, 2085766]⟩,
⟨48940,108173087259,11701783050,0,0,0,0,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 100059992, 91762637, 166831765, 166831765, 166831765, 166831765, 91762637, 91762637, 91762637, 91762637, 72009548, 121529528, 124997319, 168249689, 183560188],[2898267, 2898267, 2898267, 2898267, 2898267, 2898267, 2898267, 3156529, 2898267, 2898267, 3957717, 4332573, 2290267, 2290267, 2290267, 2290267, 4332573, 4332573, 4332573, 4332573, 5574279, 3225310, 3128234, 2266659, 2071679]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519585, 130519585, 130519584, 130519585, 130519585, 116942536, 130519585, 130519585, 97772310, 89732007, 163017473, 163017473, 163017473, 163017473, 89732007, 89732007, 89732007, 89732007, 71279265, 121057436, 124331617, 168108044, 182932949],[2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 3353717, 2982013, 2982013, 4054406, 4435116, 2353774, 2353774, 2353774, 2353774, 4435116, 4435116, 4435116, 4435116, 5632402, 3238526, 3146869, 2269017, 2079254]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 104201542, 104301572, 173737043, 173737043, 173737043, 173737043, 104301572, 104301572, 104301572, 104301572, 73331629, 122384190, 131023854, 168506118, 184477074],[2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2985519, 2746656, 2746656, 3784660, 3781182, 2190301, 2190301, 2190301, 2190301, 3781182, 3781182, 3781182, 3781182, 5469055, 3201385, 2970941, 2262389, 2060607]⟩,
⟨57995,117138695508,18857591365,0,0,0,0,[121705977, 121705977, 121705977, 121705977, 121705977, 121705977, 121705977, 112331328, 121705977, 121705977, 92486210, 87986220, 154203866, 154203866, 154203866, 154203866, 87986220, 87986220, 87986220, 87986220, 69591816, 119966583, 123759296, 167780748, 182393695],[3220371, 3220371, 3220371, 3220371, 3220371, 3220371, 3220371, 3502041, 3220371, 3220371, 4296034, 4523276, 2500519, 2500519, 2500519, 2500519, 4523276, 4523276, 4523276, 4523276, 5769691, 3269063, 3162891, 2274466, 2085766]⟩]
private theorem success : checkAll pk2_13_12_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_12_8_0 lg mn ≤ 110787623774991716 := by decide +kernel
theorem cert : Cert pk2_13_12_8_0 ![5000000000000,1490000000000,0,0] 110787623774991716 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_12_8_0 110787623774991716 ≤ 113234487172780976 := by decide +kernel
end pk2_13_12_8_0_v

namespace pk2_13_13_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487435088939,0,0,378911291],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,68137968],
![0,2833396851,0,0],
![0,0,0,0],
![0,0,0,0],
![960845922126,25781092859,1465471670,638255565],
![0,55350251182,5912617916,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2272849498068,259539991241,77717295464,330870480],
![8391580899205,238812323356,0,1060046724],
![0,0,0,159057570],
![42590964193411,570394094751,35618276411,0],
![18056788425802,233909978157,25096897768,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1394656517940,103737251800,18836490885,512730741]
  | some i => match i.val with
    | 1 => ![440573087071,121082151245,18866505302,406453803]
    | 3 => ![415824867843,121958960303,18866505302,430989624]
    | 4 => ![415824867843,121958960303,18866505302,430989624]
    | 5 => ![1429690409936,104146371613,18836490885,499166002]
    | 7 => ![1449139885791,104190400524,18836490885,498229626]
    | 9 => ![1330170089451,103834964826,18836490885,539711695]
    | 10 => ![1564668480921,106286510445,18836490885,462826854]
    | 12 => ![1446596403641,104414422482,20940930731,493469248]
    | 13 => ![1850920657719,103933758200,18836490885,503683106]
    | 15 => ![1485833448733,105036546413,18836490885,480249528]
    | 16 => ![1651897567138,108055570230,19886586547,428946190]
    | 17 => ![1604993319120,107028750909,19321935963,441344296]
    | 18 => ![1736811561166,109914493087,24998013701,406507706]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2862858,100334165,3946129,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 92126086, 84348781, 153603424, 153603424, 153603424, 153603424, 84348781, 84348781, 84348781, 84348781, 64796372, 126100166, 122531294, 166528777, 182896826],[5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5764089, 5306492, 5306492, 4314219, 4730439, 2510517, 2510517, 2510517, 2510517, 4730439, 4730439, 4730439, 4730439, 6213965, 3097361, 3197267, 2295311, 2079690]⟩,
⟨66736,121052318498,18860902715,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 126100166, 122531294, 166454040, 182896826],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 4375174, 4796157, 2544026, 2544026, 2544026, 2544026, 4796157, 4796157, 4796157, 4796157, 6253516, 3097361, 3197267, 2296556, 2079690]⟩,
⟨66736,121052318498,18860902715,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 126100167, 122531294, 166454040, 182896826],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 4375174, 4796157, 2544026, 2544026, 2544026, 2544026, 4796157, 4796157, 4796157, 4796157, 6253516, 3097361, 3197267, 2296556, 2079690]⟩,
⟨53888,104120602478,14272972297,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 116594897, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72607400, 126100166, 122531294, 168043795, 182896826],[3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3676658, 3372718, 3372718, 3363449, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5526696, 3097361, 3197267, 2270087, 2079690]⟩,
⟨49888,104164620824,12130393371,0,0,0,0,[116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 108768140, 117845422, 117845422, 117543516, 94272983, 177080332, 177080332, 177080332, 177080332, 94272983, 94272983, 94272983, 94272983, 72910222, 126100166, 122531294, 168102530, 182896826],[3366396, 3366396, 3366396, 3366396, 3366396, 3366396, 3366396, 3625909, 3328442, 3328442, 3336893, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5502595, 3097361, 3197267, 2269109, 2079690]⟩,
⟨53272,103809270410,15287960098,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 111740941, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 71057901, 126100166, 122531294, 167743256, 182896826],[3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3967073, 3646679, 3646679, 3522565, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5650021, 3097361, 3197267, 2275091, 2079690]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 117439392, 127240336, 127240336, 123178265, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 74708968, 126100166, 122531294, 168451412, 182896826],[3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3339808, 3065443, 3065443, 3179156, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5359433, 3097361, 3197267, 2263300, 2079690]⟩,
⟨51784,104388589030,12594097761,0,0,0,0,[117638579, 117638579, 117638579, 117638579, 117638579, 117638579, 117638579, 108577229, 117638579, 117638579, 117419459, 101842175, 191298138, 191298138, 191298138, 191298138, 101842175, 101842175, 101842175, 101842175, 72870620, 128653850, 125012704, 168094849, 184254841],[3334232, 3334232, 3334232, 3334232, 3334232, 3334232, 3334232, 3632546, 3334232, 3334232, 3340366, 3882393, 1978238, 1978238, 1978238, 1978238, 3882393, 3882393, 3882393, 3882393, 5505747, 3025874, 3127803, 2269237, 2063291]⟩,
⟨46746,103908040080,10129908286,0,0,0,0,[115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 106519812, 127240336, 127240336, 137139796, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 79165821, 126100166, 122531294, 169315858, 182896826],[3403244, 3403244, 3403244, 3403244, 3403244, 3403244, 3403244, 3704069, 3065443, 3065443, 2836661, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5050644, 3097361, 3197267, 2248907, 2079690]⟩,
⟨49416,105010563687,11774075901,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 111522264, 120829392, 120829392, 119333200, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 73481531, 126100166, 122531294, 168213340, 182896826],[3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3530167, 3244909, 3244909, 3286793, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5457124, 3097361, 3197267, 2267264, 2079690]⟩,
⟨48940,108028863112,11731783261,0,0,0,0,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 127432728, 98049399, 184173871, 184173871, 184173871, 184173871, 98049399, 98049399, 98049399, 98049399, 76067094, 127374249, 123769317, 168714833, 184063319],[2898267, 2898267, 2898267, 2898267, 2898267, 2898267, 2898267, 3156529, 2898267, 2898267, 3060058, 4042694, 2064269, 2064269, 2064269, 2064269, 4042694, 4042694, 4042694, 4042694, 5264954, 3061695, 3162610, 2258914, 2065604]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 120466049, 130519585, 130519585, 125145046, 96018769, 180359580, 180359580, 180359580, 180359580, 96018769, 96018769, 96018769, 96018769, 75336811, 126689158, 123103615, 168573188, 183436080],[2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 3255081, 2982013, 2982013, 3124098, 4128519, 2110329, 2110329, 2110329, 2110329, 4128519, 4128519, 4128519, 4128519, 5315461, 3080873, 3181246, 2261272, 2073178]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 131574278, 116432497, 218704285, 218704285, 218704285, 218704285, 116432497, 116432497, 116432497, 116432497, 77389175, 133576313, 129795852, 168971262, 184980205],[2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2985519, 2746656, 2746656, 2958856, 3367995, 1707920, 1707920, 1707920, 1707920, 3367995, 3367995, 3367995, 3367995, 5173518, 2914900, 2997903, 2254645, 2054532]⟩,
⟨51867,103711580830,16957365854,0,0,0,0,[113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 103936882, 113414793, 113414793, 114886177, 94272983, 177080332, 177080332, 177080332, 177080332, 94272983, 94272983, 94272983, 94272983, 72061936, 126100166, 122531294, 167937997, 182896826],[3464376, 3464376, 3464376, 3464376, 3464376, 3464376, 3464376, 3793860, 3464376, 3464376, 3413226, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5570110, 3097361, 3197267, 2271848, 2079690]⟩]
private theorem success : checkAll pk2_13_13_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_13_0_0 lg mn ≤ 111804939482310643 := by decide +kernel
theorem cert : Cert pk2_13_13_0_0 ![5000000000000,1490000000000,0,0] 111804939482310643 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_13_0_0 111804939482310643 ≤ 114179972149258539 := by decide +kernel
end pk2_13_13_0_0_v

namespace pk2_13_13_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![166028648800,0,0,511370068],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,924598944],
![112529034166,15411819789,0,0],
![0,0,0,0],
![0,0,0,0],
![536426603327,38936192360,0,0],
![0,16009681623,4577289135,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2620792060182,297992808712,0,223643604],
![7449438404693,223751809998,77510089579,1069957726],
![43639684816976,0,4370547115,0],
![0,804345614737,60655802777,0],
![18009515347122,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![960515108935,102989229388,17104314037,569480010]
  | some i => match i.val with
    | 1 => ![440573279556,128863432287,17110409519,407732240]
    | 3 => ![440573279556,128863432287,17110409519,407732388]
    | 4 => ![440573279556,128863432287,17110409519,407732388]
    | 5 => ![973087149461,93910452978,17080394930,561149459]
    | 7 => ![1058536366595,93910452978,18097247416,514160764]
    | 9 => ![917969318416,95239754594,17104643415,597924739]
    | 10 => ![1065086338211,99442754131,18893720690,510559060]
    | 12 => ![849808283875,98629913686,20535190665,648210777]
    | 13 => ![1235055876650,93910452978,17080394930,504112775]
    | 15 => ![995723842564,93910452978,17080394930,548701448]
    | 16 => ![966603770083,93921492850,17080394930,565409477]
    | 17 => ![1076814927855,93910452978,17105172986,504113095]
    | 18 => ![1020273185635,94108499583,21103918759,535201941]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2862858,100334165,3946129,[64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 53975814, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353501, 113994462, 122067307, 165988896, 182393695],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500917, 5210047, 5210047, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3444225, 3210256, 2304300, 2085766]⟩,
⟨66736,128831732481,17105228294,135946600,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 113994462, 122067307, 165988896, 182393695],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3444225, 3210256, 2304300, 2085766]⟩,
⟨66736,128831732481,17105228294,135946600,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 113994462, 122067307, 165988896, 182393695],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3444225, 3210256, 2304300, 2085766]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 79112747, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66059558, 117683150, 122067307, 167095636, 182393695],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 4900842, 3397523, 3397523, 5054315, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6090246, 3332984, 3210256, 2285873, 2085766]⟩,
⟨49888,93887139874,14356990481,0,0,0,0,[113136829, 113136829, 113136829, 113136829, 113136829, 113136829, 113136829, 87896692, 122246649, 122246649, 83280409, 81542068, 153166858, 153166858, 153166858, 153166858, 81542068, 81542068, 81542068, 81542068, 67389975, 118543200, 123266138, 167353682, 183523260],[3474039, 3474039, 3474039, 3474039, 3474039, 3474039, 3474039, 4527797, 3205235, 3205235, 4793968, 4897337, 2517785, 2517785, 2517785, 2517785, 4897337, 4897337, 4897337, 4897337, 5969509, 3308908, 3176696, 2281577, 2072125]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 76424453, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65201390, 117128387, 122067307, 166929187, 182393695],[4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 5176495, 3578215, 3578215, 5240239, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6172392, 3348514, 3210256, 2288645, 2085766]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 83599867, 84310644, 158367291, 158367291, 158367291, 158367291, 84310644, 84310644, 84310644, 84310644, 67491953, 118609124, 124173761, 167373462, 183539631],[3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 4502971, 3103971, 3103971, 4774972, 4732707, 2431199, 2431199, 2431199, 2431199, 4732707, 4732707, 4732707, 4732707, 5960255, 3307063, 3151288, 2281248, 2071928]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 73099999, 88526750, 160188558, 160188558, 160188558, 160188558, 88526750, 88526750, 88526750, 88526750, 64140145, 116442344, 126140736, 166723349, 183001565],[4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 5556720, 3839585, 3839585, 5487490, 4495980, 2400875, 2400875, 2400875, 2400875, 4495980, 4495980, 4495980, 4495980, 6281322, 3367719, 3096225, 2292072, 2078425]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 101145736, 115377671, 115377671, 91889896, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 70138328, 120319876, 122067307, 167886749, 182393695],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3911828, 3397523, 3397523, 4326146, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5723209, 3259173, 3210256, 2272701, 2085766]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 80216818, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 66412004, 117910989, 122067307, 167163996, 182393695],[3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 4799810, 3397523, 3397523, 4977956, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6058261, 3326606, 3210256, 2284735, 2085766]⟩,
⟨48940,93898177097,14671121628,0,0,0,0,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 78796525, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65958612, 117617894, 122067307, 167076057, 182393695],[3820312, 3820312, 3820312, 3820312, 3820312, 3820312, 3820312, 4929779, 3398629, 3398629, 5076185, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6099407, 3334811, 3210256, 2286199, 2085766]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 84171926, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67674568, 118727176, 122067307, 167408881, 182393695],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 4458516, 3397523, 3397523, 4740956, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5943682, 3303758, 3210256, 2280658, 2085766]⟩,
⟨50132,94085138959,14317857687,0,0,0,0,[109047213, 109047213, 109047213, 109047213, 109047213, 109047213, 109047213, 85024750, 121074371, 121074371, 81414166, 92355918, 173479360, 173479360, 173479360, 173479360, 92355918, 92355918, 92355918, 92355918, 66794225, 118158077, 126811245, 167238131, 183427625],[3616208, 3616208, 3616208, 3616208, 3616208, 3616208, 3616208, 4690243, 3238052, 3238052, 4904942, 4302613, 2193413, 2193413, 2193413, 2193413, 4302613, 4302613, 4302613, 4302613, 6023574, 3319689, 3077455, 2283501, 2073280]⟩,
⟨51867,102963737900,17099156421,0,0,0,0,[102660274, 102660273, 102660274, 102660274, 102660273, 102660274, 102660274, 80539507, 114687431, 114687431, 78499567, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 65863816, 117556613, 122067307, 167057670, 182393695],[3847816, 3847816, 3847816, 3847816, 3847816, 3847816, 3847816, 4956953, 3420135, 3420135, 5096723, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6108009, 3336527, 3210256, 2286506, 2085766]⟩]
private theorem success : checkAll pk2_13_13_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_13_12_0 lg mn ≤ 103527060684773411 := by decide +kernel
theorem cert : Cert pk2_13_13_12_0 ![5000000000000,1490000000000,0,0] 103527060684773411 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_13_12_0 103527060684773411 ≤ 105902093351721307 := by decide +kernel
end pk2_13_13_12_0_v

namespace pk2_13_13_5_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![166028648800,0,0,511370068],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,192317659],
![112529034166,15411819789,0,0],
![0,0,0,0],
![0,0,0,0],
![1082375150299,80338073724,6325428424,0],
![0,0,0,621564692],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2335449187316,496393960797,80526052408,237804199],
![8391580899205,0,0,1155499265],
![0,0,0,0],
![42590964193411,804304072908,34823778685,0],
![18056788425802,0,25891395493,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1036282450541,93910452978,17080395103,526398269]
  | some i => match i.val with
    | 1 => ![440573356397,128863432287,17110409519,407732240]
    | 3 => ![440573356397,128863432287,17110409519,407732388]
    | 4 => ![440573356397,128863432287,17110409519,407732388]
    | 5 => ![973087134784,93910452978,17080395103,561149459]
    | 7 => ![1048169555981,94253519528,18364788393,519861612]
    | 9 => ![917969303739,95239754594,17104643415,597924739]
    | 10 => ![1065086415053,99442754131,18893720690,510559060]
    | 12 => ![849808360717,97546207873,20535190221,648210777]
    | 13 => ![1235055861973,93910452978,17080395103,504112463]
    | 15 => ![995723827887,93910452978,17080395103,548701448]
    | 16 => ![966603755407,93921492850,17080395103,565409477]
    | 17 => ![1076814913178,93910452978,17105172986,504112463]
    | 18 => ![1018601661389,94173850143,21122306519,536120946]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2862858,100334165,3946129,[64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 53975814, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 126100166, 122531294, 166454040, 182896826],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500917, 5210047, 5210047, 4529357, 4962385, 2435536, 2435536, 2435536, 2435536, 4962385, 4962385, 4962385, 4962385, 6253516, 3097361, 3197267, 2296556, 2079690]⟩,
⟨66736,128831732481,17105228294,135946600,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 126100166, 122531294, 166454040, 182896826],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 4529357, 4962385, 2435536, 2435536, 2435536, 2435536, 4962385, 4962385, 4962385, 4962385, 6253516, 3097361, 3197267, 2296556, 2079690]⟩,
⟨66736,128831732481,17105228294,135946600,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 126100166, 122531294, 166454040, 182896826],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 4529357, 4962385, 2435536, 2435536, 2435536, 2435536, 4962385, 4962385, 4962385, 4962385, 6253516, 3097361, 3197267, 2296556, 2079690]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 105740591, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70117104, 126100166, 122531294, 167560780, 182896826],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 4900842, 3397523, 3397523, 3731157, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5724899, 3097361, 3197267, 2278129, 2079690]⟩,
⟨49888,94230124108,14282683585,0,0,0,0,[112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 87118573, 124055953, 124055953, 109402617, 88792057, 166785079, 166785079, 166785079, 166785079, 88792057, 88792057, 88792057, 88792057, 71286110, 127658887, 124045900, 167787519, 184000480],[3512558, 3512558, 3512558, 3512558, 3512558, 3512558, 3512558, 4567091, 3154586, 3154586, 3603853, 4482582, 2291044, 2291044, 2291044, 2291044, 4482582, 4482582, 4482582, 4482582, 5631858, 3053727, 3154868, 2274354, 2066363]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 103052297, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 69258936, 126100166, 122531294, 167394331, 182896826],[4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 5176495, 3578215, 3578215, 3831247, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5799900, 3097361, 3197267, 2280900, 2079690]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 110227711, 90597406, 170176208, 170176208, 170176208, 170176208, 90597406, 90597406, 90597406, 90597406, 71549499, 128267973, 124637748, 167838606, 184042762],[3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 4502971, 3103971, 3103971, 3575170, 4391415, 2234582, 2234582, 2234582, 2234582, 4391415, 4391415, 4391415, 4391415, 5610894, 3036676, 3138300, 2273503, 2065852]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 99727843, 91308796, 181446440, 181446440, 181446440, 181446440, 91308796, 91308796, 91308796, 91308796, 68197691, 128548048, 126604722, 167188493, 183504696],[4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 5556720, 3839585, 3839585, 3971755, 4355491, 2097204, 2097204, 2097204, 2097204, 4355491, 4355491, 4355491, 4355491, 5896208, 3028836, 3083237, 2284327, 2072349]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 101145736, 115377671, 115377671, 118517741, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 74195874, 126100166, 122531294, 168351893, 182896826],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3911828, 3397523, 3397523, 3309621, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5400270, 3097361, 3197267, 2264957, 2079690]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 106844663, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 70469550, 126100166, 122531294, 167629140, 182896826],[3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 4799810, 3397523, 3397523, 3692776, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5696847, 3097361, 3197267, 2276991, 2079690]⟩,
⟨48940,93898177097,14671121628,0,0,0,0,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 105424369, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70016158, 126100166, 122531294, 167541201, 182896826],[3820312, 3820312, 3820312, 3820312, 3820312, 3820312, 3820312, 4929779, 3398629, 3398629, 3742150, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5732933, 3097361, 3197267, 2278455, 2079690]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 110799770, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 71732114, 126100166, 122531294, 167874025, 182896826],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 4458516, 3397523, 3397523, 3555283, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5596360, 3097361, 3197267, 2272913, 2079690]⟩,
⟨50132,94150473839,14303607600,0,0,0,0,[108868586, 108868586, 108868586, 108868586, 108868586, 108868586, 108868586, 84899308, 120895743, 120895743, 107960495, 98708807, 185412488, 185412488, 185412488, 185412488, 98708807, 98708807, 98708807, 98708807, 70825750, 127296910, 127296910, 167698228, 183926578],[3622417, 3622417, 3622417, 3622417, 3622417, 3622417, 3622417, 4697703, 3243052, 3243052, 3653986, 4014825, 2049312, 2049312, 2049312, 2049312, 4014825, 4014825, 4014825, 4014825, 5668498, 3063860, 3063860, 2275840, 2067255]⟩,
⟨45067,93887139874,13881537132,0,0,0,0,[110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 86226384, 115377671, 115377671, 108822855, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 71101036, 126100166, 122531294, 167751622, 182896826],[3556724, 3556724, 3556724, 3556724, 3556724, 3556724, 3556724, 4618790, 3397523, 3397523, 3624007, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5646588, 3097361, 3197267, 2274951, 2079690]⟩]
private theorem success : checkAll pk2_13_13_5_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_13_5_0 lg mn ≤ 105204511002035401 := by decide +kernel
theorem cert : Cert pk2_13_13_5_0 ![5000000000000,1490000000000,0,0] 105204511002035401 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_13_5_0 105204511002035401 ≤ 107550942659966827 := by decide +kernel
end pk2_13_13_5_0_v

namespace pk2_13_13_9_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487435088939,0,0,378911291],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,68137968],
![0,690890291,0,0],
![0,0,0,0],
![0,0,0,0],
![399624929976,56887966716,0,723490019],
![0,0,5629950297,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2573464816112,310660416549,80507030210,339476244],
![7449438404693,210963437825,0,1096112846],
![970173666198,804869158369,0,0],
![42669511150780,0,34193310274,0],
![18009515347122,0,25027342043,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1281519757765,106286510445,18836490713,560066727]
  | some i => match i.val with
    | 1 => ![440573101747,121082151245,18866505302,406453803]
    | 3 => ![415824791001,121082151245,18866505302,430989624]
    | 4 => ![415824791001,121082151245,18866505302,430989624]
    | 5 => ![1429690424612,106286510445,18836490713,499165794]
    | 7 => ![1449139900466,106286510445,18836490713,492612270]
    | 9 => ![1330170104126,106286510445,18836490713,539711695]
    | 10 => ![1564668495596,106286510445,18836490713,465849665]
    | 12 => ![1379669390787,107209375287,21750328254,519001378]
    | 13 => ![1850920672394,106286510445,18836490713,465849665]
    | 15 => ![1485833463408,106286510445,18836490713,480249528]
    | 16 => ![1651897581814,108199828991,19886586375,430454461]
    | 17 => ![1604993333795,107028750909,19321935791,441344466]
    | 18 => ![1736811484323,109914493087,24998013863,410739650]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2862858,100334165,3946129,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 64753350, 78418656, 107964386, 107964386, 107964386, 107964386, 78418656, 78418656, 78418656, 78418656, 60738826, 114243557, 123759296, 166063633, 182393695],[5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5764089, 5306492, 5306492, 6218380, 5102318, 3653851, 3653851, 3653851, 3653851, 5102318, 5102318, 5102318, 5102318, 6643332, 3435565, 3162891, 2303056, 2085766]⟩,
⟨66736,121052318498,18860902715,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956849, 105951815, 105951815, 105951815, 105951815, 76956849, 76956849, 76956849, 76956849, 60353500, 113994462, 123759296, 165988896, 182393695],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 6342278, 5203418, 3723814, 3723814, 3723814, 3723814, 5203418, 5203418, 5203418, 5203418, 6687748, 3444225, 3162891, 2304300, 2085766]⟩,
⟨66736,121052318498,18860902715,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 113994462, 123759296, 165988896, 182393695],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 6342278, 5203418, 3723814, 3723814, 3723814, 3723814, 5203418, 5203418, 5203418, 5203418, 6687748, 3444225, 3162891, 2304300, 2085766]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 89222161, 87986220, 148761661, 148761661, 148761661, 148761661, 87986220, 87986220, 87986220, 87986220, 68549854, 119293005, 123759296, 167578651, 182393695],[3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3676658, 3372718, 3372718, 4460863, 4523276, 2591131, 2591131, 2591131, 2591131, 4523276, 4523276, 4523276, 4523276, 5864249, 3287919, 3162891, 2277831, 2085766]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 108768140, 117845422, 117845422, 90170781, 87986220, 150343311, 150343311, 150343311, 150343311, 87986220, 87986220, 87986220, 87986220, 68852676, 119488765, 123759296, 167637386, 182393695],[3328442, 3328442, 3328442, 3328442, 3328442, 3328442, 3328442, 3625909, 3328442, 3328442, 4412959, 4523276, 2564797, 2564797, 2564797, 2564797, 4523276, 4523276, 4523276, 4523276, 5836768, 3282438, 3162891, 2276853, 2085766]⟩,
⟨53272,106260227800,14771266645,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 84368205, 87986220, 140668575, 140668575, 140668575, 140668575, 87986220, 87986220, 87986220, 87986220, 67000355, 118291330, 123759296, 167278112, 182393695],[3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3967073, 3646679, 3646679, 4729284, 4523276, 2759184, 2759184, 2759184, 2759184, 4523276, 4523276, 4523276, 4523276, 6004868, 3315959, 3162891, 2282835, 2085766]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 109283336, 127240336, 127240336, 95805530, 87986220, 159738225, 159738225, 159738225, 159738225, 87986220, 87986220, 87986220, 87986220, 70651422, 120651566, 123759296, 167986268, 182393695],[3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3607999, 3065443, 3065443, 4137532, 4523276, 2408373, 2408373, 2408373, 2408373, 4523276, 4523276, 4523276, 4523276, 5682372, 3249887, 3162891, 2271044, 2085766]⟩,
⟨51784,107182871207,11970633882,0,0,0,0,[112196002, 112196002, 112196002, 112196002, 112196002, 112196002, 112196002, 103553878, 112196002, 112196002, 86782452, 94698049, 144693891, 144693891, 144693891, 144693891, 94698049, 94698049, 94698049, 94698049, 67771040, 118789540, 127194955, 167427593, 183584433],[3506745, 3506745, 3506745, 3506745, 3506745, 3506745, 3506745, 3810048, 3506745, 3506745, 4585724, 4184339, 2670804, 2670804, 2670804, 2670804, 4184339, 4184339, 4184339, 4184339, 5934927, 3302012, 3066714, 2280346, 2071387]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 109283336, 127240336, 127240336, 109767061, 87986220, 165271414, 165271414, 165271414, 165271414, 87986220, 87986220, 87986220, 87986220, 75108275, 123532705, 123759296, 168850714, 182393695],[3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3607999, 3065443, 3065443, 3591183, 4523276, 2316246, 2316246, 2316246, 2316246, 4523276, 4523276, 4523276, 4523276, 5331267, 3169234, 3162891, 2256652, 2085766]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 109283336, 120829392, 120829392, 91960464, 87986220, 153327281, 153327281, 153327281, 153327281, 87986220, 87986220, 87986220, 87986220, 69423985, 119858089, 123759296, 167748196, 182393695],[3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3607999, 3244909, 3244909, 4322583, 4523276, 2515114, 2515114, 2515114, 2515114, 4523276, 4523276, 4523276, 4523276, 5784921, 3272100, 3162891, 2275008, 2085766]⟩,
⟨48940,108173087259,11701783050,0,0,0,0,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 100059992, 91762637, 166831765, 166831765, 166831765, 166831765, 91762637, 91762637, 91762637, 91762637, 72009548, 121529528, 124997319, 168249689, 183560188],[2898267, 2898267, 2898267, 2898267, 2898267, 2898267, 2898267, 3156529, 2898267, 2898267, 3957717, 4332573, 2290267, 2290267, 2290267, 2290267, 4332573, 4332573, 4332573, 4332573, 5574279, 3225310, 3128234, 2266659, 2071679]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519584, 116942536, 130519585, 130519585, 97772310, 89732007, 163017473, 163017473, 163017473, 163017473, 89732007, 89732007, 89732007, 89732007, 71279265, 121057436, 124331617, 168108044, 182932949],[2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 3353717, 2982013, 2982013, 4054406, 4435116, 2353774, 2353774, 2353774, 2353774, 4435116, 4435116, 4435116, 4435116, 5632402, 3238526, 3146869, 2269017, 2079254]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 104201542, 104301572, 173737043, 173737043, 173737043, 173737043, 104301572, 104301572, 104301572, 104301572, 73331629, 122384190, 131023854, 168506118, 184477074],[2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2985519, 2746656, 2746656, 3784660, 3781182, 2190301, 2190301, 2190301, 2190301, 3781182, 3781182, 3781182, 3781182, 5469055, 3201385, 2970941, 2262389, 2060607]⟩,
⟨45067,106260227800,11520359996,0,0,0,0,[104214393, 104214393, 104214393, 104214393, 104214393, 104214393, 104214393, 96187069, 104214393, 104214393, 81995356, 87986220, 136712282, 136712282, 136712282, 136712282, 87986220, 87986220, 87986220, 87986220, 66242885, 117801663, 123759296, 167131194, 182393695],[3784213, 3784213, 3784213, 3784213, 3784213, 3784213, 3784213, 4121406, 3784213, 3784213, 4870382, 4523276, 2846047, 2846047, 2846047, 2846047, 4523276, 4523276, 4523276, 4523276, 6073609, 3329667, 3162891, 2285281, 2085766]⟩]
private theorem success : checkAll pk2_13_13_9_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_13_9_0 lg mn ≤ 108788919390710314 := by decide +kernel
theorem cert : Cert pk2_13_13_9_0 ![5000000000000,1490000000000,0,0] 108788919390710314 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_13_9_0 108788919390710314 ≤ 111135351048641740 := by decide +kernel
end pk2_13_13_9_0_v

namespace pk2_13_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754334821339,0,0,325131346],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1270423459332,92584615449,8945943780,610560090],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838083975963,242814592934,0,1496649252],
![8995101789320,241838890694,81538081534,0],
![41820983067241,0,0,0],
![0,565889297535,30016468808,0],
![18056788425802,233880463022,24311265040,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1812878490525,113350520563,19835290951,473140862]
  | some i => match i.val with
    | 1 => ![440573356397,116656456417,19865305369,406453924]
    | 3 => ![440573356397,116656456417,19865305369,406453924]
    | 4 => ![440573356397,116656456417,19865305369,406453924]
    | 5 => ![1873930340594,113866803464,19835290951,456042760]
    | 7 => ![1890046897839,114003092920,19835290951,451529008]
    | 9 => ![1726548540808,113350520563,21744505267,497318467]
    | 10 => ![2050676355519,116208541302,20521025988,424496163]
    | 12 => ![1986969429306,115285243870,23140251301,429013398]
    | 13 => ![2458213986862,114072436104,19835290951,449233257]
    | 15 => ![1968427275556,115016512015,19835290951,449233257]
    | 16 => ![2275428650567,120004736550,22769766182,371044465]
    | 17 => ![2124629398731,117280330988,21261053952,398779577]
    | 18 => ![2448589087481,123432901313,28577035688,342200780]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 133850054, 130061845, 166454040, 182896826],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 133850054, 130061845, 166454040, 182896826],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨66736,116627685582,19859463127,135946601,2862858,100334165,3946129,[80772199, 80772199, 80772199, 80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 80772199, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 133850054, 130061845, 166454040, 182896826],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨53888,113838701985,12117164022,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672093, 153361249, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77574937, 133850055, 130061845, 168504603, 182896826],[3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 2514549, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5160671, 2908890, 2992063, 2262414, 2079690]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 154147314, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77825867, 133850055, 130061845, 168553273, 182896826],[3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 2501461, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5143316, 2908890, 2992063, 2261604, 2079690]⟩,
⟨53272,113322542962,13282439455,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 146172903, 105235633, 202586354, 202586354, 202586354, 202586354, 105235633, 105235633, 105235633, 105235633, 75280246, 133850054, 132313092, 168059528, 184225608],[3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 2638331, 3748711, 1841925, 1841925, 1841925, 1841925, 3748711, 3748711, 3748711, 3748711, 5319374, 2908890, 2942635, 2269825, 2063644]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619601, 138619601, 138619601, 138619600, 161981780, 105969418, 199050663, 199050663, 199050663, 199050663, 105969418, 105969418, 105969418, 105969418, 80326816, 134682058, 130870301, 169038354, 183658571],[2804171, 2804171, 2804171, 2804171, 2804170, 2804170, 2804170, 2804170, 2804170, 2804171, 2371018, 3723202, 1884621, 1884621, 1884621, 1884621, 3723202, 3723202, 3723202, 3723202, 4970348, 2890623, 2974313, 2253527, 2070491]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 158874566, 115389913, 216745918, 216745918, 216745918, 216745918, 115389913, 115389913, 115389913, 115389913, 79334919, 136209941, 133958624, 168845967, 184876504],[2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2422753, 3397180, 1724044, 1724044, 1724044, 1724044, 3397180, 3397180, 3397180, 3397180, 5038949, 2857077, 2906506, 2256731, 2055784]⟩,
⟨46746,114044285285,7944632776,0,0,0,0,[128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 181858836, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 86672045, 133850055, 130061845, 170269067, 182896826],[3035337, 3035337, 3035337, 3035337, 3035337, 3035337, 3035337, 3035337, 3035337, 3035337, 2092224, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 4592289, 2908890, 2992063, 2233036, 2079690]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 157970190, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 79046221, 133850055, 130061845, 168789972, 182896826],[2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2437811, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5058916, 2908890, 2992063, 2257663, 2079690]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 172943736, 114057551, 214243237, 214243237, 214243237, 214243237, 114057551, 114057551, 114057551, 114057551, 83826133, 137410821, 133521836, 169717078, 185597479],[2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2199881, 3442031, 1744650, 1744650, 1744650, 1744650, 3442031, 3442031, 3442031, 3442031, 4761518, 2830710, 2916096, 2242227, 2047078]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 165588722, 108630752, 204049655, 170456466, 204049655, 202924354, 108630752, 108630752, 108630752, 108630752, 81478237, 135579935, 131742767, 169261683, 184480627],[2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2310963, 3630685, 1828578, 2229916, 1828578, 1837843, 3630685, 3630685, 3630685, 3630685, 4901132, 2870909, 2955157, 2249809, 2060564]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 181389383, 134941997, 251394156, 251394156, 251394156, 251394156, 134941997, 134941997, 134941997, 134941997, 86522185, 144456787, 140368388, 170240001, 186030276],[2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2097893, 2884915, 1441019, 1441019, 1441019, 1441019, 2884915, 2884915, 2884915, 2884915, 4601200, 2676010, 2765774, 2233520, 2041851]⟩,
⟨51867,113322542962,15135133252,0,0,0,0,[122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 150383529, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 76624378, 133850054, 130061845, 168320234, 182896826],[3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 2564127, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5226412, 2908890, 2992063, 2265484, 2079690]⟩]
private theorem success : checkAll pk2_13_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_1_0_0 lg mn ≤ 119439877354734441 := by decide +kernel
theorem cert : Cert pk2_13_1_0_0 ![5000000000000,1490000000000,0,0] 119439877354734441 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_1_0_0 119439877354734441 ≤ 121814910021682337 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![166028648799,0,0,511370068],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112529034166,18312363418,0,192317659],
![0,0,0,0],
![0,0,0,0],
![1606208902162,98548082792,3630284141,488213660],
![0,0,3585369347,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1978075671509,222907487039,0,311401187],
![8995101789321,258481475426,85411795641,864750711],
![41820983067241,0,0,125921109],
![0,566833786186,54327733847,0],
![18056788425802,232935974370,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1038089537355,116166553342,19052146062,525408408]
  | some i => match i.val with
    | 1 => ![440573356396,126153992518,17721881555,407732388]
    | 3 => ![440573356396,126153992518,17721881555,407732388]
    | 4 => ![440573356396,126153992518,17721881555,407732388]
    | 5 => ![973087134782,92339210966,17691867138,561149459]
    | 7 => ![1063373203979,93603069660,18962146705,526790980]
    | 9 => ![917969303737,92339210966,17716115449,597924739]
    | 10 => ![1065086415051,95671334748,19728368401,510562302]
    | 12 => ![849808360715,94645664244,21177105511,648210777]
    | 13 => ![1234325037195,92339210966,17691867138,554680760]
    | 15 => ![995723827885,92339210966,17691867138,554680760]
    | 16 => ![937591634386,92339210966,17691867138,584805831]
    | 17 => ![1076814913176,93910452978,17691867138,554680760]
    | 18 => ![1044333444094,93167687902,21245760801,521974303]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126122942821,17716553611,135946600,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002779, 133850055, 130061845, 166454040, 182896826],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 3464368, 4641252, 2266637, 2266637, 2266637, 2266637, 4641252, 4641252, 4641252, 4641252, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨66736,126122942821,17716553611,135946601,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002779, 133850054, 130061845, 166454040, 182896826],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 3464368, 4641252, 2266637, 2266637, 2266637, 2266637, 4641252, 4641252, 4641252, 4641252, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨66736,126122942821,17716553611,135946600,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002779, 133850054, 130061845, 166454040, 182896826],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 3464368, 4641252, 2266637, 2266637, 2266637, 2266637, 4641252, 4641252, 4641252, 4641252, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨53888,92316274869,16891577625,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 116031130, 116031130, 131289819, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 72708836, 133850054, 130061845, 167560780, 182896826],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 4900842, 3379230, 3379230, 2965102, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5518623, 2908890, 2992063, 2278129, 2079690]⟩,
⟨49888,93579830310,14423568526,0,0,0,0,[113653766, 113653766, 113653766, 113653766, 113653766, 113653766, 113653766, 88259712, 125680923, 125680923, 135693378, 94141793, 176833908, 176833908, 176833908, 176833908, 94141793, 94141793, 94141793, 94141793, 74114557, 135391651, 131559812, 167833432, 184038480],[3456068, 3456068, 3456068, 3456068, 3456068, 3456068, 3456068, 4509465, 3109097, 3109097, 2868418, 4212429, 2152904, 2152904, 2152904, 2152904, 4212429, 4212429, 4212429, 4212429, 5406742, 2875043, 2959174, 2273589, 2065904]⟩,
⟨53272,92316274869,17710831899,0,0,0,0,[98112947, 98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 128601524, 89572457, 168250965, 168250965, 168250965, 168250965, 89572457, 89572457, 89572457, 89572457, 71850668, 133850054, 130061845, 167394331, 182896826],[4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 5176495, 3578215, 3578215, 3027339, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5586924, 2908890, 2992063, 2280900, 2079690]⟩,
⟨58946,95647599134,19722588372,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 135776939, 96800496, 181827958, 181827958, 181827958, 181827958, 96800496, 96800496, 96800496, 96800496, 74141231, 136288641, 132431415, 167838606, 184042762],[3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 4502971, 3103971, 3103971, 2866583, 4095479, 2092597, 2092597, 2092597, 2092597, 4095479, 4095479, 4095479, 4095479, 5404619, 2855349, 2940037, 2273503, 2065852]⟩,
⟨51784,94622174731,14773192841,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 125277070, 94827526, 191796257, 191796257, 191796257, 191796257, 94827526, 94827526, 94827526, 94827526, 70789423, 136297936, 134171165, 167188493, 183504696],[4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 5556720, 3839585, 3839585, 3120403, 4178867, 1972223, 1972223, 1972223, 1972223, 4178867, 4178867, 4178867, 4178867, 5671389, 2855145, 2901840, 2284327, 2072349]⟩,
⟨46746,92316274869,12628979700,0,0,0,0,[107746534, 107746534, 107746534, 107746534, 107746534, 107746534, 107746534, 101090861, 119508248, 119508248, 144031309, 89572457, 168250965, 168250965, 168250965, 168250965, 89572457, 89572457, 89572457, 89572457, 76776223, 133850054, 130061845, 168349686, 182896826],[3661424, 3661424, 3661424, 3661424, 3661424, 3661424, 3661424, 3914147, 3281893, 3281893, 2685352, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5215911, 2908890, 2992063, 2264994, 2079690]⟩,
⟨49416,92316274869,14508414291,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 118450550, 118450550, 132393890, 89572457, 168250965, 168250965, 168250965, 168250965, 89572457, 89572457, 89572457, 89572457, 73061282, 133850054, 130061845, 167629140, 182896826],[3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 4799810, 3311502, 3311502, 2940861, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5490572, 2908890, 2992063, 2276991, 2079690]⟩,
⟨48940,92316274869,15000174719,0,0,0,0,[100210199, 100210199, 100210199, 100210199, 100210199, 100210199, 100210199, 78818937, 112237357, 112237357, 129558579, 89572457, 168250965, 168250965, 168250965, 168250965, 89572457, 89572457, 89572457, 89572457, 72156183, 133850054, 130061845, 167453588, 182896826],[3951368, 3951368, 3951368, 3951368, 3951368, 3951368, 3951368, 5074635, 3505308, 3505308, 3003113, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5562609, 2908890, 2992063, 2279914, 2079690]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 119508248, 119508248, 136348997, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 74323846, 133850054, 130061845, 167874025, 182896826],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 4458516, 3281893, 3281893, 2854023, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5390085, 2908890, 2992063, 2272913, 2079690]⟩,
⟨50132,93144553019,14523007391,0,0,0,0,[111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 86830657, 123645964, 123645964, 134764751, 102009153, 192260030, 192260030, 192260030, 192260030, 102009153, 102009153, 102009153, 102009153, 73818117, 134860592, 134252107, 167775935, 183990892],[3526811, 3526811, 3526811, 3526811, 3526811, 3526811, 3526811, 4582858, 3166063, 3166063, 2888807, 3875336, 1966623, 1966623, 1966623, 1966623, 3875336, 3875336, 3875336, 3875336, 5430335, 2886703, 2900062, 2274547, 2066478]⟩,
⟨57995,116137900055,19046487375,0,0,0,0,[110951457, 110951457, 110951457, 110951457, 110951457, 110951457, 110951457, 86362010, 122978615, 122978615, 134460215, 94368302, 177259378, 177259378, 177259378, 177259378, 94368302, 94368302, 94368302, 94368302, 73720902, 135468070, 131634068, 167757079, 183975286],[3550010, 3550010, 3550010, 3550010, 3550010, 3550010, 3550010, 4610725, 3184745, 3184745, 2895493, 4200991, 2147766, 2147766, 2147766, 2147766, 4200991, 4200991, 4200991, 4200991, 5438073, 2873365, 2957544, 2274860, 2066667]⟩]
private theorem success : checkAll pk2_13_4_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_4_4_0 lg mn ≤ 110282771383813721 := by decide +kernel
theorem cert : Cert pk2_13_4_4_0 ![5000000000000,1490000000000,0,0] 110282771383813721 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_4_4_0 110282771383813721 ≤ 112729634781602981 := by decide +kernel
end pk2_13_4_4_0_v

namespace pk2_13_5_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487435088939,0,0,378911291],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,68137968],
![0,2833396851,0,0],
![0,0,0,0],
![0,0,0,0],
![1497799101448,26668476677,3275587393,0],
![0,73279307940,5604199291,574801328],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1902356554800,484070186372,0,343595040],
![8995101789320,0,82603038697,958405766],
![41820983067241,0,0,140344923],
![0,565859782400,54327733847,0],
![18056788425802,233909978157,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1394656517941,103737251800,18836490886,512730741]
  | some i => match i.val with
    | 1 => ![440573087072,121082151245,18866505302,406453803]
    | 3 => ![415824867844,121082151245,18866505302,430989624]
    | 4 => ![415824867844,121082151245,18866505302,430989624]
    | 5 => ![1429690409937,104146371613,18836490886,499165210]
    | 7 => ![1449139885792,104190400524,18836490886,498229626]
    | 9 => ![1330170089452,103834964826,18836490886,539711695]
    | 10 => ![1564668480922,106286510445,18836490886,461853867]
    | 12 => ![1446596403642,104414422482,20940930267,493469248]
    | 13 => ![1850920657720,103933758200,18836490886,503683106]
    | 15 => ![1485833448734,105036546413,18836490886,480249528]
    | 16 => ![1651897567139,108055570230,19886586548,428949435]
    | 17 => ![1604993319121,107028750909,19321935964,441344081]
    | 18 => ![1736811561167,109914493087,24998013237,406507706]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2862858,100334165,3946129,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 118315194, 89557786, 187224499, 187224499, 187224499, 187224499, 89557786, 89557786, 89557786, 89557786, 67388104, 133850054, 130061845, 166528777, 182896826],[5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5764089, 5306492, 5306492, 3315291, 4443914, 2027430, 2027430, 2027430, 2027430, 4443914, 4443914, 4443914, 4443914, 5969679, 2908890, 2992063, 2295311, 2079690]⟩,
⟨66736,121052318498,18860902715,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 117108122, 88644102, 187224499, 187224499, 187224499, 187224499, 88644102, 88644102, 88644102, 88644102, 67002779, 133850054, 130061845, 166454040, 182896826],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 3349081, 4490054, 2027430, 2027430, 2027430, 2027430, 4490054, 4490054, 4490054, 4490054, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨66736,121052318498,18860902715,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 117108122, 88644102, 187224499, 187224499, 187224499, 187224499, 88644102, 88644102, 88644102, 88644102, 67002779, 133850054, 130061845, 166454040, 182896826],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 3349081, 4490054, 2027430, 2027430, 2027430, 2027430, 4490054, 4490054, 4490054, 4490054, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨53888,104120602478,14272972297,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 142784005, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 75199132, 133850054, 130061845, 168043795, 182896826],[3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3676658, 3372718, 3372718, 2712738, 3974053, 2027430, 2027430, 2027430, 2027430, 3974053, 3974053, 3974053, 3974053, 5324983, 2908890, 2992063, 2270087, 2079690]⟩,
⟨49888,104164620824,12130393371,0,0,0,0,[116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 108768140, 117845422, 117845422, 143732625, 99673475, 187224499, 187224499, 187224499, 187224499, 99673475, 99673475, 99673475, 99673475, 75501954, 133850054, 130061845, 168102530, 182896826],[3366396, 3366396, 3366396, 3366396, 3366396, 3366396, 3366396, 3625909, 3328442, 3328442, 2691910, 3974053, 2027430, 2027430, 2027430, 2027430, 3974053, 3974053, 3974053, 3974053, 5304040, 2908890, 2992063, 2269109, 2079690]⟩,
⟨53272,103809270410,15287960098,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 137930049, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 73649633, 133850054, 130061845, 167743256, 182896826],[3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3967073, 3646679, 3646679, 2819310, 3974053, 2027430, 2027430, 2027430, 2027430, 3974053, 3974053, 3974053, 3974053, 5443745, 2908890, 2992063, 2275091, 2079690]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 117439392, 127240336, 127240336, 149367373, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673475, 99673474, 99673474, 77300700, 133850054, 130061845, 168451412, 182896826],[3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3339808, 3065443, 3065443, 2581046, 3974053, 2027430, 2027430, 2027430, 2027430, 3974053, 3974053, 3974053, 3974053, 5179637, 2908890, 2992063, 2263300, 2079690]⟩,
⟨51784,104388589030,12594097761,0,0,0,0,[117638579, 117638579, 117638579, 117638579, 117638579, 117638579, 117638579, 108577229, 117638579, 117638579, 143608567, 107242667, 201442306, 201442306, 201442306, 201442306, 107242667, 107242667, 107242667, 107242667, 75462352, 134676036, 132543255, 168094849, 184254841],[3334232, 3334232, 3334232, 3334232, 3334232, 3334232, 3334232, 3632546, 3334232, 3334232, 2694634, 3678940, 1855740, 1855740, 1855740, 1855740, 3678940, 3678940, 3678940, 3678940, 5306779, 2890755, 2937582, 2269237, 2063291]⟩,
⟨46746,103908040080,10129908286,0,0,0,0,[115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 106519812, 127240336, 127240336, 149367373, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 81757553, 133850054, 130061845, 169315858, 182896826],[3403244, 3403244, 3403244, 3403244, 3403244, 3403244, 3403244, 3704069, 3065443, 3065443, 2581046, 3974053, 2027430, 2027430, 2027430, 2027430, 3974053, 3974053, 3974053, 3974053, 4884523, 2908890, 2992063, 2248907, 2079690]⟩,
⟨49416,105010563687,11774075901,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 111522264, 120829392, 120829392, 145522308, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 76073263, 133850054, 130061845, 168213340, 182896826],[3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3530167, 3244909, 3244909, 2652616, 3974053, 2027430, 2027430, 2027430, 2027430, 3974053, 3974053, 3974053, 3974053, 5264528, 2908890, 2992063, 2267264, 2079690]⟩,
⟨48940,108028863112,11731783261,0,0,0,0,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 153621836, 103449891, 194318038, 194318038, 194318038, 194318038, 103449891, 103449891, 103449891, 103449891, 78658826, 135124137, 131299869, 168714833, 184063319],[2898267, 2898267, 2898267, 2898267, 2898267, 2898267, 2898267, 3156529, 2898267, 2898267, 2510210, 3814443, 1941771, 1941771, 1941771, 1941771, 3814443, 3814443, 3814443, 3814443, 5085708, 2880916, 2964881, 2258914, 2065604]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519584, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 120466049, 130519585, 130519585, 151334154, 101419261, 190503747, 190503747, 190503747, 190503747, 101419261, 101419261, 101419261, 101419261, 77928543, 134439046, 130634167, 168573188, 183436080],[2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 3255081, 2982013, 2982013, 2548299, 3900267, 1987831, 1987831, 1987831, 1987831, 3900267, 3900267, 3900267, 3900267, 5136215, 2895958, 2979497, 2261272, 2073178]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 157763386, 119417795, 228848452, 228848452, 228848452, 228848452, 119417795, 119417795, 119417795, 119417795, 79980907, 141326201, 137326403, 168971262, 184980205],[2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2985519, 2746656, 2746656, 2441254, 3284425, 1624399, 1624399, 1624399, 1624399, 3284425, 3284425, 3284425, 3284425, 4994272, 2744745, 2832564, 2254645, 2054532]⟩,
⟨51867,103711580830,16957365854,0,0,0,0,[113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 103936882, 113414793, 113414793, 141075285, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 74653668, 133850054, 130061845, 167937997, 182896826],[3464376, 3464376, 3464376, 3464376, 3464376, 3464376, 3464376, 3793860, 3464376, 3464376, 2750254, 3974053, 2027430, 2027430, 2027430, 2027430, 3974053, 3974053, 3974053, 3974053, 5363834, 2908890, 2992063, 2271848, 2079690]⟩]
private theorem success : checkAll pk2_13_5_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_5_0_0 lg mn ≤ 113607209232868678 := by decide +kernel
theorem cert : Cert pk2_13_5_0_0 ![5000000000000,1490000000000,0,0] 113607209232868678 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_5_0_0 113607209232868678 ≤ 115982241899816574 := by decide +kernel
end pk2_13_5_0_0_v

namespace pk2_13_5_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![166028648800,0,0,511370068],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112529034166,15411819789,0,731099167],
![0,0,0,0],
![0,0,0,0],
![1606208902162,23377778049,4247034932,0],
![0,76499606361,3580090589,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1978075671509,481388962463,0,263242504],
![8995101789320,0,85411795641,898485580],
![0,0,0,140344923],
![41820983067241,566453897226,28436338355,0],
![18056788425802,233315863332,25891395493,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![960515094258,102989229388,17104314037,569480010]
  | some i => match i.val with
    | 1 => ![440573356396,128863432287,17110409519,407732240]
    | 3 => ![440573356396,128863432287,17110409519,407732388]
    | 4 => ![440573356396,128863432287,17110409519,407732388]
    | 5 => ![973087134783,93910452978,17080395103,561149459]
    | 7 => ![1048169555980,95188350493,18364788057,519861612]
    | 9 => ![917969303738,95239754594,17104643415,597924739]
    | 10 => ![1065086415052,99442754131,18893720690,510559060]
    | 12 => ![849808360716,97546207873,20535190605,648210777]
    | 13 => ![1235055861972,93910452978,17080395103,504112911]
    | 15 => ![995723827886,93910452978,17080395103,548701448]
    | 16 => ![966603755406,93921492850,17080395103,565409477]
    | 17 => ![1076814913177,93910452978,17105172986,504112911]
    | 18 => ![1025338077740,93910452978,20343246185,532416653]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2862858,100334165,3946129,[64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 53975814, 76861004, 76861004, 113415033, 85848647, 168250965, 168250965, 168250965, 168250965, 85848647, 85848647, 85848647, 85848647, 67002779, 133850054, 130061845, 166454040, 182896826],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500917, 5210047, 5210047, 3464368, 4641252, 2266637, 2266637, 2266637, 2266637, 4641252, 4641252, 4641252, 4641252, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨66736,128831732481,17105228294,135946600,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002779, 133850054, 130061845, 166454040, 182896826],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 3464368, 4641252, 2266637, 2266637, 2266637, 2266637, 4641252, 4641252, 4641252, 4641252, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨66736,128831732481,17105228294,135946600,2862858,100334165,3946129,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975814, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002779, 133850054, 130061845, 166454040, 182896826],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500917, 5210047, 5210047, 3464368, 4641252, 2266637, 2266637, 2266637, 2266637, 4641252, 4641252, 4641252, 4641252, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 131289819, 89572457, 168250965, 168250965, 168250965, 168250965, 89572457, 89572457, 89572457, 89572457, 72708836, 133850054, 130061845, 167560780, 182896826],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 4900842, 3397523, 3397523, 2965102, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5518623, 2908890, 2992063, 2278129, 2079690]⟩,
⟨49888,95164730767,14080202793,0,0,0,0,[112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 87118573, 124055953, 124055953, 134951844, 94192549, 176929247, 176929247, 176929247, 176929247, 94192549, 94192549, 94192549, 94192549, 73877842, 135408775, 131576451, 167787519, 184000480],[3512558, 3512558, 3512558, 3512558, 3512558, 3512558, 3512558, 4567091, 3154586, 3154586, 2884699, 4209866, 2151753, 2151753, 2151753, 2151753, 4209866, 4209866, 4209866, 4209866, 5425582, 2874667, 2958809, 2274354, 2066363]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 128601524, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 71850668, 133850054, 130061845, 167394331, 182896826],[4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 5176495, 3578215, 3578215, 3027339, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5586924, 2908890, 2992063, 2280900, 2079690]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 135776939, 95997898, 180320376, 180320376, 180320376, 180320376, 95997898, 95997898, 95997898, 95997898, 74141231, 136017861, 132168299, 167838606, 184042762],[3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 4502971, 3103971, 3103971, 2866583, 4129401, 2110802, 2110802, 2110802, 2110802, 4129401, 4129401, 4129401, 4129401, 5404619, 2861294, 2945814, 2273503, 2065852]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 125277070, 94827526, 191590608, 191590608, 191590608, 191590608, 94827526, 94827526, 94827526, 94827526, 70789423, 136297936, 134135274, 167188493, 183504696],[4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 5556720, 3839585, 3839585, 3120403, 4178867, 1974706, 1974706, 1974706, 1974706, 4178867, 4178867, 4178867, 4178867, 5671389, 2855145, 2902628, 2284327, 2072349]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 101145736, 115377671, 115377671, 144066968, 89572457, 168250965, 168250965, 168250965, 168250965, 89572457, 89572457, 89572457, 89572457, 76787606, 133850054, 130061845, 168351893, 182896826],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3911828, 3397523, 3397523, 2684569, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5215123, 2908890, 2992063, 2264957, 2079690]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 132393890, 89572457, 168250965, 168250965, 168250965, 168250965, 89572457, 89572457, 89572457, 89572457, 73061282, 133850054, 130061845, 167629140, 182896826],[3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 4799810, 3397523, 3397523, 2940861, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5490572, 2908890, 2992063, 2276991, 2079690]⟩,
⟨48940,93898177097,14671121628,0,0,0,0,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 130973597, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 72607890, 133850054, 130061845, 167541201, 182896826],[3820312, 3820312, 3820312, 3820312, 3820312, 3820312, 3820312, 4929779, 3398629, 3398629, 2972045, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5526657, 2908890, 2992063, 2278455, 2079690]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 136348997, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 74323846, 133850054, 130061845, 167874025, 182896826],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 4458516, 3397523, 3397523, 2854023, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5390085, 2908890, 2992063, 2272913, 2079690]⟩,
⟨50132,93887139874,14361042953,0,0,0,0,[109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 85404904, 121615707, 121615707, 133838269, 101307860, 190294493, 190294493, 190294493, 190294493, 101307860, 101307860, 101307860, 101307860, 73522362, 133850054, 133850054, 167718571, 183943415],[3597389, 3597389, 3597389, 3597389, 3597389, 3597389, 3597389, 4667638, 3222898, 3222898, 2909149, 3904976, 1990358, 1990358, 1990358, 1990358, 3904976, 3904976, 3904976, 3904976, 5453875, 2908890, 2908890, 2275502, 2067052]⟩,
⟨51867,102963737900,17099156421,0,0,0,0,[102660274, 102660273, 102660274, 102660274, 102660274, 102660274, 102660274, 80539507, 114687431, 114687431, 130676639, 89572457, 168250965, 168250965, 168250965, 168250965, 89572457, 89572457, 89572457, 89572457, 72513094, 133850054, 130061845, 167522814, 182896826],[3847816, 3847816, 3847816, 3847816, 3847816, 3847816, 3847816, 4956953, 3420135, 3420135, 2978565, 4443173, 2266637, 2266637, 2266637, 2266637, 4443173, 4443173, 4443173, 4443173, 5534202, 2908890, 2992063, 2278761, 2079690]⟩]
private theorem success : checkAll pk2_13_5_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_5_4_0 lg mn ≤ 107850307559915973 := by decide +kernel
theorem cert : Cert pk2_13_5_4_0 ![5000000000000,1490000000000,0,0] 107850307559915973 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_5_4_0 107850307559915973 ≤ 110225340226863869 := by decide +kernel
end pk2_13_5_4_0_v

namespace pk2_13_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754334821339,0,0,325131346],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![722334130087,73260032848,1918224910,26761518],
![0,0,5526021775,637463993],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2219713069153,274670394111,0,373090468],
![8391580899205,223584077930,76652338300,1235300482],
![42590964193411,0,0,0],
![0,571612891722,36403909138,0],
![18056788425802,232691181187,24311265040,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1935534531272,114539802398,19835290951,459022105]
  | some i => match i.val with
    | 1 => ![440573356397,117533265477,19865305369,406453924]
    | 3 => ![440573356397,117533265477,19865305369,406453924]
    | 4 => ![440573356397,117533265477,19865305369,406453924]
    | 5 => ![1873930340594,114539802398,19835290951,459022105]
    | 7 => ![1890046897839,114539802398,19835290951,459022105]
    | 9 => ![1726548540808,114539802398,21744505731,497319115]
    | 10 => ![2050676355519,116208541302,20521025988,430046163]
    | 12 => ![1961768980168,116337649659,23445020620,434548890]
    | 13 => ![2458213986862,114539802398,19835290951,459022105]
    | 15 => ![1968427275556,115016512015,19835290951,459022105]
    | 16 => ![2275428650567,120004736550,22769765798,371044465]
    | 17 => ![2124629398731,117280330988,21261053952,398778930]
    | 18 => ![2448589087481,123432901313,28577035304,342200828]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 126100166, 122531294, 166454040, 182896826],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3097361, 3197267, 2296556, 2079690]⟩,
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 126100166, 122531294, 166454040, 182896826],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3097361, 3197267, 2296556, 2079690]⟩,
⟨66736,116627685582,19859463127,135946601,2862858,100334165,3946129,[80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 126100166, 122531294, 166454040, 182896826],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3097361, 3197267, 2296556, 2079690]⟩,
⟨53888,114511539438,11967905564,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126628991, 98102844, 175499734, 175499734, 175499734, 175499734, 98102844, 98102844, 98102844, 98102844, 74983205, 126100166, 122531294, 168504603, 182896826],[3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3082557, 4040436, 2169015, 2169015, 2169015, 2169015, 4040436, 4040436, 4040436, 4040436, 5339917, 3097361, 3197267, 2262414, 2079690]⟩,
⟨49888,114511539438,9888752721,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127415056, 98102844, 176589170, 176589170, 176589170, 176589170, 98102844, 98102844, 98102844, 98102844, 75234135, 126100166, 122531294, 168553273, 182896826],[3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3060552, 4040436, 2155859, 2155859, 2155859, 2155859, 4040436, 4040436, 4040436, 4040436, 5322563, 3097361, 3197267, 2261604, 2079690]⟩,
⟨53272,114511539438,13031783651,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 119440646, 98102844, 165537144, 165537144, 165537144, 165537144, 98102845, 98102845, 98102845, 98102845, 72688514, 126100166, 124782541, 168059528, 184225608],[3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3283786, 4040436, 2311822, 2311822, 2311822, 2311822, 4040436, 4040436, 4040436, 4040436, 5520240, 3097361, 3134246, 2269825, 2063644]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619601, 138619601, 138619601, 138619600, 135249522, 100568926, 187447242, 187447242, 187447242, 187447242, 100568926, 100568926, 100568926, 100568926, 77735084, 126932170, 123339750, 169038354, 183658571],[2804171, 2804171, 2804171, 2804171, 2804170, 2804170, 2804170, 2804170, 2804170, 2804171, 2878163, 3936207, 2024740, 2024740, 2024740, 2024740, 3936207, 3936207, 3936207, 3936207, 5149595, 3074070, 3174635, 2253527, 2070491]⟩,
⟨51784,116308955319,9934410107,0,0,0,0,[132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 130913186, 111085450, 181437355, 181437355, 181437355, 181437355, 111085450, 111085450, 111085450, 111085450, 76350822, 130480220, 126787384, 168769864, 184813518],[2936123, 2936123, 2936123, 2936123, 2936123, 2936123, 2936123, 2936123, 2936123, 2936123, 2973371, 3545352, 2097314, 2097314, 2097314, 2097314, 3545352, 3545352, 3545352, 3545352, 5245332, 2982877, 3078123, 2257998, 2056545]⟩,
⟨46746,114511539438,7843897342,0,0,0,0,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 146945236, 98102844, 184274262, 184274262, 184274262, 184274262, 98102844, 98102844, 98102844, 98102844, 84080313, 126100166, 122531294, 170269067, 182896826],[2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2621374, 4040436, 2063056, 2063056, 2063056, 2063056, 4040436, 4040436, 4040436, 4040436, 4746403, 3097361, 3197267, 2233036, 2079690]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059793, 133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 133059792, 131237933, 98102844, 181887434, 181887434, 181887434, 181887434, 98102844, 98102844, 98102844, 98102844, 76454489, 126100166, 122531294, 168789972, 182896826],[2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2966241, 4040436, 2091879, 2091879, 2091879, 2091879, 4040436, 4040436, 4040436, 4040436, 5238162, 3097361, 3197267, 2257663, 2079690]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 146211478, 108657059, 202639816, 202639816, 202639816, 202639816, 108657059, 108657059, 108657059, 108657059, 81234401, 129660933, 125991284, 169717078, 185597479],[2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2637485, 3629771, 1841279, 1841279, 1841279, 1841279, 3629771, 3629771, 3629771, 3629771, 4915632, 3000865, 3100409, 2242227, 2047078]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 138856464, 103230260, 192446234, 192446234, 192446234, 192446234, 103230260, 103230260, 103230260, 103230260, 78886505, 127830047, 124212215, 169261683, 184480627],[2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2798970, 3823726, 1964374, 1964374, 1964374, 1964374, 3823726, 3823726, 3823726, 3823726, 5069962, 3048935, 3150212, 2249809, 2060564]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 154657125, 129541505, 214344946, 214344946, 214344946, 214344946, 129541505, 129541505, 129541505, 129541505, 83930453, 136706899, 132837836, 170240001, 186030276],[2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2492973, 3003488, 1743813, 1743813, 1743813, 1743813, 3003488, 3003488, 3003488, 3003488, 4755314, 2846165, 2931114, 2233520, 2041851]⟩,
⟨57995,114511539438,19353456226,0,0,0,0,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 129633641, 98102844, 179663987, 179663987, 179663987, 179663987, 98102844, 98102844, 98102844, 98102844, 75942360, 126100166, 122531294, 168690640, 182896826],[2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 3001465, 4040436, 2118729, 2118729, 2118729, 2118729, 4040436, 4040436, 4040436, 4040436, 5273581, 3097361, 3197267, 2259317, 2079690]⟩]
private theorem success : checkAll pk2_13_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_8_0_0 lg mn ≤ 118558497369924480 := by decide +kernel
theorem cert : Cert pk2_13_8_0_0 ![5000000000000,1490000000000,0,0] 118558497369924480 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_8_0_0 118558497369924480 ≤ 121005360767713740 := by decide +kernel
end pk2_13_8_0_0_v

namespace pk2_13_8_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754334821339,0,0,325131346],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![148149444228,49852164459,5696107394,177215679],
![0,0,0,560877489],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533292080905,322812803925,80393044710,1478757134],
![7449438404694,198983688278,0,0],
![43639684816976,804169921135,0,0],
![0,0,34027971338,0],
![18009515347122,0,24241709316,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1935534545948,114539802398,19835290779,465618615]
  | some i => match i.val with
    | 1 => ![440573279556,116656456417,19865305369,406549862]
    | 3 => ![440573279556,116656456417,19865305369,406549862]
    | 4 => ![440573279556,116656456417,19865305369,406549862]
    | 5 => ![1873930355270,114539802398,19835290779,465618615]
    | 7 => ![1890046912516,114539802398,19835290779,465618615]
    | 9 => ![1726548463967,114539802398,21744505240,497318467]
    | 10 => ![2050676370196,116208541302,20521025816,430998196]
    | 12 => ![1986969750079,115285243870,23140251274,430739649]
    | 13 => ![2458214001539,114539802398,19835290779,465618615]
    | 15 => ![1968427290233,115016512015,19835290779,465618615]
    | 16 => ![2275428665244,120004736550,22769766155,371044465]
    | 17 => ![2124629413407,117280330988,21261054680,398779101]
    | 18 => ![2448589102157,123432901313,27081527322,342200780]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353501, 113994463, 124880455, 165988896, 182393695],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3444225, 3131505, 2304300, 2085766]⟩,
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 113994462, 124880455, 165988896, 182393695],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3444225, 3131505, 2304300, 2085766]⟩,
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 113994463, 124880455, 165988896, 182393695],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3444225, 3131505, 2304300, 2085766]⟩,
⟨53888,114511539438,11967905564,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 98623971, 91816082, 136686555, 136686555, 136686555, 136686555, 91816082, 91816082, 91816082, 91816082, 70925659, 120828847, 124880455, 168039459, 182393695],[3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 4018410, 4329874, 2846612, 2846612, 2846612, 2846612, 4329874, 4329874, 4329874, 4329874, 5660546, 3244925, 3131505, 2270159, 2085766]⟩,
⟨49888,114511539438,9888752721,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 99410035, 91816082, 137775991, 137775991, 137775991, 137775991, 91816082, 91816082, 91816082, 91816082, 71176589, 120991062, 124880455, 168088129, 182393695],[3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3985187, 4329874, 2822693, 2822693, 2822693, 2822693, 4329874, 4329874, 4329874, 4329874, 5640574, 3240384, 3131505, 2269349, 2085766]⟩,
⟨53272,114511539438,13031783651,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 91435625, 91816082, 126723965, 126723965, 126723965, 126723965, 91816083, 91816083, 91816083, 91816083, 68630968, 119345441, 127131702, 167594384, 183722477],[3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 4349086, 4329874, 3079899, 3079899, 3079899, 3079899, 4329874, 4329874, 4329874, 4329874, 5856888, 3286451, 3068485, 2277569, 2069720]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619601, 138619601, 138619601, 138619601, 107244501, 94282164, 148634063, 148634063, 148634063, 148634063, 94282164, 94282164, 94282164, 94282164, 73677538, 122607803, 125688911, 168573210, 183155440],[2804171, 2804171, 2804171, 2804171, 2804170, 2804170, 2804170, 2804170, 2804170, 2804170, 3678876, 4205341, 2593256, 2593256, 2593256, 2593256, 4205341, 4205341, 4205341, 4205341, 5441524, 3195125, 3108874, 2261272, 2076567]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 104137287, 95959259, 144327661, 144327661, 144327661, 144327661, 95959259, 95959259, 95959259, 95959259, 72685641, 121966590, 128777234, 168380823, 184373374],[2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 3786893, 4131034, 2678845, 2678845, 2678845, 2678845, 4131034, 4131034, 4131034, 4131034, 5520469, 3213075, 3022420, 2264475, 2061860]⟩,
⟨46746,114511539438,7843897342,0,0,0,0,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 127121557, 91816082, 172465344, 172465344, 172465344, 172465344, 91816082, 91816082, 91816082, 91816082, 80022767, 126709684, 124880455, 169803923, 182393695],[2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 3068769, 4329874, 2205657, 2205657, 2205657, 2205657, 4329874, 4329874, 4329874, 4329874, 4991377, 3080298, 3131505, 2240781, 2085766]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059793, 133059792, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 133059793, 133059793, 103232912, 91816082, 143074255, 143074255, 143074255, 143074255, 91816082, 91816082, 91816082, 91816082, 72396943, 121779960, 124880455, 168324828, 182393695],[2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 3823614, 4329874, 2706365, 2706365, 2706365, 2706365, 4329874, 4329874, 4329874, 4329874, 5543446, 3218300, 3131505, 2265408, 2085766]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 118206457, 102370297, 163826637, 163826637, 163826637, 163826637, 102370297, 102370297, 102370297, 102370297, 77176855, 124869941, 128340446, 169251934, 185094348],[2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 3318335, 3860072, 2340302, 2340302, 2340302, 2340302, 3860072, 3860072, 3860072, 3860072, 5188202, 3131800, 3034647, 2249971, 2053153]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 143618593, 143618593, 143618593, 110851443, 96943498, 153633055, 153633055, 153633055, 153633055, 96943498, 96943498, 96943498, 96943498, 74828959, 123352141, 126561377, 168796539, 183977497],[2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 3553487, 4089435, 2510023, 2510023, 2510023, 2510023, 4089435, 4089435, 4089435, 4089435, 5350585, 3174288, 3084450, 2257554, 2066640]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 126652104, 117876509, 175531767, 175531767, 175531767, 175531767, 117876509, 117876509, 117876509, 117876509, 79872907, 126612807, 133423850, 169774857, 185527145],[2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 3081910, 3327571, 2168628, 2168628, 2168628, 2168628, 3327571, 3327571, 3327571, 3327571, 5001741, 3083010, 2918248, 2241265, 2047927]⟩,
⟨57995,114511539438,19353456226,0,0,0,0,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 101628620, 91816082, 140850808, 140850808, 140850808, 140850808, 91816082, 91816082, 91816082, 91816082, 71884814, 121448895, 124880455, 168225496, 182393695],[2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 3891419, 4329874, 2755182, 2755182, 2755182, 2755182, 4329874, 4329874, 4329874, 4329874, 5584207, 3227567, 3131505, 2267061, 2085766]⟩]
private theorem success : checkAll pk2_13_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_8_8_0 lg mn ≤ 115705088209563670 := by decide +kernel
theorem cert : Cert pk2_13_8_8_0 ![5000000000000,1490000000000,0,0] 115705088209563670 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_8_8_0 115705088209563670 ≤ 118151951607352930 := by decide +kernel
end pk2_13_8_8_0_v

namespace pk2_13_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754334821338,0,0,325131346],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![722334130087,74449314684,7444246683,664225510],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2219713069152,498254472040,0,373090468],
![8391580899205,0,76652338300,1076242913],
![42590964193411,0,0,159057570],
![0,804304072908,36403909138,0],
![18056788425802,0,24311265040,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1812878490526,113350520563,19835290952,473140862]
  | some i => match i.val with
    | 1 => ![440573356399,116656456417,19865305369,406453924]
    | 3 => ![440573356399,116656456417,19865305369,406453924]
    | 4 => ![440573356399,116656456417,19865305369,406453924]
    | 5 => ![1873930340595,113866803464,19835290952,459022105]
    | 7 => ![1890046897840,114003092920,19835290952,459022105]
    | 9 => ![1726548540809,113350520563,21744505732,497319115]
    | 10 => ![2050676355520,116208541302,20521025989,430046163]
    | 12 => ![1986969429307,115285243870,23140251766,429013398]
    | 13 => ![2458213986863,113776861566,19835290952,459022105]
    | 15 => ![1968427275557,115016512015,19835290952,459022105]
    | 16 => ![2275428650568,120004736550,22769765799,371044465]
    | 17 => ![2124629398732,117280330988,21261053953,398779384]
    | 18 => ![2448589087482,123432901313,28577035305,342200780]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 126100166, 122531294, 166454040, 182896826],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3097361, 3197267, 2296556, 2079690]⟩,
⟨66736,116627685582,19859463127,135946601,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 126100166, 122531294, 166454040, 182896826],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3097361, 3197267, 2296556, 2079690]⟩,
⟨66736,116627685582,19859463127,135946601,2862858,100334165,3946129,[80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 126100166, 122531294, 166454040, 182896826],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3097361, 3197267, 2296556, 2079690]⟩,
⟨53888,113838701985,12117164022,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672093, 126672093, 126672093, 126672093, 126672093, 126628991, 98102844, 175499734, 175499734, 175499734, 175499734, 98102844, 98102844, 98102844, 98102844, 74983205, 126100166, 122531294, 168504603, 182896826],[3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3082557, 4040436, 2169015, 2169015, 2169015, 2169015, 4040436, 4040436, 4040436, 4040436, 5339917, 3097361, 3197267, 2262414, 2079690]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127415056, 98102844, 176589170, 176589170, 176589170, 176589170, 98102844, 98102844, 98102844, 98102844, 75234135, 126100166, 122531294, 168553273, 182896826],[3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3060552, 4040436, 2155859, 2155859, 2155859, 2155859, 4040436, 4040436, 4040436, 4040436, 5322563, 3097361, 3197267, 2261604, 2079690]⟩,
⟨53272,113322542962,13282439455,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 119440646, 98102845, 165537144, 165537144, 165537144, 165537144, 98102845, 98102845, 98102845, 98102845, 72688514, 126100167, 124782541, 168059528, 184225608],[3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3283786, 4040436, 2311822, 2311822, 2311822, 2311822, 4040436, 4040436, 4040436, 4040436, 5520240, 3097361, 3134246, 2269825, 2063644]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619600, 138619601, 138619600, 138619600, 138619601, 138619600, 135249522, 100568926, 187447242, 187447242, 187447242, 187447242, 100568926, 100568926, 100568926, 100568926, 77735084, 126932170, 123339750, 169038354, 183658571],[2804171, 2804171, 2804171, 2804171, 2804171, 2804170, 2804171, 2804171, 2804170, 2804171, 2878163, 3936207, 2024740, 2024740, 2024740, 2024740, 3936207, 3936207, 3936207, 3936207, 5149595, 3074070, 3174635, 2253527, 2070491]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 132142308, 109989421, 183140840, 183140840, 183140840, 183140840, 109989421, 109989421, 109989421, 109989421, 76743187, 130110444, 126428073, 168845967, 184876504],[2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2946385, 3583453, 2076743, 2076743, 2076743, 2076743, 3583453, 3583453, 3583453, 3583453, 5218195, 2990996, 3088182, 2256731, 2055784]⟩,
⟨46746,113748781668,8008340471,0,0,0,0,[125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 155126578, 98102844, 184274262, 184274262, 184274262, 184274262, 98102844, 98102844, 98102844, 98102844, 84080313, 126100166, 122531294, 170269067, 182896826],[3101477, 3101477, 3101477, 3101477, 3101477, 3101477, 3101477, 3101477, 3101477, 3101477, 2485156, 4040436, 2063056, 2063056, 2063056, 2063056, 4040436, 4040436, 4040436, 4040436, 4746403, 3097361, 3197267, 2233036, 2079690]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059792, 133059792, 133059792, 131237933, 98102844, 170456466, 181887434, 181887434, 181887434, 98102844, 98102844, 98102844, 98102844, 76454489, 126100166, 122531294, 168789972, 182896826],[2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2966241, 4040436, 2229916, 2091879, 2091879, 2091879, 4040436, 4040436, 4040436, 4040436, 5238162, 3097361, 3197267, 2257663, 2079690]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 146211478, 108657059, 202639816, 202639816, 202639816, 202639816, 108657059, 108657059, 108657059, 108657059, 81234401, 129660933, 125991284, 169717078, 185597479],[2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2637485, 3629771, 1841279, 1841279, 1841279, 1841279, 3629771, 3629771, 3629771, 3629771, 4915632, 3000865, 3100409, 2242227, 2047078]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618593, 143618593, 143618593, 143618592, 143618593, 143618592, 143618593, 143618593, 143618592, 138856464, 103230260, 192446234, 192446234, 192446234, 192446234, 103230260, 103230260, 103230260, 103230260, 78886505, 127830047, 124212215, 169261683, 184480627],[2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2798970, 3823726, 1964374, 1964374, 1964374, 1964374, 3823726, 3823726, 3823726, 3823726, 5069962, 3048935, 3150212, 2249809, 2060564]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 154657125, 129541505, 214344946, 214344946, 214344946, 214344946, 129541505, 129541505, 129541505, 129541505, 83930453, 136706899, 132837836, 170240001, 186030276],[2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2492973, 3003488, 1743813, 1743813, 1743813, 1743813, 3003488, 3003488, 3003488, 3003488, 4755314, 2846165, 2931114, 2233520, 2041851]⟩,
⟨51867,113322542962,15135133252,0,0,0,0,[122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 123651271, 98102844, 171372803, 171372803, 171372803, 171372803, 98102844, 98102844, 98102844, 98102844, 74032646, 126100166, 122531294, 168320234, 182896826],[3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3165915, 4040436, 2218851, 2218851, 2218851, 2218851, 4040436, 4040436, 4040436, 4040436, 5413261, 3097361, 3197267, 2265484, 2079690]⟩]
private theorem success : checkAll pk2_13_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_9_0_0 lg mn ≤ 117537932969942011 := by decide +kernel
theorem cert : Cert pk2_13_9_0_0 ![5000000000000,1490000000000,0,0] 117537932969942011 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_9_0_0 117537932969942011 ≤ 119912965636889907 := by decide +kernel
end pk2_13_9_0_0_v

namespace pk2_13_9_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754334821339,0,0,325131346],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![148149444229,44529156684,5696107394,738093167],
![0,6512289612,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533292080905,321623522090,80393044710,1478757134],
![7449438404693,199945812691,0,0],
![1081565193792,804397078556,0,0],
![42558119623186,0,34027971338,0],
![18009515347122,0,24241709316,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1812878505201,113350520563,19835290779,473140862]
  | some i => match i.val with
    | 1 => ![440573279555,116668983848,19865305369,406453924]
    | 3 => ![440573279555,116668983848,19865305369,406453924]
    | 4 => ![440573279555,116668983848,19865305369,406453924]
    | 5 => ![1873930355269,113866803464,19835290779,465618615]
    | 7 => ![1890046912515,114003092920,19835290779,465618615]
    | 9 => ![1726548463966,113350520563,21744505240,497318467]
    | 10 => ![2050676370195,116208541302,20521025816,430998196]
    | 12 => ![1962559499100,116304630677,23205380582,436406833]
    | 13 => ![2458214001538,113577677984,19835290779,465618615]
    | 15 => ![1968427290232,115016512015,19835290779,465618615]
    | 16 => ![2275428665243,120004736550,22769766155,371044465]
    | 17 => ![2124629413406,117280330988,21261054680,398779101]
    | 18 => ![2448589102156,123432901313,28577035661,342200780]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 113994462, 124880455, 165988896, 182393695],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3444225, 3131505, 2304300, 2085766]⟩,
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 113994462, 124880455, 165988896, 182393695],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3444225, 3131505, 2304300, 2085766]⟩,
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 113994462, 124880455, 165988896, 182393695],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3444225, 3131505, 2304300, 2085766]⟩,
⟨53888,113838701985,12117164022,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672093, 126672093, 126672093, 126672093, 126672093, 98623971, 91816082, 136686555, 136686555, 136686555, 136686555, 91816082, 91816082, 91816082, 91816082, 70925659, 120828847, 124880455, 168039459, 182393695],[3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 4018410, 4329874, 2846612, 2846612, 2846612, 2846612, 4329874, 4329874, 4329874, 4329874, 5660546, 3244925, 3131505, 2270159, 2085766]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761529, 127761529, 127761529, 127761529, 127761529, 127761528, 99410035, 91816082, 137775991, 137775991, 137775991, 137775991, 91816082, 91816082, 91816082, 91816082, 71176589, 120991062, 124880455, 168088129, 182393695],[3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3985187, 4329874, 2822693, 2822693, 2822693, 2822693, 4329874, 4329874, 4329874, 4329874, 5640574, 3240384, 3131505, 2269349, 2085766]⟩,
⟨53272,113322542962,13282439455,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 91435625, 91816083, 126723965, 126723965, 126723965, 126723965, 91816083, 91816083, 91816083, 91816083, 68630968, 119345441, 127131702, 167594384, 183722477],[3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 4349086, 4329874, 3079899, 3079899, 3079899, 3079899, 4329874, 4329874, 4329874, 4329874, 5856888, 3286451, 3068485, 2277569, 2069720]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619601, 138619600, 138619600, 138619600, 138619600, 138619601, 107244501, 94282164, 148634063, 148634063, 148634063, 148634063, 94282164, 94282164, 94282164, 94282164, 73677538, 122607803, 125688911, 168573210, 183155440],[2804171, 2804171, 2804171, 2804171, 2804170, 2804171, 2804171, 2804171, 2804171, 2804170, 3678876, 4205341, 2593256, 2593256, 2593256, 2593256, 4205341, 4205341, 4205341, 4205341, 5441524, 3195125, 3108874, 2261272, 2076567]⟩,
⟨51784,116275944260,9941775577,0,0,0,0,[132663160, 132663160, 132663160, 132663160, 132663160, 132663160, 132663160, 132663160, 132663160, 132663160, 102946729, 103936882, 142677623, 142677623, 142677623, 142677623, 103936882, 103936882, 103936882, 103936882, 72305586, 121720903, 128854019, 168307108, 184312363],[2934949, 2934949, 2934949, 2934949, 2934949, 2934949, 2934949, 2934949, 2934949, 2934949, 3835709, 3793860, 2715073, 2715073, 2715073, 2715073, 3793860, 3793860, 3793860, 3793860, 5550718, 3219953, 3020271, 2265703, 2062596]⟩,
⟨46746,113549645878,8051272203,0,0,0,0,[124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 127121557, 91816082, 172465344, 172465344, 172465344, 172465344, 91816082, 91816082, 91816082, 91816082, 80022767, 126709684, 124880455, 169803923, 182393695],[3146048, 3146048, 3146048, 3146048, 3146048, 3146048, 3146048, 3146048, 3146048, 3146048, 3068769, 4329874, 2205657, 2205657, 2205657, 2205657, 4329874, 4329874, 4329874, 4329874, 4991377, 3080298, 3131505, 2240781, 2085766]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 133059793, 133059793, 103232912, 91816082, 143074255, 143074255, 143074255, 143074255, 91816082, 91816082, 91816082, 91816082, 72396943, 121779960, 124880455, 168324828, 182393695],[2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 3823614, 4329874, 2706365, 2706365, 2706365, 2706365, 4329874, 4329874, 4329874, 4329874, 5543446, 3218300, 3131505, 2265408, 2085766]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 118206457, 102370297, 163826637, 163826637, 163826637, 163826637, 102370297, 102370297, 102370297, 102370297, 77176855, 124869941, 128340446, 169251934, 185094348],[2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 3318335, 3860072, 2340302, 2340302, 2340302, 2340302, 3860072, 3860072, 3860072, 3860072, 5188202, 3131800, 3034647, 2249971, 2053153]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 143618592, 143618592, 143618593, 110851443, 96943498, 153633055, 153633055, 153633055, 153633055, 96943498, 96943498, 96943498, 96943498, 74828959, 123352141, 126561377, 168796539, 183977497],[2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 3553487, 4089435, 2510023, 2510023, 2510023, 2510023, 4089435, 4089435, 4089435, 4089435, 5350585, 3174288, 3084450, 2257554, 2066640]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 126652104, 120170582, 175531767, 175531767, 175531767, 175531767, 120170582, 120170582, 120170582, 120170582, 79872907, 126612807, 135186998, 169774857, 185527145],[2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 3081910, 3263352, 2168628, 2168628, 2168628, 2168628, 3263352, 3263352, 3263352, 3263352, 5001741, 3083010, 2879536, 2241265, 2047927]⟩,
⟨51867,113322542962,15135133252,0,0,0,0,[122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 95646250, 91816082, 132559624, 132559624, 132559624, 132559624, 91816083, 91816083, 91816083, 91816083, 69975100, 120214357, 124880455, 167855090, 182393695],[3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 4144264, 4329874, 2937222, 2937222, 2937222, 2937222, 4329874, 4329874, 4329874, 4329874, 5736201, 3262127, 3131505, 2273229, 2085766]⟩]
private theorem success : checkAll pk2_13_9_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_9_8_0 lg mn ≤ 114801848958304263 := by decide +kernel
theorem cert : Cert pk2_13_9_8_0 ![5000000000000,1490000000000,0,0] 114801848958304263 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_9_8_0 114801848958304263 ≤ 117176881625252159 := by decide +kernel
end pk2_13_9_8_0_v

namespace pk2_16_16_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![1184843775501,0,0,246306615],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1725228980502,101974013255,10846232888,519287354],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1166901119408,380559147386,81664113749,1481968263],
![4975917666356,0,0,0],
![0,0,0,50808498],
![39529346870543,882367802841,13026360797,0],
![16137207159945,0,23817248463,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2742114798608,127697172816,22531305310,388992164]
  | some i => match i.val with
    | 1 => ![440573480004,128083167946,17286501208,406453886]
    | 3 => ![440573480004,128083167946,17286501208,406453886]
    | 4 => ![440573480004,128083167946,17286501208,406453886]
    | 5 => ![2524228541840,125457416712,20895233531,436706189]
    | 7 => ![2563940847120,125774077117,21067295856,430726086]
    | 9 => ![2301261019088,125457416712,22678484737,451651582]
    | 10 => ![2762059584208,127962010495,22695185864,384405732]
    | 12 => ![2776961159728,129107451421,26147161291,370246997]
    | 13 => ![3399378462064,125457416712,20895581443,436706189]
    | 15 => ![2681686699344,126894775203,22034783934,402888270]
    | 16 => ![3260247120528,142066041822,26788684376,311256471]
    | 17 => ![2892118515168,129689007839,23763846809,354500085]
    | 18 => ![3532561660336,140303926173,33251617280,284242949]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128051655358,17281277731,135946600,2862858,100334165,3946129,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 148042798, 162860960],[4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2923607, 3006364, 2603100, 2356380]⟩,
⟨66736,128051655358,17281277731,135946601,2862858,100334165,3946129,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 148042798, 162860960],[4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2923607, 3006364, 2603100, 2356380]⟩,
⟨66736,128051655358,17281277731,135946601,2862858,100334165,3946129,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 148042798, 162860960],[4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 4410519, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2923607, 3006364, 2603100, 2356380]⟩,
⟨53888,125426534153,9546584819,0,0,0,0,[140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 207261065, 114150348, 214417546, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 84330942, 133179726, 133700845, 150757097, 165107449],[2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 1802137, 3438806, 1743215, 1743215, 1743215, 2229916, 3438806, 3438806, 3438806, 3438806, 4731500, 2923607, 2912166, 2557907, 2318976]⟩,
⟨49888,125743118578,7455452015,0,0,0,0,[142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 170456466, 114769131, 215579854, 215579854, 215579854, 215579854, 114769131, 114769131, 114769131, 114769131, 84949252, 133400241, 133903700, 150877023, 165206706],[2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2723099, 2229916, 3417295, 1733645, 1733645, 1733645, 1733645, 3417295, 3417295, 3417295, 3417295, 4694733, 2918766, 2907712, 2555911, 2317324]⟩,
⟨53272,125426534153,10730761884,0,0,0,0,[127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 196386144, 120563383, 223491182, 223491182, 223491182, 170456466, 120563383, 120563383, 120563383, 120563383, 80859408, 133179726, 135803231, 150083762, 164550164],[3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 3051681, 1916797, 3252356, 1668508, 1668508, 1668508, 2229916, 3252356, 3252356, 3252356, 3252356, 4937930, 2923607, 2866006, 2569118, 2328255]⟩,
⟨58946,127930526978,12578097380,0,0,0,0,[153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 218860928, 120623446, 226576472, 226576472, 226576472, 226576472, 120623446, 120623446, 120623446, 120623446, 88033895, 134923862, 135822921, 151475317, 165701884],[2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 2515424, 1706631, 3250675, 1643105, 1643105, 1643105, 1643105, 3250675, 3250675, 3250675, 3250675, 4520868, 2885313, 2865574, 2545949, 2309079]⟩,
⟨51784,129075693064,7085878951,0,0,0,0,[154135813, 154135813, 154135813, 154135813, 154135813, 154135813, 154135813, 154135813, 154135813, 154135813, 219587730, 133037642, 249895030, 249895030, 170456466, 249895030, 133037642, 133037642, 133037642, 133037642, 88265907, 135721518, 139892670, 151520318, 165739129],[2501652, 2501652, 2501652, 2501652, 2501652, 2501652, 2501652, 2501652, 2501652, 2501652, 1700646, 2926727, 1451113, 1451113, 2229916, 1451113, 2926727, 2926727, 2926727, 2926727, 4509152, 2867800, 2776219, 2545200, 2308459]⟩,
⟨46746,125426534153,5490731040,0,0,0,0,[140107833, 140107833, 140107833, 140107833, 140107833, 140107833, 140107833, 140107833, 140107833, 140107833, 214417546, 114150348, 170456466, 170456466, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 97956745, 133179726, 133700845, 153399941, 166903428],[2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 2771495, 1743215, 3438806, 2229916, 2229916, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 4046611, 2923607, 2912166, 2513904, 2289074]⟩,
⟨49416,126863547761,7066962792,0,0,0,0,[148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847593, 148847592, 148847592, 148847592, 170456466, 118248468, 170456466, 222115366, 222115366, 222115366, 118248468, 118248468, 118248468, 118248468, 86782518, 134180666, 135044332, 151232601, 165501000],[2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2589700, 2229916, 3317159, 2229916, 1679835, 1679835, 1679835, 3317159, 3317159, 3317159, 3317159, 4585720, 2901631, 2882668, 2549990, 2312424]⟩,
⟨48940,142031174150,4658927967,0,0,0,0,[180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 170456466, 135344658, 250671240, 170456466, 170456466, 170456466, 135344658, 135344658, 135344658, 135344658, 95790513, 144745551, 140648979, 152979781, 166947054],[2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2103070, 2229916, 2876075, 1444722, 2229916, 2229916, 2229916, 2876075, 2876075, 2876075, 2876075, 4138166, 2669670, 2759614, 2520900, 2288347]⟩,
⟨54848,129657109942,9131271939,0,0,0,0,[160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 225204363, 124466628, 233795422, 233795422, 233795422, 233795422, 124466628, 124466628, 124466628, 124466628, 90058870, 136126499, 137082832, 151868079, 166026953],[2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 2395229, 1654402, 3143090, 1583668, 1583668, 1583668, 1583668, 3143090, 3143090, 3143090, 3143090, 4418610, 2858909, 2837912, 2539410, 2303667]⟩,
⟨50016,140269481307,4244687028,0,0,0,0,[196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 256441034, 158587109, 170456466, 202924354, 170456466, 291834794, 158587109, 158587109, 158587109, 158587109, 100030360, 143518459, 148268556, 153802137, 167627677],[1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1920547, 1415164, 2427539, 2229916, 1837843, 2229916, 1233840, 2427539, 2427539, 2427539, 2427539, 3958969, 2696612, 2599341, 2507208, 2277015]⟩,
⟨65075,127665752845,21991140892,0,0,0,0,[152201661, 152201661, 152201661, 152201661, 152201661, 152201661, 152201661, 152201661, 152201661, 152201661, 217888153, 120034088, 225469435, 170456466, 225469435, 170456466, 120034088, 120034088, 120034088, 120034088, 87723362, 134739436, 135629712, 151415086, 165652034],[2533856, 2533856, 2533856, 2533856, 2533856, 2533856, 2533856, 2533856, 2533856, 2533856, 1714640, 3267173, 1652220, 2229916, 1652220, 2229916, 3267173, 3267173, 3267173, 3267173, 4536550, 2889363, 2869816, 2546952, 2309909]⟩]
private theorem success : checkAll pk2_16_16_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_16_16_16_0 lg mn ≤ 126477031870986727 := by decide +kernel
theorem cert : Cert pk2_16_16_16_0 ![5000000000000,1490000000000,0,0] 126477031870986727 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_16_16_16_0 126477031870986727 ≤ 129006885081823777 := by decide +kernel
end pk2_16_16_16_0_v

namespace pk2_20_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754334821339,0,0,325131346],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2054144668082,114653046810,9208946736,0],
![0,0,1678449430,543911485],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1268494385990,414882313033,0,1503319649],
![6702797411715,0,82329039234,0],
![0,0,0,0],
![41627048231650,630823968950,44873306738,0],
![17341332898281,215995958482,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2077245518206,133978641359,20816838539,414428941]
  | some i => match i.val with
    | 1 => ![440573235201,116656456417,19865305369,406453776]
    | 3 => ![440573235201,116656456417,19865305369,406453924]
    | 4 => ![440573235201,116656456417,19865305369,406453924]
    | 5 => ![1873930529157,114003092920,19835290678,456042760]
    | 7 => ![1890047086403,114003092920,19835290678,451529008]
    | 9 => ![1726548419612,114003092920,21744488081,497318467]
    | 10 => ![2050676544082,116208541302,20521025715,423669098]
    | 12 => ![1986969705724,115285243870,23006055105,429013398]
    | 13 => ![2036626628172,114124707383,19835290678,447502196]
    | 15 => ![1968427132980,115016512015,19835290678,447502196]
    | 16 => ![2225526145532,119016788947,23263906430,379356807]
    | 17 => ![2124629256155,117280330988,21261054579,398779618]
    | 18 => ![2448588944904,123432901313,26877720786,342200780]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 158467783, 97998933, 207533203, 207533203, 207533203, 207533203, 97998933, 97998933, 97998933, 97998933, 70336738, 137165290, 133283254, 159592557, 175429710],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 2429526, 4044827, 1799897, 1799897, 1799897, 1799897, 4044827, 4044827, 4044827, 4044827, 5707418, 2836101, 2921334, 2410798, 2169861]⟩,
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998933, 207533203, 207533203, 207533203, 207533203, 97998933, 97998933, 97998933, 97998933, 70336738, 137165290, 133283254, 159592557, 175429710],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 2429526, 4044827, 1799897, 1799897, 1799897, 1799897, 4044827, 4044827, 4044827, 4044827, 5707418, 2836101, 2921334, 2410798, 2169861]⟩,
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998933, 207533203, 207533203, 170456466, 207533203, 97998932, 97998933, 97998933, 97998933, 70336738, 137165291, 133283254, 159592557, 175429710],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 2429526, 4044827, 1799897, 1799897, 2229916, 1799897, 4044827, 4044827, 4044827, 4044827, 5707418, 2836101, 2921334, 2410798, 2169861]⟩,
⟨53888,113974958739,12086937594,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 191586108, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 80908897, 137165291, 133283254, 161643121, 175429710],[3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 1974761, 3566215, 1799897, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 4934987, 2836101, 2921334, 2376657, 2169861]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761529, 127761529, 127761529, 127761529, 192372173, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 81159827, 137165290, 133283254, 161691791, 175429710],[3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 1965268, 3566215, 1799897, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 4920066, 2836101, 2921334, 2375847, 2169861]⟩,
⟨53272,113974958739,13144901788,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 184397763, 114034434, 220432238, 202924354, 202924354, 220432238, 114034434, 114034434, 114034434, 114034434, 78614206, 137165290, 135534501, 161198045, 176758492],[3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 2061565, 3442835, 1693693, 1837843, 1837843, 1693693, 3442835, 3442835, 3442835, 3442835, 5088794, 2836101, 2871906, 2384067, 2153815]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619601, 138619601, 170456466, 112951384, 212165437, 202924354, 212165437, 212165437, 112951384, 112951384, 112951384, 112951384, 83660776, 137997294, 134091710, 162176872, 176191455],[2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804170, 2804170, 2804170, 2804170, 2229916, 3480486, 1761757, 1837843, 1761757, 1761757, 3480486, 3480486, 3480486, 3480486, 4771350, 2817834, 2903584, 2367770, 2160662]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 197099425, 121889339, 228954298, 228954298, 228954298, 202924354, 121889339, 121889339, 121889339, 121889339, 82668879, 138229210, 137021841, 161984485, 177409389],[2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 1908184, 3215238, 1623527, 1623527, 1623527, 1837843, 3215238, 3215238, 3215238, 3215238, 4830332, 2812742, 2839251, 2370973, 2145955]⟩,
⟨46746,114096544022,7933366303,0,0,0,0,[128733659, 128733659, 128733659, 128733659, 128733659, 128733659, 128733659, 128733659, 128733659, 128733659, 196195050, 110485302, 207533203, 207533203, 170456466, 207533203, 110485302, 110485302, 110485302, 110485302, 83442026, 137165291, 133283254, 162134443, 175429710],[3023640, 3023640, 3023640, 3023640, 3023640, 3023640, 3023640, 3023640, 3023640, 3023640, 1919104, 3566215, 1799897, 1799897, 2229916, 1799897, 3566215, 3566215, 3566215, 3566215, 4784358, 2836101, 2921334, 2368476, 2169861]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059793, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 133059793, 133059793, 133059793, 196195050, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 82380181, 137165291, 133283254, 161928489, 175429710],[2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 1919104, 3566215, 1799897, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 4847499, 2836101, 2921334, 2371906, 2169861]⟩,
⟨48940,118987451768,9452276092,0,0,0,0,[150438925, 150438925, 150438925, 150438925, 150438925, 150438925, 150438925, 150438925, 150438925, 150438925, 208734681, 122816637, 230696114, 230696114, 202924354, 230696114, 122816637, 122816637, 122816637, 122816637, 86383130, 141325619, 137325838, 162704896, 178005637],[2563205, 2563205, 2563205, 2563205, 2563205, 2563205, 2563205, 2563205, 2563205, 2563205, 1790004, 3189279, 1609186, 1609186, 1837843, 1609186, 3189279, 3189279, 3189279, 3189279, 4609469, 2744758, 2832576, 2358978, 2138755]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 143618593, 143618593, 203813581, 115612718, 202924354, 202924354, 217164429, 217164429, 115612718, 115612718, 115612718, 115612718, 84812197, 138895171, 134964176, 162400200, 177013512],[2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 1830522, 3390943, 1837843, 1837843, 1720599, 1720599, 3390943, 3390943, 3390943, 3390943, 4702883, 2798120, 2884428, 2364052, 2150735]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 170456466, 135812850, 202924354, 202924354, 202924354, 250671240, 135812850, 135812850, 135812850, 135812850, 89856145, 144990077, 141586389, 163378518, 178563160],[2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2229916, 2865795, 1837843, 1837843, 1837843, 1444722, 2865795, 2865795, 2865795, 2865795, 4428848, 2664301, 2739032, 2347763, 2132022]⟩,
⟨65075,133945714197,20810717487,0,0,0,0,[140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 170456466, 113907520, 213961422, 213961422, 213961422, 213961422, 113907520, 113907520, 113907520, 113907520, 84074446, 138319874, 134405160, 162257107, 176486795],[2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2229916, 3447247, 1746970, 1746970, 1746970, 1746970, 3447247, 3447247, 3447247, 3447247, 4746752, 2810751, 2896702, 2366434, 2157096]⟩]
private theorem success : checkAll pk2_20_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_0_0_0 lg mn ≤ 123137944714659128 := by decide +kernel
theorem cert : Cert pk2_20_0_0_0 ![5000000000000,1490000000000,0,0] 123137944714659128 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_0_0_0 123137944714659128 ≤ 125667797925496178 := by decide +kernel
end pk2_20_0_0_0_v

namespace pk2_20_16_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754334821338,0,0,325131346],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2054144668082,30988558281,9208946736,0],
![0,83664488531,1678449430,543911485],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1268494385990,379334437623,0,1575425221],
![4975917666356,0,79044146312,0],
![39529346870543,0,0,0],
![0,882367802841,36843609258,0],
![16137207159945,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2077245399821,133978641359,20816838539,414428941]
  | some i => match i.val with
    | 1 => ![440573480004,116656456417,19865305369,406453924]
    | 3 => ![440573480004,116656456417,19865305369,406453924]
    | 4 => ![440573480004,116656456417,19865305369,406453924]
    | 5 => ![1873930410772,114003092920,19835291230,456042760]
    | 7 => ![1890046968017,114003092920,19835291230,451529008]
    | 9 => ![1726548264318,114003092920,21031481147,497318467]
    | 10 => ![2050676425697,116208541302,20521026267,423669098]
    | 12 => ![1986969550430,115285243870,23140204294,429013398]
    | 13 => ![2458214057040,114124707383,19835291230,447502196]
    | 15 => ![1968427014595,115016512015,19835291230,447502196]
    | 16 => ![2275428764030,120004736550,22769737663,371044465]
    | 17 => ![2124629137769,117280330988,21261054231,398778978]
    | 18 => ![2448589112542,123432901313,26877690964,342200780]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998932, 207533203, 207533203, 207533203, 202924354, 97998932, 97998932, 97998932, 97998932, 70336738, 133179726, 129410489, 148042798, 162860960],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 2429526, 4044827, 1799897, 1799897, 1799897, 1837843, 4044827, 4044827, 4044827, 4044827, 5707418, 2923607, 3006364, 2603100, 2356380]⟩,
⟨66736,116627685582,19859463127,135946601,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998932, 207533203, 207533203, 207533203, 207533203, 97998933, 97998933, 97998933, 97998933, 70336738, 133179726, 129410489, 148042798, 162860960],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 2429526, 4044827, 1799897, 1799897, 1799897, 1799897, 4044827, 4044827, 4044827, 4044827, 5707418, 2923607, 3006364, 2603100, 2356380]⟩,
⟨66736,116627685582,19859463127,135946601,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998933, 207533203, 207533203, 207533203, 207533203, 97998933, 97998933, 97998933, 97998933, 70336738, 133179726, 129410489, 148042798, 162860960],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 2429526, 4044827, 1799897, 1799897, 1799897, 1799897, 4044827, 4044827, 4044827, 4044827, 5707418, 2923607, 3006364, 2603100, 2356380]⟩,
⟨53888,113974958739,12086937594,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 191586108, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 80908897, 133179726, 129410489, 150093361, 162860960],[3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 1974761, 3566215, 1799897, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 4934987, 2923607, 3006364, 2568959, 2356380]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761529, 127761529, 127761529, 127761529, 127761528, 192372173, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 81159827, 133179726, 129410489, 150142031, 162860960],[3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 1965268, 3566215, 1799897, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 4920066, 2923607, 3006364, 2568148, 2356380]⟩,
⟨53272,113974958739,13144901788,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 184397763, 114034434, 215613633, 215613633, 202924354, 215613633, 114034434, 114034434, 114034434, 114034434, 78614206, 133179726, 130820753, 149648285, 164189741],[3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 2061565, 3442835, 1733367, 1733367, 1837843, 1733367, 3442835, 3442835, 3442835, 3442835, 5088794, 2923607, 2975401, 2576369, 2334256]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619601, 138619600, 200206639, 112951384, 212165437, 202924354, 212165437, 202924354, 112951384, 112951384, 112951384, 112951384, 83660776, 134011730, 130218945, 150627112, 163622705],[2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804170, 2804170, 2804170, 2804171, 1870662, 3480486, 1761757, 1837843, 1761757, 1837843, 3480486, 3480486, 3480486, 3480486, 4771350, 2905340, 2988614, 2560072, 2343697]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 197099425, 121889339, 229860692, 229860692, 202924354, 229860692, 121889339, 121889339, 121889339, 121889339, 82668879, 134072584, 133307268, 150434725, 164840638],[2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 1908184, 3215238, 1616065, 1616065, 1837843, 1616065, 3215238, 3215238, 3215238, 3215238, 4830332, 2904004, 2920807, 2563275, 2323419]⟩,
⟨46746,114096544022,7933366303,0,0,0,0,[128733659, 128733659, 128733659, 128733659, 128733659, 128733659, 128733659, 128733659, 128733659, 128733659, 196195050, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 90006005, 133179726, 129410489, 151857825, 162860960],[3023640, 3023640, 3023640, 3023640, 3023640, 3023640, 3023640, 3023640, 3023640, 3023640, 1919104, 3566215, 1799897, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 4421280, 2923607, 3006364, 2539580, 2356380]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059792, 133059792, 133059792, 133059792, 196195050, 110485302, 207533203, 207533203, 207533203, 202924354, 110485302, 110485302, 110485302, 110485302, 82380181, 133179726, 129410489, 150378729, 162860960],[2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 1919104, 3566215, 1799897, 1799897, 1799897, 1837843, 3566215, 3566215, 3566215, 3566215, 4847499, 2923607, 3006364, 2564207, 2356380]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 211168595, 121039517, 227358011, 227358011, 227358011, 227358011, 121039517, 121039517, 121039517, 121039517, 87160093, 136740493, 132870479, 151305835, 165561613],[2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 2507041, 1769965, 3239027, 1636670, 1636670, 1636670, 1636670, 3239027, 3239027, 3239027, 3239027, 4564994, 2845428, 2930397, 2548771, 2311415]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 143618593, 143618593, 203813581, 115612718, 217164429, 202924354, 217164429, 217164429, 115612718, 115612718, 115612718, 115612718, 84812197, 134909607, 131091411, 150850440, 164444761],[2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 1830522, 3390943, 1720599, 1837843, 1720599, 1720599, 3390943, 3390943, 3390943, 3390943, 4702883, 2885626, 2969458, 2556353, 2330010]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 219614242, 135812850, 250671240, 250671240, 250671240, 250671240, 135812850, 135812850, 135812850, 135812850, 89856145, 139746406, 137713624, 151828758, 165994410],[2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 1700428, 2865795, 1444722, 1444722, 1444722, 1444722, 2865795, 2865795, 2865795, 2865795, 4428848, 2779431, 2824062, 2540064, 2304209]⟩,
⟨65075,133945714197,20810717487,0,0,0,0,[140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 170456466, 113907520, 213961422, 213961422, 202924354, 213961422, 113907520, 113907520, 113907520, 113907520, 84074446, 134334310, 130532395, 150707347, 163918044],[2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2764738, 2229916, 3447247, 1746970, 1746970, 1837843, 1746970, 3447247, 3447247, 3447247, 3447247, 4746752, 2898258, 2981732, 2558736, 2338780]⟩]
private theorem success : checkAll pk2_20_16_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_16_16_0 lg mn ≤ 119103790847397861 := by decide +kernel
theorem cert : Cert pk2_20_16_16_0 ![5000000000000,1490000000000,0,0] 119103790847397861 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_16_16_0 119103790847397861 ≤ 121633644058234911 := by decide +kernel
end pk2_20_16_16_0_v

namespace pk2_20_20_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487435088939,0,0,378911291],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,68137968],
![0,284138206,0,0],
![0,0,0,0],
![0,0,0,0],
![2267123062665,121877052973,8353471789,0],
![0,0,1982322097,449212881],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1347164212362,379542875730,0,1439497992],
![4975917666356,0,80109103476,0],
![41617322543063,0,0,81485141],
![0,678860377459,43020861768,0],
![16794677047302,203507425382,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1614408330284,124268173144,22642082886,438855884]
  | some i => match i.val with
    | 1 => ![440573141268,118931137937,19351950485,406453803]
    | 3 => ![415824980404,118931137937,19351950485,430989624]
    | 4 => ![415824980404,118931137937,19351950485,430989624]
    | 5 => ![1429690464133,106286510445,19321936322,511078717]
    | 7 => ![1460776180415,106286510445,19321936322,511078717]
    | 9 => ![1330170143648,106384223470,19321936322,539711695]
    | 10 => ![1564668535118,106286510445,19321936322,511078717]
    | 12 => ![1401768082559,106286510445,21856391399,509755375]
    | 13 => ![1582589140111,106286510445,19321936322,511078717]
    | 15 => ![1485833502930,106286510445,19321936322,511078717]
    | 16 => ![1663627574228,108752951924,20027796587,495584583]
    | 17 => ![1604993373317,107028750909,19321936322,511078717]
    | 18 => ![1736811673727,109914493087,24085343867,406511339]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,118901821309,19346231419,135946600,2862858,100334165,3946129,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 155837848, 96372540, 200339273, 200339273, 200339273, 200339273, 96372540, 96372540, 96372540, 96372540, 70722064, 133179726, 129410489, 154422962, 169722927],[5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5764089, 5306492, 5306492, 2473314, 4113567, 1869060, 1869060, 1869060, 1869060, 4113567, 4113567, 4113567, 4113567, 5676750, 2923607, 3006364, 2496871, 2242129]⟩,
⟨66736,118901821309,19346231419,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 154630777, 95626068, 200339273, 200339273, 200339273, 200339273, 95626068, 95626068, 95626068, 95626068, 70336738, 133179726, 129410489, 154348225, 169722927],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 2493411, 4145116, 1869060, 1869060, 1869060, 1869060, 4145116, 4145116, 4145116, 4145116, 5707418, 2923607, 3006364, 2498116, 2242129]⟩,
⟨66736,118901821309,19346231419,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 154630777, 95626068, 200339273, 200339273, 200339273, 200339273, 95626068, 95626068, 95626068, 95626068, 70336738, 133179726, 129410489, 154348225, 169722927],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 2493411, 4145116, 1869060, 1869060, 1869060, 1869060, 4145116, 4145116, 4145116, 4145116, 5707418, 2923607, 3006364, 2498116, 2242129]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 103936882, 116263772, 116263772, 180306660, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 78533092, 133179726, 129410489, 155937980, 169722927],[3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3793860, 3372718, 3372718, 2110968, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 5094404, 2923607, 3006364, 2471647, 2242129]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[118791706, 118791706, 118791706, 118791706, 118791706, 118791706, 118791706, 103936882, 118791706, 118791706, 181822828, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 79017089, 133179726, 129410489, 156031855, 169722927],[3301952, 3301952, 3301952, 3301952, 3301952, 3301952, 3301952, 3793860, 3301952, 3301952, 2092659, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 5060930, 2923607, 3006364, 2470084, 2242129]⟩,
⟨53272,106357917379,14750672421,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 175452703, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 76983593, 133179726, 129410489, 155637441, 169722927],[3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3967073, 3646679, 3646679, 2169583, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 5201569, 2923607, 3006364, 2476650, 2242129]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 103936882, 127240336, 127240336, 186890028, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 80634660, 133179726, 129410489, 156345597, 169722927],[3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3793860, 3065443, 3065443, 2031469, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 4951294, 2923607, 3006364, 2464860, 2242129]⟩,
⟨51784,106260227800,12176495281,0,0,0,0,[113993085, 113993085, 113993085, 113993085, 113993085, 113993085, 113993085, 103936882, 113993085, 113993085, 170456466, 110662224, 217462104, 217462104, 217462104, 217462104, 110662224, 110662224, 110662224, 110662224, 78098347, 133179726, 132398908, 155853657, 170968898],[3444273, 3444273, 3444273, 3444273, 3444273, 3444273, 3444273, 3793860, 3444273, 3444273, 2229916, 3560065, 1718148, 1718148, 1718148, 1718148, 3560065, 3560065, 3560065, 3560065, 5124471, 2923607, 2940751, 2473051, 2223728]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240337, 127240337, 127240337, 127240337, 127240337, 127240337, 127240337, 103936882, 128697654, 128697654, 186948419, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 80913677, 133179726, 129410489, 156399715, 169722927],[3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3793860, 3024648, 3024648, 2030764, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 4934703, 2923607, 3006364, 2463959, 2242129]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 103936882, 120829392, 120829392, 183044962, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 79407223, 133179726, 129410489, 156107525, 169722927],[3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3793860, 3244909, 3244909, 2077901, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 5033948, 2923607, 3006364, 2468824, 2242129]⟩,
⟨48940,108726077475,11586754993,0,0,0,0,[135287768, 135287768, 135287768, 135287768, 135287768, 135287768, 135287768, 124866953, 135287768, 135287768, 191716602, 109193898, 202924354, 205107456, 205107456, 205107456, 109193898, 109193898, 109193898, 109193898, 82175417, 134036148, 130242672, 156644441, 170507028],[2877324, 2877324, 2877324, 2877324, 2877324, 2877324, 2877324, 3131883, 2877324, 2877324, 1973185, 3611109, 1837843, 1819869, 1819869, 1819869, 3611109, 3611109, 3611109, 3611109, 4859675, 2904804, 2988093, 2459884, 2229306]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 113693081, 130519585, 130519585, 186948419, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 81262503, 133179726, 129410489, 156467373, 169722927],[2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 3454702, 2982013, 2982013, 2030764, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 4913961, 2923607, 3006364, 2462832, 2242129]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 195286040, 120767914, 232518984, 202924354, 232518984, 202924354, 120767914, 120767914, 120767914, 120767914, 83314867, 135706161, 135026759, 156865447, 171806306],[2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2985519, 2746656, 2746656, 1930081, 3246630, 1594178, 1837843, 1594178, 1837843, 3246630, 3246630, 3246630, 3246630, 4791919, 2868137, 2883054, 2456204, 2213616]⟩,
⟨65075,124237575935,22635523880,0,0,0,0,[131285217, 131285217, 131285217, 131285217, 131285217, 131285217, 131285217, 121172708, 131285217, 131285217, 189316009, 117075954, 222565047, 222565047, 222565047, 222565047, 117075954, 117075954, 117075954, 117075954, 81409091, 137171734, 133289516, 156495805, 171500371],[2965203, 2965203, 2965203, 2965203, 2965203, 2965203, 2965203, 3235299, 2965203, 2965203, 2002174, 3349982, 1676133, 1676133, 1676133, 1676133, 3349982, 3349982, 3349982, 3349982, 4905244, 2835960, 2921197, 2462359, 2217310]⟩]
private theorem success : checkAll pk2_20_20_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_20_0_0 lg mn ≤ 116112961726486595 := by decide +kernel
theorem cert : Cert pk2_20_20_0_0 ![5000000000000,1490000000000,0,0] 116112961726486595 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_20_0_0 116112961726486595 ≤ 118642814937323645 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487435088939,0,0,378911291],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,284138206,0,68137968],
![0,0,0,0],
![0,0,0,0],
![2267123062665,121877052973,10335793885,0],
![0,0,0,449212881],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1347164212362,379542875730,80109103476,408301858],
![4975917666356,0,0,1112681275],
![0,0,0,0],
![39529346870543,882367802841,14607369667,0],
![16137207159945,0,22236239593,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1614408346265,124268173144,22642082886,438855884]
  | some i => match i.val with
    | 1 => ![440573157249,118931137937,19351950485,406453803]
    | 3 => ![415824991449,118931137937,19351950485,430989624]
    | 4 => ![415824991449,118931137937,19351950485,430989624]
    | 5 => ![1429690480114,106286510445,19321936346,511078717]
    | 7 => ![1460776196396,106286510445,19321936346,511078717]
    | 9 => ![1330170159628,106384223470,19321936346,539711695]
    | 10 => ![1564668551098,106286510445,19321936346,511078717]
    | 12 => ![1401768093603,106286510445,21856375261,509755375]
    | 13 => ![1850340240433,106286510445,19321936346,511078717]
    | 15 => ![1485833518911,106286510445,19321936346,511078717]
    | 16 => ![1663627590209,108752951924,20027796611,495584583]
    | 17 => ![1604993389297,107028750909,19321936346,511078717]
    | 18 => ![1736811684771,109914493087,24997965878,406508383]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,118901821309,19346231419,135946600,2862858,100334165,3946129,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 155837848, 96372540, 200339273, 200339273, 200339273, 200339273, 96372540, 96372540, 96372540, 96372540, 70722064, 133179726, 129410489, 148117535, 162860960],[5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5764089, 5306492, 5306492, 2473314, 4113567, 1869060, 1869060, 1869060, 1869060, 4113567, 4113567, 4113567, 4113567, 5676750, 2923607, 3006364, 2601856, 2356380]⟩,
⟨66736,118901821309,19346231419,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 154630777, 95626068, 200339273, 200339273, 200339273, 200339273, 95626068, 95626068, 95626068, 95626068, 70336738, 133179726, 129410489, 148042798, 162860960],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 2493411, 4145116, 1869060, 1869060, 1869060, 1869060, 4145116, 4145116, 4145116, 4145116, 5707418, 2923607, 3006364, 2603100, 2356380]⟩,
⟨66736,118901821309,19346231419,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 154630777, 95626068, 200339273, 200339273, 200339273, 200339273, 95626068, 95626068, 95626068, 95626068, 70336738, 133179726, 129410489, 148042798, 162860960],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 2493411, 4145116, 1869060, 1869060, 1869060, 1869060, 4145116, 4145116, 4145116, 4145116, 5707418, 2923607, 3006364, 2603100, 2356380]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 103936882, 116263772, 116263772, 180306660, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 78533092, 133179726, 129410489, 149632553, 162860960],[3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3793860, 3372718, 3372718, 2110968, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 5094404, 2923607, 3006364, 2576631, 2356380]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[118791706, 118791706, 118791706, 118791706, 118791706, 118791706, 118791706, 103936882, 118791706, 118791706, 181822828, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 79017089, 133179726, 129410489, 149726428, 162860960],[3301952, 3301952, 3301952, 3301952, 3301952, 3301952, 3301952, 3793860, 3301952, 3301952, 2092659, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 5060930, 2923607, 3006364, 2575068, 2356380]⟩,
⟨53272,106357917379,14750672421,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 175452703, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 76983593, 133179726, 129410489, 149332014, 162860960],[3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3967073, 3646679, 3646679, 2169583, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 5201569, 2923607, 3006364, 2581635, 2356380]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 103936882, 127240336, 127240336, 170456466, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 80634660, 133179726, 129410489, 150040170, 162860960],[3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3793860, 3065443, 3065443, 2229916, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 4951294, 2923607, 3006364, 2569844, 2356380]⟩,
⟨51784,106260227800,12176495281,0,0,0,0,[113993085, 113993085, 113993085, 113993085, 113993085, 113993085, 113993085, 103936882, 113993085, 113993085, 178944779, 110662224, 217462104, 217462104, 217462104, 217462104, 110662224, 110662224, 110662224, 110662224, 78098347, 133179726, 132398908, 149548230, 164106931],[3444273, 3444273, 3444273, 3444273, 3444273, 3444273, 3444273, 3793860, 3444273, 3444273, 2127414, 3560065, 1718148, 1718148, 1718148, 1718148, 3560065, 3560065, 3560065, 3560065, 5124471, 2923607, 2940751, 2578035, 2335635]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 103936882, 128697654, 128697654, 200339273, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 85082476, 133179726, 129410489, 150902863, 162860960],[3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3793860, 3024648, 3024648, 1869060, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 4686811, 2923607, 3006364, 2555480, 2356380]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 103936882, 120829392, 120829392, 183044962, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 79407223, 133179726, 129410489, 149802098, 162860960],[3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3793860, 3244909, 3244909, 2077901, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 5033948, 2923607, 3006364, 2573808, 2356380]⟩,
⟨48940,108726077475,11586754993,0,0,0,0,[135287768, 135287768, 135287768, 135287768, 135287768, 135287768, 135287768, 124866953, 135287768, 135287768, 191716602, 109193898, 205107456, 205107456, 202924354, 205107456, 109193898, 109193898, 109193898, 109193898, 82175417, 134036148, 130242672, 150339014, 163645061],[2877324, 2877324, 2877324, 2877324, 2877324, 2877324, 2877324, 3131883, 2877324, 2877324, 1973185, 3611109, 1819869, 1819869, 1837843, 1819869, 3611109, 3611109, 3611109, 3611109, 4859675, 2904804, 2988093, 2564868, 2343325]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 113693081, 130519585, 130519585, 188856808, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 81262503, 133179726, 129410489, 150161946, 162860960],[2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 3454702, 2982013, 2982013, 2007719, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 4913961, 2923607, 3006364, 2567817, 2356380]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 170456466, 120767914, 238683978, 238683978, 238683978, 238683978, 120767914, 120767914, 120767914, 120767914, 83314867, 135706161, 136102725, 150560020, 164944339],[2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2985519, 2746656, 2746656, 2229916, 3246630, 1543419, 1543419, 1543419, 1543419, 3246630, 3246630, 3246630, 3246630, 4791919, 2868137, 2859431, 2561189, 2321692]⟩,
⟨65075,124237575935,22635523880,0,0,0,0,[131285217, 131285217, 131285217, 131285217, 131285217, 131285217, 131285217, 121172708, 131285217, 131285217, 189316009, 117075954, 222565047, 202924354, 222565047, 222565047, 117075954, 117075954, 117075954, 117075954, 81409091, 137171734, 133289516, 150190378, 164638404],[2965203, 2965203, 2965203, 2965203, 2965203, 2965203, 2965203, 3235299, 2965203, 2965203, 2002174, 3349982, 1676133, 1837843, 1676133, 1676133, 3349982, 3349982, 3349982, 3349982, 4905244, 2835960, 2921197, 2567343, 2326786]⟩]
private theorem success : checkAll pk2_20_20_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_20_16_0 lg mn ≤ 114154770875268478 := by decide +kernel
theorem cert : Cert pk2_20_20_16_0 ![5000000000000,1490000000000,0,0] 114154770875268478 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_20_16_0 114154770875268478 ≤ 116684624086105528 := by decide +kernel
end pk2_20_20_16_0_v

namespace pk2_20_20_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![190777137354,0,0,486834299],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112529034166,19872905627,0,528642758],
![0,0,0,0],
![0,0,0,0],
![2358571557545,28297692274,6698173939,0],
![0,92190765968,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1439844634903,187959065471,0,407713402],
![4975917666356,188131662156,82917860420,899313389],
![41617322543063,0,0,100941679],
![0,679834381247,19002098088,0],
![16794677047302,202533421596,24018763682,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1127715154877,102036392349,26820916627,481487594]
  | some i => match i.val with
    | 1 => ![440573141267,115258436239,20180813487,406453582]
    | 3 => ![415824980403,115258436239,20180813487,432268157]
    | 4 => ![415824980403,115258436239,20180813487,432268157]
    | 5 => ![973087188980,91538485858,20150799323,612801471]
    | 7 => ![1171494029037,91538485858,20150799323,612801471]
    | 9 => ![917969357935,91538485858,20150799323,612801471]
    | 10 => ![1065086339039,93642246451,20177423181,612801471]
    | 12 => ![849808473277,93085122034,21522436080,648210777]
    | 13 => ![1231384904178,91538485858,20150799323,612801471]
    | 15 => ![995723882083,92056123420,20150799323,612801471]
    | 16 => ![820924967150,94214628116,20150799323,671282853]
    | 17 => ![1076814967374,93910452978,20150799323,612801471]
    | 18 => ![1044333548093,93167687902,22880630448,552872573]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,115230000848,20174895541,135946600,2862858,100334165,3946129,[67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 55833362, 79506135, 79506135, 151317496, 93577084, 181365739, 181365739, 181365739, 170456466, 93577084, 93577084, 93577084, 93577084, 70722064, 133179726, 129410489, 154422962, 169722927],[5961432, 5961432, 5961432, 5961432, 5961432, 5961432, 5961432, 7242730, 5027107, 5027107, 2548577, 4240946, 2098179, 2098179, 2098179, 2229916, 4240946, 4240946, 4240946, 4240946, 5676750, 2923607, 3006364, 2496871, 2242129]⟩,
⟨66736,115230000848,20174895541,128310011,3035499,94698049,4184339,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 133179726, 129410489, 154348225, 169722927],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 2568674, 4278642, 2098179, 2098179, 2098179, 2098179, 4278642, 4278642, 4278642, 4278642, 5707418, 2923607, 3006364, 2498116, 2242129]⟩,
⟨66736,115230000848,20174895541,128310011,3035499,94698049,4184339,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 133179726, 129410489, 154348225, 169722927],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 2568674, 4278642, 2098179, 2098179, 2098179, 2098179, 4278642, 4278642, 4278642, 4278642, 5707418, 2923607, 3006364, 2498116, 2242129]⟩,
⟨53888,91515741889,17069163337,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 116031130, 116031130, 167985210, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 76042796, 133179726, 129410489, 155454965, 169722927],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 4900842, 3379230, 3379230, 2271062, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 5266635, 2923607, 3006364, 2479689, 2242129]⟩,
⟨49888,91515741889,14870749438,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 96374955, 136118666, 136118666, 177662213, 96554423, 181365739, 181365739, 181365739, 181365739, 96554423, 96554423, 96554423, 96554423, 79131926, 133179726, 129410489, 156054129, 169722927],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 4113465, 2859081, 2859081, 2142902, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 5052988, 2923607, 3006364, 2469713, 2242129]⟩,
⟨53272,91515741889,17879594584,0,0,0,0,[98112947, 98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 165296916, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 75184628, 133179726, 129410489, 155288516, 169722927],[4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 5176495, 3578215, 3578215, 2315822, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 5325987, 2923607, 3006364, 2482460, 2242129]⟩,
⟨58946,93618997701,20171535405,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 172472330, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 77475191, 133179726, 129410489, 155732791, 169722927],[3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 4502971, 3103971, 3103971, 2205573, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 5167569, 2923607, 3006364, 2475063, 2242129]⟩,
⟨51784,93062006962,15121299506,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 161972462, 100166280, 190633576, 190633576, 190633576, 190633576, 100166280, 100166280, 100166280, 100166280, 74123383, 134256765, 131027989, 155082678, 170330797],[4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 5556720, 3839585, 3839585, 2371173, 3953225, 1986263, 1986263, 1986263, 1986263, 3953225, 3953225, 3953225, 3953225, 5406039, 2899960, 2970851, 2485887, 2232008]⟩,
⟨46746,91515741889,12801566796,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 100870191, 136118666, 136118666, 177662213, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 80064408, 133179726, 129410489, 156234992, 169722927],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3923474, 2859081, 2859081, 2142902, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 4988497, 2923607, 3006364, 2466701, 2242129]⟩,
⟨49416,92033255248,14569376463,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423393, 106423392, 106423393, 83182166, 118450550, 118450550, 169089281, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 76395242, 133179726, 129410489, 155523325, 169722927],[3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 4799810, 3311502, 3311502, 2252680, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 5242259, 2923607, 3006364, 2478550, 2242129]⟩,
⟨48940,94191242027,14610160894,0,0,0,0,[87740788, 87740788, 87740788, 87740788, 87740788, 87740788, 87740788, 70062265, 99767946, 99767946, 160563714, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 73673678, 133179726, 129410489, 154995454, 169722927],[4535670, 4535670, 4535670, 4535670, 4535670, 4535670, 4535670, 5729263, 3970060, 3970060, 2394629, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 5441831, 2923607, 3006364, 2487339, 2242129]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 127117622, 127117622, 173044389, 96554423, 181365739, 181365739, 181365739, 181365739, 96554423, 96554423, 96554423, 96554423, 77657806, 133179726, 129410489, 155768210, 169722927],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 4458516, 3068879, 3068879, 2198665, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 5154939, 2923607, 3006364, 2474473, 2242129]⟩,
⟨50132,93144553019,14523007391,0,0,0,0,[111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 86830657, 123645964, 123645964, 171460142, 106033609, 199808363, 199808363, 199808363, 199808363, 106033609, 106033609, 106033609, 106033609, 77152077, 134314261, 132629249, 155670120, 170816993],[3526811, 3526811, 3526811, 3526811, 3526811, 3526811, 3526811, 4582858, 3166063, 3166063, 2217796, 3720971, 1875471, 1875471, 1875471, 1875471, 3720971, 3720971, 3720971, 3720971, 5189916, 2898698, 2935694, 2476106, 2225562]⟩,
⟨65075,102011129487,26813354942,0,0,0,0,[120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 93089053, 132557855, 132557855, 175526969, 108548598, 202924354, 226221019, 226221019, 226221019, 108548598, 108548598, 108548598, 108548598, 78450305, 140490202, 137239005, 155921922, 171025397],[3253271, 3253271, 3253271, 3253271, 3253271, 3253271, 3253271, 4265591, 2937261, 2937261, 2168686, 3633541, 1837843, 1646032, 1646032, 1646032, 3633541, 3633541, 3633541, 3633541, 5100130, 2763100, 2834483, 2471914, 2223046]⟩]
private theorem success : checkAll pk2_20_20_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_20_4_0 lg mn ≤ 111422246453221853 := by decide +kernel
theorem cert : Cert pk2_20_20_4_0 ![5000000000000,1490000000000,0,0] 111422246453221853 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_20_4_0 111422246453221853 ≤ 113952099664058903 := by decide +kernel
end pk2_20_20_4_0_v

namespace pk2_20_4_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487435088939,0,0,378911291],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,68137968],
![0,284138206,0,0],
![0,0,0,0],
![0,0,0,0],
![2267123062665,35829269234,8344827851,0],
![0,86047783740,1990966035,449212881],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1347164212362,415090751140,0,1448877560],
![6702797411715,0,83393996397,0],
![41627048231650,0,0,0],
![0,630141881459,44873306738,0],
![17341332898281,216678045974,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1614408470306,124268173144,22642082886,438856524]
  | some i => match i.val with
    | 1 => ![440573275635,118931137937,19351950485,406453803]
    | 3 => ![415824746647,118931137937,19351950485,430989624]
    | 4 => ![415824746647,118931137937,19351950485,430989624]
    | 5 => ![1429690267360,106286510445,19321935795,511078509]
    | 7 => ![1460776314782,106286510445,19321935795,511078509]
    | 9 => ![1330169946874,106384223470,19321935795,539711695]
    | 10 => ![1564668669484,106286510445,19321935795,511078509]
    | 12 => ![1401767926286,106286510445,21856405084,509755375]
    | 13 => ![1582589274477,106286510445,19321935795,511078509]
    | 15 => ![1485833637296,106286510445,19321935795,511078509]
    | 16 => ![1610419558783,108089005460,20554686185,484019120]
    | 17 => ![1604993507683,107028750909,19321935795,511078509]
    | 18 => ![1736811514854,109914493087,24085357552,406511131]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,118901821309,19346231419,135946600,2862858,100334165,3946129,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 155837848, 96372540, 200339273, 200339273, 200339273, 200339273, 96372540, 96372540, 96372540, 96372540, 70722064, 137165290, 133283254, 159667295, 175429710],[5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5764089, 5306492, 5306492, 2473314, 4113567, 1869060, 1869060, 1869060, 1869060, 4113567, 4113567, 4113567, 4113567, 5676750, 2836101, 2921334, 2409554, 2169861]⟩,
⟨66736,118901821309,19346231419,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 154630777, 95626068, 200339273, 200339273, 200339273, 200339273, 95626068, 95626068, 95626068, 95626068, 70336738, 137165290, 133283254, 159592557, 175429710],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 2493411, 4145116, 1869060, 1869060, 1869060, 1869060, 4145116, 4145116, 4145116, 4145116, 5707418, 2836101, 2921334, 2410798, 2169861]⟩,
⟨66736,118901821309,19346231419,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 154630777, 95626068, 200339273, 200339273, 200339273, 200339273, 95626068, 95626068, 95626068, 95626068, 70336738, 137165290, 133283254, 159592557, 175429710],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 2493411, 4145116, 1869060, 1869060, 1869060, 1869060, 4145116, 4145116, 4145116, 4145116, 5707418, 2836101, 2921334, 2410798, 2169861]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 103936882, 116263772, 116263772, 180306660, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 78533092, 137165290, 133283254, 161182312, 175429710],[3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3793860, 3372718, 3372718, 2110968, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 5094404, 2836101, 2921334, 2384329, 2169861]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[118791706, 118791706, 118791706, 118791706, 118791706, 118791706, 118791706, 103936882, 118791706, 118791706, 181822828, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 79017089, 137165290, 133283254, 161276188, 175429710],[3301952, 3301952, 3301952, 3301952, 3301952, 3301952, 3301952, 3793860, 3301952, 3301952, 2092659, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 5060930, 2836101, 2921334, 2382766, 2169861]⟩,
⟨53272,106357917379,14750672421,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 175452703, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 76983593, 137165290, 133283254, 160881773, 175429710],[3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3967073, 3646679, 3646679, 2169583, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 5201569, 2836101, 2921334, 2389333, 2169861]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 103936882, 127240336, 127240336, 186890028, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 80634660, 137165290, 133283254, 161589930, 175429710],[3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3793860, 3065443, 3065443, 2031469, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 4951294, 2836101, 2921334, 2377542, 2169861]⟩,
⟨51784,106260227800,12176495281,0,0,0,0,[113993085, 113993085, 113993085, 113993085, 113993085, 113993085, 113993085, 103936882, 113993085, 113993085, 170456466, 110662224, 217462104, 217462104, 217462104, 217462104, 110662224, 110662224, 110662224, 110662224, 78098347, 137165290, 136271673, 161097990, 176675681],[3444273, 3444273, 3444273, 3444273, 3444273, 3444273, 3444273, 3793860, 3444273, 3444273, 2229916, 3560065, 1718148, 1718148, 1718148, 1718148, 3560065, 3560065, 3560065, 3560065, 5124471, 2836101, 2855721, 2385733, 2154815]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 103936882, 128697654, 128697654, 186890028, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 80913677, 137165290, 133283254, 161644048, 175429710],[3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3793860, 3024648, 3024648, 2031469, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 4934703, 2836101, 2921334, 2376641, 2169861]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 103936882, 120829392, 120829392, 183044962, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 79407223, 137165290, 133283254, 161351858, 175429710],[3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3793860, 3244909, 3244909, 2077901, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 5033948, 2836101, 2921334, 2381506, 2169861]⟩,
⟨48940,108062290320,11724830034,0,0,0,0,[130960860, 130960860, 130960860, 130960860, 130960860, 130960860, 130960860, 120873334, 130960860, 130960860, 189121470, 111088730, 202924354, 208666669, 208666669, 208666669, 111088730, 111088730, 111088730, 111088730, 81346990, 138660988, 134736620, 161728092, 176799104],[2972324, 2972324, 2972324, 2972324, 2972324, 2972324, 2972324, 3243679, 2972324, 2972324, 2004523, 3545238, 1837843, 1790564, 1790564, 1790564, 3545238, 3545238, 3545238, 3545238, 4908937, 2803262, 2889425, 2375242, 2153324]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519584, 130519584, 130519584, 130519585, 130519584, 130519584, 130519584, 113693081, 130519585, 130519585, 186890028, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 81262503, 137165290, 133283254, 161711706, 175429710],[2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 3454702, 2982013, 2982013, 2031469, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 4913961, 2836101, 2921334, 2375515, 2169861]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 195286040, 120767914, 232518984, 232518984, 232518984, 202924354, 120767914, 120767914, 120767914, 120767914, 83314867, 140175764, 138899524, 162109780, 177513089],[2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2985519, 2746656, 2746656, 1930081, 3246630, 1594178, 1594178, 1594178, 1837843, 3246630, 3246630, 3246630, 3246630, 4791919, 2770004, 2798025, 2368887, 2144702]⟩,
⟨65075,124237575935,22635523880,0,0,0,0,[131285217, 131285217, 131285217, 131285217, 131285217, 131285217, 131285217, 121172708, 131285217, 131285217, 189316009, 117075954, 222565047, 222565047, 222565047, 222565047, 117075954, 117075954, 117075954, 117075954, 81409091, 141157298, 137162281, 161740138, 177207155],[2965203, 2965203, 2965203, 2965203, 2965203, 2965203, 2965203, 3235299, 2965203, 2965203, 2002174, 3349982, 1676133, 1676133, 1676133, 1676133, 3349982, 3349982, 3349982, 3349982, 4905244, 2748453, 2836167, 2375042, 2148397]⟩]
private theorem success : checkAll pk2_20_4_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_4_0_0 lg mn ≤ 118188927190023203 := by decide +kernel
theorem cert : Cert pk2_20_4_0_0 ![5000000000000,1490000000000,0,0] 118188927190023203 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_4_0_0 118188927190023203 ≤ 120718780400860253 := by decide +kernel
end pk2_20_4_0_0_v

namespace pk2_20_4_4_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![190777137354,0,0,486834299],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![112529034166,19872905627,0,528642758],
![0,0,0,0],
![0,0,0,0],
![2358571557545,29149483854,6698173939,0],
![0,91338974388,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1439844634902,187959065471,0,407713402],
![6702797411716,223679537567,86202753341,823275314],
![41627048231650,0,0,104874180],
![0,631115885245,20039572343,0],
![17341332898281,215704042187,24833734396,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1127715321216,99215646570,27351122810,481487594]
  | some i => match i.val with
    | 1 => ![440573275634,115258436239,20180813487,406453582]
    | 3 => ![415824746646,115258436239,20180813487,432268157]
    | 4 => ![415824746646,115258436239,20180813487,432268009]
    | 5 => ![973086992207,91538485858,20150798798,612801263]
    | 7 => ![1171493832263,91538485858,20150798798,612801263]
    | 9 => ![917969161162,91538485858,20150798798,612801263]
    | 10 => ![1065086142265,93642246451,20177423181,612801263]
    | 12 => ![849808239520,93085122034,21522449765,648210777]
    | 13 => ![1231384707405,91538485858,20150798798,612801263]
    | 15 => ![995723685310,92056123420,20150798798,612801263]
    | 16 => ![820924770376,94214628116,20150798798,671282853]
    | 17 => ![1076815101740,93910452978,20150798798,612801263]
    | 18 => ![1044333314336,93167687902,22880644133,552872291]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,115230000848,20174895541,135946600,2862858,100334165,3946129,[67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 55833362, 79506135, 79506135, 151317496, 93577084, 181365739, 181365739, 181365739, 170456466, 93577084, 93577084, 93577084, 93577084, 70722064, 137165291, 133283254, 159667295, 175429710],[5961432, 5961432, 5961432, 5961432, 5961432, 5961432, 5961432, 7242730, 5027107, 5027107, 2548577, 4240946, 2098179, 2098179, 2098179, 2229916, 4240946, 4240946, 4240946, 4240946, 5676750, 2836101, 2921334, 2409554, 2169861]⟩,
⟨66736,115230000848,20174895541,128310011,3035499,94698049,4184339,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 137165290, 133283254, 159592557, 175429710],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500918, 5210047, 5210047, 2568674, 4278642, 2098179, 2098179, 2098179, 2098179, 4278642, 4278642, 4278642, 4278642, 5707418, 2836101, 2921334, 2410798, 2169861]⟩,
⟨66736,115230000848,20174895541,128310011,3035499,94698049,4184339,[64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 53975814, 76861004, 76861004, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 137165291, 133283254, 159592557, 175429710],[6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 6210118, 7500917, 5210047, 5210047, 2568674, 4278642, 2098179, 2098179, 2098179, 2098179, 4278642, 4278642, 4278642, 4278642, 5707418, 2836101, 2921334, 2410798, 2169861]⟩,
⟨53888,91515741889,17069163337,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 116031130, 116031130, 167985210, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 76042796, 137165290, 133283254, 160699297, 175429710],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 4900842, 3379230, 3379230, 2271062, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 5266635, 2836101, 2921334, 2392371, 2169861]⟩,
⟨49888,91515741889,14870749438,0,0,0,0,[104003973, 104003973, 104003973, 104003973, 104003973, 104003973, 104003973, 96374955, 136118666, 136118666, 177662213, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554423, 96554422, 96554422, 79131926, 137165290, 133283254, 161298461, 175429710],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 4113465, 2859081, 2859081, 2142902, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 5052988, 2836101, 2921334, 2382395, 2169861]⟩,
⟨53272,91515741889,17879594584,0,0,0,0,[98112947, 98112947, 98112947, 98112946, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 165296916, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 75184628, 137165291, 133283254, 160532848, 175429710],[4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 4040009, 5176495, 3578215, 3578215, 2315822, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 5325987, 2836101, 2921334, 2395143, 2169861]⟩,
⟨58946,93618997701,20171535405,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 172472330, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 77475191, 137165290, 133283254, 160977123, 175429710],[3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 3449703, 4502971, 3103971, 3103971, 2205573, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 5167569, 2836101, 2921334, 2387746, 2169861]⟩,
⟨51784,93062006962,15121299506,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 161972462, 100166280, 190633576, 190633576, 190633576, 190633576, 100166280, 100166280, 100166280, 100166280, 74123383, 138448678, 134900754, 160327010, 176037580],[4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 4379777, 5556720, 3839585, 3839585, 2371173, 3953225, 1986263, 1986263, 1986263, 1986263, 3953225, 3953225, 3953225, 3953225, 5406039, 2807923, 2885821, 2398570, 2162520]⟩,
⟨46746,91515741889,12801566796,0,0,0,0,[104003973, 104003973, 104003973, 104003973, 104003973, 104003973, 104003973, 100870191, 136118666, 136118666, 180583305, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 80064408, 137165290, 133283254, 161479324, 175429710],[3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3791528, 3923474, 2859081, 2859081, 2107627, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 4988497, 2836101, 2921334, 2379384, 2169861]⟩,
⟨49416,92033255248,14569376463,0,0,0,0,[106423392, 106423393, 106423393, 106423393, 106423392, 106423393, 106423392, 83182166, 118450550, 118450550, 169089281, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 76395242, 137165291, 133283254, 160767657, 175429710],[3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 3707421, 4799810, 3311502, 3311502, 2252680, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 5242259, 2836101, 2921334, 2391233, 2169861]⟩,
⟨48940,94191242027,14610160894,0,0,0,0,[87740788, 87740788, 87740788, 87740788, 87740788, 87740788, 87740788, 70062265, 99767946, 99767946, 160563714, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 73673678, 137165291, 133283254, 160239786, 175429710],[4535670, 4535670, 4535670, 4535670, 4535670, 4535670, 4535670, 5729263, 3970060, 3970060, 2394629, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 5441831, 2836101, 2921334, 2400022, 2169861]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 127117622, 127117622, 173044389, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 77657806, 137165290, 133283254, 161012543, 175429710],[3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 3406124, 4458516, 3068879, 3068879, 2198665, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 5154939, 2836101, 2921334, 2387156, 2169861]⟩,
⟨50132,93144553019,14523007391,0,0,0,0,[111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 86830657, 123645964, 123645964, 171460142, 106033609, 199808363, 199808363, 199808363, 199808363, 106033609, 106033609, 106033609, 106033609, 77152077, 138517191, 136502014, 160914452, 176523776],[3526811, 3526811, 3526811, 3526811, 3526811, 3526811, 3526811, 4582858, 3166063, 3166063, 2217796, 3720971, 1875471, 1875471, 1875471, 1875471, 3720971, 3720971, 3720971, 3720971, 5189916, 2806419, 2850664, 2388789, 2156649]⟩,
⟨65075,99191060525,27343433906,0,0,0,0,[120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 93089053, 132557855, 132557855, 175526969, 108548598, 202924354, 229802634, 229802634, 229802634, 108548598, 108548598, 108548598, 108548598, 78450305, 143535743, 141736863, 161166255, 176732181],[3253271, 3253271, 3253271, 3253271, 3253271, 3253271, 3253271, 4265591, 2937261, 2937261, 2168686, 3633541, 1837843, 1616543, 1616543, 1616543, 3633541, 3633541, 3633541, 3633541, 5100130, 2696233, 2735728, 2384597, 2154132]⟩]
private theorem success : checkAll pk2_20_4_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_4_4_0 lg mn ≤ 113498210024581897 := by decide +kernel
theorem cert : Cert pk2_20_4_4_0 ![5000000000000,1490000000000,0,0] 113498210024581897 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_4_4_0 113498210024581897 ≤ 116028063235418947 := by decide +kernel
end pk2_20_4_4_0_v

namespace pk2_21_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754334821339,0,0,325131346],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2054144668082,114044607433,9346260608,0],
![0,0,1678449430,540068469],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1268494385990,204968436213,82329039233,1504148535],
![6702797411715,210522316199,0,0],
![0,0,0,0],
![41627048231650,630215529572,44873306738,0],
![17341332898281,216604397860,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1935534388696,114539802398,19697976808,451345212]
  | some i => match i.val with
    | 1 => ![440573235201,117264895795,19727991497,406453776]
    | 3 => ![440573235201,117264895795,19727991497,406453924]
    | 4 => ![440573235201,117264895795,19727991497,406453924]
    | 5 => ![1873930529157,114003092920,19697976808,456042760]
    | 7 => ![1890047086403,114003092920,19697976808,451529008]
    | 9 => ![1726548419612,114003092920,21659689884,497318467]
    | 10 => ![2050676544082,116208541302,20521026292,422739933]
    | 12 => ![1986969705724,115285243870,23140234217,429013398]
    | 13 => ![1944667877127,114008667038,19697976808,451345212]
    | 15 => ![1968427132980,115016512015,19697976808,451345212]
    | 16 => ![2228278405916,119071273324,23163854989,378898341]
    | 17 => ![2124629256155,117280330988,21261054256,398779233]
    | 18 => ![2448588944904,123432901313,26740406915,342200780]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,117235978969,19722182203,135946600,2862858,100334165,3946129,[80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 158467783, 97998933, 207533203, 207533203, 207533203, 207533203, 97998933, 97998933, 97998933, 97998933, 70336738, 137165290, 133283254, 159592557, 175429710],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 2429526, 4044827, 1799897, 1799897, 1799897, 1799897, 4044827, 4044827, 4044827, 4044827, 5707418, 2836101, 2921334, 2410798, 2169861]⟩,
⟨66736,117235978969,19722182203,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998932, 207533203, 207533203, 207533203, 170456466, 97998933, 97998933, 97998933, 97998933, 70336738, 137165290, 133283254, 159592557, 175429710],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 2429526, 4044827, 1799897, 1799897, 1799897, 2229916, 4044827, 4044827, 4044827, 4044827, 5707418, 2836101, 2921334, 2410798, 2169861]⟩,
⟨66736,117235978969,19722182203,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998933, 207533203, 207533203, 207533203, 207533203, 97998933, 97998933, 97998933, 97998933, 70336738, 137165290, 133283254, 159592557, 175429710],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 2429526, 4044827, 1799897, 1799897, 1799897, 1799897, 4044827, 4044827, 4044827, 4044827, 5707418, 2836101, 2921334, 2410798, 2169861]⟩,
⟨53888,113974958739,12086937594,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 191586108, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 80908897, 137165290, 133283254, 161643121, 175429710],[3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 1974761, 3566215, 1799897, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 4934987, 2836101, 2921334, 2376657, 2169861]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 170456466, 110485302, 207533203, 207533203, 207533203, 202924354, 110485302, 110485302, 110485302, 110485302, 81159827, 137165290, 133283254, 161691791, 175429710],[3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 2229916, 3566215, 1799897, 1799897, 1799897, 1837843, 3566215, 3566215, 3566215, 3566215, 4920066, 2836101, 2921334, 2375847, 2169861]⟩,
⟨53272,113974958739,13144901788,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 184397763, 114034434, 220786988, 220786988, 170456466, 220786988, 114034434, 114034434, 114034434, 114034434, 78614206, 137165290, 135596415, 161198045, 176758492],[3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 2061565, 3442835, 1690772, 1690772, 2229916, 1690772, 3442835, 3442835, 3442835, 3442835, 5088794, 2836101, 2870547, 2384067, 2153815]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619600, 138619600, 138619601, 138619601, 200206639, 113445200, 213093011, 213093011, 213093011, 213093011, 113445200, 113445200, 113445200, 113445200, 83660776, 138163897, 134253598, 162176872, 176343990],[2804171, 2804171, 2804171, 2804171, 2804170, 2804170, 2804171, 2804171, 2804170, 2804170, 1870662, 3463319, 1754120, 1754120, 1754120, 1754120, 3463319, 3463319, 3463319, 3463319, 4771350, 2814176, 2900030, 2367770, 2158820]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 170456466, 121889339, 230788266, 230788266, 230788266, 230788266, 121889339, 121889339, 121889339, 121889339, 82668879, 138229210, 137341921, 161984485, 177409389],[2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2229916, 3215238, 1608428, 1608428, 1608428, 1608428, 3215238, 3215238, 3215238, 3215238, 4830332, 2812742, 2832223, 2370973, 2145955]⟩,
⟨46746,113980531520,7958377465,0,0,0,0,[127806085, 127806085, 127806085, 127806085, 127806085, 127806085, 127806085, 127806085, 127806085, 127806085, 170456466, 110485302, 207533203, 202924354, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 82010256, 137165290, 133283254, 161856739, 175429710],[3049606, 3049606, 3049606, 3049606, 3049606, 3049606, 3049606, 3049606, 3049606, 3049606, 2229916, 3566215, 1799897, 1837843, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 4869496, 2836101, 2921334, 2373100, 2169861]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 133059793, 133059793, 196195050, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 82380181, 137165290, 133283254, 161928489, 175429710],[2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 1919104, 3566215, 1799897, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 4847499, 2836101, 2921334, 2371906, 2169861]⟩,
⟨48940,119041923072,9440945461,0,0,0,0,[150624957, 150624957, 150624957, 150624957, 150624957, 150624957, 150624957, 150624957, 150624957, 150624957, 208868910, 122950643, 230947828, 202924354, 230947828, 230947828, 122950643, 122950643, 122950643, 122950643, 86425979, 141370830, 137369769, 162713207, 178012516],[2560108, 2560108, 2560108, 2560108, 2560108, 2560108, 2560108, 2560108, 2560108, 2560108, 1788899, 3185528, 1607114, 1837843, 1607114, 1607114, 3185528, 3185528, 3185528, 3185528, 4606921, 2743765, 2831612, 2358840, 2138671]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618592, 143618592, 143618593, 143618593, 170456466, 116106534, 218092003, 218092003, 218092003, 202924354, 116106534, 116106534, 116106534, 116106534, 84812197, 139061774, 135126063, 162400200, 177166046],[2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2229916, 3377120, 1712961, 1712961, 1712961, 1837843, 3377120, 3377120, 3377120, 3377120, 4702883, 2794462, 2880874, 2364052, 2148893]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 219614242, 135812850, 250671240, 255107921, 255107921, 202924354, 135812850, 135812850, 135812850, 135812850, 89856145, 144990077, 141586389, 163378518, 178563160],[2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 1700428, 2865795, 1444722, 1421993, 1421993, 1837843, 2865795, 2865795, 2865795, 2865795, 4428848, 2664301, 2739032, 2347763, 2132022]⟩,
⟨57995,114511539438,19353456226,0,0,0,0,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 194590757, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 81868052, 137165290, 133283254, 161829157, 175429710],[2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 1938477, 3566215, 1799897, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 4877952, 2836101, 2921334, 2373559, 2169861]⟩]
private theorem success : checkAll pk2_21_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_0_0_0 lg mn ≤ 120053835061325523 := by decide +kernel
theorem cert : Cert pk2_21_0_0_0 ![5000000000000,1490000000000,0,0] 120053835061325523 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_0_0_0 120053835061325523 ≤ 122500698459114783 := by decide +kernel
end pk2_21_0_0_0_v

namespace pk2_21_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754334821339,0,0,325131346],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2054144668082,114044607433,9346260608,0],
![0,0,1678449430,540068469],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1268494385990,204968436213,79044146312,1576254107],
![4975917666357,174974440789,0,0],
![0,0,0,0],
![41617322543063,678934025573,43020861768,0],
![16794677047302,203433777269,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1935534585468,114539802398,19697977334,451345212]
  | some i => match i.val with
    | 1 => ![440573468957,117264895795,19727991497,406453924]
    | 3 => ![440573468957,117264895795,19727991497,406453924]
    | 4 => ![440573468957,117264895795,19727991497,406453776]
    | 5 => ![1873930394790,114003092920,19697977334,456042760]
    | 7 => ![1890046952035,114003092920,19697977334,451529008]
    | 9 => ![1726548253272,114003092920,21659676198,497318467]
    | 10 => ![2050676409715,116208541302,20521025918,422739933]
    | 12 => ![1986969539384,115285243870,23140220532,429013398]
    | 13 => ![1944667742760,114008667038,19697977334,451345212]
    | 15 => ![1968426998613,115016512015,19697977334,451345212]
    | 16 => ![2271772275640,119932345807,22733147352,371653483]
    | 17 => ![2124629121787,117280330988,21261054782,398779442]
    | 18 => ![2448589101496,123432901313,26740393230,342200780]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,117235978969,19722182203,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998932, 207533203, 207533203, 207533203, 207533203, 97998932, 97998932, 97998932, 97998932, 70336738, 133179726, 129410489, 154348225, 169722927],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 2429526, 4044827, 1799897, 1799897, 1799897, 1799897, 4044827, 4044827, 4044827, 4044827, 5707418, 2923607, 3006364, 2498116, 2242129]⟩,
⟨66736,117235978969,19722182203,135946601,2862858,100334165,3946129,[80772199, 80772199, 80772199, 80772199, 80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 158467783, 97998932, 207533203, 207533203, 207533203, 170456466, 97998932, 97998932, 97998932, 97998932, 70336738, 133179726, 129410489, 154348225, 169722927],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 2429526, 4044827, 1799897, 1799897, 1799897, 2229916, 4044827, 4044827, 4044827, 4044827, 5707418, 2923607, 3006364, 2498116, 2242129]⟩,
⟨66736,117235978969,19722182203,135946601,2862858,100334165,3946129,[80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 158467783, 97998933, 207533203, 207533203, 207533203, 207533203, 97998932, 97998933, 97998933, 97998933, 70336738, 133179727, 129410489, 154348225, 169722927],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 2429526, 4044827, 1799897, 1799897, 1799897, 1799897, 4044827, 4044827, 4044827, 4044827, 5707418, 2923607, 3006364, 2498116, 2242129]⟩,
⟨53888,113974958739,12086937594,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 191586108, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 80908897, 133179726, 129410489, 156398788, 169722927],[3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 1974761, 3566215, 1799897, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 4934987, 2923607, 3006364, 2463974, 2242129]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 170456466, 110485302, 207533203, 207533203, 207533203, 202924354, 110485302, 110485302, 110485302, 110485302, 81159827, 133179726, 129410489, 156447458, 169722927],[3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 2229916, 3566215, 1799897, 1799897, 1799897, 1837843, 3566215, 3566215, 3566215, 3566215, 4920066, 2923607, 3006364, 2463164, 2242129]⟩,
⟨53272,113974958739,13144901788,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 184397763, 114034434, 220786988, 220786988, 170456466, 220786988, 114034434, 114034434, 114034434, 114034434, 78614206, 133179726, 131723650, 155953712, 171051708],[3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 2061565, 3442835, 1690772, 1690772, 2229916, 1690772, 3442835, 3442835, 3442835, 3442835, 5088794, 2923607, 2955577, 2471385, 2222728]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 200206639, 113445200, 213093011, 213093011, 213093011, 213093011, 113445200, 113445200, 113445200, 113445200, 83660776, 134178333, 130380833, 156932539, 170637206],[2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 1870662, 3463319, 1754120, 1754120, 1754120, 1754120, 3463319, 3463319, 3463319, 3463319, 4771350, 2901682, 2985059, 2455087, 2227734]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 170456466, 121889339, 230788266, 230788266, 230788266, 230788266, 121889339, 121889339, 121889339, 121889339, 82668879, 134072584, 133469156, 156740152, 171702605],[2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2229916, 3215238, 1608428, 1608428, 1608428, 1608428, 3215238, 3215238, 3215238, 3215238, 4830332, 2904004, 2917253, 2458291, 2214868]⟩,
⟨46746,113980531520,7958377465,0,0,0,0,[127806085, 127806085, 127806085, 127806085, 127806085, 127806085, 127806085, 127806085, 127806085, 127806085, 170456466, 110485302, 207533203, 202924354, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 82010256, 133179726, 129410489, 156612406, 169722927],[3049606, 3049606, 3049606, 3049606, 3049606, 3049606, 3049606, 3049606, 3049606, 3049606, 2229916, 3566215, 1799897, 1837843, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 4869496, 2923607, 3006364, 2460417, 2242129]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 133059792, 196195050, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 82380181, 133179726, 129410489, 156684156, 169722927],[2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 1919104, 3566215, 1799897, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 4847499, 2923607, 3006364, 2459223, 2242129]⟩,
⟨48940,119902788947,9261875875,0,0,0,0,[153565004, 153565004, 153565004, 153565004, 153565004, 153565004, 153565004, 153565004, 153565004, 153565004, 210990253, 121401746, 228038414, 228038414, 228038414, 228038414, 121401746, 121401746, 121401746, 121401746, 87103162, 136862701, 132989229, 157600220, 172414441],[2511156, 2511156, 2511156, 2511156, 2511156, 2511156, 2511156, 2511156, 2511156, 2511156, 1771433, 3228887, 1631068, 1631068, 1631068, 1631068, 3228887, 3228887, 3228887, 3228887, 4567869, 2842745, 2927790, 2443971, 2206272]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618593, 143618593, 143618593, 143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618592, 170456466, 116106534, 218092003, 218092003, 218092003, 202924354, 116106534, 116106534, 116106534, 116106534, 84812197, 135076210, 131253298, 157155867, 171459263],[2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2229916, 3377120, 1712961, 1712961, 1712961, 1837843, 3377120, 3377120, 3377120, 3377120, 4702883, 2881969, 2965904, 2451369, 2217807]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 219614242, 135812850, 250671240, 250671240, 250671240, 202924354, 135812850, 135812850, 135812850, 135812850, 89856145, 139746406, 137713624, 158134185, 172856377],[2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 1700428, 2865795, 1444722, 1444722, 1444722, 1837843, 2865795, 2865795, 2865795, 2865795, 4428848, 2779431, 2824062, 2435080, 2200935]⟩,
⟨57995,114511539438,19353456226,0,0,0,0,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 194590757, 110485303, 207533203, 207533203, 207533203, 207533203, 110485303, 110485303, 110485303, 110485303, 81868052, 133179726, 129410489, 156584825, 169722927],[2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 2975058, 1938477, 3566215, 1799897, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 4877952, 2923607, 3006364, 2460877, 2242129]⟩]
private theorem success : checkAll pk2_21_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_16_0_0 lg mn ≤ 117977873309570700 := by decide +kernel
theorem cert : Cert pk2_21_16_0_0 ![5000000000000,1490000000000,0,0] 117977873309570700 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_16_0_0 117977873309570700 ≤ 120424736707359960 := by decide +kernel
end pk2_21_16_0_0_v

namespace pk2_21_17_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754334821338,0,0,325131346],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2054144668082,114484270598,10925485934,542845463],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1268494385990,204968436213,0,1435310225],
![4975917666356,175187349980,79044146312,0],
![0,0,0,140344923],
![41617322543063,678721116381,20591479257,0],
![16794677047302,203646686461,22429382513,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1812878544722,113350520563,19797201436,473140862]
  | some i => match i.val with
    | 1 => ![440573468959,116825232630,19827215600,406453924]
    | 3 => ![440573468959,116825232630,19827215600,406453924]
    | 4 => ![440573468959,116825232630,19827215600,406453924]
    | 5 => ![1873930394791,113866803464,19797201436,456042760]
    | 7 => ![1890046952036,114003092920,19797201436,451529008]
    | 9 => ![1726548253273,113350520563,21720951676,497318467]
    | 10 => ![2050676409716,116208541302,20521026412,423411522]
    | 12 => ![1986969539385,115285243870,23140220091,429013398]
    | 13 => ![2458259738304,114092518720,19797201436,448568218]
    | 15 => ![1968426998614,115016512015,19797201436,448568218]
    | 16 => ![2274414509625,119984655936,22759588199,371213373]
    | 17 => ![2124629121788,117280330988,21261054376,398779593]
    | 18 => ![2448589101497,123432901313,26839617333,342200780]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116796421298,19821382498,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998932, 207533203, 207533203, 207533203, 207533203, 97998932, 97998932, 97998932, 97998932, 70336738, 133179726, 129410489, 154348225, 169722927],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 2429526, 4044827, 1799897, 1799897, 1799897, 1799897, 4044827, 4044827, 4044827, 4044827, 5707418, 2923607, 3006364, 2498116, 2242129]⟩,
⟨66736,116796421298,19821382498,135946601,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998932, 207533203, 207533203, 207533203, 202924354, 97998932, 97998932, 97998932, 97998932, 70336738, 133179726, 129410489, 154348225, 169722927],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 2429526, 4044827, 1799897, 1799897, 1799897, 1837843, 4044827, 4044827, 4044827, 4044827, 5707418, 2923607, 3006364, 2498116, 2242129]⟩,
⟨66736,116796421298,19821382498,135946601,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998932, 207533203, 207533203, 202924354, 170456466, 97998933, 97998933, 97998933, 97998933, 70336738, 133179726, 129410489, 154348225, 169722927],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 2429526, 4044827, 1799897, 1799897, 1837843, 2229916, 4044827, 4044827, 4044827, 4044827, 5707418, 2923607, 3006364, 2498116, 2242129]⟩,
⟨53888,113838701985,12117164022,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 191586108, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 80908897, 133179726, 129410489, 156398788, 169722927],[3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 1974761, 3566215, 1799897, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 4934987, 2923607, 3006364, 2463974, 2242129]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761529, 127761529, 127761529, 127761529, 192372173, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 81159827, 133179726, 129410489, 156447458, 169722927],[3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 1965268, 3566215, 1799897, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 4920066, 2923607, 3006364, 2463164, 2242129]⟩,
⟨53272,113322542962,13282439455,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 184397763, 114034434, 220530643, 220530643, 220530643, 220530643, 114034434, 114034434, 114034434, 114034434, 78614206, 133179727, 131678910, 155953712, 171051708],[3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 2061565, 3442835, 1692883, 1692883, 1692883, 1692883, 3442835, 3442835, 3442835, 3442835, 5088794, 2923607, 2956559, 2471385, 2222728]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619601, 138619600, 138619600, 138619600, 170456466, 113088365, 212422739, 212422739, 212422739, 212422739, 113088365, 113088365, 113088365, 113088365, 83660776, 134057944, 130263851, 156932539, 170526984],[2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804170, 2804171, 2804171, 2804171, 2229916, 3475724, 1759639, 1759639, 1759639, 1759639, 3475724, 3475724, 3475724, 3475724, 4771350, 2904325, 2987628, 2455087, 2229065]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 197099425, 121889339, 230117994, 230117994, 230117994, 230117994, 121889339, 121889339, 121889339, 121889339, 82668879, 134527019, 133352174, 156740152, 171702605],[2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 1908184, 3215238, 1613946, 1613946, 1613946, 1613946, 3215238, 3215238, 3215238, 3215238, 4830332, 2894027, 2919821, 2458291, 2214868]⟩,
⟨46746,114064363082,7940304199,0,0,0,0,[128476358, 128476358, 128476358, 128476358, 128476358, 128476358, 128476358, 128476358, 128476358, 128476358, 207533203, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 90006714, 133179726, 129410489, 158163390, 169722927],[3030843, 3030843, 3030843, 3030843, 3030843, 3030843, 3030843, 3030843, 3030843, 3030843, 1799897, 3566215, 1799897, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 4421244, 2923607, 3006364, 2434594, 2242129]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 170456466, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 82380181, 133179726, 129410489, 156684156, 169722927],[2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2229916, 3566215, 1799897, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 4847499, 2923607, 3006364, 2459223, 2242129]⟩,
⟨48940,119955086525,9250997402,0,0,0,0,[153743612, 153743612, 153743612, 153743612, 153743612, 153743612, 153743612, 153743612, 153743612, 153743612, 211119124, 121139996, 227546750, 227546750, 227546750, 227546750, 121139996, 121139996, 121139996, 121139996, 87144301, 136774393, 132903419, 157608199, 172421045],[2508182, 2508182, 2508182, 2508182, 2508182, 2508182, 2508182, 2508182, 2508182, 2508182, 1770372, 3236214, 1635116, 1635116, 1635116, 1635116, 3236214, 3236214, 3236214, 3236214, 4565791, 2844684, 2929674, 2443838, 2206192]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 203813581, 115749699, 217421731, 217421731, 217421731, 217421731, 115749699, 115749699, 115749699, 115749699, 84812197, 134955821, 131136317, 157155867, 171349040],[2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 1830522, 3387109, 1718480, 1718480, 1718480, 1718480, 3387109, 3387109, 3387109, 3387109, 4702883, 2884612, 2968472, 2451369, 2219138]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 219614242, 135812850, 255107921, 255107921, 255107921, 255107921, 135812850, 135812850, 135812850, 135812850, 89856145, 140200840, 137713624, 158134185, 172856377],[2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 1700428, 2865795, 1421993, 1421993, 1421993, 1421993, 2865795, 2865795, 2865795, 2865795, 4428848, 2769453, 2824062, 2435080, 2200935]⟩,
⟨51867,113322542962,15135133252,0,0,0,0,[122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 170456466, 110485302, 202924354, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 79958338, 133179726, 129410489, 156214419, 169722927],[3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 2229916, 3566215, 1837843, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 4995833, 2923607, 3006364, 2467044, 2242129]⟩]
private theorem success : checkAll pk2_21_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_17_0_0 lg mn ≤ 117066848644306879 := by decide +kernel
theorem cert : Cert pk2_21_17_0_0 ![5000000000000,1490000000000,0,0] 117066848644306879 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_17_0_0 117066848644306879 ≤ 119441881311254775 := by decide +kernel
end pk2_21_17_0_0_v

namespace pk2_21_17_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754334821338,0,0,325131346],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2054144668082,30091737965,8564749453,0],
![0,84392532634,2360736482,542845463],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1268494385990,380155786192,79044146312,374527884],
![4975917666356,0,0,1201127264],
![0,0,0,0],
![39529346870543,694556570336,36843609258,0],
![16137207159945,187811232507,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1812878560703,113350520563,19797201461,473140862]
  | some i => match i.val with
    | 1 => ![440573480004,116825232630,19827215600,406453924]
    | 3 => ![440573480004,116825232630,19827215600,406453924]
    | 4 => ![440573480004,116825232630,19827215600,406453924]
    | 5 => ![1873930410772,113866803464,19797201461,456042760]
    | 7 => ![1890046968017,114003092920,19797201461,451529008]
    | 9 => ![1726548264318,113350520563,20993391378,497319057]
    | 10 => ![2050676425697,116208541302,20521026437,423411522]
    | 12 => ![1986969550430,115285243870,23140203952,429013398]
    | 13 => ![2458259754285,114092518720,19797201461,448568218]
    | 15 => ![1968427014595,115016512015,19797201461,448568218]
    | 16 => ![2263064997438,119759968465,22871973332,373103787]
    | 17 => ![2124629137769,117280330988,21261054401,398779594]
    | 18 => ![2448589112542,123432901313,26839601194,342200780]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116796421298,19821382498,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998932, 207533203, 207533203, 207533203, 202924354, 97998932, 97998932, 97998932, 97998932, 70336738, 133179726, 129410489, 148042798, 162860960],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 2429526, 4044827, 1799897, 1799897, 1799897, 1837843, 4044827, 4044827, 4044827, 4044827, 5707418, 2923607, 3006364, 2603100, 2356380]⟩,
⟨66736,116796421298,19821382498,135946601,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998933, 207533203, 207533203, 207533203, 207533203, 97998933, 97998933, 97998933, 97998933, 70336738, 133179726, 129410489, 148042798, 162860960],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 2429526, 4044827, 1799897, 1799897, 1799897, 1799897, 4044827, 4044827, 4044827, 4044827, 5707418, 2923607, 3006364, 2603100, 2356380]⟩,
⟨66736,116796421298,19821382498,135946601,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998932, 207533203, 207533203, 207533203, 207533203, 97998933, 97998933, 97998933, 97998933, 70336738, 133179726, 129410489, 148042798, 162860960],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 2429526, 4044827, 1799897, 1799897, 1799897, 1799897, 4044827, 4044827, 4044827, 4044827, 5707418, 2923607, 3006364, 2603100, 2356380]⟩,
⟨53888,113838701985,12117164022,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672093, 126672092, 126672092, 126672092, 126672092, 191586108, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 80908897, 133179726, 129410489, 150093361, 162860960],[3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 1974761, 3566215, 1799897, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 4934987, 2923607, 3006364, 2568959, 2356380]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 191586108, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 81159827, 133179726, 129410489, 150142031, 162860960],[3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 1974761, 3566215, 1799897, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 4920066, 2923607, 3006364, 2568148, 2356380]⟩,
⟨53272,113322542962,13282439455,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 184397763, 114034434, 215613633, 215613633, 215613633, 215613633, 114034434, 114034434, 114034434, 114034434, 78614206, 133179726, 130820753, 149648285, 164189741],[3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 2061565, 3442835, 1733367, 1733367, 1733367, 1733367, 3442835, 3442835, 3442835, 3442835, 5088794, 2923607, 2975401, 2576369, 2334256]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 170456466, 113088365, 202924354, 212422739, 212422739, 212422739, 113088365, 113088365, 113088365, 113088365, 83660776, 134057944, 130263851, 150627112, 163665017],[2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2229916, 3475724, 1837843, 1759639, 1759639, 1759639, 3475724, 3475724, 3475724, 3475724, 4771350, 2904325, 2987628, 2560072, 2342993]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 197099425, 121889339, 230117994, 230117994, 202924354, 230117994, 121889339, 121889339, 121889339, 121889339, 82668879, 134527019, 133352174, 150434725, 164840638],[2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 1908184, 3215238, 1613946, 1613946, 1837843, 1613946, 3215238, 3215238, 3215238, 3215238, 4830332, 2894027, 2919821, 2563275, 2323419]⟩,
⟨46746,114064363082,7940304199,0,0,0,0,[128476358, 128476358, 128476358, 128476358, 128476358, 128476358, 128476358, 128476358, 128476358, 128476358, 170456466, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 90006714, 133179726, 129410489, 151857963, 162860960],[3030843, 3030843, 3030843, 3030843, 3030843, 3030843, 3030843, 3030843, 3030843, 3030843, 2229916, 3566215, 1799897, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 4421244, 2923607, 3006364, 2539578, 2356380]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 133059793, 133059792, 133059792, 191586108, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 82380181, 133179726, 129410489, 150378729, 162860960],[2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 1974761, 3566215, 1799897, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 4847499, 2923607, 3006364, 2564207, 2356380]⟩,
⟨48940,119730452966,9297723657,0,0,0,0,[152976438, 152976438, 152976438, 152976438, 152976438, 152976438, 152976438, 152976438, 152976438, 152976438, 170456466, 121544164, 228305930, 228305930, 228305930, 228305930, 121544164, 121544164, 121544164, 121544164, 86967597, 136910750, 133035918, 151268499, 165530711],[2520956, 2520956, 2520956, 2520956, 2520956, 2520956, 2520956, 2520956, 2520956, 2520956, 2229916, 3224900, 1628866, 1628866, 1628866, 1628866, 3224900, 3224900, 3224900, 3224900, 4574715, 2841690, 2926765, 2549393, 2311929]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 170456466, 115749699, 217421731, 217421731, 217421731, 217421731, 115749699, 115749699, 115749699, 115749699, 84812197, 134955821, 131136317, 150850440, 164487073],[2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2229916, 3387109, 1718480, 1718480, 1718480, 1718480, 3387109, 3387109, 3387109, 3387109, 4702883, 2884612, 2968472, 2556353, 2329306]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 219614242, 135812850, 255107921, 202924354, 202924354, 255107921, 135812850, 135812850, 135812850, 135812850, 89856145, 140200840, 137713624, 151828758, 165994410],[2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 1700428, 2865795, 1421993, 1837843, 1837843, 1421993, 2865795, 2865795, 2865795, 2865795, 4428848, 2769453, 2824062, 2540064, 2304209]⟩,
⟨51867,113322542962,15135133252,0,0,0,0,[122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 188608388, 110485302, 202924354, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 79958338, 133179726, 129410489, 149908992, 162860960],[3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 2010719, 3566215, 1837843, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 4995833, 2923607, 3006364, 2572028, 2356380]⟩]
private theorem success : checkAll pk2_21_17_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_17_16_0 lg mn ≤ 115108657785704391 := by decide +kernel
theorem cert : Cert pk2_21_17_16_0 ![5000000000000,1490000000000,0,0] 115108657785704391 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_17_16_0 115108657785704391 ≤ 117483690452652287 := by decide +kernel
end pk2_21_17_16_0_v

namespace pk2_21_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![754334821338,0,0,325131346],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2054144668082,114484270598,10925485934,542845463],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1268494385990,204968436213,0,1503549575],
![6702797411715,210735225391,82329039233,0],
![0,0,0,0],
![41627048231650,630002620380,21628953512,0],
![17341332898281,216817307052,23244353227,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1812878347949,113350520563,19797200911,473140862]
  | some i => match i.val with
    | 1 => ![440573235202,116825232630,19827215600,406453924]
    | 3 => ![440573235202,116825232630,19827215600,406453924]
    | 4 => ![440573235202,116825232630,19827215600,406453924]
    | 5 => ![1873930529157,113866803464,19797200911,456042760]
    | 7 => ![1890047086403,114003092920,19797200911,451529008]
    | 9 => ![1726548419612,113350520563,21720965361,497318467]
    | 10 => ![2050676544082,116208541302,20521025887,423411522]
    | 12 => ![1986969705724,115285243870,23140233776,429013398]
    | 13 => ![2458259541531,114092518720,19797200911,448568218]
    | 15 => ![1968427132980,115016512015,19797200911,448568218]
    | 16 => ![2274414275868,119984655936,22759598718,371213373]
    | 17 => ![2124629256155,117280330988,21261054751,398779385]
    | 18 => ![2448588944904,123432901313,26839631018,342200780]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116796421298,19821382498,135946600,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998932, 207533203, 207533203, 207533203, 207533203, 97998932, 97998932, 97998932, 97998932, 70336738, 137165290, 133283254, 159592557, 175429710],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 2429526, 4044827, 1799897, 1799897, 1799897, 1799897, 4044827, 4044827, 4044827, 4044827, 5707418, 2836101, 2921334, 2410798, 2169861]⟩,
⟨66736,116796421298,19821382498,135946601,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998933, 207533203, 207533203, 207533203, 202924354, 97998933, 97998933, 97998933, 97998933, 70336739, 137165290, 133283254, 159592557, 175429710],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 2429526, 4044827, 1799897, 1799897, 1799897, 1837843, 4044827, 4044827, 4044827, 4044827, 5707418, 2836101, 2921334, 2410798, 2169861]⟩,
⟨66736,116796421298,19821382498,135946601,2862858,100334165,3946129,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998933, 207533203, 207533203, 207533203, 202924354, 97998932, 97998933, 97998933, 97998933, 70336738, 137165290, 133283254, 159592557, 175429710],[4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 4943116, 2429526, 4044827, 1799897, 1799897, 1799897, 1837843, 4044827, 4044827, 4044827, 4044827, 5707418, 2836101, 2921334, 2410798, 2169861]⟩,
⟨53888,113838701985,12117164022,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672093, 191586108, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 80908897, 137165290, 133283254, 161643121, 175429710],[3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 3081351, 1974761, 3566215, 1799897, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 4934987, 2836101, 2921334, 2376657, 2169861]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 192372173, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 81159827, 137165290, 133283254, 161691791, 175429710],[3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 3050853, 1965268, 3566215, 1799897, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 4920066, 2836101, 2921334, 2375847, 2169861]⟩,
⟨53272,113322542962,13282439455,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 184397763, 114034434, 220530643, 220530643, 220530643, 220530643, 114034434, 114034434, 114034434, 114034434, 78614206, 137165291, 135551675, 161198045, 176758492],[3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 3360240, 2061565, 3442835, 1692883, 1692883, 1692883, 1692883, 3442835, 3442835, 3442835, 3442835, 5088794, 2836101, 2871529, 2384067, 2153815]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619601, 138619601, 170456466, 113088365, 212422739, 212422739, 212422739, 212422739, 113088365, 113088365, 113088365, 113088365, 83660776, 138043508, 134136616, 162176872, 176233767],[2804171, 2804171, 2804171, 2804171, 2804171, 2804171, 2804170, 2804170, 2804170, 2804170, 2229916, 3475724, 1759639, 1759639, 1759639, 1759639, 3475724, 3475724, 3475724, 3475724, 4771350, 2816819, 2902598, 2367770, 2160151]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 197099425, 121889339, 230117994, 230117994, 202924354, 230117994, 121889339, 121889339, 121889339, 121889339, 82668879, 138770710, 137224939, 161984485, 177409389],[2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 2898721, 1908184, 3215238, 1613946, 1613946, 1837843, 1613946, 3215238, 3215238, 3215238, 3215238, 4830332, 2800853, 2834791, 2370973, 2145955]⟩,
⟨46746,114064363082,7940304199,0,0,0,0,[128476358, 128476358, 128476358, 128476358, 128476358, 128476358, 128476358, 128476358, 128476358, 128476358, 207533203, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 90006714, 137165290, 133283254, 163407722, 175429710],[3030843, 3030843, 3030843, 3030843, 3030843, 3030843, 3030843, 3030843, 3030843, 3030843, 1799897, 3566215, 1799897, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 4421244, 2836101, 2921334, 2347277, 2169861]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 196195050, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 82380181, 137165290, 133283254, 161928489, 175429710],[2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 2926241, 1919104, 3566215, 1799897, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 4847499, 2836101, 2921334, 2371906, 2169861]⟩,
⟨48940,119955086525,9250997402,0,0,0,0,[153743612, 153743612, 153743612, 153743612, 153743612, 153743612, 153743612, 153743612, 153743612, 153743612, 211119124, 121139996, 227546750, 227546750, 227546750, 227546750, 121139996, 121139996, 121139996, 121139996, 87144301, 140759957, 136776184, 162852532, 178127828],[2508182, 2508182, 2508182, 2508182, 2508182, 2508182, 2508182, 2508182, 2508182, 2508182, 1770372, 3236214, 1635116, 1635116, 1635116, 1635116, 3236214, 3236214, 3236214, 3236214, 4565791, 2757177, 2844644, 2356520, 2137279]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 203813581, 115749699, 217421731, 217421731, 217421731, 217421731, 115749699, 115749699, 115749699, 115749699, 84812197, 138941385, 135009082, 162400200, 177055824],[2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 2694413, 1830522, 3387109, 1718480, 1718480, 1718480, 1718480, 3387109, 3387109, 3387109, 3387109, 4702883, 2797105, 2883442, 2364052, 2150224]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 219614242, 135812850, 250671240, 255107921, 250671240, 202924354, 135812850, 135812850, 135812850, 135812850, 89856145, 145531577, 141586389, 163378518, 178563160],[2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 2312152, 1700428, 2865795, 1444722, 1421993, 1444722, 1837843, 2865795, 2865795, 2865795, 2865795, 4428848, 2652412, 2739032, 2347763, 2132022]⟩,
⟨51867,113322542962,15135133252,0,0,0,0,[122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 170456466, 110485303, 202924354, 207533203, 207533203, 207533203, 110485303, 110485303, 110485303, 110485303, 79958338, 137165290, 133283254, 161458751, 175429710],[3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 3196879, 2229916, 3566215, 1837843, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 4995833, 2836101, 2921334, 2379727, 2169861]⟩]
private theorem success : checkAll pk2_21_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_1_0_0 lg mn ≤ 119142810637874158 := by decide +kernel
theorem cert : Cert pk2_21_1_0_0 ![5000000000000,1490000000000,0,0] 119142810637874158 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_1_0_0 119142810637874158 ≤ 121517843304822054 := by decide +kernel
end pk2_21_1_0_0_v

namespace pk2_21_20_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487435088939,0,0,378911291],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,803813435,0,68137968],
![0,0,0,0],
![0,0,0,0],
![2267123062665,39231398823,10821239068,502075379],
![0,82125978921,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1347164212362,379542875730,0,1388158777],
![4975917666356,0,80109103476,0],
![0,0,0,139040263],
![41617322543063,882367802841,43020861768,0],
![16794677047302,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1496612754449,117167588986,18863204717,476617772]
  | some i => match i.val with
    | 1 => ![440573141268,121082151245,18866505302,406453803]
    | 3 => ![415824980404,121082151245,18866505302,430989624]
    | 4 => ![415824980404,121082151245,18866505302,430989624]
    | 5 => ![1429690464133,106286510445,18836491139,499165210]
    | 7 => ![1449139939988,106286510445,18836491139,492612270]
    | 9 => ![1330170143648,106286510445,18836491139,539711695]
    | 10 => ![1564668535118,106286510445,18836491139,458212962]
    | 12 => ![1401768082559,106286510445,21483042249,509755375]
    | 13 => ![1850920711916,106286510445,18836491139,458212962]
    | 15 => ![1485833502930,106286510445,18836491139,480249528]
    | 16 => ![1651897621335,108116103781,19886586801,428949534]
    | 17 => ![1604993373317,107028750909,19321936218,441344473]
    | 18 => ![1736811673727,109914493087,22760368045,406507706]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2862858,100334165,3946129,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 155837848, 96372540, 200339273, 200339273, 200339273, 200339273, 96372540, 96372540, 96372540, 96372540, 70722064, 133179726, 129410489, 154422962, 169722927],[5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5764089, 5306492, 5306492, 2473314, 4113567, 1869060, 1869060, 1869060, 1869060, 4113567, 4113567, 4113567, 4113567, 5676750, 2923607, 3006364, 2496871, 2242129]⟩,
⟨66736,121052318498,18860902715,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 154630777, 95626068, 200339273, 200339273, 200339273, 200339273, 95626068, 95626068, 95626068, 95626068, 70336738, 133179726, 129410489, 154348225, 169722927],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 2493411, 4145116, 1869060, 1869060, 1869060, 1869060, 4145116, 4145116, 4145116, 4145116, 5707418, 2923607, 3006364, 2498116, 2242129]⟩,
⟨66736,121052318498,18860902715,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 154630777, 95626068, 200339273, 200339273, 200339273, 200339273, 95626068, 95626068, 95626068, 95626068, 70336738, 133179726, 129410489, 154348225, 169722927],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 2493411, 4145116, 1869060, 1869060, 1869060, 1869060, 4145116, 4145116, 4145116, 4145116, 5707418, 2923607, 3006364, 2498116, 2242129]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 170456466, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 78533092, 133179726, 129410489, 155937980, 169722927],[3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3676658, 3372718, 3372718, 2229916, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 5094404, 2923607, 3006364, 2471647, 2242129]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 108768140, 117845422, 117845422, 181255279, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 78835914, 133179726, 129410489, 155996715, 169722927],[3328442, 3328442, 3328442, 3328442, 3328442, 3328442, 3328442, 3625909, 3328442, 3328442, 2099513, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 5073461, 2923607, 3006364, 2470669, 2242129]⟩,
⟨53272,106260227800,14771266645,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 175452703, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 76983593, 133179726, 129410489, 155637441, 169722927],[3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3967073, 3646679, 3646679, 2169583, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 5201569, 2923607, 3006364, 2476650, 2242129]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 110767627, 127240336, 127240336, 186890028, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 80634660, 133179726, 129410489, 156345597, 169722927],[3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3556400, 3065443, 3065443, 2031469, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 4951294, 2923607, 3006364, 2464860, 2242129]⟩,
⟨51784,106260227800,12176495281,0,0,0,0,[113993085, 113993085, 113993085, 113993085, 113993085, 113993085, 113993085, 105212537, 113993085, 113993085, 178944779, 110662224, 218219330, 218219330, 218219330, 218219330, 110662224, 110662224, 110662224, 110662224, 78098347, 133179726, 132531065, 155853657, 170968898],[3444273, 3444273, 3444273, 3444273, 3444273, 3444273, 3444273, 3749514, 3444273, 3444273, 2127414, 3560065, 1711913, 1711913, 1711913, 1711913, 3560065, 3560065, 3560065, 3560065, 5124471, 2923607, 2937849, 2473051, 2223728]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 110767627, 127240336, 127240336, 200339273, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 85091513, 133179726, 129410489, 157210043, 169722927],[3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3556400, 3065443, 3065443, 1869060, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 4686274, 2923607, 3006364, 2450467, 2242129]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 110767627, 120829392, 120829392, 183044962, 106655440, 200339273, 200339273, 170456466, 200339273, 106655440, 106655440, 106655440, 106655440, 79407223, 133179726, 129410489, 156107525, 169722927],[3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3556400, 3244909, 3244909, 2077901, 3699354, 1869060, 1869060, 2229916, 1869060, 3699354, 3699354, 3699354, 3699354, 5033948, 2923607, 3006364, 2468824, 2242129]⟩,
⟨48940,108089382139,11719194637,0,0,0,0,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 191144490, 110431857, 207432812, 207432812, 207432812, 207432812, 110431857, 110431857, 110431857, 110431857, 81992786, 134453809, 130648512, 156609018, 170889420],[2898267, 2898267, 2898267, 2898267, 2898267, 2898267, 2898267, 3156529, 2898267, 2898267, 1980094, 3568073, 1800723, 1800723, 1800723, 1800723, 3568073, 3568073, 3568073, 3568073, 4870535, 2895634, 2979182, 2460474, 2224688]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519584, 117621765, 130519585, 130519585, 170456466, 108401227, 203618521, 203618521, 203618521, 202924354, 108401227, 108401227, 108401227, 108401227, 81262503, 133696604, 129982811, 156467373, 170262181],[2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 3334703, 2982013, 2982013, 2229916, 3638664, 1832128, 1832128, 1832128, 1837843, 3638664, 3638664, 3638664, 3638664, 4913961, 2912259, 2993798, 2462832, 2233151]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 195286040, 120767914, 226847837, 226847837, 226847837, 226847837, 120767914, 120767914, 120767914, 120767914, 83314867, 135706161, 134036984, 156865447, 171806306],[2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2985519, 2746656, 2746656, 1930081, 3246630, 1640871, 1640871, 1640871, 1640871, 3246630, 3246630, 3246630, 3246630, 4791919, 2868137, 2904786, 2456204, 2213616]⟩,
⟨57995,117138695508,18857591365,0,0,0,0,[121705977, 121705977, 121705977, 121705977, 121705977, 121705977, 121705977, 112331328, 121705977, 121705977, 183570708, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 79575054, 133179726, 129410489, 156140077, 169722927],[3220371, 3220371, 3220371, 3220371, 3220371, 3220371, 3220371, 3502041, 3220371, 3220371, 2071552, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 5022341, 2923607, 3006364, 2468282, 2242129]⟩]
private theorem success : checkAll pk2_21_20_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_20_0_0 lg mn ≤ 112855957142576032 := by decide +kernel
theorem cert : Cert pk2_21_20_0_0 ![5000000000000,1490000000000,0,0] 112855957142576032 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_20_0_0 112855957142576032 ≤ 115302820540365292 := by decide +kernel
end pk2_21_20_0_0_v

namespace pk2_21_20_16_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![487435088939,0,0,378911291],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,803813435,0,68137968],
![0,0,0,0],
![0,0,0,0],
![2267123062665,121357377744,8830273034,0],
![0,0,1990966035,502075379],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1347164212362,193034597017,80109103476,355439360],
![4975917666356,186508278714,0,1032719417],
![0,0,0,139040263],
![39529346870543,882367802841,13896339932,0],
![16137207159945,0,22947269327,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1496612770430,117167588986,18863204717,476617772]
  | some i => match i.val with
    | 1 => ![440573157249,121082151245,18866505302,406453803]
    | 3 => ![415824991449,121082151245,18866505302,430989624]
    | 4 => ![415824991449,121082151245,18866505302,430989624]
    | 5 => ![1429690480114,106286510445,18836491164,499165210]
    | 7 => ![1449139955968,106286510445,18836491164,492612270]
    | 9 => ![1330170159628,106286510445,18836491164,539711695]
    | 10 => ![1564668551098,106286510445,18836491164,458212962]
    | 12 => ![1401768093603,106286510445,19958134193,509755375]
    | 13 => ![1564668551098,106286510445,18836491164,458212962]
    | 15 => ![1485833518911,106286510445,18836491164,480249528]
    | 16 => ![1651897637316,108116103781,19886586826,428949534]
    | 17 => ![1604993389297,107028750909,19321936243,441344473]
    | 18 => ![1736811684771,109914493087,22760351907,406508383]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2862858,100334165,3946129,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 155837848, 96372540, 200339273, 200339273, 200339273, 200339273, 96372540, 96372540, 96372540, 96372540, 70722064, 133179726, 129410489, 148117535, 162860960],[5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5306492, 5764089, 5306492, 5306492, 2473314, 4113567, 1869060, 1869060, 1869060, 1869060, 4113567, 4113567, 4113567, 4113567, 5676750, 2923607, 3006364, 2601856, 2356380]⟩,
⟨66736,121052318498,18860902715,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 154630777, 95626068, 200339273, 200339273, 200339273, 200339273, 95626068, 95626068, 95626068, 95626068, 70336738, 133179726, 129410489, 148042798, 162860960],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 2493411, 4145116, 1869060, 1869060, 1869060, 1869060, 4145116, 4145116, 4145116, 4145116, 5707418, 2923607, 3006364, 2603100, 2356380]⟩,
⟨66736,121052318498,18860902715,128310011,3035499,94698049,4184339,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 154630777, 95626068, 200339273, 200339273, 200339273, 200339273, 95626068, 95626068, 95626068, 95626068, 70336738, 133179726, 129410489, 148042798, 162860960],[5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5459321, 5932663, 5459321, 5459321, 2493411, 4145116, 1869060, 1869060, 1869060, 1869060, 4145116, 4145116, 4145116, 4145116, 5707418, 2923607, 3006364, 2603100, 2356380]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 180306660, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 78533092, 133179726, 129410489, 149632553, 162860960],[3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3372718, 3676658, 3372718, 3372718, 2110968, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 5094404, 2923607, 3006364, 2576631, 2356380]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 108768140, 117845422, 117845422, 181255279, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 78835914, 133179726, 129410489, 149691288, 162860960],[3328442, 3328442, 3328442, 3328442, 3328442, 3328442, 3328442, 3625909, 3328442, 3328442, 2099513, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 5073461, 2923607, 3006364, 2575653, 2356380]⟩,
⟨53272,106260227800,14771266645,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 175452703, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 76983593, 133179726, 129410489, 149332014, 162860960],[3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3646679, 3967073, 3646679, 3646679, 2169583, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 5201569, 2923607, 3006364, 2581635, 2356380]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 110767627, 127240336, 127240336, 186890028, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 80634660, 133179726, 129410489, 150040170, 162860960],[3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3556400, 3065443, 3065443, 2031469, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 4951294, 2923607, 3006364, 2569844, 2356380]⟩,
⟨51784,106260227800,12176495281,0,0,0,0,[113993085, 113993085, 113993085, 113993085, 113993085, 113993085, 113993085, 105212537, 113993085, 113993085, 178944779, 110662224, 207916124, 207916124, 207916124, 207916124, 110662224, 110662224, 110662224, 110662224, 78098347, 133179726, 130732864, 149548230, 164106931],[3444273, 3444273, 3444273, 3444273, 3444273, 3444273, 3444273, 3749514, 3444273, 3444273, 2127414, 3560065, 1796744, 1796744, 1796744, 1796744, 3560065, 3560065, 3560065, 3560065, 5124471, 2923607, 2977330, 2578035, 2335635]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 110767627, 127240336, 127240336, 186890028, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 80634660, 133179726, 129410489, 150040170, 162860960],[3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3065443, 3556400, 3065443, 3065443, 2031469, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 4951294, 2923607, 3006364, 2569844, 2356380]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 110767627, 120829392, 120829392, 183044962, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 79407223, 133179726, 129410489, 149802098, 162860960],[3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3244909, 3556400, 3244909, 3244909, 2077901, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 5033948, 2923607, 3006364, 2573808, 2356380]⟩,
⟨48940,108089382139,11719194637,0,0,0,0,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 191144490, 110431857, 207432812, 207432812, 207432812, 207432812, 110431857, 110431857, 110431857, 110431857, 81992786, 134453809, 130648512, 150303591, 164027453],[2898267, 2898267, 2898267, 2898267, 2898267, 2898267, 2898267, 3156529, 2898267, 2898267, 1980094, 3568073, 1800723, 1800723, 1800723, 1800723, 3568073, 3568073, 3568073, 3568073, 4870535, 2895634, 2979182, 2565458, 2336958]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519584, 117621765, 130519585, 130519585, 188856808, 108401227, 203618521, 202924354, 203618521, 203618521, 108401227, 108401227, 108401227, 108401227, 81262503, 133696604, 129982811, 150161946, 163400214],[2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 2982013, 3334703, 2982013, 2982013, 2007719, 3638664, 1832128, 1837843, 1832128, 1832128, 3638664, 3638664, 3638664, 3638664, 4913961, 2912259, 2993798, 2567817, 2347402]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 195286040, 120767914, 226847837, 226847837, 226847837, 226847837, 120767914, 120767914, 120767914, 120767914, 83314867, 135706161, 134036984, 150560020, 164944339],[2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2746656, 2985519, 2746656, 2746656, 1930081, 3246630, 1640871, 1640871, 1640871, 1640871, 3246630, 3246630, 3246630, 3246630, 4791919, 2868137, 2904786, 2561189, 2321692]⟩,
⟨57995,117138695508,18857591365,0,0,0,0,[121705977, 121705977, 121705977, 121705977, 121705977, 121705977, 121705977, 112331328, 121705977, 121705977, 183570708, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 79575054, 133179726, 129410489, 149834650, 162860960],[3220371, 3220371, 3220371, 3220371, 3220371, 3220371, 3220371, 3502041, 3220371, 3220371, 2071552, 3699354, 1869060, 1869060, 1869060, 1869060, 3699354, 3699354, 3699354, 3699354, 5022341, 2923607, 3006364, 2573266, 2356380]⟩]
private theorem success : checkAll pk2_21_20_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_20_16_0 lg mn ≤ 110897766295076622 := by decide +kernel
theorem cert : Cert pk2_21_20_16_0 ![5000000000000,1490000000000,0,0] 110897766295076622 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_20_16_0 110897766295076622 ≤ 113344629692865882 := by decide +kernel
end pk2_21_20_16_0_v
end
end Band78A1.Early80

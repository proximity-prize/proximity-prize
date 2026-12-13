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
  | none => ![942322180354,93905638151,26433436000,461681277]
  | some i => match i.val with
    | 1 => ![440467429084,123991851784,18198754439,406356056]
    | 3 => ![415725206353,123991851784,18198754439,431201335]
    | 4 => ![415725206353,123991851784,18198754439,431201335]
    | 5 => ![757043957365,89938221759,18168747475,812622837]
    | 7 => ![983962413165,89813273745,18168747475,812622837]
    | 9 => ![731274909085,90034817401,18192989717,812622837]
    | 10 => ![828644180354,91955334325,20540937468,666393199]
    | 12 => ![689532180354,89929817711,20121338539,689733493]
    | 13 => ![1057877848305,89813273745,18168747475,812622837]
    | 15 => ![856235492445,89813273745,18168747475,812622837]
    | 16 => ![666032252765,91978322335,18168747475,812622837]
    | 17 => ![835221790005,89970624470,18168747475,812622837]
    | 18 => ![683193780354,90482363959,20679959387,660625103]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123991071781,18197678727,135946600,2862185,100334165,3945200,[61257872, 61257872, 61257872, 61257872, 61257872, 67478977, 67478977, 53275960, 75864421, 75864421, 62445033, 75623200, 136839670, 136839670, 136839670, 136839670, 75623200, 75623200, 75623200, 75623200, 60738826, 103705392, 101170876, 154422962, 169722927],[6581953, 6581953, 6581953, 6581953, 6581953, 5960029, 5960029, 7599007, 5277729, 5277729, 6453795, 5294408, 2842581, 2842581, 2842581, 2842581, 5294408, 5294408, 5294408, 5294408, 6641769, 3802749, 3909845, 2496284, 2241602]⟩,
⟨66736,123991071781,18197678727,128310011,3034785,94698049,4183354,[58203236, 58203236, 58203236, 58203236, 58203236, 64833846, 64833846, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 101170876, 154348225, 169722927],[6936273, 6936273, 6936273, 6936273, 6936273, 6208657, 6208657, 7881696, 5476707, 5476707, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3817419, 3909845, 2497528, 2241602]⟩,
⟨66736,123991071781,18197678727,128310011,3034785,94698049,4183354,[58203236, 58203236, 58203236, 58203236, 58203236, 64833847, 64833847, 51418412, 73219290, 73219290, 61237961, 74161393, 134194540, 134194540, 134194540, 134194540, 74161393, 74161393, 74161393, 74161393, 60353500, 103358206, 101170876, 154348225, 169722927],[6936273, 6936273, 6936273, 6936273, 6936273, 6208656, 6208656, 7881696, 5476707, 5476707, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3817419, 3909845, 2497528, 2241602]⟩,
⟨53888,89937441756,17419284519,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 91163937, 91163937, 72859649, 103751393, 103751393, 75170896, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64801225, 104117601, 101170876, 155210900, 169722927],[4245750, 4245750, 4245750, 4245750, 4245750, 4361779, 4361779, 5505324, 3800805, 3800805, 5325683, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6212004, 3786686, 3909845, 2483168, 2241602]⟩,
⟨49888,89812493742,15239754978,0,0,0,0,[121476764, 121476764, 121476764, 121476764, 121476764, 89292033, 89292034, 89895557, 122759093, 122759093, 86241160, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 68335117, 104082791, 101170876, 155896330, 169722927],[3226028, 3226028, 3226028, 3226028, 3226028, 4456285, 4456285, 4425815, 3190139, 3190139, 4616824, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5882352, 3787896, 3909845, 2471758, 2241602]⟩,
⟨53272,90034037398,18191957015,0,0,0,0,[90280799, 90280799, 90280799, 90280799, 90280799, 92611081, 92611082, 70925037, 100996525, 100996525, 73913747, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64399913, 104117601, 101170876, 155133062, 169722927],[4406366, 4406366, 4406366, 4406366, 4406366, 4288718, 4288718, 5659263, 3917212, 3917212, 5421448, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6253186, 3786686, 3909845, 2484463, 2241602]⟩,
⟨58946,91954554322,20539891112,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 103020427, 103020427, 78235023, 111405870, 111405870, 78663919, 86322514, 162146343, 162146343, 162146343, 162146343, 86322514, 86322514, 86322514, 86322514, 65916281, 106964169, 103936882, 155427175, 170615920],[3862064, 3862064, 3862064, 3862064, 3862064, 3831692, 3831692, 5113815, 3533381, 3533381, 5084159, 4611988, 2367721, 2367721, 2367721, 2367721, 4611988, 4611988, 4611988, 4611988, 6101812, 3687753, 3792967, 2479568, 2227466]⟩,
⟨51784,89736163545,15863366021,0,0,0,0,[85127338, 85127338, 85127338, 85127338, 85127338, 88148495, 88148496, 67791176, 96533939, 96533939, 71877303, 84910107, 157509189, 157509189, 157509189, 157509189, 84910107, 84910107, 84910107, 84910107, 63749832, 103936882, 103473852, 155006973, 170268140],[4683041, 4683041, 4683041, 4683041, 4683041, 4514019, 4514018, 5931704, 4105779, 4105779, 5583490, 4695955, 2444911, 2444911, 2444911, 2444911, 4695955, 4695955, 4695955, 4695955, 6319897, 3792967, 3812533, 2486562, 2232526]⟩,
⟨46746,89812493742,13168770468,0,0,0,0,[130602161, 130602161, 130602161, 130602161, 130602161, 89292034, 89292034, 95444785, 122759093, 122759093, 89847157, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 69486237, 104082791, 101170876, 156119599, 169722927],[2979499, 2979499, 2979499, 2979499, 2979499, 4456285, 4456285, 4151801, 3190139, 3190139, 4428259, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5777912, 3787896, 3909845, 2468042, 2241602]⟩,
⟨49416,89812493742,15047726493,0,0,0,0,[105708013, 105708013, 105708013, 105708013, 105708013, 89292034, 89292034, 80306451, 114355562, 114355562, 80009973, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66345974, 104082791, 101170876, 155510518, 169722927],[3731411, 3731411, 3731411, 3731411, 3731411, 4456285, 4456285, 4970587, 3430864, 3430864, 4991087, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6062826, 3787896, 3909845, 2478180, 2241602]⟩,
⟨48940,90661880330,15344307010,0,0,0,0,[82226155, 82226155, 82226155, 82226155, 82226155, 85636245, 85636245, 66026943, 94021689, 94021689, 70730870, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 63383863, 104117601, 101170876, 154935990, 169722927],[4855515, 4855515, 4855515, 4855515, 4855515, 4652786, 4652786, 6091771, 4217501, 4217501, 5674713, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6357453, 3786686, 3909845, 2487744, 2241602]⟩,
⟨54848,89969844467,17972730659,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 91649377, 91649378, 78728841, 112109062, 112109062, 78984811, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 66018718, 104117601, 101170876, 155447044, 169722927],[3827750, 3827750, 3827750, 3827750, 3827750, 4337271, 4337271, 5079670, 3508942, 3508942, 5061971, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6092518, 3786686, 3909845, 2479237, 2241602]⟩,
⟨50132,89736163545,15266405801,0,0,0,0,[84344815, 84344815, 84344815, 84344815, 84344815, 87470877, 87470877, 67315318, 95856321, 95856321, 71568081, 86671542, 156831571, 156831571, 156831571, 156831571, 86671542, 86671542, 86671542, 86671542, 63651121, 103936882, 104132603, 154987827, 170252294],[4729562, 4729562, 4729562, 4729562, 4729562, 4548229, 4548229, 5974878, 4134412, 4134412, 5608095, 4591238, 2456190, 2456190, 2456190, 2456190, 4591238, 4591238, 4591238, 4591238, 6330027, 3792967, 3786165, 2486881, 2232790]⟩,
⟨63174,93904858148,26432328163,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 115173299, 115173299, 86769405, 123558743, 123558743, 84209726, 101981033, 184533992, 184533992, 184533992, 184533992, 101981033, 101981033, 101981033, 101981033, 67686635, 109965498, 110882785, 155770551, 170900115],[3369903, 3369903, 3369903, 3369903, 3369903, 3402443, 3402443, 4585420, 3167759, 3167759, 4737593, 3875612, 2059435, 2059435, 2059435, 2059435, 3875612, 3875612, 3875612, 3875612, 5941189, 3583442, 3551561, 2473852, 2224035]⟩]
private theorem success : checkAll pk1_30_30_14_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_14_0 lg mn ≤ 103732067358620052 := by decide +kernel
theorem cert : Cert pk1_30_30_14_0 ![5000000000000,1490000000000,0,0] 103732067358620052 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_14_0 103732067358620052 ≤ 106166046542754662 := by decide +kernel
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
  | none => ![1448377232245,113625696617,29324408915,382135509]
  | some i => match i.val with
    | 1 => ![440467445062,124543194252,18074326317,406356056]
    | 3 => ![415725217396,125419792927,18074326317,432056320]
    | 4 => ![415725217396,125419792927,18074326317,432056320]
    | 5 => ![1071753444445,102705240120,18044319381,625764302]
    | 7 => ![1233910605165,102705240120,18044319381,625764302]
    | 9 => ![1068516339765,102829820703,18044319381,625764302]
    | 10 => ![1172988943965,103116220754,18070936825,625764302]
    | 12 => ![998335514139,102705240120,18773274381,604782373]
    | 13 => ![1369757765565,102705240120,18044319381,625764302]
    | 15 => ![1108680207905,102705240120,18044319381,625764302]
    | 16 => ![1122452966025,103319961528,18044319381,625764302]
    | 17 => ![1197915444545,102783017966,18044319381,625764302]
    | 18 => ![1137818714139,103459591617,22810149760,511192069]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124542414249,18073250605,135946600,2862185,100334165,3945200,[67220893, 67220893, 67220893, 67220893, 67220893, 75466498, 75466498, 69653538, 75466498, 75466498, 92126086, 84348781, 153603424, 153603424, 153603424, 153603424, 84348781, 84348781, 84348781, 84348781, 64796372, 115463910, 112196064, 148117535, 162860960],[5983445, 5983445, 5983445, 5983445, 5983445, 5305243, 5305243, 5762733, 5305243, 5305243, 4313204, 4729326, 2509926, 2509926, 2509926, 2509926, 4729326, 4729326, 4729326, 4729326, 6212502, 3394310, 3505918, 2601243, 2355825]⟩,
⟨66736,124542414249,18073250605,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463910, 112196064, 148042798, 162860960],[6207840, 6207840, 6207840, 6207840, 6207840, 5458036, 5458036, 5931267, 5458036, 5458036, 4374145, 4795028, 2543427, 2543427, 2543427, 2543427, 4795028, 4795028, 4795028, 4795028, 6252044, 3394310, 3505918, 2602487, 2355825]⟩,
⟨66736,124542414249,18073250605,128310011,3034785,94698049,4183354,[64841801, 64841801, 64841801, 64841801, 64841801, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463910, 112196064, 148042798, 162860960],[6207840, 6207840, 6207840, 6207840, 6207840, 5458036, 5458036, 5931267, 5458036, 5458036, 4374145, 4795028, 2543427, 2543427, 2543427, 2543427, 4795028, 4795028, 4795028, 4795028, 6252044, 3394310, 3505918, 2602487, 2355825]⟩,
⟨53888,102704460117,14587121316,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 104400062, 104400062, 97630684, 104400062, 104400062, 110306180, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 70599892, 115463911, 112196064, 149243179, 162860960],[3830309, 3830309, 3830309, 3830309, 3830309, 3776869, 3776869, 4059436, 3776869, 3776869, 3571601, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5685135, 3394310, 3505918, 2582506, 2355825]⟩,
⟨49888,102704460117,12446734469,0,0,0,0,[118645210, 118645210, 118645210, 118645210, 118645210, 104400062, 104400062, 109804656, 104400062, 104400062, 118217065, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 73125235, 115463910, 112196064, 149732991, 162860960],[3305275, 3305275, 3305275, 3305275, 3305275, 3776869, 3776869, 3589032, 3776869, 3776869, 3317257, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5484191, 3394310, 3505918, 2574353, 2355825]⟩,
⟨53272,102829040700,15494605172,0,0,0,0,[102741905, 102741905, 102741905, 102741905, 102741905, 105515182, 105515183, 97387662, 105515183, 105515183, 110148260, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 70549480, 115463911, 112196064, 149233401, 162860960],[3843461, 3843461, 3843461, 3843461, 3843461, 3738113, 3738113, 4069705, 3738113, 3738113, 3577090, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5689147, 3394310, 3505918, 2582669, 2355825]⟩,
⟨58946,103115440751,18069890469,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 108078747, 108078748, 105230963, 108078748, 108078748, 115244990, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72176477, 115463911, 112196064, 149548971, 162860960],[3485367, 3485367, 3485367, 3485367, 3485367, 3649016, 3649016, 3747991, 3649016, 3649016, 3400437, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5559685, 3394310, 3505918, 2577416, 2355825]⟩,
⟨51784,102704460117,12969862798,0,0,0,0,[95993731, 95993731, 95993731, 95993731, 95993731, 99806624, 99806624, 92118817, 99806624, 99806624, 106724462, 95976096, 177943551, 177943551, 177943551, 177943551, 95976096, 95976096, 95976096, 95976096, 69456522, 115463910, 113055681, 149021412, 163670910],[4128605, 4128605, 4128605, 4128605, 4128605, 3967491, 3967491, 4313571, 3967491, 3967491, 3696084, 4129351, 2139001, 2139001, 2139001, 2139001, 4129351, 4129351, 4129351, 4129351, 5780608, 3394310, 3476042, 2586197, 2342343]⟩,
⟨46746,102704460117,10389388376,0,0,0,0,[131707428, 131707428, 131707428, 131707428, 131707428, 104400062, 104400062, 120003385, 104400062, 104400062, 124844398, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 75240837, 115463910, 112196064, 150143331, 162860960],[2955237, 2955237, 2955237, 2955237, 2955237, 3776869, 3776869, 3267263, 3776869, 3776869, 3131777, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5320847, 3394310, 3505918, 2567522, 2355825]⟩,
⟨49416,102704460117,12270808535,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 104400062, 104400062, 100402980, 104400062, 104400062, 112107673, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 71174971, 115463910, 112196064, 149354720, 162860960],[3700277, 3700277, 3700277, 3700277, 3700277, 3776869, 3776869, 3942292, 3776869, 3776869, 3508990, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5639376, 3394310, 3505918, 2580649, 2355825]⟩,
⟨48940,103319181525,12711448917,0,0,0,0,[107928138, 107928138, 107928138, 107928138, 107928138, 109902430, 109902430, 101436972, 109902430, 109902430, 112779581, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 71389460, 115463911, 112196064, 149396322, 162860960],[3654250, 3654250, 3654250, 3654250, 3654250, 3585633, 3585633, 3898601, 3585633, 3585633, 3485637, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5622308, 3394310, 3505918, 2579957, 2355825]⟩,
⟨54848,102782237963,15118408326,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 105096251, 105096252, 107102304, 105096252, 105096252, 116461024, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72564664, 115463910, 112196064, 149624264, 162860960],[3402140, 3402140, 3402140, 3402140, 3402140, 3752673, 3752673, 3682952, 3752673, 3752673, 3366404, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5528796, 3394310, 3505918, 2576162, 2355825]⟩,
⟨50132,103458811614,12273380846,0,0,0,0,[109405579, 109405579, 109405579, 109405579, 109405579, 111152258, 111152258, 102590530, 111152258, 111152258, 113529185, 103945026, 189289184, 189289184, 189289184, 189289184, 103945026, 103945026, 103945026, 103945026, 71628752, 116214157, 117816558, 149442735, 164019618],[3602902, 3602902, 3602902, 3602902, 3602902, 3542195, 3542195, 3849857, 3542195, 3542195, 3459585, 3792684, 2002026, 2002026, 2002026, 2002026, 3792684, 3792684, 3792684, 3792684, 5603268, 3373313, 3328466, 2579184, 2336539]⟩,
⟨72374,113624916614,29323250478,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 136413246, 136413246, 125905739, 136413246, 136413246, 128679863, 117816680, 214550172, 214550172, 214550172, 214550172, 117816680, 117816680, 117816680, 117816680, 76465209, 126324936, 125458923, 150380809, 164796014],[2789300, 2789300, 2789300, 2789300, 2789300, 2851941, 2851941, 3102074, 2851941, 2851941, 3024434, 3328463, 1741713, 1741713, 1741713, 1741713, 3328463, 3328463, 3328463, 3328463, 5236188, 3090341, 3114579, 2563569, 2323615]⟩]
private theorem success : checkAll pk1_30_30_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_16_0 lg mn ≤ 113481569010337128 := by decide +kernel
theorem cert : Cert pk1_30_30_16_0 ![5000000000000,1490000000000,0,0] 113481569010337128 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_16_0 113481569010337128 ≤ 116023388064533838 := by decide +kernel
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
  | none => ![1448377232246,114615705847,29135073080,382135489]
  | some i => match i.val with
    | 1 => ![440467445063,124543194252,18074326317,406356056]
    | 3 => ![415725217397,124543194252,18074326317,432056320]
    | 4 => ![415725217397,124543194252,18074326317,432056320]
    | 5 => ![1071753444446,102705240120,18044319380,660272939]
    | 7 => ![1233910605166,102705240120,18044319380,660272939]
    | 9 => ![1068516339766,102829820703,18044319380,660272939]
    | 10 => ![1172988943966,103116220754,18070936825,660272939]
    | 12 => ![998335514140,102705240120,19757686191,660270055]
    | 13 => ![1376326989146,102705240120,18044319380,660272939]
    | 15 => ![1108680207906,102705240120,18044319380,660272939]
    | 16 => ![1122452966026,103319961528,18044319380,660272939]
    | 17 => ![1197915444546,102783017966,18044319380,660272939]
    | 18 => ![1133514714140,103627883527,22857501855,566070675]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124542414249,18073250605,135946600,2862185,100334165,3945200,[67220893, 67220893, 67220893, 67220893, 67220893, 75466498, 75466498, 69653538, 75466498, 75466498, 64753350, 78418656, 107964386, 107964386, 107964386, 107964386, 78418656, 78418656, 78418656, 78418656, 60738826, 103358206, 100432974, 148117535, 162860960],[5983445, 5983445, 5983445, 5983445, 5983445, 5305243, 5305243, 5762733, 5305243, 5305243, 6216917, 5101118, 3652991, 3652991, 3652991, 3652991, 5101118, 5101118, 5101118, 5101118, 6641769, 3817419, 3941025, 2601243, 2355825]⟩,
⟨66736,124542414249,18073250605,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358206, 100432974, 148042798, 162860960],[6207840, 6207840, 6207840, 6207840, 6207840, 5458036, 5458036, 5931267, 5458036, 5458036, 6340786, 5202194, 3722938, 3722938, 3722938, 3722938, 5202194, 5202194, 5202194, 5202194, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,124542414249,18073250605,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358206, 100432974, 148042798, 162860960],[6207840, 6207840, 6207840, 6207840, 6207840, 5458036, 5458036, 5931267, 5458036, 5458036, 6340786, 5202194, 3722938, 3722938, 3722938, 3722938, 5202194, 5202194, 5202194, 5202194, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨53888,102704460117,14587121316,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 104400062, 104400062, 97630684, 104400062, 104400062, 82933445, 87986220, 138276375, 138276375, 138276375, 138276375, 87986220, 87986220, 87986220, 87986220, 66542346, 103358207, 100432974, 149243179, 162860960],[3830309, 3830309, 3830309, 3830309, 3830309, 3776869, 3776869, 4059436, 3776869, 3776869, 4813467, 4522211, 2811045, 2811045, 2811045, 2811045, 4522211, 4522211, 4522211, 4522211, 6045009, 3817419, 3941025, 2582506, 2355825]⟩,
⟨49888,102704460117,12446734469,0,0,0,0,[118645210, 118645210, 118645210, 118645210, 118645210, 104400063, 104400063, 109804656, 104400063, 104400063, 90844330, 87986220, 151466330, 151466330, 151466330, 151466330, 87986220, 87986220, 87986220, 87986220, 69067689, 103358207, 100432974, 149732991, 162860960],[3305275, 3305275, 3305275, 3305275, 3305275, 3776869, 3776869, 3589032, 3776869, 3776869, 4377915, 4522211, 2545500, 2545500, 2545500, 2545500, 4522211, 4522211, 4522211, 4522211, 5815886, 3817419, 3941025, 2574353, 2355825]⟩,
⟨53272,102829040700,15494605172,0,0,0,0,[102741905, 102741905, 102741905, 102741905, 102741905, 105515182, 105515183, 97387662, 105515183, 105515183, 82775524, 87986220, 138013071, 138013071, 138013071, 138013071, 87986220, 87986220, 87986220, 87986220, 66491934, 103358207, 100432974, 149233401, 162860960],[3843461, 3843461, 3843461, 3843461, 3843461, 3738113, 3738113, 4069705, 3738113, 3738113, 4822855, 4522211, 2816824, 2816824, 2816824, 2816824, 4522211, 4522211, 4522211, 4522211, 6049583, 3817419, 3941025, 2582669, 2355825]⟩,
⟨58946,103115440751,18069890469,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 108078747, 108078748, 105230963, 108078748, 108078748, 87872255, 87986220, 146510938, 146510938, 146510938, 146510938, 87986220, 87986220, 87986220, 87986220, 68118931, 103358207, 100432974, 149548971, 162860960],[3485367, 3485367, 3485367, 3485367, 3485367, 3649016, 3649016, 3747991, 3649016, 3649016, 4527965, 4522211, 2630290, 2630290, 2630290, 2630290, 4522211, 4522211, 4522211, 4522211, 5901967, 3817419, 3941025, 2577416, 2355825]⟩,
⟨51784,102704460117,12969862798,0,0,0,0,[95993731, 95993731, 95993731, 95993731, 95993731, 99806624, 99806624, 92118817, 99806624, 99806624, 79351726, 87986220, 132304513, 132304513, 132304513, 132304513, 87986220, 87986220, 87986220, 87986220, 65398976, 103949432, 102453865, 149021412, 163670910],[4128605, 4128605, 4128605, 4128605, 4128605, 3967491, 3967491, 4313571, 3967491, 3967491, 5036601, 4522211, 2942131, 2942131, 2942131, 2942131, 4522211, 4522211, 4522211, 4522211, 6150663, 3792531, 3855632, 2586197, 2342343]⟩,
⟨46746,102704460117,10389388376,0,0,0,0,[131707428, 131707428, 131707428, 131707428, 131707428, 104400063, 104400063, 120496567, 104400063, 104400063, 97792142, 87986221, 163050538, 163050538, 163050538, 163050538, 87986221, 87986220, 87986220, 87986220, 71285596, 103358207, 100432974, 150163174, 162860960],[2955237, 2955237, 2955237, 2955237, 2955237, 3776869, 3776869, 3253461, 3776869, 3776869, 4052613, 4522211, 2352670, 2352670, 2352670, 2352670, 4522211, 4522211, 4522211, 4522211, 5630573, 3817419, 3941025, 2567192, 2355825]⟩,
⟨49416,102704460117,12270808535,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 104400062, 104400062, 100402980, 104400062, 104400062, 84734937, 87986220, 141280034, 141280034, 141280034, 141280034, 87986220, 87986220, 87986220, 87986220, 67117425, 103358207, 100432974, 149354720, 162860960],[3700277, 3700277, 3700277, 3700277, 3700277, 3776869, 3776869, 3942292, 3776869, 3776869, 4706369, 4522211, 2745112, 2745112, 2745112, 2745112, 4522211, 4522211, 4522211, 4522211, 5992833, 3817419, 3941025, 2580649, 2355825]⟩,
⟨48940,103319181525,12711448917,0,0,0,0,[107928138, 107928138, 107928138, 107928138, 107928138, 109902430, 109902430, 101436972, 109902430, 109902430, 85406846, 87986220, 142400318, 142400318, 142400318, 142400318, 87986220, 87986220, 87986220, 87986220, 67331914, 103358207, 100432974, 149396322, 162860960],[3654250, 3654250, 3654250, 3654250, 3654250, 3585633, 3585633, 3898601, 3585633, 3585633, 4666424, 4522211, 2720521, 2720521, 2720521, 2720521, 4522211, 4522211, 4522211, 4522211, 5973372, 3817419, 3941025, 2579957, 2355825]⟩,
⟨54848,102782237963,15118408326,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 105096251, 105096252, 107102304, 105096252, 105096252, 89088288, 87986220, 148538452, 148538452, 148538452, 148538452, 87986220, 87986220, 87986220, 87986220, 68507118, 103358207, 100432974, 149624264, 162860960],[3402140, 3402140, 3402140, 3402140, 3402140, 3752673, 3752673, 3682952, 3752673, 3752673, 4466572, 4522211, 2594237, 2594237, 2594237, 2594237, 4522211, 4522211, 4522211, 4522211, 5866747, 3817419, 3941025, 2576162, 2355825]⟩,
⟨50132,103627103524,12236674965,0,0,0,0,[108991740, 108991740, 108991740, 108991740, 108991740, 110802175, 110802175, 102267413, 110802175, 110802175, 85946482, 94698049, 143300063, 143300063, 143300063, 143300063, 94698049, 94698049, 94698049, 94698049, 67504179, 105713113, 106109308, 149429735, 164008858],[3617285, 3617285, 3617285, 3617285, 3617285, 3554363, 3554363, 3863511, 3554363, 3554363, 4634343, 4183354, 2700771, 2700771, 2700771, 2700771, 4183354, 4183354, 4183354, 4183354, 5957743, 3731234, 3717464, 2579401, 2336718]⟩,
⟨72374,114614925844,29133914643,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 136413246, 136413246, 125905739, 136413246, 136413246, 101307127, 122686606, 168911134, 168911134, 168911134, 168911134, 122686606, 122686606, 122686606, 122686606, 72407663, 114219232, 113472560, 150380809, 164796014],[2789300, 2789300, 2789300, 2789300, 2789300, 2851941, 2851941, 3102074, 2851941, 2851941, 3904088, 3192168, 2255115, 2255115, 2255115, 2255115, 3192168, 3192168, 3192168, 3192168, 5541289, 3435602, 3461553, 2563569, 2323615]⟩]
private theorem success : checkAll pk1_30_30_24_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_24_0 lg mn ≤ 111134122981235393 := by decide +kernel
theorem cert : Cert pk1_30_30_24_0 ![5000000000000,1490000000000,0,0] 111134122981235393 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_24_0 111134122981235393 ≤ 113675942035432103 := by decide +kernel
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
  | none => ![942322211839,108469003221,23627049746,461681202]
  | some i => match i.val with
    | 1 => ![440467445062,124102328070,18173821920,406356056]
    | 3 => ![415725217396,124102328070,18173821920,431393508]
    | 4 => ![415725217396,124102328070,18173821920,431393508]
    | 5 => ![757044017985,102588107716,18143814982,673008589]
    | 7 => ![1016034904465,102588107716,18143814982,673008589]
    | 9 => ![774835182385,102616351356,18143814982,673008589]
    | 10 => ![828644019485,102666642281,18170432427,673008589]
    | 12 => ![714514395085,102588107716,18143814982,673008589]
    | 13 => ![1061358011645,102588107716,18143814982,673008589]
    | 15 => ![858971763965,102588107716,18143814982,673008589]
    | 16 => ![672098656825,103097167830,18143814982,673008589]
    | 17 => ![835221519565,102597581958,18143814982,673008589]
    | 18 => ![704846611839,102588107716,20575836353,673005706]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124101548067,18172746208,135946600,2862185,100334165,3945200,[61152837, 61152837, 61152837, 61152837, 61152837, 79299382, 79299382, 73191187, 79299382, 79299382, 64753350, 78418656, 107964386, 107964386, 107964386, 107964386, 78418656, 78418656, 78418656, 78418656, 60738826, 103358206, 100432974, 148117535, 162860960],[6594058, 6594058, 6594058, 6594058, 6594058, 5040220, 5040220, 5478943, 5040220, 5040220, 6216917, 5101118, 3652991, 3652991, 3652991, 3652991, 5101118, 5101118, 5101118, 5101118, 6641769, 3817419, 3941025, 2601243, 2355825]⟩,
⟨66736,124101548067,18172746208,128310011,3034785,94698049,4183354,[58098201, 58098201, 58098201, 58098201, 58098201, 77286811, 77286811, 71333638, 77286811, 77286811, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358206, 100432974, 148042798, 162860960],[6949780, 6949780, 6949780, 6949780, 6949780, 5179379, 5179379, 5626750, 5179379, 5179379, 6340786, 5202194, 3722938, 3722938, 3722938, 3722938, 5202194, 5202194, 5202194, 5202194, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,124101548067,18172746208,128310011,3034785,94698049,4183354,[58098201, 58098201, 58098201, 58098201, 58098201, 77286811, 77286811, 71333638, 77286811, 77286811, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956849, 76956849, 76956849, 76956849, 60353500, 103358206, 100432974, 148042798, 162860960],[6949780, 6949780, 6949780, 6949780, 6949780, 5179379, 5179379, 5626750, 5179379, 5179379, 6340786, 5202194, 3722938, 3722938, 3722938, 3722938, 5202194, 5202194, 5202194, 5202194, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨53888,102587327713,14613105306,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 100586637, 100586638, 92838748, 100586637, 100586637, 77520718, 87986220, 129251642, 129251642, 129251642, 129251642, 87986220, 87986220, 87986220, 87986220, 64814475, 103358207, 100432974, 148908043, 162860960],[4245750, 4245750, 4245750, 4245750, 4245750, 3934532, 3934532, 4277224, 3934532, 3934532, 5163205, 4522211, 3009143, 3009143, 3009143, 3009143, 4522211, 4522211, 4522211, 4522211, 6210644, 3817419, 3941025, 2588085, 2355825]⟩,
⟨49888,102587327713,12472110987,0,0,0,0,[125436334, 125436334, 125436334, 125436334, 125436334, 100586637, 100586637, 112282502, 108644954, 108644954, 90155649, 87986220, 150318081, 150318081, 150318081, 150318081, 87986220, 87986220, 87986220, 87986220, 68847845, 103358207, 100432974, 149690351, 162860960],[3115211, 3115211, 3115211, 3115211, 3115211, 3934532, 3934532, 3502914, 3629337, 3629337, 4412684, 4522211, 2564613, 2564613, 2564613, 2564613, 4522211, 4522211, 4522211, 4522211, 5835833, 3817419, 3941025, 2575062, 2355825]⟩,
⟨53272,102615571353,15539607266,0,0,0,0,[95658604, 95658604, 95658604, 95658604, 95658604, 102033781, 102033781, 94174423, 102033781, 102033781, 78388666, 87986220, 130698786, 130698786, 130698786, 130698786, 87986220, 87986220, 87986220, 87986220, 65091544, 103358207, 100432974, 148961783, 162860960],[4142766, 4142766, 4142766, 4142766, 4142766, 3873383, 3873383, 4209790, 3873383, 3873383, 5103191, 4522211, 2977378, 2977378, 2977378, 2977378, 4522211, 4522211, 4522211, 4522211, 6182212, 3817419, 3941025, 2587190, 2355825]⟩,
⟨58946,102665862278,18169386071,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 104054573, 104054574, 98214122, 106410615, 106410615, 81013741, 87986220, 135075619, 135075619, 135075619, 135075619, 87986220, 87986220, 87986220, 87986220, 65929531, 103358207, 100432974, 149124318, 162860960],[3862064, 3862064, 3862064, 3862064, 3862064, 3788877, 3788877, 4034783, 3706992, 3706992, 4927593, 4522211, 2881303, 2881303, 2881303, 2881303, 4522211, 4522211, 4522211, 4522211, 6100610, 3817419, 3941025, 2584485, 2355825]⟩,
⟨51784,102587327713,12995997532,0,0,0,0,[88211587, 88211587, 88211587, 88211587, 88211587, 97127255, 97127255, 89645832, 97127255, 97127255, 75445899, 87986220, 125792260, 125792260, 125792260, 125792260, 87986220, 87986220, 87986220, 87986220, 64152143, 103358207, 100432974, 148779578, 162860960],[4510833, 4510833, 4510833, 4510833, 4510833, 4080708, 4080708, 4438423, 4080708, 4080708, 5306668, 4522211, 3105249, 3105249, 3105249, 3105249, 4522211, 4522211, 4522211, 4522211, 6278612, 3817419, 3941025, 2590223, 2355825]⟩,
⟨46746,102587327713,10414640979,0,0,0,0,[131031796, 131031796, 131031796, 131031796, 131031796, 100586637, 100586637, 115685148, 108644954, 108644954, 92366755, 87986220, 154004696, 154004696, 154004696, 154004696, 87986220, 87986220, 87986220, 87986220, 69553683, 103358207, 100432974, 149827254, 162860960],[2970068, 2970068, 2970068, 2970068, 2970068, 3934532, 3934532, 3388118, 3629337, 3629337, 4301053, 4522211, 2503246, 2503246, 2503246, 2503246, 4522211, 4522211, 4522211, 4522211, 5771792, 3817419, 3941025, 2572783, 2355825]⟩,
⟨49416,102587327713,12296038749,0,0,0,0,[106045839, 106045839, 106045839, 106045839, 106045839, 100586637, 100586637, 100490985, 108644954, 108644954, 82493291, 87986220, 137542498, 137542498, 137542498, 137542498, 87986220, 87986220, 87986220, 87986220, 66401838, 103358207, 100432974, 149215926, 162860960],[3719670, 3719670, 3719670, 3719670, 3719670, 3934532, 3934532, 3938574, 3629337, 3629337, 4839634, 4522211, 2827154, 2827154, 2827154, 2827154, 4522211, 4522211, 4522211, 4522211, 6057757, 3817419, 3941025, 2582960, 2355825]⟩,
⟨48940,103096387827,12757792461,0,0,0,0,[82975087, 82975087, 82975087, 82975087, 82975087, 93677145, 93677145, 86461474, 93677145, 93677145, 73376641, 87986220, 122342150, 122342150, 122342150, 122342150, 87986220, 87986220, 87986220, 87986220, 63491586, 103358207, 100432974, 148651457, 162860960],[4810991, 4810991, 4810991, 4810991, 4810991, 4234896, 4234896, 4603727, 4234896, 4234896, 5464186, 4522211, 3201808, 3201808, 3201808, 3201808, 4522211, 4522211, 4522211, 4522211, 6346398, 3817419, 3941025, 2592356, 2355825]⟩,
⟨54848,102596801955,15159719431,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 101072077, 101072078, 98707940, 106945645, 106945645, 81334634, 87986220, 135610649, 135610649, 135610649, 135610649, 87986220, 87986220, 87986220, 87986220, 66031967, 103358207, 100432974, 149144186, 162860960],[3827750, 3827750, 3827750, 3827750, 3827750, 3914020, 3914020, 4013916, 3688397, 3688397, 4908516, 4522211, 2869559, 2869559, 2869559, 2869559, 4522211, 4522211, 4522211, 4522211, 6091316, 3817419, 3941025, 2584154, 2355825]⟩,
⟨50132,102587327713,12463458814,0,0,0,0,[87018010, 87018010, 87018010, 87018010, 87018010, 96340857, 96340857, 88920008, 96340857, 96340857, 74974245, 87986220, 125005862, 125005862, 125005862, 125005862, 87986220, 87986220, 87986220, 87986220, 64001579, 103949432, 103301335, 148750375, 163446586],[4571093, 4571093, 4571093, 4571093, 4571093, 4113938, 4113938, 4475068, 4113938, 4113938, 5339280, 4522211, 3127258, 3127258, 3127258, 3127258, 4522211, 4522211, 4522211, 4522211, 6294063, 3792531, 3819822, 2590709, 2346077]⟩,
⟨63174,108468223218,23625941909,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 115657237, 115657237, 106748504, 115657237, 115657237, 86559549, 104826754, 144322241, 144322241, 144322241, 144322241, 104826754, 104826754, 104826754, 104826754, 67699885, 109977436, 106864867, 149467694, 164040275],[3369903, 3369903, 3369903, 3369903, 3369903, 3388899, 3388899, 3695249, 3388899, 3388899, 4597896, 3762040, 2678334, 2678334, 2678334, 2678334, 3762040, 3762040, 3762040, 3762040, 5939986, 3583027, 3691205, 2578769, 2336195]⟩]
private theorem success : checkAll pk1_30_30_26_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_26_0 lg mn ≤ 103079770045812835 := by decide +kernel
theorem cert : Cert pk1_30_30_26_0 ![5000000000000,1490000000000,0,0] 103079770045812835 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_26_0 103079770045812835 ≤ 105513749229947445 := by decide +kernel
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
  | none => ![1448377232245,104611552414,31048332761,382137968]
  | some i => match i.val with
    | 1 => ![440467445062,113884925208,20479706770,406356056]
    | 3 => ![415725217396,113884925208,20479706770,433304964]
    | 4 => ![415725217396,113884925208,20479706770,433304964]
    | 5 => ![1071753444445,90719532718,20449699833,775985635]
    | 7 => ![1241332308245,90719532718,20449699833,775985635]
    | 9 => ![1001533963145,90994697664,20449699833,775985635]
    | 10 => ![1172988943965,91514399850,20638520079,764773376]
    | 12 => ![985286862585,91520424577,21890201729,710744752]
    | 13 => ![1373451070925,90719532718,20449699833,775985635]
    | 15 => ![1108680207905,90719532718,20449699833,775985635]
    | 16 => ![1008326983285,92327699700,20449699833,775985635]
    | 17 => ![1197915444545,91823254502,20449699833,775985635]
    | 18 => ![1232252714139,92480070097,23370492185,648194576]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,113884145205,20478631058,135946600,2862185,100334165,3945200,[67220893, 67220893, 67220893, 67220893, 67220893, 74737790, 74737790, 53275960, 75864421, 75864421, 62445033, 75623200, 136839670, 136839670, 136839670, 136839670, 75623200, 75623200, 75623200, 75623200, 60738826, 103358207, 100432974, 148117535, 162860960],[5983445, 5983445, 5983445, 5983445, 5983445, 5355878, 5355878, 7599007, 5277729, 5277729, 6453795, 5294408, 2842581, 2842581, 2842581, 2842581, 5294408, 5294408, 5294408, 5294408, 6641769, 3817419, 3941025, 2601243, 2355825]⟩,
⟨66736,113884145205,20478631058,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 72092659, 72092659, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 100432974, 148042798, 162860960],[6207840, 6207840, 6207840, 6207840, 6207840, 5566354, 5566354, 7881696, 5476707, 5476707, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,113884145205,20478631058,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 72092659, 72092659, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 100432974, 148042798, 162860960],[6207840, 6207840, 6207840, 6207840, 6207840, 5566354, 5566354, 7881696, 5476707, 5476707, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨53888,90718752715,17245962911,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 98492310, 98492310, 81253106, 115703589, 115703589, 80625128, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66542346, 103358206, 100432974, 149243179, 162860960],[3830309, 3830309, 3830309, 3830309, 3830309, 4023028, 4023028, 4913363, 3387602, 3387602, 4950696, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6045009, 3817419, 3941025, 2582506, 2355825]⟩,
⟨49888,90718752715,15043415659,0,0,0,0,[106603833, 106603833, 106603833, 106603833, 106603833, 98492310, 98492310, 93984264, 133832628, 133832628, 88898082, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 69183270, 103358207, 100432974, 149755409, 162860960],[3700277, 3700277, 3700277, 3700277, 3700277, 4023028, 4023028, 4219391, 2908588, 2908588, 4476175, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5805400, 3817419, 3941025, 2573979, 2355825]⟩,
⟨53272,90993917661,17989601866,0,0,0,0,[96301306, 96301306, 96301306, 96301306, 96301306, 100406547, 100406547, 75981388, 108196717, 108196717, 77199463, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65448792, 103358207, 100432974, 149031074, 162860960],[4115609, 4115609, 4115609, 4115609, 4115609, 3942142, 3942142, 5269641, 3644916, 3644916, 5185418, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6145551, 3817419, 3941025, 2586037, 2355825]⟩,
⟨58946,91513619847,20637473723,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 103994052, 103994052, 88853386, 126526309, 126526309, 85563937, 78468666, 147393845, 147393845, 147393845, 147393845, 78468666, 78468666, 78468666, 78468666, 68118931, 103555055, 100624251, 149548971, 163041185],[3485367, 3485367, 3485367, 3485367, 3485367, 3790980, 3790980, 4478431, 3084706, 3084706, 4657085, 5097660, 2613290, 2613290, 2613290, 2613290, 5097660, 5097660, 5097660, 5097660, 5901967, 3809101, 3932943, 2577416, 2352825]⟩,
⟨51784,91519644574,15465433411,0,0,0,0,[94739065, 94739065, 94739065, 94739065, 94739065, 104022218, 104022218, 74761620, 106459780, 106459780, 76406834, 83068047, 156033224, 156033224, 156033224, 156033224, 83068047, 83068047, 83068047, 83068047, 65195766, 105106788, 102132067, 148981998, 163638288],[4181621, 4181621, 4181621, 4181621, 4181621, 3790001, 3790001, 5353982, 3705284, 3705284, 5240224, 4805465, 2469479, 2469479, 2469479, 2469479, 4805465, 4805465, 4805465, 4805465, 6171517, 3752307, 3869230, 2586854, 2342886]⟩,
⟨46746,90718752715,12973389881,0,0,0,0,[106603833, 106603833, 106603833, 106603833, 106603833, 98492310, 98492310, 103903074, 138170933, 138170933, 95343518, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 71240807, 103358207, 100432974, 150154487, 162860960],[3700277, 3700277, 3700277, 3700277, 3700277, 4023028, 4023028, 3794396, 2813359, 2813359, 4156080, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5634137, 3817419, 3941025, 2567336, 2355825]⟩,
⟨49416,90718752715,14852519126,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 98492310, 98492310, 84025403, 119651311, 119651311, 82426620, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 67117425, 103358207, 100432974, 149354720, 162860960],[3700277, 3700277, 3700277, 3700277, 3700277, 4023028, 4023028, 4748551, 3277117, 3277117, 4843598, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5992833, 3817419, 3941025, 2580649, 2355825]⟩,
⟨48940,92326919697,14997960478,0,0,0,0,[96954479, 96954479, 96954479, 96954479, 96954479, 107796299, 107796299, 76491373, 108922930, 108922930, 77530861, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 65554582, 103358207, 100432974, 149051593, 162860960],[4088009, 4088009, 4088009, 4088009, 4088009, 3658833, 3658833, 5234379, 3619676, 3619676, 5162504, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6134695, 3817419, 3941025, 2585695, 2355825]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 105437974, 105437974, 90724727, 129191079, 129191079, 86779971, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 68507118, 103358207, 100432974, 149624264, 162860960],[3402140, 3402140, 3402140, 3402140, 3402140, 3740797, 3740797, 4383954, 3010473, 3010473, 4584792, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5866747, 3817419, 3941025, 2576162, 2355825]⟩,
⟨50132,92479290094,14668106830,0,0,0,0,[118485792, 118485792, 118485792, 118485792, 118485792, 108508644, 108508644, 93302609, 132861957, 132861957, 88455129, 88392833, 166035186, 166035186, 166035186, 166035186, 88392833, 88392833, 88392833, 88392833, 69041869, 106903257, 103877693, 149727983, 164255703],[3309736, 3309736, 3309736, 3309736, 3309736, 3634075, 3634075, 4253805, 2929895, 2929895, 4498538, 4501683, 2302988, 2302988, 2302988, 2302988, 4501683, 4501683, 4501683, 4501683, 5818229, 3689870, 3795468, 2574436, 2332609]⟩,
⟨72374,104610772411,31047174324,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 149274338, 149274338, 109528162, 155966978, 155966978, 98998810, 115890410, 216942228, 216942228, 216942228, 216942228, 115890410, 115890410, 115890410, 115890410, 72407663, 114219232, 112892229, 150380809, 164796014],[2789300, 2789300, 2789300, 2789300, 2789300, 2581987, 2581987, 3598641, 2470582, 2470582, 4001626, 3382373, 1722023, 1722023, 1722023, 1722023, 3382373, 3382373, 3382373, 3382373, 5541289, 3435602, 3481722, 2563569, 2323615]⟩]
private theorem success : checkAll pk1_30_30_28_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_28_0 lg mn ≤ 109841967628007437 := by decide +kernel
theorem cert : Cert pk1_30_30_28_0 ![5000000000000,1490000000000,0,0] 109841967628007437 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_28_0 109841967628007437 ≤ 112383786682204147 := by decide +kernel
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
  | none => ![942322200797,109096100806,23506206930,461678015]
  | some i => match i.val with
    | 1 => ![440467429085,124102328070,18173821920,406356056]
    | 3 => ![415725206354,124102328070,18173821920,431393508]
    | 4 => ![415725206354,124102328070,18173821920,431393508]
    | 5 => ![769718965168,102588107716,18143814958,579819276]
    | 7 => ![1025541276388,102588107716,18143814958,579819276]
    | 9 => ![787510460628,102616351356,18143814958,579819276]
    | 10 => ![828644003508,102666642281,18170432427,579819276]
    | 12 => ![727189342268,102588107716,18143814958,607161337]
    | 13 => ![1093450289948,102588107716,18143814958,579819276]
    | 15 => ![884424302908,102588107716,18143814958,579819276]
    | 16 => ![717521397088,102588107716,18143814958,615416957]
    | 17 => ![835221503588,102597581958,18143814958,579819276]
    | 18 => ![717521800797,102588107716,20436399960,615416957]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124101548067,18172746208,135946600,2862185,100334165,3945200,[61152837, 61152837, 61152837, 61152837, 61152837, 78268381, 78268381, 72239600, 78268381, 78268381, 92126086, 84348781, 153603424, 153603424, 153603424, 153603424, 84348781, 84348781, 84348781, 84348781, 64796372, 115463911, 112196064, 154422962, 169722927],[6594058, 6594058, 6594058, 6594058, 6594058, 5111508, 5111508, 5554662, 5111508, 5111508, 4313204, 4729326, 2509926, 2509926, 2509926, 2509926, 4729326, 4729326, 4729326, 4729326, 6212502, 3394310, 3505918, 2496284, 2241602]⟩,
⟨66736,124101548067,18172746208,128310011,3034785,94698049,4183354,[58098201, 58098201, 58098201, 58098201, 58098201, 76255809, 76255809, 70382051, 76255809, 76255809, 90919014, 83243611, 151590853, 151590853, 151590853, 151590853, 83243611, 83243611, 83243611, 83243611, 64411046, 115463911, 112196064, 154348225, 169722927],[6949780, 6949780, 6949780, 6949780, 6949780, 5250667, 5250667, 5702469, 5250667, 5250667, 4374145, 4795028, 2543427, 2543427, 2543427, 2543427, 4795028, 4795028, 4795028, 4795028, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨66736,124101548067,18172746208,128310011,3034785,94698049,4183354,[58098201, 58098201, 58098201, 58098201, 58098201, 76255809, 76255809, 70382051, 76255809, 76255809, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463910, 112196064, 154348225, 169722927],[6949780, 6949780, 6949780, 6949780, 6949780, 5250667, 5250667, 5702469, 5250667, 5250667, 4374145, 4795028, 2543427, 2543427, 2543427, 2543427, 4795028, 4795028, 4795028, 4795028, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨53888,102587327713,14613105306,0,0,0,0,[95026992, 95026992, 95026992, 95026992, 95026992, 100586637, 100586637, 92838748, 100586637, 100586637, 105511813, 94272982, 175921681, 175921681, 175921681, 175921681, 94272982, 94272982, 94272982, 94272982, 69069416, 115463910, 112196064, 155251756, 169722927],[4169455, 4169455, 4169455, 4169455, 4169455, 3934532, 3934532, 4277224, 3934532, 3934532, 3738230, 4204815, 2163410, 2163410, 2163410, 2163410, 4204815, 4204815, 4204815, 4204815, 5815730, 3394310, 3505918, 2482488, 2241602]⟩,
⟨49888,102587327713,12472110987,0,0,0,0,[126609957, 126609957, 126609957, 126609957, 126609957, 100586638, 100586638, 112044605, 108644954, 108644954, 117992154, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 73053438, 115463911, 112196064, 156024493, 169722927],[3082365, 3082365, 3082365, 3082365, 3082365, 3934532, 3934532, 3511182, 3629337, 3629337, 3323552, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5489904, 3394310, 3505918, 2469625, 2241602]⟩,
⟨53272,102615571353,15539607266,0,0,0,0,[97223435, 97223435, 97223435, 97223435, 97223435, 102033781, 102033781, 94174423, 102033781, 102033781, 106379761, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 69346485, 115463911, 112196064, 155305497, 169722927],[4076644, 4076644, 4076644, 4076644, 4076644, 3873383, 3873383, 4209790, 3873383, 3873383, 3708065, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5790591, 3394310, 3505918, 2481593, 2241602]⟩,
⟨58946,102665862278,18169386071,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 104054573, 104054574, 97262535, 105379614, 105379614, 108386477, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 69987077, 115463911, 112196064, 155429745, 169722927],[3862064, 3862064, 3862064, 3862064, 3862064, 3788877, 3788877, 4074992, 3742825, 3742825, 3638321, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5733898, 3394310, 3505918, 2479525, 2241602]⟩,
⟨51784,102587327713,12995997532,0,0,0,0,[89776418, 89776418, 89776418, 89776418, 89776418, 97127255, 97127255, 89645832, 97127255, 97127255, 103436994, 94272982, 172462299, 172462299, 172462299, 172462299, 94272982, 94272982, 94272982, 94272982, 68407084, 115463911, 112196064, 155123291, 169722927],[4431830, 4431830, 4431830, 4431830, 4431830, 4080708, 4080708, 4438423, 4080708, 4080708, 3814090, 4204815, 2205175, 2205175, 2205175, 2205175, 4204815, 4204815, 4204815, 4204815, 5875823, 3394310, 3505918, 2484626, 2241602]⟩,
⟨46746,102587327713,10414640979,0,0,0,0,[132433674, 132433674, 132433674, 132433674, 132433674, 100586638, 100586638, 117142886, 108644954, 108644954, 121305116, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 74111014, 115463911, 112196064, 156229619, 169722927],[2939296, 2939296, 2939296, 2939296, 2939296, 3934532, 3934532, 3347320, 3629337, 3629337, 3230832, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5405751, 3394310, 3505918, 2466210, 2241602]⟩,
⟨49416,102587327713,12296038749,0,0,0,0,[109188115, 109188115, 109188115, 109188115, 109188115, 100586638, 100586638, 101450242, 108644954, 108644954, 111107730, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 70855765, 115463911, 112196064, 155598235, 169722927],[3610460, 3610460, 3610460, 3610460, 3610460, 3934532, 3934532, 3898040, 3629337, 3629337, 3543743, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5664775, 3394310, 3505918, 2476720, 2241602]⟩,
⟨48940,102587327713,12863682573,0,0,0,0,[88582841, 88582841, 88582841, 88582841, 88582841, 96340857, 96340857, 88920008, 96340857, 96340857, 102965340, 94272982, 171675901, 171675901, 171675901, 171675901, 94272982, 94272982, 94272982, 94272982, 68256521, 115463911, 112196064, 155094088, 169722927],[4492090, 4492090, 4492090, 4492090, 4492090, 4113938, 4113938, 4475068, 4113938, 4113938, 3834020, 4204815, 2214669, 2214669, 2214669, 2214669, 4204815, 4204815, 4204815, 4204815, 5889483, 3394310, 3505918, 2485112, 2241602]⟩,
⟨54848,102596801955,15159719431,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 101072077, 101072078, 97756353, 105914643, 105914643, 108707369, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 70089513, 115463910, 112196064, 155449613, 169722927],[3827750, 3827750, 3827750, 3827750, 3827750, 3914020, 3914020, 4054126, 3724230, 3724230, 3627168, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5725747, 3394310, 3505918, 2479194, 2241602]⟩,
⟨50132,102587327713,12463458814,0,0,0,0,[88582841, 88582841, 88582841, 88582841, 88582841, 96340857, 96340857, 88920008, 96340857, 96340857, 102965340, 94272982, 171675901, 171675901, 171675901, 171675901, 94272982, 94272982, 94272982, 94272982, 68256521, 115463910, 114899976, 155094088, 170340241],[4492090, 4492090, 4492090, 4492090, 4492090, 4113938, 4113938, 4475068, 4113938, 4113938, 3834020, 4204815, 2214669, 2214669, 2214669, 2214669, 4204815, 4204815, 4204815, 4204815, 5889483, 3394310, 3411943, 2485112, 2231326]⟩,
⟨63174,109095320803,23505099093,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 114626236, 114626236, 105796917, 114626236, 114626236, 113932285, 104314095, 189961279, 189961279, 189961279, 189961279, 104314095, 104314095, 104314095, 104314095, 71757431, 121936486, 118485454, 155773121, 170902242],[3369903, 3369903, 3369903, 3369903, 3369903, 3421457, 3421457, 3728321, 3421457, 3421457, 3445575, 3779857, 1993912, 1993912, 1993912, 1993912, 3779857, 3779857, 3779857, 3779857, 5593029, 3213161, 3309746, 2473809, 2224009]⟩]
private theorem success : checkAll pk1_30_30_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_2_0 lg mn ≤ 107440545112529574 := by decide +kernel
theorem cert : Cert pk1_30_30_2_0 ![5000000000000,1490000000000,0,0] 107440545112529574 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_2_0 107440545112529574 ≤ 109874524296664184 := by decide +kernel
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
  | none => ![942322191396,93905638151,26433436000,461681277]
  | some i => match i.val with
    | 1 => ![440467445061,123991851784,18198754439,406356056]
    | 3 => ![415725217395,123991851784,18198754439,431201335]
    | 4 => ![415725217395,123991851784,18198754439,431201335]
    | 5 => ![757043973342,89938221759,18168747502,812622837]
    | 7 => ![983962429142,89813273745,18168747502,812622837]
    | 9 => ![731274925062,90034817401,18192989717,812622837]
    | 10 => ![828644191396,90169703563,20936112991,654388115]
    | 12 => ![689532191396,89736943548,20425246441,674835939]
    | 13 => ![1057877864282,89813273745,18168747502,812622837]
    | 15 => ![856235508422,89813273745,18168747502,812622837]
    | 16 => ![666032268742,90662660333,18168747502,812622837]
    | 17 => ![835221474922,89970624470,18168747502,812622837]
    | 18 => ![683193791396,89736943548,20830640473,660622167]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123991071781,18197678727,135946600,2862185,100334165,3945200,[61257872, 61257872, 61257872, 61257872, 61257872, 67478977, 67478977, 53275960, 75864421, 75864421, 62445033, 75623200, 136839670, 136839670, 136839670, 136839670, 75623200, 75623200, 75623200, 75623200, 60738826, 103358206, 100432974, 148117535, 162860960],[6581953, 6581953, 6581953, 6581953, 6581953, 5960029, 5960029, 7599007, 5277729, 5277729, 6453795, 5294408, 2842581, 2842581, 2842581, 2842581, 5294408, 5294408, 5294408, 5294408, 6641769, 3817419, 3941025, 2601243, 2355825]⟩,
⟨66736,123991071781,18197678727,128310011,3034785,94698049,4183354,[58203236, 58203236, 58203236, 58203236, 58203236, 64833846, 64833846, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 100432974, 148042798, 162860960],[6936273, 6936273, 6936273, 6936273, 6936273, 6208657, 6208657, 7881696, 5476707, 5476707, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,123991071781,18197678727,128310011,3034785,94698049,4183354,[58203236, 58203236, 58203236, 58203236, 58203236, 64833846, 64833846, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 100432974, 148042798, 162860960],[6936273, 6936273, 6936273, 6936273, 6936273, 6208657, 6208657, 7881696, 5476707, 5476707, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨53888,89937441756,17419284519,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 91163937, 91163937, 72859649, 103751393, 103751393, 75170896, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64801225, 103358206, 100432974, 148905473, 162860960],[4245750, 4245750, 4245750, 4245750, 4245750, 4361779, 4361779, 5505324, 3800805, 3800805, 5325683, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6212004, 3817419, 3941025, 2588127, 2355825]⟩,
⟨49888,89812493742,15239754978,0,0,0,0,[121476764, 121476764, 121476764, 121476764, 121476764, 89292033, 89292034, 89895557, 122759093, 122759093, 86241160, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 68335117, 103358206, 100432974, 149590903, 162860960],[3226028, 3226028, 3226028, 3226028, 3226028, 4456285, 4456285, 4425815, 3190139, 3190139, 4616824, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5882352, 3817419, 3941025, 2576718, 2355825]⟩,
⟨53272,90034037398,18191957015,0,0,0,0,[90280799, 90280799, 90280799, 90280799, 90280799, 92611081, 92611082, 70925037, 100996525, 100996525, 73913747, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64399913, 103358206, 100432974, 148827635, 162860960],[4406366, 4406366, 4406366, 4406366, 4406366, 4288718, 4288718, 5659263, 3917212, 3917212, 5421448, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6253186, 3817419, 3941025, 2589423, 2355825]⟩,
⟨58946,90168923560,20935066635,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 94631873, 94631874, 78235023, 111405870, 111405870, 78663919, 87744008, 164816448, 164816448, 164816448, 164816448, 87744008, 87744008, 87744008, 87744008, 65916281, 104764125, 103664988, 149121748, 163753953],[3862064, 3862064, 3862064, 3862064, 3862064, 4186695, 4186695, 5113815, 3533381, 3533381, 5084159, 4534440, 2323275, 2323275, 2323275, 2323275, 4534440, 4534440, 4534440, 4534440, 6101812, 3764216, 3804456, 2584527, 2340961]⟩,
⟨51784,89736163545,15863366021,0,0,0,0,[85127338, 85127338, 85127338, 85127338, 85127338, 88148495, 88148496, 67791176, 96533939, 96533939, 71877303, 86003358, 157509189, 157509189, 157509189, 157509189, 86003358, 86003358, 86003358, 86003358, 63749832, 103936882, 103094351, 148701546, 163406173],[4683041, 4683041, 4683041, 4683041, 4683041, 4514019, 4514018, 5931704, 4105779, 4105779, 5583490, 4630962, 2444911, 2444911, 2444911, 2444911, 4630962, 4630962, 4630962, 4630962, 6319897, 3792967, 3828569, 2591522, 2346750]⟩,
⟨46746,89812493742,13168770468,0,0,0,0,[130602161, 130602161, 130602161, 130602161, 130602161, 89292034, 89292034, 95444785, 122759093, 122759093, 89847157, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 69486237, 103358206, 100432974, 149814172, 162860960],[2979499, 2979499, 2979499, 2979499, 2979499, 4456285, 4456285, 4151801, 3190139, 3190139, 4428259, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5777912, 3817419, 3941025, 2573001, 2355825]⟩,
⟨49416,89812493742,15047726493,0,0,0,0,[105708013, 105708013, 105708013, 105708013, 105708013, 89292034, 89292034, 80306451, 114355562, 114355562, 80009973, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66345974, 103358206, 100432974, 149205091, 162860960],[3731411, 3731411, 3731411, 3731411, 3731411, 4456285, 4456285, 4970587, 3430864, 3430864, 4991087, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6062826, 3817419, 3941025, 2583140, 2355825]⟩,
⟨48940,90661880330,15344307010,0,0,0,0,[82226155, 82226155, 82226155, 82226155, 82226155, 85636245, 85636245, 66026943, 94021689, 94021689, 70730870, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 63383863, 103358206, 100432974, 148630563, 162860960],[4855515, 4855515, 4855515, 4855515, 4855515, 4652786, 4652786, 6091771, 4217501, 4217501, 5674713, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6357453, 3817419, 3941025, 2592704, 2355825]⟩,
⟨54848,89969844467,17972730659,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 91649377, 91649378, 78728841, 112109062, 112109062, 78984811, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 66018718, 103358207, 100432974, 149141616, 162860960],[3827750, 3827750, 3827750, 3827750, 3827750, 4337271, 4337271, 5079670, 3508942, 3508942, 5061971, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6092518, 3817419, 3941025, 2584197, 2355825]⟩,
⟨50132,89736163545,15266405801,0,0,0,0,[84344815, 84344815, 84344815, 84344815, 84344815, 87470877, 87470877, 67315318, 95856321, 95856321, 71568081, 86671542, 156831571, 156831571, 156831571, 156831571, 86671542, 86671542, 86671542, 86671542, 63651121, 103936882, 103572410, 148682400, 163390327],[4729562, 4729562, 4729562, 4729562, 4729562, 4548229, 4548229, 5974878, 4134412, 4134412, 5608095, 4591238, 2456190, 2456190, 2456190, 2456190, 4591238, 4591238, 4591238, 4591238, 6330027, 3792967, 3808368, 2591841, 2347014]⟩,
⟨63174,93904858148,26432328163,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 115173299, 115173299, 86769405, 123558743, 123558743, 84209726, 101981033, 184533992, 184533992, 184533992, 184533992, 101981033, 101981033, 101981033, 101981033, 67686635, 109965498, 110144883, 149465124, 164038148],[3369903, 3369903, 3369903, 3369903, 3369903, 3402443, 3402443, 4585420, 3167759, 3167759, 4737593, 3875612, 2059435, 2059435, 2059435, 2059435, 3875612, 3875612, 3875612, 3875612, 5941189, 3583442, 3577207, 2578811, 2336230]⟩]
private theorem success : checkAll pk1_30_30_30_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_30_0 lg mn ≤ 101631327699636589 := by decide +kernel
theorem cert : Cert pk1_30_30_30_0 ![5000000000000,1490000000000,0,0] 101631327699636589 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_30_0 101631327699636589 ≤ 104065306883771199 := by decide +kernel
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
  | none => ![1448377216267,104611552414,31048332761,382138446]
  | some i => match i.val with
    | 1 => ![440467429084,113241067876,20625013840,406356056]
    | 3 => ![415725206353,113475467468,20625013840,433304964]
    | 4 => ![415725206353,113475467468,20625013840,433304964]
    | 5 => ![1071753428467,90719532718,20595006878,691269420]
    | 7 => ![1244815374527,90719532718,20595006878,691269420]
    | 9 => ![1001533947167,90719532718,20595006878,691269420]
    | 10 => ![1172988927987,91514399850,20638520079,690267726]
    | 12 => ![985723903096,91502171159,21884912440,646012302]
    | 13 => ![1373277248447,90719532718,20595006878,691269420]
    | 15 => ![1108680191927,90719532718,20595006878,691269420]
    | 16 => ![1001432973867,92170047263,20595006878,691269420]
    | 17 => ![1197915428567,91823254502,20595006878,691269420]
    | 18 => ![1197803103096,93827131034,23846121896,582769310]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,113240287873,20623938128,135946600,2862185,100334165,3945200,[67220893, 67220893, 67220893, 67220893, 67220893, 74737790, 74737790, 53275960, 75864421, 75864421, 89072877, 81553325, 158106798, 158106798, 158106798, 158106798, 81553325, 81553325, 81553325, 81553325, 64796372, 115463911, 112196064, 154422962, 169722927],[5983445, 5983445, 5983445, 5983445, 5983445, 5355878, 5355878, 7599007, 5277729, 5277729, 4467350, 4895515, 2434963, 2434963, 2434963, 2434963, 4895515, 4895515, 4895515, 4895515, 6212502, 3394310, 3505918, 2496284, 2241602]⟩,
⟨66736,113240287873,20623938128,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 72092659, 72092659, 51418411, 73219290, 73219290, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463910, 112196064, 154348225, 169722927],[6207840, 6207840, 6207840, 6207840, 6207840, 5566354, 5566354, 7881696, 5476707, 5476707, 4528291, 4961217, 2434963, 2434963, 2434963, 2434963, 4961217, 4961217, 4961217, 4961217, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨66736,113240287873,20623938128,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 72092659, 72092659, 51418411, 73219290, 73219290, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463910, 112196064, 154348225, 169722927],[6207840, 6207840, 6207840, 6207840, 6207840, 5566354, 5566354, 7881696, 5476707, 5476707, 4528291, 4961217, 2434963, 2434963, 2434963, 2434963, 4961217, 4961217, 4961217, 4961217, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨53888,90718752715,17245962911,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 98492310, 98492310, 81253106, 115703589, 115703589, 107252972, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 70599892, 115463910, 112196064, 155548606, 169722927],[3830309, 3830309, 3830309, 3830309, 3830309, 4023028, 4023028, 4913363, 3387602, 3387602, 3677716, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5685135, 3394310, 3505918, 2477546, 2241602]⟩,
⟨49888,90718752715,15043415659,0,0,0,0,[106603833, 106603833, 106603833, 106603833, 106603833, 98492310, 98492310, 94245758, 134204992, 134204992, 115695850, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 73295060, 115463911, 112196064, 156071357, 169722927],[3700277, 3700277, 3700277, 3700277, 3700277, 4023028, 4023028, 4206189, 2900414, 2900414, 3387819, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5470678, 3394310, 3505918, 2468845, 2241602]⟩,
⟨53272,90718752715,18047610188,0,0,0,0,[96301306, 96301306, 96301306, 96301306, 96301306, 98492310, 98492310, 75981388, 108196717, 108196717, 103827307, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 69506338, 115463910, 112196064, 155336501, 169722927],[4115609, 4115609, 4115609, 4115609, 4115609, 4023028, 4023028, 5269641, 3644916, 3644916, 3797597, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5776088, 3394310, 3505918, 2481077, 2241602]⟩,
⟨58946,91513619847,20637473723,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 103994052, 103994052, 88853386, 126526309, 126526309, 112191782, 84232741, 158220958, 158220958, 158220958, 158220958, 84232741, 84232741, 84232741, 84232741, 72176477, 115484415, 112215988, 155854398, 169741700],[3485367, 3485367, 3485367, 3485367, 3485367, 3790980, 3790980, 4478431, 3084706, 3084706, 3506067, 4736224, 2433063, 2433063, 2433063, 2433063, 4736224, 4736224, 4736224, 4736224, 5559685, 3393736, 3505225, 2472456, 2241289]⟩,
⟨51784,91501391156,15469506137,0,0,0,0,[94781093, 94781093, 94781093, 94781093, 94781093, 103936882, 103936882, 74794435, 106506508, 106506508, 103056001, 88813108, 166824621, 166824621, 166824621, 166824621, 88813108, 88813108, 88813108, 88813108, 69260119, 116242290, 113717571, 155288745, 170501348],[4179845, 4179845, 4179845, 4179845, 4179845, 3792967, 3792967, 5351713, 3703659, 3703659, 3830189, 4480465, 2289847, 2289847, 2289847, 2289847, 4480465, 4480465, 4480465, 4480465, 5798427, 3372525, 3453037, 2481872, 2228849]⟩,
⟨46746,90718752715,12973389881,0,0,0,0,[106603833, 106603833, 106603833, 106603833, 106603833, 98492310, 98492310, 103890031, 139152738, 139152738, 121962887, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 75295647, 115463910, 112196064, 156459389, 169722927],[3700277, 3700277, 3700277, 3700277, 3700277, 4023028, 4023028, 3794947, 2791808, 2791808, 3212422, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5317057, 3394310, 3505918, 2462386, 2241602]⟩,
⟨49416,90718752715,14852519126,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 98492310, 98492310, 84025403, 119651311, 119651311, 109054464, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 71174971, 115463910, 112196064, 155660147, 169722927],[3700277, 3700277, 3700277, 3700277, 3700277, 4023028, 4023028, 4748551, 3277117, 3277117, 3615105, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5639376, 3394310, 3505918, 2475690, 2241602]⟩,
⟨48940,92169267260,15030753921,0,0,0,0,[96291570, 96291570, 96291570, 96291570, 96291570, 107059260, 107059260, 75973786, 108185891, 108185891, 103822367, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 69504761, 115463910, 112196064, 155336196, 169722927],[4116020, 4116020, 4116020, 4116020, 4116020, 3684448, 3684448, 5270167, 3645292, 3645292, 3797806, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5776231, 3394310, 3505918, 2481082, 2241602]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 105437974, 105437974, 90724727, 129191079, 129191079, 113407815, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 72564664, 115463910, 112196064, 155929691, 169722927],[3402140, 3402140, 3402140, 3402140, 3402140, 3740797, 3740797, 4383954, 3010473, 3010473, 3463803, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5528796, 3394310, 3505918, 2471203, 2241602]⟩,
⟨50132,93826351031,14374301511,0,0,0,0,[115173299, 115173299, 115173299, 115173299, 115173299, 114806271, 114806271, 90716277, 129179048, 129179048, 113402325, 95867818, 180076036, 180076036, 180076036, 180076036, 95867818, 95867818, 95867818, 95867818, 72562912, 118554597, 116030318, 155929351, 171031546],[3402443, 3402443, 3402443, 3402443, 3402443, 3415199, 3415199, 4384380, 3010737, 3010737, 3463994, 4133926, 2113256, 2113256, 2113256, 2113256, 4133926, 4133926, 4133926, 4133926, 5528935, 3307811, 3378458, 2471208, 2222448]⟩,
⟨72374,104610772411,31047174324,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 149274338, 149274338, 109528162, 155966978, 155966978, 125626654, 115021224, 228513154, 228513154, 228513154, 202924354, 115021224, 115021224, 115021224, 115021224, 76465209, 126324936, 124483966, 156686236, 171657981],[2789300, 2789300, 2789300, 2789300, 2789300, 2581987, 2581987, 3598641, 2470582, 2470582, 3109884, 3407729, 1626777, 1626777, 1626777, 1837411, 3407729, 3407729, 3407729, 3407729, 5236188, 3090341, 3141865, 2458609, 2214886]⟩]
private theorem success : checkAll pk1_30_30_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_4_0 lg mn ≤ 114101316818559461 := by decide +kernel
theorem cert : Cert pk1_30_30_4_0 ![5000000000000,1490000000000,0,0] 114101316818559461 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_4_0 114101316818559461 ≤ 116643135872756171 := by decide +kernel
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
  | none => ![1448377216269,114615705847,29135073080,382134802]
  | some i => match i.val with
    | 1 => ![440467429086,124543194252,18074326317,406356056]
    | 3 => ![415725206355,124543194252,18074326317,432056320]
    | 4 => ![415725206355,124543194252,18074326317,432056320]
    | 5 => ![1071753428469,102705240120,18044319356,660272656]
    | 7 => ![1233910589189,102705240120,18044319356,660272656]
    | 9 => ![1068516323789,102829820703,18044319356,660272656]
    | 10 => ![1172988927989,103116220754,18070936825,660272656]
    | 12 => ![998335503098,102705240120,18773274356,660270055]
    | 13 => ![1376326973169,102705240120,18044319356,660272656]
    | 15 => ![1108680191929,102705240120,18044319356,660272656]
    | 16 => ![1122453281109,104288920824,18044319356,660272656]
    | 17 => ![1197915428569,102783017966,18044319356,660272656]
    | 18 => ![1133514703098,103627883527,20754435320,566070880]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124542414249,18073250605,135946600,2862185,100334165,3945200,[67220893, 67220893, 67220893, 67220893, 67220893, 75466498, 75466498, 69653538, 75466498, 75466498, 64753350, 78418656, 107964386, 107964386, 107964386, 107964386, 78418656, 78418656, 78418656, 78418656, 60738826, 103705392, 103936882, 154422962, 169722927],[5983445, 5983445, 5983445, 5983445, 5983445, 5305243, 5305243, 5762733, 5305243, 5305243, 6216917, 5101118, 3652991, 3652991, 3652991, 3652991, 5101118, 5101118, 5101118, 5101118, 6641769, 3802749, 3792967, 2496284, 2241602]⟩,
⟨66736,124542414249,18073250605,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358206, 103936882, 154348225, 169722927],[6207840, 6207840, 6207840, 6207840, 6207840, 5458036, 5458036, 5931267, 5458036, 5458036, 6340786, 5202194, 3722938, 3722938, 3722938, 3722938, 5202194, 5202194, 5202194, 5202194, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨66736,124542414249,18073250605,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358206, 103936882, 154348225, 169722927],[6207840, 6207840, 6207840, 6207840, 6207840, 5458036, 5458036, 5931267, 5458036, 5458036, 6340786, 5202194, 3722938, 3722938, 3722938, 3722938, 5202194, 5202194, 5202194, 5202194, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨53888,102704460117,14587121316,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 104400062, 104400062, 97630684, 104400062, 104400062, 82933445, 87986220, 138276375, 138276375, 138276375, 138276375, 87986220, 87986220, 87986220, 87986220, 66542346, 103936882, 103936882, 155548606, 169722927],[3830309, 3830309, 3830309, 3830309, 3830309, 3776869, 3776869, 4059436, 3776869, 3776869, 4813467, 4522211, 2811045, 2811045, 2811045, 2811045, 4522211, 4522211, 4522211, 4522211, 6045009, 3792967, 3792967, 2477546, 2241602]⟩,
⟨49888,102704460117,12446734469,0,0,0,0,[118645210, 118645210, 118645210, 118645210, 118645210, 104400062, 104400062, 109804656, 104400062, 104400062, 90844330, 87986220, 151466330, 151466330, 151466330, 151466330, 87986220, 87986220, 87986220, 87986220, 69067689, 103936882, 103936882, 156038418, 169722927],[3305275, 3305275, 3305275, 3305275, 3305275, 3776869, 3776869, 3589032, 3776869, 3776869, 4377915, 4522211, 2545500, 2545500, 2545500, 2545500, 4522211, 4522211, 4522211, 4522211, 5815886, 3792967, 3792967, 2469393, 2241602]⟩,
⟨53272,102829040700,15494605172,0,0,0,0,[102741905, 102741905, 102741905, 102741905, 102741905, 105515182, 105515183, 97387662, 105515183, 105515183, 82775524, 87986220, 138013071, 138013071, 138013071, 138013071, 87986220, 87986220, 87986220, 87986220, 66491934, 104175024, 103936882, 155538828, 169722927],[3843461, 3843461, 3843461, 3843461, 3843461, 3738113, 3738113, 4069705, 3738113, 3738113, 4822855, 4522211, 2816824, 2816824, 2816824, 2816824, 4522211, 4522211, 4522211, 4522211, 6049583, 3784691, 3792967, 2477709, 2241602]⟩,
⟨58946,103115440751,18069890469,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 108078747, 108078748, 105230963, 108078748, 108078748, 87872255, 87986220, 146510938, 146510938, 146510938, 146510938, 87986220, 87986220, 87986220, 87986220, 68118931, 104722492, 103936882, 155854398, 169722927],[3485367, 3485367, 3485367, 3485367, 3485367, 3649016, 3649016, 3747991, 3649016, 3649016, 4527965, 4522211, 2630290, 2630290, 2630290, 2630290, 4522211, 4522211, 4522211, 4522211, 5901967, 3765663, 3792967, 2472456, 2241602]⟩,
⟨51784,102704460117,12969862798,0,0,0,0,[95993731, 95993731, 95993731, 95993731, 95993731, 99806624, 99806624, 92118817, 99806624, 99806624, 79351726, 87986220, 132304513, 132304513, 132304513, 132304513, 87986220, 87986220, 87986220, 87986220, 65398976, 103936882, 104796499, 155326839, 170532877],[4128605, 4128605, 4128605, 4128605, 4128605, 3967491, 3967491, 4313571, 3967491, 3967491, 5036601, 4522211, 2942131, 2942131, 2942131, 2942131, 4522211, 4522211, 4522211, 4522211, 6150663, 3792967, 3763091, 2481238, 2228469]⟩,
⟨46746,102704460117,10389388376,0,0,0,0,[131707428, 131707428, 131707428, 131707428, 131707428, 104400063, 104400063, 120496567, 104400063, 104400063, 97792142, 87986220, 163050538, 163050538, 163050538, 163050538, 87986220, 87986220, 87986220, 87986220, 71285596, 103936882, 103936882, 156468601, 169722927],[2955237, 2955237, 2955237, 2955237, 2955237, 3776869, 3776869, 3253461, 3776869, 3776869, 4052613, 4522211, 2352670, 2352670, 2352670, 2352670, 4522211, 4522211, 4522211, 4522211, 5630573, 3792967, 3792967, 2462232, 2241602]⟩,
⟨49416,102704460117,12270808535,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 104400062, 104400062, 100402980, 104400062, 104400062, 84734937, 87986220, 141280034, 141280034, 141280034, 141280034, 87986220, 87986220, 87986220, 87986220, 67117425, 103936882, 103936882, 155660147, 169722927],[3700277, 3700277, 3700277, 3700277, 3700277, 3776869, 3776869, 3942292, 3776869, 3776869, 4706369, 4522211, 2745112, 2745112, 2745112, 2745112, 4522211, 4522211, 4522211, 4522211, 5992833, 3792967, 3792967, 2475690, 2241602]⟩,
⟨48940,104288140821,12509894709,0,0,0,0,[107928138, 107928138, 107928138, 107928138, 107928138, 109902430, 109902430, 101436972, 109902430, 109902430, 85406846, 87986220, 142400318, 142400318, 142400318, 142400318, 87986220, 87986220, 87986220, 87986220, 67331914, 106964169, 103936882, 155701750, 169722927],[3654250, 3654250, 3654250, 3654250, 3654250, 3585633, 3585633, 3898601, 3585633, 3585633, 4666424, 4522211, 2720521, 2720521, 2720521, 2720521, 4522211, 4522211, 4522211, 4522211, 5973372, 3687753, 3792967, 2474997, 2241602]⟩,
⟨54848,102782237963,15118408326,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 105096251, 105096252, 107102304, 105096252, 105096252, 89088288, 87986220, 148538452, 148538452, 148538452, 148538452, 87986220, 87986220, 87986220, 87986220, 68507118, 104085558, 103936882, 155929691, 169722927],[3402140, 3402140, 3402140, 3402140, 3402140, 3752673, 3752673, 3682952, 3752673, 3752673, 4466572, 4522211, 2594237, 2594237, 2594237, 2594237, 4522211, 4522211, 4522211, 4522211, 5866747, 3787800, 3792967, 2471203, 2241602]⟩,
⟨50132,103627103524,12236674965,0,0,0,0,[108991740, 108991740, 108991740, 108991740, 108991740, 110802175, 110802175, 102267413, 110802175, 110802175, 85946482, 94698049, 143300063, 143300063, 143300063, 143300063, 94698049, 94698049, 94698049, 94698049, 67504179, 105700562, 107133165, 155735162, 170870825],[3617285, 3617285, 3617285, 3617285, 3617285, 3554363, 3554363, 3863511, 3554363, 3554363, 4634343, 4183354, 2700771, 2700771, 2700771, 2700771, 4183354, 4183354, 4183354, 4183354, 5957743, 3731670, 3681880, 2474441, 2224389]⟩,
⟨72374,114614925844,29133914643,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 136413246, 136413246, 125905739, 136413246, 136413246, 101307127, 122686606, 168911134, 168911134, 168911134, 168911134, 122686606, 122686606, 122686606, 122686606, 72407663, 114219232, 116976467, 156686236, 171657981],[2789300, 2789300, 2789300, 2789300, 2789300, 2851941, 2851941, 3102074, 2851941, 2851941, 3904088, 3192168, 2255115, 2255115, 2255115, 2255115, 3192168, 3192168, 3192168, 3192168, 5541289, 3435602, 3351978, 2458609, 2214886]⟩]
private theorem success : checkAll pk1_30_30_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_30_30_8_0 lg mn ≤ 113221694429262721 := by decide +kernel
theorem cert : Cert pk1_30_30_8_0 ![5000000000000,1490000000000,0,0] 113221694429262721 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_30_30_8_0 113221694429262721 ≤ 115763513483459431 := by decide +kernel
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
  | none => ![2741456971589,127666532848,22525946570,388898828]
  | some i => match i.val with
    | 1 => ![440467644163,128052435361,17282353443,406356360]
    | 3 => ![440467644163,128052435361,17282353443,406356360]
    | 4 => ![440467644163,128052435361,17282353443,406356360]
    | 5 => ![2523622802189,125427314156,20890199752,436601404]
    | 7 => ![2563325925388,125743898581,21062221426,430622736]
    | 9 => ![2300708725388,125427314156,22673023482,451543211]
    | 10 => ![2761396725388,127931306981,22689787802,384313496]
    | 12 => ![2738847556669,130640309055,26593743106,375279995]
    | 13 => ![2950070325388,125427314156,20890199752,436601404]
    | 15 => ![2681043525388,126864327764,22029544330,402791600]
    | 16 => ![3070262452989,136405999933,28655861274,329950555]
    | 17 => ![2891424725388,129657889945,23758192330,354414948]
    | 18 => ![3531713925388,140270261310,33243619310,284174747]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128051655358,17281277731,135946600,2862185,100334165,3945200,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 143815982, 139745719, 166454040, 182896826],[4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2689447, 2778791, 2296015, 2079200]⟩,
⟨66736,128051655358,17281277731,135946601,2862185,100334165,3945200,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 143815982, 139745719, 166454040, 182896826],[4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2689447, 2778791, 2296015, 2079200]⟩,
⟨66736,128051655358,17281277731,135946601,2862185,100334165,3945200,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 143815982, 139745719, 166454040, 182896826],[4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2689447, 2778791, 2296015, 2079200]⟩,
⟨53888,125426534153,9546584819,0,0,0,0,[140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 170456466, 114150348, 170456466, 170456466, 170456466, 214417546, 114150348, 114150348, 114150348, 114150348, 84330942, 143815982, 143815982, 169168339, 185143315],[2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2229391, 3437996, 2229391, 2229391, 2229391, 1742805, 3437996, 3437996, 3437996, 3437996, 4730386, 2689447, 2689447, 2250833, 2052079]⟩,
⟨49888,125743118578,7455452015,0,0,0,0,[142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 209197981, 114769131, 170456466, 215579854, 215579854, 215579854, 114769131, 114769131, 114769131, 114769131, 84949252, 144202230, 144202230, 169288266, 185242573],[2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 1785769, 3416490, 2229391, 1733237, 1733237, 1733237, 3416490, 3416490, 3416490, 3416490, 4693628, 2680968, 2680968, 2248837, 2050881]⟩,
⟨53272,125426534153,10730761884,0,0,0,0,[127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 196386144, 120563383, 170456466, 223491182, 170456466, 223491182, 120563383, 120563383, 120563383, 120563383, 80859408, 143815982, 143815983, 168495004, 184586030],[3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 1916346, 3251591, 2229391, 1668115, 2229391, 1668115, 3251591, 3251591, 3251591, 3251591, 4936768, 2689447, 2689446, 2262042, 2058807]⟩,
⟨58946,127930526978,12578097380,0,0,0,0,[153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 218860928, 120623446, 170456466, 170456466, 170456466, 226576472, 120623446, 120623446, 120623446, 120623446, 88033895, 146870971, 146158151, 169886559, 185737750],[2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 1706229, 3249910, 2229391, 2229391, 2229391, 1642718, 3249910, 3249910, 3249910, 3249910, 4519804, 2622387, 2638034, 2238878, 2044902]⟩,
⟨51784,130639529052,6736953829,0,0,0,0,[152056801, 152056801, 152056801, 152056801, 152056801, 152056801, 152056801, 152056801, 152056801, 152056801, 217760861, 134666691, 170456466, 247816019, 247816019, 202924354, 134666691, 134666691, 134666691, 134666691, 87682727, 148911824, 148911824, 169818447, 185681377],[2535671, 2535671, 2535671, 2535671, 2535671, 2535671, 2535671, 2535671, 2535671, 2535671, 1715284, 2890280, 2229391, 1467885, 1467885, 1837411, 2890280, 2890280, 2890280, 2890280, 4537534, 2588022, 2588022, 2240012, 2045583]⟩,
⟨46746,125426534153,5490731040,0,0,0,0,[140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 214417546, 114150348, 170456466, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 90972185, 143815982, 143815982, 170456466, 186209434],[2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 1742805, 3437996, 2229391, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 4371460, 2689447, 2689447, 2229391, 2039208]⟩,
⟨49416,126863547761,7066962792,0,0,0,0,[148847592, 148847592, 148847592, 148847592, 148847593, 148847593, 148847593, 148847592, 148847592, 148847592, 214940866, 118248468, 222115366, 222115366, 222115366, 222115366, 118248468, 118248468, 118248468, 118248468, 86782518, 145569206, 145379562, 169643844, 185536867],[2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 1738497, 3316378, 1679440, 1679440, 1679440, 1679440, 3316378, 3316378, 3316378, 3316378, 4584641, 2650962, 2655125, 2242918, 2047328]⟩,
⟨48940,136405219930,5829188425,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 233929013, 142084140, 170456466, 266215684, 266215684, 266215684, 142084140, 142084140, 142084140, 142084140, 92843986, 153193615, 153193615, 170819519, 186509914],[2229391, 2229391, 2229391, 2229391, 2229391, 2229391, 2229391, 2229391, 2229391, 2229391, 1582196, 2727462, 2229391, 1364766, 1364766, 1364766, 2727462, 2727462, 2727462, 2727462, 4276960, 2516747, 2516747, 2225008, 2035580]⟩,
⟨54848,129657109942,9131271939,0,0,0,0,[160527648, 160527648, 160527649, 160527648, 160527648, 160527649, 160527649, 160527649, 160527649, 160527649, 225204363, 124466628, 170456466, 233795422, 233795422, 233795422, 124466628, 124466628, 124466628, 124466628, 90058870, 148182248, 147418062, 170279321, 186062820],[2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 1654013, 3142350, 2229391, 1583296, 1583296, 1583296, 3142350, 3142350, 3142350, 3142350, 4417570, 2600166, 2612887, 2232340, 2040978]⟩,
⟨50016,140269481307,4244687028,0,0,0,0,[196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 250671240, 158587109, 291834794, 291834794, 291834794, 170456466, 158587109, 158587109, 158587109, 158587109, 100030360, 156063341, 156063341, 172213379, 187663543],[1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1444382, 2426968, 1233550, 1233550, 1233550, 2229391, 2426968, 2426968, 2426968, 2426968, 3958038, 2468978, 2468978, 2208180, 2021653]⟩,
⟨65075,127665752845,21991140892,0,0,0,0,[152201661, 152201661, 152201661, 152201661, 152201661, 152201662, 152201661, 152201662, 152201662, 152201662, 170456466, 120034088, 225469435, 170456466, 170456466, 225469435, 120034088, 120034088, 120034088, 120034088, 87723362, 146547934, 145964942, 169826329, 185687900],[2533259, 2533259, 2533259, 2533259, 2533259, 2533259, 2533259, 2533259, 2533259, 2533259, 2229391, 3266404, 1651831, 2229391, 2229391, 1651831, 3266404, 3266404, 3266404, 3266404, 4535482, 2629478, 2642275, 2239880, 2045504]⟩]
private theorem success : checkAll pk2_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_0_0_0_0 lg mn ≤ 133261719883987266 := by decide +kernel
theorem cert : Cert pk2_0_0_0_0 ![5000000000000,1490000000000,0,0] 133261719883987266 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_0_0_0_0 133261719883987266 ≤ 135791560783307311 := by decide +kernel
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
  | none => ![2076746910385,133946494200,20811843696,415156090]
  | some i => match i.val with
    | 1 => ![440467644163,116628465585,19860538839,406356250]
    | 3 => ![440467644163,116628465585,19860538839,406356398]
    | 4 => ![440467644163,116628465585,19860538839,406356398]
    | 5 => ![1873480705225,113906671431,19830531623,455933335]
    | 7 => ![1889593395425,113975738742,19830531623,451420667]
    | 9 => ![1726134268584,113906671431,21739287837,497199944]
    | 10 => ![2050184311285,116180657944,20516102123,424394308]
    | 12 => ![1986492671065,115257582050,23134698973,428910459]
    | 13 => ![2457624157065,114045065288,19830531623,449125466]
    | 15 => ![1967954966365,114988914675,19830531623,449125466]
    | 16 => ![2243559468584,119355817475,23074480621,376173027]
    | 17 => ![2124119610025,117252190462,21255952523,398683891]
    | 18 => ![2448001567105,123403284524,28570178845,342118671]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 133850054, 130061845, 166454040, 182896826],[4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 2908205, 2991359, 2296015, 2079200]⟩,
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 133850054, 130061845, 166454040, 182896826],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 2908205, 2991359, 2296015, 2079200]⟩,
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 133850054, 130061845, 166454040, 182896826],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 2908205, 2991359, 2296015, 2079200]⟩,
⟨53888,113905891428,12102259096,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 153361249, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77574937, 133850054, 130061845, 168504603, 182896826],[3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 2513957, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5159456, 2908205, 2991359, 2261882, 2079200]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 154147314, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77825867, 133850054, 130061845, 168553273, 182896826],[3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 2500872, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5142106, 2908205, 2991359, 2261072, 2079200]⟩,
⟨53272,113905891428,13159462069,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 146172903, 105235633, 202586354, 202586354, 202586354, 202586354, 105235633, 105235633, 105235633, 105235633, 75280246, 133850054, 132313092, 168059528, 184225608],[3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 2637711, 3747829, 1841491, 1841491, 1841491, 1841491, 3747829, 3747829, 3747829, 3747829, 5318122, 2908205, 2941943, 2269291, 2063158]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619601, 138619601, 138619601, 138619601, 161981780, 105969418, 170456466, 199050663, 199050663, 199050663, 105969418, 105969418, 105969418, 105969418, 80326816, 134682058, 130870301, 169038354, 183658571],[2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2370460, 3722326, 2229391, 1884177, 1884177, 1884177, 3722326, 3722326, 3722326, 3722326, 4969179, 2889942, 2973613, 2252997, 2070004]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 158874566, 115389913, 216745918, 216745918, 216745918, 216745918, 115389913, 115389913, 115389913, 115389913, 79334919, 135498228, 133958624, 168845967, 184876504],[2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2422183, 3396381, 1723639, 1723639, 1723639, 1723639, 3396381, 3396381, 3396381, 3396381, 5037763, 2872027, 2905822, 2256200, 2055300]⟩,
⟨46746,114044285285,7944632776,0,0,0,0,[128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 157970190, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 86672045, 133850054, 130061845, 170269067, 182896826],[3034622, 3034622, 3034622, 3034622, 3034622, 3034622, 3034622, 3034622, 3034622, 3034622, 2437237, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 4591208, 2908205, 2991359, 2232511, 2079200]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059793, 133059792, 133059793, 133059793, 133059792, 133059793, 157970190, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 79046221, 133850054, 130061845, 168789972, 182896826],[2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2437237, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5057725, 2908205, 2991359, 2257132, 2079200]⟩,
⟨48940,119355037472,9375814216,0,0,0,0,[151694312, 151694312, 151694312, 151694312, 151694312, 151694312, 151694312, 151694312, 151694312, 151694312, 170456466, 115173299, 216339034, 216339034, 216339034, 216339034, 115173299, 115173299, 115173299, 115173299, 83338324, 137787251, 133887611, 169622463, 185519171],[2541705, 2541705, 2541705, 2541705, 2541705, 2541705, 2541705, 2541705, 2541705, 2541705, 2229391, 3402443, 1726988, 1726988, 1726988, 1726988, 3402443, 3402443, 3402443, 3402443, 4789397, 2821781, 2907381, 2243274, 2047541]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 143618593, 165588722, 108630752, 204049655, 204049655, 204049655, 204049655, 108630752, 108630752, 108630752, 108630752, 81478237, 135579935, 131742767, 169261683, 184480627],[2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2310419, 3629831, 1828148, 1828148, 1828148, 1828148, 3629831, 3629831, 3629831, 3629831, 4899979, 2870233, 2954462, 2249280, 2060079]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 170456466, 134941997, 251394156, 251394156, 250671240, 251394156, 134941997, 134941997, 134941997, 134941997, 86522185, 144456787, 140368388, 170240001, 186030276],[2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2229391, 2884236, 1440680, 1440680, 1444382, 1440680, 2884236, 2884236, 2884236, 2884236, 4600118, 2675380, 2765123, 2232995, 2041371]⟩,
⟨65075,133945714197,20810717487,0,0,0,0,[140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 163277644, 106925554, 200846648, 200846648, 170456466, 200846648, 106925554, 106925554, 106925554, 106925554, 80740486, 135004638, 131183752, 169118589, 183953911],[2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2348889, 3689095, 1862495, 1862495, 2229391, 1862495, 3689095, 3689095, 3689095, 3689095, 4943838, 2882861, 2966732, 2251661, 2066438]⟩]
private theorem success : checkAll pk2_12_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_12_0_0_0 lg mn ≤ 123399344870115247 := by decide +kernel
theorem cert : Cert pk2_12_0_0_0 ![5000000000000,1490000000000,0,0] 123399344870115247 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_12_0_0_0 123399344870115247 ≤ 125929185769435292 := by decide +kernel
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
  | none => ![1614021226407,126622252108,22188557071,438750911]
  | some i => match i.val with
    | 1 => ![440467374901,118902601312,19347307131,406356277]
    | 3 => ![415725093820,118902601312,19347307131,430886211]
    | 4 => ![415725093820,118902601312,19347307131,430886211]
    | 5 => ![1429347366568,106261007803,19317299916,518270891]
    | 7 => ![1460425624068,106261007803,19317299916,518270891]
    | 9 => ![1329850925228,106358697382,19317299916,539582195]
    | 10 => ![1564293050588,106261007803,19317299916,518270891]
    | 12 => ![1392856826407,106619107102,21954881217,513220731]
    | 13 => ![1849896526228,106261007803,19317299916,518270891]
    | 15 => ![1485476934268,106261007803,19317299916,518270891]
    | 16 => ![1663228345228,108726857478,20022990816,498520971]
    | 17 => ![1604608213148,107003070172,19317299916,518270891]
    | 18 => ![1736394826407,109888119938,24992015265,406410167]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,118901821309,19346231419,135946600,2862185,100334165,3945200,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 92126086, 84348781, 153603424, 153603424, 153603424, 153603424, 84348781, 84348781, 84348781, 84348781, 64796372, 126100166, 122531294, 166528777, 182896826],[5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5762733, 5305243, 5305243, 4313204, 4729326, 2509926, 2509926, 2509926, 2509926, 4729326, 4729326, 4729326, 4729326, 6212502, 3096632, 3196514, 2294771, 2079200]⟩,
⟨66736,118901821309,19346231419,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 126100166, 122531294, 166454040, 182896826],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 4374145, 4795028, 2543427, 2543427, 2543427, 2543427, 4795028, 4795028, 4795028, 4795028, 6252044, 3096632, 3196514, 2296015, 2079200]⟩,
⟨66736,118901821309,19346231419,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411047, 126100166, 122531294, 166454040, 182896826],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 4374145, 4795028, 2543427, 2543427, 2543427, 2543427, 4795028, 4795028, 4795028, 4795028, 6252044, 3096632, 3196514, 2296015, 2079200]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 103936882, 116263772, 116263772, 116594897, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72607400, 126100166, 122531294, 168043795, 182896826],[3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3792967, 3371924, 3371924, 3362657, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5525396, 3096632, 3196514, 2269552, 2079200]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[118791706, 118791706, 118791706, 118791706, 118791706, 118791706, 118791706, 103936882, 118791706, 118791706, 118111065, 94272983, 177080332, 177080332, 177080332, 177080332, 94272983, 94272983, 94272983, 94272983, 73091397, 126100166, 122531294, 168137670, 182896826],[3301175, 3301175, 3301175, 3301175, 3301175, 3301175, 3301175, 3792967, 3301175, 3301175, 3320224, 4204814, 2149422, 2149422, 2149422, 2149422, 4204814, 4204814, 4204814, 4204814, 5486883, 3096632, 3196514, 2267990, 2079200]⟩,
⟨53272,106357917379,14750672421,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 111740941, 94272983, 177080332, 177080332, 177080332, 177080332, 94272983, 94272983, 94272983, 94272983, 71057901, 126100167, 122531294, 167743256, 182896826],[3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3966139, 3645821, 3645821, 3521736, 4204814, 2149422, 2149422, 2149422, 2149422, 4204814, 4204814, 4204814, 4204814, 5648691, 3096632, 3196514, 2274555, 2079200]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 103936882, 127240336, 127240336, 123178265, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 74708968, 126100166, 122531294, 168451412, 182896826],[3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3792967, 3064722, 3064722, 3178408, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5358171, 3096632, 3196514, 2262767, 2079200]⟩,
⟨51784,106618327099,12096595698,0,0,0,0,[113295596, 113295596, 113295596, 113295596, 113295596, 113295596, 113295596, 104568773, 113295596, 113295596, 114814686, 103761766, 191432522, 191432522, 191432522, 191432522, 103761766, 103761766, 103761766, 103761766, 72039114, 127727579, 125642004, 167933571, 184121360],[3467703, 3467703, 3467703, 3467703, 3467703, 3467703, 3467703, 3771006, 3467703, 3467703, 3414907, 3800367, 1976150, 1976150, 1976150, 1976150, 3800367, 3800367, 3800367, 3800367, 5570615, 3051086, 3109455, 2271387, 2064417]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 103936882, 128697654, 128697654, 137111487, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 79156784, 126100166, 122531294, 169314106, 182896826],[3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3792967, 3023936, 3023936, 2836615, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5050080, 3096632, 3196514, 2248407, 2079200]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 103936882, 120829392, 120829392, 119333200, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 73481531, 126100166, 122531294, 168213340, 182896826],[3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3792967, 3244146, 3244146, 3286020, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5455840, 3096632, 3196514, 2266730, 2079200]⟩,
⟨48940,108726077475,11586754993,0,0,0,0,[135287768, 135287768, 135287768, 135287768, 135287768, 135287768, 135287768, 124866953, 135287768, 135287768, 128004839, 96811440, 181848515, 181848515, 181848515, 181848515, 96811440, 96811440, 96811440, 96811440, 76249725, 126956588, 123363477, 168750256, 183680927],[2876646, 2876646, 2876646, 2876646, 2876646, 2876646, 2876646, 3131146, 2876646, 2876646, 3043326, 4094053, 2091857, 2091857, 2091857, 2091857, 4094053, 4094053, 4094053, 4094053, 5251087, 3072663, 3173224, 2257793, 2069734]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519584, 130519585, 130519584, 130519584, 130519585, 130519585, 130519585, 113693081, 130519585, 130519585, 125145046, 94272983, 177080332, 177080332, 177080332, 177080332, 94272983, 94272983, 94272983, 94272983, 75336811, 126100167, 122531294, 168573188, 182896826],[2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 3453889, 2981311, 2981311, 3123363, 4204814, 2149422, 2149422, 2149422, 2149422, 4204814, 4204814, 4204814, 4204814, 5314210, 3096632, 3196514, 2260740, 2079200]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 131574278, 114686711, 215425037, 215425037, 215425037, 215425037, 114686711, 114686711, 114686711, 114686711, 77389175, 132744555, 129223530, 168971262, 184980205],[2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2984816, 2746010, 2746010, 2958160, 3419355, 1734511, 1734511, 1734511, 1734511, 3419355, 3419355, 3419355, 3419355, 5172301, 2932472, 3009760, 2254114, 2054048]⟩,
⟨65075,126621472105,22187430862,0,0,0,0,[131285217, 131285217, 131285217, 131285217, 131285217, 131285217, 131285217, 121172708, 131285217, 131285217, 125604246, 104493564, 196278450, 196278450, 196278450, 196278450, 104493564, 104493564, 104493564, 104493564, 75483399, 129548372, 125881909, 168601620, 184674271],[2964505, 2964505, 2964505, 2964505, 2964505, 2964505, 2964505, 3234537, 2964505, 2964505, 3110511, 3773620, 1917646, 1917646, 1917646, 1917646, 3773620, 3773620, 3773620, 3773620, 5304075, 3002630, 3102740, 2260267, 2057742]⟩]
private theorem success : checkAll pk2_12_12_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_12_12_0_0 lg mn ≤ 116665747180058857 := by decide +kernel
theorem cert : Cert pk2_12_12_0_0 ![5000000000000,1490000000000,0,0] 116665747180058857 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_12_12_0_0 116665747180058857 ≤ 119195588079378902 := by decide +kernel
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
  | none => ![1127444780061,95390755862,28059037331,481375329]
  | some i => match i.val with
    | 1 => ![440467389574,115230780851,20175971253,406356056]
    | 3 => ![415725016997,115230780851,20175971253,432164437]
    | 4 => ![415725016997,115230780851,20175971253,432164437]
    | 5 => ![972853664581,91516521892,20145963865,561018497]
    | 7 => ![1171212898421,91516521892,20145963865,561018497]
    | 9 => ![917749058641,91516521892,20145963865,597781271]
    | 10 => ![1064830740141,93619777704,20172581761,561018497]
    | 12 => ![849604378824,93062786965,21517303174,648055243]
    | 13 => ![1231089403201,91516521892,20145963865,561018497]
    | 15 => ![995484926181,92034035251,20145963865,561018497]
    | 16 => ![820727952921,94192022030,20145963865,671121783]
    | 17 => ![1076556554281,93887919877,20145963865,561018497]
    | 18 => ![1044082878881,93145333022,22875171654,521845727]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,115230000848,20174895541,135946600,2862185,100334165,3945200,[67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 55833362, 79506135, 79506135, 62445033, 75623200, 136839670, 136839670, 136839670, 136839670, 75623200, 75623200, 75623200, 75623200, 60738826, 114243557, 119209324, 166063633, 182393695],[5960029, 5960029, 5960029, 5960029, 5960029, 5960029, 5960029, 7241025, 5025924, 5025924, 6453795, 5294408, 2842581, 2842581, 2842581, 2842581, 5294408, 5294408, 5294408, 5294408, 6641769, 3434757, 3289487, 2302514, 2085275]⟩,
⟨66736,115230000848,20174895541,128310011,3034785,94698049,4183354,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 113994462, 119209324, 165988896, 182393695],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3443414, 3289487, 2303758, 2085275]⟩,
⟨66736,115230000848,20174895541,128310011,3034785,94698049,4183354,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 113994462, 119209324, 165988896, 182393695],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3443414, 3289487, 2303758, 2085275]⟩,
⟨53888,91515741889,17069163337,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 116031130, 116031130, 79112747, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 66059558, 117683150, 119209324, 167095636, 182393695],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 4899688, 3378435, 3378435, 5053125, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6088812, 3332200, 3289487, 2285335, 2085275]⟩,
⟨49888,91515741889,14870749438,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 96374955, 136118666, 136118666, 88789750, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 69148688, 119680122, 119209324, 167694800, 182393695],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 4112497, 2858408, 2858408, 4481644, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5808537, 3276310, 3289487, 2275362, 2085275]⟩,
⟨53272,91515741889,17879594584,0,0,0,0,[98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 76424453, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65201390, 117128387, 119209324, 166929187, 182393695],[4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 5175277, 3577373, 3577373, 5239006, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6170939, 3347726, 3289487, 2288106, 2085275]⟩,
⟨58946,93618997701,20171535405,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 83599867, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 67491953, 118609124, 119209324, 167373462, 182393695],[3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 4501912, 3103241, 3103241, 4773848, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5958852, 3306285, 3289487, 2280711, 2085275]⟩,
⟨51784,93062006962,15121299506,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 73099999, 82819159, 155565717, 155565717, 155565717, 155565717, 82819159, 82819159, 82819159, 82819159, 64140145, 116442344, 120826824, 166723349, 183001565],[4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 5555412, 3838681, 3838681, 5486199, 4820261, 2477261, 2477261, 2477261, 2477261, 4820261, 4820261, 4820261, 4820261, 6279844, 3366926, 3244218, 2291532, 2077936]⟩,
⟨46746,91515741889,12801566796,0,0,0,0,[104003973, 104003973, 104003973, 104003973, 104003973, 104003973, 104003973, 100870191, 136118666, 136118666, 91710842, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 70081170, 120282926, 119209324, 167875663, 182393695],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3922550, 2858408, 2858408, 4334168, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5726410, 3259440, 3289487, 2272351, 2085275]⟩,
⟨49416,92033255248,14569376463,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423393, 83182166, 118450550, 118450550, 80216818, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 66412004, 117910989, 119209324, 167163996, 182393695],[3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 4798681, 3310723, 3310723, 4976784, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6056835, 3325823, 3289487, 2284197, 2085275]⟩,
⟨48940,94191242027,14610160894,0,0,0,0,[87740788, 87740788, 87740788, 87740788, 87740788, 87740788, 87740788, 70062265, 99767946, 99767946, 71691251, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 63690440, 116151631, 119209324, 166636125, 182393695],[4534602, 4534602, 4534602, 4534602, 4534602, 4534602, 4534602, 5727915, 3969126, 3969126, 5598295, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6325992, 3375063, 3289487, 2292984, 2085275]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 127117622, 127117622, 84171926, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67674568, 118727176, 119209324, 167408881, 182393695],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 4457466, 3068156, 3068156, 4739840, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5942283, 3302981, 3289487, 2280121, 2085275]⟩,
⟨50132,93144553019,14523007391,0,0,0,0,[111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 86830657, 123645964, 123645964, 82587679, 87703578, 164740504, 164740504, 164740504, 164740504, 87703578, 87703578, 87703578, 87703578, 67168839, 118400246, 122428084, 167310791, 183487761],[3525980, 3525980, 3525980, 3525980, 3525980, 3525980, 3525980, 4581779, 3165318, 3165318, 4834023, 4536481, 2324539, 2324539, 2324539, 2324539, 4536481, 4536481, 4536481, 4536481, 5988168, 3312130, 3199403, 2281754, 2072066]⟩,
⟨65075,95389975859,28057911122,0,0,0,0,[120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 93089053, 132557855, 132557855, 86654507, 104941751, 189891391, 189891391, 189891391, 189891391, 104941751, 104941751, 104941751, 104941751, 68467067, 119239488, 128505477, 167562594, 183696166],[3252505, 3252505, 3252505, 3252505, 3252505, 3252505, 3252505, 4264587, 2936570, 2936570, 4592251, 3758043, 1994756, 1994756, 1994756, 1994756, 3758043, 3758043, 3758043, 3758043, 5870380, 3288643, 3029314, 2277562, 2069550]⟩]
private theorem success : checkAll pk2_12_12_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_12_12_12_0 lg mn ≤ 109638885601484845 := by decide +kernel
theorem cert : Cert pk2_12_12_12_0 ![5000000000000,1490000000000,0,0] 109638885601484845 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_12_12_12_0 109638885601484845 ≤ 112168726500804890 := by decide +kernel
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
  | none => ![1127444855645,95932612503,27957186344,481375275]
  | some i => match i.val with
    | 1 => ![440467374899,115230780851,20175971253,406356056]
    | 3 => ![415725093818,115230780851,20175971253,432164437]
    | 4 => ![415725093818,115230780851,20175971253,432164437]
    | 5 => ![972853649906,91516521892,20145964039,652179435]
    | 7 => ![1171212883746,91516521892,20145964039,652179435]
    | 9 => ![917749043966,91516521892,20145964039,652179435]
    | 10 => ![1064830725466,93619777704,20172581761,652179435]
    | 12 => ![849604455645,93062786965,21517302996,648055243]
    | 13 => ![1231089388526,91516521892,20145964039,652179435]
    | 15 => ![995484911506,92034035251,20145964039,652179435]
    | 16 => ![820727938246,94192022030,20145964039,671121783]
    | 17 => ![1076556539606,93887919877,20145964039,652179435]
    | 18 => ![1044082864206,93145333022,22875171276,592264843]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,115230000848,20174895541,135946600,2862185,100334165,3945200,[67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 55833362, 79506135, 79506135, 114622104, 86762330, 168250965, 168250965, 168250965, 168250965, 86762330, 86762330, 86762330, 86762330, 67388104, 133850054, 130061845, 166528777, 182896826],[5960029, 5960029, 5960029, 5960029, 5960029, 5960029, 5960029, 7241025, 5025924, 5025924, 3421600, 4585841, 2266104, 2266104, 2266104, 2266104, 4585841, 4585841, 4585841, 4585841, 5968274, 2908205, 2991359, 2294771, 2079200]⟩,
⟨66736,115230000848,20174895541,128310011,3034785,94698049,4183354,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002778, 133850054, 130061845, 166454040, 182896826],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 3463552, 4640159, 2266104, 2266104, 2266104, 2266104, 4640159, 4640159, 4640159, 4640159, 6003235, 2908205, 2991359, 2296015, 2079200]⟩,
⟨66736,115230000848,20174895541,128310011,3034785,94698049,4183354,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002779, 133850054, 130061845, 166454040, 182896826],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 3463552, 4640159, 2266104, 2266104, 2266104, 2266104, 4640159, 4640159, 4640159, 4640159, 6003234, 2908205, 2991359, 2296015, 2079200]⟩,
⟨53888,91515741889,17069163337,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 116031130, 116031130, 131289819, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 72708836, 133850054, 130061845, 167560780, 182896826],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 4899688, 3378435, 3378435, 2964404, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5517324, 2908205, 2991359, 2277593, 2079200]⟩,
⟨49888,91515741889,14870749438,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 96374955, 136118666, 136118666, 140966821, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 75797966, 133850054, 130061845, 168159944, 182896826],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 4112497, 2858408, 2858408, 2751987, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5282324, 2908205, 2991359, 2267619, 2079200]⟩,
⟨53272,91515741889,17879594584,0,0,0,0,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 128601524, 89572457, 168250965, 168250965, 168250965, 168250965, 89572457, 89572457, 89572457, 89572457, 71850668, 133850054, 130061845, 167394331, 182896826],[4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 5175277, 3577373, 3577373, 3026626, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5585610, 2908205, 2991359, 2280363, 2079200]⟩,
⟨58946,93618997701,20171535405,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 135776939, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 74141231, 133850054, 130061845, 167838606, 182896826],[3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 4501912, 3103241, 3103241, 2865909, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5403347, 2908205, 2991359, 2272968, 2079200]⟩,
⟨51784,93062006962,15121299506,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 125277070, 94506413, 177518802, 177518802, 177518802, 177518802, 94506413, 94506413, 94506413, 94506413, 70789423, 135514666, 131679345, 167188493, 183504696],[4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 5555412, 3838681, 3838681, 3119668, 4193029, 2144129, 2144129, 2144129, 2144129, 4193029, 4193029, 4193029, 4193029, 5670054, 2871666, 2955854, 2283790, 2071862]⟩,
⟨46746,91515741889,12801566796,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 100870191, 136118666, 136118666, 143887914, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 76730448, 133850054, 130061845, 168340807, 182896826],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3922550, 2858408, 2858408, 2687868, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5217848, 2908205, 2991359, 2264608, 2079200]⟩,
⟨49416,92033255248,14569376463,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423393, 83182166, 118450550, 118450550, 132393890, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 73061282, 133850054, 130061845, 167629140, 182896826],[3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 4798681, 3310723, 3310723, 2940169, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5489280, 2908205, 2991359, 2276455, 2079200]⟩,
⟨48940,94191242027,14610160894,0,0,0,0,[87740788, 87740788, 87740788, 87740788, 87740788, 87740788, 87740788, 70062265, 99767946, 99767946, 123868323, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 70339718, 133850054, 130061845, 167101269, 182896826],[4534602, 4534602, 4534602, 4534602, 4534602, 4534602, 4534602, 5727915, 3969126, 3969126, 3159095, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5705838, 2908205, 2991359, 2285242, 2079200]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 127117622, 127117622, 136348997, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 74323846, 133850054, 130061845, 167874025, 182896826],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 4457466, 3068156, 3068156, 2853352, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5388816, 2908205, 2991359, 2272378, 2079200]⟩,
⟨50132,93144553019,14523007391,0,0,0,0,[111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 86830657, 123645964, 123645964, 134764751, 99390832, 186693589, 186693589, 186693589, 186693589, 99390832, 99390832, 99390832, 99390832, 73818117, 135837280, 133280605, 167775935, 183990892],[3525980, 3525980, 3525980, 3525980, 3525980, 3525980, 3525980, 4581779, 3165318, 3165318, 2888127, 3985061, 2033363, 2033363, 2033363, 2033363, 3985061, 3985061, 3985061, 3985061, 5429057, 2864584, 2920705, 2274011, 2065992]⟩,
⟨65075,95931832500,27956060135,0,0,0,0,[120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 93089053, 132557855, 132557855, 138831578, 105087507, 220827226, 220827226, 220827226, 202924354, 105087507, 105087507, 105087507, 105087507, 75116345, 139095080, 139237891, 168027738, 184199297],[3252505, 3252505, 3252505, 3252505, 3252505, 3252505, 3252505, 4264587, 2936570, 2936570, 2798857, 3752977, 1690043, 1690043, 1690043, 1837411, 3752977, 3752977, 3752977, 3752977, 5329454, 2793073, 2789939, 2269820, 2063476]⟩]
private theorem success : checkAll pk2_12_4_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_12_4_4_0 lg mn ≤ 113933831716296072 := by decide +kernel
theorem cert : Cert pk2_12_4_4_0 ![5000000000000,1490000000000,0,0] 113933831716296072 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_12_4_4_0 113933831716296072 ≤ 116463672615616117 := by decide +kernel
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
  | none => ![2076746925057,133946494200,20811843696,422613585]
  | some i => match i.val with
    | 1 => ![440467567340,116628465585,19860538839,406452313]
    | 3 => ![440467567340,116628465585,19860538839,406452313]
    | 4 => ![440467567340,116628465585,19860538839,406452313]
    | 5 => ![1873480719897,116150328595,20454766050,456874104]
    | 7 => ![1889593410097,116150328595,20454766050,453133144]
    | 9 => ![1726134191760,116150328595,22124784368,497199139]
    | 10 => ![2050184325957,116180657944,20516101950,436033201]
    | 12 => ![1909887791760,118456688853,24061137248,448421512]
    | 13 => ![2456877962497,116150328595,20454766050,439129843]
    | 15 => ![1967954981037,116150328595,20454766050,439129843]
    | 16 => ![2291505391760,120305033737,22930642160,368186503]
    | 17 => ![2124119624697,117252190462,21255953250,398683416]
    | 18 => ![2448001581777,123403284524,26784606272,342118671]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 113994462, 124880455, 165988896, 182393695],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3443414, 3130768, 2303758, 2085275]⟩,
⟨66736,116627685582,19859463127,135946601,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353501, 113994463, 124880455, 165988896, 182393695],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3443414, 3130768, 2303758, 2085275]⟩,
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 113994462, 124880455, 165988896, 182393695],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3443414, 3130768, 2303758, 2085275]⟩,
⟨53888,116149548592,11604538870,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 98623971, 91816082, 136686555, 136686555, 136686555, 136686555, 91816082, 91816082, 91816082, 91816082, 70925659, 120828847, 125616581, 168039459, 183087289],[3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 4017464, 4328855, 2845942, 2845942, 2845942, 2845942, 4328855, 4328855, 4328855, 4328855, 5659214, 3244161, 3110166, 2269625, 2076901]⟩,
⟨49888,116149548592,9533881088,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 99410035, 91816082, 137775991, 137775991, 137775991, 137775991, 91816082, 91816082, 91816082, 91816082, 71176589, 120991062, 125616581, 168088129, 183087289],[3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3984249, 4328855, 2822028, 2822028, 2822028, 2822028, 4328855, 4328855, 4328855, 4328855, 5639247, 3239621, 3110166, 2268814, 2076901]⟩,
⟨53272,116149548592,12686470180,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 91435625, 91816082, 126723965, 126723965, 126723965, 126723965, 91816083, 91816083, 91816083, 91816083, 68630968, 119345441, 127586297, 167594384, 183722477],[3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 4348063, 4328855, 3079174, 3079174, 3079174, 3079174, 4328855, 4328855, 4328855, 4328855, 5855510, 3285677, 3055040, 2277033, 2069233]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619601, 138619600, 138619600, 138619600, 138619600, 138619600, 107244501, 92036715, 148634063, 148634063, 148634063, 148634063, 92036715, 92036715, 92036715, 92036715, 73677538, 122607803, 125688911, 168573210, 183155440],[2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 3678010, 4317716, 2592645, 2592645, 2592645, 2592645, 4317716, 4317716, 4317716, 4317716, 5440243, 3194373, 3108142, 2260740, 2076078]⟩,
⟨51784,118455908850,9455379039,0,0,0,0,[129133696, 129133696, 129133696, 129133696, 129133696, 129133696, 129133696, 129133696, 129133696, 129133696, 100400100, 101599234, 139148158, 139148158, 139148158, 139148158, 101599234, 101599234, 101599234, 101599234, 71492642, 121195374, 129869732, 168149430, 184181861],[3011732, 3011732, 3011732, 3011732, 3011732, 3011732, 3011732, 3011732, 3011732, 3011732, 3942414, 3891745, 2791908, 2791908, 2791908, 2791908, 3891745, 3891745, 3891745, 3891745, 5614098, 3233903, 2995576, 2267794, 2063686]⟩,
⟨46746,116149548592,7490758560,0,0,0,0,[138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 138205169, 127085146, 91816082, 172465344, 172465344, 172465344, 172465344, 91816082, 91816082, 91816082, 91816082, 80011144, 126702170, 125616581, 169801669, 183087289],[2812608, 2812608, 2812608, 2812608, 2812608, 2812608, 2812608, 2812608, 2812608, 2812608, 3069065, 4328855, 2205138, 2205138, 2205138, 2205138, 4328855, 4328855, 4328855, 4328855, 4991006, 3079784, 3110166, 2240291, 2076901]⟩,
⟨49416,116149548592,9374748573,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 103232912, 91816082, 143074255, 143074255, 143074255, 143074255, 91816082, 91816082, 91816083, 91816083, 72396943, 121779960, 125616581, 168324828, 183087289],[2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 3822714, 4328855, 2705728, 2705728, 2705728, 2705728, 4328855, 4328855, 4328855, 4328855, 5542142, 3217542, 3110166, 2264874, 2076901]⟩,
⟨48940,120304253734,9178366776,0,0,0,0,[154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 154936095, 119017404, 100723194, 164950557, 164950557, 164950557, 164950557, 100723194, 100723194, 100723194, 100723194, 77435728, 125037290, 128536601, 169302144, 185135905],[2487742, 2487742, 2487742, 2487742, 2487742, 2487742, 2487742, 2487742, 2487742, 2487742, 3294858, 3928762, 2321042, 2321042, 2321042, 2321042, 3928762, 3928762, 3928762, 3928762, 5169082, 3126379, 3028443, 2248606, 2052168]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 143618593, 143618592, 110851443, 94698049, 153633055, 153633055, 153633055, 153633055, 94698049, 94698049, 94698049, 94698049, 74828959, 123352141, 126561377, 168796539, 183977497],[2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 3552650, 4183354, 2509432, 2509432, 2509432, 2509432, 4183354, 4183354, 4183354, 4183354, 5349326, 3173541, 3083724, 2257022, 2066154]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 126652104, 114586374, 175531767, 175531767, 175531767, 175531767, 114586374, 114586374, 114586374, 114586374, 79872907, 126612807, 133081370, 169774857, 185527145],[2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 3081185, 3422842, 2168118, 2168118, 2168118, 2168118, 3422842, 3422842, 3422842, 3422842, 5000564, 3082285, 2925078, 2240737, 2047445]⟩,
⟨65075,133945714197,20810717487,0,0,0,0,[140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 108540365, 92992851, 150430048, 150430048, 150430048, 150430048, 92992851, 92992851, 92992851, 92992851, 74091208, 122875221, 126002362, 168653445, 183450780],[2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 3632972, 4269444, 2562749, 2562749, 2562749, 2562749, 4269444, 4269444, 4269444, 4269444, 5407327, 3186889, 3099369, 2259404, 2072513]⟩]
private theorem success : checkAll pk2_12_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_12_8_8_0 lg mn ≤ 118754637891912350 := by decide +kernel
theorem cert : Cert pk2_12_8_8_0 ![5000000000000,1490000000000,0,0] 118754637891912350 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_12_8_8_0 118754637891912350 ≤ 121284478791232395 := by decide +kernel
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
  | none => ![1935070114444,114512319441,19814944368,449667204]
  | some i => match i.val with
    | 1 => ![440467644162,116697532895,19844951584,406356398]
    | 3 => ![440467644162,116697532895,19844951584,406356398]
    | 4 => ![440467644162,116697532895,19844951584,406356398]
    | 5 => ![1873480705224,113975738742,19814944368,455933335]
    | 7 => ![1889593395424,113975738742,19814944368,451420667]
    | 9 => ![1726134268583,113975738742,21023495958,497199139]
    | 10 => ![2050184311284,116180657944,20516101968,424394224]
    | 12 => ![1986492671064,115257582050,23134698806,428910459]
    | 13 => ![2457643027484,114028707431,19814944368,449667204]
    | 15 => ![1967954966364,114988914675,19814944368,449667204]
    | 16 => ![2274467529484,119967724850,22760149078,371024551]
    | 17 => ![2124119610024,117252190462,21255953268,398683450]
    | 18 => ![2448001567104,123403284524,28570178678,342118671]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116696752892,19843875872,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 133850054, 130061845, 166454040, 182896826],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 2908205, 2991359, 2296015, 2079200]⟩,
⟨66736,116696752892,19843875872,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 133850054, 130061845, 166454040, 182896826],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 2908205, 2991359, 2296015, 2079200]⟩,
⟨66736,116696752892,19843875872,135946601,2862185,100334165,3945200,[80772199, 80772199, 80772199, 80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 80772199, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 133850054, 130061845, 166454040, 182896826],[4941952, 4941952, 4941952, 4941952, 4941953, 4941952, 4941952, 4941952, 4941952, 4941952, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 2908205, 2991359, 2296015, 2079200]⟩,
⟨53888,113974958739,12086937594,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 153361249, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77574937, 133850054, 130061845, 168504603, 182896826],[3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 2513957, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5159456, 2908205, 2991359, 2261882, 2079200]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 154147314, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77825867, 133850054, 130061845, 168553273, 182896826],[3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 2500872, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5142106, 2908205, 2991359, 2261072, 2079200]⟩,
⟨53272,113974958739,13144901788,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 146172903, 105235633, 202586354, 202586354, 202586354, 202586354, 105235633, 105235633, 105235633, 105235633, 75280246, 133850055, 131487379, 168059528, 184225608],[3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 2637711, 3747829, 1841491, 1841491, 1841491, 1841491, 3747829, 3747829, 3747829, 3747829, 5318122, 2908205, 2960068, 2269291, 2063158]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619600, 138619600, 138619600, 138619600, 161981780, 106025487, 199155982, 199155982, 199155982, 199155982, 106025487, 106025487, 106025487, 106025487, 80326816, 134700974, 130888683, 169038354, 183675890],[2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2370460, 3720377, 1882906, 1882906, 1882906, 1882906, 3720377, 3720377, 3720377, 3720377, 4969179, 2889527, 2973209, 2252997, 2069795]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 158874566, 115445983, 216851237, 216851237, 216851237, 216851237, 115445983, 115445983, 115445983, 115445983, 79334919, 135413963, 133977005, 168845967, 184876504],[2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2422183, 3394812, 1722772, 1722772, 1722772, 1722772, 3394812, 3394812, 3394812, 3394812, 5037763, 2873876, 2905419, 2256200, 2055300]⟩,
⟨46746,114027927428,7948159370,0,0,0,0,[128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 128185038, 181859745, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 86672336, 133850054, 130061845, 170269124, 182896826],[3038283, 3038283, 3038283, 3038283, 3038283, 3038283, 3038283, 3038283, 3038283, 3038283, 2091721, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 4591191, 2908205, 2991359, 2232510, 2079200]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 133059793, 157970190, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 79046221, 133850054, 130061845, 168789972, 182896826],[2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2437237, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5057725, 2908205, 2991359, 2257132, 2079200]⟩,
⟨48940,119966944847,9248530741,0,0,0,0,[153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 153784110, 172923486, 114098680, 214320492, 214320492, 214320492, 214320492, 114098680, 114098680, 114098680, 114098680, 83819669, 137424697, 133535319, 169715824, 185596441],[2506918, 2506918, 2506918, 2506918, 2506918, 2506918, 2506918, 2506918, 2506918, 2506918, 2199607, 3439792, 1743604, 1743604, 1743604, 1743604, 3439792, 3439792, 3439792, 3439792, 4760781, 2829739, 2915114, 2241720, 2046608]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 165588722, 108686821, 204154974, 204154974, 204154974, 204154974, 108686821, 108686821, 108686821, 108686821, 81478237, 135598852, 131761148, 169261683, 184497947],[2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2310419, 3627882, 1827281, 1827281, 1827281, 1827281, 3627882, 3627882, 3627882, 3627882, 4899979, 2869818, 2954058, 2249280, 2059870]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 181389383, 134998067, 250671240, 251394156, 250671240, 250671240, 134998067, 134998067, 134998067, 134998067, 86522185, 144475704, 140386769, 170240001, 186030276],[2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2097400, 2883006, 1444382, 1440680, 1444382, 1444382, 2883006, 2883006, 2883006, 2883006, 4600118, 2674965, 2764720, 2232995, 2041371]⟩,
⟨57995,114511539438,19353456226,0,0,0,0,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 156365898, 103503336, 170456466, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 78534092, 133850054, 130061845, 168690640, 182896826],[2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2463942, 3811287, 2229391, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5093136, 2908205, 2991359, 2258785, 2079200]⟩]
private theorem success : checkAll pk2_13_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_0_0_0 lg mn ≤ 120316113407082539 := by decide +kernel
theorem cert : Cert pk2_13_0_0_0 ![5000000000000,1490000000000,0,0] 120316113407082539 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_0_0_0 120316113407082539 ≤ 122762964493354794 := by decide +kernel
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
  | none => ![1496253614061,117139475511,18858678634,476503411]
  | some i => match i.val with
    | 1 => ![440467389574,121053098501,18861978427,406356277]
    | 3 => ![415725016997,121514578049,18861978427,430886211]
    | 4 => ![415725016997,121514578049,18861978427,430886211]
    | 5 => ![1429347381241,106261007803,18831971040,499046022]
    | 7 => ![1448792190341,106261007803,18831971040,492494071]
    | 9 => ![1329850939901,106261007803,18831971040,539582195]
    | 10 => ![1564293065261,106261007803,18831971040,465737887]
    | 12 => ![1379338349584,107183651210,21745109428,518876847]
    | 13 => ![1850476558021,106261007803,18831971040,465737887]
    | 15 => ![1485476948941,106261007803,18831971040,480134295]
    | 16 => ![1651501221521,108173867262,19881814740,430351176]
    | 17 => ![1604608227821,107003070172,19317299640,441238568]
    | 18 => ![1736394749584,109888119938,24992015780,410641096]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2862185,100334165,3945200,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 64753350, 78418656, 107964386, 107964386, 107964386, 107964386, 78418656, 78418656, 78418656, 78418656, 60738826, 114243557, 123759296, 166063633, 182393695],[5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5762733, 5305243, 5305243, 6216917, 5101118, 3652991, 3652991, 3652991, 3652991, 5101118, 5101118, 5101118, 5101118, 6641769, 3434757, 3162146, 2302514, 2085275]⟩,
⟨66736,121052318498,18860902715,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956849, 76956849, 76956849, 76956849, 60353500, 113994462, 123759296, 165988896, 182393695],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 6340786, 5202194, 3722938, 3722938, 3722938, 3722938, 5202194, 5202194, 5202194, 5202194, 6686174, 3443414, 3162146, 2303758, 2085275]⟩,
⟨66736,121052318498,18860902715,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956849, 105951815, 105951815, 105951815, 105951815, 76956849, 76956849, 76956849, 76956849, 60353500, 113994462, 123759296, 165988896, 182393695],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 6340786, 5202194, 3722938, 3722938, 3722938, 3722938, 5202194, 5202194, 5202194, 5202194, 6686174, 3443414, 3162146, 2303758, 2085275]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 89222161, 87986220, 148761661, 148761661, 148761661, 148761661, 87986220, 87986220, 87986220, 87986220, 68549854, 119293005, 123759296, 167578651, 182393695],[3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3675792, 3371924, 3371924, 4459813, 4522211, 2590521, 2590521, 2590521, 2590521, 4522211, 4522211, 4522211, 4522211, 5862869, 3287145, 3162146, 2277295, 2085275]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 108768140, 117845422, 117845422, 90170781, 87986220, 150343311, 150343311, 150343311, 150343311, 87986220, 87986220, 87986220, 87986220, 68852676, 119488765, 123759296, 167637386, 182393695],[3327658, 3327658, 3327658, 3327658, 3327658, 3327658, 3327658, 3625056, 3327658, 3327658, 4411920, 4522211, 2564193, 2564193, 2564193, 2564193, 4522211, 4522211, 4522211, 4522211, 5835394, 3281666, 3162146, 2276317, 2085275]⟩,
⟨53272,106260227800,14771266645,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 84368205, 87986220, 140668575, 140668575, 140668575, 140668575, 87986220, 87986220, 87986220, 87986220, 67000355, 118291330, 123759296, 167278112, 182393695],[3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3966139, 3645821, 3645821, 4728171, 4522211, 2758534, 2758534, 2758534, 2758534, 4522211, 4522211, 4522211, 4522211, 6003454, 3315179, 3162146, 2282298, 2085275]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 109283336, 127240336, 127240336, 95805530, 87986220, 159738225, 159738225, 159738225, 159738225, 87986220, 87986220, 87986220, 87986220, 70651422, 120651566, 123759296, 167986268, 182393695],[3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3607150, 3064722, 3064722, 4136558, 4522211, 2407806, 2407806, 2407806, 2407806, 4522211, 4522211, 4522211, 4522211, 5681035, 3249123, 3162146, 2270510, 2085275]⟩,
⟨51784,107182871207,11970633882,0,0,0,0,[112196002, 112196002, 112196002, 112196002, 112196002, 112196002, 112196002, 103553878, 112196002, 112196002, 86782452, 94698049, 144693891, 144693891, 144693891, 144693891, 94698049, 94698049, 94698049, 94698049, 67771040, 118789540, 127194955, 167427593, 183584433],[3505920, 3505920, 3505920, 3505920, 3505920, 3505920, 3505920, 3809151, 3505920, 3505920, 4584645, 4183354, 2670176, 2670176, 2670176, 2670176, 4183354, 4183354, 4183354, 4183354, 5933531, 3301235, 3065992, 2279810, 2070899]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240337, 127240337, 127240337, 127240337, 127240337, 127240337, 127240337, 109283336, 127240337, 127240337, 109767061, 87986220, 165271414, 165271414, 165271414, 165271414, 87986220, 87986220, 87986220, 87986220, 75108275, 123532705, 123759296, 168850714, 182393695],[3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3607150, 3064722, 3064722, 3590338, 4522211, 2315701, 2315701, 2315701, 2315701, 4522211, 4522211, 4522211, 4522211, 5330012, 3168488, 3162146, 2256121, 2085275]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 109283336, 120829392, 120829392, 91960464, 87986220, 153327281, 153327281, 153327281, 153327281, 87986220, 87986220, 87986220, 87986220, 69423985, 119858089, 123759296, 167748196, 182393695],[3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3607150, 3244146, 3244146, 4321566, 4522211, 2514522, 2514522, 2514522, 2514522, 4522211, 4522211, 4522211, 4522211, 5783560, 3271330, 3162146, 2274473, 2085275]⟩,
⟨48940,108173087259,11701783050,0,0,0,0,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 100059992, 91762637, 166831765, 166831765, 166831765, 166831765, 91762637, 91762637, 91762637, 91762637, 72009548, 121529528, 124997319, 168249689, 183560188],[2897585, 2897585, 2897585, 2897585, 2897585, 2897585, 2897585, 3155786, 2897585, 2897585, 3956785, 4331553, 2289728, 2289728, 2289728, 2289728, 4331553, 4331553, 4331553, 4331553, 5572967, 3224551, 3127498, 2266125, 2071192]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519585, 130519585, 130519584, 130519585, 130519585, 116942536, 130519585, 130519585, 97772310, 89732007, 163017473, 163017473, 163017473, 163017473, 89732007, 89732007, 89732007, 89732007, 71279265, 121057436, 124331617, 168108044, 182932949],[2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 3352928, 2981311, 2981311, 4053451, 4434073, 2353220, 2353220, 2353220, 2353220, 4434073, 4434073, 4434073, 4434073, 5631077, 3237763, 3146129, 2268483, 2078764]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 104201542, 104301572, 173737043, 173737043, 173737043, 173737043, 104301572, 104301572, 104301572, 104301572, 73331629, 122384190, 131023854, 168506118, 184477074],[2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2984816, 2746010, 2746010, 3783769, 3780292, 2189785, 2189785, 2189785, 2189785, 3780292, 3780292, 3780292, 3780292, 5467768, 3200631, 2970242, 2261857, 2060122]⟩,
⟨57995,117138695508,18857591365,0,0,0,0,[121705977, 121705977, 121705977, 121705977, 121705977, 121705977, 121705977, 112331328, 121705977, 121705977, 92486210, 87986220, 154203866, 154203866, 154203866, 154203866, 87986220, 87986220, 87986220, 87986220, 69591816, 119966583, 123759296, 167780748, 182393695],[3219613, 3219613, 3219613, 3219613, 3219613, 3219613, 3219613, 3501217, 3219613, 3219613, 4295022, 4522211, 2499931, 2499931, 2499931, 2499931, 4522211, 4522211, 4522211, 4522211, 5768333, 3268293, 3162146, 2273931, 2085275]⟩]
private theorem success : checkAll pk2_13_12_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_12_8_0 lg mn ≤ 110761041119527324 := by decide +kernel
theorem cert : Cert pk2_13_12_8_0 ![5000000000000,1490000000000,0,0] 110761041119527324 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_12_8_0 110761041119527324 ≤ 113207892205799579 := by decide +kernel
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
  | none => ![1394321880688,103712360833,18831971211,512607715]
  | some i => match i.val with
    | 1 => ![440467374901,121053098501,18861978427,406356277]
    | 3 => ![415725093820,121929697175,18861978427,430886211]
    | 4 => ![415725093820,121929697175,18861978427,430886211]
    | 5 => ![1429347366568,104121382481,18831971211,499046230]
    | 7 => ![1448792175668,104165400827,18831971211,498110079]
    | 9 => ![1329850925228,103810050413,18831971211,539582195]
    | 10 => ![1564293050588,106261007803,18831971211,462715802]
    | 12 => ![1446249303808,104389369033,20935906113,493350843]
    | 13 => ![1850476543348,103908820083,18831971211,503562251]
    | 15 => ![1485476934268,105011343690,18831971211,480134295]
    | 16 => ![1651501206848,108029643115,19881814911,428843267]
    | 17 => ![1604608213148,107003070172,19317299811,441238398]
    | 18 => ![1736394826407,109888119938,24992015617,406410167]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2862185,100334165,3945200,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 92126086, 84348781, 153603424, 153603424, 153603424, 153603424, 84348781, 84348781, 84348781, 84348781, 64796372, 126100166, 122531294, 166528777, 182896826],[5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5762733, 5305243, 5305243, 4313204, 4729326, 2509926, 2509926, 2509926, 2509926, 4729326, 4729326, 4729326, 4729326, 6212502, 3096632, 3196514, 2294771, 2079200]⟩,
⟨66736,121052318498,18860902715,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 126100166, 122531294, 166454040, 182896826],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 4374145, 4795028, 2543427, 2543427, 2543427, 2543427, 4795028, 4795028, 4795028, 4795028, 6252044, 3096632, 3196514, 2296015, 2079200]⟩,
⟨66736,121052318498,18860902715,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 126100167, 122531294, 166454040, 182896826],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 4374145, 4795028, 2543427, 2543427, 2543427, 2543427, 4795028, 4795028, 4795028, 4795028, 6252044, 3096632, 3196514, 2296015, 2079200]⟩,
⟨53888,104120602478,14272972297,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 116594897, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72607400, 126100166, 122531294, 168043795, 182896826],[3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3675792, 3371924, 3371924, 3362657, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5525396, 3096632, 3196514, 2269552, 2079200]⟩,
⟨49888,104164620824,12130393371,0,0,0,0,[116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 108768140, 117845422, 117845422, 117543516, 94272983, 177080332, 177080332, 177080332, 177080332, 94272983, 94272983, 94272983, 94272983, 72910222, 126100166, 122531294, 168102530, 182896826],[3365604, 3365604, 3365604, 3365604, 3365604, 3365604, 3365604, 3625056, 3327658, 3327658, 3336108, 4204814, 2149422, 2149422, 2149422, 2149422, 4204814, 4204814, 4204814, 4204814, 5501300, 3096632, 3196514, 2268575, 2079200]⟩,
⟨53272,103809270410,15287960098,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 111740941, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 71057901, 126100166, 122531294, 167743256, 182896826],[3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3966139, 3645821, 3645821, 3521736, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5648691, 3096632, 3196514, 2274555, 2079200]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 117439392, 127240336, 127240336, 123178265, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 74708968, 126100166, 122531294, 168451412, 182896826],[3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3339022, 3064722, 3064722, 3178408, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5358171, 3096632, 3196514, 2262767, 2079200]⟩,
⟨51784,104388589030,12594097761,0,0,0,0,[117638579, 117638579, 117638579, 117638579, 117638579, 117638579, 117638579, 108577229, 117638579, 117638579, 117419459, 101842175, 191298138, 191298138, 191298138, 191298138, 101842175, 101842175, 101842175, 101842175, 72870620, 128653850, 125012704, 168094849, 184254841],[3333447, 3333447, 3333447, 3333447, 3333447, 3333447, 3333447, 3631691, 3333447, 3333447, 3339580, 3881479, 1977773, 1977773, 1977773, 1977773, 3881479, 3881479, 3881479, 3881479, 5504451, 3025162, 3127067, 2268703, 2062805]⟩,
⟨46746,103908040080,10129908286,0,0,0,0,[115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 106519812, 127240336, 127240336, 137139796, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 79165821, 126100166, 122531294, 169315858, 182896826],[3402443, 3402443, 3402443, 3402443, 3402443, 3402443, 3402443, 3703197, 3064722, 3064722, 2835993, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5049455, 3096632, 3196514, 2248378, 2079200]⟩,
⟨49416,105010563687,11774075901,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 111522264, 120829392, 120829392, 119333200, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 73481531, 126100166, 122531294, 168213340, 182896826],[3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3529336, 3244146, 3244146, 3286020, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5455840, 3096632, 3196514, 2266730, 2079200]⟩,
⟨48940,108028863112,11731783261,0,0,0,0,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 127432728, 98049399, 184173871, 184173871, 184173871, 184173871, 98049399, 98049399, 98049399, 98049399, 76067094, 127374249, 123769317, 168714833, 184063319],[2897585, 2897585, 2897585, 2897585, 2897585, 2897585, 2897585, 3155786, 2897585, 2897585, 3059338, 4041743, 2063783, 2063783, 2063783, 2063783, 4041743, 4041743, 4041743, 4041743, 5263715, 3060974, 3161866, 2258382, 2065118]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 120466049, 130519585, 130519585, 125145046, 96018769, 180359580, 180359580, 180359580, 180359580, 96018769, 96018769, 96018769, 96018769, 75336811, 126689158, 123103615, 168573188, 183436080],[2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 3254315, 2981311, 2981311, 3123363, 4127547, 2109832, 2109832, 2109832, 2109832, 4127547, 4127547, 4127547, 4127547, 5314210, 3080148, 3180497, 2260740, 2072690]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 131574278, 116432497, 218704285, 218704285, 218704285, 218704285, 116432497, 116432497, 116432497, 116432497, 77389175, 133576313, 129795852, 168971262, 184980205],[2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2984816, 2746010, 2746010, 2958160, 3367202, 1707518, 1707518, 1707518, 1707518, 3367202, 3367202, 3367202, 3367202, 5172301, 2914214, 2997198, 2254114, 2054048]⟩,
⟨51867,103711580830,16957365854,0,0,0,0,[113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 103936882, 113414793, 113414793, 114886177, 94272983, 177080332, 177080332, 177080332, 177080332, 94272983, 94272983, 94272983, 94272983, 72061936, 126100166, 122531294, 167937997, 182896826],[3463561, 3463561, 3463561, 3463561, 3463561, 3463561, 3463561, 3792967, 3463561, 3463561, 3412422, 4204814, 2149422, 2149422, 2149422, 2149422, 4204814, 4204814, 4204814, 4204814, 5568799, 3096632, 3196514, 2271314, 2079200]⟩]
private theorem success : checkAll pk2_13_13_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_13_0_0 lg mn ≤ 111778112730010005 := by decide +kernel
theorem cert : Cert pk2_13_13_0_0 ![5000000000000,1490000000000,0,0] 111778112730010005 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_13_0_0 111778112730010005 ≤ 114153133085440896 := by decide +kernel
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
  | none => ![960284640621,102964517903,17100209986,569343367]
  | some i => match i.val with
    | 1 => ![440467567339,128832512484,17106304006,407634407]
    | 3 => ![440467567339,128832512484,17106304006,407634555]
    | 4 => ![440467567339,128832512484,17106304006,407634555]
    | 5 => ![972853664581,93887919877,17076296618,561014815]
    | 7 => ![1058282378824,93887919877,18092905118,514037395]
    | 9 => ![917749058641,95216902537,17100539285,597781271]
    | 10 => ![1064830778824,99418893596,18889187285,510436555]
    | 12 => ![849604378824,98606248186,20530263401,648055243]
    | 13 => ![1234759534361,93887919877,17076296618,503991816]
    | 15 => ![995484926181,93887919877,17076296618,548569791]
    | 16 => ![966371840841,93898957100,17076296618,565273811]
    | 17 => ![1076556554281,93887919877,17101068729,503992136]
    | 18 => ![1020028378824,94085918962,21098855033,535073523]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2862185,100334165,3945200,[64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 53975814, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353501, 113994462, 122067307, 165988896, 182393695],[6208656, 6208656, 6208656, 6208656, 6208656, 6208656, 6208656, 7499152, 5208821, 5208821, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3443414, 3209500, 2303758, 2085275]⟩,
⟨66736,128831732481,17105228294,135946600,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 113994462, 122067307, 165988896, 182393695],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3443414, 3209500, 2303758, 2085275]⟩,
⟨66736,128831732481,17105228294,135946600,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 113994462, 122067307, 165988896, 182393695],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3443414, 3209500, 2303758, 2085275]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 79112747, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66059558, 117683150, 122067307, 167095636, 182393695],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 4899688, 3396724, 3396724, 5053125, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6088812, 3332200, 3209500, 2285335, 2085275]⟩,
⟨49888,93887139874,14356990481,0,0,0,0,[113136829, 113136829, 113136829, 113136829, 113136829, 113136829, 113136829, 87896692, 122246649, 122246649, 83280409, 81542068, 153166858, 153166858, 153166858, 153166858, 81542068, 81542068, 81542068, 81542068, 67389975, 118543200, 123266138, 167353682, 183523260],[3473221, 3473221, 3473221, 3473221, 3473221, 3473221, 3473221, 4526731, 3204481, 3204481, 4792840, 4896184, 2517193, 2517193, 2517193, 2517193, 4896184, 4896184, 4896184, 4896184, 5968104, 3308130, 3175948, 2281040, 2071638]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 76424453, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65201390, 117128387, 122067307, 166929187, 182393695],[4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 5175277, 3577373, 3577373, 5239006, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6170939, 3347726, 3209500, 2288106, 2085275]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 83599867, 84310644, 158367291, 158367291, 158367291, 158367291, 84310644, 84310644, 84310644, 84310644, 67491953, 118609124, 124173761, 167373462, 183539631],[3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 4501912, 3103241, 3103241, 4773848, 4731593, 2430627, 2430627, 2430627, 2430627, 4731593, 4731593, 4731593, 4731593, 5958852, 3306285, 3150547, 2280711, 2071440]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 73099999, 88526750, 160188558, 160188558, 160188558, 160188558, 88526750, 88526750, 88526750, 88526750, 64140145, 116442344, 126140736, 166723349, 183001565],[4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 5555412, 3838681, 3838681, 5486199, 4494922, 2400310, 2400310, 2400310, 2400310, 4494922, 4494922, 4494922, 4494922, 6279844, 3366926, 3095497, 2291532, 2077936]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 101145736, 115377671, 115377671, 91889896, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 70138328, 120319876, 122067307, 167886749, 182393695],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3910907, 3396724, 3396724, 4325128, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5721862, 3258406, 3209500, 2272167, 2085275]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 80216818, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 66412004, 117910989, 122067307, 167163996, 182393695],[3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 4798681, 3396724, 3396724, 4976784, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6056835, 3325823, 3209500, 2284197, 2085275]⟩,
⟨48940,93898177097,14671121628,0,0,0,0,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 78796525, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65958612, 117617894, 122067307, 167076057, 182393695],[3819413, 3819413, 3819413, 3819413, 3819413, 3819413, 3819413, 4928618, 3397829, 3397829, 5074990, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6097971, 3334026, 3209500, 2285661, 2085275]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 84171926, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67674568, 118727176, 122067307, 167408881, 182393695],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 4457466, 3396724, 3396724, 4739840, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5942283, 3302981, 3209500, 2280121, 2085275]⟩,
⟨50132,94085138959,14317857687,0,0,0,0,[109047213, 109047213, 109047213, 109047213, 109047213, 109047213, 109047213, 85024750, 121074371, 121074371, 81414166, 92355918, 173479360, 173479360, 173479360, 173479360, 92355918, 92355918, 92355918, 92355918, 66794225, 118158077, 126811245, 167238131, 183427625],[3615357, 3615357, 3615357, 3615357, 3615357, 3615357, 3615357, 4689140, 3237289, 3237289, 4903788, 4301600, 2192896, 2192896, 2192896, 2192896, 4301600, 4301600, 4301600, 4301600, 6022156, 3318908, 3076731, 2282963, 2072792]⟩,
⟨51867,102963737900,17099156421,0,0,0,0,[102660274, 102660273, 102660274, 102660274, 102660273, 102660274, 102660274, 80539507, 114687431, 114687431, 78499567, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 65863816, 117556613, 122067307, 167057670, 182393695],[3846910, 3846910, 3846910, 3846910, 3846910, 3846910, 3846910, 4955786, 3419330, 3419330, 5095523, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6106572, 3335741, 3209500, 2285967, 2085275]⟩]
private theorem success : checkAll pk2_13_13_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_13_12_0 lg mn ≤ 103502220146259255 := by decide +kernel
theorem cert : Cert pk2_13_13_12_0 ![5000000000000,1490000000000,0,0] 103502220146259255 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_13_12_0 103502220146259255 ≤ 105877240501690146 := by decide +kernel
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
  | none => ![1036033802428,93887919877,17076296791,526271963]
  | some i => match i.val with
    | 1 => ![440467644162,128832512484,17106304006,407634407]
    | 3 => ![440467644162,128832512484,17106304006,407634555]
    | 4 => ![440467644162,128832512484,17106304006,407634555]
    | 5 => ![972853649908,93887919877,17076296791,561014815]
    | 7 => ![1047918055647,94230904111,18360381901,519736875]
    | 9 => ![917749043968,95216902537,17100539285,597781271]
    | 10 => ![1064830855647,99418893596,18889187285,510436555]
    | 12 => ![849604455647,97522802400,20530262957,648055243]
    | 13 => ![1234759519688,93887919877,17076296791,503991505]
    | 15 => ![995484911508,93887919877,17076296791,548569791]
    | 16 => ![966371826168,93898957100,17076296791,565273811]
    | 17 => ![1076556539608,93887919877,17101068729,503991505]
    | 18 => ![1018357255647,94151253842,21117238381,535992307]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2862185,100334165,3945200,[64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 53975814, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 126100166, 122531294, 166454040, 182896826],[6208656, 6208656, 6208656, 6208656, 6208656, 6208656, 6208656, 7499152, 5208821, 5208821, 4528291, 4961217, 2434963, 2434963, 2434963, 2434963, 4961217, 4961217, 4961217, 4961217, 6252044, 3096632, 3196514, 2296015, 2079200]⟩,
⟨66736,128831732481,17105228294,135946600,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 126100166, 122531294, 166454040, 182896826],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 4528291, 4961217, 2434963, 2434963, 2434963, 2434963, 4961217, 4961217, 4961217, 4961217, 6252044, 3096632, 3196514, 2296015, 2079200]⟩,
⟨66736,128831732481,17105228294,135946600,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 126100166, 122531294, 166454040, 182896826],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 4528291, 4961217, 2434963, 2434963, 2434963, 2434963, 4961217, 4961217, 4961217, 4961217, 6252044, 3096632, 3196514, 2296015, 2079200]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 105740591, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70117104, 126100166, 122531294, 167560780, 182896826],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 4899688, 3396724, 3396724, 3730279, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5723551, 3096632, 3196514, 2277593, 2079200]⟩,
⟨49888,94230124108,14282683585,0,0,0,0,[112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 87118573, 124055953, 124055953, 109402617, 88792057, 166785079, 166785079, 166785079, 166785079, 88792057, 88792057, 88792057, 88792057, 71286110, 127658887, 124045900, 167787519, 184000480],[3511731, 3511731, 3511731, 3511731, 3511731, 3511731, 3511731, 4566016, 3153844, 3153844, 3603005, 4481527, 2290505, 2290505, 2290505, 2290505, 4481527, 4481527, 4481527, 4481527, 5630532, 3053008, 3154125, 2273818, 2065876]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 103052297, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 69258936, 126100166, 122531294, 167394331, 182896826],[4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 5175277, 3577373, 3577373, 3830346, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5798535, 3096632, 3196514, 2280363, 2079200]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 110227711, 90597406, 170176208, 170176208, 170176208, 170176208, 90597406, 90597406, 90597406, 90597406, 71549499, 128267973, 124637748, 167838606, 184042762],[3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 4501912, 3103241, 3103241, 3574328, 4390382, 2234056, 2234056, 2234056, 2234056, 4390382, 4390382, 4390382, 4390382, 5609574, 3035961, 3137561, 2272968, 2065366]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 99727843, 91308796, 181446440, 181446440, 181446440, 181446440, 91308796, 91308796, 91308796, 91308796, 68197691, 128548048, 126604722, 167188493, 183504696],[4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 5555412, 3838681, 3838681, 3970820, 4354466, 2096711, 2096711, 2096711, 2096711, 4354466, 4354466, 4354466, 4354466, 5894821, 3028123, 3082511, 2283790, 2071862]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 101145736, 115377671, 115377671, 118517741, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 74195874, 126100166, 122531294, 168351893, 182896826],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3910907, 3396724, 3396724, 3308842, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5398999, 3096632, 3196514, 2264424, 2079200]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 106844663, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 70469550, 126100166, 122531294, 167629140, 182896826],[3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 4798681, 3396724, 3396724, 3691907, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5695507, 3096632, 3196514, 2276455, 2079200]⟩,
⟨48940,93898177097,14671121628,0,0,0,0,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 105424369, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70016158, 126100166, 122531294, 167541201, 182896826],[3819413, 3819413, 3819413, 3819413, 3819413, 3819413, 3819413, 4928618, 3397829, 3397829, 3741269, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5731584, 3096632, 3196514, 2277919, 2079200]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 110799770, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 71732114, 126100166, 122531294, 167874025, 182896826],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 4457466, 3396724, 3396724, 3554446, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5595043, 3096632, 3196514, 2272378, 2079200]⟩,
⟨50132,94150473839,14303607600,0,0,0,0,[108868586, 108868586, 108868586, 108868586, 108868586, 108868586, 108868586, 84899308, 120895743, 120895743, 107960495, 98708807, 185412488, 185412488, 185412488, 185412488, 98708807, 98708807, 98708807, 98708807, 70825750, 127296910, 127296910, 167698228, 183926578],[3621565, 3621565, 3621565, 3621565, 3621565, 3621565, 3621565, 4696597, 3242289, 3242289, 3653126, 4013880, 2048829, 2048829, 2048829, 2048829, 4013880, 4013880, 4013880, 4013880, 5667163, 3063139, 3063139, 2275305, 2066768]⟩,
⟨45067,93887139874,13881537132,0,0,0,0,[110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 110758329, 86226384, 115377671, 115377671, 108822855, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 71101036, 126100166, 122531294, 167751622, 182896826],[3555887, 3555887, 3555887, 3555887, 3555887, 3555887, 3555887, 4617703, 3396724, 3396724, 3623154, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5645259, 3096632, 3196514, 2274416, 2079200]⟩]
private theorem success : checkAll pk2_13_13_5_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_13_5_0 lg mn ≤ 105179267972351138 := by decide +kernel
theorem cert : Cert pk2_13_13_5_0 ![5000000000000,1490000000000,0,0] 105179267972351138 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_13_5_0 105179267972351138 ≤ 107525687318765559 := by decide +kernel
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
  | none => ![1281212266820,106261007803,18831971039,559932343]
  | some i => match i.val with
    | 1 => ![440467389573,121053098501,18861978427,406356277]
    | 3 => ![415725016996,121053098501,18861978427,430886211]
    | 4 => ![415725016996,121053098501,18861978427,430886211]
    | 5 => ![1429347381240,106261007803,18831971039,499046022]
    | 7 => ![1448792190340,106261007803,18831971039,492494071]
    | 9 => ![1329850939900,106261007803,18831971039,539582195]
    | 10 => ![1564293065260,106261007803,18831971039,465737887]
    | 12 => ![1379338349583,107183651210,21745109427,518876847]
    | 13 => ![1850476558020,106261007803,18831971039,465737887]
    | 15 => ![1485476948940,106261007803,18831971039,480134295]
    | 16 => ![1651501221520,108173867262,19881814739,430351176]
    | 17 => ![1604608227820,107003070172,19317299639,441238568]
    | 18 => ![1736394749583,109888119938,24992015779,410641096]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2862185,100334165,3945200,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 64753350, 78418656, 107964386, 107964386, 107964386, 107964386, 78418656, 78418656, 78418656, 78418656, 60738826, 114243557, 123759296, 166063633, 182393695],[5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5762733, 5305243, 5305243, 6216917, 5101118, 3652991, 3652991, 3652991, 3652991, 5101118, 5101118, 5101118, 5101118, 6641769, 3434757, 3162146, 2302514, 2085275]⟩,
⟨66736,121052318498,18860902715,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956849, 105951815, 105951815, 105951815, 105951815, 76956849, 76956849, 76956849, 76956849, 60353500, 113994462, 123759296, 165988896, 182393695],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 6340786, 5202194, 3722938, 3722938, 3722938, 3722938, 5202194, 5202194, 5202194, 5202194, 6686174, 3443414, 3162146, 2303758, 2085275]⟩,
⟨66736,121052318498,18860902715,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 113994462, 123759296, 165988896, 182393695],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 6340786, 5202194, 3722938, 3722938, 3722938, 3722938, 5202194, 5202194, 5202194, 5202194, 6686174, 3443414, 3162146, 2303758, 2085275]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 89222161, 87986220, 148761661, 148761661, 148761661, 148761661, 87986220, 87986220, 87986220, 87986220, 68549854, 119293005, 123759296, 167578651, 182393695],[3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3675792, 3371924, 3371924, 4459813, 4522211, 2590521, 2590521, 2590521, 2590521, 4522211, 4522211, 4522211, 4522211, 5862869, 3287145, 3162146, 2277295, 2085275]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 108768140, 117845422, 117845422, 90170781, 87986220, 150343311, 150343311, 150343311, 150343311, 87986220, 87986220, 87986220, 87986220, 68852676, 119488765, 123759296, 167637386, 182393695],[3327658, 3327658, 3327658, 3327658, 3327658, 3327658, 3327658, 3625056, 3327658, 3327658, 4411920, 4522211, 2564193, 2564193, 2564193, 2564193, 4522211, 4522211, 4522211, 4522211, 5835394, 3281666, 3162146, 2276317, 2085275]⟩,
⟨53272,106260227800,14771266645,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 84368205, 87986220, 140668575, 140668575, 140668575, 140668575, 87986220, 87986220, 87986220, 87986220, 67000355, 118291330, 123759296, 167278112, 182393695],[3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3966139, 3645821, 3645821, 4728171, 4522211, 2758534, 2758534, 2758534, 2758534, 4522211, 4522211, 4522211, 4522211, 6003454, 3315179, 3162146, 2282298, 2085275]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 109283336, 127240336, 127240336, 95805530, 87986220, 159738225, 159738225, 159738225, 159738225, 87986220, 87986220, 87986220, 87986220, 70651422, 120651566, 123759296, 167986268, 182393695],[3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3607150, 3064722, 3064722, 4136558, 4522211, 2407806, 2407806, 2407806, 2407806, 4522211, 4522211, 4522211, 4522211, 5681035, 3249123, 3162146, 2270510, 2085275]⟩,
⟨51784,107182871207,11970633882,0,0,0,0,[112196002, 112196002, 112196002, 112196002, 112196002, 112196002, 112196002, 103553878, 112196002, 112196002, 86782452, 94698049, 144693891, 144693891, 144693891, 144693891, 94698049, 94698049, 94698049, 94698049, 67771040, 118789540, 127194955, 167427593, 183584433],[3505920, 3505920, 3505920, 3505920, 3505920, 3505920, 3505920, 3809151, 3505920, 3505920, 4584645, 4183354, 2670176, 2670176, 2670176, 2670176, 4183354, 4183354, 4183354, 4183354, 5933531, 3301235, 3065992, 2279810, 2070899]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 109283336, 127240336, 127240336, 109767061, 87986220, 165271414, 165271414, 165271414, 165271414, 87986220, 87986220, 87986220, 87986220, 75108275, 123532705, 123759296, 168850714, 182393695],[3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3607150, 3064722, 3064722, 3590338, 4522211, 2315701, 2315701, 2315701, 2315701, 4522211, 4522211, 4522211, 4522211, 5330012, 3168488, 3162146, 2256121, 2085275]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 109283336, 120829392, 120829392, 91960464, 87986220, 153327281, 153327281, 153327281, 153327281, 87986220, 87986220, 87986220, 87986220, 69423985, 119858089, 123759296, 167748196, 182393695],[3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3607150, 3244146, 3244146, 4321566, 4522211, 2514522, 2514522, 2514522, 2514522, 4522211, 4522211, 4522211, 4522211, 5783560, 3271330, 3162146, 2274473, 2085275]⟩,
⟨48940,108173087259,11701783050,0,0,0,0,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 100059992, 91762637, 166831765, 166831765, 166831765, 166831765, 91762637, 91762637, 91762637, 91762637, 72009548, 121529528, 124997319, 168249689, 183560188],[2897585, 2897585, 2897585, 2897585, 2897585, 2897585, 2897585, 3155786, 2897585, 2897585, 3956785, 4331553, 2289728, 2289728, 2289728, 2289728, 4331553, 4331553, 4331553, 4331553, 5572967, 3224551, 3127498, 2266125, 2071192]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519584, 116942536, 130519585, 130519585, 97772310, 89732007, 163017473, 163017473, 163017473, 163017473, 89732007, 89732007, 89732007, 89732007, 71279265, 121057436, 124331617, 168108044, 182932949],[2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 3352928, 2981311, 2981311, 4053451, 4434073, 2353220, 2353220, 2353220, 2353220, 4434073, 4434073, 4434073, 4434073, 5631077, 3237763, 3146129, 2268483, 2078764]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 104201542, 104301572, 173737043, 173737043, 173737043, 173737043, 104301572, 104301572, 104301572, 104301572, 73331629, 122384190, 131023854, 168506118, 184477074],[2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2984816, 2746010, 2746010, 3783769, 3780292, 2189785, 2189785, 2189785, 2189785, 3780292, 3780292, 3780292, 3780292, 5467768, 3200631, 2970242, 2261857, 2060122]⟩,
⟨45067,106260227800,11520359996,0,0,0,0,[104214393, 104214393, 104214393, 104214393, 104214393, 104214393, 104214393, 96187069, 104214393, 104214393, 81995356, 87986220, 136712282, 136712282, 136712282, 136712282, 87986220, 87986220, 87986220, 87986220, 66242885, 117801663, 123759296, 167131194, 182393695],[3783322, 3783322, 3783322, 3783322, 3783322, 3783322, 3783322, 4120436, 3783322, 3783322, 4869236, 4522211, 2845377, 2845377, 2845377, 2845377, 4522211, 4522211, 4522211, 4522211, 6072179, 3328883, 3162146, 2284743, 2085275]⟩]
private theorem success : checkAll pk2_13_13_9_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_13_9_0 lg mn ≤ 108762816310269214 := by decide +kernel
theorem cert : Cert pk2_13_13_9_0 ![5000000000000,1490000000000,0,0] 108762816310269214 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_13_9_0 108762816310269214 ≤ 111109235656683635 := by decide +kernel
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
  | none => ![1812443504084,113323322965,19830531623,473027335]
  | some i => match i.val with
    | 1 => ![440467644162,116628465585,19860538839,406356398]
    | 3 => ![440467644162,116628465585,19860538839,406356398]
    | 4 => ![440467644162,116628465585,19860538839,406356398]
    | 5 => ![1873480705224,113839481988,19830531623,455933335]
    | 7 => ![1889593395424,113975738742,19830531623,451420667]
    | 9 => ![1726134268583,113323322965,21739287837,497199139]
    | 10 => ![2050184311284,116180657944,20516102123,424394308]
    | 12 => ![1986492671064,115257582050,23134698973,428910459]
    | 13 => ![2457624157064,114045065288,19830531623,449125466]
    | 15 => ![1967954966364,114988914675,19830531623,449125466]
    | 16 => ![2274882678724,119975942323,22764302749,370955435]
    | 17 => ![2124119610024,117252190462,21255952523,398683892]
    | 18 => ![2448001567104,123403284524,28570178845,342118671]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 133850054, 130061845, 166454040, 182896826],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 2908205, 2991359, 2296015, 2079200]⟩,
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 133850054, 130061845, 166454040, 182896826],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 2908205, 2991359, 2296015, 2079200]⟩,
⟨66736,116627685582,19859463127,135946601,2862185,100334165,3945200,[80772199, 80772199, 80772199, 80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 80772199, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 133850054, 130061845, 166454040, 182896826],[4941952, 4941952, 4941952, 4941952, 4941953, 4941952, 4941952, 4941952, 4941952, 4941952, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 2908205, 2991359, 2296015, 2079200]⟩,
⟨53888,113838701985,12117164022,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672093, 153361249, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77574937, 133850055, 130061845, 168504603, 182896826],[3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 2513957, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5159456, 2908205, 2991359, 2261882, 2079200]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 154147314, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77825867, 133850055, 130061845, 168553273, 182896826],[3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 2500872, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5142106, 2908205, 2991359, 2261072, 2079200]⟩,
⟨53272,113322542962,13282439455,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 146172903, 105235633, 202586354, 202586354, 202586354, 202586354, 105235633, 105235633, 105235633, 105235633, 75280246, 133850054, 132313092, 168059528, 184225608],[3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 2637711, 3747829, 1841491, 1841491, 1841491, 1841491, 3747829, 3747829, 3747829, 3747829, 5318122, 2908205, 2941943, 2269291, 2063158]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619601, 138619601, 138619601, 138619600, 161981780, 105969418, 199050663, 199050663, 199050663, 199050663, 105969418, 105969418, 105969418, 105969418, 80326816, 134682058, 130870301, 169038354, 183658571],[2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2370460, 3722326, 1884177, 1884177, 1884177, 1884177, 3722326, 3722326, 3722326, 3722326, 4969179, 2889942, 2973613, 2252997, 2070004]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 158874566, 115389913, 216745918, 216745918, 216745918, 216745918, 115389913, 115389913, 115389913, 115389913, 79334919, 136209941, 133958624, 168845967, 184876504],[2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2422183, 3396381, 1723639, 1723639, 1723639, 1723639, 3396381, 3396381, 3396381, 3396381, 5037763, 2856404, 2905822, 2256200, 2055300]⟩,
⟨46746,114044285285,7944632776,0,0,0,0,[128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 128315826, 181858836, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 86672045, 133850055, 130061845, 170269067, 182896826],[3034622, 3034622, 3034622, 3034622, 3034622, 3034622, 3034622, 3034622, 3034622, 3034622, 2091732, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 4591208, 2908205, 2991359, 2232511, 2079200]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 157970190, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 79046221, 133850055, 130061845, 168789972, 182896826],[2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2437237, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5057725, 2908205, 2991359, 2257132, 2079200]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 172943736, 114057551, 214243237, 214243237, 214243237, 214243237, 114057551, 114057551, 114057551, 114057551, 83826133, 137410821, 133521836, 169717078, 185597479],[2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2199363, 3441221, 1744239, 1744239, 1744239, 1744239, 3441221, 3441221, 3441221, 3441221, 4760397, 2830044, 2915410, 2241699, 2046596]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 165588722, 108630752, 204049655, 170456466, 204049655, 202924354, 108630752, 108630752, 108630752, 108630752, 81478237, 135579935, 131742767, 169261683, 184480627],[2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2310419, 3629831, 1828148, 2229391, 1828148, 1837411, 3629831, 3629831, 3629831, 3629831, 4899979, 2870233, 2954462, 2249280, 2060079]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 181389383, 134941997, 251394156, 251394156, 251394156, 251394156, 134941997, 134941997, 134941997, 134941997, 86522185, 144456787, 140368388, 170240001, 186030276],[2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2097400, 2884236, 1440680, 1440680, 1440680, 1440680, 2884236, 2884236, 2884236, 2884236, 4600118, 2675380, 2765123, 2232995, 2041371]⟩,
⟨51867,113322542962,15135133252,0,0,0,0,[122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 150383529, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 76624378, 133850054, 130061845, 168320234, 182896826],[3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 2563524, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5225182, 2908205, 2991359, 2264951, 2079200]⟩]
private theorem success : checkAll pk2_13_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_1_0_0 lg mn ≤ 119411218657164711 := by decide +kernel
theorem cert : Cert pk2_13_1_0_0 ![5000000000000,1490000000000,0,0] 119411218657164711 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_1_0_0 119411218657164711 ≤ 121786239012595602 := by decide +kernel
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
  | none => ![1037840455645,116138680058,19047574644,525282340]
  | some i => match i.val with
    | 1 => ![440467644161,126123722824,17717629323,407634555]
    | 3 => ![440467644161,126123722824,17717629323,407634555]
    | 4 => ![440467644161,126123722824,17717629323,407634555]
    | 5 => ![972853649906,92317054872,17687622108,561014815]
    | 7 => ![1063118055645,93580610313,18957596881,526664580]
    | 9 => ![917749043966,92317054872,17711864601,597781271]
    | 10 => ![1064830855645,95648379137,19723634728,510439796]
    | 12 => ![849604455645,94622954734,21172024225,648055243]
    | 13 => ![1234028870266,92317054872,17687622108,554547668]
    | 15 => ![995484911506,92317054872,17687622108,554547668]
    | 16 => ![937366666386,92317054872,17687622108,584665511]
    | 17 => ![1076556539606,93887919877,17687622108,554547668]
    | 18 => ![1044082864206,93145333022,21240663041,521849059]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126122942821,17716553611,135946600,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002779, 133850055, 130061845, 166454040, 182896826],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 3463552, 4640159, 2266104, 2266104, 2266104, 2266104, 4640159, 4640159, 4640159, 4640159, 6003234, 2908205, 2991359, 2296015, 2079200]⟩,
⟨66736,126122942821,17716553611,135946601,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002779, 133850054, 130061845, 166454040, 182896826],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 3463552, 4640159, 2266104, 2266104, 2266104, 2266104, 4640159, 4640159, 4640159, 4640159, 6003234, 2908205, 2991359, 2296015, 2079200]⟩,
⟨66736,126122942821,17716553611,135946600,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002779, 133850054, 130061845, 166454040, 182896826],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 3463552, 4640159, 2266104, 2266104, 2266104, 2266104, 4640159, 4640159, 4640159, 4640159, 6003234, 2908205, 2991359, 2296015, 2079200]⟩,
⟨53888,92316274869,16891577625,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 116031130, 116031130, 131289819, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 72708836, 133850054, 130061845, 167560780, 182896826],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 4899688, 3378435, 3378435, 2964404, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5517324, 2908205, 2991359, 2277593, 2079200]⟩,
⟨49888,93579830310,14423568526,0,0,0,0,[113653766, 113653766, 113653766, 113653766, 113653766, 113653766, 113653766, 88259712, 125680923, 125680923, 135693378, 94141793, 176833908, 176833908, 176833908, 176833908, 94141793, 94141793, 94141793, 94141793, 74114557, 135391651, 131559812, 167833432, 184038480],[3455255, 3455255, 3455255, 3455255, 3455255, 3455255, 3455255, 4508404, 3108365, 3108365, 2867743, 4211438, 2152397, 2152397, 2152397, 2152397, 4211438, 4211438, 4211438, 4211438, 5405469, 2874366, 2958478, 2273054, 2065417]⟩,
⟨53272,92316274869,17710831899,0,0,0,0,[98112947, 98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 128601524, 89572457, 168250965, 168250965, 168250965, 168250965, 89572457, 89572457, 89572457, 89572457, 71850668, 133850054, 130061845, 167394331, 182896826],[4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 5175277, 3577373, 3577373, 3026626, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5585610, 2908205, 2991359, 2280363, 2079200]⟩,
⟨58946,95647599134,19722588372,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 135776939, 96800496, 181827958, 181827958, 181827958, 181827958, 96800496, 96800496, 96800496, 96800496, 74141231, 136288641, 132431415, 167838606, 184042762],[3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 4501912, 3103241, 3103241, 2865909, 4094515, 2092105, 2092105, 2092105, 2092105, 4094515, 4094515, 4094515, 4094515, 5403347, 2854677, 2939345, 2272968, 2065366]⟩,
⟨51784,94622174731,14773192841,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 125277070, 94827526, 191796257, 191796257, 191796257, 191796257, 94827526, 94827526, 94827526, 94827526, 70789423, 136297936, 134171165, 167188493, 183504696],[4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 5555412, 3838681, 3838681, 3119668, 4177883, 1971759, 1971759, 1971759, 1971759, 4177883, 4177883, 4177883, 4177883, 5670054, 2854473, 2901157, 2283790, 2071862]⟩,
⟨46746,92316274869,12628979700,0,0,0,0,[107746534, 107746534, 107746534, 107746534, 107746534, 107746534, 107746534, 101090861, 119508248, 119508248, 144031309, 89572457, 168250965, 168250965, 168250965, 168250965, 89572457, 89572457, 89572457, 89572457, 76776223, 133850054, 130061845, 168349686, 182896826],[3660562, 3660562, 3660562, 3660562, 3660562, 3660562, 3660562, 3913226, 3281121, 3281121, 2684720, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5214683, 2908205, 2991359, 2264461, 2079200]⟩,
⟨49416,92316274869,14508414291,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 118450550, 118450550, 132393890, 89572457, 168250965, 168250965, 168250965, 168250965, 89572457, 89572457, 89572457, 89572457, 73061282, 133850054, 130061845, 167629140, 182896826],[3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 4798681, 3310723, 3310723, 2940169, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5489280, 2908205, 2991359, 2276455, 2079200]⟩,
⟨48940,92316274869,15000174719,0,0,0,0,[100210199, 100210199, 100210199, 100210199, 100210199, 100210199, 100210199, 78818937, 112237357, 112237357, 129558579, 89572457, 168250965, 168250965, 168250965, 168250965, 89572457, 89572457, 89572457, 89572457, 72156183, 133850054, 130061845, 167453588, 182896826],[3950438, 3950438, 3950438, 3950438, 3950438, 3950438, 3950438, 5073440, 3504483, 3504483, 3002406, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5561299, 2908205, 2991359, 2279377, 2079200]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 119508248, 119508248, 136348997, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 74323846, 133850054, 130061845, 167874025, 182896826],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 4457466, 3281121, 3281121, 2853352, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5388816, 2908205, 2991359, 2272378, 2079200]⟩,
⟨50132,93144553019,14523007391,0,0,0,0,[111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 86830657, 123645964, 123645964, 134764751, 102009153, 192260030, 192260030, 192260030, 192260030, 102009153, 102009153, 102009153, 102009153, 73818117, 134860592, 134252107, 167775935, 183990892],[3525980, 3525980, 3525980, 3525980, 3525980, 3525980, 3525980, 4581779, 3165318, 3165318, 2888127, 3874424, 1966160, 1966160, 1966160, 1966160, 3874424, 3874424, 3874424, 3874424, 5429057, 2886023, 2899380, 2274011, 2065992]⟩,
⟨57995,116137900055,19046487375,0,0,0,0,[110951457, 110951457, 110951457, 110951457, 110951457, 110951457, 110951457, 86362010, 122978615, 122978615, 134460215, 94368302, 177259378, 177259378, 177259378, 177259378, 94368302, 94368302, 94368302, 94368302, 73720902, 135468070, 131634068, 167757079, 183975286],[3549174, 3549174, 3549174, 3549174, 3549174, 3549174, 3549174, 4609640, 3183995, 3183995, 2894812, 4200002, 2147261, 2147261, 2147261, 2147261, 4200002, 4200002, 4200002, 4200002, 5436793, 2872689, 2956848, 2274325, 2066180]⟩]
private theorem success : checkAll pk2_13_4_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_4_4_0 lg mn ≤ 110256309862075285 := by decide +kernel
theorem cert : Cert pk2_13_4_4_0 ![5000000000000,1490000000000,0,0] 110256309862075285 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_4_4_0 110256309862075285 ≤ 112703160948347540 := by decide +kernel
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
  | none => ![1394321880689,103712360833,18831971212,512607715]
  | some i => match i.val with
    | 1 => ![440467374902,121053098501,18861978427,406356277]
    | 3 => ![415725093821,121053098501,18861978427,430886211]
    | 4 => ![415725093821,121053098501,18861978427,430886211]
    | 5 => ![1429347366569,104121382481,18831971212,499045439]
    | 7 => ![1448792175669,104165400827,18831971212,498110079]
    | 9 => ![1329850925229,103810050413,18831971212,539582195]
    | 10 => ![1564293050589,106261007803,18831971212,461743048]
    | 12 => ![1446249303809,104389369033,20935905649,493350843]
    | 13 => ![1850476543349,103908820083,18831971212,503562251]
    | 15 => ![1485476934269,105011343690,18831971212,480134295]
    | 16 => ![1651501206849,108029643115,19881814912,428846511]
    | 17 => ![1604608213149,107003070172,19317299812,441238183]
    | 18 => ![1736394826408,109888119938,24992015153,406410167]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2862185,100334165,3945200,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 118315194, 89557786, 187224499, 187224499, 187224499, 187224499, 89557786, 89557786, 89557786, 89557786, 67388104, 133850054, 130061845, 166528777, 182896826],[5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5762733, 5305243, 5305243, 3314511, 4442868, 2026953, 2026953, 2026953, 2026953, 4442868, 4442868, 4442868, 4442868, 5968274, 2908205, 2991359, 2294771, 2079200]⟩,
⟨66736,121052318498,18860902715,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 117108122, 88644102, 187224499, 187224499, 187224499, 187224499, 88644102, 88644102, 88644102, 88644102, 67002779, 133850054, 130061845, 166454040, 182896826],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 3348293, 4488997, 2026953, 2026953, 2026953, 2026953, 4488997, 4488997, 4488997, 4488997, 6003234, 2908205, 2991359, 2296015, 2079200]⟩,
⟨66736,121052318498,18860902715,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 117108122, 88644102, 187224499, 187224499, 187224499, 187224499, 88644102, 88644102, 88644102, 88644102, 67002779, 133850054, 130061845, 166454040, 182896826],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 3348293, 4488997, 2026953, 2026953, 2026953, 2026953, 4488997, 4488997, 4488997, 4488997, 6003234, 2908205, 2991359, 2296015, 2079200]⟩,
⟨53888,104120602478,14272972297,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 142784005, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 75199132, 133850054, 130061845, 168043795, 182896826],[3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3675792, 3371924, 3371924, 2712099, 3973118, 2026953, 2026953, 2026953, 2026953, 3973118, 3973118, 3973118, 3973118, 5323730, 2908205, 2991359, 2269552, 2079200]⟩,
⟨49888,104164620824,12130393371,0,0,0,0,[116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 116489592, 108768140, 117845422, 117845422, 143732625, 99673475, 187224499, 187224499, 187224499, 187224499, 99673475, 99673475, 99673475, 99673475, 75501954, 133850054, 130061845, 168102530, 182896826],[3365604, 3365604, 3365604, 3365604, 3365604, 3365604, 3365604, 3625056, 3327658, 3327658, 2691276, 3973118, 2026953, 2026953, 2026953, 2026953, 3973118, 3973118, 3973118, 3973118, 5302792, 2908205, 2991359, 2268575, 2079200]⟩,
⟨53272,103809270410,15287960098,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 137930049, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 73649633, 133850054, 130061845, 167743256, 182896826],[3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3966139, 3645821, 3645821, 2818647, 3973118, 2026953, 2026953, 2026953, 2026953, 3973118, 3973118, 3973118, 3973118, 5442464, 2908205, 2991359, 2274555, 2079200]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 117439392, 127240336, 127240336, 149367373, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673475, 99673474, 99673474, 77300700, 133850054, 130061845, 168451412, 182896826],[3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3339022, 3064722, 3064722, 2580439, 3973118, 2026953, 2026953, 2026953, 2026953, 3973118, 3973118, 3973118, 3973118, 5178418, 2908205, 2991359, 2262767, 2079200]⟩,
⟨51784,104388589030,12594097761,0,0,0,0,[117638579, 117638579, 117638579, 117638579, 117638579, 117638579, 117638579, 108577229, 117638579, 117638579, 143608567, 107242667, 201442306, 201442306, 201442306, 201442306, 107242667, 107242667, 107242667, 107242667, 75462352, 134676036, 132543255, 168094849, 184254841],[3333447, 3333447, 3333447, 3333447, 3333447, 3333447, 3333447, 3631691, 3333447, 3333447, 2693999, 3678074, 1855303, 1855303, 1855303, 1855303, 3678074, 3678074, 3678074, 3678074, 5305530, 2890074, 2936890, 2268703, 2062805]⟩,
⟨46746,103908040080,10129908286,0,0,0,0,[115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 115173299, 106519812, 127240336, 127240336, 149367373, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 81757553, 133850054, 130061845, 169315858, 182896826],[3402443, 3402443, 3402443, 3402443, 3402443, 3402443, 3402443, 3703197, 3064722, 3064722, 2580439, 3973118, 2026953, 2026953, 2026953, 2026953, 3973118, 3973118, 3973118, 3973118, 4883373, 2908205, 2991359, 2248378, 2079200]⟩,
⟨49416,105010563687,11774075901,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 111522264, 120829392, 120829392, 145522308, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 76073263, 133850054, 130061845, 168213340, 182896826],[3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3529336, 3244146, 3244146, 2651992, 3973118, 2026953, 2026953, 2026953, 2026953, 3973118, 3973118, 3973118, 3973118, 5263289, 2908205, 2991359, 2266730, 2079200]⟩,
⟨48940,108028863112,11731783261,0,0,0,0,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 153621836, 103449891, 194318038, 194318038, 194318038, 194318038, 103449891, 103449891, 103449891, 103449891, 78658826, 135124137, 131299869, 168714833, 184063319],[2897585, 2897585, 2897585, 2897585, 2897585, 2897585, 2897585, 3155786, 2897585, 2897585, 2509619, 3813545, 1941314, 1941314, 1941314, 1941314, 3813545, 3813545, 3813545, 3813545, 5084511, 2880238, 2964183, 2258382, 2065118]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519584, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 120466049, 130519585, 130519585, 151334154, 101419261, 190503747, 190503747, 190503747, 190503747, 101419261, 101419261, 101419261, 101419261, 77928543, 134439046, 130634167, 168573188, 183436080],[2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 3254315, 2981311, 2981311, 2547700, 3899349, 1987363, 1987363, 1987363, 1987363, 3899349, 3899349, 3899349, 3899349, 5135006, 2895276, 2978796, 2260740, 2072690]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 157763386, 119417795, 228848452, 228848452, 228848452, 228848452, 119417795, 119417795, 119417795, 119417795, 79980907, 141326201, 137326403, 168971262, 184980205],[2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2984816, 2746010, 2746010, 2440679, 3283652, 1624017, 1624017, 1624017, 1624017, 3283652, 3283652, 3283652, 3283652, 4993096, 2744099, 2831897, 2254114, 2054048]⟩,
⟨51867,103711580830,16957365854,0,0,0,0,[113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 113414793, 103936882, 113414793, 113414793, 141075285, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 74653668, 133850054, 130061845, 167937997, 182896826],[3463561, 3463561, 3463561, 3463561, 3463561, 3463561, 3463561, 3792967, 3463561, 3463561, 2749607, 3973118, 2026953, 2026953, 2026953, 2026953, 3973118, 3973118, 3973118, 3973118, 5362572, 2908205, 2991359, 2271314, 2079200]⟩]
private theorem success : checkAll pk2_13_5_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_5_0_0 lg mn ≤ 113579950038423390 := by decide +kernel
theorem cert : Cert pk2_13_5_0_0 ![5000000000000,1490000000000,0,0] 113579950038423390 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_5_0_0 113579950038423390 ≤ 115954970393854281 := by decide +kernel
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
  | none => ![960284625947,102964517903,17100209986,569343367]
  | some i => match i.val with
    | 1 => ![440467644161,128832512484,17106304006,407634407]
    | 3 => ![440467644161,128832512484,17106304006,407634555]
    | 4 => ![440467644161,128832512484,17106304006,407634555]
    | 5 => ![972853649907,93887919877,17076296791,561014815]
    | 7 => ![1047918055646,95165510770,18360381565,519736875]
    | 9 => ![917749043967,95216902537,17100539285,597781271]
    | 10 => ![1064830855646,99418893596,18889187285,510436555]
    | 12 => ![849604455646,97522802400,20530263341,648055243]
    | 13 => ![1234759519687,93887919877,17076296791,503991952]
    | 15 => ![995484911507,93887919877,17076296791,548569791]
    | 16 => ![966371826167,93898957100,17076296791,565273811]
    | 17 => ![1076556539607,93887919877,17101068729,503991952]
    | 18 => ![1025092055646,93887919877,20338364977,532288903]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128831732481,17105228294,135946600,2862185,100334165,3945200,[64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 53975814, 76861004, 76861004, 113415033, 85848647, 168250965, 168250965, 168250965, 168250965, 85848647, 85848647, 85848647, 85848647, 67002779, 133850054, 130061845, 166454040, 182896826],[6208656, 6208656, 6208656, 6208656, 6208656, 6208656, 6208656, 7499152, 5208821, 5208821, 3463552, 4640159, 2266104, 2266104, 2266104, 2266104, 4640159, 4640159, 4640159, 4640159, 6003234, 2908205, 2991359, 2296015, 2079200]⟩,
⟨66736,128831732481,17105228294,135946600,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002779, 133850054, 130061845, 166454040, 182896826],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 3463552, 4640159, 2266104, 2266104, 2266104, 2266104, 4640159, 4640159, 4640159, 4640159, 6003234, 2908205, 2991359, 2296015, 2079200]⟩,
⟨66736,128831732481,17105228294,135946600,2862185,100334165,3945200,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975814, 76861004, 76861004, 113415033, 85848646, 168250965, 168250965, 168250965, 168250965, 85848646, 85848646, 85848646, 85848646, 67002779, 133850054, 130061845, 166454040, 182896826],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 3463552, 4640159, 2266104, 2266104, 2266104, 2266104, 4640159, 4640159, 4640159, 4640159, 6003234, 2908205, 2991359, 2296015, 2079200]⟩,
⟨53888,93887139874,16543105809,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 115377671, 115377671, 131289819, 89572457, 168250965, 168250965, 168250965, 168250965, 89572457, 89572457, 89572457, 89572457, 72708836, 133850054, 130061845, 167560780, 182896826],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 4899688, 3396724, 3396724, 2964404, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5517324, 2908205, 2991359, 2277593, 2079200]⟩,
⟨49888,95164730767,14080202793,0,0,0,0,[112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 112028795, 87118573, 124055953, 124055953, 134951844, 94192549, 176929247, 176929247, 176929247, 176929247, 94192549, 94192549, 94192549, 94192549, 73877842, 135408775, 131576451, 167787519, 184000480],[3511731, 3511731, 3511731, 3511731, 3511731, 3511731, 3511731, 4566016, 3153844, 3153844, 2884020, 4208875, 2151246, 2151246, 2151246, 2151246, 4208875, 4208875, 4208875, 4208875, 5424305, 2873990, 2958112, 2273818, 2065876]⟩,
⟨53272,95216122534,17099506583,0,0,0,0,[98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 128601524, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 71850668, 133850054, 130061845, 167394331, 182896826],[4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 5175277, 3577373, 3577373, 3026626, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5585610, 2908205, 2991359, 2280363, 2079200]⟩,
⟨58946,99418113593,18888140929,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 135776939, 95997898, 180320376, 180320376, 180320376, 180320376, 95997898, 95997898, 95997898, 95997898, 74141231, 136017861, 132168299, 167838606, 184042762],[3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 4501912, 3103241, 3103241, 2865909, 4128429, 2110306, 2110306, 2110306, 2110306, 4128429, 4128429, 4128429, 4128429, 5403347, 2860620, 2945121, 2272968, 2065366]⟩,
⟨51784,97522022397,14126175052,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 125277070, 94827526, 191590608, 191590608, 191590608, 191590608, 94827526, 94827526, 94827526, 94827526, 70789423, 136297936, 134135274, 167188493, 183504696],[4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 5555412, 3838681, 3838681, 3119668, 4177883, 1974242, 1974242, 1974242, 1974242, 4177883, 4177883, 4177883, 4177883, 5670054, 2854473, 2901944, 2283790, 2071862]⟩,
⟨46746,93887139874,12290316541,0,0,0,0,[115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 115090465, 101145736, 115377671, 115377671, 144066968, 89572457, 168250965, 168250965, 168250965, 168250965, 89572457, 89572457, 89572457, 89572457, 76787606, 133850054, 130061845, 168351893, 182896826],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3910907, 3396724, 3396724, 2683937, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5213896, 2908205, 2991359, 2264424, 2079200]⟩,
⟨49416,93887139874,14170051382,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 106423392, 83182166, 115377671, 115377671, 132393890, 89572457, 168250965, 168250965, 168250965, 168250965, 89572457, 89572457, 89572457, 89572457, 73061282, 133850054, 130061845, 167629140, 182896826],[3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 4798681, 3396724, 3396724, 2940169, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5489280, 2908205, 2991359, 2276455, 2079200]⟩,
⟨48940,93898177097,14671121628,0,0,0,0,[103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 103311016, 80996492, 115338173, 115338173, 130973597, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 72607890, 133850054, 130061845, 167541201, 182896826],[3819413, 3819413, 3819413, 3819413, 3819413, 3819413, 3819413, 4928618, 3397829, 3397829, 2971345, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5525357, 2908205, 2991359, 2277919, 2079200]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 115377671, 115377671, 136348997, 89572456, 168250965, 168250965, 168250965, 168250965, 89572456, 89572456, 89572456, 89572456, 74323846, 133850054, 130061845, 167874025, 182896826],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 4457466, 3396724, 3396724, 2853352, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5388816, 2908205, 2991359, 2272378, 2079200]⟩,
⟨50132,93887139874,14361042953,0,0,0,0,[109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 109588549, 85404904, 121615707, 121615707, 133838269, 101307860, 190294493, 190294493, 190294493, 190294493, 101307860, 101307860, 101307860, 101307860, 73522362, 133850054, 133850054, 167718571, 183943415],[3596542, 3596542, 3596542, 3596542, 3596542, 3596542, 3596542, 4666540, 3222139, 3222139, 2908464, 3904057, 1989889, 1989889, 1989889, 1989889, 3904057, 3904057, 3904057, 3904057, 5452591, 2908205, 2908205, 2274966, 2066565]⟩,
⟨51867,102963737900,17099156421,0,0,0,0,[102660274, 102660273, 102660274, 102660274, 102660274, 102660274, 102660274, 80539507, 114687431, 114687431, 130676639, 89572457, 168250965, 168250965, 168250965, 168250965, 89572457, 89572457, 89572457, 89572457, 72513094, 133850054, 130061845, 167522814, 182896826],[3846910, 3846910, 3846910, 3846910, 3846910, 3846910, 3846910, 4955786, 3419330, 3419330, 2977864, 4442128, 2266104, 2266104, 2266104, 2266104, 4442128, 4442128, 4442128, 4442128, 5532900, 2908205, 2991359, 2278225, 2079200]⟩]
private theorem success : checkAll pk2_13_5_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_5_4_0 lg mn ≤ 107824429690820276 := by decide +kernel
theorem cert : Cert pk2_13_5_4_0 ![5000000000000,1490000000000,0,0] 107824429690820276 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_5_4_0 107824429690820276 ≤ 110199450046251167 := by decide +kernel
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
  | none => ![1935070114444,114512319441,19830531623,458911966]
  | some i => match i.val with
    | 1 => ![440467644162,117505064261,19860538839,406356398]
    | 3 => ![440467644162,117505064261,19860538839,406356398]
    | 4 => ![440467644162,117505064261,19860538839,406356398]
    | 5 => ![1873480705224,114512319441,19830531623,458911966]
    | 7 => ![1889593395424,114512319441,19830531623,458911966]
    | 9 => ![1726134268583,114512319441,21739288301,497199787]
    | 10 => ![2050184311284,116180657944,20516102123,429942976]
    | 12 => ![1961298268583,116309735322,23439395165,434444623]
    | 13 => ![2457624157064,114512319441,19830531623,458911966]
    | 15 => ![1967954966364,114988914675,19830531623,458911966]
    | 16 => ![2274882678724,119975942323,22764302365,370955435]
    | 17 => ![2124119610024,117252190462,21255952523,398683246]
    | 18 => ![2448001567104,123403284524,28570178461,342118719]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 126100166, 122531294, 166454040, 182896826],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3096632, 3196514, 2296015, 2079200]⟩,
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 126100166, 122531294, 166454040, 182896826],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3096632, 3196514, 2296015, 2079200]⟩,
⟨66736,116627685582,19859463127,135946601,2862185,100334165,3945200,[80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 126100166, 122531294, 166454040, 182896826],[4941952, 4941953, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3096632, 3196514, 2296015, 2079200]⟩,
⟨53888,114511539438,11967905564,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126628991, 98102844, 175499734, 175499734, 175499734, 175499734, 98102844, 98102844, 98102844, 98102844, 74983205, 126100166, 122531294, 168504603, 182896826],[3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3081832, 4039485, 2168505, 2168505, 2168505, 2168505, 4039485, 4039485, 4039485, 4039485, 5338660, 3096632, 3196514, 2261882, 2079200]⟩,
⟨49888,114511539438,9888752721,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127415056, 98102844, 176589170, 176589170, 176589170, 176589170, 98102844, 98102844, 98102844, 98102844, 75234135, 126100166, 122531294, 168553273, 182896826],[3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3059832, 4039485, 2155352, 2155352, 2155352, 2155352, 4039485, 4039485, 4039485, 4039485, 5321310, 3096632, 3196514, 2261072, 2079200]⟩,
⟨53272,114511539438,13031783651,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 119440646, 98102844, 165537144, 165537144, 165537144, 165537144, 98102845, 98102845, 98102845, 98102845, 72688514, 126100166, 124782541, 168059528, 184225608],[3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3283013, 4039485, 2311278, 2311278, 2311278, 2311278, 4039485, 4039485, 4039485, 4039485, 5518941, 3096632, 3133509, 2269291, 2063158]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619601, 138619601, 138619601, 138619600, 135249522, 100568926, 187447242, 187447242, 187447242, 187447242, 100568926, 100568926, 100568926, 100568926, 77735084, 126932170, 123339750, 169038354, 183658571],[2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2877486, 3935280, 2024264, 2024264, 2024264, 2024264, 3935280, 3935280, 3935280, 3935280, 5148383, 3073347, 3173888, 2252997, 2070004]⟩,
⟨51784,116308955319,9934410107,0,0,0,0,[132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 132609714, 130913186, 111085450, 181437355, 181437355, 181437355, 181437355, 111085450, 111085450, 111085450, 111085450, 76350822, 130480220, 126787384, 168769864, 184813518],[2935432, 2935432, 2935432, 2935432, 2935432, 2935432, 2935432, 2935432, 2935432, 2935432, 2972671, 3544517, 2096820, 2096820, 2096820, 2096820, 3544517, 3544517, 3544517, 3544517, 5244097, 2982175, 3077399, 2257466, 2056061]⟩,
⟨46746,114511539438,7843897342,0,0,0,0,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 146945236, 98102844, 184274262, 184274262, 184274262, 184274262, 98102844, 98102844, 98102844, 98102844, 84080313, 126100166, 122531294, 170269067, 182896826],[2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2620757, 4039485, 2062571, 2062571, 2062571, 2062571, 4039485, 4039485, 4039485, 4039485, 4745286, 3096632, 3196514, 2232511, 2079200]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059793, 133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 133059792, 131237933, 98102844, 181887434, 181887434, 181887434, 181887434, 98102844, 98102844, 98102844, 98102844, 76454489, 126100166, 122531294, 168789972, 182896826],[2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2965543, 4039485, 2091387, 2091387, 2091387, 2091387, 4039485, 4039485, 4039485, 4039485, 5236929, 3096632, 3196514, 2257132, 2079200]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 146211478, 108657059, 202639816, 202639816, 202639816, 202639816, 108657059, 108657059, 108657059, 108657059, 81234401, 129660933, 125991284, 169717078, 185597479],[2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2636864, 3628917, 1840846, 1840846, 1840846, 1840846, 3628917, 3628917, 3628917, 3628917, 4914475, 3000159, 3099679, 2241699, 2046596]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 138856464, 103230260, 192446234, 192446234, 192446234, 192446234, 103230260, 103230260, 103230260, 103230260, 78886505, 127830047, 124212215, 169261683, 184480627],[2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2798311, 3822826, 1963912, 1963912, 1963912, 1963912, 3822826, 3822826, 3822826, 3822826, 5068768, 3048218, 3149470, 2249280, 2060079]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 154657125, 129541505, 214344946, 214344946, 214344946, 214344946, 129541505, 129541505, 129541505, 129541505, 83930453, 136706899, 132837836, 170240001, 186030276],[2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2492386, 3002781, 1743402, 1743402, 1743402, 1743402, 3002781, 3002781, 3002781, 3002781, 4754195, 2845496, 2930424, 2232995, 2041371]⟩,
⟨57995,114511539438,19353456226,0,0,0,0,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 129633641, 98102844, 179663987, 179663987, 179663987, 179663987, 98102844, 98102844, 98102844, 98102844, 75942360, 126100166, 122531294, 168690640, 182896826],[2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 3000758, 4039485, 2118230, 2118230, 2118230, 2118230, 4039485, 4039485, 4039485, 4039485, 5272340, 3096632, 3196514, 2258785, 2079200]⟩]
private theorem success : checkAll pk2_13_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_8_0_0 lg mn ≤ 118530050152999981 := by decide +kernel
theorem cert : Cert pk2_13_8_0_0 ![5000000000000,1490000000000,0,0] 118530050152999981 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_8_0_0 118530050152999981 ≤ 120976901239272236 := by decide +kernel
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
  | none => ![1935070129117,114512319441,19830531451,465506893]
  | some i => match i.val with
    | 1 => ![440467567339,116628465585,19860538839,406452313]
    | 3 => ![440467567339,116628465585,19860538839,406452313]
    | 4 => ![440467567339,116628465585,19860538839,406452313]
    | 5 => ![1873480719897,114512319441,19830531451,465506893]
    | 7 => ![1889593410097,114512319441,19830531451,465506893]
    | 9 => ![1726134191760,114512319441,21739287810,497199139]
    | 10 => ![2050184325957,116180657944,20516101951,430894781]
    | 12 => ![1986492991760,115257582050,23134698946,430636296]
    | 13 => ![2457624171737,114512319441,19830531451,465506893]
    | 15 => ![1967954981037,114988914675,19830531451,465506893]
    | 16 => ![2274882693397,119975942323,22764302722,370955435]
    | 17 => ![2124119624697,117252190462,21255953251,398683416]
    | 18 => ![2448001581777,123403284524,27075029314,342118671]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353501, 113994463, 124880455, 165988896, 182393695],[4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3443414, 3130768, 2303758, 2085275]⟩,
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 113994462, 124880455, 165988896, 182393695],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3443414, 3130768, 2303758, 2085275]⟩,
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 113994463, 124880455, 165988896, 182393695],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3443414, 3130768, 2303758, 2085275]⟩,
⟨53888,114511539438,11967905564,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 98623971, 91816082, 136686555, 136686555, 136686555, 136686555, 91816082, 91816082, 91816082, 91816082, 70925659, 120828847, 124880455, 168039459, 182393695],[3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 4017464, 4328855, 2845942, 2845942, 2845942, 2845942, 4328855, 4328855, 4328855, 4328855, 5659214, 3244161, 3130768, 2269625, 2085275]⟩,
⟨49888,114511539438,9888752721,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 99410035, 91816082, 137775991, 137775991, 137775991, 137775991, 91816082, 91816082, 91816082, 91816082, 71176589, 120991062, 124880455, 168088129, 182393695],[3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3984249, 4328855, 2822028, 2822028, 2822028, 2822028, 4328855, 4328855, 4328855, 4328855, 5639247, 3239621, 3130768, 2268814, 2085275]⟩,
⟨53272,114511539438,13031783651,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 91435625, 91816082, 126723965, 126723965, 126723965, 126723965, 91816083, 91816083, 91816083, 91816083, 68630968, 119345441, 127131702, 167594384, 183722477],[3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 4348063, 4328855, 3079174, 3079174, 3079174, 3079174, 4328855, 4328855, 4328855, 4328855, 5855510, 3285677, 3067762, 2277033, 2069233]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619601, 138619601, 138619601, 138619601, 107244501, 94282164, 148634063, 148634063, 148634063, 148634063, 94282164, 94282164, 94282164, 94282164, 73677538, 122607803, 125688911, 168573210, 183155440],[2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 3678010, 4204351, 2592645, 2592645, 2592645, 2592645, 4204351, 4204351, 4204351, 4204351, 5440243, 3194373, 3108142, 2260740, 2076078]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 104137287, 95959259, 144327661, 144327661, 144327661, 144327661, 95959259, 95959259, 95959259, 95959259, 72685641, 121966590, 128777234, 168380823, 184373374],[2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 3786002, 4130062, 2678215, 2678215, 2678215, 2678215, 4130062, 4130062, 4130062, 4130062, 5519170, 3212319, 3021709, 2263942, 2061374]⟩,
⟨46746,114511539438,7843897342,0,0,0,0,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 127121557, 91816082, 172465344, 172465344, 172465344, 172465344, 91816082, 91816082, 91816082, 91816082, 80022767, 126709684, 124880455, 169803923, 182393695],[2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 3068046, 4328855, 2205138, 2205138, 2205138, 2205138, 4328855, 4328855, 4328855, 4328855, 4990202, 3079573, 3130768, 2240253, 2085275]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059793, 133059792, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 133059793, 133059793, 103232912, 91816082, 143074255, 143074255, 143074255, 143074255, 91816082, 91816082, 91816082, 91816082, 72396943, 121779960, 124880455, 168324828, 182393695],[2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 3822714, 4328855, 2705728, 2705728, 2705728, 2705728, 4328855, 4328855, 4328855, 4328855, 5542142, 3217542, 3130768, 2264874, 2085275]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 118206457, 102370297, 163826637, 163826637, 163826637, 163826637, 102370297, 102370297, 102370297, 102370297, 77176855, 124869941, 128340446, 169251934, 185094348],[2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 3317554, 3859163, 2339751, 2339751, 2339751, 2339751, 3859163, 3859163, 3859163, 3859163, 5186981, 3131063, 3033933, 2249442, 2052670]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 143618593, 143618593, 143618593, 110851443, 96943498, 153633055, 153633055, 153633055, 153633055, 96943498, 96943498, 96943498, 96943498, 74828959, 123352141, 126561377, 168796539, 183977497],[2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 3552650, 4088473, 2509432, 2509432, 2509432, 2509432, 4088473, 4088473, 4088473, 4088473, 5349326, 3173541, 3083724, 2257022, 2066154]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 126652104, 117876509, 175531767, 175531767, 175531767, 175531767, 117876509, 117876509, 117876509, 117876509, 79872907, 126612807, 133423850, 169774857, 185527145],[2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 3081185, 3326788, 2168118, 2168118, 2168118, 2168118, 3326788, 3326788, 3326788, 3326788, 5000564, 3082285, 2917561, 2240737, 2047445]⟩,
⟨57995,114511539438,19353456226,0,0,0,0,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 101628620, 91816082, 140850808, 140850808, 140850808, 140850808, 91816082, 91816082, 91816082, 91816082, 71884814, 121448895, 124880455, 168225496, 182393695],[2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 3890503, 4328855, 2754534, 2754534, 2754534, 2754534, 4328855, 4328855, 4328855, 4328855, 5582893, 3226808, 3130768, 2266528, 2085275]⟩]
private theorem success : checkAll pk2_13_8_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_8_8_0 lg mn ≤ 115677325646027659 := by decide +kernel
theorem cert : Cert pk2_13_8_8_0 ![5000000000000,1490000000000,0,0] 115677325646027659 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_8_8_0 115677325646027659 ≤ 118124176732299914 := by decide +kernel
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
  | none => ![1812443504085,113323322965,19830531624,473027335]
  | some i => match i.val with
    | 1 => ![440467644164,116628465585,19860538839,406356398]
    | 3 => ![440467644164,116628465585,19860538839,406356398]
    | 4 => ![440467644164,116628465585,19860538839,406356398]
    | 5 => ![1873480705225,113839481988,19830531624,458911966]
    | 7 => ![1889593395425,113975738742,19830531624,458911966]
    | 9 => ![1726134268584,113323322965,21739288302,497199787]
    | 10 => ![2050184311285,116180657944,20516102124,429942976]
    | 12 => ![1986492671065,115257582050,23134699438,428910459]
    | 13 => ![2457624157065,113749561671,19830531624,458911966]
    | 15 => ![1967954966365,114988914675,19830531624,458911966]
    | 16 => ![2274882678725,119975942323,22764302366,370955435]
    | 17 => ![2124119610025,117252190462,21255952524,398683699]
    | 18 => ![2448001567105,123403284524,28570178462,342118671]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 126100166, 122531294, 166454040, 182896826],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3096632, 3196514, 2296015, 2079200]⟩,
⟨66736,116627685582,19859463127,135946601,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 126100166, 122531294, 166454040, 182896826],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3096632, 3196514, 2296015, 2079200]⟩,
⟨66736,116627685582,19859463127,135946601,2862185,100334165,3945200,[80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 126100166, 122531294, 166454040, 182896826],[4941952, 4941953, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3096632, 3196514, 2296015, 2079200]⟩,
⟨53888,113838701985,12117164022,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672093, 126672093, 126672093, 126672093, 126672093, 126628991, 98102844, 175499734, 175499734, 175499734, 175499734, 98102844, 98102844, 98102844, 98102844, 74983205, 126100166, 122531294, 168504603, 182896826],[3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3081832, 4039485, 2168505, 2168505, 2168505, 2168505, 4039485, 4039485, 4039485, 4039485, 5338660, 3096632, 3196514, 2261882, 2079200]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127415056, 98102844, 176589170, 176589170, 176589170, 176589170, 98102844, 98102844, 98102844, 98102844, 75234135, 126100166, 122531294, 168553273, 182896826],[3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3059832, 4039485, 2155352, 2155352, 2155352, 2155352, 4039485, 4039485, 4039485, 4039485, 5321310, 3096632, 3196514, 2261072, 2079200]⟩,
⟨53272,113322542962,13282439455,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 119440646, 98102845, 165537144, 165537144, 165537144, 165537144, 98102845, 98102845, 98102845, 98102845, 72688514, 126100167, 124782541, 168059528, 184225608],[3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3283013, 4039485, 2311278, 2311278, 2311278, 2311278, 4039485, 4039485, 4039485, 4039485, 5518941, 3096632, 3133509, 2269291, 2063158]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619600, 138619601, 138619600, 138619600, 138619601, 138619600, 135249522, 100568926, 187447242, 187447242, 187447242, 187447242, 100568926, 100568926, 100568926, 100568926, 77735084, 126932170, 123339750, 169038354, 183658571],[2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2877486, 3935280, 2024264, 2024264, 2024264, 2024264, 3935280, 3935280, 3935280, 3935280, 5148383, 3073347, 3173888, 2252997, 2070004]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 132142308, 109989421, 183140840, 183140840, 183140840, 183140840, 109989421, 109989421, 109989421, 109989421, 76743187, 130110444, 126428073, 168845967, 184876504],[2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2945691, 3582610, 2076255, 2076255, 2076255, 2076255, 3582610, 3582610, 3582610, 3582610, 5216967, 2990292, 3087455, 2256200, 2055300]⟩,
⟨46746,113748781668,8008340471,0,0,0,0,[125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 125953138, 155126578, 98102844, 184274262, 184274262, 184274262, 184274262, 98102844, 98102844, 98102844, 98102844, 84080313, 126100166, 122531294, 170269067, 182896826],[3100747, 3100747, 3100747, 3100747, 3100747, 3100747, 3100747, 3100747, 3100747, 3100747, 2484571, 4039485, 2062571, 2062571, 2062571, 2062571, 4039485, 4039485, 4039485, 4039485, 4745286, 3096632, 3196514, 2232511, 2079200]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059792, 133059792, 133059792, 131237933, 98102844, 170456466, 181887434, 181887434, 181887434, 98102844, 98102844, 98102844, 98102844, 76454489, 126100166, 122531294, 168789972, 182896826],[2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2965543, 4039485, 2229391, 2091387, 2091387, 2091387, 4039485, 4039485, 4039485, 4039485, 5236929, 3096632, 3196514, 2257132, 2079200]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 146211478, 108657059, 202639816, 202639816, 202639816, 202639816, 108657059, 108657059, 108657059, 108657059, 81234401, 129660933, 125991284, 169717078, 185597479],[2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2636864, 3628917, 1840846, 1840846, 1840846, 1840846, 3628917, 3628917, 3628917, 3628917, 4914475, 3000159, 3099679, 2241699, 2046596]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618593, 143618593, 143618593, 143618592, 143618593, 143618592, 143618593, 143618593, 143618592, 138856464, 103230260, 192446234, 192446234, 192446234, 192446234, 103230260, 103230260, 103230260, 103230260, 78886505, 127830047, 124212215, 169261683, 184480627],[2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2798311, 3822826, 1963912, 1963912, 1963912, 1963912, 3822826, 3822826, 3822826, 3822826, 5068768, 3048218, 3149470, 2249280, 2060079]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 154657125, 129541505, 214344946, 214344946, 214344946, 214344946, 129541505, 129541505, 129541505, 129541505, 83930453, 136706899, 132837836, 170240001, 186030276],[2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2492386, 3002781, 1743402, 1743402, 1743402, 1743402, 3002781, 3002781, 3002781, 3002781, 4754195, 2845496, 2930424, 2232995, 2041371]⟩,
⟨51867,113322542962,15135133252,0,0,0,0,[122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 123651271, 98102844, 171372803, 171372803, 171372803, 171372803, 98102844, 98102844, 98102844, 98102844, 74032646, 126100166, 122531294, 168320234, 182896826],[3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3165170, 4039485, 2218328, 2218328, 2218328, 2218328, 4039485, 4039485, 4039485, 4039485, 5411987, 3096632, 3196514, 2264951, 2079200]⟩]
private theorem success : checkAll pk2_13_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_9_0_0 lg mn ≤ 117509730629699194 := by decide +kernel
theorem cert : Cert pk2_13_9_0_0 ![5000000000000,1490000000000,0,0] 117509730629699194 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_9_0_0 117509730629699194 ≤ 119884750985130085 := by decide +kernel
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
  | none => ![1812443518756,113323322965,19830531451,473027335]
  | some i => match i.val with
    | 1 => ![440467567338,116640990010,19860538839,406356398]
    | 3 => ![440467567338,116640990010,19860538839,406356398]
    | 4 => ![440467567338,116640990010,19860538839,406356398]
    | 5 => ![1873480719896,113839481988,19830531451,465506893]
    | 7 => ![1889593410096,113975738742,19830531451,465506893]
    | 9 => ![1726134191759,113323322965,21739287810,497199139]
    | 10 => ![2050184325956,116180657944,20516101951,430894781]
    | 12 => ![1962088597836,116276724263,23199812626,436302120]
    | 13 => ![2457624171736,113550425881,19830531451,465506893]
    | 15 => ![1967954981036,114988914675,19830531451,465506893]
    | 16 => ![2274882693396,119975942323,22764302722,370955435]
    | 17 => ![2124119624696,117252190462,21255953251,398683416]
    | 18 => ![2448001581776,123403284524,28570178818,342118671]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 113994462, 124880455, 165988896, 182393695],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3443414, 3130768, 2303758, 2085275]⟩,
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 113994462, 124880455, 165988896, 182393695],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3443414, 3130768, 2303758, 2085275]⟩,
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 113994462, 124880455, 165988896, 182393695],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3443414, 3130768, 2303758, 2085275]⟩,
⟨53888,113838701985,12117164022,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672093, 126672093, 126672093, 126672093, 126672093, 98623971, 91816082, 136686555, 136686555, 136686555, 136686555, 91816082, 91816082, 91816082, 91816082, 70925659, 120828847, 124880455, 168039459, 182393695],[3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 4017464, 4328855, 2845942, 2845942, 2845942, 2845942, 4328855, 4328855, 4328855, 4328855, 5659214, 3244161, 3130768, 2269625, 2085275]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761529, 127761529, 127761529, 127761529, 127761529, 127761528, 99410035, 91816082, 137775991, 137775991, 137775991, 137775991, 91816082, 91816082, 91816082, 91816082, 71176589, 120991062, 124880455, 168088129, 182393695],[3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3984249, 4328855, 2822028, 2822028, 2822028, 2822028, 4328855, 4328855, 4328855, 4328855, 5639247, 3239621, 3130768, 2268814, 2085275]⟩,
⟨53272,113322542962,13282439455,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 91435625, 91816083, 126723965, 126723965, 126723965, 126723965, 91816083, 91816083, 91816083, 91816083, 68630968, 119345441, 127131702, 167594384, 183722477],[3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 4348063, 4328855, 3079174, 3079174, 3079174, 3079174, 4328855, 4328855, 4328855, 4328855, 5855510, 3285677, 3067762, 2277033, 2069233]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619601, 138619600, 138619600, 138619600, 138619600, 138619601, 107244501, 94282164, 148634063, 148634063, 148634063, 148634063, 94282164, 94282164, 94282164, 94282164, 73677538, 122607803, 125688911, 168573210, 183155440],[2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 3678010, 4204351, 2592645, 2592645, 2592645, 2592645, 4204351, 4204351, 4204351, 4204351, 5440243, 3194373, 3108142, 2260740, 2076078]⟩,
⟨51784,116275944260,9941775577,0,0,0,0,[132663160, 132663160, 132663160, 132663160, 132663160, 132663160, 132663160, 132663160, 132663160, 132663160, 102946729, 103936882, 142677623, 142677623, 142677623, 142677623, 103936882, 103936882, 103936882, 103936882, 72305586, 121720903, 128854019, 168307108, 184312363],[2934258, 2934258, 2934258, 2934258, 2934258, 2934258, 2934258, 2934258, 2934258, 2934258, 3834806, 3792967, 2714434, 2714434, 2714434, 2714434, 3792967, 3792967, 3792967, 3792967, 5549411, 3219195, 3019560, 2265169, 2062111]⟩,
⟨46746,113549645878,8051272203,0,0,0,0,[124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 124360955, 127121557, 91816082, 172465344, 172465344, 172465344, 172465344, 91816082, 91816082, 91816082, 91816082, 80022767, 126709684, 124880455, 169803923, 182393695],[3145308, 3145308, 3145308, 3145308, 3145308, 3145308, 3145308, 3145308, 3145308, 3145308, 3068046, 4328855, 2205138, 2205138, 2205138, 2205138, 4328855, 4328855, 4328855, 4328855, 4990202, 3079573, 3130768, 2240253, 2085275]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 133059793, 133059793, 103232912, 91816082, 143074255, 143074255, 143074255, 143074255, 91816082, 91816082, 91816082, 91816082, 72396943, 121779960, 124880455, 168324828, 182393695],[2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 3822714, 4328855, 2705728, 2705728, 2705728, 2705728, 4328855, 4328855, 4328855, 4328855, 5542142, 3217542, 3130768, 2264874, 2085275]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 118206457, 102370297, 163826637, 163826637, 163826637, 163826637, 102370297, 102370297, 102370297, 102370297, 77176855, 124869941, 128340446, 169251934, 185094348],[2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 3317554, 3859163, 2339751, 2339751, 2339751, 2339751, 3859163, 3859163, 3859163, 3859163, 5186981, 3131063, 3033933, 2249442, 2052670]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 143618592, 143618592, 143618593, 110851443, 96943498, 153633055, 153633055, 153633055, 153633055, 96943498, 96943498, 96943498, 96943498, 74828959, 123352141, 126561377, 168796539, 183977497],[2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 3552650, 4088473, 2509432, 2509432, 2509432, 2509432, 4088473, 4088473, 4088473, 4088473, 5349326, 3173541, 3083724, 2257022, 2066154]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 126652104, 120170582, 175531767, 175531767, 175531767, 175531767, 120170582, 120170582, 120170582, 120170582, 79872907, 126612807, 135186998, 169774857, 185527145],[2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 3081185, 3262584, 2168118, 2168118, 2168118, 2168118, 3262584, 3262584, 3262584, 3262584, 5000564, 3082285, 2878858, 2240737, 2047445]⟩,
⟨51867,113322542962,15135133252,0,0,0,0,[122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 95646250, 91816082, 132559624, 132559624, 132559624, 132559624, 91816083, 91816083, 91816083, 91816083, 69975100, 120214357, 124880455, 167855090, 182393695],[3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 4143288, 4328855, 2936531, 2936531, 2936531, 2936531, 4328855, 4328855, 4328855, 4328855, 5734851, 3261359, 3130768, 2272694, 2085275]⟩]
private theorem success : checkAll pk2_13_9_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_13_9_8_0 lg mn ≤ 114774303121260136 := by decide +kernel
theorem cert : Cert pk2_13_9_8_0 ![5000000000000,1490000000000,0,0] 114774303121260136 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_13_9_8_0 114774303121260136 ≤ 117149323476691027 := by decide +kernel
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
  | none => ![2741456848964,127666532848,22525899094,388898828]
  | some i => match i.val with
    | 1 => ![440467767739,128052435361,17282353443,406356360]
    | 3 => ![440467767739,128052435361,17282353443,406356360]
    | 4 => ![440467767739,128052435361,17282353443,406356360]
    | 5 => ![2523622872350,125427314156,20890219878,436601404]
    | 7 => ![2563325648964,125743898581,21062240918,430622736]
    | 9 => ![2300708848964,125427314156,22673043206,451543211]
    | 10 => ![2761396848964,127931306981,22689740326,384313496]
    | 12 => ![2776294848964,129076473067,26140887478,370158159]
    | 13 => ![3398562806990,125427314156,20890567706,436601404]
    | 15 => ![2681043248964,126864327764,22029496854,402791600]
    | 16 => ![3259464848964,142031954153,26782256634,311181787]
    | 17 => ![2891424573270,129657889945,23758144854,354415025]
    | 18 => ![3531714048964,140270261310,33243638806,284174747]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128051655358,17281277731,135946600,2862185,100334165,3945200,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 148042798, 162860960],[4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2922919, 3005657, 2602487, 2355825]⟩,
⟨66736,128051655358,17281277731,135946601,2862185,100334165,3945200,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 148042798, 162860960],[4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2922919, 3005657, 2602487, 2355825]⟩,
⟨66736,128051655358,17281277731,135946601,2862185,100334165,3945200,[90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 90219102, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 148042798, 162860960],[4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 4409481, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2922919, 3005657, 2602487, 2355825]⟩,
⟨53888,125426534153,9546584819,0,0,0,0,[140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 140107832, 207261065, 114150348, 214417546, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 84330942, 133179726, 133700845, 150757097, 165107449],[2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 1801713, 3437996, 1742805, 1742805, 1742805, 2229391, 3437996, 3437996, 3437996, 3437996, 4730386, 2922919, 2911480, 2557305, 2318431]⟩,
⟨49888,125743118578,7455452015,0,0,0,0,[142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 142312080, 170456466, 114769131, 215579854, 215579854, 215579854, 215579854, 114769131, 114769131, 114769131, 114769131, 84949252, 133400241, 133903700, 150877023, 165206706],[2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2722458, 2229391, 3416490, 1733237, 1733237, 1733237, 1733237, 3416490, 3416490, 3416490, 3416490, 4693628, 2918079, 2907028, 2555309, 2316778]⟩,
⟨53272,125426534153,10730761884,0,0,0,0,[127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 127731964, 196386144, 120563383, 223491182, 223491182, 223491182, 170456466, 120563383, 120563383, 120563383, 120563383, 80859408, 133179726, 135803231, 150083762, 164550164],[3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 3050963, 1916346, 3251591, 1668115, 1668115, 1668115, 2229391, 3251591, 3251591, 3251591, 3251591, 4936768, 2922919, 2865332, 2568514, 2327707]⟩,
⟨58946,127930526978,12578097380,0,0,0,0,[153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 153308698, 218860928, 120623446, 226576472, 226576472, 226576472, 226576472, 120623446, 120623446, 120623446, 120623446, 88033895, 134923862, 135822921, 151475317, 165701884],[2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 2514832, 1706229, 3249910, 1642718, 1642718, 1642718, 1642718, 3249910, 3249910, 3249910, 3249910, 4519804, 2884634, 2864899, 2545350, 2308536]⟩,
⟨51784,129075693064,7085878951,0,0,0,0,[154135813, 154135813, 154135813, 154135813, 154135813, 154135813, 154135813, 154135813, 154135813, 154135813, 219587730, 133037642, 249895030, 249895030, 170456466, 249895030, 133037642, 133037642, 133037642, 133037642, 88265907, 135721518, 139892670, 151520318, 165739129],[2501064, 2501064, 2501064, 2501064, 2501064, 2501064, 2501064, 2501064, 2501064, 2501064, 1700246, 2926038, 1450772, 1450772, 2229391, 1450772, 2926038, 2926038, 2926038, 2926038, 4508091, 2867125, 2775566, 2544601, 2307916]⟩,
⟨46746,125426534153,5490731040,0,0,0,0,[140107833, 140107833, 140107833, 140107833, 140107833, 140107833, 140107833, 140107833, 140107833, 140107833, 214417546, 114150348, 170456466, 170456466, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 97956745, 133179726, 133700845, 153399941, 166903428],[2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 2770843, 1742805, 3437996, 2229391, 2229391, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 4045658, 2922919, 2911480, 2513313, 2288535]⟩,
⟨49416,126863547761,7066962792,0,0,0,0,[148847592, 148847592, 148847592, 148847592, 148847592, 148847592, 148847593, 148847592, 148847592, 148847592, 170456466, 118248468, 170456466, 222115366, 222115366, 222115366, 118248468, 118248468, 118248468, 118248468, 86782518, 134180666, 135044332, 151232601, 165501000],[2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2589091, 2229391, 3316378, 2229391, 1679440, 1679440, 1679440, 3316378, 3316378, 3316378, 3316378, 4584641, 2900948, 2881990, 2549390, 2311880]⟩,
⟨48940,142031174150,4658927967,0,0,0,0,[180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 180960705, 170456466, 135344658, 250671240, 170456466, 170456466, 170456466, 135344658, 135344658, 135344658, 135344658, 95790513, 144745551, 140648979, 152979781, 166947054],[2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2102575, 2229391, 2875398, 1444382, 2229391, 2229391, 2229391, 2875398, 2875398, 2875398, 2875398, 4137192, 2669042, 2758964, 2520307, 2287809]⟩,
⟨54848,129657109942,9131271939,0,0,0,0,[160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 160527648, 225204363, 124466628, 233795422, 233795422, 233795422, 233795422, 124466628, 124466628, 124466628, 124466628, 90058870, 136126499, 137082832, 151868079, 166026953],[2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 2394666, 1654013, 3142350, 1583296, 1583296, 1583296, 1583296, 3142350, 3142350, 3142350, 3142350, 4417570, 2858236, 2837244, 2538812, 2303125]⟩,
⟨50016,140269481307,4244687028,0,0,0,0,[196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 196075576, 256441034, 158587109, 170456466, 202924354, 170456466, 291834794, 158587109, 158587109, 158587109, 158587109, 100030360, 143518459, 148268556, 153802137, 167627677],[1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1920095, 1414830, 2426968, 2229391, 1837411, 2229391, 1233550, 2426968, 2426968, 2426968, 2426968, 3958038, 2695977, 2598729, 2506618, 2276479]⟩,
⟨65075,127665752845,21991140892,0,0,0,0,[152201661, 152201661, 152201661, 152201661, 152201661, 152201661, 152201661, 152201661, 152201661, 152201661, 217888153, 120034088, 225469435, 170456466, 225469435, 170456466, 120034088, 120034088, 120034088, 120034088, 87723362, 134739436, 135629712, 151415086, 165652034],[2533259, 2533259, 2533259, 2533259, 2533259, 2533259, 2533259, 2533259, 2533259, 2533259, 1714236, 3266404, 1651831, 2229391, 1651831, 2229391, 3266404, 3266404, 3266404, 3266404, 4535482, 2888683, 2869141, 2546353, 2309365]⟩]
private theorem success : checkAll pk2_16_16_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_16_16_16_0 lg mn ≤ 126446684660665624 := by decide +kernel
theorem cert : Cert pk2_16_16_16_0 ![5000000000000,1490000000000,0,0] 126446684660665624 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_16_16_16_0 126446684660665624 ≤ 128976525559985669 := by decide +kernel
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
  | none => ![2076747098902,133946494200,20811843696,414329501]
  | some i => match i.val with
    | 1 => ![440467522995,116628465585,19860538839,406356250]
    | 3 => ![440467522995,116628465585,19860538839,406356398]
    | 4 => ![440467522995,116628465585,19860538839,406356398]
    | 5 => ![1873480893742,113975738742,19830531350,455933335]
    | 7 => ![1889593583942,113975738742,19830531350,451420667]
    | 9 => ![1726134147416,113975738742,21739270656,497199139]
    | 10 => ![2050184499802,116180657944,20516101850,423567441]
    | 12 => ![1986492947416,115257582050,23000534976,428910459]
    | 13 => ![2036137955062,114097324025,19830531350,447394821]
    | 15 => ![1967954823822,114988914675,19830531350,447394821]
    | 16 => ![2224992147416,118988231771,23258324432,379265783]
    | 17 => ![2124119467482,117252190462,21255953150,398683933]
    | 18 => ![2448001424562,123403284524,26871271680,342118671]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 158467783, 97998933, 207533203, 207533203, 207533203, 207533203, 97998933, 97998933, 97998933, 97998933, 70336738, 137165290, 133283254, 159592557, 175429710],[4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 2428954, 4043875, 1799473, 1799473, 1799473, 1799473, 4043875, 4043875, 4043875, 4043875, 5706075, 2835434, 2920647, 2410231, 2169350]⟩,
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998933, 207533203, 207533203, 207533203, 207533203, 97998933, 97998933, 97998933, 97998933, 70336738, 137165290, 133283254, 159592557, 175429710],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 2428954, 4043875, 1799473, 1799473, 1799473, 1799473, 4043875, 4043875, 4043875, 4043875, 5706075, 2835434, 2920647, 2410231, 2169350]⟩,
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998933, 207533203, 207533203, 170456466, 207533203, 97998932, 97998933, 97998933, 97998933, 70336738, 137165291, 133283254, 159592557, 175429710],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 2428954, 4043875, 1799473, 1799473, 2229391, 1799473, 4043876, 4043875, 4043875, 4043875, 5706075, 2835434, 2920647, 2410231, 2169350]⟩,
⟨53888,113974958739,12086937594,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 191586108, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 80908897, 137165291, 133283254, 161643121, 175429710],[3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 1974296, 3565376, 1799473, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 4933826, 2835434, 2920647, 2376098, 2169350]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761529, 127761529, 127761529, 127761529, 192372173, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 81159827, 137165290, 133283254, 161691791, 175429710],[3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 1964806, 3565376, 1799473, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 4918908, 2835434, 2920647, 2375287, 2169350]⟩,
⟨53272,113974958739,13144901788,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 184397763, 114034434, 220432238, 202924354, 202924354, 220432238, 114034434, 114034434, 114034434, 114034434, 78614206, 137165290, 135534501, 161198045, 176758492],[3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 2061080, 3442025, 1693295, 1837411, 1837411, 1693295, 3442025, 3442025, 3442025, 3442025, 5087596, 2835434, 2871231, 2383506, 2153308]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619601, 138619601, 170456466, 112951384, 212165437, 202924354, 212165437, 212165437, 112951384, 112951384, 112951384, 112951384, 83660776, 137997294, 134091710, 162176872, 176191455],[2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2229391, 3479666, 1761343, 1837411, 1761343, 1761343, 3479666, 3479666, 3479666, 3479666, 4770227, 2817171, 2902901, 2367213, 2160154]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 197099425, 121889339, 228954298, 228954298, 228954298, 202924354, 121889339, 121889339, 121889339, 121889339, 82668879, 138229210, 137021841, 161984485, 177409389],[2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 1907734, 3214481, 1623145, 1623145, 1623145, 1837411, 3214481, 3214481, 3214481, 3214481, 4829195, 2812080, 2838582, 2370415, 2145450]⟩,
⟨46746,114096544022,7933366303,0,0,0,0,[128733659, 128733659, 128733659, 128733659, 128733659, 128733659, 128733659, 128733659, 128733659, 128733659, 196195050, 110485302, 207533203, 207533203, 170456466, 207533203, 110485302, 110485302, 110485302, 110485302, 83442026, 137165291, 133283254, 162134443, 175429710],[3022928, 3022928, 3022928, 3022928, 3022928, 3022928, 3022928, 3022928, 3022928, 3022928, 1918653, 3565376, 1799473, 1799473, 2229391, 1799473, 3565376, 3565376, 3565376, 3565376, 4783232, 2835434, 2920647, 2367919, 2169350]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059793, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 133059793, 133059793, 133059793, 196195050, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 82380181, 137165291, 133283254, 161928489, 175429710],[2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 1918653, 3565376, 1799473, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 4846358, 2835434, 2920647, 2371347, 2169350]⟩,
⟨48940,118987451768,9452276092,0,0,0,0,[150438925, 150438925, 150438925, 150438925, 150438925, 150438925, 150438925, 150438925, 150438925, 150438925, 208734681, 122816637, 230696114, 230696114, 202924354, 230696114, 122816637, 122816637, 122816637, 122816637, 86383130, 141325619, 137325838, 162704896, 178005637],[2562602, 2562602, 2562602, 2562602, 2562602, 2562602, 2562602, 2562602, 2562602, 2562602, 1789583, 3188529, 1608808, 1608808, 1837411, 1608808, 3188529, 3188529, 3188529, 3188529, 4608384, 2744112, 2831909, 2358423, 2138251]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 143618593, 143618593, 203813581, 115612718, 202924354, 202924354, 217164429, 217164429, 115612718, 115612718, 115612718, 115612718, 84812197, 138895171, 134964176, 162400200, 177013512],[2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 1830091, 3390145, 1837411, 1837411, 1720194, 1720194, 3390145, 3390145, 3390145, 3390145, 4701776, 2797462, 2883750, 2363495, 2150229]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 170456466, 135812850, 202924354, 202924354, 202924354, 250671240, 135812850, 135812850, 135812850, 135812850, 89856145, 144990077, 141586389, 163378518, 178563160],[2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2229391, 2865121, 1837411, 1837411, 1837411, 1444382, 2865121, 2865121, 2865121, 2865121, 4427805, 2663674, 2738388, 2347210, 2131520]⟩,
⟨65075,133945714197,20810717487,0,0,0,0,[140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 170456466, 113907520, 213961422, 213961422, 213961422, 213961422, 113907520, 113907520, 113907520, 113907520, 84074446, 138319874, 134405160, 162257107, 176486795],[2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2229391, 3446436, 1746559, 1746559, 1746559, 1746559, 3446436, 3446436, 3446436, 3446436, 4745635, 2810090, 2896020, 2365877, 2156588]⟩]
private theorem success : checkAll pk2_20_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_0_0_0 lg mn ≤ 123108398693651220 := by decide +kernel
theorem cert : Cert pk2_20_0_0_0 ![5000000000000,1490000000000,0,0] 123108398693651220 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_0_0_0 123108398693651220 ≤ 125638239592971265 := by decide +kernel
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
  | none => ![2076746980545,133946494200,20811843696,414329501]
  | some i => match i.val with
    | 1 => ![440467767739,116628465585,19860538839,406356398]
    | 3 => ![440467767739,116628465585,19860538839,406356398]
    | 4 => ![440467767739,116628465585,19860538839,406356398]
    | 5 => ![1873480775385,113975738742,19830531902,455933335]
    | 7 => ![1889593465585,113975738742,19830531902,451420667]
    | 9 => ![1726133992159,113975738742,21026434802,497199139]
    | 10 => ![2050184381445,116180657944,20516102402,423567441]
    | 12 => ![1986492792159,115257582050,23134651977,428910459]
    | 13 => ![2457624227225,114097324025,19830531902,447394821]
    | 15 => ![1967954705465,114988914675,19830531902,447394821]
    | 16 => ![2274882792159,119975942323,22764274237,370955435]
    | 17 => ![2124119349125,117252190462,21255952802,398683294]
    | 18 => ![2448001592159,123403284524,26871241865,342118671]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116627685582,19859463127,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998932, 207533203, 207533203, 207533203, 202924354, 97998932, 97998932, 97998932, 97998932, 70336738, 133179726, 129410489, 148042798, 162860960],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 2428954, 4043876, 1799473, 1799473, 1799473, 1837411, 4043876, 4043876, 4043876, 4043876, 5706075, 2922919, 3005657, 2602487, 2355825]⟩,
⟨66736,116627685582,19859463127,135946601,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998932, 207533203, 207533203, 207533203, 207533203, 97998933, 97998933, 97998933, 97998933, 70336738, 133179726, 129410489, 148042798, 162860960],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 2428954, 4043876, 1799473, 1799473, 1799473, 1799473, 4043875, 4043875, 4043875, 4043875, 5706075, 2922919, 3005657, 2602487, 2355825]⟩,
⟨66736,116627685582,19859463127,135946601,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998933, 207533203, 207533203, 207533203, 207533203, 97998933, 97998933, 97998933, 97998933, 70336738, 133179726, 129410489, 148042798, 162860960],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 2428954, 4043875, 1799473, 1799473, 1799473, 1799473, 4043875, 4043875, 4043875, 4043875, 5706075, 2922919, 3005657, 2602487, 2355825]⟩,
⟨53888,113974958739,12086937594,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 191586108, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 80908897, 133179726, 129410489, 150093361, 162860960],[3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 1974296, 3565376, 1799473, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 4933826, 2922919, 3005657, 2568354, 2355825]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761529, 127761529, 127761529, 127761529, 127761528, 192372173, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 81159827, 133179726, 129410489, 150142031, 162860960],[3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 1964806, 3565376, 1799473, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 4918908, 2922919, 3005657, 2567544, 2355825]⟩,
⟨53272,113974958739,13144901788,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 184397763, 114034434, 215613633, 215613633, 202924354, 215613633, 114034434, 114034434, 114034434, 114034434, 78614206, 133179726, 130820753, 149648285, 164189741],[3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 2061080, 3442025, 1732959, 1732959, 1837411, 1732959, 3442025, 3442025, 3442025, 3442025, 5087596, 2922919, 2974700, 2575763, 2333707]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619601, 138619600, 200206639, 112951384, 212165437, 202924354, 212165437, 202924354, 112951384, 112951384, 112951384, 112951384, 83660776, 134011730, 130218945, 150627112, 163622705],[2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 1870221, 3479666, 1761343, 1837411, 1761343, 1837411, 3479666, 3479666, 3479666, 3479666, 4770227, 2904656, 2987910, 2559469, 2343146]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 197099425, 121889339, 229860692, 229860692, 202924354, 229860692, 121889339, 121889339, 121889339, 121889339, 82668879, 134072584, 133307268, 150434725, 164840638],[2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 1907734, 3214481, 1615684, 1615684, 1837411, 1615684, 3214481, 3214481, 3214481, 3214481, 4829195, 2903321, 2920120, 2562672, 2322872]⟩,
⟨46746,114096544022,7933366303,0,0,0,0,[128733659, 128733659, 128733659, 128733659, 128733659, 128733659, 128733659, 128733659, 128733659, 128733659, 196195050, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 90006005, 133179726, 129410489, 151857825, 162860960],[3022928, 3022928, 3022928, 3022928, 3022928, 3022928, 3022928, 3022928, 3022928, 3022928, 1918653, 3565376, 1799473, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 4420239, 2922919, 3005657, 2538983, 2355825]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059792, 133059792, 133059792, 133059792, 196195050, 110485302, 207533203, 207533203, 207533203, 202924354, 110485302, 110485302, 110485302, 110485302, 82380181, 133179726, 129410489, 150378729, 162860960],[2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 1918653, 3565376, 1799473, 1799473, 1799473, 1837411, 3565376, 3565376, 3565376, 3565376, 4846358, 2922919, 3005657, 2563604, 2355825]⟩,
⟨48940,119975162320,9246821416,0,0,0,0,[153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 153812175, 211168595, 121039517, 227358011, 227358011, 227358011, 227358011, 121039517, 121039517, 121039517, 121039517, 87160093, 136740493, 132870479, 151305835, 165561613],[2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 2506451, 1769548, 3238265, 1636285, 1636285, 1636285, 1636285, 3238265, 3238265, 3238265, 3238265, 4563920, 2844758, 2929708, 2548171, 2310871]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618593, 143618593, 143618593, 203813581, 115612718, 217164429, 202924354, 217164429, 217164429, 115612718, 115612718, 115612718, 115612718, 84812197, 134909607, 131091411, 150850440, 164444761],[2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 1830091, 3390145, 1720194, 1837411, 1720194, 1720194, 3390145, 3390145, 3390145, 3390145, 4701776, 2884947, 2968759, 2555752, 2329462]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 219614242, 135812850, 250671240, 250671240, 250671240, 250671240, 135812850, 135812850, 135812850, 135812850, 89856145, 139746406, 137713624, 151828758, 165994410],[2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 1700028, 2865121, 1444382, 1444382, 1444382, 1444382, 2865121, 2865121, 2865121, 2865121, 4427805, 2778776, 2823397, 2539467, 2303666]⟩,
⟨65075,133945714197,20810717487,0,0,0,0,[140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 140415585, 170456466, 113907520, 213961422, 213961422, 202924354, 213961422, 113907520, 113907520, 113907520, 113907520, 84074446, 134334310, 130532395, 150707347, 163918044],[2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2764087, 2229391, 3446436, 1746559, 1746559, 1837411, 1746559, 3446436, 3446436, 3446436, 3446436, 4745635, 2897575, 2981030, 2558134, 2338229]⟩]
private theorem success : checkAll pk2_20_16_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_16_16_0 lg mn ≤ 119075212792097324 := by decide +kernel
theorem cert : Cert pk2_20_16_16_0 ![5000000000000,1490000000000,0,0] 119075212792097324 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_16_16_0 119075212792097324 ≤ 121605053691417369 := by decide +kernel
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
  | none => ![1614020965252,124238355938,22636650089,438750583]
  | some i => match i.val with
    | 1 => ![440467429085,118902601312,19347307131,406356277]
    | 3 => ![415725206354,118902601312,19347307131,430886211]
    | 4 => ![415725206354,118902601312,19347307131,430886211]
    | 5 => ![1429347420752,106261007803,19317300169,510956087]
    | 7 => ![1460425678252,106261007803,19317300169,510956087]
    | 9 => ![1329850979412,106358697382,19317300169,539582195]
    | 10 => ![1564293104772,106261007803,19317300169,510956087]
    | 12 => ![1401431738941,106261007803,21851147123,509633063]
    | 13 => ![1582209409852,106261007803,19317300169,510956087]
    | 15 => ![1485476988452,106261007803,19317300169,510956087]
    | 16 => ![1663228399412,108726857478,20022991069,495465671]
    | 17 => ![1604608267332,107003070172,19317300169,510956087]
    | 18 => ![1736394938941,109888119938,24079564771,406413799]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,118901821309,19346231419,135946600,2862185,100334165,3945200,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 155837848, 96372540, 200339273, 200339273, 200339273, 200339273, 96372540, 96372540, 96372540, 96372540, 70722064, 133179726, 129410489, 154422962, 169722927],[5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5762733, 5305243, 5305243, 2472732, 4112599, 1868620, 1868620, 1868620, 1868620, 4112599, 4112599, 4112599, 4112599, 5675414, 2922919, 3005657, 2496284, 2241602]⟩,
⟨66736,118901821309,19346231419,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 154630777, 95626068, 200339273, 200339273, 200339273, 200339273, 95626068, 95626068, 95626068, 95626068, 70336738, 133179726, 129410489, 154348225, 169722927],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 2492824, 4144141, 1868620, 1868620, 1868620, 1868620, 4144141, 4144141, 4144141, 4144141, 5706075, 2922919, 3005657, 2497528, 2241602]⟩,
⟨66736,118901821309,19346231419,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 154630777, 95626068, 200339273, 200339273, 200339273, 200339273, 95626068, 95626068, 95626068, 95626068, 70336738, 133179726, 129410489, 154348225, 169722927],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 2492824, 4144141, 1868620, 1868620, 1868620, 1868620, 4144141, 4144141, 4144141, 4144141, 5706075, 2922919, 3005657, 2497528, 2241602]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 103936882, 116263772, 116263772, 180306660, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 78533092, 133179726, 129410489, 155937980, 169722927],[3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3792967, 3371924, 3371924, 2110471, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 5093205, 2922919, 3005657, 2471065, 2241602]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[118791706, 118791706, 118791706, 118791706, 118791706, 118791706, 118791706, 103936882, 118791706, 118791706, 181822828, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 79017089, 133179726, 129410489, 156031855, 169722927],[3301175, 3301175, 3301175, 3301175, 3301175, 3301175, 3301175, 3792967, 3301175, 3301175, 2092167, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 5059739, 2922919, 3005657, 2469502, 2241602]⟩,
⟨53272,106357917379,14750672421,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 175452703, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 76983593, 133179726, 129410489, 155637441, 169722927],[3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3966139, 3645821, 3645821, 2169072, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 5200344, 2922919, 3005657, 2476068, 2241602]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 103936882, 127240336, 127240336, 186890028, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 80634660, 133179726, 129410489, 156345597, 169722927],[3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3792967, 3064722, 3064722, 2030991, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 4950129, 2922919, 3005657, 2464280, 2241602]⟩,
⟨51784,106260227800,12176495281,0,0,0,0,[113993085, 113993085, 113993085, 113993085, 113993085, 113993085, 113993085, 103936882, 113993085, 113993085, 170456466, 110662224, 217462104, 217462104, 217462104, 217462104, 110662224, 110662224, 110662224, 110662224, 78098347, 133179726, 132398908, 155853657, 170968898],[3443462, 3443462, 3443462, 3443462, 3443462, 3443462, 3443462, 3792967, 3443462, 3443462, 2229391, 3559227, 1717743, 1717743, 1717743, 1717743, 3559227, 3559227, 3559227, 3559227, 5123265, 2922919, 2940059, 2472468, 2223205]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240337, 127240337, 127240337, 127240337, 127240337, 127240337, 127240337, 103936882, 128697654, 128697654, 186948419, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 80913677, 133179726, 129410489, 156399715, 169722927],[3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3792967, 3023936, 3023936, 2030286, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 4933542, 2922919, 3005657, 2463379, 2241602]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 103936882, 120829392, 120829392, 183044962, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 79407223, 133179726, 129410489, 156107525, 169722927],[3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3792967, 3244146, 3244146, 2077412, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 5032764, 2922919, 3005657, 2468243, 2241602]⟩,
⟨48940,108726077475,11586754993,0,0,0,0,[135287768, 135287768, 135287768, 135287768, 135287768, 135287768, 135287768, 124866953, 135287768, 135287768, 191716602, 109193898, 202924354, 205107456, 205107456, 205107456, 109193898, 109193898, 109193898, 109193898, 82175417, 134036148, 130242672, 156644441, 170507028],[2876646, 2876646, 2876646, 2876646, 2876646, 2876646, 2876646, 3131146, 2876646, 2876646, 1972721, 3610259, 1837411, 1819441, 1819441, 1819441, 3610259, 3610259, 3610259, 3610259, 4858532, 2904120, 2987390, 2459305, 2228781]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 113693081, 130519585, 130519585, 186948419, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 81262503, 133179726, 129410489, 156467373, 169722927],[2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 3453889, 2981311, 2981311, 2030286, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 4912804, 2922919, 3005657, 2462253, 2241602]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 195286040, 120767914, 232518984, 202924354, 232518984, 202924354, 120767914, 120767914, 120767914, 120767914, 83314867, 135706161, 135026759, 156865447, 171806306],[2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2984816, 2746010, 2746010, 1929627, 3245866, 1593803, 1837411, 1593803, 1837411, 3245866, 3245866, 3245866, 3245866, 4790792, 2867462, 2882376, 2455626, 2213095]⟩,
⟨65075,124237575935,22635523880,0,0,0,0,[131285217, 131285217, 131285217, 131285217, 131285217, 131285217, 131285217, 121172708, 131285217, 131285217, 189316009, 117075954, 222565047, 222565047, 222565047, 222565047, 117075954, 117075954, 117075954, 117075954, 81409091, 137171734, 133289516, 156495805, 171500371],[2964505, 2964505, 2964505, 2964505, 2964505, 2964505, 2964505, 3234537, 2964505, 2964505, 2001703, 3349194, 1675738, 1675738, 1675738, 1675738, 3349194, 3349194, 3349194, 3349194, 4904089, 2835292, 2920509, 2461779, 2216788]⟩]
private theorem success : checkAll pk2_20_20_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_20_0_0 lg mn ≤ 116085101294794955 := by decide +kernel
theorem cert : Cert pk2_20_20_0_0 ![5000000000000,1490000000000,0,0] 116085101294794955 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_20_0_0 116085101294794955 ≤ 118614942194115000 := by decide +kernel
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
  | none => ![1614020981229,124238355938,22636650089,438750583]
  | some i => match i.val with
    | 1 => ![440467445062,118902601312,19347307131,406356277]
    | 3 => ![415725217396,118902601312,19347307131,430886211]
    | 4 => ![415725217396,118902601312,19347307131,430886211]
    | 5 => ![1429347436729,106261007803,19317300193,510956087]
    | 7 => ![1460425694229,106261007803,19317300193,510956087]
    | 9 => ![1329850995389,106358697382,19317300193,539582195]
    | 10 => ![1564293120749,106261007803,19317300193,510956087]
    | 12 => ![1401431749983,106261007803,21851130989,509633063]
    | 13 => ![1849896265329,106261007803,19317300193,510956087]
    | 15 => ![1485477004429,106261007803,19317300193,510956087]
    | 16 => ![1663228415389,108726857478,20022991093,495465671]
    | 17 => ![1604608283309,107003070172,19317300193,510956087]
    | 18 => ![1736394949983,109888119938,24991967805,406410844]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,118901821309,19346231419,135946600,2862185,100334165,3945200,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 155837848, 96372540, 200339273, 200339273, 200339273, 200339273, 96372540, 96372540, 96372540, 96372540, 70722064, 133179726, 129410489, 148117535, 162860960],[5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5762733, 5305243, 5305243, 2472732, 4112599, 1868620, 1868620, 1868620, 1868620, 4112599, 4112599, 4112599, 4112599, 5675414, 2922919, 3005657, 2601243, 2355825]⟩,
⟨66736,118901821309,19346231419,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 154630777, 95626068, 200339273, 200339273, 200339273, 200339273, 95626068, 95626068, 95626068, 95626068, 70336738, 133179726, 129410489, 148042798, 162860960],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 2492824, 4144141, 1868620, 1868620, 1868620, 1868620, 4144141, 4144141, 4144141, 4144141, 5706075, 2922919, 3005657, 2602487, 2355825]⟩,
⟨66736,118901821309,19346231419,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 154630777, 95626068, 200339273, 200339273, 200339273, 200339273, 95626068, 95626068, 95626068, 95626068, 70336738, 133179726, 129410489, 148042798, 162860960],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 2492824, 4144141, 1868620, 1868620, 1868620, 1868620, 4144141, 4144141, 4144141, 4144141, 5706075, 2922919, 3005657, 2602487, 2355825]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 103936882, 116263772, 116263772, 180306660, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 78533092, 133179726, 129410489, 149632553, 162860960],[3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3792967, 3371924, 3371924, 2110471, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 5093205, 2922919, 3005657, 2576024, 2355825]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[118791706, 118791706, 118791706, 118791706, 118791706, 118791706, 118791706, 103936882, 118791706, 118791706, 181822828, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 79017089, 133179726, 129410489, 149726428, 162860960],[3301175, 3301175, 3301175, 3301175, 3301175, 3301175, 3301175, 3792967, 3301175, 3301175, 2092167, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 5059739, 2922919, 3005657, 2574462, 2355825]⟩,
⟨53272,106357917379,14750672421,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 175452703, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 76983593, 133179726, 129410489, 149332014, 162860960],[3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3966139, 3645821, 3645821, 2169072, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 5200344, 2922919, 3005657, 2581027, 2355825]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 103936882, 127240336, 127240336, 170456466, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 80634660, 133179726, 129410489, 150040170, 162860960],[3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3792967, 3064722, 3064722, 2229391, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 4950129, 2922919, 3005657, 2569239, 2355825]⟩,
⟨51784,106260227800,12176495281,0,0,0,0,[113993085, 113993085, 113993085, 113993085, 113993085, 113993085, 113993085, 103936882, 113993085, 113993085, 178944779, 110662224, 217462104, 217462104, 217462104, 217462104, 110662224, 110662224, 110662224, 110662224, 78098347, 133179726, 132398908, 149548230, 164106931],[3443462, 3443462, 3443462, 3443462, 3443462, 3443462, 3443462, 3792967, 3443462, 3443462, 2126913, 3559227, 1717743, 1717743, 1717743, 1717743, 3559227, 3559227, 3559227, 3559227, 5123265, 2922919, 2940059, 2577428, 2335085]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 103936882, 128697654, 128697654, 200339273, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 85082476, 133179726, 129410489, 150902863, 162860960],[3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3792967, 3023936, 3023936, 1868620, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 4685708, 2922919, 3005657, 2554879, 2355825]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 103936882, 120829392, 120829392, 183044962, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 79407223, 133179726, 129410489, 149802098, 162860960],[3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3792967, 3244146, 3244146, 2077412, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 5032764, 2922919, 3005657, 2573202, 2355825]⟩,
⟨48940,108726077475,11586754993,0,0,0,0,[135287768, 135287768, 135287768, 135287768, 135287768, 135287768, 135287768, 124866953, 135287768, 135287768, 191716602, 109193898, 205107456, 205107456, 202924354, 205107456, 109193898, 109193898, 109193898, 109193898, 82175417, 134036148, 130242672, 150339014, 163645061],[2876646, 2876646, 2876646, 2876646, 2876646, 2876646, 2876646, 3131146, 2876646, 2876646, 1972721, 3610259, 1819441, 1819441, 1837411, 1819441, 3610259, 3610259, 3610259, 3610259, 4858532, 2904120, 2987390, 2564265, 2342773]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 113693081, 130519585, 130519585, 188856808, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 81262503, 133179726, 129410489, 150161946, 162860960],[2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 3453889, 2981311, 2981311, 2007246, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 4912804, 2922919, 3005657, 2567212, 2355825]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 170456466, 120767914, 238683978, 238683978, 238683978, 238683978, 120767914, 120767914, 120767914, 120767914, 83314867, 135706161, 136102725, 150560020, 164944339],[2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2984816, 2746010, 2746010, 2229391, 3245866, 1543055, 1543055, 1543055, 1543055, 3245866, 3245866, 3245866, 3245866, 4790792, 2867462, 2858758, 2560586, 2321146]⟩,
⟨65075,124237575935,22635523880,0,0,0,0,[131285217, 131285217, 131285217, 131285217, 131285217, 131285217, 131285217, 121172708, 131285217, 131285217, 189316009, 117075954, 222565047, 202924354, 222565047, 222565047, 117075954, 117075954, 117075954, 117075954, 81409091, 137171734, 133289516, 150190378, 164638404],[2964505, 2964505, 2964505, 2964505, 2964505, 2964505, 2964505, 3234537, 2964505, 2964505, 2001703, 3349194, 1675738, 1837411, 1675738, 1675738, 3349194, 3349194, 3349194, 3349194, 4904089, 2835292, 2920509, 2566739, 2326238]⟩]
private theorem success : checkAll pk2_20_20_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_20_16_0 lg mn ≤ 114127380296755350 := by decide +kernel
theorem cert : Cert pk2_20_20_16_0 ![5000000000000,1490000000000,0,0] 114127380296755350 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_20_16_0 114127380296755350 ≤ 116657221196075395 := by decide +kernel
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
  | none => ![1127444568180,102011909490,26814481151,481372064]
  | some i => match i.val with
    | 1 => ![440467429084,115230780851,20175971253,406356056]
    | 3 => ![415725206353,115230780851,20175971253,432164437]
    | 4 => ![415725206353,115230780851,20175971253,432164437]
    | 5 => ![972853704091,91516521892,20145964291,612654433]
    | 7 => ![1171212937931,91516521892,20145964291,612654433]
    | 9 => ![917749098151,91516521892,20145964291,612654433]
    | 10 => ![1064830779651,93619777704,20172581761,612654433]
    | 12 => ![849604568180,93062786965,21517271934,648055243]
    | 13 => ![1231089442711,91516521892,20145964291,612654433]
    | 15 => ![995484965691,92034035251,20145964291,612654433]
    | 16 => ![820727992431,94192022030,20145964291,671121783]
    | 17 => ![1076556593791,93887919877,20145964291,612654433]
    | 18 => ![1044082968180,93145333022,22875140414,552739915]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,115230000848,20174895541,135946600,2862185,100334165,3945200,[67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 55833362, 79506135, 79506135, 151317496, 93577084, 181365739, 181365739, 181365739, 170456466, 93577084, 93577084, 93577084, 93577084, 70722064, 133179726, 129410489, 154422962, 169722927],[5960029, 5960029, 5960029, 5960029, 5960029, 5960029, 5960029, 7241025, 5025924, 5025924, 2547977, 4239948, 2097685, 2097685, 2097685, 2229391, 4239948, 4239948, 4239948, 4239948, 5675414, 2922919, 3005657, 2496284, 2241602]⟩,
⟨66736,115230000848,20174895541,128310011,3034785,94698049,4183354,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 133179726, 129410489, 154348225, 169722927],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 2568070, 4277635, 2097685, 2097685, 2097685, 2097685, 4277635, 4277635, 4277635, 4277635, 5706075, 2922919, 3005657, 2497528, 2241602]⟩,
⟨66736,115230000848,20174895541,128310011,3034785,94698049,4183354,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 133179726, 129410489, 154348225, 169722927],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 2568070, 4277635, 2097685, 2097685, 2097685, 2097685, 4277635, 4277635, 4277635, 4277635, 5706075, 2922919, 3005657, 2497528, 2241602]⟩,
⟨53888,91515741889,17069163337,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 116031130, 116031130, 167985210, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 76042796, 133179726, 129410489, 155454965, 169722927],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 4899688, 3378435, 3378435, 2270528, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 5265395, 2922919, 3005657, 2479105, 2241602]⟩,
⟨49888,91515741889,14870749438,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 96374955, 136118666, 136118666, 177662213, 96554423, 181365739, 181365739, 181365739, 181365739, 96554423, 96554423, 96554423, 96554423, 79131926, 133179726, 129410489, 156054129, 169722927],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 4112497, 2858408, 2858408, 2142397, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 5051799, 2922919, 3005657, 2469131, 2241602]⟩,
⟨53272,91515741889,17879594584,0,0,0,0,[98112947, 98112947, 98112946, 98112947, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 165296916, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 75184628, 133179726, 129410489, 155288516, 169722927],[4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 5175277, 3577373, 3577373, 2315277, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 5324733, 2922919, 3005657, 2481876, 2241602]⟩,
⟨58946,93618997701,20171535405,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 172472330, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 77475191, 133179726, 129410489, 155732791, 169722927],[3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 4501912, 3103241, 3103241, 2205054, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 5166353, 2922919, 3005657, 2474480, 2241602]⟩,
⟨51784,93062006962,15121299506,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 161972462, 100166280, 190633576, 190633576, 190633576, 190633576, 100166280, 100166280, 100166280, 100166280, 74123383, 134256765, 131027989, 155082678, 170330797],[4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 5555412, 3838681, 3838681, 2370615, 3952294, 1985796, 1985796, 1985796, 1985796, 3952294, 3952294, 3952294, 3952294, 5404767, 2899278, 2970151, 2485302, 2231483]⟩,
⟨46746,91515741889,12801566796,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 100870191, 136118666, 136118666, 177662213, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 80064408, 133179726, 129410489, 156234992, 169722927],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3922550, 2858408, 2858408, 2142397, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 4987323, 2922919, 3005657, 2466121, 2241602]⟩,
⟨49416,92033255248,14569376463,0,0,0,0,[106423392, 106423392, 106423392, 106423392, 106423393, 106423392, 106423393, 83182166, 118450550, 118450550, 169089281, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 76395242, 133179726, 129410489, 155523325, 169722927],[3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 4798681, 3310723, 3310723, 2252149, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 5241026, 2922919, 3005657, 2477967, 2241602]⟩,
⟨48940,94191242027,14610160894,0,0,0,0,[87740788, 87740788, 87740788, 87740788, 87740788, 87740788, 87740788, 70062265, 99767946, 99767946, 160563714, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 73673678, 133179726, 129410489, 154995454, 169722927],[4534602, 4534602, 4534602, 4534602, 4534602, 4534602, 4534602, 5727915, 3969126, 3969126, 2394065, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 5440551, 2922919, 3005657, 2486754, 2241602]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 127117622, 127117622, 173044389, 96554423, 181365739, 181365739, 181365739, 181365739, 96554423, 96554423, 96554423, 96554423, 77657806, 133179726, 129410489, 155768210, 169722927],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 4457466, 3068156, 3068156, 2198148, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 5153726, 2922919, 3005657, 2473891, 2241602]⟩,
⟨50132,93144553019,14523007391,0,0,0,0,[111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 86830657, 123645964, 123645964, 171460142, 106033609, 199808363, 199808363, 199808363, 199808363, 106033609, 106033609, 106033609, 106033609, 77152077, 134314261, 132629249, 155670120, 170816993],[3525980, 3525980, 3525980, 3525980, 3525980, 3525980, 3525980, 4581779, 3165318, 3165318, 2217274, 3720095, 1875030, 1875030, 1875030, 1875030, 3720095, 3720095, 3720095, 3720095, 5188695, 2898016, 2935003, 2475524, 2225039]⟩,
⟨65075,102011129487,26813354942,0,0,0,0,[120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 93089053, 132557855, 132557855, 175526969, 108548598, 202924354, 226221019, 226221019, 226221019, 108548598, 108548598, 108548598, 108548598, 78450305, 140490202, 137239005, 155921922, 171025397],[3252505, 3252505, 3252505, 3252505, 3252505, 3252505, 3252505, 4264587, 2936570, 2936570, 2168176, 3632686, 1837411, 1645644, 1645644, 1645644, 3632686, 3632686, 3632686, 3632686, 5098929, 2762450, 2833816, 2471332, 2222523]⟩]
private theorem success : checkAll pk2_20_20_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_20_4_0 lg mn ≤ 111395511523162213 := by decide +kernel
theorem cert : Cert pk2_20_20_4_0 ![5000000000000,1490000000000,0,0] 111395511523162213 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_20_4_0 111395511523162213 ≤ 113925352422482258 := by decide +kernel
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
  | none => ![1614021105240,124238355938,22636650089,438751223]
  | some i => match i.val with
    | 1 => ![440467563419,118902601312,19347307131,406356277]
    | 3 => ![415724972653,118902601312,19347307131,430886211]
    | 4 => ![415724972653,118902601312,19347307131,430886211]
    | 5 => ![1429347224026,106261007803,19317299643,510955879]
    | 7 => ![1460425812586,106261007803,19317299643,510955879]
    | 9 => ![1329850782686,106358697382,19317299643,539582195]
    | 10 => ![1564293239106,106261007803,19317299643,510955879]
    | 12 => ![1401431582706,106261007803,21851160805,509633063]
    | 13 => ![1582209544186,106261007803,19317299643,510955879]
    | 15 => ![1485477122786,106261007803,19317299643,510955879]
    | 16 => ![1610033150826,108063070323,20549754243,483902983]
    | 17 => ![1604608401666,107003070172,19317299643,510955879]
    | 18 => ![1736394780106,109888119938,24079578453,406413591]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,118901821309,19346231419,135946600,2862185,100334165,3945200,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 155837848, 96372540, 200339273, 200339273, 200339273, 200339273, 96372540, 96372540, 96372540, 96372540, 70722064, 137165290, 133283254, 159667295, 175429710],[5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5762733, 5305243, 5305243, 2472732, 4112599, 1868620, 1868620, 1868620, 1868620, 4112599, 4112599, 4112599, 4112599, 5675414, 2835434, 2920647, 2408987, 2169350]⟩,
⟨66736,118901821309,19346231419,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 154630777, 95626068, 200339273, 200339273, 200339273, 200339273, 95626068, 95626068, 95626068, 95626068, 70336738, 137165290, 133283254, 159592557, 175429710],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 2492824, 4144141, 1868620, 1868620, 1868620, 1868620, 4144141, 4144141, 4144141, 4144141, 5706075, 2835434, 2920647, 2410231, 2169350]⟩,
⟨66736,118901821309,19346231419,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 154630777, 95626068, 200339273, 200339273, 200339273, 200339273, 95626068, 95626068, 95626068, 95626068, 70336738, 137165290, 133283254, 159592557, 175429710],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 2492824, 4144141, 1868620, 1868620, 1868620, 1868620, 4144141, 4144141, 4144141, 4144141, 5706075, 2835434, 2920647, 2410231, 2169350]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 103936882, 116263772, 116263772, 180306660, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 78533092, 137165290, 133283254, 161182312, 175429710],[3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3792967, 3371924, 3371924, 2110471, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 5093205, 2835434, 2920647, 2383768, 2169350]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[118791706, 118791706, 118791706, 118791706, 118791706, 118791706, 118791706, 103936882, 118791706, 118791706, 181822828, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 79017089, 137165290, 133283254, 161276188, 175429710],[3301175, 3301175, 3301175, 3301175, 3301175, 3301175, 3301175, 3792967, 3301175, 3301175, 2092167, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 5059739, 2835434, 2920647, 2382205, 2169350]⟩,
⟨53272,106357917379,14750672421,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 175452703, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 76983593, 137165290, 133283254, 160881773, 175429710],[3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3966139, 3645821, 3645821, 2169072, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 5200344, 2835434, 2920647, 2388771, 2169350]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 103936882, 127240336, 127240336, 186890028, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 80634660, 137165290, 133283254, 161589930, 175429710],[3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3792967, 3064722, 3064722, 2030991, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 4950129, 2835434, 2920647, 2376983, 2169350]⟩,
⟨51784,106260227800,12176495281,0,0,0,0,[113993085, 113993085, 113993085, 113993085, 113993085, 113993085, 113993085, 103936882, 113993085, 113993085, 170456466, 110662224, 217462104, 217462104, 217462104, 217462104, 110662224, 110662224, 110662224, 110662224, 78098347, 137165290, 136271673, 161097990, 176675681],[3443462, 3443462, 3443462, 3443462, 3443462, 3443462, 3443462, 3792967, 3443462, 3443462, 2229391, 3559227, 1717743, 1717743, 1717743, 1717743, 3559227, 3559227, 3559227, 3559227, 5123265, 2835434, 2855049, 2385172, 2154308]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 103936882, 128697654, 128697654, 186890028, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 80913677, 137165290, 133283254, 161644048, 175429710],[3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3792967, 3023936, 3023936, 2030991, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 4933542, 2835434, 2920647, 2376082, 2169350]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 103936882, 120829392, 120829392, 183044962, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 79407223, 137165290, 133283254, 161351858, 175429710],[3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3792967, 3244146, 3244146, 2077412, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 5032764, 2835434, 2920647, 2380946, 2169350]⟩,
⟨48940,108062290320,11724830034,0,0,0,0,[130960860, 130960860, 130960860, 130960860, 130960860, 130960860, 130960860, 120873334, 130960860, 130960860, 189121470, 111088730, 202924354, 208666669, 208666669, 208666669, 111088730, 111088730, 111088730, 111088730, 81346990, 138660988, 134736620, 161728092, 176799104],[2971625, 2971625, 2971625, 2971625, 2971625, 2971625, 2971625, 3242916, 2971625, 2971625, 2004051, 3544403, 1837411, 1790143, 1790143, 1790143, 3544403, 3544403, 3544403, 3544403, 4907781, 2802602, 2888745, 2374683, 2152817]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519584, 130519584, 130519584, 130519585, 130519584, 130519584, 130519584, 113693081, 130519585, 130519585, 186890028, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 81262503, 137165290, 133283254, 161711706, 175429710],[2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 3453889, 2981311, 2981311, 2030991, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 4912804, 2835434, 2920647, 2374956, 2169350]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 195286040, 120767914, 232518984, 232518984, 232518984, 202924354, 120767914, 120767914, 120767914, 120767914, 83314867, 140175764, 138899524, 162109780, 177513089],[2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2984816, 2746010, 2746010, 1929627, 3245866, 1593803, 1593803, 1593803, 1837411, 3245866, 3245866, 3245866, 3245866, 4790792, 2769352, 2797366, 2368330, 2144198]⟩,
⟨65075,124237575935,22635523880,0,0,0,0,[131285217, 131285217, 131285217, 131285217, 131285217, 131285217, 131285217, 121172708, 131285217, 131285217, 189316009, 117075954, 222565047, 222565047, 222565047, 222565047, 117075954, 117075954, 117075954, 117075954, 81409091, 141157298, 137162281, 161740138, 177207155],[2964505, 2964505, 2964505, 2964505, 2964505, 2964505, 2964505, 3234537, 2964505, 2964505, 2001703, 3349194, 1675738, 1675738, 1675738, 1675738, 3349194, 3349194, 3349194, 3349194, 4904089, 2747806, 2835500, 2374483, 2147891]⟩]
private theorem success : checkAll pk2_20_4_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_4_0_0 lg mn ≤ 118160568646527770 := by decide +kernel
theorem cert : Cert pk2_20_4_0_0 ![5000000000000,1490000000000,0,0] 118160568646527770 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_4_0_0 118160568646527770 ≤ 120690409545847815 := by decide +kernel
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
  | none => ![1127444734479,99191840528,27344560115,481372064]
  | some i => match i.val with
    | 1 => ![440467563418,115230780851,20175971253,406356056]
    | 3 => ![415724972652,115230780851,20175971253,432164437]
    | 4 => ![415724972652,115230780851,20175971253,432164289]
    | 5 => ![972853507365,91516521892,20145963766,612654225]
    | 7 => ![1171212741205,91516521892,20145963766,612654225]
    | 9 => ![917748901425,91516521892,20145963766,612654225]
    | 10 => ![1064830582925,93619777704,20172581761,612654225]
    | 12 => ![849604334479,93062786965,21517285616,648055243]
    | 13 => ![1231089245985,91516521892,20145963766,612654225]
    | 15 => ![995484768965,92034035251,20145963766,612654225]
    | 16 => ![820727795705,94192022030,20145963766,671121783]
    | 17 => ![1076556728125,93887919877,20145963766,612654225]
    | 18 => ![1044082734479,93145333022,22875154096,552739633]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,115230000848,20174895541,135946600,2862185,100334165,3945200,[67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 67478977, 55833362, 79506135, 79506135, 151317496, 93577084, 181365739, 181365739, 181365739, 170456466, 93577084, 93577084, 93577084, 93577084, 70722064, 137165291, 133283254, 159667295, 175429710],[5960029, 5960029, 5960029, 5960029, 5960029, 5960029, 5960029, 7241025, 5025924, 5025924, 2547977, 4239948, 2097685, 2097685, 2097685, 2229391, 4239948, 4239948, 4239948, 4239948, 5675414, 2835434, 2920647, 2408987, 2169350]⟩,
⟨66736,115230000848,20174895541,128310011,3034785,94698049,4183354,[64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 64833846, 53975813, 76861004, 76861004, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 137165290, 133283254, 159592557, 175429710],[6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 6208657, 7499152, 5208821, 5208821, 2568070, 4277635, 2097685, 2097685, 2097685, 2097685, 4277635, 4277635, 4277635, 4277635, 5706075, 2835434, 2920647, 2410231, 2169350]⟩,
⟨66736,115230000848,20174895541,128310011,3034785,94698049,4183354,[64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 64833847, 53975814, 76861004, 76861004, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 137165291, 133283254, 159592557, 175429710],[6208656, 6208656, 6208656, 6208656, 6208656, 6208656, 6208656, 7499152, 5208821, 5208821, 2568070, 4277635, 2097685, 2097685, 2097685, 2097685, 4277635, 4277635, 4277635, 4277635, 5706075, 2835434, 2920647, 2410231, 2169350]⟩,
⟨53888,91515741889,17069163337,0,0,0,0,[104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 104003972, 81483123, 116031130, 116031130, 167985210, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 76042796, 137165290, 133283254, 160699297, 175429710],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 4899688, 3378435, 3378435, 2270528, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 5265395, 2835434, 2920647, 2391808, 2169350]⟩,
⟨49888,91515741889,14870749438,0,0,0,0,[104003973, 104003973, 104003973, 104003973, 104003973, 104003973, 104003973, 96374955, 136118666, 136118666, 177662213, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554423, 96554422, 96554422, 79131926, 137165290, 133283254, 161298461, 175429710],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 4112497, 2858408, 2858408, 2142397, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 5051799, 2835434, 2920647, 2381835, 2169350]⟩,
⟨53272,91515741889,17879594584,0,0,0,0,[98112947, 98112947, 98112947, 98112946, 98112947, 98112947, 98112947, 77346136, 110140104, 110140104, 165296916, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 75184628, 137165291, 133283254, 160532848, 175429710],[4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 4039058, 5175277, 3577373, 3577373, 2315277, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 5324733, 2835434, 2920647, 2394579, 2169350]⟩,
⟨58946,93618997701,20171535405,0,0,0,0,[113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 113836876, 88388302, 125864034, 125864034, 172472330, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 77475191, 137165290, 133283254, 160977123, 175429710],[3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 3448891, 4501912, 3103241, 3103241, 2205054, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 5166353, 2835434, 2920647, 2387184, 2169350]⟩,
⟨51784,93062006962,15121299506,0,0,0,0,[90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 90827864, 72230171, 102855022, 102855022, 161972462, 100166280, 190633576, 190633576, 190633576, 190633576, 100166280, 100166280, 100166280, 100166280, 74123383, 138448678, 134900754, 160327010, 176037580],[4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 4378747, 5555412, 3838681, 3838681, 2370615, 3952294, 1985796, 1985796, 1985796, 1985796, 3952294, 3952294, 3952294, 3952294, 5404767, 2807262, 2885142, 2398005, 2162011]⟩,
⟨46746,91515741889,12801566796,0,0,0,0,[104003973, 104003973, 104003973, 104003973, 104003973, 104003973, 104003973, 100870191, 136118666, 136118666, 180583305, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 80064408, 137165290, 133283254, 161479324, 175429710],[3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3790636, 3922550, 2858408, 2858408, 2107131, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 4987323, 2835434, 2920647, 2378824, 2169350]⟩,
⟨49416,92033255248,14569376463,0,0,0,0,[106423392, 106423393, 106423393, 106423393, 106423392, 106423393, 106423392, 83182166, 118450550, 118450550, 169089281, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 76395242, 137165291, 133283254, 160767657, 175429710],[3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 3706548, 4798681, 3310723, 3310723, 2252149, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 5241026, 2835434, 2920647, 2390670, 2169350]⟩,
⟨48940,94191242027,14610160894,0,0,0,0,[87740788, 87740788, 87740788, 87740788, 87740788, 87740788, 87740788, 70062265, 99767946, 99767946, 160563714, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 73673678, 137165291, 133283254, 160239786, 175429710],[4534602, 4534602, 4534602, 4534602, 4534602, 4534602, 4534602, 5727915, 3969126, 3969126, 2394065, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 5440551, 2835434, 2920647, 2399457, 2169350]⟩,
⟨54848,93887139874,17100042525,0,0,0,0,[115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 115090464, 89268637, 127117622, 127117622, 173044389, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 77657806, 137165290, 133283254, 161012543, 175429710],[3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 3405322, 4457466, 3068156, 3068156, 2198148, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 5153726, 2835434, 2920647, 2386594, 2169350]⟩,
⟨50132,93144553019,14523007391,0,0,0,0,[111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 111618806, 86830657, 123645964, 123645964, 171460142, 106033609, 199808363, 199808363, 199808363, 199808363, 106033609, 106033609, 106033609, 106033609, 77152077, 138517191, 136502014, 160914452, 176523776],[3525980, 3525980, 3525980, 3525980, 3525980, 3525980, 3525980, 4581779, 3165318, 3165318, 2217274, 3720095, 1875030, 1875030, 1875030, 1875030, 3720095, 3720095, 3720095, 3720095, 5188695, 2805758, 2849993, 2388227, 2156141]⟩,
⟨65075,99191060525,27343433906,0,0,0,0,[120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 120530697, 93089053, 132557855, 132557855, 175526969, 108548598, 202924354, 229802634, 229802634, 229802634, 108548598, 108548598, 108548598, 108548598, 78450305, 143535743, 141736863, 161166255, 176732181],[3252505, 3252505, 3252505, 3252505, 3252505, 3252505, 3252505, 4264587, 2936570, 2936570, 2168176, 3632686, 1837411, 1616162, 1616162, 1616162, 3632686, 3632686, 3632686, 3632686, 5098929, 2695598, 2735085, 2384035, 2153625]⟩]
private theorem success : checkAll pk2_20_4_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_20_4_4_0 lg mn ≤ 113470976983238802 := by decide +kernel
theorem cert : Cert pk2_20_4_4_0 ![5000000000000,1490000000000,0,0] 113470976983238802 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_20_4_4_0 113470976983238802 ≤ 116000817882558847 := by decide +kernel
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
  | none => ![1935069971902,114512319441,19693250427,451236915]
  | some i => match i.val with
    | 1 => ![440467522995,117236758972,19723257915,406356250]
    | 3 => ![440467522995,117236758972,19723257915,406356398]
    | 4 => ![440467522995,117236758972,19723257915,406356398]
    | 5 => ![1873480893742,113975738742,19693250427,455933335]
    | 7 => ![1889593583942,113975738742,19693250427,451420667]
    | 9 => ![1726134147416,113975738742,21654492805,497199139]
    | 10 => ![2050184499802,116180657944,20516102427,422638499]
    | 12 => ![1986492947416,115257582050,23134681893,428910459]
    | 13 => ![1944201268822,113981311523,19693250427,451236915]
    | 15 => ![1967954823822,114988914675,19693250427,451236915]
    | 16 => ![2227743747416,119042703075,23158296997,378807427]
    | 17 => ![2124119467482,117252190462,21255952827,398683548]
    | 18 => ![2448001424562,123403284524,26733990757,342118671]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,117235978969,19722182203,135946600,2862185,100334165,3945200,[80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 158467783, 97998933, 207533203, 207533203, 207533203, 207533203, 97998933, 97998933, 97998933, 97998933, 70336738, 137165290, 133283254, 159592557, 175429710],[4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 2428954, 4043875, 1799473, 1799473, 1799473, 1799473, 4043875, 4043875, 4043875, 4043875, 5706075, 2835434, 2920647, 2410231, 2169350]⟩,
⟨66736,117235978969,19722182203,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998932, 207533203, 207533203, 207533203, 170456466, 97998933, 97998933, 97998933, 97998933, 70336738, 137165290, 133283254, 159592557, 175429710],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 2428954, 4043876, 1799473, 1799473, 1799473, 2229391, 4043875, 4043875, 4043875, 4043875, 5706075, 2835434, 2920647, 2410231, 2169350]⟩,
⟨66736,117235978969,19722182203,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998933, 207533203, 207533203, 207533203, 207533203, 97998933, 97998933, 97998933, 97998933, 70336738, 137165290, 133283254, 159592557, 175429710],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 2428954, 4043875, 1799473, 1799473, 1799473, 1799473, 4043875, 4043875, 4043875, 4043875, 5706075, 2835434, 2920647, 2410231, 2169350]⟩,
⟨53888,113974958739,12086937594,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 191586108, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 80908897, 137165290, 133283254, 161643121, 175429710],[3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 1974296, 3565376, 1799473, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 4933826, 2835434, 2920647, 2376098, 2169350]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 170456466, 110485302, 207533203, 207533203, 207533203, 202924354, 110485302, 110485302, 110485302, 110485302, 81159827, 137165290, 133283254, 161691791, 175429710],[3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 2229391, 3565376, 1799473, 1799473, 1799473, 1837411, 3565376, 3565376, 3565376, 3565376, 4918908, 2835434, 2920647, 2375287, 2169350]⟩,
⟨53272,113974958739,13144901788,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 184397763, 114034434, 220786988, 220786988, 170456466, 220786988, 114034434, 114034434, 114034434, 114034434, 78614206, 137165290, 135596415, 161198045, 176758492],[3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 2061080, 3442025, 1690375, 1690375, 2229391, 1690375, 3442025, 3442025, 3442025, 3442025, 5087596, 2835434, 2869871, 2383506, 2153308]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619600, 138619600, 138619601, 138619601, 200206639, 113445200, 213093011, 213093011, 213093011, 213093011, 113445200, 113445200, 113445200, 113445200, 83660776, 138163897, 134253598, 162176872, 176343990],[2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 1870221, 3462504, 1753708, 1753708, 1753708, 1753708, 3462504, 3462504, 3462504, 3462504, 4770227, 2813514, 2899347, 2367213, 2158312]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 170456466, 121889339, 230788266, 230788266, 230788266, 230788266, 121889339, 121889339, 121889339, 121889339, 82668879, 138229210, 137341921, 161984485, 177409389],[2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2229391, 3214481, 1608049, 1608049, 1608049, 1608049, 3214481, 3214481, 3214481, 3214481, 4829195, 2812080, 2831556, 2370415, 2145450]⟩,
⟨46746,113980531520,7958377465,0,0,0,0,[127806085, 127806085, 127806085, 127806085, 127806085, 127806085, 127806085, 127806085, 127806085, 127806085, 170456466, 110485302, 207533203, 202924354, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 82010256, 137165290, 133283254, 161856739, 175429710],[3048888, 3048888, 3048888, 3048888, 3048888, 3048888, 3048888, 3048888, 3048888, 3048888, 2229391, 3565376, 1799473, 1837411, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 4868350, 2835434, 2920647, 2372542, 2169350]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 133059793, 133059793, 196195050, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 82380181, 137165290, 133283254, 161928489, 175429710],[2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 1918653, 3565376, 1799473, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 4846358, 2835434, 2920647, 2371347, 2169350]⟩,
⟨48940,119041923072,9440945461,0,0,0,0,[150624957, 150624957, 150624957, 150624957, 150624957, 150624957, 150624957, 150624957, 150624957, 150624957, 208868910, 122950643, 230947828, 202924354, 230947828, 230947828, 122950643, 122950643, 122950643, 122950643, 86425979, 141370830, 137369769, 162713207, 178012516],[2559505, 2559505, 2559505, 2559505, 2559505, 2559505, 2559505, 2559505, 2559505, 2559505, 1788478, 3184778, 1606736, 1837411, 1606736, 1606736, 3184778, 3184778, 3184778, 3184778, 4605837, 2743119, 2830945, 2358285, 2138168]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618592, 143618592, 143618593, 143618593, 170456466, 116106534, 218092003, 218092003, 218092003, 202924354, 116106534, 116106534, 116106534, 116106534, 84812197, 139061774, 135126063, 162400200, 177166046],[2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2229391, 3376325, 1712558, 1712558, 1712558, 1837411, 3376325, 3376325, 3376325, 3376325, 4701776, 2793805, 2880196, 2363495, 2148387]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 219614242, 135812850, 250671240, 255107921, 255107921, 202924354, 135812850, 135812850, 135812850, 135812850, 89856145, 144990077, 141586389, 163378518, 178563160],[2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 1700028, 2865121, 1444382, 1421658, 1421658, 1837411, 2865121, 2865121, 2865121, 2865121, 4427805, 2663674, 2738388, 2347210, 2131520]⟩,
⟨57995,114511539438,19353456226,0,0,0,0,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 194590757, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 81868052, 137165290, 133283254, 161829157, 175429710],[2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 1938021, 3565376, 1799473, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 4876804, 2835434, 2920647, 2373001, 2169350]⟩]
private theorem success : checkAll pk2_21_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_0_0_0 lg mn ≤ 120025029049002796 := by decide +kernel
theorem cert : Cert pk2_21_0_0_0 ![5000000000000,1490000000000,0,0] 120025029049002796 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_0_0_0 120025029049002796 ≤ 122471880135275051 := by decide +kernel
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
  | none => ![1935070168627,114512319441,19693250953,451236915]
  | some i => match i.val with
    | 1 => ![440467756695,117236758972,19723257915,406356398]
    | 3 => ![440467756695,117236758972,19723257915,406356398]
    | 4 => ![440467756695,117236758972,19723257915,406356250]
    | 5 => ![1873480759407,113975738742,19693250953,455933335]
    | 7 => ![1889593449607,113975738742,19693250953,451420667]
    | 9 => ![1726133981116,113975738742,21654479123,497199139]
    | 10 => ![2050184365467,116180657944,20516102053,422638499]
    | 12 => ![1986492781116,115257582050,23134668211,428910459]
    | 13 => ![1944201134487,113981311523,19693250953,451236915]
    | 15 => ![1967954689487,114988914675,19693250953,451236915]
    | 16 => ![2271227181116,119903568950,22727692705,371564307]
    | 17 => ![2124119333147,117252190462,21255953353,398683757]
    | 18 => ![2448001581116,123403284524,26733977075,342118671]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,117235978969,19722182203,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998932, 207533203, 207533203, 207533203, 207533203, 97998932, 97998932, 97998932, 97998932, 70336738, 133179726, 129410489, 154348225, 169722927],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 2428954, 4043876, 1799473, 1799473, 1799473, 1799473, 4043876, 4043876, 4043876, 4043876, 5706075, 2922919, 3005657, 2497528, 2241602]⟩,
⟨66736,117235978969,19722182203,135946601,2862185,100334165,3945200,[80772199, 80772199, 80772199, 80772199, 80772199, 80772198, 80772199, 80772199, 80772199, 80772199, 158467783, 97998932, 207533203, 207533203, 207533203, 170456466, 97998932, 97998932, 97998932, 97998932, 70336738, 133179726, 129410489, 154348225, 169722927],[4941952, 4941952, 4941952, 4941952, 4941952, 4941953, 4941952, 4941952, 4941952, 4941952, 2428954, 4043876, 1799473, 1799473, 1799473, 2229391, 4043876, 4043876, 4043876, 4043876, 5706075, 2922919, 3005657, 2497528, 2241602]⟩,
⟨66736,117235978969,19722182203,135946601,2862185,100334165,3945200,[80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 80772199, 158467783, 97998933, 207533203, 207533203, 207533203, 207533203, 97998932, 97998933, 97998933, 97998933, 70336738, 133179727, 129410489, 154348225, 169722927],[4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 4941952, 2428954, 4043875, 1799473, 1799473, 1799473, 1799473, 4043876, 4043875, 4043875, 4043875, 5706075, 2922919, 3005657, 2497528, 2241602]⟩,
⟨53888,113974958739,12086937594,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 191586108, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 80908897, 133179726, 129410489, 156398788, 169722927],[3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 1974296, 3565376, 1799473, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 4933826, 2922919, 3005657, 2463394, 2241602]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 170456466, 110485302, 207533203, 207533203, 207533203, 202924354, 110485302, 110485302, 110485302, 110485302, 81159827, 133179726, 129410489, 156447458, 169722927],[3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 2229391, 3565376, 1799473, 1799473, 1799473, 1837411, 3565376, 3565376, 3565376, 3565376, 4918908, 2922919, 3005657, 2462584, 2241602]⟩,
⟨53272,113974958739,13144901788,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 184397763, 114034434, 220786988, 220786988, 170456466, 220786988, 114034434, 114034434, 114034434, 114034434, 78614206, 133179726, 131723650, 155953712, 171051708],[3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 2061080, 3442025, 1690375, 1690375, 2229391, 1690375, 3442025, 3442025, 3442025, 3442025, 5087596, 2922919, 2954881, 2470803, 2222205]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 200206639, 113445200, 213093011, 213093011, 213093011, 213093011, 113445200, 113445200, 113445200, 113445200, 83660776, 134178333, 130380833, 156932539, 170637206],[2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 1870221, 3462504, 1753708, 1753708, 1753708, 1753708, 3462504, 3462504, 3462504, 3462504, 4770227, 2900999, 2984357, 2454509, 2227209]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 170456466, 121889339, 230788266, 230788266, 230788266, 230788266, 121889339, 121889339, 121889339, 121889339, 82668879, 134072584, 133469156, 156740152, 171702605],[2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2229391, 3214481, 1608049, 1608049, 1608049, 1608049, 3214481, 3214481, 3214481, 3214481, 4829195, 2903321, 2916566, 2457712, 2214347]⟩,
⟨46746,113980531520,7958377465,0,0,0,0,[127806085, 127806085, 127806085, 127806085, 127806085, 127806085, 127806085, 127806085, 127806085, 127806085, 170456466, 110485302, 207533203, 202924354, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 82010256, 133179726, 129410489, 156612406, 169722927],[3048888, 3048888, 3048888, 3048888, 3048888, 3048888, 3048888, 3048888, 3048888, 3048888, 2229391, 3565376, 1799473, 1837411, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 4868350, 2922919, 3005657, 2459838, 2241602]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 133059792, 196195050, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 82380181, 133179726, 129410489, 156684156, 169722927],[2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 1918653, 3565376, 1799473, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 4846358, 2922919, 3005657, 2458644, 2241602]⟩,
⟨48940,119902788947,9261875875,0,0,0,0,[153565004, 153565004, 153565004, 153565004, 153565004, 153565004, 153565004, 153565004, 153565004, 153565004, 210990253, 121401746, 228038414, 228038414, 228038414, 228038414, 121401746, 121401746, 121401746, 121401746, 87103162, 136862701, 132989229, 157600220, 172414441],[2510565, 2510565, 2510565, 2510565, 2510565, 2510565, 2510565, 2510565, 2510565, 2510565, 1771016, 3228127, 1630684, 1630684, 1630684, 1630684, 3228127, 3228127, 3228127, 3228127, 4566794, 2842076, 2927101, 2443395, 2205753]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618593, 143618593, 143618593, 143618592, 143618592, 143618592, 143618592, 143618592, 143618593, 143618592, 170456466, 116106534, 218092003, 218092003, 218092003, 202924354, 116106534, 116106534, 116106534, 116106534, 84812197, 135076210, 131253298, 157155867, 171459263],[2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2229391, 3376325, 1712558, 1712558, 1712558, 1837411, 3376325, 3376325, 3376325, 3376325, 4701776, 2881290, 2965206, 2450792, 2217285]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 219614242, 135812850, 250671240, 250671240, 250671240, 202924354, 135812850, 135812850, 135812850, 135812850, 89856145, 139746406, 137713624, 158134185, 172856377],[2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 1700028, 2865121, 1444382, 1444382, 1444382, 1837411, 2865121, 2865121, 2865121, 2865121, 4427805, 2778776, 2823397, 2434507, 2200417]⟩,
⟨57995,114511539438,19353456226,0,0,0,0,[130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 130836345, 194590757, 110485303, 207533203, 207533203, 207533203, 207533203, 110485303, 110485303, 110485303, 110485303, 81868052, 133179726, 129410489, 156584825, 169722927],[2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 2974358, 1938021, 3565376, 1799473, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 4876804, 2922919, 3005657, 2460298, 2241602]⟩]
private theorem success : checkAll pk2_21_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_16_0_0 lg mn ≤ 117949565408752431 := by decide +kernel
theorem cert : Cert pk2_21_16_0_0 ![5000000000000,1490000000000,0,0] 117949565408752431 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_16_0_0 117949565408752431 ≤ 120396416495024686 := by decide +kernel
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
  | none => ![1812443558268,113323322965,19792451247,473027335]
  | some i => match i.val with
    | 1 => ![440467756697,116797201301,19822458210,406356398]
    | 3 => ![440467756697,116797201301,19822458210,406356398]
    | 4 => ![440467756697,116797201301,19822458210,406356398]
    | 5 => ![1873480759408,113839481988,19792451247,455933335]
    | 7 => ![1889593449608,113975738742,19792451247,451420667]
    | 9 => ![1726133981117,113323322965,21715739898,497199139]
    | 10 => ![2050184365468,116180657944,20516102547,423309927]
    | 12 => ![1986492781117,115257582050,23134667770,428910459]
    | 13 => ![2457669897528,114065143085,19792451247,448460587]
    | 15 => ![1967954689488,114988914675,19792451247,448460587]
    | 16 => ![2273868781117,119955866528,22754127208,371124303]
    | 17 => ![2124119333148,117252190462,21255952947,398683908]
    | 18 => ![2448001581117,123403284524,26833177370,342118671]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116796421298,19821382498,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998932, 207533203, 207533203, 207533203, 207533203, 97998932, 97998932, 97998932, 97998932, 70336738, 133179726, 129410489, 154348225, 169722927],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 2428954, 4043876, 1799473, 1799473, 1799473, 1799473, 4043876, 4043876, 4043876, 4043876, 5706075, 2922919, 3005657, 2497528, 2241602]⟩,
⟨66736,116796421298,19821382498,135946601,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998932, 207533203, 207533203, 207533203, 202924354, 97998932, 97998932, 97998932, 97998932, 70336738, 133179726, 129410489, 154348225, 169722927],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 2428954, 4043876, 1799473, 1799473, 1799473, 1837411, 4043876, 4043876, 4043876, 4043876, 5706075, 2922919, 3005657, 2497528, 2241602]⟩,
⟨66736,116796421298,19821382498,135946601,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998932, 207533203, 207533203, 202924354, 170456466, 97998933, 97998933, 97998933, 97998933, 70336738, 133179726, 129410489, 154348225, 169722927],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 2428954, 4043876, 1799473, 1799473, 1837411, 2229391, 4043875, 4043875, 4043875, 4043875, 5706075, 2922919, 3005657, 2497528, 2241602]⟩,
⟨53888,113838701985,12117164022,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 191586108, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 80908897, 133179726, 129410489, 156398788, 169722927],[3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 1974296, 3565376, 1799473, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 4933826, 2922919, 3005657, 2463394, 2241602]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761529, 127761529, 127761529, 127761529, 192372173, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 81159827, 133179726, 129410489, 156447458, 169722927],[3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 1964806, 3565376, 1799473, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 4918908, 2922919, 3005657, 2462584, 2241602]⟩,
⟨53272,113322542962,13282439455,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 184397763, 114034434, 220530643, 220530643, 220530643, 220530643, 114034434, 114034434, 114034434, 114034434, 78614206, 133179727, 131678910, 155953712, 171051708],[3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 2061080, 3442025, 1692485, 1692485, 1692485, 1692485, 3442025, 3442025, 3442025, 3442025, 5087596, 2922919, 2955863, 2470803, 2222205]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619601, 138619600, 138619600, 138619600, 170456466, 113088365, 212422739, 212422739, 212422739, 212422739, 113088365, 113088365, 113088365, 113088365, 83660776, 134057944, 130263851, 156932539, 170526984],[2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2229391, 3474906, 1759225, 1759225, 1759225, 1759225, 3474906, 3474906, 3474906, 3474906, 4770227, 2903642, 2986925, 2454509, 2228540]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 197099425, 121889339, 230117994, 230117994, 230117994, 230117994, 121889339, 121889339, 121889339, 121889339, 82668879, 134527019, 133352174, 156740152, 171702605],[2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 1907734, 3214481, 1613566, 1613566, 1613566, 1613566, 3214481, 3214481, 3214481, 3214481, 4829195, 2893345, 2919134, 2457712, 2214347]⟩,
⟨46746,114064363082,7940304199,0,0,0,0,[128476358, 128476358, 128476358, 128476358, 128476358, 128476358, 128476358, 128476358, 128476358, 128476358, 207533203, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 90006714, 133179726, 129410489, 158163390, 169722927],[3030129, 3030129, 3030129, 3030129, 3030129, 3030129, 3030129, 3030129, 3030129, 3030129, 1799473, 3565376, 1799473, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 4420204, 2922919, 3005657, 2434021, 2241602]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 170456466, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 82380181, 133179726, 129410489, 156684156, 169722927],[2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2229391, 3565376, 1799473, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 4846358, 2922919, 3005657, 2458644, 2241602]⟩,
⟨48940,119955086525,9250997402,0,0,0,0,[153743612, 153743612, 153743612, 153743612, 153743612, 153743612, 153743612, 153743612, 153743612, 153743612, 211119124, 121139996, 227546750, 227546750, 227546750, 227546750, 121139996, 121139996, 121139996, 121139996, 87144301, 136774393, 132903419, 157608199, 172421045],[2507592, 2507592, 2507592, 2507592, 2507592, 2507592, 2507592, 2507592, 2507592, 2507592, 1769956, 3235453, 1634732, 1634732, 1634732, 1634732, 3235453, 3235453, 3235453, 3235453, 4564717, 2844014, 2928984, 2443263, 2205673]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 203813581, 115749699, 217421731, 217421731, 217421731, 217421731, 115749699, 115749699, 115749699, 115749699, 84812197, 134955821, 131136317, 157155867, 171349040],[2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 1830091, 3386312, 1718076, 1718076, 1718076, 1718076, 3386312, 3386312, 3386312, 3386312, 4701776, 2883933, 2967774, 2450792, 2218615]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 219614242, 135812850, 255107921, 255107921, 255107921, 255107921, 135812850, 135812850, 135812850, 135812850, 89856145, 140200840, 137713624, 158134185, 172856377],[2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 1700028, 2865121, 1421658, 1421658, 1421658, 1421658, 2865121, 2865121, 2865121, 2865121, 4427805, 2768801, 2823397, 2434507, 2200417]⟩,
⟨51867,113322542962,15135133252,0,0,0,0,[122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 170456466, 110485302, 202924354, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 79958338, 133179726, 129410489, 156214419, 169722927],[3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 2229391, 3565376, 1837411, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 4994657, 2922919, 3005657, 2466463, 2241602]⟩]
private theorem success : checkAll pk2_21_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_17_0_0 lg mn ≤ 117038759337691341 := by decide +kernel
theorem cert : Cert pk2_21_17_0_0 ![5000000000000,1490000000000,0,0] 117038759337691341 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_17_0_0 117038759337691341 ≤ 119413779693122232 := by decide +kernel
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
  | none => ![1812443574245,113323322965,19792451272,473027335]
  | some i => match i.val with
    | 1 => ![440467767739,116797201301,19822458210,406356398]
    | 3 => ![440467767739,116797201301,19822458210,406356398]
    | 4 => ![440467767739,116797201301,19822458210,406356398]
    | 5 => ![1873480775385,113839481988,19792451272,455933335]
    | 7 => ![1889593465585,113975738742,19792451272,451420667]
    | 9 => ![1726133992159,113323322965,20988354172,497199729]
    | 10 => ![2050184381445,116180657944,20516102572,423309927]
    | 12 => ![1986492792159,115257582050,23134651635,428910459]
    | 13 => ![2457669913505,114065143085,19792451272,448460587]
    | 15 => ![1967954705465,114988914675,19792451272,448460587]
    | 16 => ![2262521992159,119731232969,22866485375,373014263]
    | 17 => ![2124119349125,117252190462,21255952972,398683909]
    | 18 => ![2448001592159,123403284524,26833161235,342118671]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116796421298,19821382498,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998932, 207533203, 207533203, 207533203, 202924354, 97998932, 97998932, 97998932, 97998932, 70336738, 133179726, 129410489, 148042798, 162860960],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 2428954, 4043876, 1799473, 1799473, 1799473, 1837411, 4043876, 4043876, 4043876, 4043876, 5706075, 2922919, 3005657, 2602487, 2355825]⟩,
⟨66736,116796421298,19821382498,135946601,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998933, 207533203, 207533203, 207533203, 207533203, 97998933, 97998933, 97998933, 97998933, 70336738, 133179726, 129410489, 148042798, 162860960],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 2428954, 4043875, 1799473, 1799473, 1799473, 1799473, 4043875, 4043875, 4043875, 4043875, 5706075, 2922919, 3005657, 2602487, 2355825]⟩,
⟨66736,116796421298,19821382498,135946601,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998932, 207533203, 207533203, 207533203, 207533203, 97998933, 97998933, 97998933, 97998933, 70336738, 133179726, 129410489, 148042798, 162860960],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 2428954, 4043876, 1799473, 1799473, 1799473, 1799473, 4043875, 4043875, 4043875, 4043875, 5706075, 2922919, 3005657, 2602487, 2355825]⟩,
⟨53888,113838701985,12117164022,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672093, 126672092, 126672092, 126672092, 126672092, 191586108, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 80908897, 133179726, 129410489, 150093361, 162860960],[3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 1974296, 3565376, 1799473, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 4933826, 2922919, 3005657, 2568354, 2355825]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 191586108, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 81159827, 133179726, 129410489, 150142031, 162860960],[3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 1974296, 3565376, 1799473, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 4918908, 2922919, 3005657, 2567544, 2355825]⟩,
⟨53272,113322542962,13282439455,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 184397763, 114034434, 215613633, 215613633, 215613633, 215613633, 114034434, 114034434, 114034434, 114034434, 78614206, 133179726, 130820753, 149648285, 164189741],[3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 2061080, 3442025, 1732959, 1732959, 1732959, 1732959, 3442025, 3442025, 3442025, 3442025, 5087596, 2922919, 2974700, 2575763, 2333707]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 170456466, 113088365, 202924354, 212422739, 212422739, 212422739, 113088365, 113088365, 113088365, 113088365, 83660776, 134057944, 130263851, 150627112, 163665017],[2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2229391, 3474906, 1837411, 1759225, 1759225, 1759225, 3474906, 3474906, 3474906, 3474906, 4770227, 2903642, 2986925, 2559469, 2342441]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 197099425, 121889339, 230117994, 230117994, 202924354, 230117994, 121889339, 121889339, 121889339, 121889339, 82668879, 134527019, 133352174, 150434725, 164840638],[2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 1907734, 3214481, 1613566, 1613566, 1837411, 1613566, 3214481, 3214481, 3214481, 3214481, 4829195, 2893345, 2919134, 2562672, 2322872]⟩,
⟨46746,114064363082,7940304199,0,0,0,0,[128476358, 128476358, 128476358, 128476358, 128476358, 128476358, 128476358, 128476358, 128476358, 128476358, 170456466, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 90006714, 133179726, 129410489, 151857963, 162860960],[3030129, 3030129, 3030129, 3030129, 3030129, 3030129, 3030129, 3030129, 3030129, 3030129, 2229391, 3565376, 1799473, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 4420204, 2922919, 3005657, 2538980, 2355825]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 133059793, 133059792, 133059792, 191586108, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 82380181, 133179726, 129410489, 150378729, 162860960],[2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 1974296, 3565376, 1799473, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 4846358, 2922919, 3005657, 2563604, 2355825]⟩,
⟨48940,119730452966,9297723657,0,0,0,0,[152976438, 152976438, 152976438, 152976438, 152976438, 152976438, 152976438, 152976438, 152976438, 152976438, 170456466, 121544164, 228305930, 228305930, 228305930, 228305930, 121544164, 121544164, 121544164, 121544164, 86967597, 136910750, 133035918, 151268499, 165530711],[2520362, 2520362, 2520362, 2520362, 2520362, 2520362, 2520362, 2520362, 2520362, 2520362, 2229391, 3224141, 1628482, 1628482, 1628482, 1628482, 3224141, 3224141, 3224141, 3224141, 4573638, 2841021, 2926076, 2548793, 2311385]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 170456466, 115749699, 217421731, 217421731, 217421731, 217421731, 115749699, 115749699, 115749699, 115749699, 84812197, 134955821, 131136317, 150850440, 164487073],[2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2229391, 3386312, 1718076, 1718076, 1718076, 1718076, 3386312, 3386312, 3386312, 3386312, 4701776, 2883933, 2967774, 2555752, 2328757]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 219614242, 135812850, 255107921, 202924354, 202924354, 255107921, 135812850, 135812850, 135812850, 135812850, 89856145, 140200840, 137713624, 151828758, 165994410],[2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 1700028, 2865121, 1421658, 1837411, 1837411, 1421658, 2865121, 2865121, 2865121, 2865121, 4427805, 2768801, 2823397, 2539467, 2303666]⟩,
⟨51867,113322542962,15135133252,0,0,0,0,[122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 188608388, 110485302, 202924354, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 79958338, 133179726, 129410489, 149908992, 162860960],[3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 2010246, 3565376, 1837411, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 4994657, 2922919, 3005657, 2571423, 2355825]⟩]
private theorem success : checkAll pk2_21_17_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_17_16_0 lg mn ≤ 115081038331597021 := by decide +kernel
theorem cert : Cert pk2_21_17_16_0 ![5000000000000,1490000000000,0,0] 115081038331597021 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_17_16_0 115081038331597021 ≤ 117456058687027912 := by decide +kernel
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
  | none => ![1812443361542,113323322965,19792450722,473027335]
  | some i => match i.val with
    | 1 => ![440467522996,116797201301,19822458210,406356398]
    | 3 => ![440467522996,116797201301,19822458210,406356398]
    | 4 => ![440467522996,116797201301,19822458210,406356398]
    | 5 => ![1873480893742,113839481988,19792450722,455933335]
    | 7 => ![1889593583942,113975738742,19792450722,451420667]
    | 9 => ![1726134147416,113323322965,21715753580,497199139]
    | 10 => ![2050184499802,116180657944,20516102022,423309927]
    | 12 => ![1986492947416,115257582050,23134681452,428910459]
    | 13 => ![2457669700802,114065143085,19792450722,448460587]
    | 15 => ![1967954823822,114988914675,19792450722,448460587]
    | 16 => ![2273868547416,119955866528,22754137724,371124303]
    | 17 => ![2124119467482,117252190462,21255953322,398683700]
    | 18 => ![2448001424562,123403284524,26833191052,342118671]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,116796421298,19821382498,135946600,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998932, 207533203, 207533203, 207533203, 207533203, 97998932, 97998932, 97998932, 97998932, 70336738, 137165290, 133283254, 159592557, 175429710],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 2428954, 4043876, 1799473, 1799473, 1799473, 1799473, 4043876, 4043876, 4043876, 4043876, 5706075, 2835434, 2920647, 2410231, 2169350]⟩,
⟨66736,116796421298,19821382498,135946601,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998933, 207533203, 207533203, 207533203, 202924354, 97998933, 97998933, 97998933, 97998933, 70336739, 137165290, 133283254, 159592557, 175429710],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 2428954, 4043875, 1799473, 1799473, 1799473, 1837411, 4043875, 4043875, 4043875, 4043875, 5706075, 2835434, 2920647, 2410231, 2169350]⟩,
⟨66736,116796421298,19821382498,135946601,2862185,100334165,3945200,[80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 80772198, 158467783, 97998933, 207533203, 207533203, 207533203, 202924354, 97998932, 97998933, 97998933, 97998933, 70336738, 137165290, 133283254, 159592557, 175429710],[4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 4941953, 2428954, 4043875, 1799473, 1799473, 1799473, 1837411, 4043876, 4043875, 4043875, 4043875, 5706075, 2835434, 2920647, 2410231, 2169350]⟩,
⟨53888,113838701985,12117164022,0,0,0,0,[126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672092, 126672093, 191586108, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 80908897, 137165290, 133283254, 161643121, 175429710],[3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 3080626, 1974296, 3565376, 1799473, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 4933826, 2835434, 2920647, 2376098, 2169350]⟩,
⟨49888,113974958739,10005001930,0,0,0,0,[127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 127761528, 192372173, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 81159827, 137165290, 133283254, 161691791, 175429710],[3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 3050135, 1964806, 3565376, 1799473, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 4918908, 2835434, 2920647, 2375287, 2169350]⟩,
⟨53272,113322542962,13282439455,0,0,0,0,[116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 116709502, 184397763, 114034434, 220530643, 220530643, 220530643, 220530643, 114034434, 114034434, 114034434, 114034434, 78614206, 137165291, 135551675, 161198045, 176758492],[3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 3359449, 2061080, 3442025, 1692485, 1692485, 1692485, 1692485, 3442025, 3442025, 3442025, 3442025, 5087596, 2835434, 2870854, 2383506, 2153308]⟩,
⟨58946,116179877941,15178617587,0,0,0,0,[138619600, 138619600, 138619600, 138619600, 138619600, 138619600, 138619601, 138619601, 138619601, 138619601, 170456466, 113088365, 212422739, 212422739, 212422739, 212422739, 113088365, 113088365, 113088365, 113088365, 83660776, 138043508, 134136616, 162176872, 176233767],[2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2803511, 2229391, 3474906, 1759225, 1759225, 1759225, 1759225, 3474906, 3474906, 3474906, 3474906, 4770227, 2816156, 2901915, 2367213, 2159643]⟩,
⟨51784,115256802047,10169167916,0,0,0,0,[134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 134313199, 197099425, 121889339, 230117994, 230117994, 202924354, 230117994, 121889339, 121889339, 121889339, 121889339, 82668879, 138770710, 137224939, 161984485, 177409389],[2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 2898039, 1907734, 3214481, 1613566, 1613566, 1837411, 1613566, 3214481, 3214481, 3214481, 3214481, 4829195, 2800194, 2834124, 2370415, 2145450]⟩,
⟨46746,114064363082,7940304199,0,0,0,0,[128476358, 128476358, 128476358, 128476358, 128476358, 128476358, 128476358, 128476358, 128476358, 128476358, 207533203, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 90006714, 137165290, 133283254, 163407722, 175429710],[3030129, 3030129, 3030129, 3030129, 3030129, 3030129, 3030129, 3030129, 3030129, 3030129, 1799473, 3565376, 1799473, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 4420204, 2835434, 2920647, 2346724, 2169350]⟩,
⟨49416,114988134672,9624916087,0,0,0,0,[133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059792, 133059793, 133059793, 133059793, 196195050, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 82380181, 137165290, 133283254, 161928489, 175429710],[2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 2925552, 1918653, 3565376, 1799473, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 4846358, 2835434, 2920647, 2371347, 2169350]⟩,
⟨48940,119955086525,9250997402,0,0,0,0,[153743612, 153743612, 153743612, 153743612, 153743612, 153743612, 153743612, 153743612, 153743612, 153743612, 211119124, 121139996, 227546750, 227546750, 227546750, 227546750, 121139996, 121139996, 121139996, 121139996, 87144301, 140759957, 136776184, 162852532, 178127828],[2507592, 2507592, 2507592, 2507592, 2507592, 2507592, 2507592, 2507592, 2507592, 2507592, 1769956, 3235453, 1634732, 1634732, 1634732, 1634732, 3235453, 3235453, 3235453, 3235453, 4564717, 2756528, 2843975, 2355966, 2136776]⟩,
⟨54848,117251410459,11894991701,0,0,0,0,[143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 143618592, 203813581, 115749699, 217421731, 217421731, 217421731, 217421731, 115749699, 115749699, 115749699, 115749699, 84812197, 138941385, 135009082, 162400200, 177055824],[2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 2693779, 1830091, 3386312, 1718076, 1718076, 1718076, 1718076, 3386312, 3386312, 3386312, 3386312, 4701776, 2796447, 2882764, 2363495, 2149718]⟩,
⟨50132,123402504521,7923493690,0,0,0,0,[165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 165517305, 219614242, 135812850, 250671240, 255107921, 250671240, 202924354, 135812850, 135812850, 135812850, 135812850, 89856145, 145531577, 141586389, 163378518, 178563160],[2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 2311608, 1700028, 2865121, 1444382, 1421658, 1444382, 1837411, 2865121, 2865121, 2865121, 2865121, 4427805, 2651788, 2738388, 2347210, 2131520]⟩,
⟨51867,113322542962,15135133252,0,0,0,0,[122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 122545161, 170456466, 110485303, 202924354, 207533203, 207533203, 207533203, 110485303, 110485303, 110485303, 110485303, 79958338, 137165290, 133283254, 161458751, 175429710],[3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 3196126, 2229391, 3565376, 1837411, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 4994657, 2835434, 2920647, 2379167, 2169350]⟩]
private theorem success : checkAll pk2_21_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_1_0_0 lg mn ≤ 119114223219766310 := by decide +kernel
theorem cert : Cert pk2_21_1_0_0 ![5000000000000,1490000000000,0,0] 119114223219766310 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_1_0_0 119114223219766310 ≤ 121489243575197201 := by decide +kernel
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
  | none => ![1496253653572,117139475511,18858678634,476503411]
  | some i => match i.val with
    | 1 => ![440467429085,121053098501,18861978427,406356277]
    | 3 => ![415725206354,121053098501,18861978427,430886211]
    | 4 => ![415725206354,121053098501,18861978427,430886211]
    | 5 => ![1429347420752,106261007803,18831971465,499045439]
    | 7 => ![1448792229852,106261007803,18831971465,492494071]
    | 9 => ![1329850979412,106261007803,18831971465,539582195]
    | 10 => ![1564293104772,106261007803,18831971465,458103017]
    | 12 => ![1401431738941,106261007803,21477887555,509633063]
    | 13 => ![1850476597532,106261007803,18831971465,458103017]
    | 15 => ![1485476988452,106261007803,18831971465,480134295]
    | 16 => ![1651501261032,108090162142,19881815165,428846610]
    | 17 => ![1604608267332,107003070172,19317300065,441238575]
    | 18 => ![1736394938941,109888119938,22754906867,406410167]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2862185,100334165,3945200,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 155837848, 96372540, 200339273, 200339273, 200339273, 200339273, 96372540, 96372540, 96372540, 96372540, 70722064, 133179726, 129410489, 154422962, 169722927],[5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5762733, 5305243, 5305243, 2472732, 4112599, 1868620, 1868620, 1868620, 1868620, 4112599, 4112599, 4112599, 4112599, 5675414, 2922919, 3005657, 2496284, 2241602]⟩,
⟨66736,121052318498,18860902715,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 154630777, 95626068, 200339273, 200339273, 200339273, 200339273, 95626068, 95626068, 95626068, 95626068, 70336738, 133179726, 129410489, 154348225, 169722927],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 2492824, 4144141, 1868620, 1868620, 1868620, 1868620, 4144141, 4144141, 4144141, 4144141, 5706075, 2922919, 3005657, 2497528, 2241602]⟩,
⟨66736,121052318498,18860902715,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 154630777, 95626068, 200339273, 200339273, 200339273, 200339273, 95626068, 95626068, 95626068, 95626068, 70336738, 133179726, 129410489, 154348225, 169722927],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 2492824, 4144141, 1868620, 1868620, 1868620, 1868620, 4144141, 4144141, 4144141, 4144141, 5706075, 2922919, 3005657, 2497528, 2241602]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 170456466, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 78533092, 133179726, 129410489, 155937980, 169722927],[3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3675792, 3371924, 3371924, 2229391, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 5093205, 2922919, 3005657, 2471065, 2241602]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 108768140, 117845422, 117845422, 181255279, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 78835914, 133179726, 129410489, 155996715, 169722927],[3327658, 3327658, 3327658, 3327658, 3327658, 3327658, 3327658, 3625056, 3327658, 3327658, 2099019, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 5072266, 2922919, 3005657, 2470087, 2241602]⟩,
⟨53272,106260227800,14771266645,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 175452703, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 76983593, 133179726, 129410489, 155637441, 169722927],[3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3966139, 3645821, 3645821, 2169072, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 5200344, 2922919, 3005657, 2476068, 2241602]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 110767627, 127240336, 127240336, 186890028, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 80634660, 133179726, 129410489, 156345597, 169722927],[3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3555563, 3064722, 3064722, 2030991, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 4950129, 2922919, 3005657, 2464280, 2241602]⟩,
⟨51784,106260227800,12176495281,0,0,0,0,[113993085, 113993085, 113993085, 113993085, 113993085, 113993085, 113993085, 105212537, 113993085, 113993085, 178944779, 110662224, 218219330, 218219330, 218219330, 218219330, 110662224, 110662224, 110662224, 110662224, 78098347, 133179726, 132531065, 155853657, 170968898],[3443462, 3443462, 3443462, 3443462, 3443462, 3443462, 3443462, 3748632, 3443462, 3443462, 2126913, 3559227, 1711510, 1711510, 1711510, 1711510, 3559227, 3559227, 3559227, 3559227, 5123265, 2922919, 2937158, 2472468, 2223205]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 110767627, 127240336, 127240336, 200339273, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 85091513, 133179726, 129410489, 157210043, 169722927],[3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3555563, 3064722, 3064722, 1868620, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 4685171, 2922919, 3005657, 2449890, 2241602]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 110767627, 120829392, 120829392, 183044962, 106655440, 200339273, 200339273, 170456466, 200339273, 106655440, 106655440, 106655440, 106655440, 79407223, 133179726, 129410489, 156107525, 169722927],[3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3555563, 3244146, 3244146, 2077412, 3698483, 1868620, 1868620, 2229391, 1868620, 3698483, 3698483, 3698483, 3698483, 5032764, 2922919, 3005657, 2468243, 2241602]⟩,
⟨48940,108089382139,11719194637,0,0,0,0,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 191144490, 110431857, 207432812, 207432812, 207432812, 207432812, 110431857, 110431857, 110431857, 110431857, 81992786, 134453809, 130648512, 156609018, 170889420],[2897585, 2897585, 2897585, 2897585, 2897585, 2897585, 2897585, 3155786, 2897585, 2897585, 1979628, 3567233, 1800299, 1800299, 1800299, 1800299, 3567233, 3567233, 3567233, 3567233, 4869389, 2894952, 2978481, 2459895, 2224164]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519584, 117621765, 130519585, 130519585, 170456466, 108401227, 203618521, 203618521, 203618521, 202924354, 108401227, 108401227, 108401227, 108401227, 81262503, 133696604, 129982811, 156467373, 170262181],[2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 3333918, 2981311, 2981311, 2229391, 3637808, 1831697, 1831697, 1831697, 1837411, 3637808, 3637808, 3637808, 3637808, 4912804, 2911574, 2993094, 2462253, 2232625]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 195286040, 120767914, 226847837, 226847837, 226847837, 226847837, 120767914, 120767914, 120767914, 120767914, 83314867, 135706161, 134036984, 156865447, 171806306],[2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2984816, 2746010, 2746010, 1929627, 3245866, 1640485, 1640485, 1640485, 1640485, 3245866, 3245866, 3245866, 3245866, 4790792, 2867462, 2904102, 2455626, 2213095]⟩,
⟨57995,117138695508,18857591365,0,0,0,0,[121705977, 121705977, 121705977, 121705977, 121705977, 121705977, 121705977, 112331328, 121705977, 121705977, 183570708, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 79575054, 133179726, 129410489, 156140077, 169722927],[3219613, 3219613, 3219613, 3219613, 3219613, 3219613, 3219613, 3501217, 3219613, 3219613, 2071065, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 5021159, 2922919, 3005657, 2467701, 2241602]⟩]
private theorem success : checkAll pk2_21_20_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_20_0_0 lg mn ≤ 112828878205934737 := by decide +kernel
theorem cert : Cert pk2_21_20_0_0 ![5000000000000,1490000000000,0,0] 112828878205934737 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_20_0_0 112828878205934737 ≤ 115275729292206992 := by decide +kernel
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
  | none => ![1496253669549,117139475511,18858678634,476503411]
  | some i => match i.val with
    | 1 => ![440467445062,121053098501,18861978427,406356277]
    | 3 => ![415725217396,121053098501,18861978427,430886211]
    | 4 => ![415725217396,121053098501,18861978427,430886211]
    | 5 => ![1429347436729,106261007803,18831971490,499045439]
    | 7 => ![1448792245829,106261007803,18831971490,492494071]
    | 9 => ![1329850995389,106261007803,18831971490,539582195]
    | 10 => ![1564293120749,106261007803,18831971490,458103017]
    | 12 => ![1401431749983,106261007803,19953345390,509633063]
    | 13 => ![1564293120749,106261007803,18831971490,458103017]
    | 15 => ![1485477004429,106261007803,18831971490,480134295]
    | 16 => ![1651501277009,108090162142,19881815190,428846610]
    | 17 => ![1604608283309,107003070172,19317300090,441238575]
    | 18 => ![1736394949983,109888119938,22754890733,406410844]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121052318498,18860902715,135946600,2862185,100334165,3945200,[75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 75466498, 69653538, 75466498, 75466498, 155837848, 96372540, 200339273, 200339273, 200339273, 200339273, 96372540, 96372540, 96372540, 96372540, 70722064, 133179726, 129410489, 148117535, 162860960],[5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5305243, 5762733, 5305243, 5305243, 2472732, 4112599, 1868620, 1868620, 1868620, 1868620, 4112599, 4112599, 4112599, 4112599, 5675414, 2922919, 3005657, 2601243, 2355825]⟩,
⟨66736,121052318498,18860902715,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 154630777, 95626068, 200339273, 200339273, 200339273, 200339273, 95626068, 95626068, 95626068, 95626068, 70336738, 133179726, 129410489, 148042798, 162860960],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 2492824, 4144141, 1868620, 1868620, 1868620, 1868620, 4144141, 4144141, 4144141, 4144141, 5706075, 2922919, 3005657, 2602487, 2355825]⟩,
⟨66736,121052318498,18860902715,128310011,3034785,94698049,4183354,[73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 73453926, 67795989, 73453926, 73453926, 154630777, 95626068, 200339273, 200339273, 200339273, 200339273, 95626068, 95626068, 95626068, 95626068, 70336738, 133179726, 129410489, 148042798, 162860960],[5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5458036, 5931267, 5458036, 5458036, 2492824, 4144141, 1868620, 1868620, 1868620, 1868620, 4144141, 4144141, 4144141, 4144141, 5706075, 2922919, 3005657, 2602487, 2355825]⟩,
⟨53888,106260227800,13798329907,0,0,0,0,[116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 116263772, 107308320, 116263772, 116263772, 180306660, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 78533092, 133179726, 129410489, 149632553, 162860960],[3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3371924, 3675792, 3371924, 3371924, 2110471, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 5093205, 2922919, 3005657, 2576024, 2355825]⟩,
⟨49888,106260227800,11676384022,0,0,0,0,[117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 117845422, 108768140, 117845422, 117845422, 181255279, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 78835914, 133179726, 129410489, 149691288, 162860960],[3327658, 3327658, 3327658, 3327658, 3327658, 3327658, 3327658, 3625056, 3327658, 3327658, 2099019, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 5072266, 2922919, 3005657, 2575047, 2355825]⟩,
⟨53272,106260227800,14771266645,0,0,0,0,[108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 108170686, 99838620, 108170686, 108170686, 175452703, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 76983593, 133179726, 129410489, 149332014, 162860960],[3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3645821, 3966139, 3645821, 3645821, 2169072, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 5200344, 2922919, 3005657, 2581027, 2355825]⟩,
⟨58946,106260227800,17373921911,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 110767627, 127240336, 127240336, 186890028, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 80634660, 133179726, 129410489, 150040170, 162860960],[3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3555563, 3064722, 3064722, 2030991, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 4950129, 2922919, 3005657, 2569239, 2355825]⟩,
⟨51784,106260227800,12176495281,0,0,0,0,[113993085, 113993085, 113993085, 113993085, 113993085, 113993085, 113993085, 105212537, 113993085, 113993085, 178944779, 110662224, 207916124, 207916124, 207916124, 207916124, 110662224, 110662224, 110662224, 110662224, 78098347, 133179726, 130732864, 149548230, 164106931],[3443462, 3443462, 3443462, 3443462, 3443462, 3443462, 3443462, 3748632, 3443462, 3443462, 2126913, 3559227, 1796321, 1796321, 1796321, 1796321, 3559227, 3559227, 3559227, 3559227, 5123265, 2922919, 2976630, 2577428, 2335085]⟩,
⟨46746,106260227800,9622799577,0,0,0,0,[127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 127240336, 110767627, 127240336, 127240336, 186890028, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 80634660, 133179726, 129410489, 150040170, 162860960],[3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3064722, 3555563, 3064722, 3064722, 2030991, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 4950129, 2922919, 3005657, 2569239, 2355825]⟩,
⟨49416,106260227800,11504899375,0,0,0,0,[120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 120829392, 110767627, 120829392, 120829392, 183044962, 106655440, 200339273, 200339273, 200339273, 200339273, 106655440, 106655440, 106655440, 106655440, 79407223, 133179726, 129410489, 149802098, 162860960],[3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3244146, 3555563, 3244146, 3244146, 2077412, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 5032764, 2922919, 3005657, 2573202, 2355825]⟩,
⟨48940,108089382139,11719194637,0,0,0,0,[134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 134333876, 123986537, 134333876, 134333876, 191144490, 110431857, 207432812, 207432812, 207432812, 207432812, 110431857, 110431857, 110431857, 110431857, 81992786, 134453809, 130648512, 150303591, 164027453],[2897585, 2897585, 2897585, 2897585, 2897585, 2897585, 2897585, 3155786, 2897585, 2897585, 1979628, 3567233, 1800299, 1800299, 1800299, 1800299, 3567233, 3567233, 3567233, 3567233, 4869389, 2894952, 2978481, 2564854, 2336408]⟩,
⟨54848,107002290169,14178272569,0,0,0,0,[130519585, 130519585, 130519585, 130519585, 130519585, 130519585, 130519584, 117621765, 130519585, 130519585, 188856808, 108401227, 203618521, 202924354, 203618521, 203618521, 108401227, 108401227, 108401227, 108401227, 81262503, 133696604, 129982811, 150161946, 163400214],[2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 2981311, 3333918, 2981311, 2981311, 2007246, 3637808, 1831697, 1837411, 1831697, 1831697, 3637808, 3637808, 3637808, 3637808, 4912804, 2911574, 2993094, 2567212, 2346849]⟩,
⟨50132,109887339935,10871264753,0,0,0,0,[141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 141239155, 130359923, 141239155, 141239155, 195286040, 120767914, 226847837, 226847837, 226847837, 226847837, 120767914, 120767914, 120767914, 120767914, 83314867, 135706161, 134036984, 150560020, 164944339],[2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2746010, 2984816, 2746010, 2746010, 1929627, 3245866, 1640485, 1640485, 1640485, 1640485, 3245866, 3245866, 3245866, 3245866, 4790792, 2867462, 2904102, 2560586, 2321146]⟩,
⟨57995,117138695508,18857591365,0,0,0,0,[121705977, 121705977, 121705977, 121705977, 121705977, 121705977, 121705977, 112331328, 121705977, 121705977, 183570708, 106655441, 200339273, 200339273, 200339273, 200339273, 106655441, 106655441, 106655441, 106655441, 79575054, 133179726, 129410489, 149834650, 162860960],[3219613, 3219613, 3219613, 3219613, 3219613, 3219613, 3219613, 3501217, 3219613, 3219613, 2071065, 3698483, 1868620, 1868620, 1868620, 1868620, 3698483, 3698483, 3698483, 3698483, 5021159, 2922919, 3005657, 2572660, 2355825]⟩]
private theorem success : checkAll pk2_21_20_16_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk2_21_20_16_0 lg mn ≤ 110871157211244989 := by decide +kernel
theorem cert : Cert pk2_21_20_16_0 ![5000000000000,1490000000000,0,0] 110871157211244989 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk2_21_20_16_0 110871157211244989 ≤ 113318008297517244 := by decide +kernel
end pk2_21_20_16_0_v
end
end Band78A1.Early80
